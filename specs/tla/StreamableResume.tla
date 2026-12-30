-------------------------- MODULE StreamableResume --------------------------
(***************************************************************************)
(* One call's SSE response stream over the streamable HTTP transport, with *)
(* an event store: server-side delivery/replay and client-side receive,    *)
(* reconnect with Last-Event-ID, failure and Close.                        *)
(*                                                                         *)
(* Go sources modelled (go-sdk v1.9.1):                                    *)
(*   mcp/streamable.go:1071-1102  stream.close / stream.release            *)
(*   mcp/streamable.go:1243-1309  stream.deliverLocked (lastIdx++ only when*)
(*                                connected)                               *)
(*   mcp/streamable.go:1387-1449  serveGET / hangResponse                  *)
(*   mcp/streamable.go:1451-1575  acquireStream (409 if s.w != nil, replay *)
(*                                After(lastIdx), lastIdx reset)           *)
(*   mcp/streamable.go:1836-1946  servePOST (priming event: Append error   *)
(*                                logged, lastIdx++ anyway; publish, hang) *)
(*   mcp/streamable.go:2009-2138  streamableServerConn.Write (Append, then *)
(*                                eventID = lastIdx+1, deliver)            *)
(*   mcp/streamable.go:2140-2152  streamableServerConn.Close               *)
(*   mcp/streamable.go:2425-2441  failConnection / failCall                *)
(*   mcp/streamable.go:2482-2497  client Read                              *)
(*   mcp/streamable.go:2499-2665  client Write: handleSSE uses CALL ctx    *)
(*   mcp/streamable.go:2753-2814  handleSSE (retries without progress)     *)
(*   mcp/streamable.go:2816-2853  checkResponse (409 -> failConnection)    *)
(*   mcp/streamable.go:2855-2948  processStream (select incoming / done)   *)
(*   mcp/streamable.go:2950-3002  connectSSE (select done before Do only)  *)
(*   mcp/streamable.go:3005-3034  client Close (DELETE, cancel c.ctx, done)*)
(*   mcp/event.go:331-416         MemoryEventStore Append / After          *)
(*                                                                         *)
(* Abstractions: one call stream; N messages, the last is the response.    *)
(* Event store = sequence of message numbers (0 = priming, empty data).    *)
(* Wire = sequence of <<eventID, msg>> on the current HTTP response. HTTP  *)
(* timing is nondeterminism; the reconnect delay is one step. Retries      *)
(* without progress are bounded by MaxRetries. jsonrpc2 is abstracted:     *)
(* Close may start once the call is retired (response or failure); the     *)
(* call ctx is never cancelled (Crush-style long call). The DELETE may     *)
(* fail (network). One network drop that the server notices late.         *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS N, MaxRetries, AppendMayFail, DeleteMayFail, CanDrop, HandlerMayHang

VARIABLES
  store,      \* event store contents for the stream (message numbers)
  srvLast,    \* s.lastIdx
  owner,      \* request holding s.w: "none" | "post" | "get"
  inMap,      \* stream present in c.streams
  produced,   \* messages written by the handler so far
  srvNotice,  \* server has noticed the client dropped the connection
  sessOpen,   \* server session not yet closed (DELETE)
  wire,       \* events in flight on the current response body
  bodyOpen,   \* current response body still open at the server end
  cli,        \* client stream goroutine
  cliLast,    \* client lastEventID (-1 = none)
  retries,
  recv,       \* messages pushed to c.incoming, in order
  pending,    \* message blocked in "c.incoming <- msg"
  failed,     \* c.failed closed
  failWhy,
  closing,    \* client Close started
  done,       \* c.done closed
  dropped     \* network drop budget used

vars == <<store, srvLast, owner, inMap, produced, srvNotice, sessOpen, wire,
          bodyOpen, cli, cliLast, retries, recv, pending, failed, failWhy,
          closing, done, dropped>>

srvVars == <<store, srvLast, owner, inMap, produced, srvNotice, sessOpen>>
cliVars == <<cli, cliLast, retries, recv, pending, failed, failWhy, closing,
             done, dropped>>

\* the Go call has been retired: response delivered or reader gone
Retired == (N \in {recv[i] : i \in DOMAIN recv}) \/ failed

Init ==
  \* servePOST: priming event appended (or not) and written with id 0
  /\ store \in (IF AppendMayFail THEN {<<0>>, <<>>} ELSE {<<0>>})
  /\ srvLast = 0
  /\ owner = "post" /\ inMap = TRUE
  /\ produced = 0 /\ srvNotice = FALSE /\ sessOpen = TRUE
  /\ wire = <<<<0, 0>>>> /\ bodyOpen = TRUE
  /\ cli = "reading" /\ cliLast = -1 /\ retries = 0
  /\ recv = <<>> /\ pending = 0
  /\ failed = FALSE /\ failWhy = "none"
  /\ closing = FALSE /\ done = FALSE /\ dropped = FALSE

----------------------------------------------------------------------------
\* Server

\* streamableServerConn.Write for message m (streamable.go:2091-2131)
SrvWrite ==
  /\ produced < N /\ sessOpen
  /\ LET m == produced + 1
         eid == srvLast + 1
         connected == owner # "none"
     IN /\ store' \in (IF AppendMayFail THEN {Append(store, m), store}
                       ELSE {Append(store, m)})
        /\ produced' = m
        /\ IF connected
           THEN /\ srvLast' = eid
                /\ wire' = IF srvNotice THEN wire ELSE Append(wire, <<eid, m>>)
           ELSE UNCHANGED <<srvLast, wire>>
        \* response completes the stream: close(s.done), delete from map
        /\ IF m = N
           THEN /\ inMap' = FALSE
                /\ IF connected THEN owner' = "none" /\ bodyOpen' = FALSE
                   ELSE UNCHANGED <<owner, bodyOpen>>
           ELSE UNCHANGED <<inMap, owner, bodyOpen>>
  /\ UNCHANGED <<srvNotice, sessOpen>> /\ UNCHANGED cliVars

\* hangResponse returns because the request ctx is done (client dropped),
\* then stream.release (streamable.go:1092-1101)
SrvNoticeDrop ==
  /\ owner # "none" /\ srvNotice
  /\ owner' = "none" /\ bodyOpen' = FALSE
  /\ UNCHANGED <<store, srvLast, inMap, produced, srvNotice, sessOpen, wire>>
  /\ UNCHANGED cliVars

----------------------------------------------------------------------------
\* Client stream goroutine (handleSSE / processStream)

\* read one event; set lastEventID, then select { incoming <- msg ; <-done }
CliRead ==
  /\ cli = "reading" /\ pending = 0 /\ wire # <<>>
  /\ LET ev == Head(wire) IN
       /\ cliLast' = ev[1]
       /\ pending' = ev[2]
       /\ wire' = Tail(wire)
  /\ UNCHANGED <<cli, retries, recv, failed, failWhy, closing, done, dropped>>
  /\ UNCHANGED srvVars /\ UNCHANGED bodyOpen

\* priming events (msg 0, empty data) leave pending = 0: skipped

\* the jsonrpc2 reader takes the message from c.incoming (only while alive)
CliDeliver ==
  /\ pending > 0 /\ ~failed
  /\ recv' = Append(recv, pending)
  /\ pending' = 0
  /\ cli' = IF pending = N THEN "finished" ELSE cli
  /\ UNCHANGED <<cliLast, retries, failed, failWhy, closing, done, dropped,
                 wire, bodyOpen>>
  /\ UNCHANGED srvVars

CliAbandon == \* case <-c.done
  /\ pending > 0 /\ done
  /\ pending' = 0 /\ cli' = "exited"
  /\ UNCHANGED <<cliLast, retries, recv, failed, failWhy, closing, done,
                 dropped, wire, bodyOpen>>
  /\ UNCHANGED srvVars

\* body ends (EOF) or a network drop; resume if lastEventID set
CliStreamEnd ==
  /\ cli = "reading" /\ pending = 0 /\ wire = <<>> /\ ~bodyOpen
  /\ cli' = IF cliLast = -1 THEN "exited" ELSE "delay"
  /\ UNCHANGED <<cliLast, retries, recv, pending, failed, failWhy, closing,
                 done, dropped, wire, bodyOpen>>
  /\ UNCHANGED srvVars

Drop == \* network failure: client read errors, server notices later
  /\ CanDrop /\ ~dropped /\ cli = "reading" /\ pending = 0 /\ bodyOpen
  /\ dropped' = TRUE
  /\ wire' = <<>>
  /\ srvNotice' = TRUE
  /\ cli' = IF cliLast = -1 THEN "exited" ELSE "delay"
  /\ UNCHANGED <<cliLast, retries, recv, pending, failed, failWhy, closing,
                 done, bodyOpen>>
  /\ UNCHANGED <<store, srvLast, owner, inMap, produced, sessOpen>>

\* connectSSE: after the delay, select on c.done; else issue the GET
CliDelayEnd ==
  /\ cli = "delay"
  /\ IF done THEN cli' = "exited" ELSE cli' = "get"
  /\ UNCHANGED <<cliLast, retries, recv, pending, failed, failWhy, closing,
                 done, dropped, wire, bodyOpen>>
  /\ UNCHANGED srvVars

FailConn(why) ==
  /\ failed' = TRUE /\ failWhy' = IF failed THEN failWhy ELSE why

\* serveGET with Last-Event-ID = cliLast (acquireStream)
CliGet ==
  /\ cli = "get"
  /\ IF ~sessOpen
     THEN /\ FailConn("404") /\ cli' = "exited"
          /\ UNCHANGED <<srvVars, wire, bodyOpen, retries>>
     ELSE IF inMap /\ owner # "none"
     THEN \* 409 "stream ID conflicts with ongoing stream"
          /\ FailConn("409") /\ cli' = "exited"
          /\ UNCHANGED <<srvVars, wire, bodyOpen, retries>>
     ELSE LET start == cliLast + 1   \* After(lastIdx): store[start..]
              ds == IF start + 1 > Len(store) THEN <<>>
                    ELSE SubSeq(store, start + 1, Len(store))
              msgs == SelectSeq(ds, LAMBDA x : x # 0)
              evs == [i \in 1..Len(msgs) |-> <<cliLast + i, msgs[i]>>]
              live == inMap
          IN /\ wire' = evs
             /\ IF live
                THEN /\ owner' = "get" /\ srvLast' = cliLast + Len(msgs)
                     /\ bodyOpen' = TRUE
                ELSE /\ bodyOpen' = FALSE
                     /\ UNCHANGED <<owner, srvLast>>
             /\ srvNotice' = FALSE
             /\ cli' = "reading"
             /\ retries' = retries + 1
             /\ UNCHANGED <<failed, failWhy>>
             /\ UNCHANGED <<store, inMap, produced, sessOpen>>
  /\ UNCHANGED <<cliLast, recv, pending, closing, done, dropped>>

\* handleSSE gives up after MaxRetries reconnects without progress
CliGiveUp ==
  /\ cli = "delay" /\ retries >= MaxRetries
  /\ FailConn("retries") /\ cli' = "exited"
  /\ UNCHANGED <<cliLast, retries, recv, pending, closing, done, dropped,
                 wire, bodyOpen>>
  /\ UNCHANGED srvVars

----------------------------------------------------------------------------
\* Another stream breaks the connection (e.g. standalone GET failure)
OtherFailure ==
  /\ ~failed
  /\ FailConn("other")
  /\ UNCHANGED <<cli, cliLast, retries, recv, pending, closing, done, dropped,
                 wire, bodyOpen>>
  /\ UNCHANGED srvVars

\* ClientSession.Close -> jsonrpc2 Close -> (idle) -> streamableClientConn.Close:
\* DELETE (with timeout), c.cancel() (does not cancel the call ctx), close(done)
CloseStart ==
  /\ ~closing /\ Retired
  /\ closing' = TRUE
  /\ UNCHANGED <<cli, cliLast, retries, recv, pending, failed, failWhy, done,
                 dropped, wire, bodyOpen>>
  /\ UNCHANGED srvVars

CloseDelete ==
  /\ closing /\ ~done
  /\ \/ sessOpen' = FALSE /\ owner' = "none" /\ bodyOpen' = FALSE
     \/ DeleteMayFail /\ UNCHANGED <<sessOpen, owner, bodyOpen>>
  /\ done' = TRUE
  /\ UNCHANGED <<store, srvLast, inMap, produced, srvNotice, wire>>
  /\ UNCHANGED <<cli, cliLast, retries, recv, pending, failed, failWhy,
                 closing, dropped>>

Terminal == cli \in {"finished", "exited"} /\ done
Fin == Terminal /\ UNCHANGED vars

Next ==
  \/ SrvWrite \/ SrvNoticeDrop
  \/ CliRead \/ CliDeliver \/ CliAbandon \/ CliStreamEnd \/ Drop
  \/ CliDelayEnd \/ CliGet \/ CliGiveUp
  \/ OtherFailure \/ CloseStart \/ CloseDelete \/ Fin

Spec == Init /\ [][Next]_vars
        /\ (~HandlerMayHang => WF_vars(SrvWrite)) /\ WF_vars(SrvNoticeDrop)
        /\ WF_vars(CliRead) /\ WF_vars(CliDeliver) /\ WF_vars(CliAbandon)
        /\ WF_vars(CliStreamEnd) /\ WF_vars(CliDelayEnd) /\ WF_vars(CliGet)
        /\ WF_vars(CliGiveUp) /\ WF_vars(CloseStart) /\ WF_vars(CloseDelete)

----------------------------------------------------------------------------
\* A resumed stream never delivers an event twice or skips one
InOrderNoDupNoSkip == \A i \in DOMAIN recv : recv[i] = i
\* A resumption is never rejected with 409 (which fails the whole session)
ResumeNotRejected == failWhy # "409"
\* Every c.incoming send is received or abandoned on done
IncomingResolved == <>[](pending = 0)
\* Close returns: the stream goroutine ends once done is closed
NoGoroutineAfterClose == <>[](cli \in {"finished", "exited"})
=============================================================================
