---------------------------- MODULE JsonrpcConn ----------------------------
(***************************************************************************)
(* Model of the jsonrpc2 Connection used by every MCP session, plus the    *)
(* MCP call() wrapper and the ioConn writer (stdio / in-memory transports).*)
(*                                                                         *)
(* Go sources modelled (go-sdk v1.9.1):                                    *)
(*   internal/jsonrpc2/conn.go:82-153   updateInFlight / idle / shuttingDown*)
(*   internal/jsonrpc2/conn.go:266-301  Notify                              *)
(*   internal/jsonrpc2/conn.go:308-362  Call / Retire                       *)
(*   internal/jsonrpc2/conn.go:418-447  AsyncCall.retire / Await            *)
(*   internal/jsonrpc2/conn.go:478-493  cancelIncoming                      *)
(*   internal/jsonrpc2/conn.go:508-539  wait / Close                        *)
(*   internal/jsonrpc2/conn.go:543-591  readIncoming (responses, exit)      *)
(*   internal/jsonrpc2/conn.go:595-720  acceptRequest / handleAsync         *)
(*   internal/jsonrpc2/conn.go:723-778  processResult                       *)
(*   internal/jsonrpc2/conn.go:782-820  write                               *)
(*   mcp/transport.go:305-351           call() (ctx-cancel: Retire + async  *)
(*                                      notifications/cancelled goroutine)  *)
(*   mcp/transport.go:882-946           ioConn.Write (writeMu honours ctx,  *)
(*                                      rwc.Write does not) / ioConn.Close  *)
(*   mcp/client.go:581-602, mcp/server.go:2451-2480 session Close           *)
(*                                                                         *)
(* Abstractions: each updateInFlight critical section is one atomic step;  *)
(* the idle/closer check at the end of updateInFlight is a separate fair   *)
(* step (all state it reads only changes inside updateInFlight). Messages  *)
(* carry no payload. One incoming request from the peer, whose handler     *)
(* either returns or parks until its context is cancelled. Peer behaviour  *)
(* (answering, exiting, not reading its stdin) is unfair environment.      *)
(* Batching, preempter other than cancellation, and IDs reuse are omitted. *)
(* notifyCtx timeout is modelled as "may abort while waiting for writeMu". *)
(***************************************************************************)
EXTENDS Naturals, FiniteSets

CONSTANTS Calls, CancelFair, PeerMayStall, HandlerMayPark

VARIABLES
  phase,      \* caller goroutine of each outgoing call
  inMap,      \* set of calls in outgoingCalls
  retired,    \* number of times ac.retire was invoked, per call
  cancelled,  \* caller ctx cancelled
  sent,       \* request reached the peer
  answered,   \* peer has written the response onto the wire
  notif,      \* notifications/cancelled goroutine per call
  wlock,      \* holder of ioConn.writeMu
  inc,        \* the single incoming request
  incCancel,  \* incoming request ctx cancelled
  connClosing, readErr, writeErr, reading, closerCalled, done,
  peerGone,   \* peer exited (EOF on read, EPIPE on write)
  peerReads   \* peer drains its input; FALSE = rwc.Write blocks forever

vars == <<phase, inMap, retired, cancelled, sent, answered, notif, wlock, inc,
          incCancel, connClosing, readErr, writeErr, reading, closerCalled,
          done, peerGone, peerReads>>

None == "none"
NoW == <<"none", "none">>
Writers == {<<"c", c>> : c \in Calls} \cup {<<"n", c>> : c \in Calls} \cup {<<"r", "r">>}

SD == connClosing \/ readErr \/ writeErr
NotifCount == Cardinality({c \in Calls : notif[c] \in {"wwait", "wio"}})
IncCounted == inc \in {"run", "park", "resp", "rwait", "rio"}
IncInMap == inc \in {"run", "park", "resp"}
Idle == inMap = {} /\ NotifCount = 0 /\ ~IncCounted
TransportClosed == closerCalled
WriteBroken == closerCalled \/ peerGone

Retire1(c) == \* conn.Retire: no-op unless still tracked
  IF c \in inMap
  THEN /\ inMap' = inMap \ {c}
       /\ retired' = [retired EXCEPT ![c] = @ + 1]
  ELSE UNCHANGED <<inMap, retired>>

Init ==
  /\ phase = [c \in Calls |-> "init"]
  /\ inMap = {}
  /\ retired = [c \in Calls |-> 0]
  /\ cancelled = [c \in Calls |-> FALSE]
  /\ sent = {} /\ answered = {}
  /\ notif = [c \in Calls |-> None]
  /\ wlock = NoW
  /\ inc = None /\ incCancel = FALSE
  /\ connClosing = FALSE /\ readErr = FALSE /\ writeErr = FALSE
  /\ reading = TRUE /\ closerCalled = FALSE /\ done = FALSE
  /\ peerGone = FALSE
  /\ peerReads \in (IF PeerMayStall THEN BOOLEAN ELSE {TRUE})

----------------------------------------------------------------------------
\* Outgoing call: conn.Call (conn.go:326-345)
CallReg(c) ==
  /\ phase[c] = "init"
  /\ IF SD
     THEN /\ retired' = [retired EXCEPT ![c] = @ + 1]
          /\ phase' = [phase EXCEPT ![c] = "await"]
          /\ UNCHANGED inMap
     ELSE /\ inMap' = inMap \cup {c}
          /\ phase' = [phase EXCEPT ![c] = "wcheck"]
          /\ UNCHANGED retired
  /\ UNCHANGED <<cancelled, sent, answered, notif, wlock, inc, incCancel,
                 connClosing, readErr, writeErr, reading, closerCalled, done,
                 peerGone, peerReads>>

\* write(): shuttingDown check (conn.go:788-793); error path sets writeErr
\* when ctx not cancelled, then Call retires.
CallWriteCheck(c) ==
  /\ phase[c] = "wcheck"
  /\ IF SD
     THEN /\ Retire1(c)
          /\ phase' = [phase EXCEPT ![c] = "await"]
          /\ writeErr' = (writeErr \/ ~cancelled[c])
          /\ incCancel' = (incCancel \/ (~cancelled[c] /\ IncInMap))
     ELSE /\ phase' = [phase EXCEPT ![c] = "wwait"]
          /\ UNCHANGED <<inMap, retired, writeErr, incCancel>>
  /\ UNCHANGED <<cancelled, sent, answered, notif, wlock, inc, connClosing,
                 readErr, reading, closerCalled, done, peerGone, peerReads>>

CallLock(c) ==
  /\ phase[c] = "wwait" /\ wlock = NoW
  /\ wlock' = <<"c", c>> /\ phase' = [phase EXCEPT ![c] = "wio"]
  /\ UNCHANGED <<inMap, retired, cancelled, sent, answered, notif, inc,
                 incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

\* ioConn.Write: waiting for writeMu honours ctx (transport.go:890-893)
CallLockAbort(c) ==
  /\ phase[c] = "wwait" /\ cancelled[c]
  /\ Retire1(c)
  /\ phase' = [phase EXCEPT ![c] = "await"]
  /\ UNCHANGED <<cancelled, sent, answered, notif, wlock, inc, incCancel,
                 connClosing, readErr, writeErr, reading, closerCalled, done,
                 peerGone, peerReads>>

\* rwc.Write returns only if the peer reads, or the pipe is closed/broken.
CallWriteOK(c) ==
  /\ phase[c] = "wio" /\ wlock = <<"c", c>>
  /\ peerReads /\ ~WriteBroken
  /\ wlock' = NoW /\ phase' = [phase EXCEPT ![c] = "await"]
  /\ sent' = sent \cup {c}
  /\ UNCHANGED <<inMap, retired, cancelled, answered, notif, inc, incCancel,
                 connClosing, readErr, writeErr, reading, closerCalled, done,
                 peerGone, peerReads>>

CallWriteFail(c) ==
  /\ phase[c] = "wio" /\ wlock = <<"c", c>>
  /\ WriteBroken
  /\ wlock' = NoW /\ phase' = [phase EXCEPT ![c] = "await"]
  /\ writeErr' = (writeErr \/ ~cancelled[c])
  /\ incCancel' = (incCancel \/ (~cancelled[c] /\ ~writeErr /\ IncInMap))
  /\ Retire1(c)
  /\ UNCHANGED <<cancelled, sent, answered, notif, inc, connClosing, readErr,
                 reading, closerCalled, done, peerGone, peerReads>>

\* Await returns once ac.ready is closed (conn.go:434-447)
AwaitReady(c) ==
  /\ phase[c] = "await" /\ retired[c] > 0
  /\ phase' = [phase EXCEPT ![c] = "returned"]
  /\ UNCHANGED <<inMap, retired, cancelled, sent, answered, notif, wlock, inc,
                 incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

\* call(): ctx done -> Retire, spawn notifications/cancelled goroutine
AwaitCancel(c) ==
  /\ phase[c] = "await" /\ cancelled[c] /\ retired[c] = 0
  /\ Retire1(c)
  /\ phase' = [phase EXCEPT ![c] = "returned"]
  /\ notif' = [notif EXCEPT ![c] = "reg"]
  /\ UNCHANGED <<cancelled, sent, answered, wlock, inc, incCancel,
                 connClosing, readErr, writeErr, reading, closerCalled, done,
                 peerGone, peerReads>>

Cancel(c) ==
  /\ phase[c] \notin {"init", "returned"} /\ ~cancelled[c]
  /\ cancelled' = [cancelled EXCEPT ![c] = TRUE]
  /\ UNCHANGED <<phase, inMap, retired, sent, answered, notif, wlock, inc,
                 incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

----------------------------------------------------------------------------
\* Notify (conn.go:266-301); write() skips the shuttingDown check because
\* outgoingNotifications > 0.
NotifReg(c) ==
  /\ notif[c] = "reg"
  /\ notif' = [notif EXCEPT ![c] =
        IF inMap = {} /\ ~IncInMap /\ SD THEN "done" ELSE "wwait"]
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, wlock, inc,
                 incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

NotifLock(c) ==
  /\ notif[c] = "wwait" /\ wlock = NoW
  /\ wlock' = <<"n", c>> /\ notif' = [notif EXCEPT ![c] = "wio"]
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, inc,
                 incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

NotifTimeout(c) == \* notifyCtx expires while waiting for writeMu
  /\ notif[c] = "wwait"
  /\ notif' = [notif EXCEPT ![c] = "done"]
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, wlock, inc,
                 incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

NotifIO(c) ==
  /\ notif[c] = "wio" /\ wlock = <<"n", c>>
  /\ (peerReads /\ ~WriteBroken) \/ WriteBroken
  /\ wlock' = NoW /\ notif' = [notif EXCEPT ![c] = "done"]
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, inc,
                 incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

----------------------------------------------------------------------------
\* Reader goroutine and the peer
PeerAnswer(c) ==
  /\ c \in sent /\ c \notin answered /\ ~peerGone
  /\ answered' = answered \cup {c}
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, notif, wlock, inc,
                 incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

ReadResponse(c) == \* conn.go:556-564
  /\ reading /\ ~TransportClosed /\ c \in answered
  /\ answered' = answered \ {c}
  /\ Retire1(c)
  /\ UNCHANGED <<phase, cancelled, sent, notif, wlock, inc, incCancel,
                 connClosing, readErr, writeErr, reading, closerCalled, done,
                 peerGone, peerReads>>

PeerExit ==
  /\ ~peerGone
  /\ peerGone' = TRUE
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, inc, incCancel, connClosing, readErr, writeErr,
                 reading, closerCalled, done, peerReads>>

ReaderExit == \* conn.go:571-590; Read fails after Close or peer EOF
  /\ reading /\ (TransportClosed \/ (peerGone /\ answered = {}))
  /\ reading' = FALSE /\ readErr' = TRUE
  /\ retired' = [c \in Calls |-> IF c \in inMap THEN retired[c] + 1 ELSE retired[c]]
  /\ inMap' = {}
  /\ incCancel' = (incCancel \/ IncInMap)
  /\ UNCHANGED <<phase, cancelled, sent, answered, notif, wlock, inc,
                 connClosing, writeErr, closerCalled, done, peerGone, peerReads>>

\* Incoming request from the peer (acceptRequest, handleAsync, processResult)
AcceptReq ==
  /\ inc = None /\ reading /\ ~TransportClosed /\ ~peerGone
  /\ inc' = IF SD THEN "resp" ELSE "run"
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

PeerCancelReq == \* notifications/cancelled via canceller preempter
  /\ IncInMap /\ reading /\ ~TransportClosed /\ ~peerGone /\ ~incCancel
  /\ incCancel' = TRUE
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, inc, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

HandlerReturn ==
  /\ inc = "run"
  /\ inc' = "resp"
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

HandlerPark == \* handler blocks on <-ctx.Done()
  /\ HandlerMayPark /\ inc = "run"
  /\ inc' = "park"
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

HandlerUnpark ==
  /\ inc = "park" /\ incCancel
  /\ inc' = "resp"
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

RespDelete == \* delete(incomingByID) then write (conn.go:747-750)
  /\ inc = "resp"
  /\ inc' = IF SD THEN "done" ELSE "rwait"
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

RespLock ==
  /\ inc = "rwait" /\ wlock = NoW
  /\ wlock' = <<"r", "r">> /\ inc' = "rio"
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 incCancel, connClosing, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

RespIO == \* response ctx is notDone: never aborts
  /\ inc = "rio" /\ wlock = <<"r", "r">>
  /\ (peerReads /\ ~WriteBroken) \/ WriteBroken
  /\ wlock' = NoW /\ inc' = "done"
  /\ writeErr' = (writeErr \/ WriteBroken)
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 incCancel, connClosing, readErr, reading, closerCalled, done,
                 peerGone, peerReads>>

----------------------------------------------------------------------------
\* Session Close and the idle check at the end of updateInFlight
Close ==
  /\ ~connClosing
  /\ connClosing' = TRUE
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, inc, incCancel, readErr, writeErr, reading,
                 closerCalled, done, peerGone, peerReads>>

CallCloser == \* conn.go:103-107; ioConn.Close unblocks Read and rwc.Write
  /\ ~done /\ Idle /\ SD /\ ~closerCalled
  /\ closerCalled' = TRUE
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, inc, incCancel, connClosing, readErr, writeErr,
                 reading, done, peerGone, peerReads>>

MarkDone == \* conn.go:112-118
  /\ ~done /\ Idle /\ SD /\ closerCalled /\ ~reading
  /\ done' = TRUE
  /\ UNCHANGED <<phase, inMap, retired, cancelled, sent, answered, notif,
                 wlock, inc, incCancel, connClosing, readErr, writeErr,
                 reading, closerCalled, peerGone, peerReads>>

System ==
  \/ \E c \in Calls :
       \/ CallReg(c) \/ CallWriteCheck(c) \/ CallLock(c) \/ CallLockAbort(c)
       \/ CallWriteOK(c) \/ CallWriteFail(c) \/ AwaitReady(c) \/ AwaitCancel(c)
       \/ NotifReg(c) \/ NotifLock(c) \/ NotifTimeout(c) \/ NotifIO(c)
       \/ ReadResponse(c)
  \/ ReaderExit \/ HandlerReturn \/ HandlerUnpark \/ RespDelete \/ RespLock
  \/ RespIO \/ CallCloser \/ MarkDone

Env ==
  \/ \E c \in Calls : Cancel(c) \/ PeerAnswer(c)
  \/ PeerExit \/ AcceptReq \/ PeerCancelReq \/ HandlerPark \/ Close

Terminated == done /\ \A c \in Calls : phase[c] = "returned" /\ notif[c] \in {None, "done"}
Done == Terminated /\ UNCHANGED vars

Next == System \/ Env \/ Done

Fair ==
  /\ \A c \in Calls :
       /\ WF_vars(CallReg(c)) /\ WF_vars(CallWriteCheck(c))
       /\ SF_vars(CallLock(c)) /\ WF_vars(CallLockAbort(c)) /\ WF_vars(CallWriteOK(c))
       /\ WF_vars(CallWriteFail(c)) /\ WF_vars(AwaitReady(c))
       /\ WF_vars(AwaitCancel(c)) /\ WF_vars(NotifReg(c))
       /\ WF_vars(NotifTimeout(c)) /\ WF_vars(NotifIO(c))
       /\ WF_vars(ReadResponse(c))
       /\ (CancelFair => WF_vars(Cancel(c)))
  /\ WF_vars(ReaderExit) /\ WF_vars(HandlerReturn) /\ WF_vars(HandlerUnpark) /\ WF_vars(RespDelete)
  /\ SF_vars(RespLock) /\ WF_vars(RespIO) /\ WF_vars(CallCloser)
  /\ WF_vars(MarkDone) /\ WF_vars(Close)

Spec == Init /\ [][Next]_vars /\ Fair

----------------------------------------------------------------------------
TypeOK ==
  /\ inMap \subseteq Calls /\ sent \subseteq Calls /\ answered \subseteq sent
  /\ wlock \in Writers \cup {NoW}

\* "retire called twice" panic (conn.go:421) never fires
NoDoubleRetire == \A c \in Calls : retired[c] <= 1
\* updateInFlight panic (conn.go:96-98): never non-idle after done
DoneStaysIdle == done => Idle
\* Every call tracked in outgoingCalls is unretired, and vice versa
MapConsistent == \A c \in Calls : c \in inMap => retired[c] = 0
\* After done, no caller is still waiting for a response
DoneRetiresAll == done => \A c \in Calls : phase[c] # "init" => retired[c] = 1

\* Close returns (conn.go:534-539, client.go:595)
CloseReturns == connClosing ~> done
\* Every call() returns once its ctx is cancelled (transport.go:321-339)
CallReturns == \A c \in Calls : cancelled[c] ~> phase[c] = "returned"
=============================================================================
