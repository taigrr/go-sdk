# Concurrency coverage (go-sdk v1.9.1)

| File | Spec |
|---|---|
| internal/jsonrpc2/conn.go | JsonrpcConn (Call/Retire/Await, Notify, readIncoming, accept/handleAsync, processResult, write, Close/wait) |
| mcp/transport.go | JsonrpcConn (call() ctx-cancel path, ioConn.Write writeMu/rwc.Write, ioConn.Close); ioConn read goroutine abstracted as Read-unblocked-by-Close |
| mcp/client.go | JsonrpcConn (ClientSession.Close -> conn.Close); subscription listen goroutines not modelled |
| mcp/server.go | JsonrpcConn (ServerSession.Close -> conn.Close, parked handler); listenIDs cancel and broadcast WaitGroup not modelled |
| mcp/cmd.go | none: pipeRWC.Close is sequential wait/SIGTERM/SIGKILL with timeouts; only blocks inside conn closer, covered as "closer unblocks I/O" |
| mcp/streamable.go | StreamableResume (client handleSSE/processStream/connectSSE/Close, failConnection; server servePOST/serveGET/acquireStream/deliverLocked/Write/Close, DELETE). Concurrent POSTs on one session: hand-reviewed only (requestStreams dup check and c.streams under c.mu, per-stream s.mu serialises deliver vs replay); session idle timer (sessionInfo.startPOST/endPOST) and keepAlive goroutine not modelled |
| mcp/event.go | StreamableResume (MemoryEventStore Append/After index semantics); purge not modelled |
| mcp/sse.go | none: legacy SSE transport, not used by Crush's main path; not modelled |
| mcp/shared.go | none: WaitGroup fan-out for notifications, joins before return |
| mcp/logging.go | none: mutex-guarded logger state |
| mcp/mrtr.go | none: mutex-guarded map |
| mcp/cache.go, mcp/schema_cache.go | none: mutex/sync.Map caches |
| internal/xcontext/xcontext.go | none: context wrapper, no goroutines |
| auth/*, auth/extauth/*, oauthex/oauth2.go | none: mutex-guarded token state, not concurrency protocols |
| conformance/everything-server/main.go | none: test server binary |
