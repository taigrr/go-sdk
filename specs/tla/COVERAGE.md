# Concurrency coverage (go-sdk v1.9.1)

| File | Spec |
|---|---|
| internal/jsonrpc2/conn.go | JsonrpcConn (Call/Retire/Await, Notify, readIncoming, accept/handleAsync, processResult, write, Close/wait) |
| mcp/transport.go | JsonrpcConn (call() ctx-cancel path, ioConn.Write writeMu/rwc.Write, ioConn.Close); ioConn read goroutine abstracted as Read-unblocked-by-Close |
| mcp/client.go | JsonrpcConn (ClientSession.Close -> conn.Close); subscription listen goroutines not modelled |
| mcp/server.go | JsonrpcConn (ServerSession.Close -> conn.Close, parked handler); listenIDs cancel and broadcast WaitGroup not modelled |
| mcp/cmd.go | none: pipeRWC.Close is sequential wait/SIGTERM/SIGKILL with timeouts; only blocks inside conn closer, covered as "closer unblocks I/O" |
| mcp/streamable.go | none: reviewed handleSSE/processStream/connectSSE/Close by hand; every send on c.incoming selects on c.done, retries bounded by maxRetries; not modelled (time budget) |
| mcp/sse.go | none: legacy SSE transport, not used by Crush's main path; not modelled |
| mcp/shared.go | none: WaitGroup fan-out for notifications, joins before return |
| mcp/event.go | none: mutex-protected in-memory event store, no blocking |
| mcp/logging.go | none: mutex-guarded logger state |
| mcp/mrtr.go | none: mutex-guarded map |
| mcp/cache.go, mcp/schema_cache.go | none: mutex/sync.Map caches |
| internal/xcontext/xcontext.go | none: context wrapper, no goroutines |
| auth/*, auth/extauth/*, oauthex/oauth2.go | none: mutex-guarded token state, not concurrency protocols |
| conformance/everything-server/main.go | none: test server binary |
