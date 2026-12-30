package mcp

import (
	"context"
	"errors"
	"io"
	"sync"
	"testing"
	"time"

	"github.com/modelcontextprotocol/go-sdk/internal/jsonrpc2"
)

func returnsWithin(d time.Duration, f func()) bool {
	ch := make(chan struct{})
	go func() { f(); close(ch) }()
	select {
	case <-ch:
		return true
	case <-time.After(d):
		return false
	}
}

func connectForTLA(t *testing.T, handler ToolHandler) (*ServerSession, *ClientSession) {
	t.Helper()
	ctx := context.Background()
	server := NewServer(&Implementation{Name: "s", Version: "v"}, nil)
	server.AddTool(&Tool{Name: "t", InputSchema: map[string]any{"type": "object"}}, handler)
	st, ct := NewInMemoryTransports()
	ss, err := server.Connect(ctx, st, nil)
	if err != nil {
		t.Fatal(err)
	}
	cs, err := NewClient(&Implementation{Name: "c", Version: "v"}, nil).Connect(ctx, ct, nil)
	if err != nil {
		t.Fatal(err)
	}
	return ss, cs
}

// TLA finding MCPSDK-1 (JsonrpcConnCloseSilentPeer.cfg): ClientSession.Close
// blocks for as long as an outgoing call without a deadline is unanswered.
func TestTLA_MCPSDK1_CloseHangsOnUnansweredCall(t *testing.T) {
	t.Skip("TLA finding MCPSDK-1: not fixed")
	release := make(chan struct{})
	defer close(release)
	ss, cs := connectForTLA(t, func(ctx context.Context, req *CallToolRequest) (*CallToolResult, error) {
		<-release
		return &CallToolResult{}, nil
	})
	defer ss.Close()
	go cs.CallTool(context.Background(), &CallToolParams{Name: "t"})
	time.Sleep(100 * time.Millisecond)
	if !returnsWithin(2*time.Second, func() { cs.Close() }) {
		t.Fatal("ClientSession.Close did not return while a call was in flight")
	}
}

// TLA finding MCPSDK-3 (JsonrpcConnCloseParkedHandler.cfg): ServerSession.Close
// never cancels in-flight handler contexts, so a handler waiting on ctx.Done
// blocks Close forever.
func TestTLA_MCPSDK3_ServerCloseHangsOnParkedHandler(t *testing.T) {
	t.Skip("TLA finding MCPSDK-3: not fixed")
	started := make(chan struct{})
	ss, cs := connectForTLA(t, func(ctx context.Context, req *CallToolRequest) (*CallToolResult, error) {
		close(started)
		<-ctx.Done()
		return nil, ctx.Err()
	})
	defer cs.Close()
	go cs.CallTool(context.Background(), &CallToolParams{Name: "t"})
	<-started
	if !returnsWithin(2*time.Second, func() { ss.Close() }) {
		t.Fatal("ServerSession.Close did not return while a handler waited on its context")
	}
}

// stalledRWC models a peer that stopped reading its input: Write and Read
// block until Close.
type stalledRWC struct {
	once   sync.Once
	closed chan struct{}
}

func (s *stalledRWC) Read([]byte) (int, error)  { <-s.closed; return 0, io.EOF }
func (s *stalledRWC) Write([]byte) (int, error) { <-s.closed; return 0, io.ErrClosedPipe }
func (s *stalledRWC) Close() error              { s.once.Do(func() { close(s.closed) }); return nil }

// TLA finding MCPSDK-2 (JsonrpcConnStalledPeer.cfg): ioConn.Write ignores ctx
// once it holds writeMu, so call() does not return when its ctx expires, and
// Close waits for that write while only Close could unblock it.
func TestTLA_MCPSDK2_CallIgnoresCtxWhenPeerStopsReading(t *testing.T) {
	t.Skip("TLA finding MCPSDK-2: not fixed")
	rwc := &stalledRWC{closed: make(chan struct{})}
	defer rwc.Close()
	ioc := newIOConn(rwc)
	conn := jsonrpc2.NewConnection(context.Background(), jsonrpc2.ConnectionConfig{
		Reader: ioc, Writer: ioc, Closer: ioc,
		Bind: func(*jsonrpc2.Connection) jsonrpc2.Handler {
			return jsonrpc2.HandlerFunc(func(context.Context, *jsonrpc2.Request) (any, error) {
				return nil, jsonrpc2.ErrNotHandled
			})
		},
	})
	ctx, cancel := context.WithTimeout(context.Background(), 100*time.Millisecond)
	defer cancel()
	var err error
	if !returnsWithin(2*time.Second, func() {
		err = call(ctx, conn, "tools/call", &CallToolParams{Name: "t"}, &CallToolResult{})
	}) {
		t.Fatal("call did not return after its context expired")
	}
	if !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("call error = %v", err)
	}
	if !returnsWithin(2*time.Second, func() { conn.Close() }) {
		t.Fatal("Close did not return")
	}
}
