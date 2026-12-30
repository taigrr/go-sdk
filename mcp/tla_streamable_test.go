package mcp

import (
	"context"
	"errors"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// tlaRT is an http.RoundTripper that can simulate a client-side network drop
// on SSE POST responses (the client read fails while the server's TCP
// connection stays open), fail GETs and DELETEs, and record whether POST
// response bodies were closed.
type tlaRT struct {
	base       http.RoundTripper
	failGET    atomic.Bool
	getGate    chan struct{}
	failDELETE atomic.Bool

	mu        sync.Mutex
	sseBodies []*killableBody
}

func (rt *tlaRT) RoundTrip(req *http.Request) (*http.Response, error) {
	switch req.Method {
	case http.MethodGet:
		if rt.getGate != nil {
			<-rt.getGate
		}
		if rt.failGET.Load() {
			return nil, errors.New("tla: GET failed")
		}
	case http.MethodDelete:
		if rt.failDELETE.Load() {
			return nil, errors.New("tla: DELETE failed")
		}
	}
	resp, err := rt.base.RoundTrip(req)
	if err != nil || req.Method != http.MethodPost ||
		!strings.HasPrefix(resp.Header.Get("Content-Type"), "text/event-stream") {
		return resp, err
	}
	kb := newKillableBody(resp.Body)
	resp.Body = kb
	rt.mu.Lock()
	rt.sseBodies = append(rt.sseBodies, kb)
	rt.mu.Unlock()
	return resp, nil
}

func (rt *tlaRT) lastSSE() *killableBody {
	rt.mu.Lock()
	defer rt.mu.Unlock()
	if len(rt.sseBodies) == 0 {
		return nil
	}
	return rt.sseBodies[len(rt.sseBodies)-1]
}

type killableBody struct {
	pr     *io.PipeReader
	pw     *io.PipeWriter
	closed atomic.Bool
}

func newKillableBody(under io.ReadCloser) *killableBody {
	pr, pw := io.Pipe()
	kb := &killableBody{pr: pr, pw: pw}
	go func() {
		_, err := io.Copy(pw, under)
		pw.CloseWithError(err)
		under.Close()
	}()
	return kb
}

// kill makes client reads fail without closing the TCP connection, as when a
// NAT or proxy silently drops the path.
func (b *killableBody) kill()                      { b.pw.CloseWithError(errors.New("tla: network drop")) }
func (b *killableBody) Read(p []byte) (int, error) { return b.pr.Read(p) }
func (b *killableBody) Close() error               { b.closed.Store(true); return b.pr.Close() }

type tlaSetup struct {
	rt      *tlaRT
	cs      *ClientSession
	release chan struct{}
	sent1   chan struct{}
	srvDone chan struct{}
}

func newTLAStreamable(t *testing.T, store EventStore, maxRetries int) *tlaSetup {
	t.Helper()
	s := &tlaSetup{release: make(chan struct{}), sent1: make(chan struct{}), srvDone: make(chan struct{})}
	server := NewServer(testImpl, nil)
	server.AddTool(&Tool{Name: "t", InputSchema: map[string]any{"type": "object"}},
		func(ctx context.Context, req *CallToolRequest) (*CallToolResult, error) {
			defer close(s.srvDone)
			req.Session.NotifyProgress(ctx, &ProgressNotificationParams{ProgressToken: "p", Message: "msg1"})
			close(s.sent1)
			<-s.release
			return &CallToolResult{}, nil
		})
	ts := httptest.NewServer(NewStreamableHTTPHandler(func(*http.Request) *Server { return server },
		&StreamableHTTPOptions{EventStore: store}))
	t.Cleanup(ts.Close)
	s.rt = &tlaRT{base: http.DefaultTransport}
	cs, err := NewClient(testImpl, nil).Connect(context.Background(), &StreamableClientTransport{
		Endpoint:   ts.URL,
		HTTPClient: &http.Client{Transport: s.rt},
		MaxRetries: maxRetries,
	}, &ClientSessionOptions{ProtocolVersion: protocolVersion20251125})
	if err != nil {
		t.Fatal(err)
	}
	s.cs = cs
	return s
}

func setReconnectDelay(t *testing.T, d time.Duration) {
	old := reconnectInitialDelay.Load()
	reconnectInitialDelay.Store(int64(d))
	t.Cleanup(func() { reconnectInitialDelay.Store(old) })
}

// TLA finding MCPSDK-4 (StreamableResumeConflict.cfg): after a client-side
// network drop the client resumes with Last-Event-ID before the server has
// released the POST stream; acquireStream answers 409 and checkResponse turns
// that into failConnection, breaking the whole session.
func TestTLA_MCPSDK4_ResumeConflictFailsSession(t *testing.T) {
	t.Skip("TLA finding MCPSDK-4: not fixed")
	setReconnectDelay(t, time.Millisecond)
	s := newTLAStreamable(t, NewMemoryEventStore(nil), 3)
	defer s.cs.Close()
	res := make(chan error, 1)
	go func() {
		_, err := s.cs.CallTool(context.Background(), &CallToolParams{Name: "t", Meta: Meta{"progressToken": "p"}})
		res <- err
	}()
	<-s.sent1
	time.Sleep(50 * time.Millisecond)
	s.rt.lastSSE().kill()
	time.Sleep(200 * time.Millisecond)
	close(s.release)
	select {
	case err := <-res:
		if err != nil {
			t.Fatalf("CallTool failed after a resumable network drop: %v", err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("CallTool did not return")
	}
}

// failFirstAppend is an EventStore whose first Append (the priming event)
// after arming fails transiently.
type failFirstAppend struct {
	*MemoryEventStore
	armed  atomic.Bool
	failed atomic.Bool
}

func (f *failFirstAppend) Append(ctx context.Context, sid, stid string, data []byte) error {
	if f.armed.Load() && f.failed.CompareAndSwap(false, true) {
		return errors.New("tla: transient store error")
	}
	return f.MemoryEventStore.Append(ctx, sid, stid, data)
}

// TLA finding MCPSDK-5 (StreamableResumeAppendFail.cfg): when Append fails,
// the event is still sent with ID lastIdx+1 (and the priming event bumps
// lastIdx regardless), so event IDs run ahead of store indices. A resumption
// with Last-Event-ID then skips the next stored event: here the call result.
func TestTLA_MCPSDK5_AppendFailureSkipsEventOnResume(t *testing.T) {
	t.Skip("TLA finding MCPSDK-5: not fixed")
	setReconnectDelay(t, 300*time.Millisecond)
	store := &failFirstAppend{MemoryEventStore: NewMemoryEventStore(nil)}
	s := newTLAStreamable(t, store, 2)
	defer s.cs.Close()
	store.armed.Store(true)
	res := make(chan error, 1)
	go func() {
		_, err := s.cs.CallTool(context.Background(), &CallToolParams{Name: "t", Meta: Meta{"progressToken": "p"}})
		res <- err
	}()
	<-s.sent1
	time.Sleep(50 * time.Millisecond)
	s.rt.lastSSE().kill()
	close(s.release)
	<-s.srvDone
	select {
	case err := <-res:
		if err != nil {
			t.Fatalf("CallTool lost its result across a resumption: %v", err)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("CallTool did not return: result skipped on resume")
	}
}

// TLA finding MCPSDK-6 (StreamableResumeCloseLeak.cfg): a call's SSE stream
// goroutine reads with the call's ctx, which Close does not cancel. If the
// connection fails for another reason and the DELETE does not reach the
// server (network error, stateless server, or ErrSessionMissing), the stream
// goroutine and its HTTP connection outlive ClientSession.Close.
func TestTLA_MCPSDK6_CallStreamOutlivesClose(t *testing.T) {
	t.Skip("TLA finding MCPSDK-6: not fixed")
	setReconnectDelay(t, time.Millisecond)
	s := newTLAStreamable(t, nil, 1)
	defer close(s.release)
	res := make(chan error, 1)
	go func() {
		_, err := s.cs.CallTool(context.Background(), &CallToolParams{Name: "t"})
		res <- err
	}()
	<-s.sent1
	time.Sleep(50 * time.Millisecond)
	body := s.rt.lastSSE()
	if body == nil {
		t.Fatal("no SSE body recorded")
	}
	s.rt.failGET.Store(true)
	s.rt.failDELETE.Store(true)
	// Break the standalone GET stream to fail the connection.
	s.cs.mcpConn.(*streamableClientConn).failConnection(errors.New("tla: other stream failed"))
	select {
	case <-res:
	case <-time.After(5 * time.Second):
		t.Fatal("CallTool did not return after connection failure")
	}
	s.cs.Close()
	time.Sleep(500 * time.Millisecond)
	if !body.closed.Load() {
		t.Fatal("call stream body still open after ClientSession.Close")
	}
}
