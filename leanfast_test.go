//go:build linux

package leanfast

import (
	"bufio"
	"context"
	"encoding/json"
	"net"
	"os"
	"path/filepath"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/memgate"
	"github.com/orbitingflea/lean-fast/internal/tickets"
)

func TestAcquireExecMemgateRespectsBudgetAtLoopTop(t *testing.T) {
	t.Cleanup(memgate.SetScopeProbeForTest("/bin/false", true))
	sockDir, err := os.MkdirTemp("", "lfexec")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.RemoveAll(sockDir) })
	sock := filepath.Join(sockDir, "memgated.sock")
	ln, err := net.Listen("unix", sock)
	if err != nil {
		t.Fatal(err)
	}
	const (
		maxClaim = int64(4096) * bytesPerMiB
		budget   = 500 * time.Millisecond
	)
	var claims atomic.Int32
	firstReleased := make(chan struct{})
	budgetDeadline := make(chan time.Time, 1)
	var releaseOnce sync.Once
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		for {
			conn, err := ln.Accept()
			if err != nil {
				return
			}
			wg.Add(1)
			go func(c net.Conn) {
				defer wg.Done()
				defer c.Close()
				r := bufio.NewReader(c)
				line, err := r.ReadBytes('\n')
				var msg struct {
					Op  string `json:"op"`
					Mem int64  `json:"mem"`
				}
				if err != nil || json.Unmarshal(line, &msg) != nil {
					return
				}
				if msg.Op == "status" {
					_, _ = c.Write([]byte(`{"mem_total":8589934592,"mem_available":6442450944,"reserve":1073741824,"max_claim":4294967296,"unused_claims":0}` + "\n"))
					return
				}
				if msg.Mem > maxClaim {
					_, _ = c.Write([]byte(`{"event":"refused","max_claim":4294967296,"reserve":1073741824}` + "\n"))
					return
				}
				switch claims.Add(1) {
				case 1:
					_, _ = c.Write([]byte("{\"event\":\"admitted\"}\n"))
					_, _ = r.ReadByte()
					releaseOnce.Do(func() { close(firstReleased) })
				case 2:
					if d := time.Until(<-budgetDeadline); d > 0 {
						time.Sleep(d)
					}
					_, _ = c.Write([]byte("{\"event\":\"queued\"}\n"))
				default:
					_, _ = c.Write([]byte("{\"event\":\"admitted\"}\n"))
					_, _ = r.ReadByte()
				}
			}(conn)
		}
	}()
	t.Cleanup(func() { _ = ln.Close(); wg.Wait() })

	ctx, cacheDir := context.Background(), t.TempDir()
	mg := memgate.Discover(ctx, []string{memgate.EnvSocket + "=" + sock})
	if mg == nil {
		t.Fatal("Discover returned nil")
	}
	session, _, f := tickets.AcquireSession(ctx, cacheDir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession: %+v", f)
	}
	go func() { <-firstReleased; _ = session.Release() }()

	budgetDeadline <- time.Now().Add(budget + 25*time.Millisecond)
	_, release, fail := acquireExecMemgate(ctx, cacheDir, budget, mg, 128*bytesPerMiB, "test", true)
	if release != nil {
		release()
	}
	if fail == nil || fail.Kind != abstract.ErrQueueTimedOut || !fail.Retryable || claims.Load() != 2 {
		t.Fatalf("fail=%+v claims=%d, want retryable ErrQueueTimedOut and 2 claims", fail, claims.Load())
	}
}

func TestAcquireExecMemgateSharedCoordinatesWithExclusiveAndStatus(t *testing.T) {
	t.Cleanup(memgate.SetScopeProbeForTest("/bin/false", true))
	sockDir, err := os.MkdirTemp("", "lfexecshared")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = os.RemoveAll(sockDir) })
	sock := filepath.Join(sockDir, "memgated.sock")
	ln, err := net.Listen("unix", sock)
	if err != nil {
		t.Fatal(err)
	}
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		for {
			conn, err := ln.Accept()
			if err != nil {
				return
			}
			wg.Add(1)
			go func(c net.Conn) {
				defer wg.Done()
				defer c.Close()
				r := bufio.NewReader(c)
				line, err := r.ReadBytes('\n')
				var msg struct {
					Op  string `json:"op"`
					Mem int64  `json:"mem"`
				}
				if err != nil || json.Unmarshal(line, &msg) != nil {
					return
				}
				if msg.Op == "status" {
					_, _ = c.Write([]byte(`{"mem_total":8589934592,"mem_available":6442450944,"reserve":1073741824,"max_claim":4294967296,"unused_claims":0}` + "\n"))
					return
				}
				if msg.Mem > int64(4096)*bytesPerMiB {
					_, _ = c.Write([]byte(`{"event":"refused","max_claim":4294967296,"reserve":1073741824}` + "\n"))
					return
				}
				_, _ = c.Write([]byte("{\"event\":\"admitted\"}\n"))
				_, _ = r.ReadByte()
			}(conn)
		}
	}()
	t.Cleanup(func() { _ = ln.Close(); wg.Wait() })

	ctx, cacheDir := context.Background(), t.TempDir()
	mg := memgate.Discover(ctx, []string{memgate.EnvSocket + "=" + sock})
	if mg == nil {
		t.Fatal("Discover returned nil")
	}

	session, _, f := tickets.AcquireSession(ctx, cacheDir, time.Second)
	if f != nil {
		t.Fatalf("AcquireSession: %+v", f)
	}
	defer func() { _ = session.Release() }()

	_, relShared, fail := acquireExecMemgate(ctx, cacheDir, time.Second, mg, 128*bytesPerMiB, "shared", false)
	if fail != nil {
		t.Fatalf("shared acquireExecMemgate failed with active session: %+v", fail)
	}
	snap, err := tickets.Inspect(cacheDir)
	if err != nil || snap.ActiveExecs != 1 || snap.ReservedRamMiB != 0 || snap.ExclusiveActive {
		relShared()
		t.Fatalf("Inspect=%+v err=%v, want active_execs=1 reserved=0 exclusive=false", snap, err)
	}

	_, relExclBlocked, exclFail := acquireExecMemgate(ctx, cacheDir, 80*time.Millisecond, mg, 128*bytesPerMiB, "excl", true)
	if relExclBlocked != nil {
		relExclBlocked()
	}
	if exclFail == nil || exclFail.Kind != abstract.ErrQueueTimedOut {
		relShared()
		t.Fatalf("exclusive acquire while shared active = %+v, want ErrQueueTimedOut", exclFail)
	}

	relShared()
	_ = session.Release()

	exclLease, _, f := tickets.AcquireExclusive(ctx, cacheDir, time.Second)
	if f != nil {
		t.Fatalf("AcquireExclusive: %+v", f)
	}
	defer func() { _ = exclLease.Release() }()

	_, relSharedBlocked, sharedFail := acquireExecMemgate(ctx, cacheDir, 80*time.Millisecond, mg, 128*bytesPerMiB, "shared-blocked", false)
	if relSharedBlocked != nil {
		relSharedBlocked()
	}
	if sharedFail == nil || sharedFail.Kind != abstract.ErrQueueTimedOut {
		t.Fatalf("shared acquire while exclusive active = %+v, want ErrQueueTimedOut", sharedFail)
	}
}
