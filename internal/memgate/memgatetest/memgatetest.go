// Package memgatetest provides an in-process fake memgated and a fake
// systemd-run for tests of memgate clients.
package memgatetest

import (
	"bufio"
	"encoding/json"
	"math"
	"net"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/memgate"
)

var unitRE = regexp.MustCompile(`^[a-z][a-z0-9-]{0,31}-[0-9]+-[0-9a-f]{8}\.scope$`)

// Claim records one claim request the fake daemon received.
type Claim struct {
	Mem  int64
	Unit string
	Name string
	At   time.Time
}

// Daemon is a FIFO fake memgated. Like memgated, it hangs up on a claim whose
// unit name it rejects, refuses claims above Budget.MaxClaim without queuing
// them, and admits the queue head while the sum of running claims plus the head
// claim stays within its capacity.
type Daemon struct {
	Path string

	ln       net.Listener
	mu       sync.Mutex
	budget   memgate.Budget
	capacity int64
	hangup   bool
	unitRE   *regexp.Regexp
	queue    []*conn
	running  map[*conn]bool
	claims   []Claim
	released []string
	wg       sync.WaitGroup
}

type conn struct {
	c     net.Conn
	claim Claim
}

// Start listens on a fresh socket under the temp dir and serves until the test
// ends. Capacity starts unlimited.
func Start(t testing.TB, b memgate.Budget) *Daemon {
	t.Helper()
	dir, err := os.MkdirTemp("", "lfmg")
	if err != nil {
		t.Fatalf("memgatetest: temp dir: %v", err)
	}
	path := filepath.Join(dir, "memgated.sock")
	ln, err := net.Listen("unix", path)
	if err != nil {
		_ = os.RemoveAll(dir)
		t.Fatalf("memgatetest: listen: %v", err)
	}
	d := &Daemon{Path: path, ln: ln, budget: b, capacity: math.MaxInt64, unitRE: unitRE, running: map[*conn]bool{}}
	d.wg.Add(1)
	go d.accept()
	t.Cleanup(func() {
		_ = ln.Close()
		d.mu.Lock()
		for _, c := range d.queue {
			_ = c.c.Close()
		}
		for c := range d.running {
			_ = c.c.Close()
		}
		d.mu.Unlock()
		d.wg.Wait()
		_ = os.RemoveAll(dir)
	})
	return d
}

// SetCapacity changes the admission capacity in bytes and admits what fits.
func (d *Daemon) SetCapacity(n int64) {
	d.mu.Lock()
	d.capacity = n
	d.scheduleLocked()
	d.mu.Unlock()
}

// SetHangup makes the daemon close every later claim connection without a
// reply.
func (d *Daemon) SetHangup(v bool) {
	d.mu.Lock()
	d.hangup = v
	d.mu.Unlock()
}

// SetUnitRE replaces the pattern of unit names the daemon accepts, for
// example to act as an older memgated that accepts only memrun-* units.
func (d *Daemon) SetUnitRE(re *regexp.Regexp) {
	d.mu.Lock()
	d.unitRE = re
	d.mu.Unlock()
}

// Claims returns every claim received and not refused so far, in arrival
// order.
func (d *Daemon) Claims() []Claim {
	d.mu.Lock()
	defer d.mu.Unlock()
	return append([]Claim(nil), d.claims...)
}

// Released returns the units whose admitted claims were released, in order.
func (d *Daemon) Released() []string {
	d.mu.Lock()
	defer d.mu.Unlock()
	return append([]string(nil), d.released...)
}

// Queued returns the number of claims waiting for admission.
func (d *Daemon) Queued() int {
	d.mu.Lock()
	defer d.mu.Unlock()
	return len(d.queue)
}

// WaitFor polls cond until it holds or the timeout passes.
func WaitFor(t testing.TB, timeout time.Duration, what string, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("memgatetest: timed out waiting for %s", what)
		}
		time.Sleep(5 * time.Millisecond)
	}
}

func (d *Daemon) accept() {
	defer d.wg.Done()
	for {
		c, err := d.ln.Accept()
		if err != nil {
			return
		}
		d.wg.Add(1)
		go d.serve(c)
	}
}

func (d *Daemon) serve(nc net.Conn) {
	defer d.wg.Done()
	defer nc.Close()
	r := bufio.NewReader(nc)
	line, err := r.ReadBytes('\n')
	if err != nil {
		return
	}
	var msg struct {
		Op   string `json:"op"`
		Mem  *int64 `json:"mem"`
		Unit string `json:"unit"`
		Name string `json:"name"`
	}
	if json.Unmarshal(line, &msg) != nil {
		return
	}
	if msg.Op == "status" {
		d.mu.Lock()
		b := d.budget
		d.mu.Unlock()
		out, _ := json.Marshal(b)
		_, _ = nc.Write(append(out, '\n'))
		return
	}
	d.mu.Lock()
	re := d.unitRE
	d.mu.Unlock()
	if msg.Op != "claim" || msg.Mem == nil || *msg.Mem < memgate.MinClaim || !re.MatchString(msg.Unit) {
		return
	}
	c := &conn{c: nc, claim: Claim{Mem: *msg.Mem, Unit: msg.Unit, Name: msg.Name, At: time.Now()}}
	d.mu.Lock()
	if b := d.budget; !d.hangup && c.claim.Mem > b.MaxClaim {
		d.mu.Unlock()
		out, _ := json.Marshal(map[string]any{"event": "refused", "max_claim": b.MaxClaim, "reserve": b.Reserve})
		_, _ = nc.Write(append(out, '\n'))
		return
	}
	d.claims = append(d.claims, c.claim)
	if d.hangup {
		d.mu.Unlock()
		return
	}
	d.queue = append(d.queue, c)
	d.scheduleLocked()
	if !d.running[c] {
		out, _ := json.Marshal(map[string]any{"event": "queued", "position": len(d.queue)})
		_, _ = nc.Write(append(out, '\n'))
	}
	d.mu.Unlock()

	// Hold the claim until the client closes the connection.
	buf := make([]byte, 256)
	for {
		if _, err := nc.Read(buf); err != nil {
			break
		}
	}
	d.mu.Lock()
	for i, q := range d.queue {
		if q == c {
			d.queue = append(d.queue[:i], d.queue[i+1:]...)
			break
		}
	}
	if d.running[c] {
		delete(d.running, c)
		d.released = append(d.released, c.claim.Unit)
	}
	d.scheduleLocked()
	d.mu.Unlock()
}

func (d *Daemon) scheduleLocked() {
	for len(d.queue) > 0 {
		var used int64
		for c := range d.running {
			used += c.claim.Mem
		}
		head := d.queue[0]
		if used > d.capacity-head.claim.Mem {
			return
		}
		d.queue = d.queue[1:]
		if _, err := head.c.Write([]byte("{\"event\": \"admitted\"}\n")); err != nil {
			continue
		}
		d.running[head] = true
	}
}

// FakeJobCgroup makes memgate.InJob see this process inside the memgate.slice
// scope unit until the test ends. Callers still set MEMRUN_JOB=unit in the env
// they pass.
func FakeJobCgroup(t testing.TB, unit string) {
	t.Helper()
	p := filepath.Join(t.TempDir(), "cgroup")
	if err := os.WriteFile(p, []byte("0::/user.slice/user-1.slice/user@1.service/"+memgate.Slice+"/"+unit+"\n"), 0o600); err != nil {
		t.Fatalf("memgatetest: write cgroup file: %v", err)
	}
	t.Cleanup(memgate.SetSelfCgroupFileForTest(p))
}

// FakeSystemdRun writes a stand-in for systemd-run into dir. It appends its
// arguments, one per line followed by a "---" line, to the returned log file,
// then execs the command after "--" in place.
func FakeSystemdRun(t testing.TB, dir string) (bin, logPath string) {
	t.Helper()
	bin = filepath.Join(dir, "systemd-run")
	logPath = bin + ".log"
	script := "#!/bin/sh\n" +
		"{ printf '%s\\n' \"$@\"; echo ---; } >> \"$0.log\"\n" +
		// Like systemd-run --scope, apply -E assignments to the command.
		"while [ $# -gt 0 ]; do\n" +
		"  case \"$1\" in\n" +
		"    --) shift; exec \"$@\" ;;\n" +
		"    -E) export \"$2\"; shift 2 ;;\n" +
		"    *) shift ;;\n" +
		"  esac\n" +
		"done\n" +
		"exit 1\n"
	if err := os.WriteFile(bin, []byte(script), 0o755); err != nil {
		t.Fatalf("memgatetest: write fake systemd-run: %v", err)
	}
	return bin, logPath
}

// ReadRuns parses the fake systemd-run log into one argument list per run.
func ReadRuns(t testing.TB, logPath string) [][]string {
	t.Helper()
	data, err := os.ReadFile(logPath)
	if err != nil {
		if os.IsNotExist(err) {
			return nil
		}
		t.Fatalf("memgatetest: read %s: %v", logPath, err)
	}
	var runs [][]string
	var cur []string
	for _, line := range strings.Split(string(data), "\n") {
		if line == "---" {
			runs = append(runs, cur)
			cur = nil
			continue
		}
		if line != "" {
			cur = append(cur, line)
		}
	}
	return runs
}
