//go:build linux

package check

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/procutil"
)

func readProcStatusAnonBytes(pid int) (int64, bool) {
	if pid <= 0 {
		return 0, false
	}
	sc := procScratchPool.Get().(*procScratch)
	defer putProcScratch(sc)
	return sc.readStatusAnon(pid)
}

func readProcessGroupPIDs(pgid int) []int {
	if pgid <= 0 {
		return nil
	}
	sc := procScratchPool.Get().(*procScratch)
	defer putProcScratch(sc)
	return sc.appendGroupPIDs(nil, pgid)
}

func isPIDAlive(pid int) bool {
	data, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	if err != nil {
		return false
	}
	closeP := strings.LastIndexByte(string(data), ')')
	if closeP > 0 && closeP+2 < len(data) {
		state := strings.Fields(string(data[closeP+1:]))
		if len(state) > 0 && state[0] == "Z" {
			return false
		}
	}
	return true
}

func refParseProcKBLine(line string) int64 {
	fields := strings.Fields(line)
	if len(fields) < 2 {
		return 0
	}
	v, err := strconv.ParseInt(fields[1], 10, 64)
	if err != nil || v < 0 {
		return 0
	}
	return v * 1024
}

func refParseProcStatID(statLine string, fieldIdx int) (int, bool) {
	closeParen := strings.LastIndexByte(statLine, ')')
	if closeParen < 0 || closeParen+2 >= len(statLine) {
		return 0, false
	}
	fields := strings.Fields(statLine[closeParen+1:])
	if len(fields) <= fieldIdx {
		return 0, false
	}
	v, err := strconv.Atoi(fields[fieldIdx])
	if err != nil || v <= 0 {
		return 0, false
	}
	return v, true
}

func refReadProcChildren(pid int) []int {
	matches, err := filepath.Glob(filepath.Join("/proc", strconv.Itoa(pid), "task", "*", "children"))
	if err != nil || len(matches) == 0 {
		return nil
	}
	var out []int
	for _, p := range matches {
		data, rErr := os.ReadFile(p)
		if rErr != nil || len(data) == 0 {
			continue
		}
		for _, tok := range strings.Fields(string(data)) {
			if cp, pErr := strconv.Atoi(tok); pErr == nil && cp > 0 {
				out = append(out, cp)
			}
		}
	}
	return out
}

func refReadProcessGroupPIDs(pgid int) []int {
	if pgid <= 0 {
		return nil
	}
	ents, err := os.ReadDir("/proc")
	if err != nil {
		return nil
	}
	var out []int
	for _, ent := range ents {
		if !ent.IsDir() {
			continue
		}
		pid, err := strconv.Atoi(ent.Name())
		if err != nil || pid <= 0 {
			continue
		}
		raw, rErr := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
		if rErr != nil {
			continue
		}
		if pgrp, ok := refParseProcStatID(string(raw), procStatFieldPGRP); ok && pgrp == pgid {
			out = append(out, pid)
		}
	}
	return out
}

func TestParseProcParityEdgeCases(t *testing.T) {
	t.Parallel()
	kbLines := []string{
		"",
		"RssAnon:",
		"RssAnon:   ",
		"RssAnon:\t  4096 kB\n",
		"RssAnon: 12 kB\r\n",
		"RssAnon: 42",
		"RssAnon: 0 kB",
		"RssAnon: -1 kB",
		"RssAnon: +16 kB",
		"RssAnon:123 kB",
		"RssAnon: 99999999999999999999999 kB",
		"  RssAnon:   7 kB",
	}
	for _, line := range kbLines {
		got, want := parseProcKBLine(line), refParseProcKBLine(line)
		if got != want {
			t.Fatalf("parseProcKBLine(%q) = %d, want %d", line, got, want)
		}
	}

	statLines := []string{
		"",
		"1234 (broken",
		"1234 (ok)",
		"1234 (ok) ",
		"1234 (ok) S 1",
		"1234 (ok) S 1 0 1",
		"1234 (ok) S 1 -5 1",
		"1234 (ok) S 1 abc 1",
		"1234 (ok) S 1 555",
		"1234 (ok)S 1 555 1\n",
		"5678 ((a ) b)) S 42 555 42 0 -1\n",
		"5678 (((()))) R\t42\t999\t42\n",
		"5678 (a\n) b) S 1 777 1 0 -1\n",
	}
	for _, line := range statLines {
		for _, fieldIdx := range []int{procStatFieldPPID, procStatFieldPGRP} {
			got, gotOK := parseProcStatID(line, fieldIdx)
			want, wantOK := refParseProcStatID(line, fieldIdx)
			if got != want || gotOK != wantOK {
				t.Fatalf("parseProcStatID(%q, %d) = (%d, %v), want (%d, %v)", line, fieldIdx, got, gotOK, want, wantOK)
			}
		}
	}
}

func TestReadProcStatusAnonFromFDEdgeCases(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	cases := []struct {
		name    string
		content string
		bufSize int
		want    int64
		wantOK  bool
	}{
		{
			name:    "first_line",
			content: "RssAnon:\t  256 kB\nVmRSS:\t512 kB\n",
			bufSize: 64,
			want:    256 * 1024,
			wantOK:  true,
		},
		{
			name:    "missing_rssanon_exists",
			content: "Name:\tkthreadd\nState:\tS (sleeping)\n",
			bufSize: 64,
			want:    0,
			wantOK:  true,
		},
		{
			name:    "empty_file",
			content: "",
			bufSize: 64,
			want:    0,
			wantOK:  true,
		},
		{
			name:    "no_trailing_newline",
			content: "Name:\tproc\nRssAnon:\t  128 kB",
			bufSize: 64,
			want:    128 * 1024,
			wantOK:  true,
		},
		{
			name:    "straddles_exact_buf_boundary",
			content: "01234567890\nRssAnon:\t  512 kB\nRssFile:\t1 kB\n",
			bufSize: 16, // byte 12..16 is "RssA", rest in next read
			want:    512 * 1024,
			wantOK:  true,
		},
		{
			name:    "false_prefix_ignored",
			content: "FooRssAnon:\t9999 kB\nRssAnon:\t64 kB\n",
			bufSize: 128,
			want:    64 * 1024,
			wantOK:  true,
		},
		{
			name:    "large_status_beyond_4k",
			content: "Groups:\t" + strings.Repeat("1000 ", 1200) + "\nRssAnon:\t  1024 kB\n",
			bufSize: 256,
			want:    1024 * 1024,
			wantOK:  true,
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			p := filepath.Join(dir, tc.name)
			if err := os.WriteFile(p, []byte(tc.content), 0o600); err != nil {
				t.Fatal(err)
			}
			f, err := os.Open(p)
			if err != nil {
				t.Fatal(err)
			}
			defer f.Close()
			buf := make([]byte, tc.bufSize)
			got, ok := readProcStatusAnonFromFD(int(f.Fd()), buf)
			if got != tc.want || ok != tc.wantOK {
				t.Fatalf("readProcStatusAnonFromFD = (%d, %v), want (%d, %v)", got, ok, tc.want, tc.wantOK)
			}
		})
	}

	// Closed FD must return (0, false).
	p := filepath.Join(dir, "closed")
	if err := os.WriteFile(p, []byte("RssAnon: 1 kB\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	f, err := os.Open(p)
	if err != nil {
		t.Fatal(err)
	}
	fd := int(f.Fd())
	_ = f.Close()
	if got, ok := readProcStatusAnonFromFD(fd, make([]byte, 64)); ok || got != 0 {
		t.Fatalf("closed fd = (%d, %v), want (0, false)", got, ok)
	}

	// Invalid / vanished PIDs.
	for _, pid := range []int{-1, 0, 999999999} {
		if got, ok := readProcStatusAnonBytes(pid); ok || got != 0 {
			t.Fatalf("readProcStatusAnonBytes(%d) = (%d, %v), want (0, false)", pid, got, ok)
		}
		if ch := readProcChildren(pid); len(ch) != 0 {
			t.Fatalf("readProcChildren(%d) = %v, want empty", pid, ch)
		}
		if v := readProcessTreeAnonBytesWithGroup(pid, pid, true); v != 0 {
			t.Fatalf("readProcessTreeAnonBytesWithGroup(%d) = %d, want 0", pid, v)
		}
	}
}

func TestReadProcFDShortAndLong(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	longLine := "1234 (" + strings.Repeat("x", 100) + ") S 1 555 " + strings.Repeat("0 ", 600) + "\n"
	p := filepath.Join(dir, "long_stat")
	if err := os.WriteFile(p, []byte(longLine), 0o600); err != nil {
		t.Fatal(err)
	}
	f, err := os.Open(p)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	raw, ok := readProcFD(int(f.Fd()), make([]byte, 64), 0, true)
	if !ok || string(raw) != longLine {
		t.Fatalf("readProcFD long = (len=%d, ok=%v), want len=%d", len(raw), ok, len(longLine))
	}
	if pgrp, pOK := parseProcStatID(string(raw), procStatFieldPGRP); !pOK || pgrp != 555 {
		t.Fatalf("parseProcStatID(long, pgrp) = (%d, %v), want (555, true)", pgrp, pOK)
	}
}

func TestProcLinuxHelperProcess(t *testing.T) {
	if os.Getenv("LEAN_FAST_PROC_HELPER") != "1" {
		return
	}
	if comm := os.Getenv("LEAN_FAST_PROC_HELPER_COMM"); comm != "" {
		// Write to /proc/<pid>/comm so the thread-group leader's comm (shown in
		// /proc/<pid>/stat) is updated even when this goroutine runs on a non-main M.
		_ = os.WriteFile(fmt.Sprintf("/proc/%d/comm", os.Getpid()), []byte(comm), 0)
	}
	threads, _ := strconv.Atoi(os.Getenv("LEAN_FAST_PROC_HELPER_THREADS"))
	if threads > 1 {
		ready := make(chan struct{}, threads-1)
		for i := 0; i < threads-1; i++ {
			go func() {
				runtime.LockOSThread()
				ready <- struct{}{}
				select {}
			}()
		}
		for i := 0; i < threads-1; i++ {
			<-ready
		}
	}
	children, _ := strconv.Atoi(os.Getenv("LEAN_FAST_PROC_HELPER_CHILDREN"))
	var cmds []*exec.Cmd
	for i := 0; i < children; i++ {
		c := exec.Command("sleep", "60")
		if err := c.Start(); err == nil {
			cmds = append(cmds, c)
		}
	}
	_, _ = os.Stdout.Write([]byte("R\n"))
	var b [1]byte
	_, _ = os.Stdin.Read(b[:])
	for _, c := range cmds {
		_ = c.Process.Kill()
		_ = c.Wait()
	}
	os.Exit(0)
}

func spawnProcLinuxHelper(t *testing.T, threads, children int, comm string) (pid, pgid int, cleanup func()) {
	t.Helper()
	cmd := exec.Command(os.Args[0], "-test.run=^TestProcLinuxHelperProcess$")
	procutil.ConfigureChildProc(cmd)
	cmd.Env = append(os.Environ(),
		"LEAN_FAST_PROC_HELPER=1",
		fmt.Sprintf("LEAN_FAST_PROC_HELPER_THREADS=%d", threads),
		fmt.Sprintf("LEAN_FAST_PROC_HELPER_CHILDREN=%d", children),
		"LEAN_FAST_PROC_HELPER_COMM="+comm,
	)
	stdin, err := cmd.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	ready := make(chan error, 1)
	go func() {
		var b [2]byte
		_, rErr := stdout.Read(b[:])
		ready <- rErr
	}()
	select {
	case err := <-ready:
		if err != nil {
			_ = killPGID(cmd.Process.Pid, cmd.Process.Pid)
			_ = cmd.Wait()
			t.Fatalf("helper failed to start: %v", err)
		}
	case <-time.After(10 * time.Second):
		_ = killPGID(cmd.Process.Pid, cmd.Process.Pid)
		_ = cmd.Wait()
		t.Fatalf("helper timed out")
	}
	pid = cmd.Process.Pid
	pgid = pid
	var once sync.Once
	return pid, pgid, func() {
		once.Do(func() {
			_ = stdin.Close()
			_ = killPGID(pgid, pid)
			_ = cmd.Wait()
		})
	}
}

func TestProcLinuxLiveParityAndBadConditions(t *testing.T) {
	if _, ok := readProcStatusAnonBytes(os.Getpid()); !ok {
		t.Fatalf("expected /proc/%d/status to be readable on Linux", os.Getpid())
	}

	// Spawn a 36-thread helper with weird comm "(a ) b)" and 2 child processes.
	pid, pgid, cleanup := spawnProcLinuxHelper(t, 36, 2, "(a ) b)")
	defer cleanup()

	// Verify /proc/<pid>/stat actually contains the weird comm.
	statRaw, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	if err != nil {
		t.Fatalf("read helper stat: %v", err)
	}
	if !strings.Contains(string(statRaw), "((a ) b))") {
		t.Fatalf("expected weird comm in stat, got %q", string(statRaw))
	}

	// Differential parity: readProcChildren across 36+ threads.
	gotChildren := readProcChildren(pid)
	wantChildren := refReadProcChildren(pid)
	slices.Sort(gotChildren)
	slices.Sort(wantChildren)
	if len(gotChildren) < 2 || !slices.Equal(gotChildren, wantChildren) {
		t.Fatalf("readProcChildren(%d) = %v, want %v", pid, gotChildren, wantChildren)
	}

	// Differential parity: readProcessGroupPIDs with weird comm "(a ) b)".
	gotGroup := readProcessGroupPIDs(pgid)
	wantGroup := refReadProcessGroupPIDs(pgid)
	slices.Sort(gotGroup)
	slices.Sort(wantGroup)
	if len(gotGroup) < 3 || !slices.Contains(gotGroup, pid) || !slices.Equal(gotGroup, wantGroup) {
		t.Fatalf("readProcessGroupPIDs(%d) = %v, want %v", pgid, gotGroup, wantGroup)
	}

	// Tree RssAnon reads (both scanGroup=false and scanGroup=true).
	if v := readProcessTreeAnonBytesWithGroup(pid, pgid, false); v <= 0 {
		t.Fatalf("readProcessTreeAnonBytesWithGroup(scanGroup=false) = %d, want >0", v)
	}
	if v := readProcessTreeAnonBytesWithGroup(pid, pgid, true); v <= 0 {
		t.Fatalf("readProcessTreeAnonBytesWithGroup(scanGroup=true) = %d, want >0", v)
	}

	// Concurrent reads to exercise procScratchPool under -race.
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for i := 0; i < 10; i++ {
				_, _ = readProcStatusAnonBytes(pid)
				_ = readProcChildren(pid)
				_ = readProcessTreeAnonBytesWithGroup(pid, pgid, i%5 == 0)
				if id == 0 && i == 0 {
					_ = readProcessGroupPIDs(pgid)
				}
			}
		}(g)
	}
	wg.Wait()

	// Tear down helper and verify vanished/reaped PID handling.
	cleanup()
	if anon, ok := readProcStatusAnonBytes(pid); ok || anon != 0 {
		t.Fatalf("vanished pid status = (%d, %v), want (0, false)", anon, ok)
	}
	if ch := readProcChildren(pid); len(ch) != 0 {
		t.Fatalf("vanished pid children = %v, want empty", ch)
	}
	if v := readProcessTreeAnonBytesWithGroup(pid, pgid, true); v != 0 {
		t.Fatalf("vanished pid tree anon = %d, want 0", v)
	}
}

func TestWaitWorkerAndSweepStopsWatchdogBeforeReap(t *testing.T) {
	cmd := exec.Command("sh", "-c", "sleep 0.05")
	procutil.ConfigureChildProc(cmd)
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	pid, monExited := cmd.Process.Pid, make(chan struct{})
	var mu sync.Mutex
	var reaped, sampledAfterReap, statExistedBeforeReap bool
	mon := startMemWatchdog(pid, pid, 0, 2*time.Millisecond, func(p, _ int) int64 {
		mu.Lock()
		sampledAfterReap = sampledAfterReap || reaped
		mu.Unlock()
		v, _ := readProcStatusAnonBytes(p)
		return v
	}, killPGID, monExited)
	_ = procutil.WaitAndSweep(cmd, pid, pid, func() {
		_, err := os.Stat(fmt.Sprintf("/proc/%d/stat", pid))
		statExistedBeforeReap = err == nil
		close(monExited)
		_, _ = mon.stop(false)
		mu.Lock()
		reaped = true
		mu.Unlock()
	})
	if !statExistedBeforeReap || sampledAfterReap {
		t.Fatalf("statExistedBeforeReap=%v sampledAfterReap=%v", statExistedBeforeReap, sampledAfterReap)
	}
}

func TestWaitAndSweepHoldsReapUntilConcurrentFinalSampleCompletes(t *testing.T) {
	cmd := exec.Command("cat")
	procutil.ConfigureChildProc(cmd)
	stdin, err := cmd.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	pid := cmd.Process.Pid
	monExited := make(chan struct{})
	inFinalSample := make(chan struct{})
	var calls atomic.Int32
	var statExistsAfterExit atomic.Bool

	mon := startMemWatchdog(pid, pid, 0, time.Hour, func(p, _ int) int64 {
		if calls.Add(1) == 1 {
			return 1024
		}
		close(inFinalSample)
		<-monExited
		time.Sleep(30 * time.Millisecond)
		_, statErr := os.Stat(fmt.Sprintf("/proc/%d/stat", p))
		statExistsAfterExit.Store(statErr == nil)
		return 2048
	}, killPGID, monExited)

	waitDone := make(chan error, 1)
	go func() {
		waitDone <- procutil.WaitAndSweep(cmd, pid, pid, func() {
			close(monExited)
			_, _ = mon.stop(false)
		})
	}()

	stopDone := make(chan int64, 1)
	go func() {
		peak, _ := mon.stop(true)
		stopDone <- peak
	}()

	<-inFinalSample
	_ = stdin.Close()
	peak := <-stopDone
	if err := <-waitDone; err != nil {
		t.Fatalf("WaitAndSweep error: %v", err)
	}
	if !statExistsAfterExit.Load() {
		t.Fatal("child PID was reaped before concurrent stop(true) final sample completed")
	}
	if peak != 2048 {
		t.Fatalf("peak = %d, want 2048", peak)
	}
}

func spawnSeparateGroupTree(t *testing.T) (leaderCmd *exec.Cmd, leaderPID int, childGuard, grandGuard *testPIDGuard, waitDone <-chan struct{}) {
	t.Helper()
	if _, err := exec.LookPath("setsid"); err != nil {
		t.Skip("setsid not available")
	}
	dir := t.TempDir()
	childPIDFile := filepath.Join(dir, "child.pid")
	grandPIDFile := filepath.Join(dir, "grand.pid")
	readyFile := filepath.Join(dir, "ready")
	childGuard = registerPIDCleanup(t, childPIDFile)
	grandGuard = registerPIDCleanup(t, grandPIDFile)

	cmd := exec.Command("sh", "-c", `
		setsid sh -c '
			sh -c "cat /proc/\$\$/stat > \"\$1.tmp\" && mv \"\$1.tmp\" \"\$1\" && exec sleep 30" _ "$2" &
			cat /proc/$$/stat > "$1.tmp" && mv "$1.tmp" "$1"
			exec sleep 30
		' _ "$1" "$2" &
		while [ ! -f "$1" ] || [ ! -f "$2" ]; do sleep 0.01; done
		: > "$3"
		exec sleep 30
	`, "_", childPIDFile, grandPIDFile, readyFile)
	procutil.ConfigureChildProc(cmd)
	if err := cmd.Start(); err != nil {
		t.Fatalf("start leader: %v", err)
	}
	done := make(chan struct{})
	go func() {
		_ = cmd.Wait()
		close(done)
	}()
	t.Cleanup(func() {
		select {
		case <-done:
			return
		default:
		}
		_ = killProcessTreeProc(cmd.Process.Pid, os.Getpid(), -1, false, false)
		_ = cmd.Process.Kill()
		select {
		case <-done:
		case <-time.After(time.Second):
		}
	})

	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if _, err := os.Stat(readyFile); err == nil {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if _, err := os.Stat(readyFile); err != nil {
		t.Fatalf("timed out waiting for process tree ready")
	}
	childPID, ok := readPIDFile(childPIDFile)
	if !ok {
		t.Fatal("missing child pid")
	}
	grandPID, ok := readPIDFile(grandPIDFile)
	if !ok {
		t.Fatal("missing grandchild pid")
	}
	if ppid, _, start, ok := readProcStatDetails(childPID); !ok || ppid != cmd.Process.Pid {
		t.Fatalf("child %d unexpected stat (ppid=%d want=%d ok=%v)", childPID, ppid, cmd.Process.Pid, ok)
	} else {
		childGuard.record(childPID, start)
	}
	if ppid, _, start, ok := readProcStatDetails(grandPID); !ok || ppid != childPID {
		t.Fatalf("grandchild %d unexpected stat (ppid=%d want=%d ok=%v)", grandPID, ppid, childPID, ok)
	} else {
		grandGuard.record(grandPID, start)
	}
	return cmd, cmd.Process.Pid, childGuard, grandGuard, done
}

func TestKillProcessTreePidfdFallbackOnENOSYSAndEPERM(t *testing.T) {
	cases := []struct {
		name       string
		openErr    error
		sendSigErr error
	}{
		{name: "open_enosys", openErr: syscall.ENOSYS},
		{name: "open_eperm", openErr: syscall.EPERM},
		{name: "send_signal_enosys", sendSigErr: syscall.ENOSYS},
		{name: "send_signal_eperm", sendSigErr: syscall.EPERM},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			origOpen, origSig, origClose := pidfdOpenFn, pidfdSendSignalFn, pidfdCloseFn
			var openFDs atomic.Int32
			pidfdOpenFn = func(pid int) (int, error) {
				if tc.openErr != nil {
					return -1, tc.openErr
				}
				fd, err := origOpen(pid)
				if err == nil {
					openFDs.Add(1)
				}
				return fd, err
			}
			pidfdSendSignalFn = func(fd int, sig syscall.Signal) error {
				if tc.sendSigErr != nil {
					return tc.sendSigErr
				}
				return origSig(fd, sig)
			}
			pidfdCloseFn = func(fd int) error {
				openFDs.Add(-1)
				return origClose(fd)
			}
			t.Cleanup(func() {
				pidfdOpenFn, pidfdSendSignalFn, pidfdCloseFn = origOpen, origSig, origClose
			})

			_, leaderPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)
			if err := killPGID(0, leaderPID); err != nil {
				t.Fatalf("killPGID(0, %d) returned error: %v", leaderPID, err)
			}
			select {
			case <-done:
			case <-time.After(3 * time.Second):
				t.Fatalf("leader %d did not exit after fallback kill", leaderPID)
			}
			grandGuard.assertDead(t)
			childGuard.assertDead(t)
			if got := openFDs.Load(); got != 0 {
				t.Fatalf("leaked %d pidfds after fallback", got)
			}
		})
	}
}

func TestKillProcessTreeBoundedPidfdAndEMFILEFallback(t *testing.T) {
	t.Run("bounded_open_fds_across_wide_fanout", func(t *testing.T) {
		origOpen, origClose := pidfdOpenFn, pidfdCloseFn
		var curOpen, peakOpen atomic.Int32
		pidfdOpenFn = func(pid int) (int, error) {
			fd, err := origOpen(pid)
			if err == nil {
				n := curOpen.Add(1)
				for {
					prev := peakOpen.Load()
					if n <= prev || peakOpen.CompareAndSwap(prev, n) {
						break
					}
				}
			}
			return fd, err
		}
		pidfdCloseFn = func(fd int) error {
			curOpen.Add(-1)
			return origClose(fd)
		}
		t.Cleanup(func() {
			pidfdOpenFn, pidfdCloseFn = origOpen, origClose
		})

		pid, pgid, cleanup := spawnProcLinuxHelper(t, 1, 6, "fanout-test")
		defer cleanup()
		children := readProcChildren(pid)
		if len(children) < 6 {
			t.Fatalf("expected >= 6 children, got %d", len(children))
		}
		if err := killProcessTree(pid); err != nil {
			t.Fatalf("killProcessTree(%d) error: %v", pid, err)
		}
		if got := curOpen.Load(); got != 0 {
			t.Fatalf("leaked %d pidfds", got)
		}
		if peak := peakOpen.Load(); peak > 2 {
			t.Fatalf("peak simultaneous pidfds = %d, want <= 2 for depth-1 fanout of %d children", peak, len(children))
		}
		deadline := time.Now().Add(3 * time.Second)
		for _, c := range children {
			for time.Now().Before(deadline) && isPIDAlive(c) {
				time.Sleep(10 * time.Millisecond)
			}
			if isPIDAlive(c) {
				t.Fatalf("child %d survived killProcessTree", c)
			}
		}
		_ = pgid
	})

	for _, tc := range []struct {
		name         string
		failAfterNum int32
	}{
		{name: "emfile_on_root", failAfterNum: 0},
		{name: "emfile_on_child", failAfterNum: 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			origOpen, origClose := pidfdOpenFn, pidfdCloseFn
			var calls, openFDs atomic.Int32
			pidfdOpenFn = func(pid int) (int, error) {
				if calls.Add(1) > tc.failAfterNum {
					return -1, syscall.EMFILE
				}
				fd, err := origOpen(pid)
				if err == nil {
					openFDs.Add(1)
				}
				return fd, err
			}
			pidfdCloseFn = func(fd int) error {
				openFDs.Add(-1)
				return origClose(fd)
			}
			t.Cleanup(func() {
				pidfdOpenFn, pidfdCloseFn = origOpen, origClose
			})

			_, leaderPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)
			if err := killPGID(0, leaderPID); err != nil && !errors.Is(err, syscall.ESRCH) {
				t.Fatalf("killPGID(0, %d) returned error: %v", leaderPID, err)
			}
			select {
			case <-done:
			case <-time.After(3 * time.Second):
				t.Fatalf("leader %d did not exit after EMFILE fallback kill", leaderPID)
			}
			grandGuard.assertDead(t)
			childGuard.assertDead(t)
			if got := openFDs.Load(); got != 0 {
				t.Fatalf("leaked %d pidfds after EMFILE fallback", got)
			}
		})
	}
}

func TestPIDGuardCleanupWithoutRecord(t *testing.T) {
	if _, err := exec.LookPath("setsid"); err != nil {
		t.Skip("setsid not available")
	}
	pidFile := filepath.Join(t.TempDir(), "detached.pid")
	guard := registerPIDCleanup(t, pidFile)
	cmd := exec.Command("setsid", "-f", "sh", "-c", `cat /proc/$$/stat > "$1.tmp" && mv "$1.tmp" "$1" && exec sleep 30`, "_", pidFile)
	if err := cmd.Run(); err != nil {
		t.Fatalf("start detached child: %v", err)
	}
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if _, err := os.Stat(pidFile); err == nil {
			break
		}
		time.Sleep(10 * time.Millisecond)
	}
	if _, err := os.Stat(pidFile); err != nil {
		t.Fatalf("detached child did not write pid file")
	}
	guard.killBestEffort()
	guard.assertDead(t)
}

func TestKillProcessTreeFallbackDoesNotKillReusedPIDAfterRootReap(t *testing.T) {
	cases := []struct {
		name              string
		sendSigErrAtEntry error
	}{
		{name: "traversal_emfile_after_open"},
		{name: "send_signal_enosys_at_entry", sendSigErrAtEntry: syscall.ENOSYS},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			unrelatedCmd, unrelatedPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)

			shortCmd := exec.Command("true")
			if err := shortCmd.Start(); err != nil {
				t.Fatal(err)
			}
			reapedFD, err := pidfdOpen(shortCmd.Process.Pid)
			if err != nil {
				_ = shortCmd.Wait()
				t.Skipf("pidfd_open unavailable: %v", err)
			}
			if err := shortCmd.Wait(); err != nil {
				_ = syscall.Close(reapedFD)
				t.Fatal(err)
			}

			origOpen, origSig, origClose, origKill := pidfdOpenFn, pidfdSendSignalFn, pidfdCloseFn, killPIDFn
			var openCalls, sigCalls, killCalls atomic.Int32
			pidfdOpenFn = func(pid int) (int, error) {
				if openCalls.Add(1) == 1 && pid == unrelatedPID {
					return reapedFD, nil
				}
				return -1, syscall.EMFILE
			}
			pidfdSendSignalFn = func(fd int, sig syscall.Signal) error {
				if tc.sendSigErrAtEntry != nil {
					return tc.sendSigErrAtEntry
				}
				if fd == reapedFD && sig == 0 && sigCalls.Add(1) <= 2 {
					return nil
				}
				return origSig(fd, sig)
			}
			pidfdCloseFn = func(fd int) error {
				return origClose(fd)
			}
			killPIDFn = func(pid int, sig syscall.Signal) error {
				killCalls.Add(1)
				return origKill(pid, sig)
			}
			t.Cleanup(func() {
				pidfdOpenFn, pidfdSendSignalFn, pidfdCloseFn, killPIDFn = origOpen, origSig, origClose, origKill
			})

			err = killProcessTree(unrelatedPID)
			if !errors.Is(err, syscall.ESRCH) {
				t.Fatalf("killProcessTree(%d) = %v, want ESRCH", unrelatedPID, err)
			}
			if got := killCalls.Load(); got != 0 {
				t.Fatalf("fallback signaled %d processes after root pidfd was reaped", got)
			}
			select {
			case <-done:
				t.Fatalf("unrelated process %d exited after fallback", unrelatedPID)
			default:
			}
			if !isPIDAlive(unrelatedPID) {
				t.Fatalf("unrelated process %d was killed", unrelatedPID)
			}
			childPID, ok := readPIDFile(childGuard.pidFile)
			if !ok || !isPIDAlive(childPID) {
				t.Fatalf("unrelated child %d was killed", childPID)
			}
			grandPID, ok := readPIDFile(grandGuard.pidFile)
			if !ok || !isPIDAlive(grandPID) {
				t.Fatalf("unrelated grandchild %d was killed", grandPID)
			}
			_ = unrelatedCmd
		})
	}
}

func TestKillProcessTreeFallbackPropagatesDescendantKillError(t *testing.T) {
	_, leaderPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)
	childPID, ok := readPIDFile(childGuard.pidFile)
	if !ok {
		t.Fatal("missing child pid")
	}

	origOpen, origKill := pidfdOpenFn, killPIDFn
	pidfdOpenFn = func(int) (int, error) { return -1, syscall.ENOSYS }
	killPIDFn = func(pid int, sig syscall.Signal) error {
		if pid == childPID {
			return syscall.EPERM
		}
		return origKill(pid, sig)
	}
	t.Cleanup(func() {
		pidfdOpenFn, killPIDFn = origOpen, origKill
	})

	err := killPGID(leaderPID, leaderPID)
	if !errors.Is(err, syscall.EPERM) {
		t.Fatalf("killPGID returned %v, want EPERM for unkillable descendant %d", err, childPID)
	}
	select {
	case <-done:
	case <-time.After(3 * time.Second):
		t.Fatalf("leader %d did not exit", leaderPID)
	}
	grandGuard.assertDead(t)
	if !isPIDAlive(childPID) {
		t.Fatalf("expected child %d to remain alive when EPERM was injected", childPID)
	}
	childGuard.killBestEffort()
	childGuard.assertDead(t)
}

func TestKillProcessTreeUnderRealFDExhaustionHelper(t *testing.T) {
	if os.Getenv("LEAN_FAST_FD_EXHAUST_HELPER") != "1" {
		return
	}
	_, leaderPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)

	var lim syscall.Rlimit
	if err := syscall.Getrlimit(syscall.RLIMIT_NOFILE, &lim); err != nil {
		t.Fatalf("getrlimit: %v", err)
	}
	target := uint64(64)
	if lim.Cur > target {
		lim.Cur = target
		if err := syscall.Setrlimit(syscall.RLIMIT_NOFILE, &lim); err != nil {
			t.Fatalf("setrlimit: %v", err)
		}
	}
	var fillers []int
	for {
		fd, err := syscall.Open("/dev/null", syscall.O_RDONLY|syscall.O_CLOEXEC, 0)
		if err != nil {
			if errors.Is(err, syscall.EMFILE) {
				break
			}
			t.Fatalf("fill fds: %v", err)
		}
		fillers = append(fillers, fd)
	}

	killErr := killPGID(0, leaderPID)

	for _, fd := range fillers {
		_ = syscall.Close(fd)
	}
	if killErr != nil {
		t.Fatalf("killPGID(0, %d) under real EMFILE returned error: %v", leaderPID, killErr)
	}
	select {
	case <-done:
	case <-time.After(3 * time.Second):
		t.Fatalf("leader %d did not exit under real EMFILE", leaderPID)
	}
	grandGuard.assertDead(t)
	childGuard.assertDead(t)
}

func TestKillProcessTreeUnderRealFDExhaustion(t *testing.T) {
	if _, err := exec.LookPath("setsid"); err != nil {
		t.Skip("setsid not available")
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestKillProcessTreeUnderRealFDExhaustionHelper$", "-test.v")
	cmd.Env = append(os.Environ(), "LEAN_FAST_FD_EXHAUST_HELPER=1")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("FD exhaustion helper failed: %v\n%s", err, out)
	}
}

func TestKillProcessTreeProcDoesNotKillRootBeforeEmergencyRetry(t *testing.T) {
	_, leaderPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)

	origOpen, origKill := pidfdOpenFn, killPIDFn
	pidfdOpenFn = func(int) (int, error) { return -1, syscall.ENOSYS }
	var rootKillCount atomic.Int32
	killPIDFn = func(pid int, sig syscall.Signal) error {
		if pid == leaderPID {
			rootKillCount.Add(1)
		}
		return origKill(pid, sig)
	}
	t.Cleanup(func() {
		pidfdOpenFn, killPIDFn = origOpen, origKill
	})

	// Simulate ENOSYS fallback running while another goroutine holds emergencyFDMu.RLock():
	// non-EMFILE fallback must complete without acquiring emergencyFDMu.Lock().
	emergencyFDMu.RLock()
	killDone := make(chan error, 1)
	go func() {
		killDone <- killProcessTree(leaderPID)
	}()
	select {
	case err := <-killDone:
		emergencyFDMu.RUnlock()
		if err != nil {
			t.Fatalf("ENOSYS fallback killProcessTree(%d) error: %v", leaderPID, err)
		}
	case <-time.After(3 * time.Second):
		emergencyFDMu.RUnlock()
		<-killDone
		t.Fatal("ENOSYS fallback blocked on emergencyFDMu.Lock()")
	}
	select {
	case <-done:
	case <-time.After(3 * time.Second):
		t.Fatalf("leader %d did not exit", leaderPID)
	}
	grandGuard.assertDead(t)
	childGuard.assertDead(t)
	if got := rootKillCount.Load(); got != 1 {
		t.Fatalf("root killed %d times, want 1", got)
	}
}

func TestKillProcessTreeProcDefersRootKillOnChildEMFILE(t *testing.T) {
	if _, err := exec.LookPath("setsid"); err != nil {
		t.Skip("setsid not available")
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestKillProcessTreeProcDefersRootKillOnChildEMFILEHelper$", "-test.v")
	cmd.Env = append(os.Environ(), "LEAN_FAST_CHILD_EMFILE_HELPER=1")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("child EMFILE helper failed: %v\n%s", err, out)
	}
}

func TestKillProcessTreeProcDefersRootKillOnChildEMFILEHelper(t *testing.T) {
	if os.Getenv("LEAN_FAST_CHILD_EMFILE_HELPER") != "1" {
		return
	}
	_, leaderPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)
	childPID, ok := readPIDFile(childGuard.pidFile)
	if !ok {
		t.Fatal("missing child pid")
	}
	grandPID, ok := readPIDFile(grandGuard.pidFile)
	if !ok {
		t.Fatal("missing grand pid")
	}

	var lim syscall.Rlimit
	if err := syscall.Getrlimit(syscall.RLIMIT_NOFILE, &lim); err != nil {
		t.Fatalf("getrlimit: %v", err)
	}
	if lim.Cur > 64 {
		lim.Cur = 64
		if err := syscall.Setrlimit(syscall.RLIMIT_NOFILE, &lim); err != nil {
			t.Fatalf("setrlimit: %v", err)
		}
	}
	// Fill FDs until 0 free slots remain so the non-emergency pass hits EMFILE
	// before rootPID is signaled and must retry with emergency FDs to enumerate
	// and kill child and grandchild before killing rootPID.
	var fillers []int
	for {
		fd, err := syscall.Open("/dev/null", syscall.O_RDONLY|syscall.O_CLOEXEC, 0)
		if err != nil {
			if errors.Is(err, syscall.EMFILE) {
				break
			}
			t.Fatalf("fill fds: %v", err)
		}
		fillers = append(fillers, fd)
	}

	var childSignaled, grandSignaled, rootKilledBeforeChildren atomic.Bool
	origKill := killPIDFn
	killPIDFn = func(pid int, sig syscall.Signal) error {
		switch pid {
		case childPID:
			childSignaled.Store(true)
		case grandPID:
			grandSignaled.Store(true)
		case leaderPID:
			if !childSignaled.Load() || !grandSignaled.Load() {
				rootKilledBeforeChildren.Store(true)
			}
		}
		return origKill(pid, sig)
	}
	defer func() { killPIDFn = origKill }()

	killErr := killProcessTreeProc(leaderPID, os.Getpid(), -1, false, false)

	for _, fd := range fillers {
		_ = syscall.Close(fd)
	}
	if killErr != nil {
		t.Fatalf("killProcessTreeProc returned error: %v", killErr)
	}
	if rootKilledBeforeChildren.Load() {
		t.Fatal("root was killed before emergency retry enumerated and killed children")
	}
	select {
	case <-done:
	case <-time.After(3 * time.Second):
		t.Fatalf("leader %d did not exit", leaderPID)
	}
	grandGuard.assertDead(t)
	childGuard.assertDead(t)
}

func TestKillProcessTreeProcOrdinaryFallbackBlocksDuringEmergencyFDHold(t *testing.T) {
	_, leaderPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)

	origOpen, origKill := pidfdOpenFn, killPIDFn
	pidfdOpenFn = func(int) (int, error) { return -1, syscall.ENOSYS }
	var killCalled atomic.Bool
	killPIDFn = func(pid int, sig syscall.Signal) error {
		killCalled.Store(true)
		return origKill(pid, sig)
	}
	t.Cleanup(func() {
		pidfdOpenFn, killPIDFn = origOpen, origKill
	})

	// Hold emergencyFDMu.Lock() to simulate an active emergency FD holder.
	// Call killProcessTreeProcOnce directly (skipping killProcessTree's own
	// RLock) so this test directly exercises the fallback RLock.
	emergencyFDMu.Lock()
	killDone := make(chan error, 1)
	go func() {
		killDone <- killProcessTreeProcOnce(leaderPID, os.Getpid(), -1, false, false)
	}()

	select {
	case err := <-killDone:
		emergencyFDMu.Unlock()
		t.Fatalf("ordinary /proc fallback completed while emergencyFDMu.Lock() was held (err=%v)", err)
	case <-time.After(60 * time.Millisecond):
		if killCalled.Load() {
			emergencyFDMu.Unlock()
			t.Fatal("ordinary /proc fallback signaled a process while emergencyFDMu.Lock() was held")
		}
	}

	emergencyFDMu.Unlock()
	select {
	case err := <-killDone:
		if err != nil {
			t.Fatalf("ordinary /proc fallback error after unlock: %v", err)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("ordinary /proc fallback did not complete after emergencyFDMu.Unlock()")
	}
	select {
	case <-done:
	case <-time.After(3 * time.Second):
		t.Fatalf("leader %d did not exit", leaderPID)
	}
	grandGuard.assertDead(t)
	childGuard.assertDead(t)
}

func TestReadProcessTreeAnonBytesBlocksDuringEmergencyFDHold(t *testing.T) {
	emergencyFDMu.Lock()
	resCh := make(chan int64, 1)
	go func() {
		resCh <- readProcessTreeAnonBytesWithGroup(os.Getpid(), 0, false)
	}()

	select {
	case v := <-resCh:
		emergencyFDMu.Unlock()
		t.Fatalf("readProcessTreeAnonBytesWithGroup returned %d while emergencyFDMu.Lock() was held", v)
	case <-time.After(60 * time.Millisecond):
	}

	emergencyFDMu.Unlock()
	select {
	case v := <-resCh:
		if v <= 0 {
			t.Fatalf("readProcessTreeAnonBytesWithGroup = %d, want > 0", v)
		}
	case <-time.After(3 * time.Second):
		t.Fatal("readProcessTreeAnonBytesWithGroup did not complete after emergencyFDMu.Unlock()")
	}
}

func TestReadProcChildrenCheckedSingleFDPeak(t *testing.T) {
	if _, err := exec.LookPath("setsid"); err != nil {
		t.Skip("setsid not available")
	}
	cmd := exec.Command(os.Args[0], "-test.run=^TestReadProcChildrenCheckedSingleFDPeakHelper$", "-test.v")
	cmd.Env = append(os.Environ(), "LEAN_FAST_SINGLE_FD_CHILDREN_HELPER=1")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("single-FD children helper failed: %v\n%s", err, out)
	}
}

func TestReadProcChildrenCheckedSingleFDPeakHelper(t *testing.T) {
	if os.Getenv("LEAN_FAST_SINGLE_FD_CHILDREN_HELPER") != "1" {
		return
	}
	_, leaderPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)
	childPID, ok := readPIDFile(childGuard.pidFile)
	if !ok {
		t.Fatal("missing child pid")
	}
	defer func() {
		_ = killPGID(0, leaderPID)
		<-done
		grandGuard.assertDead(t)
		childGuard.assertDead(t)
	}()

	var lim syscall.Rlimit
	if err := syscall.Getrlimit(syscall.RLIMIT_NOFILE, &lim); err != nil {
		t.Fatalf("getrlimit: %v", err)
	}
	if lim.Cur > 64 {
		lim.Cur = 64
		if err := syscall.Setrlimit(syscall.RLIMIT_NOFILE, &lim); err != nil {
			t.Fatalf("setrlimit: %v", err)
		}
	}
	var fillers []int
	for {
		fd, err := syscall.Open("/dev/null", syscall.O_RDONLY|syscall.O_CLOEXEC, 0)
		if err != nil {
			if errors.Is(err, syscall.EMFILE) {
				break
			}
			t.Fatalf("fill fds: %v", err)
		}
		fillers = append(fillers, fd)
	}
	// Leave exactly 1 free FD slot. appendChildren must close /proc/<pid>/task
	// before opening /proc/<pid>/task/<tid>/children so 1 FD suffices.
	if len(fillers) == 0 {
		t.Fatal("expected at least one filler fd")
	}
	_ = syscall.Close(fillers[len(fillers)-1])
	fillers = fillers[:len(fillers)-1]

	children, err := readProcChildrenChecked(leaderPID)

	for _, fd := range fillers {
		_ = syscall.Close(fd)
	}
	if err != nil {
		t.Fatalf("readProcChildrenChecked with 1 free FD failed: %v", err)
	}
	found := false
	for _, c := range children {
		if c == childPID {
			found = true
			break
		}
	}
	if !found {
		t.Fatalf("readProcChildrenChecked(%d) = %v, missing child %d", leaderPID, children, childPID)
	}
}

func TestKillProcessTreeProcDefersIntermediateParentKillOnGrandchildEMFILE(t *testing.T) {
	_, leaderPID, childGuard, grandGuard, done := spawnSeparateGroupTree(t)
	childPID, ok := readPIDFile(childGuard.pidFile)
	if !ok {
		t.Fatal("missing child pid")
	}
	grandPID, ok := readPIDFile(grandGuard.pidFile)
	if !ok {
		t.Fatal("missing grand pid")
	}

	origOpen, origKill, origChildren := pidfdOpenFn, killPIDFn, readProcChildrenFn
	pidfdOpenFn = func(int) (int, error) { return -1, syscall.ENOSYS }
	var injected atomic.Bool
	readProcChildrenFn = func(pid int) ([]int, error) {
		if pid == childPID && injected.CompareAndSwap(false, true) {
			return nil, syscall.EMFILE
		}
		return readProcChildrenChecked(pid)
	}
	var grandSignaled, childSignaled, childKilledBeforeGrand, rootKilledBeforeChild atomic.Bool
	killPIDFn = func(pid int, sig syscall.Signal) error {
		switch pid {
		case grandPID:
			grandSignaled.Store(true)
		case childPID:
			if !grandSignaled.Load() {
				childKilledBeforeGrand.Store(true)
			}
			childSignaled.Store(true)
		case leaderPID:
			if !childSignaled.Load() || !grandSignaled.Load() {
				rootKilledBeforeChild.Store(true)
			}
		}
		return origKill(pid, sig)
	}
	t.Cleanup(func() {
		pidfdOpenFn, killPIDFn, readProcChildrenFn = origOpen, origKill, origChildren
	})

	if err := killProcessTree(leaderPID); err != nil {
		t.Fatalf("killProcessTree(%d) error: %v", leaderPID, err)
	}
	if !injected.Load() {
		t.Fatal("expected EMFILE injection on childPID")
	}
	if childKilledBeforeGrand.Load() {
		t.Fatal("intermediate parent childPID was killed before grandchild was enumerated and killed")
	}
	if rootKilledBeforeChild.Load() {
		t.Fatal("root leaderPID was killed before child and grandchild were killed")
	}
	select {
	case <-done:
	case <-time.After(3 * time.Second):
		t.Fatalf("leader %d did not exit", leaderPID)
	}
	grandGuard.assertDead(t)
	childGuard.assertDead(t)
}
