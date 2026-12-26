//go:build linux

package check

import (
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
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/procutil"
)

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

func TestParseProcStatPGRP(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		line string
		want int
		ok   bool
	}{
		{
			name: "simple_comm",
			line: "1234 (lean-fast-worker) S 100 1234 100 0 -1",
			want: 1234,
			ok:   true,
		},
		{
			name: "comm_with_spaces_and_parens",
			line: "5678 (my (weird) proc ) name) R 42 555 42 0 -1",
			want: 555,
			ok:   true,
		},
		{
			name: "missing_close_paren",
			line: "1234 (broken",
			ok:   false,
		},
		{
			name: "too_few_fields",
			line: "1234 (ok) S 1",
			ok:   false,
		},
		{
			name: "non_positive_pgrp",
			line: "1234 (ok) S 1 0 1",
			ok:   false,
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			got, ok := parseProcStatPGRP(tc.line)
			if ok != tc.ok || got != tc.want {
				t.Fatalf("parseProcStatPGRP(%q) = (%d, %v), want (%d, %v)", tc.line, got, ok, tc.want, tc.ok)
			}
		})
	}
}

func TestReadProcStatusSelfAnon(t *testing.T) {
	t.Parallel()
	pid := os.Getpid()
	if _, ok := readProcStatusAnonBytes(pid); !ok {
		t.Fatalf("expected /proc/%d/status to be readable on Linux", pid)
	}
	if got := parseProcKBLine("RssAnon:\t  4096 kB\n"); got != 4096*1024 {
		t.Fatalf("parseProcKBLine = %d, want %d", got, 4096*1024)
	}
	if got := parseProcKBLine("RssAnon: -1 kB"); got != 0 {
		t.Fatalf("parseProcKBLine negative = %d, want 0", got)
	}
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

func refParseProcStatPGRP(statLine string) (int, bool) {
	closeParen := strings.LastIndexByte(statLine, ')')
	if closeParen < 0 || closeParen+2 >= len(statLine) {
		return 0, false
	}
	fields := strings.Fields(statLine[closeParen+1:])
	if len(fields) < 3 {
		return 0, false
	}
	pgrp, err := strconv.Atoi(fields[2])
	if err != nil || pgrp <= 0 {
		return 0, false
	}
	return pgrp, true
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
		if pgrp, ok := refParseProcStatPGRP(string(raw)); ok && pgrp == pgid {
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
		got, gotOK := parseProcStatPGRP(line)
		want, wantOK := refParseProcStatPGRP(line)
		if got != want || gotOK != wantOK {
			t.Fatalf("parseProcStatPGRP(%q) = (%d, %v), want (%d, %v)", line, got, gotOK, want, wantOK)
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
	if pgrp, pOK := parseProcStatPGRP(string(raw)); !pOK || pgrp != 555 {
		t.Fatalf("parseProcStatPGRP(long) = (%d, %v), want (555, true)", pgrp, pOK)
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
