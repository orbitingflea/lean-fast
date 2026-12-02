//go:build linux

package check

import (
	"bufio"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/memgate"
	"github.com/orbitingflea/lean-fast/internal/memgate/memgatetest"
	"github.com/orbitingflea/lean-fast/internal/tickets"
)

var mockBudget = memgate.Budget{
	MemTotal:     16384 * mibBytes,
	MemAvailable: 12288 * mibBytes,
	Reserve:      2048 * mibBytes,
	MaxClaim:     4096 * mibBytes,
}

// startMockMemgate starts a fake memgated and a fake systemd-run, and returns
// baseEnv extended to opt in to them.
func startMockMemgate(t *testing.T, baseEnv []string) (*memgatetest.Daemon, []string, string) {
	t.Helper()
	d := memgatetest.Start(t, mockBudget)
	bin, logPath := memgatetest.FakeSystemdRun(t, t.TempDir())
	t.Cleanup(memgate.SetScopeProbeForTest(bin, true))
	env := append(slices.Clone(baseEnv), memgate.EnvToggle+"=1", memgate.EnvSocket+"="+d.Path)
	return d, env, logPath
}

func readCheckFrames(t *testing.T, path string) []workerCheckFrame {
	t.Helper()
	f, err := os.Open(path)
	if err != nil {
		t.Fatalf("open check frame log: %v", err)
	}
	defer f.Close()
	var out []workerCheckFrame
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	for sc.Scan() {
		var fr workerCheckFrame
		if err := json.Unmarshal(sc.Bytes(), &fr); err != nil {
			t.Fatalf("decode check frame: %v", err)
		}
		out = append(out, fr)
	}
	return out
}

// assertUncappedScopeRun checks one fake systemd-run invocation: memgate.slice,
// the claimed unit, no MemoryMax, and bin exec'd after "--".
func assertUncappedScopeRun(t *testing.T, run []string, unit, bin string) {
	t.Helper()
	sep := slices.Index(run, "--")
	if sep < 0 || sep+1 >= len(run) || run[sep+1] != bin {
		t.Fatalf("systemd-run args %q do not exec %s after --", run, bin)
	}
	flags := run[:sep]
	for _, want := range []string{"--user", "--scope", "--collect", "--slice=memgate.slice", "--unit=" + strings.TrimSuffix(unit, ".scope"), "MemoryAccounting=yes"} {
		if !slices.Contains(flags, want) {
			t.Fatalf("systemd-run flags %q lack %q", flags, want)
		}
	}
	for _, a := range flags {
		if strings.Contains(a, "MemoryMax") {
			t.Fatalf("Lean worker scope must not set %q", a)
		}
	}
}

func TestMemgateLiftsHostRamLimitAndWrapsWorker(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 64}`)
	frameLog := filepath.Join(t.TempDir(), "frames.jsonl")
	bin := makeFakeWorker(t, fakeWorkerSpec{CheckFrameLogPath: frameLog})
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
	req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 512, SkipReverseDeps: true, BypassCache: true}

	// Offline, host max_total_ram_mib bounds the per-file claim.
	off := Check(context.Background(), cfg, req, WithBaseEnv(baseEnv), withWorkerBinary(bin))
	if off.Failure == nil || off.Failure.Kind != abstract.ErrTotalRamExceeded {
		t.Fatalf("offline check = %+v, want ErrTotalRamExceeded from host.json", off.Failure)
	}

	d, env, runLog := startMockMemgate(t, baseEnv)
	res := Check(context.Background(), cfg, req, WithBaseEnv(env), withWorkerBinary(bin))
	if !res.Passed || res.Failure != nil {
		t.Fatalf("memgate check = %+v", res)
	}
	claims := d.Claims()
	if len(claims) != 1 || claims[0].Mem != 512*mibBytes || claims[0].Name != "lean-fast check Demo.A" {
		t.Fatalf("claims = %+v, want one 512 MiB claim for Demo.A", claims)
	}
	memgatetest.WaitFor(t, 2*time.Second, "claim release", func() bool { return slices.Equal(d.Released(), []string{claims[0].Unit}) })
	runs := memgatetest.ReadRuns(t, runLog)
	if len(runs) != 1 {
		t.Fatalf("systemd-run runs = %q, want 1", runs)
	}
	assertUncappedScopeRun(t, runs[0], claims[0].Unit, bin)
	if !slices.Contains(runs[0], "--out-fd") {
		t.Fatalf("worker args lost --out-fd: %q", runs[0])
	}
	frames := readCheckFrames(t, frameLog)
	if len(frames) != 1 || frames[0].LimitAnonBytes != 512*mibBytes {
		t.Fatalf("worker RssAnon limit = %+v, want 512 MiB", frames)
	}
}

// TestMemgateScopeKeepsUserBusOutOfWorker checks that the user-bus variables
// systemd-run needs reach the scoped worker only through ForwardEnvKeys.
func TestMemgateScopeKeepsUserBusOutOfWorker(t *testing.T) {
	const xdg, dbus = "XDG_RUNTIME_DIR=/run/user/test", "DBUS_SESSION_BUS_ADDRESS=unix:path=/test/bus"
	for _, tc := range []struct {
		name    string
		forward []string
		want    []string
	}{
		{"not forwarded", nil, []string{"XDG_RUNTIME_DIR=", "DBUS_SESSION_BUS_ADDRESS="}},
		{"forwarded", []string{"XDG_RUNTIME_DIR", "DBUS_SESSION_BUS_ADDRESS"}, []string{xdg, dbus}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
			_, env, runLog := startMockMemgate(t, append(baseEnv, xdg, dbus))
			envDump := filepath.Join(t.TempDir(), "env.txt")
			bin := makeFakeWorker(t, fakeWorkerSpec{EnvDumpPath: envDump})
			res := Check(context.Background(),
				abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
				abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true, BypassCache: true, ForwardEnvKeys: tc.forward},
				WithBaseEnv(env), withWorkerBinary(bin))
			if !res.Passed || res.Failure != nil {
				t.Fatalf("memgate check = %+v", res)
			}
			if runs := memgatetest.ReadRuns(t, runLog); len(runs) != 1 {
				t.Fatalf("systemd-run runs = %q, want 1", runs)
			}
			data, err := os.ReadFile(envDump)
			if err != nil {
				t.Fatal(err)
			}
			var got []string
			for _, kv := range strings.Split(strings.TrimSpace(string(data)), "\n") {
				if strings.HasPrefix(kv, "XDG_RUNTIME_DIR=") || strings.HasPrefix(kv, "DBUS_SESSION_BUS_ADDRESS=") {
					got = append(got, kv)
				}
			}
			slices.Sort(got)
			want := slices.Sorted(slices.Values(tc.want))
			if !slices.Equal(got, want) {
				t.Fatalf("worker bus env = %q, want %q", got, want)
			}
		})
	}
}

func TestMemgateRefusedClaimFailsCheck(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
	d, env, runLog := startMockMemgate(t, baseEnv)
	// Room for one 64 MiB claim: the worker claim waits until the eval claim
	// is released.
	d.SetCapacity(64 * mibBytes)
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	res := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir), MaxQueueWait: 5 * time.Second},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 8192, SkipReverseDeps: true},
		WithBaseEnv(env), withWorkerBinary(bin))
	if res.Passed || res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded || res.Failure.Retryable {
		t.Fatalf("refused check = %+v, want non-retryable ErrTotalRamExceeded", res.Failure)
	}
	if len(d.Claims()) != 0 || len(memgatetest.ReadRuns(t, runLog)) != 0 {
		t.Fatalf("claims=%d runs=%d, want no admitted claim and no worker", len(d.Claims()), len(memgatetest.ReadRuns(t, runLog)))
	}
}

func TestMemgateWorkerHoldsLocalSlotWithoutConcurrencyLimit(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
	_, env, _ := startMockMemgate(t, baseEnv)
	bin := makeFakeWorker(t, fakeWorkerSpec{SleepMS: 300})
	done := make(chan abstract.CheckResult, 1)
	go func() {
		done <- Check(context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)},
			abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 256, SkipReverseDeps: true, BypassCache: true},
			WithBaseEnv(env), withWorkerBinary(bin))
	}()
	// With max_concurrent_checks unset, status still sees the running worker.
	memgatetest.WaitFor(t, 5*time.Second, "an active check slot", func() bool {
		snap, err := tickets.Inspect(cacheDir)
		return err == nil && snap.ActiveChecks == 1
	})
	if res := <-done; !res.Passed || res.Failure != nil {
		t.Fatalf("check = %+v", res)
	}
	if snap, err := tickets.Inspect(cacheDir); err != nil || snap.ActiveChecks != 0 {
		t.Fatalf("after check: snapshot=%+v err=%v, want no active checks", snap, err)
	}
}

func TestMemgateDefaultCapAndDynamicShrink(t *testing.T) {
	projDir, cacheDir, baseEnv := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 64}`)
	d, env, _ := startMockMemgate(t, baseEnv)
	cfg := abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir)}
	req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, SkipReverseDeps: true}
	var observed []abstract.MiB
	obs := withClaimObserver(func(_ string, claim abstract.MiB, _ bool) { observed = append(observed, claim) })
	defaultMiB := abstract.MiB(memgate.DefaultCapMiB(mockBudget))

	bin1 := makeFakeWorker(t, fakeWorkerSpec{PeakAnonBytes: 200 * mibBytes})
	r1 := Check(context.Background(), cfg, req, WithBaseEnv(env), withWorkerBinary(bin1),
		withMemSampleFn(func(int, int) int64 { return 200 * mibBytes }), obs)
	if !r1.Passed || r1.Failure != nil {
		t.Fatalf("run 1 = %+v", r1)
	}
	if !slices.Equal(observed, []abstract.MiB{defaultMiB}) || d.Claims()[0].Mem != int64(defaultMiB)*mibBytes {
		t.Fatalf("run 1 claims observed=%v daemon=%+v, want the memgated default %d MiB", observed, d.Claims(), defaultMiB)
	}

	// The recorded 200 MiB peak shrinks the next claim to 2*200 MiB.
	if err := os.WriteFile(filepath.Join(projDir, "Demo/A.lean"), []byte("def a := 2\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	observed = nil
	r2 := Check(context.Background(), cfg, req, WithBaseEnv(env), withWorkerBinary(bin1),
		withMemSampleFn(func(int, int) int64 { return 200 * mibBytes }), obs)
	if !r2.Passed || r2.Failure != nil {
		t.Fatalf("run 2 = %+v", r2)
	}
	claims := d.Claims()
	if !slices.Equal(observed, []abstract.MiB{400}) || claims[len(claims)-1].Mem != 400*mibBytes {
		t.Fatalf("run 2 claims observed=%v daemon=%+v, want shrunk 400 MiB", observed, claims)
	}

	// A soft kill at the shrunk claim releases it before claiming the default
	// cap again: with room for only one default-cap claim, holding the shrunk
	// claim during the retry would block until MaxQueueWait.
	if err := os.WriteFile(filepath.Join(projDir, "Demo/A.lean"), []byte("def a := 3\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	observed = nil
	d.SetCapacity(int64(defaultMiB) * mibBytes)
	bin3 := makeFakeWorker(t, fakeWorkerSpec{SleepMS: 80, PeakAnonBytes: 600 * mibBytes})
	cfg.MaxQueueWait = 5 * time.Second
	r3 := Check(context.Background(), cfg, req, WithBaseEnv(env), withWorkerBinary(bin3),
		withSampleInterval(5*time.Millisecond), withMemSampleFn(func(int, int) int64 { return 600 * mibBytes }), obs)
	if !r3.Passed || r3.Failure != nil {
		t.Fatalf("run 3 = %+v", r3)
	}
	if len(observed) != 2 || observed[1] != defaultMiB {
		t.Fatalf("run 3 claims = %v, want [shrunk, %d]", observed, defaultMiB)
	}
}

func TestMemgateConcurrencySlotAndQueueTimeout(t *testing.T) {
	root := t.TempDir()
	cacheDir := filepath.Join(root, "cache")
	writeHostJSON(t, cacheDir, `{"max_total_ram_mib": 64, "max_concurrent_checks": 1}`)
	var projects []string
	var baseEnv []string
	for i := range 2 {
		p, _, env := makeFakeProject(t, map[string]string{"Demo/A.lean": fmt.Sprintf("def a := %d\n", i)})
		projects = append(projects, p)
		baseEnv = env
	}
	d, env, _ := startMockMemgate(t, baseEnv)
	bin := makeFakeWorker(t, fakeWorkerSpec{SleepMS: 150})

	// max_concurrent_checks still serializes workers although memgated has room.
	start := time.Now()
	var wg sync.WaitGroup
	results := make([]abstract.CheckResult, len(projects))
	for i, p := range projects {
		wg.Add(1)
		go func() {
			defer wg.Done()
			results[i] = Check(context.Background(),
				abstract.Config{ProjectDir: abstract.DirPath(p), CacheDir: abstract.DirPath(cacheDir), MaxQueueWait: 10 * time.Second},
				abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 256, SkipReverseDeps: true, BypassCache: true},
				WithBaseEnv(env), withWorkerBinary(bin))
		}()
	}
	wg.Wait()
	for i, r := range results {
		if !r.Passed || r.Failure != nil {
			t.Fatalf("check %d = %+v", i, r)
		}
	}
	// Both claims reach memgated before either worker ends, since claims come
	// before local slots, but the workers (150 ms each) still run one at a time.
	claims := d.Claims()
	if len(claims) != 2 || claims[1].At.Sub(claims[0].At) > 120*time.Millisecond {
		t.Fatalf("claims = %+v, want 2 claims before the first worker ends", claims)
	}
	if el := time.Since(start); el < 290*time.Millisecond {
		t.Fatalf("two workers took %s, want them serialized (>= 300 ms)", el)
	}

	// A claim memgated keeps queued past MaxQueueWait fails as retryable
	// ErrQueueTimedOut and leaves memgated's queue.
	d.SetCapacity(0)
	res := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projects[0]), CacheDir: abstract.DirPath(cacheDir), MaxQueueWait: 150 * time.Millisecond},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 256, SkipReverseDeps: true, BypassCache: true},
		WithBaseEnv(env), withWorkerBinary(bin))
	if res.Failure == nil || res.Failure.Kind != abstract.ErrQueueTimedOut || !res.Failure.Retryable {
		t.Fatalf("queued check = %+v, want retryable ErrQueueTimedOut", res.Failure)
	}
	if res.QueueWait < 100*time.Millisecond {
		t.Fatalf("QueueWait = %s, want the memgated wait counted", res.QueueWait)
	}
	memgatetest.WaitFor(t, 2*time.Second, "queue drop", func() bool { return d.Queued() == 0 })
}

func TestMemgateWrapsDynamicLakefileEval(t *testing.T) {
	root := t.TempDir()
	projDir := filepath.Join(root, "proj")
	cacheDir := filepath.Join(root, "cache")
	elanHome := filepath.Join(root, "elan")
	tcRoot := filepath.Join(elanHome, "toolchains", "leanprover--lean4---v4.99.0-mgeval")
	for _, dir := range []string{filepath.Join(tcRoot, "bin"), filepath.Join(tcRoot, "lib", "lean"), filepath.Join(projDir, "Dyn")} {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			t.Fatal(err)
		}
	}
	for _, b := range []string{"leanc", "lake"} {
		_ = os.WriteFile(filepath.Join(tcRoot, "bin", b), []byte("#!/bin/sh\nexit 0\n"), 0o755)
	}
	_ = os.WriteFile(filepath.Join(tcRoot, "lib", "lean", "Init.olean"), []byte("stub"), 0o644)
	leanBin := filepath.Join(tcRoot, "bin", "lean")
	script := `#!/bin/sh
echo 'LF_LAKEVAL_JSON={"pkg_name":"dyn","src_dir":".","packages_dir":".lake/packages","build_type":"release","precompile_modules":false,"requires_module_system":false,"allow_non_modules":true,"pkg_weak_args":[],"pkg_more_args":[],"pkg_lean_options":[],"requires":[],"extern_libs":[],"default_targets":[],"libs":[{"name":"Dyn","src_dir":".","roots":["Dyn"],"globs":["Dyn.+"],"build_type":"release","precompile_modules":false,"requires_module_system":false,"allow_non_modules":true,"weak_args":[],"more_args":[],"lean_options":[]}],"exes":[]}'
`
	if err := os.WriteFile(leanBin, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	lakeContent := fmt.Sprintf("import Lake\nopen Lake DSL\n-- unique:%d\nmeta if true then\npackage dyn\n", time.Now().UnixNano())
	_ = os.WriteFile(filepath.Join(projDir, "lean-toolchain"), []byte("leanprover/lean4:v4.99.0-mgeval\n"), 0o644)
	_ = os.WriteFile(filepath.Join(projDir, "lakefile.lean"), []byte(lakeContent), 0o644)
	_ = os.WriteFile(filepath.Join(projDir, "Dyn", "A.lean"), []byte("def a := 1\n"), 0o644)
	t.Setenv("ELAN_HOME", elanHome)
	baseEnv := []string{"PATH=" + os.Getenv("PATH"), "HOME=" + root, "ELAN_HOME=" + elanHome}

	d, env, runLog := startMockMemgate(t, baseEnv)
	// Room for one 64 MiB claim: the worker claim waits until the eval claim
	// is released.
	d.SetCapacity(64 * mibBytes)
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	res := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(projDir), CacheDir: abstract.DirPath(cacheDir), MaxQueueWait: 5 * time.Second},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Dyn/A.lean"}, MaxRamPerFileMiB: 64, SkipReverseDeps: true},
		WithBaseEnv(env), withWorkerBinary(bin))
	if !res.Passed || res.Failure != nil {
		t.Fatalf("check = %+v", res)
	}
	claims := d.Claims()
	runs := memgatetest.ReadRuns(t, runLog)
	if len(claims) != 2 || len(runs) != 2 || claims[0].Name != "lean-fast lakefile" {
		t.Fatalf("claims=%+v runs=%q, want lakefile eval then worker", claims, runs)
	}
	assertUncappedScopeRun(t, runs[0], claims[0].Unit, leanBin)
	assertUncappedScopeRun(t, runs[1], claims[1].Unit, bin)
}

// TestMemgateClaimBeforeSlotLetsJobCheckRun covers the cross-queue cycle: an
// outer check queued in memgated behind a memrun job must not hold the only
// local concurrency slot, or a check nested in that job could never run.
func TestMemgateClaimBeforeSlotLetsJobCheckRun(t *testing.T) {
	root := t.TempDir()
	cacheDir := filepath.Join(root, "cache")
	writeHostJSON(t, cacheDir, `{"max_concurrent_checks": 1}`)
	outerProj, _, baseEnv := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
	jobProj, _, _ := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 2\n"})
	d, env, _ := startMockMemgate(t, baseEnv)
	bin := makeFakeWorker(t, fakeWorkerSpec{})
	req := abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, MaxRamPerFileMiB: 64, SkipReverseDeps: true, BypassCache: true}

	// The memrun job holds all memgated capacity, so the outer check queues.
	d.SetCapacity(0)
	outer := make(chan abstract.CheckResult, 1)
	go func() {
		outer <- Check(context.Background(),
			abstract.Config{ProjectDir: abstract.DirPath(outerProj), CacheDir: abstract.DirPath(cacheDir)},
			req, WithBaseEnv(env), withWorkerBinary(bin))
	}()
	memgatetest.WaitFor(t, 2*time.Second, "outer claim queued", func() bool { return d.Queued() == 1 })

	// A check nested in the job uses local tickets and needs the one slot.
	unit := "memrun-7-0123abcd.scope"
	memgatetest.FakeJobCgroup(t, unit)
	jobEnv := append(slices.Clone(env), memgate.EnvJob+"="+unit)
	nested := Check(context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(jobProj), CacheDir: abstract.DirPath(cacheDir), MaxQueueWait: 3 * time.Second},
		req, WithBaseEnv(jobEnv), withWorkerBinary(bin))
	if !nested.Passed || nested.Failure != nil {
		t.Fatalf("check nested in the memrun job = %+v, want it to run while the outer check waits in memgated", nested)
	}
	if len(d.Claims()) != 1 {
		t.Fatalf("claims = %+v, want only the outer claim (the nested check uses local tickets)", d.Claims())
	}

	// The job ends and frees its RAM; the outer check then runs.
	d.SetCapacity(1 << 50)
	select {
	case r := <-outer:
		if !r.Passed || r.Failure != nil {
			t.Fatalf("outer check = %+v", r)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("outer check did not finish after memgated admitted it")
	}
}
