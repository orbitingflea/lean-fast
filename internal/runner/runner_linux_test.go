//go:build linux

package runner

import (
	"context"
	"encoding/binary"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

func requireLiveMemoryCap(t *testing.T) {
	t.Helper()
	if err := ProbeMemoryCap(context.Background()); err != nil {
		if os.Getenv("LEAN_FAST_REQUIRE_LIVE_MEMORY_CAP") == "1" {
			t.Fatalf("live systemd-run memory cap required: %v", err)
		}
		t.Skipf("skipping live systemd scope test: %v (set LEAN_FAST_REQUIRE_LIVE_MEMORY_CAP=1 to fail instead)", err)
	}
}

func assertUnitNotFailed(t *testing.T, unitName string) {
	t.Helper()
	if unitName == "" {
		return
	}
	// Brief check allowing systemd to finish processing teardown.
	deadline := time.Now().Add(500 * time.Millisecond)
	for {
		out, _ := exec.Command("systemctl", "--user", "show", "-p", "ActiveState", "-p", "LoadState", "-p", "Result", "--", unitName).Output()
		props := parseSystemctlShow(string(out))
		if props.ActiveState != "failed" && props.ActiveState != "active" && props.ActiveState != "deactivating" {
			break
		}
		if time.Now().After(deadline) {
			listOut, _ := exec.Command("systemctl", "--user", "list-units", "--state=failed", "--no-pager", "--", unitName).CombinedOutput()
			_ = resetFailedScopeCmd(context.Background(), "systemctl", os.Environ(), unitName)
			t.Fatalf("unit %s lingered in state ActiveState=%q LoadState=%q Result=%q:\n%s",
				unitName, props.ActiveState, props.LoadState, props.Result, string(listOut))
		}
		time.Sleep(20 * time.Millisecond)
	}
	listOut, _ := exec.Command("systemctl", "--user", "list-units", "--state=failed", "--no-pager", "--plain", "--no-legend", "--", unitName).Output()
	if strings.TrimSpace(string(listOut)) != "" {
		_ = resetFailedScopeCmd(context.Background(), "systemctl", os.Environ(), unitName)
		t.Fatalf("unit %s remained listed as failed:\n%s", unitName, string(listOut))
	}
}

func TestLinuxParsersAndSafetyGuards(t *testing.T) {
	t.Run("parseMemoryEventsOOMKill", func(t *testing.T) {
		noOOM := "low 0\nhigh 3\nmax 100\noom 0\noom_kill 0\noom_group_kill 0\n"
		if got := parseMemoryEventsOOMKill(noOOM); got != 0 {
			t.Fatalf("got %d, want 0", got)
		}
		onlyKill := "max 12\noom 1\noom_kill 2\n"
		if got := parseMemoryEventsOOMKill(onlyKill); got != 2 {
			t.Fatalf("got %d, want 2", got)
		}
		groupKill := "oom_kill 0\noom_group_kill 1\n"
		if got := parseMemoryEventsOOMKill(groupKill); got != 1 {
			t.Fatalf("got %d, want 1", got)
		}
	})

	t.Run("parseSystemctlShow", func(t *testing.T) {
		raw := strings.Join([]string{
			"LoadState=loaded",
			"ActiveState=failed",
			"Result=oom-kill",
			"ControlGroup=",
			"MemoryPeak=16777216",
			"MemoryCurrent=[not set]",
		}, "\n")
		p := parseSystemctlShow(raw)
		if p.LoadState != "loaded" || p.ActiveState != "failed" || p.Result != "oom-kill" {
			t.Fatalf("unexpected props: %+v", p)
		}
		if p.MemoryPeak != 16777216 || p.MemoryCurrent != 0 {
			t.Fatalf("unexpected memory props: peak=%d current=%d", p.MemoryPeak, p.MemoryCurrent)
		}
	})

	t.Run("parsePositiveInt64 ignores unset sentinels", func(t *testing.T) {
		for _, bad := range []string{"", "[not set]", "infinity", "max", "0", "18446744073709551615", "abc"} {
			if v, ok := parsePositiveInt64(bad); ok {
				t.Fatalf("parsePositiveInt64(%q) = %d, expected false", bad, v)
			}
		}
		if v, ok := parsePositiveInt64(" 16777216\n"); !ok || v != 16777216 {
			t.Fatalf("got (%d, %v), want (16777216, true)", v, ok)
		}
	})

	t.Run("parseCgroupV2Path", func(t *testing.T) {
		p, ok := parseCgroupV2Path("0::/user.slice/user-1.slice/app.slice/lean-fast-exec-1-abcd.scope\n")
		if !ok || p != "/user.slice/user-1.slice/app.slice/lean-fast-exec-1-abcd.scope" {
			t.Fatalf("got (%q, %v)", p, ok)
		}
		if _, ok := parseCgroupV2Path("1:name=systemd:/foo\n"); ok {
			t.Fatal("should ignore cgroup v1 line")
		}
	})

	t.Run("writeCgroupKill refuses parent service cgroup or wrong basename", func(t *testing.T) {
		root := t.TempDir()
		parentDir := filepath.Join(root, "app.slice", "parent.service")
		if err := os.MkdirAll(parentDir, 0o755); err != nil {
			t.Fatal(err)
		}
		killFile := filepath.Join(parentDir, "cgroup.kill")
		if err := os.WriteFile(killFile, []byte(""), 0o600); err != nil {
			t.Fatal(err)
		}
		if writeCgroupKill(root, parentDir, "lean-fast-exec-1-abcd.scope") {
			t.Fatal("must NEVER write to a directory whose basename != unitName")
		}
		if data, _ := os.ReadFile(killFile); len(data) != 0 {
			t.Fatalf("parent cgroup.kill was modified: %q", string(data))
		}

		outside := filepath.Join(t.TempDir(), "lean-fast-exec-1-abcd.scope")
		if err := os.MkdirAll(outside, 0o755); err != nil {
			t.Fatal(err)
		}
		outKill := filepath.Join(outside, "cgroup.kill")
		if err := os.WriteFile(outKill, []byte(""), 0o600); err != nil {
			t.Fatal(err)
		}
		if writeCgroupKill(root, outside, "lean-fast-exec-1-abcd.scope") {
			t.Fatal("must reject scope dir outside cgroupRoot")
		}

		// Valid exact scope dir inside root must work.
		good := filepath.Join(root, "app.slice", "lean-fast-exec-1-abcd.scope")
		if err := os.MkdirAll(good, 0o755); err != nil {
			t.Fatal(err)
		}
		goodKill := filepath.Join(good, "cgroup.kill")
		if err := os.WriteFile(goodKill, []byte(""), 0o600); err != nil {
			t.Fatal(err)
		}
		if !writeCgroupKill(root, good, "lean-fast-exec-1-abcd.scope") {
			t.Fatal("expected writeCgroupKill to succeed on valid fake scope")
		}
		if data, _ := os.ReadFile(goodKill); string(data) != "1\n" {
			t.Fatalf("good cgroup.kill = %q, want %q", string(data), "1\n")
		}
	})

	t.Run("systemctl helpers reject glob and invalid unit names before exec", func(t *testing.T) {
		marker := filepath.Join(t.TempDir(), "should-not-run")
		fakeCtl := filepath.Join(t.TempDir(), "fake-systemctl")
		makeExecutable(t, fakeCtl, fmt.Sprintf("#!/bin/sh\necho ran > %q\nexit 0\n", marker))
		for _, badUnit := range []string{"", "*.scope", "lean-fast-*.scope", "../bad.scope", "-flag.scope"} {
			if err := systemctlKillScope(context.Background(), fakeCtl, nil, badUnit); err == nil {
				t.Fatalf("systemctlKillScope(%q) unexpectedly succeeded", badUnit)
			}
			if err := resetFailedScopeCmd(context.Background(), fakeCtl, nil, badUnit); err == nil {
				t.Fatalf("resetFailedScopeCmd(%q) unexpectedly succeeded", badUnit)
			}
			if _, err := queryScopeProps(context.Background(), fakeCtl, nil, badUnit); err == nil {
				t.Fatalf("queryScopeProps(%q) unexpectedly succeeded", badUnit)
			}
		}
		if _, err := os.Stat(marker); !os.IsNotExist(err) {
			t.Fatalf("fake systemctl was invoked for an invalid unit name")
		}
	})

	t.Run("safeScopeDir rejects traversal and mismatched unit", func(t *testing.T) {
		root := "/sys/fs/cgroup"
		if _, ok := safeScopeDir(root, "/app.slice/other.scope", "mine.scope"); ok {
			t.Fatal("expected mismatch rejection")
		}
		if _, ok := safeScopeDir(root, "/../../etc/mine.scope", "mine.scope"); ok {
			t.Fatal("expected traversal rejection")
		}
		d, ok := safeScopeDir(root, "/user.slice/app.slice/mine.scope", "mine.scope")
		if !ok || d != "/sys/fs/cgroup/user.slice/app.slice/mine.scope" {
			t.Fatalf("got (%q, %v)", d, ok)
		}
	})

	t.Run("probeSystemdRunCaps detects version-gated flags without caching errors", func(t *testing.T) {
		dir := t.TempDir()
		sd252 := filepath.Join(dir, "systemd-run-252")
		sd253 := filepath.Join(dir, "systemd-run-253")
		sd260 := filepath.Join(dir, "systemd-run-260")
		flaky := filepath.Join(dir, "systemd-run-flaky")
		makeExecutable(t, sd252, "#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'systemd 252 (252.36-1)'; else echo '  --scope'; fi\n")
		makeExecutable(t, sd253, "#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'systemd 253 (253.1)'; else echo '  --scope'; fi\n")
		makeExecutable(t, sd260, "#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'systemd 260 (260.1)'; else echo '  --expand-environment=BOOL'; fi\n")
		makeExecutable(t, flaky, "#!/bin/sh\necho 'transient error' >&2; exit 1\n")

		c252, err := probeSystemdRunCaps(context.Background(), sd252)
		if err != nil || c252.oomPolicyScope || c252.noExpandEnv {
			t.Fatalf("sd252 got (%+v, %v)", c252, err)
		}
		c253, err := probeSystemdRunCaps(context.Background(), sd253)
		if err != nil || !c253.oomPolicyScope || c253.noExpandEnv {
			t.Fatalf("sd253 got (%+v, %v)", c253, err)
		}
		c260, err := probeSystemdRunCaps(context.Background(), sd260)
		if err != nil || !c260.oomPolicyScope || !c260.noExpandEnv {
			t.Fatalf("sd260 got (%+v, %v)", c260, err)
		}
		if _, err := probeSystemdRunCaps(context.Background(), flaky); err == nil {
			t.Fatal("expected error from failing --version probe")
		}
		// Replace flaky with a working binary; previous failure must not be cached.
		makeExecutable(t, flaky, "#!/bin/sh\nif [ \"$1\" = --version ]; then echo 'systemd 258 (258)'; else echo '  --expand-environment=BOOL'; fi\n")
		cRetry, err := probeSystemdRunCaps(context.Background(), flaky)
		if err != nil || !cRetry.noExpandEnv || !cRetry.oomPolicyScope {
			t.Fatalf("expected non-cached retry to succeed, got (%+v, %v)", cRetry, err)
		}

		for _, tc := range []struct {
			raw  string
			want int
			ok   bool
		}{
			{"systemd 252 (252.36)\n+PAM\n", 252, true},
			{"systemd 253-rc1\n", 253, true},
			{"systemd 260.1\n", 260, true},
			{"", 0, false},
			{"other 260\n", 0, false},
			{"systemd 0\n", 0, false},
		} {
			got, ok := parseSystemdMajorVersion(tc.raw)
			if got != tc.want || ok != tc.ok {
				t.Errorf("parseSystemdMajorVersion(%q) = (%d, %v), want (%d, %v)", tc.raw, got, ok, tc.want, tc.ok)
			}
		}
	})

	t.Run("scanInotifyEvents detects exact create and overflow flags", func(t *testing.T) {
		mkEvent := func(mask uint32, name string) []byte {
			var nameBytes []byte
			if name != "" {
				// NUL-terminate and round up to 4-byte alignment like kernel inotify.
				nameBytes = append([]byte(name), 0)
				for len(nameBytes)%4 != 0 {
					nameBytes = append(nameBytes, 0)
				}
			}
			ev := make([]byte, syscall.SizeofInotifyEvent+len(nameBytes))
			binary.NativeEndian.PutUint32(ev[4:8], mask)
			binary.NativeEndian.PutUint32(ev[12:16], uint32(len(nameBytes)))
			copy(ev[syscall.SizeofInotifyEvent:], nameBytes)
			return ev
		}
		stream := append(mkEvent(syscall.IN_CREATE, "other.scope"), mkEvent(syscall.IN_CREATE, "target.scope")...)
		created, overflow := scanInotifyEvents(stream, "target.scope")
		if !created || overflow {
			t.Fatalf("got created=%v overflow=%v, want true/false", created, overflow)
		}
		created, overflow = scanInotifyEvents(mkEvent(syscall.IN_CREATE, "other.scope"), "target.scope")
		if created || overflow {
			t.Fatalf("got created=%v overflow=%v, want false/false", created, overflow)
		}
		created, overflow = scanInotifyEvents(mkEvent(syscall.IN_Q_OVERFLOW, ""), "target.scope")
		if created || !overflow {
			t.Fatalf("got created=%v overflow=%v, want false/true", created, overflow)
		}
	})

	t.Run("classifyStartErr distinguishes missing/perm/EAGAIN/other", func(t *testing.T) {
		code, kind, retry := classifyStartErr(syscall.ENOENT)
		if code != 127 || kind != abstract.ErrInvalidInput || retry {
			t.Fatalf("ENOENT: got (%d, %s, %v)", code, kind, retry)
		}
		code, kind, retry = classifyStartErr(syscall.EACCES)
		if code != 126 || kind != abstract.ErrInvalidInput || retry {
			t.Fatalf("EACCES: got (%d, %s, %v)", code, kind, retry)
		}
		code, kind, retry = classifyStartErr(syscall.EAGAIN)
		if code != exitCodeInfra || kind != abstract.ErrOther || !retry {
			t.Fatalf("EAGAIN: got (%d, %s, %v)", code, kind, retry)
		}
		code, kind, retry = classifyStartErr(syscall.ENOMEM)
		if code != exitCodeInfra || kind != abstract.ErrOther || retry {
			t.Fatalf("ENOMEM: got (%d, %s, %v)", code, kind, retry)
		}
	})
}

func writeFakeSystemdRun(t *testing.T, fakeBin, version, help, body string) {
	t.Helper()
	makeExecutable(t, filepath.Join(fakeBin, "systemd-run"), fmt.Sprintf(
		"#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then\n  printf '%s\\n'\n  exit 0\nfi\nif [ \"$1\" = \"--help\" ]; then\n  printf '%s\\n'\n  exit 0\nfi\n%s\n",
		version, help, body,
	))
}

func newFakeSystemdEnv(t *testing.T) (fakeBin, fakeRoot string) {
	t.Helper()
	fakeBin = t.TempDir()
	fakeRoot = t.TempDir()
	userSlice := "/user.slice/user-1.slice/user@1.service"
	sliceDir := filepath.Join(fakeRoot, "user.slice", "user-1.slice", "user@1.service", "app.slice")
	if err := os.MkdirAll(sliceDir, 0o755); err != nil {
		t.Fatal(err)
	}
	for _, p := range []string{
		filepath.Join(fakeRoot, "cgroup.controllers"),
		filepath.Join(fakeRoot, "user.slice", "user-1.slice", "user@1.service", "cgroup.controllers"),
	} {
		if err := os.WriteFile(p, []byte("cpu memory pids\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	makeExecutable(t, filepath.Join(fakeBin, "systemctl"), fmt.Sprintf(`#!/bin/sh
if printf '%%s\n' "$*" | grep -q -- '-- -.slice'; then
  printf '%s\n'
  exit 0
fi
printf 'LoadState=not-found\nActiveState=inactive\nResult=success\n'
exit 0
`, userSlice))
	return fakeBin, fakeRoot
}

func TestLinuxProbeFailClosedWithoutCgroupMemoryOrSystemd(t *testing.T) {
	exe := testBinary(t)

	t.Run("missing systemd-run in base PATH fails closed", func(t *testing.T) {
		emptyDir := t.TempDir()
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:   exe,
			MaxRamMiB: 32,
		}, withBaseEnv([]string{"PATH=" + emptyDir}))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMemoryCapMissing {
			t.Fatalf("expected ErrMemoryCapMissing, got %+v", res.Failure)
		}
	})

	t.Run("cgroup root lacking cgroup.controllers fails closed", func(t *testing.T) {
		fakeRoot := t.TempDir()
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:   exe,
			MaxRamMiB: 32,
		}, withCgroupRoot(fakeRoot))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMemoryCapMissing {
			t.Fatalf("expected ErrMemoryCapMissing, got %+v", res.Failure)
		}
	})

	t.Run("cgroup root missing memory controller token fails closed", func(t *testing.T) {
		fakeRoot := t.TempDir()
		if err := os.WriteFile(filepath.Join(fakeRoot, "cgroup.controllers"), []byte("cpu pids\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:   exe,
			MaxRamMiB: 32,
		}, withCgroupRoot(fakeRoot))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMemoryCapMissing {
			t.Fatalf("expected ErrMemoryCapMissing, got %+v", res.Failure)
		}
	})

	t.Run("user systemd slice missing delegated memory controller fails closed", func(t *testing.T) {
		fakeRoot := t.TempDir()
		if err := os.WriteFile(filepath.Join(fakeRoot, "cgroup.controllers"), []byte("cpu memory pids\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		out, err := exec.Command("systemctl", "--user", "show", "-p", "ControlGroup", "--value", "--", "-.slice").Output()
		if err != nil {
			if os.Getenv("LEAN_FAST_REQUIRE_LIVE_MEMORY_CAP") == "1" {
				t.Fatalf("no user systemd manager on host: %v", err)
			}
			t.Skip("no user systemd manager on host")
		}
		rel := strings.TrimSpace(string(out))
		sliceDir := filepath.Join(fakeRoot, filepath.FromSlash(strings.TrimPrefix(rel, "/")))
		if err := os.MkdirAll(sliceDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(sliceDir, "cgroup.controllers"), []byte("cpu pids\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:   exe,
			MaxRamMiB: 32,
		}, withCgroupRoot(fakeRoot))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMemoryCapMissing {
			t.Fatalf("expected ErrMemoryCapMissing when memory controller not delegated, got %+v", res.Failure)
		}
		if !strings.Contains(res.Failure.Message, "not delegated") {
			t.Fatalf("expected delegation reason in message, got %q", res.Failure.Message)
		}
	})

	t.Run("missing XDG_RUNTIME_DIR and DBUS_SESSION_BUS_ADDRESS fails closed", func(t *testing.T) {
		t.Setenv("XDG_RUNTIME_DIR", "")
		t.Setenv("DBUS_SESSION_BUS_ADDRESS", "")
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:   exe,
			MaxRamMiB: 32,
		})
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMemoryCapMissing {
			t.Fatalf("expected ErrMemoryCapMissing without user bus env, got %+v", res.Failure)
		}
	})

	t.Run("systemd-run exit 1 before creating scope fails closed as ErrMemoryCapMissing", func(t *testing.T) {
		fakeBin, fakeRoot := newFakeSystemdEnv(t)
		writeFakeSystemdRun(t, fakeBin, "systemd 260 (260.1)", "  --expand-environment=BOOL",
			"printf 'Failed to start transient scope unit: simulated bus failure\\n' >&2\nexit 1")
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       exe,
			MaxRamMiB:     32,
			CaptureOutput: true,
		},
			withBaseEnv([]string{"PATH=" + fakeBin + ":/usr/bin:/bin"}),
			withCgroupRoot(fakeRoot),
		)
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMemoryCapMissing {
			t.Fatalf("expected ErrMemoryCapMissing when systemd-run never created scope, got code=%d failure=%+v stderr=%q",
				res.ExitCode, res.Failure, string(res.Stderr))
		}
		if !strings.Contains(res.Failure.Message, "simulated bus failure") {
			t.Fatalf("expected stderr hint in failure message, got %q", res.Failure.Message)
		}
	})

	t.Run("systemd 252 omits OOMPolicy=kill and --expand-environment=no", func(t *testing.T) {
		fakeBin, fakeRoot := newFakeSystemdEnv(t)
		argvFile := filepath.Join(t.TempDir(), "argv.txt")
		writeFakeSystemdRun(t, fakeBin, "systemd 252 (252.36)", "  --scope",
			fmt.Sprintf("printf '%%s\\n' \"$@\" > %q\nexit 0", argvFile))
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       exe,
			MaxRamMiB:     32,
			CaptureOutput: true,
		},
			withBaseEnv([]string{"PATH=" + fakeBin + ":/usr/bin:/bin"}),
			withCgroupRoot(fakeRoot),
		)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("unexpected failure under systemd 252 fake: code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		argvBytes, err := os.ReadFile(argvFile)
		if err != nil {
			t.Fatal(err)
		}
		argvText := string(argvBytes)
		if strings.Contains(argvText, "OOMPolicy=kill") {
			t.Fatalf("systemd 252 must NOT receive -p OOMPolicy=kill:\n%s", argvText)
		}
		if strings.Contains(argvText, "--expand-environment") {
			t.Fatalf("systemd 252 must NOT receive --expand-environment:\n%s", argvText)
		}
		if !strings.Contains("\n"+argvText, "\nMemoryMax=32M\n") {
			t.Fatalf("expected MemoryMax=32M in argv:\n%s", argvText)
		}
	})

	t.Run("WithDefaultMaxRamMiB passes exact MemoryMax", func(t *testing.T) {
		fakeBin, fakeRoot := newFakeSystemdEnv(t)
		argvFile := filepath.Join(t.TempDir(), "argv.txt")
		writeFakeSystemdRun(t, fakeBin, "systemd 260 (260.1)", "  --expand-environment=BOOL",
			fmt.Sprintf("printf '%%s\\n' \"$@\" > %q\nexit 0", argvFile))

		limits := abstract.HostLimits{MaxTotalRamMiB: 64}
		for _, tc := range []struct {
			reqMiB abstract.MiB
			want   string
		}{
			{0, "MemoryMax=64M"},
			{32, "MemoryMax=32M"},
			{64, "MemoryMax=64M"},
		} {
			_ = os.Remove(argvFile)
			res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
				Command:       exe,
				MaxRamMiB:     tc.reqMiB,
				CaptureOutput: true,
			},
				WithDefaultMaxRamMiB(limits.MaxTotalRamMiB),
				withBaseEnv([]string{"PATH=" + fakeBin + ":/usr/bin:/bin"}),
				withCgroupRoot(fakeRoot),
			)
			if res.Failure != nil || res.ExitCode != 0 {
				t.Fatalf("reqMiB=%d: code=%d failure=%+v", tc.reqMiB, res.ExitCode, res.Failure)
			}
			argvBytes, err := os.ReadFile(argvFile)
			if err != nil {
				t.Fatalf("reqMiB=%d: read argv: %v", tc.reqMiB, err)
			}
			if !strings.Contains("\n"+string(argvBytes), "\n"+tc.want+"\n") {
				t.Fatalf("reqMiB=%d: expected exact argv token %s in:\n%s", tc.reqMiB, tc.want, string(argvBytes))
			}
		}
	})
}

func TestLinuxScopedNormalAndPreservedEnv(t *testing.T) {
	requireLiveMemoryCap(t)

	t.Run("captured stdout stderr and flags after double-dash", func(t *testing.T) {
		var observedUnit string
		lockCalled := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "printf 'arg=%s\\n' \"$1\"; printf 'err-msg\\n' >&2", "sh", "--collect"},
			MaxRamMiB:     64,
			CaptureOutput: true,
		},
			withScopeObserver(func(u string) { observedUnit = u }),
			WithLock(func(ctx context.Context) (ReleaseFunc, error) {
				lockCalled = true
				return func() {}, nil
			}),
		)
		defer assertUnitNotFailed(t, observedUnit)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("code=%d failure=%+v stderr=%q", res.ExitCode, res.Failure, string(res.Stderr))
		}
		if observedUnit == "" || !lockCalled {
			t.Fatalf("expected non-empty scope unit and lock invocation: observed=%q lockCalled=%v", observedUnit, lockCalled)
		}
		if string(res.Stdout) != "arg=--collect\n" {
			t.Fatalf("stdout=%q, want 'arg=--collect\\n'", string(res.Stdout))
		}
		if string(res.Stderr) != "err-msg\n" {
			t.Fatalf("stderr=%q, want 'err-msg\\n'", string(res.Stderr))
		}
	})

	t.Run("preserves literal argv tokens with dollar and percent signs", func(t *testing.T) {
		var unit string
		tokens := []string{"$HOME", "${HOME}", "$$", "$$$$", "$!", "$1", "foo$$bar", "%n%u"}
		args := append([]string{"-c", `for a in "$@"; do printf '[%s]\n' "$a"; done`, "sh"}, tokens...)
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          args,
			MaxRamMiB:     64,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) { unit = u }))
		defer assertUnitNotFailed(t, unit)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("code=%d failure=%+v stderr=%q", res.ExitCode, res.Failure, string(res.Stderr))
		}
		var want strings.Builder
		for _, tok := range tokens {
			fmt.Fprintf(&want, "[%s]\n", tok)
		}
		if string(res.Stdout) != want.String() {
			t.Fatalf("literal argv mangled:\ngot:\n%s\nwant:\n%s", string(res.Stdout), want.String())
		}
	})

	t.Run("trimmed baseEnv preserves XDG_RUNTIME_DIR and DBUS_SESSION_BUS_ADDRESS", func(t *testing.T) {
		var unit string
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "printf 'ok'"},
			MaxRamMiB:     64,
			CaptureOutput: true,
		},
			withBaseEnv([]string{"PATH=" + os.Getenv("PATH")}),
			withScopeObserver(func(u string) { unit = u }),
		)
		defer assertUnitNotFailed(t, unit)
		if res.Failure != nil || res.ExitCode != 0 || string(res.Stdout) != "ok" {
			t.Fatalf("trimmed baseEnv failed: code=%d out=%q err=%q failure=%+v",
				res.ExitCode, string(res.Stdout), string(res.Stderr), res.Failure)
		}
	})

	t.Run("ExtraEnv bus overrides do not break systemd-run and reach child", func(t *testing.T) {
		var unit string
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: "sh",
			Args:    []string{"-c", `printf 'xdg=[%s] dbus=[%s]' "$XDG_RUNTIME_DIR" "$DBUS_SESSION_BUS_ADDRESS"`},
			ExtraEnv: map[string]string{
				"XDG_RUNTIME_DIR":          "/tmp/lean-fast-custom-xdg",
				"DBUS_SESSION_BUS_ADDRESS": "",
			},
			MaxRamMiB:     64,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) { unit = u }))
		defer assertUnitNotFailed(t, unit)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("code=%d failure=%+v stderr=%q", res.ExitCode, res.Failure, string(res.Stderr))
		}
		want := "xdg=[/tmp/lean-fast-custom-xdg] dbus=[]"
		if string(res.Stdout) != want {
			t.Fatalf("stdout = %q, want %q", string(res.Stdout), want)
		}
	})

	t.Run("fast exit 1 stays ordinary non-zero exit with Failure nil", func(t *testing.T) {
		falseBin, err := exec.LookPath("false")
		if err != nil {
			t.Skip("false binary not found")
		}
		for i := 0; i < 5; i++ {
			var unit string
			res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
				Command:       falseBin,
				MaxRamMiB:     64,
				CaptureOutput: true,
			}, withScopeObserver(func(u string) { unit = u }))
			assertUnitNotFailed(t, unit)
			if res.Failure != nil || res.ExitCode != 1 {
				t.Fatalf("iter %d: expected ExitCode=1 Failure=nil, got code=%d failure=%+v", i, res.ExitCode, res.Failure)
			}
		}
	})

	t.Run("self SIGKILL is not misclassified as OOM", func(t *testing.T) {
		var unit string
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "kill -KILL $$"},
			MaxRamMiB:     64,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) { unit = u }))
		defer assertUnitNotFailed(t, unit)
		if res.Failure != nil {
			t.Fatalf("self SIGKILL misclassified as failure: %+v", res.Failure)
		}
		if res.ExitCode != 137 {
			t.Fatalf("ExitCode = %d, want 137", res.ExitCode)
		}
	})

	t.Run("PeakRamMiB sampled from live scope on normal exit", func(t *testing.T) {
		var unit string
		exe := testBinary(t)
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: exe,
			Args:    []string{"-test.run=^TestHelperProcess$"},
			ExtraEnv: map[string]string{
				"LEAN_FAST_RUNNER_HELPER": "oom-alloc",
				"LEAN_FAST_HELPER_MB":     "10",
				// Hold the allocation so the live cgroup sampler sees it before the scope exits.
				"LEAN_FAST_HELPER_HOLD_MS": "100",
			},
			MaxRamMiB:     128,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) { unit = u }))
		defer assertUnitNotFailed(t, unit)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("code=%d failure=%+v stderr=%q", res.ExitCode, res.Failure, string(res.Stderr))
		}
		if res.PeakRamMiB < 10 {
			t.Fatalf("PeakRamMiB = %d, want >= 10 MiB for 10 MiB allocation", res.PeakRamMiB)
		}
	})
}

func TestLinuxScopedOOMKill(t *testing.T) {
	requireLiveMemoryCap(t)
	exe := testBinary(t)

	t.Run("direct OOM via MemoryMax=16M", func(t *testing.T) {
		var unit string
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       exe,
			Args:          []string{"-test.run=^TestHelperProcess$"},
			ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "oom-alloc", "LEAN_FAST_HELPER_MB": "64"},
			MaxRamMiB:     16,
			Timeout:       15 * time.Second,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) { unit = u }))
		assertUnitNotFailed(t, unit)
		if res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded {
			t.Fatalf("expected ErrTotalRamExceeded, got code=%d peak=%d failure=%+v stdout=%q stderr=%q",
				res.ExitCode, res.PeakRamMiB, res.Failure, string(res.Stdout), string(res.Stderr))
		}
		if res.Failure.Retryable {
			t.Fatal("ErrTotalRamExceeded must not be retryable")
		}
		if res.ExitCode != 137 {
			t.Fatalf("ExitCode = %d, want 137", res.ExitCode)
		}
		if res.PeakRamMiB <= 0 {
			t.Fatalf("PeakRamMiB = %d, want > 0", res.PeakRamMiB)
		}
	})

	t.Run("child process OOM via WithDefaultMaxRamMiB(16)", func(t *testing.T) {
		limits := abstract.HostLimits{MaxTotalRamMiB: 16}
		var unit string
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", fmt.Sprintf("exec %q -test.run='^TestHelperProcess$'", exe)},
			ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "oom-alloc", "LEAN_FAST_HELPER_MB": "64"},
			Timeout:       15 * time.Second,
			CaptureOutput: true,
		}, WithDefaultMaxRamMiB(limits.MaxTotalRamMiB), withScopeObserver(func(u string) { unit = u }))
		assertUnitNotFailed(t, unit)
		if res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded {
			t.Fatalf("expected ErrTotalRamExceeded, got code=%d peak=%d failure=%+v",
				res.ExitCode, res.PeakRamMiB, res.Failure)
		}
		if res.PeakRamMiB <= 0 {
			t.Fatalf("PeakRamMiB = %d, want > 0", res.PeakRamMiB)
		}
	})

	t.Run("repeated OOM kills have no --collect race", func(t *testing.T) {
		for i := 0; i < 5; i++ {
			var unit string
			req := abstract.ExecRequest{
				Command:       exe,
				Args:          []string{"-test.run=^TestHelperProcess$"},
				ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "oom-alloc", "LEAN_FAST_HELPER_MB": "64"},
				MaxRamMiB:     16,
				Timeout:       15 * time.Second,
				CaptureOutput: true,
			}
			res := Run(context.Background(), abstract.Config{}, req, withScopeObserver(func(u string) { unit = u }))
			assertUnitNotFailed(t, unit)
			if res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded {
				t.Fatalf("iter %d: expected ErrTotalRamExceeded, got code=%d peak=%d failure=%+v",
					i, res.ExitCode, res.PeakRamMiB, res.Failure)
			}
			if res.PeakRamMiB <= 0 {
				t.Fatalf("iter %d: PeakRamMiB = %d, want > 0", i, res.PeakRamMiB)
			}
		}
	})
}

func TestLinuxScopedCgroupKillDetachedGrandchildren(t *testing.T) {
	requireLiveMemoryCap(t)

	t.Run("timeout kills detached setsid grandchild via cgroup.kill", func(t *testing.T) {
		var unit string
		pidFile := filepath.Join(t.TempDir(), "detached.pid")
		script := fmt.Sprintf("setsid sleep 30 </dev/null >/dev/null 2>&1 & echo $! > %q; sleep 30", pidFile)
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", script},
			MaxRamMiB:     64,
			Timeout:       time.Second,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) { unit = u }))
		assertUnitNotFailed(t, unit)
		if res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut {
			t.Fatalf("expected ErrTimedOut, got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if res.ExitCode != 124 {
			t.Fatalf("ExitCode = %d, want 124", res.ExitCode)
		}
		assertPIDFileProcessDead(t, pidFile)
	})

	t.Run("ctx cancel kills detached setsid grandchild via cgroup.kill", func(t *testing.T) {
		var unit string
		pidFile := filepath.Join(t.TempDir(), "detached.pid")
		ctx, cancel := context.WithCancel(context.Background())
		go func() {
			waitForPIDFile(t, pidFile, 3*time.Second)
			cancel()
		}()
		script := fmt.Sprintf("setsid sleep 30 </dev/null >/dev/null 2>&1 & echo $! > %q; sleep 30", pidFile)
		res := Run(ctx, abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", script},
			MaxRamMiB:     64,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) { unit = u }))
		assertUnitNotFailed(t, unit)
		if res.Failure == nil || res.Failure.Kind != abstract.ErrCanceled {
			t.Fatalf("expected ErrCanceled, got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if res.ExitCode != 130 {
			t.Fatalf("ExitCode = %d, want 130", res.ExitCode)
		}
		assertPIDFileProcessDead(t, pidFile)
	})

	t.Run("normal exit cleans up lingering detached setsid child", func(t *testing.T) {
		var unit string
		pidFile := filepath.Join(t.TempDir(), "orphan.pid")
		script := fmt.Sprintf("setsid sleep 30 </dev/null >/dev/null 2>&1 & echo $! > %q; exit 0", pidFile)
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", script},
			MaxRamMiB:     64,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) { unit = u }))
		assertUnitNotFailed(t, unit)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("expected clean exit 0, got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		assertPIDFileProcessDead(t, pidFile)
	})

	t.Run("normal exit with detached child holding captured stdout returns 0 with nil Failure", func(t *testing.T) {
		var unit string
		pidFile := filepath.Join(t.TempDir(), "holder.pid")
		// Intentionally do not close stdout on the background setsid sleep so
		// cmd.Wait hits pipeWaitDelay after sh exits 0.
		script := fmt.Sprintf("printf 'scoped-early'; setsid sleep 30 </dev/null & echo $! > %q; exit 0", pidFile)
		start := time.Now()
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", script},
			MaxRamMiB:     64,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) { unit = u }))
		elapsed := time.Since(start)
		assertUnitNotFailed(t, unit)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("expected clean ExitCode=0 Failure=nil on ErrWaitDelay, got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if string(res.Stdout) != "scoped-early" {
			t.Fatalf("stdout = %q, want 'scoped-early'", string(res.Stdout))
		}
		if elapsed > 5*time.Second {
			t.Fatalf("Run blocked for %s waiting on leaked pipe holder", elapsed)
		}
		assertPIDFileProcessDead(t, pidFile)
	})

	t.Run("external SIGKILL terminates active scoped run without OOM misclassification", func(t *testing.T) {
		pidFile := filepath.Join(t.TempDir(), "sleep.pid")
		unitCh := make(chan string, 1)
		var once sync.Once
		script := fmt.Sprintf("echo $$ > %q; exec sleep 30", pidFile)

		go func() {
			unit := <-unitCh
			waitForPIDFile(t, pidFile, 3*time.Second)
			time.Sleep(30 * time.Millisecond)
			_ = systemctlKillScope(context.Background(), "systemctl", os.Environ(), unit)
		}()

		var observed string
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", script},
			MaxRamMiB:     64,
			Timeout:       5 * time.Second,
			CaptureOutput: true,
		}, withScopeObserver(func(u string) {
			observed = u
			once.Do(func() { unitCh <- u })
		}))
		assertUnitNotFailed(t, observed)
		if res.ExitCode == 0 {
			t.Fatalf("expected non-zero ExitCode after KillScope, got 0")
		}
		if res.Failure != nil && res.Failure.Kind == abstract.ErrTotalRamExceeded {
			t.Fatalf("KillScope must not be misclassified as OOM: %+v", res.Failure)
		}
		assertPIDFileProcessDead(t, pidFile)
	})
}

func TestLinuxPTYHandoffAvoidsSIGTTIN(t *testing.T) {
	py, err := exec.LookPath("python3")
	if err != nil {
		t.Skip("python3 required for controlling PTY test")
	}
	exe := testBinary(t)

	driver := `
import os, pty, select, subprocess, sys, time
exe, ram = sys.argv[1], sys.argv[2]
master, slave = pty.openpty()
def setup_ctty():
    os.setsid()
    import fcntl, termios
    fcntl.ioctl(0, termios.TIOCSCTTY, 0)
env = os.environ.copy()
env["LEAN_FAST_RUNNER_HELPER"] = "tty-read"
env["LEAN_FAST_HELPER_RAM_MIB"] = ram
p = subprocess.Popen(
    [exe, "-test.run=^TestHelperProcess$"],
    stdin=slave, stdout=slave, stderr=slave,
    preexec_fn=setup_ctty, env=env, close_fds=True,
)
os.close(slave)
time.sleep(0.15)
os.write(master, b"hello-pty\n")
chunks = []
deadline = time.time() + 5.0
while time.time() < deadline:
    r, _, _ = select.select([master], [], [], 0.2)
    if r:
        try:
            data = os.read(master, 4096)
        except OSError:
            break
        if not data:
            break
        chunks.append(data)
    elif p.poll() is not None:
        break
rc = p.wait(timeout=2)
os.close(master)
out = b"".join(chunks).decode("utf-8", "replace")
sys.stdout.write(out)
sys.exit(rc)
`
	for _, tc := range []struct {
		name string
		ram  string
	}{
		{"uncapped", "0"},
		{"scoped_64M", "64"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if tc.ram != "0" {
				requireLiveMemoryCap(t)
			}
			ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
			defer cancel()
			cmd := exec.CommandContext(ctx, py, "-c", driver, exe, tc.ram)
			out, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("PTY driver failed (%v): output=%q", err, string(out))
			}
			if !strings.Contains(string(out), "GOT:hello-pty") {
				t.Fatalf("expected interactive stdin reply, got %q", string(out))
			}
		})
	}

	t.Run("capture_mode_controlling_tty_avoids_SIGTTIN", func(t *testing.T) {
		capDriver := strings.Replace(driver, `"tty-read"`, `"tty-capture-read"`, 1)
		capDriver = strings.Replace(capDriver, "time.sleep(0.15)\nos.write(master, b\"hello-pty\\n\")\n", "", 1)
		ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
		defer cancel()
		cmd := exec.CommandContext(ctx, py, "-c", capDriver, exe, "0")
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("PTY capture driver failed (%v): output=%q", err, string(out))
		}
		if !strings.Contains(string(out), `CAPTURED=""`) {
			t.Fatalf("expected empty captured stdin on controlling TTY, got %q", string(out))
		}
	})

	ctrlZDriver := `
import fcntl, os, pty, select, signal, subprocess, sys, termios, time
exe, ram = sys.argv[1], sys.argv[2]
master, slave = pty.openpty()
def setup_ctty():
    os.setsid()
    fcntl.ioctl(0, termios.TIOCSCTTY, 0)
env = os.environ.copy()
env["LEAN_FAST_RUNNER_HELPER"] = "tty-ctrlz"
env["LEAN_FAST_HELPER_RAM_MIB"] = ram
p = subprocess.Popen(
    [exe, "-test.run=^TestHelperProcess$"],
    stdin=slave, stdout=slave, stderr=slave,
    preexec_fn=setup_ctty, env=env, close_fds=True,
)
os.close(slave)

def read_until(token, timeout=8.0):
    buf = b""
    dl = time.time() + timeout
    while time.time() < dl:
        r, _, _ = select.select([master], [], [], 0.05)
        if r:
            try:
                chunk = os.read(master, 4096)
            except OSError:
                break
            if not chunk:
                break
            buf += chunk
            if token in buf:
                return buf
    return buf

ready = read_until(b"READY")
if b"READY" not in ready:
    sys.stderr.write(f"never saw READY: {ready!r}\n")
    p.kill()
    sys.exit(2)

# Wait until runner transfers foreground TTY to the child before sending Ctrl-Z;
# sending Ctrl-Z while the session-leader runner still owns the TTY drops SIGTSTP
# on the orphaned process group.
dl_fg = time.time() + 5.0
while time.time() < dl_fg and os.tcgetpgrp(master) == p.pid:
    time.sleep(0.01)
os.write(master, b"\x1a")
dl = time.time() + 5.0
stopped = False
while time.time() < dl:
    wpid, st = os.waitpid(p.pid, os.WUNTRACED | os.WNOHANG)
    if wpid == p.pid and os.WIFSTOPPED(st):
        stopped = True
        break
    time.sleep(0.02)
if not stopped:
    sys.stderr.write("runner did not suspend on Ctrl-Z\n")
    p.kill()
    sys.exit(3)

fg_pgid = os.tcgetpgrp(master)
own_pgid = os.getpgid(p.pid)
if fg_pgid != own_pgid:
    sys.stderr.write(f"tty fg pgid {fg_pgid} != runner pgid {own_pgid}\n")
    p.kill()
    sys.exit(4)

# Resume via SIGCONT (simulating shell fg) and send stdin line.
os.kill(p.pid, signal.SIGCONT)
time.sleep(0.1)
os.write(master, b"resumed-ok\n")
after = read_until(b"GOT:resumed-ok")
rc = p.wait(timeout=5)
os.close(master)
sys.stdout.write(after.decode("utf-8", "replace"))
sys.exit(rc)
`
	for _, tc := range []struct {
		name string
		ram  string
	}{
		{"ctrlz_uncapped", "0"},
		{"ctrlz_scoped_64M", "64"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if tc.ram != "0" {
				requireLiveMemoryCap(t)
			}
			ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
			defer cancel()
			cmd := exec.CommandContext(ctx, py, "-c", ctrlZDriver, exe, tc.ram)
			out, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("Ctrl-Z PTY driver failed (%v): output=%q", err, string(out))
			}
			if !strings.Contains(string(out), "GOT:resumed-ok") {
				t.Fatalf("expected resumed interactive reply, got %q", string(out))
			}
		})
	}

	// Simulate Ctrl-Z followed by `bg`: after the parent shell takes the
	// foreground terminal back and resumes the runner in the background, the
	// runner exiting MUST NOT steal foreground terminal ownership away from the
	// shell's process group.
	bgDriver := `
import fcntl, os, pty, select, signal, subprocess, sys, termios, time
exe, ram, release_file = sys.argv[1], sys.argv[2], sys.argv[3]
master, slave = pty.openpty()

# Launch an outer session leader ("shell") owning the PTY slave so the runner
# occupies its own distinct job process group in the same session.
shell_code = """
import fcntl, os, signal, subprocess, sys, termios, time
signal.signal(signal.SIGTTOU, signal.SIG_IGN)
exe, ram, release_file = sys.argv[1], sys.argv[2], sys.argv[3]
shell_pgid = os.getpgrp()
env = os.environ.copy()
env["LEAN_FAST_RUNNER_HELPER"] = "tty-bg"
env["LEAN_FAST_HELPER_RAM_MIB"] = ram
env["LEAN_FAST_BG_RELEASE_FILE"] = release_file
def child_setup():
    os.setpgid(0, 0)
    os.tcsetpgrp(0, os.getpid())
p = subprocess.Popen(
    [exe, "-test.run=^TestHelperProcess$"],
    preexec_fn=child_setup,
    env=env,
)
dl = time.time() + 10.0
stopped = False
while time.time() < dl:
    wpid, st = os.waitpid(p.pid, os.WUNTRACED | os.WNOHANG)
    if wpid == p.pid:
        if os.WIFSTOPPED(st):
            stopped = True
            break
        sys.stderr.write(f"child exited before stop: status={st}\\n")
        sys.exit(11)
    time.sleep(0.01)
if not stopped:
    sys.stderr.write("timeout waiting for stopped runner\\n")
    p.kill()
    sys.exit(12)
# Take terminal back to shell (like bash before running bg).
os.tcsetpgrp(0, shell_pgid)
with open(release_file, "w") as f:
    f.write("go")
# Resume runner in background without giving it the terminal.
os.kill(p.pid, signal.SIGCONT)
rc = p.wait(timeout=10)
fg_after = os.tcgetpgrp(0)
if fg_after != shell_pgid:
    sys.stderr.write(f"STOLEN_FG:{fg_after}!={shell_pgid}\\n")
    sys.exit(13)
sys.stdout.write(f"BG_OK rc={rc}\\n")
sys.stdout.flush()
sys.exit(rc)
"""

def setup_session():
    os.setsid()
    fcntl.ioctl(0, termios.TIOCSCTTY, 0)

sh = subprocess.Popen(
    [sys.executable, "-c", shell_code, exe, ram, release_file],
    stdin=slave, stdout=slave, stderr=slave,
    preexec_fn=setup_session, close_fds=True,
)
os.close(slave)

buf = b""
dl = time.time() + 8.0
sent_ctrlz = False
child_pid = None
while time.time() < dl:
    r, _, _ = select.select([master], [], [], 0.05)
    if r:
        try:
            chunk = os.read(master, 4096)
        except OSError:
            break
        if not chunk:
            break
        buf += chunk
        if child_pid is None and b"READY:" in buf:
            for line in buf.splitlines():
                if line.startswith(b"READY:"):
                    try:
                        child_pid = int(line.split(b":", 1)[1].strip())
                    except ValueError:
                        pass
        if b"BG_OK" in buf:
            break
    elif sh.poll() is not None:
        break
    if not sent_ctrlz and child_pid is not None:
        try:
            if os.tcgetpgrp(master) == child_pid:
                sent_ctrlz = True
                os.write(master, b"\x1a")
        except OSError:
            pass

rc = sh.wait(timeout=5)
os.close(master)
sys.stdout.write(buf.decode("utf-8", "replace"))
sys.exit(rc)
`
	for _, tc := range []struct {
		name string
		ram  string
	}{
		{"ctrlz_bg_uncapped", "0"},
		{"ctrlz_bg_scoped_64M", "64"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if tc.ram != "0" {
				requireLiveMemoryCap(t)
			}
			ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
			defer cancel()
			releaseFile := filepath.Join(t.TempDir(), "release")
			cmd := exec.CommandContext(ctx, py, "-c", bgDriver, exe, tc.ram, releaseFile)
			out, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("Ctrl-Z bg driver failed (%v): output=%q", err, string(out))
			}
			if !strings.Contains(string(out), "BG_OK rc=0") {
				t.Fatalf("expected BG_OK rc=0, got %q", string(out))
			}
		})
	}
}

func TestLinuxScopedCustomSliceAndUnit(t *testing.T) {
	t.Run("memgate slice sets MEMRUN_JOB and pins the slice", func(t *testing.T) {
		requireLiveMemoryCap(t)
		unit := fmt.Sprintf("lean-fast-%d-%08x.scope", os.Getpid(), uint32(time.Now().UnixNano()))
		var observed string
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", `cg=$(sed -n 's/^0:://p' /proc/self/cgroup); printf '%s\n%s\n' "$MEMRUN_JOB" "$cg"; cat "/sys/fs/cgroup$cg/memory.max"`},
			MaxRamMiB:     64,
			CaptureOutput: true,
			ExtraEnv:      map[string]string{memrunJobEnv: "caller-value"},
		},
			WithSlice(memgateSlice),
			WithScopeUnitFunc(func() string { return unit }),
			withScopeObserver(func(u string) { observed = u }),
		)
		defer assertUnitNotFailed(t, observed)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("code=%d failure=%+v stderr=%q", res.ExitCode, res.Failure, res.Stderr)
		}
		if observed != unit {
			t.Fatalf("observed=%q, want %q", observed, unit)
		}
		lines := strings.Split(strings.TrimSpace(string(res.Stdout)), "\n")
		if len(lines) != 3 || lines[0] != unit || !strings.HasSuffix(lines[1], "/"+memgateSlice+"/"+unit) || lines[2] != fmt.Sprint(64*mibBytes) {
			t.Fatalf("stdout = %q, want MEMRUN_JOB, memgate.slice cgroup, and a 64 MiB memory.max", lines)
		}
	})

	t.Run("unit chosen by the lock names the scope", func(t *testing.T) {
		requireLiveMemoryCap(t)
		var chosen, observed string
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", `printf '%s' "$MEMRUN_JOB"`},
			MaxRamMiB:     64,
			CaptureOutput: true,
		},
			WithSlice(memgateSlice),
			WithScopeUnitFunc(func() string { return chosen }),
			withScopeObserver(func(u string) { observed = u }),
			WithLock(func(context.Context) (ReleaseFunc, error) {
				chosen = fmt.Sprintf("lean-fast-%d-%08x.scope", os.Getpid(), uint32(time.Now().UnixNano()))
				return func() {}, nil
			}),
		)
		defer assertUnitNotFailed(t, observed)
		if res.Failure != nil || observed != chosen || string(res.Stdout) != chosen {
			t.Fatalf("run = %+v observed=%q MEMRUN_JOB=%q, want both %q", res.Failure, observed, res.Stdout, chosen)
		}
	})

	t.Run("invalid unit from the lock fails after release", func(t *testing.T) {
		requireLiveMemoryCap(t)
		released := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{Command: "true", MaxRamMiB: 64},
			WithScopeUnitFunc(func() string { return "" }),
			WithLock(func(context.Context) (ReleaseFunc, error) {
				return func() { released = true }, nil
			}),
		)
		if res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput || !released {
			t.Fatalf("run = %+v released=%v, want ErrInvalidInput and a released lock", res.Failure, released)
		}
	})

	t.Run("default slice leaves MEMRUN_JOB alone", func(t *testing.T) {
		requireLiveMemoryCap(t)
		var observed string
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", `printf '%s' "${MEMRUN_JOB-unset}"; sed -n 's/^0:://p' /proc/self/cgroup >&2`},
			MaxRamMiB:     64,
			CaptureOutput: true,
		}, withBaseEnv(append(os.Environ(), "MEMRUN_JOB=")), withScopeObserver(func(u string) { observed = u }))
		defer assertUnitNotFailed(t, observed)
		if res.Failure != nil || string(res.Stdout) != "" || !strings.Contains(string(res.Stderr), "/app.slice/"+observed) {
			t.Fatalf("default slice run = stdout %q stderr %q failure %+v", res.Stdout, res.Stderr, res.Failure)
		}
	})
}

func TestCleanupAfterExitRetriesResetFailedOnKillInvoked(t *testing.T) {
	runCase := func(t *testing.T, killInvoked bool) string {
		t.Helper()
		tmp := t.TempDir()
		logFile, countFile, fakeCtl := filepath.Join(tmp, "ctl.log"), filepath.Join(tmp, "show.count"), filepath.Join(tmp, "systemctl")
		makeExecutable(t, fakeCtl, fmt.Sprintf(`#!/bin/sh
printf '%%s\n' "$*" >> %q
case "$*" in *" show "*)
  n=0; [ -f %q ] && n=$(cat %q); n=$((n + 1)); printf '%%s' "$n" > %q
  [ "$n" -eq 1 ] && printf 'LoadState=loaded\nActiveState=deactivating\nResult=signal\n' || printf 'LoadState=loaded\nActiveState=failed\nResult=signal\n'
;; esac
exit 0
`, logFile, countFile, countFile, countFile))
		unit := "lean-fast-exec-1-deadbeef.scope"
		cgroupRoot := filepath.Join(tmp, "cg")
		scopeDir := filepath.Join(cgroupRoot, "app.slice", unit)
		if err := os.MkdirAll(scopeDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(scopeDir, "cgroup.kill"), nil, 0o600); err != nil {
			t.Fatal(err)
		}
		r := &scopedRun{
			p:       runParams{scopeUnit: unit, systemdCtlEnv: []string{"PATH=" + os.Getenv("PATH")}},
			launch:  scopeLaunch{systemctlBin: fakeCtl},
			tracker: &scopeTracker{cgroupRoot: cgroupRoot, unitName: unit, candidateDir: scopeDir},
		}
		r.cleanupAfterExit(context.Background(), procExit{killInvoked: killInvoked}, scopeExitState{
			props: scopeProps{LoadState: "loaded", ActiveState: "active"}, propsValid: true,
		})
		data, err := os.ReadFile(logFile)
		if err != nil {
			t.Fatal(err)
		}
		return string(data)
	}
	if log := runCase(t, true); strings.Count(log, "reset-failed") != 2 {
		t.Fatalf("killInvoked reset-failed count = %d, want 2:\n%s", strings.Count(log, "reset-failed"), log)
	}
	if log := runCase(t, false); strings.Count(log, "reset-failed") != 1 {
		t.Fatalf("normal reset-failed count = %d, want 1:\n%s", strings.Count(log, "reset-failed"), log)
	}
}

func TestKillUncappedTreeFallbackUsesProcessHandle(t *testing.T) {
	origKillPG := killProcessGroupFn
	t.Cleanup(func() { killProcessGroupFn = origKillPG })
	killProcessGroupFn = func(int) error { return syscall.EPERM }

	t.Run("kills live child when process group signal fails", func(t *testing.T) {
		cmd := exec.Command("sleep", "30")
		if err := cmd.Start(); err != nil {
			t.Fatal(err)
		}
		waitDone := make(chan error, 1)
		go func() { waitDone <- cmd.Wait() }()
		var reaped bool
		t.Cleanup(func() {
			if !reaped {
				_ = cmd.Process.Kill()
				<-waitDone
			}
		})
		if !killUncappedTree(cmd.Process) {
			t.Fatal("expected fallback kill on live child to succeed")
		}
		select {
		case err := <-waitDone:
			reaped = true
			if err == nil {
				t.Fatal("expected child to exit from SIGKILL")
			}
		case <-time.After(3 * time.Second):
			t.Fatal("child did not exit after fallback kill")
		}
	})

	t.Run("does not signal reused pid after reap", func(t *testing.T) {
		unrelated := exec.Command("sleep", "30")
		if err := unrelated.Start(); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() {
			_ = unrelated.Process.Kill()
			_ = unrelated.Wait()
		})

		reaped := exec.Command("true")
		if err := reaped.Start(); err != nil {
			t.Fatal(err)
		}
		if err := reaped.Wait(); err != nil {
			t.Fatal(err)
		}
		reaped.Process.Pid = unrelated.Process.Pid

		if killUncappedTree(reaped.Process) {
			t.Fatal("expected fallback kill on already-reaped process handle to return false")
		}
		if err := syscall.Kill(unrelated.Process.Pid, 0); err != nil {
			t.Fatalf("unrelated process %d was signaled after reap: %v", unrelated.Process.Pid, err)
		}
	})
}

func TestKillUncappedTreeDoesNotKillReusedProcessGroupLeader(t *testing.T) {
	unrelated := exec.Command("sleep", "30")
	unrelated.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	if err := unrelated.Start(); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() {
		_ = syscall.Kill(-unrelated.Process.Pid, syscall.SIGKILL)
		_ = unrelated.Wait()
	})

	reaped := exec.Command("true")
	reaped.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	if err := reaped.Start(); err != nil {
		t.Fatal(err)
	}
	if err := reaped.Wait(); err != nil {
		t.Fatal(err)
	}
	reaped.Process.Pid = unrelated.Process.Pid

	if killUncappedTree(reaped.Process) {
		t.Fatal("expected killUncappedTree on already-reaped handle to return false without signaling reused PGID")
	}
	if err := syscall.Kill(-unrelated.Process.Pid, 0); err != nil {
		t.Fatalf("unrelated process group %d was killed after reap: %v", unrelated.Process.Pid, err)
	}
}
