package runner

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

// Compile-time check that newExecFn matches the approved abstract.ExecFn type.
var _ abstract.ExecFn = newExecFn()

// TestHelperProcess runs deterministic child workloads via os.Executable() so
// unit tests do not depend on external shells or toolchains where avoided.
func TestHelperProcess(t *testing.T) {
	mode := os.Getenv("LEAN_FAST_RUNNER_HELPER")
	if mode == "" {
		return
	}
	switch mode {
	case "nested-exec":
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: os.Args[0],
		})
		if res.Failure == nil {
			fmt.Fprintln(os.Stdout, "NESTED=nil")
			os.Exit(10)
		}
		fmt.Fprintf(os.Stdout, "NESTED=%s\n", res.Failure.Kind)
		os.Exit(0)
	case "oom-alloc":
		mb := 64
		if raw := os.Getenv("LEAN_FAST_HELPER_MB"); raw != "" {
			if n, err := strconv.Atoi(raw); err == nil && n > 0 {
				mb = n
			}
		}
		// Touch every page so Linux faults physical anonymous frames rather
		// than reserving unbacked virtual address space.
		buf := make([]byte, mb*1024*1024)
		for i := 0; i < len(buf); i += 4096 {
			buf[i] = byte(i + 1)
		}
		fmt.Fprintf(os.Stdout, "ALLOCATED=%d\n", len(buf))
		if raw := os.Getenv("LEAN_FAST_HELPER_HOLD_MS"); raw != "" {
			if ms, err := strconv.Atoi(raw); err == nil && ms > 0 {
				time.Sleep(time.Duration(ms) * time.Millisecond)
			}
		}
		runtime.KeepAlive(buf)
		os.Exit(0)
	case "spam-output":
		chunk := bytes.Repeat([]byte("A"), 4096)
		errChunk := bytes.Repeat([]byte("E"), 4096)
		for i := 0; i < 64; i++ {
			_, _ = os.Stdout.Write(chunk)
			_, _ = os.Stderr.Write(errChunk)
		}
		os.Exit(0)
	case "print-sentinel":
		fmt.Fprintf(os.Stdout, "SENTINEL=%q\n", os.Getenv(SentinelEnvVar))
		os.Exit(0)
	case "print-env-cwd":
		wd, _ := os.Getwd()
		fmt.Fprintf(os.Stdout, "CWD=%s\nFOO=%s\nSENTINEL=%s\n", wd, os.Getenv("FOO"), os.Getenv(SentinelEnvVar))
		os.Exit(0)
	case "tty-bg":
		maxRam := abstract.MiB(0)
		if raw := os.Getenv("LEAN_FAST_HELPER_RAM_MIB"); raw != "" {
			if n, err := strconv.ParseInt(raw, 10, 64); err == nil {
				maxRam = abstract.MiB(n)
			}
		}
		// `exec` keeps the job leader the only process. Without it dash vforks
		// `sleep` right after READY; a Ctrl-Z in that window stops the vfork
		// child before execve while the leader waits uninterruptibly in vfork,
		// so no parent (runner or shell) ever sees WIFSTOPPED.
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "printf 'READY\\n'; exec sleep 0.6"},
			Timeout:       10 * time.Second,
			MaxRamMiB:     maxRam,
			CaptureOutput: false,
		})
		if res.Failure != nil {
			fmt.Fprintf(os.Stderr, "TTY_FAIL=%s:%s\n", res.Failure.Kind, res.Failure.Message)
			os.Exit(42)
		}
		os.Exit(res.ExitCode)
	case "tty-ctrlz":
		maxRam := abstract.MiB(0)
		if raw := os.Getenv("LEAN_FAST_HELPER_RAM_MIB"); raw != "" {
			if n, err := strconv.ParseInt(raw, 10, 64); err == nil {
				maxRam = abstract.MiB(n)
			}
		}
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "printf 'READY\\n'; IFS= read -r line; printf 'GOT:%s\\n' \"$line\""},
			Timeout:       10 * time.Second,
			MaxRamMiB:     maxRam,
			CaptureOutput: false,
		})
		if res.Failure != nil {
			fmt.Fprintf(os.Stderr, "TTY_FAIL=%s:%s\n", res.Failure.Kind, res.Failure.Message)
			os.Exit(42)
		}
		os.Exit(res.ExitCode)
	case "tty-read":
		cfg := abstract.Config{}
		maxRam := abstract.MiB(0)
		if raw := os.Getenv("LEAN_FAST_HELPER_RAM_MIB"); raw != "" {
			if n, err := strconv.ParseInt(raw, 10, 64); err == nil {
				maxRam = abstract.MiB(n)
			}
		}
		res := Run(context.Background(), cfg, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "IFS= read -r line; printf 'GOT:%s\\n' \"$line\""},
			Timeout:       5 * time.Second,
			MaxRamMiB:     maxRam,
			CaptureOutput: false,
		})
		if res.Failure != nil {
			fmt.Fprintf(os.Stderr, "TTY_FAIL=%s:%s\n", res.Failure.Kind, res.Failure.Message)
			os.Exit(42)
		}
		os.Exit(res.ExitCode)
	default:
		fmt.Fprintf(os.Stderr, "unknown helper mode %q\n", mode)
		os.Exit(99)
	}
}

func testBinary(t *testing.T) string {
	t.Helper()
	exe, err := os.Executable()
	if err != nil {
		t.Fatalf("os.Executable: %v", err)
	}
	return exe
}

func makeExecutable(t *testing.T, path, content string) {
	t.Helper()
	if err := os.WriteFile(path, []byte(content), 0o755); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}

func TestValidateInputsBeforeLock(t *testing.T) {
	tmp := t.TempDir()
	regularFile := filepath.Join(tmp, "not-a-dir")
	if err := os.WriteFile(regularFile, []byte("x"), 0o644); err != nil {
		t.Fatal(err)
	}

	cases := []struct {
		name string
		cfg  abstract.Config
		req  abstract.ExecRequest
		opts []Option
	}{
		{
			name: "empty command",
			req:  abstract.ExecRequest{Command: ""},
		},
		{
			name: "whitespace command",
			req:  abstract.ExecRequest{Command: "   \t\n"},
		},
		{
			name: "nul in command",
			req:  abstract.ExecRequest{Command: "echo\x00x"},
		},
		{
			name: "nul in arg",
			req:  abstract.ExecRequest{Command: "echo", Args: []string{"ok", "bad\x00arg"}},
		},
		{
			name: "nul in workdir",
			req:  abstract.ExecRequest{Command: "echo", WorkDir: "a\x00b"},
		},
		{
			name: "negative timeout",
			req:  abstract.ExecRequest{Command: "echo", Timeout: -time.Millisecond},
		},
		{
			name: "negative max ram",
			req:  abstract.ExecRequest{Command: "echo", MaxRamMiB: -1},
		},
		{
			name: "negative default max ram",
			req:  abstract.ExecRequest{Command: "echo"},
			opts: []Option{WithDefaultMaxRamMiB(-1)},
		},
		{
			name: "overflow default max ram",
			req:  abstract.ExecRequest{Command: "echo"},
			opts: []Option{WithDefaultMaxRamMiB(abstract.MiB(math.MaxInt64))},
		},
		{
			name: "overflow default max ram with small request",
			req:  abstract.ExecRequest{Command: "echo", MaxRamMiB: 16},
			opts: []Option{WithDefaultMaxRamMiB(abstract.MiB(math.MaxInt64))},
		},
		{
			name: "negative cfg queue wait",
			cfg:  abstract.Config{MaxQueueWait: -time.Second},
			req:  abstract.ExecRequest{Command: "echo"},
		},
		{
			name: "overflow max ram",
			req:  abstract.ExecRequest{Command: "echo", MaxRamMiB: abstract.MiB(math.MaxInt64)},
		},
		{
			name: "overflow max ram even with positive host ceiling",
			req:  abstract.ExecRequest{Command: "echo", MaxRamMiB: abstract.MiB(math.MaxInt64)},
			opts: []Option{WithDefaultMaxRamMiB(128)},
		},
		{
			name: "empty extra env key",
			req:  abstract.ExecRequest{Command: "echo", ExtraEnv: map[string]string{"": "v"}},
		},
		{
			name: "extra env key contains equals",
			req:  abstract.ExecRequest{Command: "echo", ExtraEnv: map[string]string{"A=B": "v"}},
		},
		{
			name: "extra env value contains nul",
			req:  abstract.ExecRequest{Command: "echo", ExtraEnv: map[string]string{"A": "x\x00y"}},
		},
		{
			name: "missing workdir",
			req:  abstract.ExecRequest{Command: "echo", WorkDir: abstract.DirPath(filepath.Join(tmp, "missing"))},
		},
		{
			name: "file as workdir",
			req:  abstract.ExecRequest{Command: "echo", WorkDir: abstract.DirPath(regularFile)},
		},
		{
			name: "missing cfg project dir",
			cfg:  abstract.Config{ProjectDir: abstract.DirPath(filepath.Join(tmp, "no-proj"))},
			req:  abstract.ExecRequest{Command: "echo"},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			lockCalled := false
			opts := append([]Option{
				WithBaseEnv([]string{"PATH=/usr/bin:/bin"}),
				WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
					lockCalled = true
					return func() {}, nil
				}),
			}, tc.opts...)
			res := Run(context.Background(), tc.cfg, tc.req, opts...)
			if lockCalled {
				t.Fatal("lock hook must not be called on invalid input")
			}
			if res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
				t.Fatalf("expected ErrInvalidInput, got %+v", res.Failure)
			}
			if res.ExitCode == 0 {
				t.Fatalf("expected non-zero ExitCode, got 0")
			}
		})
	}
}

func TestResolveExecutableExitCodes(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX permission tests require Unix")
	}
	dir := t.TempDir()
	binDir1 := filepath.Join(dir, "bin1")
	binDir2 := filepath.Join(dir, "bin2")
	subDir := filepath.Join(binDir1, "subtool")
	for _, d := range []string{binDir1, binDir2, subDir} {
		if err := os.MkdirAll(d, 0o755); err != nil {
			t.Fatal(err)
		}
	}

	nonExec := filepath.Join(binDir1, "noexec")
	if err := os.WriteFile(nonExec, []byte("#!/bin/sh\necho hi\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	shadowNoExec := filepath.Join(binDir1, "shadow")
	if err := os.WriteFile(shadowNoExec, []byte("#!/bin/sh\nexit 9\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	shadowExec := filepath.Join(binDir2, "shadow")
	makeExecutable(t, shadowExec, "#!/bin/sh\nprintf 'from-bin2'\n")

	relExec := filepath.Join(dir, "reltool")
	makeExecutable(t, relExec, "#!/bin/sh\nprintf 'rel-ok'\n")

	linkTarget := filepath.Join(binDir2, "realbin")
	makeExecutable(t, linkTarget, "#!/bin/sh\nprintf '%s' \"$0\"\n")
	linkPath := filepath.Join(binDir2, "symlink-tool")
	if err := os.Symlink(linkTarget, linkPath); err != nil {
		t.Fatal(err)
	}

	pathVal := binDir1 + string(os.PathListSeparator) + binDir2

	t.Run("missing bare command returns 127", func(t *testing.T) {
		lockCalled := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: "definitely-not-a-real-binary-xyz",
		}, WithBaseEnv([]string{"PATH=" + pathVal}), WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
			lockCalled = true
			return func() {}, nil
		}))
		if lockCalled {
			t.Fatal("lock must not be called for missing binary")
		}
		if res.ExitCode != 127 {
			t.Fatalf("ExitCode = %d, want 127", res.ExitCode)
		}
		if res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("expected ErrInvalidInput, got %+v", res.Failure)
		}
	})

	t.Run("missing absolute command returns 127", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: filepath.Join(dir, "does-not-exist"),
		}, WithBaseEnv([]string{"PATH=" + pathVal}))
		if res.ExitCode != 127 || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("got code=%d failure=%+v, want 127/ErrInvalidInput", res.ExitCode, res.Failure)
		}
	})

	t.Run("missing relative command returns 127", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: "./no-such-rel",
			WorkDir: abstract.DirPath(dir),
		}, WithBaseEnv([]string{"PATH=" + pathVal}))
		if res.ExitCode != 127 || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("got code=%d failure=%+v, want 127/ErrInvalidInput", res.ExitCode, res.Failure)
		}
	})

	t.Run("empty PATH rejects bare command with 127", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: "shadow",
		}, WithBaseEnv([]string{}))
		if res.ExitCode != 127 || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("got code=%d failure=%+v, want 127/ErrInvalidInput", res.ExitCode, res.Failure)
		}
	})

	t.Run("directory as explicit command returns 126", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: subDir,
		}, WithBaseEnv([]string{"PATH=" + pathVal}))
		if res.ExitCode != 126 || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("got code=%d failure=%+v, want 126/ErrInvalidInput", res.ExitCode, res.Failure)
		}
	})

	t.Run("non-executable explicit path returns 126", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: nonExec,
		}, WithBaseEnv([]string{"PATH=" + pathVal}))
		if res.ExitCode != 126 || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("got code=%d failure=%+v, want 126/ErrInvalidInput", res.ExitCode, res.Failure)
		}
	})

	t.Run("non-executable on PATH returns 126", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: "noexec",
		}, WithBaseEnv([]string{"PATH=" + pathVal}))
		if res.ExitCode != 126 || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("got code=%d failure=%+v, want 126/ErrInvalidInput", res.ExitCode, res.Failure)
		}
	})

	t.Run("directory on PATH skipped returns 127 when alone", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: "subtool",
		}, WithBaseEnv([]string{"PATH=" + pathVal}))
		if res.ExitCode != 127 || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("got code=%d failure=%+v, want 127/ErrInvalidInput", res.ExitCode, res.Failure)
		}
	})

	t.Run("non-executable shadowed by later executable in PATH succeeds", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "shadow",
			CaptureOutput: true,
		}, WithBaseEnv([]string{"PATH=" + pathVal}))
		if res.Failure != nil || res.ExitCode != 0 || string(res.Stdout) != "from-bin2" {
			t.Fatalf("got code=%d out=%q err=%+v, want 0 'from-bin2'", res.ExitCode, string(res.Stdout), res.Failure)
		}
	})

	t.Run("ExtraEnv PATH overrides baseEnv PATH for resolution", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "shadow",
			ExtraEnv:      map[string]string{"PATH": binDir2},
			CaptureOutput: true,
		}, WithBaseEnv([]string{"PATH=" + binDir1}))
		if res.Failure != nil || res.ExitCode != 0 || string(res.Stdout) != "from-bin2" {
			t.Fatalf("got code=%d out=%q failure=%+v", res.ExitCode, string(res.Stdout), res.Failure)
		}
	})

	t.Run("relative command resolved against WorkDir", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "./reltool",
			WorkDir:       abstract.DirPath(dir),
			CaptureOutput: true,
		})
		if res.Failure != nil || res.ExitCode != 0 || string(res.Stdout) != "rel-ok" {
			t.Fatalf("got code=%d out=%q failure=%+v", res.ExitCode, string(res.Stdout), res.Failure)
		}
	})

	t.Run("symlink preserves basename in argv0", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "symlink-tool",
			ExtraEnv:      map[string]string{"PATH": binDir2},
			CaptureOutput: true,
		})
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if filepath.Base(string(res.Stdout)) != "symlink-tool" {
			t.Fatalf("expected symlink basename in argv[0], got %q", string(res.Stdout))
		}
	})
}

func TestRecursiveExecGuard(t *testing.T) {
	t.Run("refuses immediately when sentinel active in base env", func(t *testing.T) {
		for _, env := range [][]string{
			{SentinelEnvVar + "=1", "PATH=/usr/bin:/bin"},
			{SentinelEnvVar + "=true", "PATH=/usr/bin:/bin"},
			{SentinelEnvVar + "=1", SentinelEnvVar + "=0", "PATH=/usr/bin:/bin"},
		} {
			lockCalled := false
			res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
				Command: "nonexistent-should-not-resolve",
			}, WithBaseEnv(env), WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
				lockCalled = true
				return func() {}, nil
			}))
			if lockCalled {
				t.Fatalf("lock must not be called for recursive exec (%v)", env)
			}
			if res.Failure == nil || res.Failure.Kind != abstract.ErrRecursiveExec {
				t.Fatalf("expected ErrRecursiveExec for env %v, got %+v", env, res.Failure)
			}
			if res.ExitCode == 0 {
				t.Fatalf("expected non-zero ExitCode for recursive exec")
			}
		}
	})

	t.Run("sentinel 0 or empty does not falsely trigger", func(t *testing.T) {
		exe := testBinary(t)
		for _, val := range []string{"", "0"} {
			res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
				Command:       exe,
				Args:          []string{"-test.run=^TestHelperProcess$"},
				ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "print-sentinel"},
				CaptureOutput: true,
			}, WithBaseEnv([]string{SentinelEnvVar + "=" + val}))
			if res.Failure != nil || res.ExitCode != 0 {
				t.Fatalf("val=%q: unexpected failure code=%d failure=%+v stderr=%q", val, res.ExitCode, res.Failure, string(res.Stderr))
			}
			if !strings.Contains(string(res.Stdout), `SENTINEL="1"`) {
				t.Fatalf("expected forced child sentinel=1, got %q", string(res.Stdout))
			}
		}
	})

	t.Run("ExtraEnv cannot clear recursion sentinel in child", func(t *testing.T) {
		exe := testBinary(t)
		for _, attempt := range []string{"", "0"} {
			res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
				Command: exe,
				Args:    []string{"-test.run=^TestHelperProcess$"},
				ExtraEnv: map[string]string{
					"LEAN_FAST_RUNNER_HELPER": "print-sentinel",
					SentinelEnvVar:            attempt,
				},
				CaptureOutput: true,
			})
			if res.Failure != nil || res.ExitCode != 0 {
				t.Fatalf("unexpected failure code=%d failure=%+v", res.ExitCode, res.Failure)
			}
			if !strings.Contains(string(res.Stdout), `SENTINEL="1"`) {
				t.Fatalf("ExtraEnv bypassed sentinel with %q: stdout=%q", attempt, string(res.Stdout))
			}
		}
	})

	t.Run("real nested child calling Run hits ErrRecursiveExec", func(t *testing.T) {
		exe := testBinary(t)
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       exe,
			Args:          []string{"-test.run=^TestHelperProcess$"},
			ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "nested-exec"},
			CaptureOutput: true,
		})
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("outer Run failed: code=%d failure=%+v stderr=%q", res.ExitCode, res.Failure, string(res.Stderr))
		}
		want := fmt.Sprintf("NESTED=%s", abstract.ErrRecursiveExec)
		if !strings.Contains(string(res.Stdout), want) {
			t.Fatalf("stdout = %q, want substring %q", string(res.Stdout), want)
		}
	})
}

func TestPreCanceledContext(t *testing.T) {
	exe := testBinary(t)

	t.Run("canceled context", func(t *testing.T) {
		ctx, cancel := context.WithCancel(context.Background())
		cancel()
		lockCalled := false
		res := Run(ctx, abstract.Config{}, abstract.ExecRequest{
			Command: exe,
		}, WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
			lockCalled = true
			return func() {}, nil
		}))
		if lockCalled {
			t.Fatal("lock must not be called when ctx already canceled")
		}
		if res.Failure == nil || res.Failure.Kind != abstract.ErrCanceled || res.ExitCode != 130 {
			t.Fatalf("got code=%d failure=%+v, want 130/ErrCanceled", res.ExitCode, res.Failure)
		}
	})

	t.Run("expired context deadline", func(t *testing.T) {
		ctx, cancel := context.WithDeadline(context.Background(), time.Now().Add(-time.Second))
		defer cancel()
		res := Run(ctx, abstract.Config{}, abstract.ExecRequest{
			Command: exe,
		})
		if res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut || res.ExitCode != 124 {
			t.Fatalf("got code=%d failure=%+v, want 124/ErrTimedOut", res.ExitCode, res.Failure)
		}
	})
}

func TestFailClosedMemoryCapProbe(t *testing.T) {
	exe := testBinary(t)
	probeErr := errors.New("simulated missing cgroup v2 delegation")

	t.Run("explicit MaxRamMiB fails closed before lock", func(t *testing.T) {
		lockCalled := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:   exe,
			MaxRamMiB: 64,
		},
			WithMemoryCapProbe(func(context.Context, []string) error { return probeErr }),
			WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
				lockCalled = true
				return func() {}, nil
			}),
		)
		if lockCalled {
			t.Fatal("lock must not be acquired if memory cap probe fails")
		}
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMemoryCapMissing {
			t.Fatalf("expected ErrMemoryCapMissing, got %+v", res.Failure)
		}
		if res.Failure.Retryable {
			t.Fatal("ErrMemoryCapMissing must not be retryable")
		}
		if !strings.Contains(res.Failure.Message, "simulated missing cgroup v2") {
			t.Fatalf("unexpected failure message: %q", res.Failure.Message)
		}
	})

	t.Run("default host max RAM triggers probe when req.MaxRamMiB is 0", func(t *testing.T) {
		limits := abstract.HostLimits{MaxTotalRamMiB: 128}
		fn := newExecFn(
			WithDefaultMaxRamMiB(limits.MaxTotalRamMiB),
			WithMemoryCapProbe(func(context.Context, []string) error { return probeErr }),
		)
		res := fn(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: exe,
		})
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMemoryCapMissing {
			t.Fatalf("expected ErrMemoryCapMissing via WithDefaultMaxRamMiB, got %+v", res.Failure)
		}
	})

	t.Run("request exceeding host total RAM limit fails fast without clamping", func(t *testing.T) {
		limits := abstract.HostLimits{MaxTotalRamMiB: 128}
		probeCalled := false
		lockCalled := false
		observerCalled := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:   exe,
			MaxRamMiB: 129,
		},
			WithDefaultMaxRamMiB(limits.MaxTotalRamMiB),
			WithMemoryCapProbe(func(context.Context, []string) error {
				probeCalled = true
				return probeErr
			}),
			WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
				lockCalled = true
				return func() {}, nil
			}),
			WithScopeObserver(func(string) { observerCalled = true }),
		)
		if probeCalled || lockCalled || observerCalled {
			t.Fatalf("expected fail-fast rejection before probe/lock/scope (probe=%v lock=%v observer=%v)",
				probeCalled, lockCalled, observerCalled)
		}
		if res.ExitCode != exitCodeInfra {
			t.Fatalf("ExitCode = %d, want %d", res.ExitCode, exitCodeInfra)
		}
		if res.Failure == nil || res.Failure.Kind != abstract.ErrTotalRamExceeded {
			t.Fatalf("expected ErrTotalRamExceeded, got %+v", res.Failure)
		}
		if res.Failure.Retryable {
			t.Fatal("ErrTotalRamExceeded ceiling rejection must not be retryable")
		}
		if !strings.Contains(res.Failure.Message, "129 MiB") || !strings.Contains(res.Failure.Message, "128 MiB") {
			t.Fatalf("unexpected failure message: %q", res.Failure.Message)
		}
	})

	t.Run("request equal to host total RAM limit proceeds to probe", func(t *testing.T) {
		probeCalled := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:   exe,
			MaxRamMiB: 128,
		},
			WithDefaultMaxRamMiB(128),
			WithMemoryCapProbe(func(context.Context, []string) error {
				probeCalled = true
				return probeErr
			}),
		)
		if !probeCalled {
			t.Fatal("expected probe to run when req.MaxRamMiB == defaultMaxRamMiB")
		}
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMemoryCapMissing {
			t.Fatalf("expected ErrMemoryCapMissing, got %+v", res.Failure)
		}
	})

	t.Run("WithDefaultMaxRamMiB(0) clears earlier limit option", func(t *testing.T) {
		probeCalled := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       exe,
			Args:          []string{"-test.run=^TestHelperProcess$"},
			ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "print-sentinel"},
			CaptureOutput: true,
		},
			WithDefaultMaxRamMiB(128),
			WithDefaultMaxRamMiB(0),
			WithMemoryCapProbe(func(context.Context, []string) error {
				probeCalled = true
				return probeErr
			}),
		)
		if probeCalled {
			t.Fatal("probe should not run when cleared default limit leaves run uncapped")
		}
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("unexpected failure: code=%d failure=%+v", res.ExitCode, res.Failure)
		}
	})

	t.Run("uncapped skips memory cap probe", func(t *testing.T) {
		probeCalled := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       exe,
			Args:          []string{"-test.run=^TestHelperProcess$"},
			ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "print-sentinel"},
			CaptureOutput: true,
		}, WithMemoryCapProbe(func(context.Context, []string) error {
			probeCalled = true
			return probeErr
		}))
		if probeCalled {
			t.Fatal("probe should not run for uncapped execution")
		}
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("unexpected failure: code=%d failure=%+v", res.ExitCode, res.Failure)
		}
	})

	t.Run("canceled context during probe returns ErrCanceled", func(t *testing.T) {
		ctx, cancel := context.WithCancel(context.Background())
		res := Run(ctx, abstract.Config{}, abstract.ExecRequest{
			Command:   exe,
			MaxRamMiB: 64,
		}, WithMemoryCapProbe(func(context.Context, []string) error {
			cancel()
			return errors.New("probe interrupted")
		}))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrCanceled {
			t.Fatalf("expected ErrCanceled, got %+v", res.Failure)
		}
	})
}

func TestUncappedCaptureStreamingAndBounds(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("sh script test requires Unix")
	}

	t.Run("captured stdout stderr and zero exit", func(t *testing.T) {
		fn := newExecFn()
		res := fn(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "printf 'out-line\\n'; printf 'err-line\\n' >&2"},
			CaptureOutput: true,
		})
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if string(res.Stdout) != "out-line\n" || string(res.Stderr) != "err-line\n" {
			t.Fatalf("stdout=%q stderr=%q", string(res.Stdout), string(res.Stderr))
		}
		if res.Elapsed <= 0 {
			t.Fatalf("expected positive Elapsed, got %s", res.Elapsed)
		}
	})

	t.Run("live streaming leaves Stdout and Stderr nil", func(t *testing.T) {
		var liveOut, liveErr bytes.Buffer
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "printf 'stream-out'; printf 'stream-err' >&2"},
			CaptureOutput: false,
		}, WithStdio(nil, &liveOut, &liveErr))
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if res.Stdout != nil || res.Stderr != nil {
			t.Fatalf("expected nil Stdout/Stderr when CaptureOutput=false, got %q / %q", res.Stdout, res.Stderr)
		}
		if liveOut.String() != "stream-out" || liveErr.String() != "stream-err" {
			t.Fatalf("live out=%q err=%q", liveOut.String(), liveErr.String())
		}
	})

	t.Run("non-zero exit keeps ExitCode with Failure nil", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "echo oops >&2; exit 7"},
			CaptureOutput: true,
		})
		if res.Failure != nil {
			t.Fatalf("expected Failure == nil on ordinary non-zero exit, got %+v", res.Failure)
		}
		if res.ExitCode != 7 {
			t.Fatalf("ExitCode = %d, want 7", res.ExitCode)
		}
		if strings.TrimSpace(string(res.Stderr)) != "oops" {
			t.Fatalf("stderr = %q, want oops", string(res.Stderr))
		}
	})

	t.Run("self-signaled exit returns 128+sig with Failure nil", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "kill -TERM $$"},
			CaptureOutput: true,
		})
		if res.Failure != nil {
			t.Fatalf("expected Failure == nil, got %+v", res.Failure)
		}
		if res.ExitCode != 143 {
			t.Fatalf("ExitCode = %d, want 143 (128+SIGTERM)", res.ExitCode)
		}
	})

	t.Run("capped capture drains pipe without hanging or SIGPIPE", func(t *testing.T) {
		exe := testBinary(t)
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       exe,
			Args:          []string{"-test.run=^TestHelperProcess$"},
			ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "spam-output"},
			CaptureOutput: true,
		}, WithMaxCaptureBytes(64))
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if len(res.Stdout) != 64 || len(res.Stderr) != 64 {
			t.Fatalf("len(stdout)=%d len(stderr)=%d, want 64/64", len(res.Stdout), len(res.Stderr))
		}
	})

	t.Run("clean exit with descendant holding captured stdout returns 0 with nil Failure", func(t *testing.T) {
		pidFile := filepath.Join(t.TempDir(), "holder.pid")
		script := fmt.Sprintf("printf 'early-out'; sleep 30 </dev/null & echo $! > %q; exit 0", pidFile)
		start := time.Now()
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", script},
			CaptureOutput: true,
		})
		elapsed := time.Since(start)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("expected clean ExitCode=0 Failure=nil on ErrWaitDelay, got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if string(res.Stdout) != "early-out" {
			t.Fatalf("stdout = %q, want 'early-out'", string(res.Stdout))
		}
		if elapsed > 5*time.Second {
			t.Fatalf("Run blocked for %s waiting on leaked pipe holder", elapsed)
		}
		assertPIDFileProcessDead(t, pidFile)
	})

	t.Run("zero capture limit captures entire output", func(t *testing.T) {
		exe := testBinary(t)
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       exe,
			Args:          []string{"-test.run=^TestHelperProcess$"},
			ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "spam-output"},
			CaptureOutput: true,
		}, WithMaxCaptureBytes(0))
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("got code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if len(res.Stdout) < 64*4096 || len(res.Stderr) < 64*4096 {
			t.Fatalf("expected at least 256 KiB captured, got %d / %d", len(res.Stdout), len(res.Stderr))
		}
	})
}

func TestWorkDirAndExtraEnvOverlay(t *testing.T) {
	projDir := t.TempDir()
	reqDir := t.TempDir()
	exe := testBinary(t)
	// The child reports its cwd via getcwd, which is canonical (t.TempDir is
	// under /var -> /private/var on macOS).
	wantProjDir, err := filepath.EvalSymlinks(projDir)
	if err != nil {
		t.Fatal(err)
	}
	wantReqDir, err := filepath.EvalSymlinks(reqDir)
	if err != nil {
		t.Fatal(err)
	}

	t.Run("defaults WorkDir to cfg.ProjectDir", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{
			ProjectDir: abstract.DirPath(projDir),
		}, abstract.ExecRequest{
			Command:       exe,
			Args:          []string{"-test.run=^TestHelperProcess$"},
			ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "print-env-cwd", "FOO": "overlay"},
			CaptureOutput: true,
		}, WithBaseEnv([]string{"FOO=base"}))
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("code=%d failure=%+v stderr=%q", res.ExitCode, res.Failure, string(res.Stderr))
		}
		out := string(res.Stdout)
		if !strings.Contains(out, "CWD="+wantProjDir) {
			t.Fatalf("expected CWD=%s, got %q", wantProjDir, out)
		}
		if !strings.Contains(out, "FOO=overlay") {
			t.Fatalf("expected FOO=overlay, got %q", out)
		}
		if !strings.Contains(out, "SENTINEL=1") {
			t.Fatalf("expected SENTINEL=1, got %q", out)
		}
	})

	t.Run("req.WorkDir overrides cfg.ProjectDir", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{
			ProjectDir: abstract.DirPath(projDir),
		}, abstract.ExecRequest{
			Command:       exe,
			Args:          []string{"-test.run=^TestHelperProcess$"},
			WorkDir:       abstract.DirPath(reqDir),
			ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "print-env-cwd"},
			CaptureOutput: true,
		})
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if !strings.Contains(string(res.Stdout), "CWD="+wantReqDir) {
			t.Fatalf("expected CWD=%s, got %q", wantReqDir, string(res.Stdout))
		}
	})
}

func TestLockHookTimingAndErrors(t *testing.T) {
	exe := testBinary(t)

	t.Run("queue wait excluded from timeout and elapsed", func(t *testing.T) {
		var released atomic.Bool
		req := abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "printf ok"},
			Timeout:       150 * time.Millisecond,
			CaptureOutput: true,
		}
		queueHold := 250 * time.Millisecond
		if runtime.GOOS == "windows" {
			// Race-instrumented Go helper binary startup can exceed 150ms.
			req = abstract.ExecRequest{
				Command:       exe,
				Args:          []string{"-test.run=^TestHelperProcess$"},
				ExtraEnv:      map[string]string{"LEAN_FAST_RUNNER_HELPER": "print-sentinel"},
				Timeout:       3 * time.Second,
				CaptureOutput: true,
			}
			queueHold = 3200 * time.Millisecond
		}
		res := Run(context.Background(), abstract.Config{}, req, WithLock(func(ctx context.Context, info LockInfo) (ReleaseFunc, error) {
			if info.ScopeUnit != "" {
				t.Errorf("expected empty ScopeUnit on uncapped run, got %q", info.ScopeUnit)
			}
			time.Sleep(queueHold)
			return func() { released.Store(true) }, nil
		}))
		if !released.Load() {
			t.Fatal("release func was not called")
		}
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("command should not time out from QueueWait: code=%d failure=%+v", res.ExitCode, res.Failure)
		}
		if res.QueueWait < queueHold-30*time.Millisecond {
			t.Fatalf("QueueWait = %s, want >= %s", res.QueueWait, queueHold-30*time.Millisecond)
		}
		if res.Elapsed >= res.QueueWait {
			t.Fatalf("Elapsed (%s) should exclude QueueWait (%s)", res.Elapsed, res.QueueWait)
		}
	})

	t.Run("MaxQueueWait triggers ErrQueueTimedOut", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{
			MaxQueueWait: 50 * time.Millisecond,
		}, abstract.ExecRequest{
			Command: exe,
		}, WithLock(func(ctx context.Context, _ LockInfo) (ReleaseFunc, error) {
			<-ctx.Done()
			return nil, ctx.Err()
		}))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrQueueTimedOut || !res.Failure.Retryable {
			t.Fatalf("expected retryable ErrQueueTimedOut, got %+v", res.Failure)
		}
		if res.QueueWait < 40*time.Millisecond {
			t.Fatalf("QueueWait = %s, want >= 40ms", res.QueueWait)
		}
	})

	t.Run("parent ctx cancel during lock wait returns ErrCanceled", func(t *testing.T) {
		ctx, cancel := context.WithCancel(context.Background())
		go func() {
			time.Sleep(30 * time.Millisecond)
			cancel()
		}()
		res := Run(ctx, abstract.Config{
			MaxQueueWait: 5 * time.Second,
		}, abstract.ExecRequest{
			Command: exe,
		}, WithLock(func(ctx context.Context, _ LockInfo) (ReleaseFunc, error) {
			<-ctx.Done()
			return nil, ctx.Err()
		}))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrCanceled || res.ExitCode != 130 {
			t.Fatalf("got code=%d failure=%+v, want 130/ErrCanceled", res.ExitCode, res.Failure)
		}
	})

	t.Run("parent ctx deadline during lock wait returns ErrTimedOut", func(t *testing.T) {
		ctx, cancel := context.WithTimeout(context.Background(), 40*time.Millisecond)
		defer cancel()
		res := Run(ctx, abstract.Config{}, abstract.ExecRequest{
			Command: exe,
		}, WithLock(func(ctx context.Context, _ LockInfo) (ReleaseFunc, error) {
			<-ctx.Done()
			return nil, ctx.Err()
		}))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut || res.ExitCode != 124 {
			t.Fatalf("got code=%d failure=%+v, want 124/ErrTimedOut", res.ExitCode, res.Failure)
		}
	})

	t.Run("typed FailureError preserves ErrorKind", func(t *testing.T) {
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: exe,
		}, WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
			return nil, &FailureError{
				Failure: abstract.Failure{
					Kind:      abstract.ErrMissingDep,
					Message:   "lock directory unavailable",
					Retryable: true,
				},
			}
		}))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMissingDep || !res.Failure.Retryable {
			t.Fatalf("got %+v, want retryable ErrMissingDep", res.Failure)
		}
		if res.ExitCode != exitCodeInfra {
			t.Fatalf("ExitCode = %d, want %d", res.ExitCode, exitCodeInfra)
		}
	})

	t.Run("lock RAM refusal before the child starts exits 2", func(t *testing.T) {
		for _, kind := range []abstract.ErrorKind{abstract.ErrTotalRamExceeded, abstract.ErrFileRamExceeded} {
			res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
				Command: exe,
			}, WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
				return nil, &FailureError{Failure: abstract.Failure{Kind: kind, Message: "claim above max_claim"}}
			}))
			if res.ExitCode != exitCodeInfra || res.Failure == nil || res.Failure.Kind != kind || res.Failure.Retryable {
				t.Fatalf("%s: got code=%d failure=%+v, want exit 2 non-retryable %s", kind, res.ExitCode, res.Failure, kind)
			}
		}
	})

	t.Run("release called even when lock returns error and release", func(t *testing.T) {
		released := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command: exe,
		}, WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
			return func() { released = true }, errors.New("lock boom")
		}))
		if !released {
			t.Fatal("release func must be invoked on non-nil lockErr")
		}
		if res.Failure == nil || res.Failure.Kind != abstract.ErrOther {
			t.Fatalf("expected ErrOther, got %+v", res.Failure)
		}
	})

	t.Run("context canceled right after lock returns releases lock", func(t *testing.T) {
		ctx, cancel := context.WithCancel(context.Background())
		released := false
		res := Run(ctx, abstract.Config{}, abstract.ExecRequest{
			Command: exe,
		}, WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
			cancel()
			return func() { released = true }, nil
		}))
		if !released {
			t.Fatal("release must be called when ctx canceled after acquire")
		}
		if res.Failure == nil || res.Failure.Kind != abstract.ErrCanceled {
			t.Fatalf("expected ErrCanceled, got %+v", res.Failure)
		}
	})
}

func TestUncappedTimeoutAndCancelKillGrandchild(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("process-group test requires Unix")
	}

	t.Run("timeout kills grandchild", func(t *testing.T) {
		pidFile := filepath.Join(t.TempDir(), "gc.pid")
		script := fmt.Sprintf("sleep 30 & echo $! > %q; wait", pidFile)
		released := false
		res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", script},
			Timeout:       200 * time.Millisecond,
			CaptureOutput: true,
		}, WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
			return func() { released = true }, nil
		}))
		if !released {
			t.Fatal("lock not released after timeout")
		}
		if res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut || !res.Failure.Retryable {
			t.Fatalf("expected retryable ErrTimedOut, got %+v", res.Failure)
		}
		if res.ExitCode != 124 {
			t.Fatalf("ExitCode = %d, want 124", res.ExitCode)
		}
		assertPIDFileProcessDead(t, pidFile)
	})

	t.Run("parent ctx deadline distinguishes message from req.Timeout", func(t *testing.T) {
		ctx, cancel := context.WithTimeout(context.Background(), 120*time.Millisecond)
		defer cancel()
		res := Run(ctx, abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", "sleep 30"},
			Timeout:       30 * time.Second,
			CaptureOutput: true,
		})
		if res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut {
			t.Fatalf("expected ErrTimedOut, got %+v", res.Failure)
		}
		if strings.Contains(res.Failure.Message, "30s") {
			t.Fatalf("failure message falsely blamed req.Timeout: %q", res.Failure.Message)
		}
	})

	t.Run("ctx cancel kills grandchild", func(t *testing.T) {
		pidFile := filepath.Join(t.TempDir(), "gc.pid")
		ctx, cancel := context.WithCancel(context.Background())
		go func() {
			waitForPIDFile(t, pidFile, 2*time.Second)
			cancel()
		}()
		script := fmt.Sprintf("sleep 30 & echo $! > %q; wait", pidFile)
		res := Run(ctx, abstract.Config{}, abstract.ExecRequest{
			Command:       "sh",
			Args:          []string{"-c", script},
			CaptureOutput: true,
		})
		if res.Failure == nil || res.Failure.Kind != abstract.ErrCanceled {
			t.Fatalf("expected ErrCanceled, got %+v", res.Failure)
		}
		if res.ExitCode != 130 {
			t.Fatalf("ExitCode = %d, want 130", res.ExitCode)
		}
		assertPIDFileProcessDead(t, pidFile)
	})
}

func TestParallelRunsSafeUnderRace(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("sh test requires Unix")
	}
	var wg sync.WaitGroup
	for i := 0; i < 6; i++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			res := Run(context.Background(), abstract.Config{}, abstract.ExecRequest{
				Command:       "sh",
				Args:          []string{"-c", fmt.Sprintf("printf 'worker-%d'", id)},
				CaptureOutput: true,
			})
			if res.Failure != nil || res.ExitCode != 0 || string(res.Stdout) != fmt.Sprintf("worker-%d", id) {
				t.Errorf("worker %d: code=%d out=%q failure=%+v", id, res.ExitCode, string(res.Stdout), res.Failure)
			}
		}(i)
	}
	wg.Wait()
}

func TestBytesToMiBAndScopeUnitValidation(t *testing.T) {
	mibCases := []struct {
		in   int64
		want abstract.MiB
	}{
		{-10, 0},
		{0, 0},
		{1, 1},
		{1024*1024 - 1, 1},
		{1024 * 1024, 1},
		{1024*1024 + 1, 2},
		{16 * 1024 * 1024, 16},
		{math.MaxInt64, abstract.MiB(math.MaxInt64 / (1024 * 1024))},
	}
	for _, tc := range mibCases {
		if got := bytesToMiB(tc.in); got != tc.want {
			t.Errorf("bytesToMiB(%d) = %d, want %d", tc.in, got, tc.want)
		}
	}

	validUnits := []string{
		"lean-fast-exec-123-deadbeef.scope",
		"foo.scope",
	}
	for _, u := range validUnits {
		if !isValidScopeUnit(u) {
			t.Errorf("expected valid unit %q", u)
		}
	}
	invalidUnits := []string{
		"",
		".scope",
		".hidden.scope",
		"foo.service",
		"-bad.scope",
		"../foo.scope",
		"a/b.scope",
		"a\\b.scope",
		"bad unit.scope",
		"bad\x00.scope",
		"a..b.scope",
		"*.scope",
		"lean-fast-exec-*.scope",
		"lean-fast-exec-?.scope",
		"lean-fast-exec-[a].scope",
		strings.Repeat("a", 256) + ".scope",
	}
	for _, u := range invalidUnits {
		if isValidScopeUnit(u) {
			t.Errorf("expected invalid unit %q", u)
		}
	}
	if isOwnedScopeUnit("foo.scope") {
		t.Error("expected non-prefixed unit to fail isOwnedScopeUnit")
	}
	if isOwnedScopeUnit("lean-fast-exec-.scope") {
		t.Error("expected empty suffix to fail isOwnedScopeUnit")
	}
	if !isOwnedScopeUnit("lean-fast-exec-123-deadbeef.scope") {
		t.Error("expected generated unit to pass isOwnedScopeUnit")
	}

	// buildScopedBusEnv must keep bus env equal to systemdCtlEnv while emitting
	// -E overrides for differing baseEnv or ExtraEnv values (including empty values).
	ctlEnv := []string{
		"DBUS_SESSION_BUS_ADDRESS=unix:path=/run/user/1/bus",
		"PATH=/usr/bin",
		"XDG_RUNTIME_DIR=/run/user/1",
	}
	extra := map[string]string{
		"XDG_RUNTIME_DIR":          "/custom/xdg",
		"DBUS_SESSION_BUS_ADDRESS": "",
		"FOO":                      "bar",
	}
	child := buildChildEnv(ctlEnv, extra)
	scopeEnv, setEnv := buildScopedBusEnv(ctlEnv, child, ctlEnv, extra)
	if v, ok := lookupEnv(scopeEnv, "XDG_RUNTIME_DIR"); !ok || v != "/run/user/1" {
		t.Fatalf("scopeEnv XDG_RUNTIME_DIR = %q (%v), want /run/user/1", v, ok)
	}
	if v, ok := lookupEnv(scopeEnv, "DBUS_SESSION_BUS_ADDRESS"); !ok || v != "unix:path=/run/user/1/bus" {
		t.Fatalf("scopeEnv DBUS_SESSION_BUS_ADDRESS = %q (%v)", v, ok)
	}
	if len(setEnv) != 2 || setEnv[0] != "XDG_RUNTIME_DIR=/custom/xdg" || setEnv[1] != "DBUS_SESSION_BUS_ADDRESS=" {
		t.Fatalf("setEnv = %v, want two explicit overrides", setEnv)
	}

	// Explicit empty or custom values in baseEnv are also forwarded via -E.
	customBase := []string{"PATH=/usr/bin", "XDG_RUNTIME_DIR=/custom/base", "DBUS_SESSION_BUS_ADDRESS="}
	baseChild := buildChildEnv(customBase, nil)
	_, baseSetEnv := buildScopedBusEnv(customBase, baseChild, ctlEnv, nil)
	if len(baseSetEnv) != 2 || baseSetEnv[0] != "XDG_RUNTIME_DIR=/custom/base" || baseSetEnv[1] != "DBUS_SESSION_BUS_ADDRESS=" {
		t.Fatalf("baseSetEnv = %v, want baseEnv overrides forwarded", baseSetEnv)
	}
}

func waitForPIDFile(t *testing.T, pidFile string, maxWait time.Duration) int {
	t.Helper()
	deadline := time.Now().Add(maxWait)
	for time.Now().Before(deadline) {
		data, err := os.ReadFile(pidFile)
		if err == nil {
			s := strings.TrimSpace(string(data))
			if pid, err := strconv.Atoi(s); err == nil && pid > 0 {
				return pid
			}
		}
		time.Sleep(10 * time.Millisecond)
	}
	return 0
}

func assertPIDFileProcessDead(t *testing.T, pidFile string) {
	t.Helper()
	pid := waitForPIDFile(t, pidFile, 200*time.Millisecond)
	if pid == 0 {
		t.Fatalf("pid file %s was never populated", pidFile)
	}
	deadline := time.Now().Add(2 * time.Second)
	for time.Now().Before(deadline) {
		if !processAlive(pid) {
			return
		}
		time.Sleep(15 * time.Millisecond)
	}
	// Clean up zombie/test artifact on failure before failing.
	_ = exec.Command("kill", "-KILL", strconv.Itoa(pid)).Run()
	t.Fatalf("grandchild pid %d remained alive after termination", pid)
}

func processAlive(pid int) bool {
	if runtime.GOOS == "linux" {
		data, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
		if err != nil {
			return false
		}
		// Treat a zombie ('Z') waiting to be reaped as dead.
		if idx := strings.LastIndexByte(string(data), ')'); idx >= 0 && idx+2 < len(data) {
			if data[idx+2] == 'Z' || data[idx+2] == 'X' {
				return false
			}
		}
		return true
	}
	return exec.Command("kill", "-0", strconv.Itoa(pid)).Run() == nil
}
