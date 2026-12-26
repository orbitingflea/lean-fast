//go:build formal

package runner

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

// TestFormalRunnerFailClosed exhaustively verifies I8 against runner.Run,
// buildChildEnv, isSentinelActive, isValidScopeUnit, and mapLockError without
// invoking real systemd or systemctl.
func TestFormalRunnerFailClosed(t *testing.T) {
	dir := t.TempDir()
	okBin := filepath.Join(dir, "ok.sh")
	if err := os.WriteFile(okBin, []byte("#!/bin/sh\nexit 0\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	nonExec := filepath.Join(dir, "noexec.sh")
	if err := os.WriteFile(nonExec, []byte("#!/bin/sh\nexit 0\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	subDir := filepath.Join(dir, "subdir")
	if err := os.Mkdir(subDir, 0o755); err != nil {
		t.Fatal(err)
	}
	baseEnv := []string{"PATH=" + dir + ":/usr/bin:/bin"}

	// 1. Pre-flight fail-closed lattice: lockFn MUST NEVER be invoked on any pre-flight rejection.
	canceledCtx, cancelNow := context.WithCancel(context.Background())
	cancelNow()
	expiredCtx, cancelExp := context.WithDeadline(context.Background(), time.Now().Add(-time.Second))
	defer cancelExp()

	type preflightCase struct {
		name      string
		ctx       context.Context
		cfg       abstract.Config
		req       abstract.ExecRequest
		opts      []Option
		wantCode  int
		wantKind  abstract.ErrorKind
		wantRetry bool
	}

	probeFail := WithMemoryCapProbe(func(context.Context, []string) error {
		return errors.New("mock hard cap unavailable")
	})
	probeOK := WithMemoryCapProbe(func(context.Context, []string) error { return nil })

	cases := []preflightCase{
		{
			name:     "recursive_sentinel_1",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin},
			opts:     []Option{WithBaseEnv([]string{SentinelEnvVar + "=1", "PATH=" + dir})},
			wantCode: exitCodeInfra, wantKind: abstract.ErrRecursiveExec,
		},
		{
			name:     "recursive_sentinel_true",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin},
			opts:     []Option{WithBaseEnv([]string{SentinelEnvVar + "=true", "PATH=" + dir})},
			wantCode: exitCodeInfra, wantKind: abstract.ErrRecursiveExec,
		},
		{
			name:     "empty_command",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: "   "},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "nul_command",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: "ok\x00.sh"},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "nul_arg",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin, Args: []string{"a\x00b"}},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "neg_timeout",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin, Timeout: -time.Millisecond},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "neg_ram",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin, MaxRamMiB: -1},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "overflow_ram",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin, MaxRamMiB: abstract.MiB(maxAllowedMiB + 1)},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "neg_queue_wait",
			ctx:      context.Background(),
			cfg:      abstract.Config{MaxQueueWait: -time.Second},
			req:      abstract.ExecRequest{Command: okBin},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "bad_extra_env_eq",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin, ExtraEnv: map[string]string{"A=B": "1"}},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "bad_extra_env_nul_val",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin, ExtraEnv: map[string]string{"A": "x\x00y"}},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "workdir_not_dir",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin, WorkDir: abstract.DirPath(okBin)},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeInfra, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "ram_exceeds_host_ceiling",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin, MaxRamMiB: 513},
			opts:     []Option{WithBaseEnv(baseEnv), WithDefaultMaxRamMiB(512), probeOK},
			wantCode: exitCodeInfra, wantKind: abstract.ErrTotalRamExceeded,
		},
		{
			name:     "missing_command_exit_127",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: "definitely-missing-cmd-xyz"},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeNotFound, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "non_exec_command_exit_126",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: nonExec},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeNoExec, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "dir_command_exit_126",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: subDir},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeNoExec, wantKind: abstract.ErrInvalidInput,
		},
		{
			name:     "precanceled_ctx",
			ctx:      canceledCtx,
			req:      abstract.ExecRequest{Command: okBin},
			opts:     []Option{WithBaseEnv(baseEnv)},
			wantCode: exitCodeCanceled, wantKind: abstract.ErrCanceled,
		},
		{
			name:      "expired_ctx",
			ctx:       expiredCtx,
			req:       abstract.ExecRequest{Command: okBin},
			opts:      []Option{WithBaseEnv(baseEnv)},
			wantCode:  exitCodeTimedOut,
			wantKind:  abstract.ErrTimedOut,
			wantRetry: true,
		},
		{
			name:     "hard_cap_unavailable_explicit",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin, MaxRamMiB: 256},
			opts:     []Option{WithBaseEnv(baseEnv), probeFail},
			wantCode: exitCodeInfra, wantKind: abstract.ErrMemoryCapMissing,
		},
		{
			name:     "hard_cap_unavailable_default_limit",
			ctx:      context.Background(),
			req:      abstract.ExecRequest{Command: okBin},
			opts:     []Option{WithBaseEnv(baseEnv), WithDefaultMaxRamMiB(256), probeFail},
			wantCode: exitCodeInfra, wantKind: abstract.ErrMemoryCapMissing,
		},
	}

	for _, tc := range cases {
		lockCalled := false
		opts := append([]Option{}, tc.opts...)
		opts = append(opts, WithLock(func(context.Context, LockInfo) (ReleaseFunc, error) {
			lockCalled = true
			return func() {}, nil
		}))
		res := Run(tc.ctx, tc.cfg, tc.req, opts...)
		if lockCalled {
			t.Fatalf("I8 violation: pre-flight failure %s invoked lockFn", tc.name)
		}
		if res.Failure == nil || res.Failure.Kind != tc.wantKind || res.Failure.Retryable != tc.wantRetry || res.ExitCode != tc.wantCode {
			t.Fatalf("I8 violation: pre-flight %s got (code=%d fail=%+v) want (code=%d kind=%s retry=%v)",
				tc.name, res.ExitCode, res.Failure, tc.wantCode, tc.wantKind, tc.wantRetry)
		}
	}

	// 2. Recursion sentinel immutability: ExtraEnv cannot clear or unset LEAN_FAST_IN_EXEC.
	for _, attempt := range []string{"", "0", "false"} {
		env := buildChildEnv([]string{"PATH=/bin"}, map[string]string{SentinelEnvVar: attempt})
		val, ok := lookupEnv(env, SentinelEnvVar)
		if !ok || val != "1" || !isSentinelActive(env) {
			t.Fatalf("I8 violation: ExtraEnv[%s=%q] weakened recursion sentinel: val=%q ok=%v",
				SentinelEnvVar, attempt, val, ok)
		}
	}
	// Sentinel="0" or "" in parent env must NOT trigger false recursion refusal.
	for _, inactive := range [][]string{{}, {SentinelEnvVar + "="}, {SentinelEnvVar + "=0"}, {SentinelEnvVar + "= 0 "}} {
		if isSentinelActive(inactive) {
			t.Fatalf("I8 violation: inactive sentinel %v falsely flagged as recursive", inactive)
		}
	}

	// 3. Scope unit name validation lattice (prevents glob/flag/traversal injection into systemctl).
	badUnits := []string{
		"",
		".scope",
		"lean-fast-exec-1",
		"-lean-fast-exec-1.scope",
		".lean-fast-exec-1.scope",
		"lean-fast..1.scope",
		"lean-fast-*.scope",
		"lean-fast-?.scope",
		"lean-fast-[a].scope",
		"lean/fast.scope",
		"lean fast.scope",
		"lean;id.scope",
		"lean\x00.scope",
		strings.Repeat("a", 250) + ".scope",
	}
	for _, u := range badUnits {
		if isValidScopeUnit(u) {
			t.Fatalf("I8 violation: isValidScopeUnit accepted unsafe unit name %q", u)
		}
	}
	goodUnits := []string{
		"lean-fast-exec-1234-abcd1234.scope",
		"unit_01@foo:bar.scope",
	}
	for _, u := range goodUnits {
		if !isValidScopeUnit(u) {
			t.Fatalf("I8 violation: isValidScopeUnit rejected valid unit name %q", u)
		}
	}

	// Verify invalid scope unit returned by WithScopeUnitFunc fails closed before platform launch.
	badScopeRes := Run(
		context.Background(),
		abstract.Config{},
		abstract.ExecRequest{Command: okBin, MaxRamMiB: 256},
		WithBaseEnv(baseEnv),
		probeOK,
		WithScopeUnitFunc(func() string { return "bad-*.scope" }),
	)
	if badScopeRes.Failure == nil || badScopeRes.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("I8 violation: invalid scope unit did not fail closed with ErrInvalidInput: %+v", badScopeRes)
	}

	// 4. Exhaustive mapLockError classification lattice.
	lockErrCases := []struct {
		name      string
		ctx       context.Context
		err       error
		qTimeout  bool
		wantCode  int
		wantKind  abstract.ErrorKind
		wantRetry bool
	}{
		{
			name: "failure_error_total_ram",
			ctx:  context.Background(),
			err:  &FailureError{Failure: abstract.Failure{Kind: abstract.ErrTotalRamExceeded, Message: "too big"}},
			wantCode: exitCodeInfra, wantKind: abstract.ErrTotalRamExceeded,
		},
		{
			name: "failure_error_canceled",
			ctx:  context.Background(),
			err:  &FailureError{Failure: abstract.Failure{Kind: abstract.ErrCanceled, Message: "stop"}},
			wantCode: exitCodeCanceled, wantKind: abstract.ErrCanceled,
		},
		{
			name: "failure_error_timed_out",
			ctx:  context.Background(),
			err:  &FailureError{Failure: abstract.Failure{Kind: abstract.ErrTimedOut, Message: "slow", Retryable: true}},
			wantCode: exitCodeTimedOut, wantKind: abstract.ErrTimedOut, wantRetry: true,
		},
		{
			name: "queue_timed_out",
			ctx:  context.Background(),
			err:  context.DeadlineExceeded, qTimeout: true,
			wantCode: exitCodeInfra, wantKind: abstract.ErrQueueTimedOut, wantRetry: true,
		},
		{
			name: "caller_canceled",
			ctx:  canceledCtx,
			err:  context.Canceled,
			wantCode: exitCodeCanceled, wantKind: abstract.ErrCanceled,
		},
		{
			name: "caller_deadline",
			ctx:  expiredCtx,
			err:  context.DeadlineExceeded,
			wantCode: exitCodeTimedOut, wantKind: abstract.ErrTimedOut, wantRetry: true,
		},
		{
			name: "other_error",
			ctx:  context.Background(),
			err:  errors.New("io error"),
			wantCode: exitCodeInfra, wantKind: abstract.ErrOther,
		},
	}
	for _, tc := range lockErrCases {
		res := mapLockError(tc.ctx, tc.err, tc.qTimeout)
		if res.Failure == nil || res.ExitCode != tc.wantCode || res.Failure.Kind != tc.wantKind || res.Failure.Retryable != tc.wantRetry {
			t.Fatalf("I8 violation: mapLockError(%s) got (code=%d fail=%+v) want (code=%d kind=%s retry=%v)",
				tc.name, res.ExitCode, res.Failure, tc.wantCode, tc.wantKind, tc.wantRetry)
		}
	}

	t.Logf("I8 verified %d pre-flight fail-closed cases, %d scope-unit inputs, and %d lock-error mappings",
		len(cases), len(badUnits)+len(goodUnits), len(lockErrCases))
}
