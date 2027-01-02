package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

func TestVersionAndHelp(t *testing.T) {
	ctx := context.Background()

	t.Run("version", func(t *testing.T) {
		for _, args := range [][]string{{"-v"}, {"--version"}, {"version"}} {
			var out, errBuf bytes.Buffer
			if code := run(ctx, args, nil, &out, &errBuf); code != 0 {
				t.Fatalf("run(%v) exit = %d, want 0 (stderr=%q)", args, code, errBuf.String())
			}
			if got := strings.TrimSpace(out.String()); got != "lean-fast "+version {
				t.Fatalf("run(%v) stdout = %q, want %q", args, got, "lean-fast "+version)
			}
			if errBuf.Len() != 0 {
				t.Fatalf("run(%v) unexpected stderr: %q", args, errBuf.String())
			}
		}

		// Reject combining --version with a subcommand or extra args.
		for _, args := range [][]string{{"--version", "status"}, {"version", "extra"}} {
			var out, errBuf bytes.Buffer
			if code := run(ctx, args, nil, &out, &errBuf); code != 2 {
				t.Fatalf("run(%v) exit = %d, want 2", args, code)
			}
		}
	})

	t.Run("help", func(t *testing.T) {
		for _, args := range [][]string{{"-h"}, {"--help"}, {"help"}} {
			var out, errBuf bytes.Buffer
			if code := run(ctx, args, nil, &out, &errBuf); code != 0 {
				t.Fatalf("run(%v) exit = %d, want 0", args, code)
			}
			text := out.String()
			for _, want := range []string{"lean-fast " + version, "check", "exec", "fetch-deps", "status", "clean"} {
				if !strings.Contains(text, want) {
					t.Fatalf("help(%v) missing %q: %s", args, want, text)
				}
			}
		}

		for _, sub := range []string{"check", "exec", "fetch-deps", "status", "clean", "help", "version"} {
			for _, args := range [][]string{{"help", sub}, {sub, "--help"}, {sub, "-h"}} {
				var out, errBuf bytes.Buffer
				if code := run(ctx, args, nil, &out, &errBuf); code != 0 {
					t.Fatalf("run(%v) exit = %d, want 0 (stderr=%q)", args, code, errBuf.String())
				}
				text := out.String()
				if !strings.Contains(text, "Usage: lean-fast "+sub) {
					t.Fatalf("run(%v) stdout = %q", args, text)
				}
				if sub != "help" && sub != "version" {
					for _, sf := range []string{"--project-dir", "--cache-dir", "--dep-cache-dir", "--max-queue-wait", "--json"} {
						if !strings.Contains(text, sf) {
							t.Fatalf("run(%v) help missing shared flag %q: %s", args, sf, text)
						}
					}
				}
				switch sub {
				case "status":
					if !strings.Contains(text, "unused by status") || !strings.Contains(text, "status takes no lock") {
						t.Fatalf("run(%v) help missing status shared-flag notes: %s", args, text)
					}
				case "fetch-deps":
					if !strings.Contains(text, "unused by fetch-deps") || !strings.Contains(text, "fetch-deps takes no lock") {
						t.Fatalf("run(%v) help missing fetch-deps shared-flag notes: %s", args, text)
					}
				case "clean":
					if !strings.Contains(text, "unused by clean") {
						t.Fatalf("run(%v) help missing clean shared-flag notes: %s", args, text)
					}
				}
			}
		}

		for _, bad := range [][]string{{"help", "bogus"}, {"help", "check", "extra"}} {
			var out, errBuf bytes.Buffer
			if code := run(ctx, bad, nil, &out, &errBuf); code != 2 {
				t.Fatalf("run(%v) exit = %d, want 2", bad, code)
			}
		}
	})

	t.Run("no_args_and_unknown_command", func(t *testing.T) {
		var out, errBuf bytes.Buffer
		if code := run(ctx, nil, nil, &out, &errBuf); code != 2 {
			t.Fatalf("run(nil) exit = %d, want 2", code)
		}
		if out.Len() != 0 || !strings.Contains(errBuf.String(), "Usage:") {
			t.Fatalf("run(nil) out=%q err=%q", out.String(), errBuf.String())
		}

		out.Reset()
		errBuf.Reset()
		if code := run(ctx, []string{"--cache-dir", "/tmp/c"}, nil, &out, &errBuf); code != 2 {
			t.Fatalf("flags-only exit = %d, want 2", code)
		}

		// --json with no subcommand emits structured JSON on stdout (not plain stderr usage).
		out.Reset()
		errBuf.Reset()
		if code := run(ctx, []string{"--json"}, nil, &out, &errBuf); code != 2 {
			t.Fatalf("--json only exit = %d, want 2", code)
		}
		if errBuf.Len() != 0 {
			t.Fatalf("--json only unexpectedly wrote to stderr: %q", errBuf.String())
		}
		var missingObj errorResultJSON
		if err := json.Unmarshal(out.Bytes(), &missingObj); err != nil || missingObj.Failure == nil || missingObj.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("--json only stdout = %q, err=%v", out.String(), err)
		}

		out.Reset()
		errBuf.Reset()
		if code := run(ctx, []string{"unknown-cmd"}, nil, &out, &errBuf); code != 2 {
			t.Fatalf("unknown exit = %d, want 2", code)
		}
		if !strings.Contains(errBuf.String(), "unknown command") {
			t.Fatalf("stderr = %q", errBuf.String())
		}

		out.Reset()
		errBuf.Reset()
		if code := run(ctx, []string{"--json", "unknown-cmd"}, nil, &out, &errBuf); code != 2 {
			t.Fatalf("unknown --json exit = %d, want 2", code)
		}
		var errObj errorResultJSON
		if err := json.Unmarshal(out.Bytes(), &errObj); err != nil || errObj.Failure == nil || errObj.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("unknown --json stdout = %q, err=%v", out.String(), err)
		}
	})
}

func TestCheckFlagWiringAndRendering(t *testing.T) {
	ctx := context.Background()
	var gotCfg abstract.Config
	var gotReq abstract.CheckRequest

	fake := cliAPI{
		check: func(_ context.Context, cfg abstract.Config, req abstract.CheckRequest) abstract.CheckResult {
			gotCfg = cfg
			gotReq = req
			return abstract.CheckResult{
				Passed:          true,
				QueueWait:       15 * time.Millisecond,
				TotalElapsed:    120 * time.Millisecond,
				EvictedUnder24h: 3,
				Modules: []abstract.ModuleResult{{
					Module:         "Main",
					File:           "Main.lean",
					Passed:         true,
					TheoremsTotal:  4,
					TheoremsReused: 2,
					PeakRamMiB:     90,
					Elapsed:        100 * time.Millisecond,
					Diagnostics: []abstract.Diagnostic{{
						File:     "Main.lean",
						Line:     7,
						Col:      2,
						Severity: abstract.SeverityWarning,
						Message:  "unused variable <x>",
					}},
				}},
			}
		},
	}

	args := []string{
		"--cache-dir", "/tmp/c",
		"check",
		"--project-dir", "/tmp/proj",
		"--dep-cache-dir", "/tmp/dep",
		"--max-queue-wait", "5s",
		"--shared-deps", "/tmp/donor",
		"--export-olean-dir", "/tmp/exported-oleans",
		"--fail-on-warning",
		"--deny-sorry",
		"--no-cache",
		"--skip-revdeps",
		"--module-timeout", "30s",
		"--max-ram-mb", "512",
		"--forward-env", "FOO",
		"--forward-env", "BAR",
		"--stdin-file", "Main.lean",
		"Main.lean",
		"--all",
	}
	var out, errBuf bytes.Buffer
	stdin := strings.NewReader("theorem t : True := trivial\n")
	if code := runWithAPI(ctx, fake, args, stdin, &out, &errBuf); code != 0 {
		t.Fatalf("exit = %d, stderr=%q", code, errBuf.String())
	}
	if gotCfg.ProjectDir != "/tmp/proj" || gotCfg.CacheDir != "/tmp/c" || gotCfg.DepCacheDir != "/tmp/dep" || gotCfg.MaxQueueWait != 5*time.Second {
		t.Fatalf("cfg = %+v", gotCfg)
	}
	if !gotReq.CheckAll || gotReq.StdinFile != "Main.lean" || string(gotReq.StdinContent) != "theorem t : True := trivial\n" ||
		gotReq.SharedDepsDir != "/tmp/donor" || gotReq.ExportOleanDir != "/tmp/exported-oleans" || !gotReq.FailOnWarning || !gotReq.DenySorry ||
		!gotReq.BypassCache || !gotReq.SkipReverseDeps || gotReq.ModuleTimeout != 30*time.Second ||
		gotReq.MaxRamPerFileMiB != 512 || len(gotReq.ForwardEnvKeys) != 2 || len(gotReq.Targets) != 1 || gotReq.Targets[0] != "Main.lean" {
		t.Fatalf("req = %+v", gotReq)
	}
	if !strings.Contains(out.String(), "ok: 1 module(s) checked") {
		t.Fatalf("stdout = %q", out.String())
	}
	if !strings.Contains(errBuf.String(), "Main.lean:7:2: warning: unused variable <x>") {
		t.Fatalf("missing warning diag in stderr: %q", errBuf.String())
	}
	if !strings.Contains(errBuf.String(), "evicted within 24h") || !strings.Contains(errBuf.String(), "max_cache_disk_mib") {
		t.Fatalf("missing evicted_under_24h warning in stderr: %q", errBuf.String())
	}

	// JSON output does not HTML-escape '<' or '>' and carries all fields.
	out.Reset()
	errBuf.Reset()
	if code := runWithAPI(ctx, fake, []string{"check", "--json", "Main.lean"}, nil, &out, &errBuf); code != 0 {
		t.Fatalf("check --json exit = %d", code)
	}
	if errBuf.Len() != 0 {
		t.Fatalf("unexpected stderr in --json mode: %q", errBuf.String())
	}
	if strings.Contains(out.String(), `\u003c`) {
		t.Fatalf("unexpected HTML escaping in JSON: %s", out.String())
	}
	var parsed checkResultJSON
	if err := json.Unmarshal(out.Bytes(), &parsed); err != nil {
		t.Fatalf("invalid JSON: %v\n%s", err, out.String())
	}
	if !parsed.Passed || parsed.EvictedUnder24h != 3 || len(parsed.Modules) != 1 || parsed.Modules[0].TheoremsReused != 2 {
		t.Fatalf("parsed check JSON = %+v", parsed)
	}

	// Exit codes: 1 for verification fail, 2 for typed failure, 130 for ErrCanceled.
	t.Run("exit_codes", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			res  abstract.CheckResult
			want int
		}{
			{"verify_fail", abstract.CheckResult{Passed: false, Modules: []abstract.ModuleResult{{Module: "M", Passed: false}}}, 1},
			{"infra_fail", abstract.CheckResult{Failure: &abstract.Failure{Kind: abstract.ErrTotalRamExceeded, Message: "too high"}}, 2},
			{"canceled", abstract.CheckResult{Failure: &abstract.Failure{Kind: abstract.ErrCanceled, Message: "canceled"}}, 130},
		} {
			api := cliAPI{check: func(context.Context, abstract.Config, abstract.CheckRequest) abstract.CheckResult { return tc.res }}
			var o, e bytes.Buffer
			if code := runWithAPI(ctx, api, []string{"check", "--all"}, nil, &o, &e); code != tc.want {
				t.Fatalf("%s exit = %d, want %d", tc.name, code, tc.want)
			}
			o.Reset()
			e.Reset()
			if code := runWithAPI(ctx, api, []string{"check", "--all", "--json"}, nil, &o, &e); code != tc.want {
				t.Fatalf("%s --json exit = %d, want %d", tc.name, code, tc.want)
			}
			var cj checkResultJSON
			if err := json.Unmarshal(o.Bytes(), &cj); err != nil {
				t.Fatalf("%s invalid json: %v", tc.name, err)
			}
		}
	})

	// Bad flags and --json error formatting.
	for _, bad := range [][]string{
		{"check", "--bogus", "--json"},
		{"check", "--max-queue-wait", "-1s"},
		{"check", "--module-timeout", "-1s"},
		{"check", "--max-ram-mb", "-5"},
		{"check", "--stdin-file", ""},
		{"check", "--export-olean-dir", ""},
		{"check", "--export-olean-dir", "   "},
		{"check", "--forward-env", "A=B"},
		{"check", "--shared-deps", "--json", "--bogus"},
	} {
		var o, e bytes.Buffer
		if code := runWithAPI(ctx, fake, bad, nil, &o, &e); code != 2 {
			t.Fatalf("bad check args %v exit = %d, want 2", bad, code)
		}
	}
	// Verify `--shared-deps --json --bogus` treats `--json` as value of `--shared-deps`, NOT JSON flag!
	{
		var o, e bytes.Buffer
		_ = runWithAPI(ctx, fake, []string{"check", "--shared-deps", "--json", "--bogus"}, nil, &o, &e)
		if o.Len() != 0 || e.Len() == 0 {
			t.Fatalf("expected stderr text error when --json was flag value, got out=%q err=%q", o.String(), e.String())
		}
	}
	// Verify interleaved --json=false overrides root --json on parse errors, while --bogus --json emits JSON.
	{
		var o, e bytes.Buffer
		if code := runWithAPI(ctx, fake, []string{"--json", "check", "Main.lean", "--json=false", "--bogus"}, nil, &o, &e); code != 2 {
			t.Fatalf("--json=false override exit = %d, want 2", code)
		}
		if o.Len() != 0 || e.Len() == 0 {
			t.Fatalf("expected stderr text error when --json=false overrides root --json, got out=%q err=%q", o.String(), e.String())
		}

		o.Reset()
		e.Reset()
		if code := runWithAPI(ctx, fake, []string{"check", "--bogus", "Main.lean", "--json"}, nil, &o, &e); code != 2 {
			t.Fatalf("interleaved --json error exit = %d, want 2", code)
		}
		var errObj errorResultJSON
		if e.Len() != 0 || json.Unmarshal(o.Bytes(), &errObj) != nil || errObj.Failure == nil || errObj.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("expected structured JSON error, got out=%q err=%q", o.String(), e.String())
		}
	}
}

func TestMain(m *testing.M) {
	// Keep host.json tests offline even when this host runs memgated.
	if _, ok := os.LookupEnv("LEAN_FAST_MEMGATE"); !ok {
		_ = os.Setenv("LEAN_FAST_MEMGATE", "0")
	}
	os.Exit(m.Run())
}

func TestExecCLI(t *testing.T) {
	ctx := context.Background()
	cacheDir := filepath.Join(t.TempDir(), "cache")
	t.Setenv("LEAN_FAST_TOTAL_RAM_MIB", "")

	// Exact non-zero child exit code with `--` separator.
	var out, errBuf bytes.Buffer
	code := run(ctx, []string{
		"exec", "--cache-dir", cacheDir, "--capture", "--", "/bin/sh", "-c", "exit 7",
	}, nil, &out, &errBuf)
	if code != 7 {
		t.Fatalf("exec exit 7 got code = %d (stderr=%q)", code, errBuf.String())
	}

	// Captured output streams in human mode and extra env.
	out.Reset()
	errBuf.Reset()
	code = run(ctx, []string{
		"exec", "--cache-dir", cacheDir, "--capture",
		"--env", "MY_KEY=hello=world",
		"--", "/bin/sh", "-c", `printf "out:%s" "$MY_KEY"; printf "err" >&2`,
	}, nil, &out, &errBuf)
	if code != 0 || out.String() != "out:hello=world" || errBuf.String() != "err" {
		t.Fatalf("exec capture = (code=%d out=%q err=%q)", code, out.String(), errBuf.String())
	}

	// `--json` auto-captures stdout/stderr so child output does NOT corrupt JSON.
	out.Reset()
	errBuf.Reset()
	code = run(ctx, []string{
		"exec", "--cache-dir", cacheDir, "--json",
		"/bin/sh", "-c", "printf 'raw output --help'; exit 3",
	}, nil, &out, &errBuf)
	if code != 3 {
		t.Fatalf("exec --json exit 3 got %d", code)
	}
	if errBuf.Len() != 0 {
		t.Fatalf("unexpected stderr in exec --json: %q", errBuf.String())
	}
	var ej execResultJSON
	if err := json.Unmarshal(out.Bytes(), &ej); err != nil {
		t.Fatalf("invalid exec JSON: %v\n%s", err, out.String())
	}
	if ej.ExitCode != 3 || ej.Stdout != "raw output --help" || ej.Failure != nil {
		t.Fatalf("exec JSON = %+v", ej)
	}

	// Pass-through: child flags `--help --version --json` are NOT intercepted after command name.
	out.Reset()
	errBuf.Reset()
	code = run(ctx, []string{
		"exec", "--cache-dir", cacheDir, "--capture", "/bin/echo", "--help", "--version", "--json",
	}, nil, &out, &errBuf)
	if code != 0 || strings.TrimSpace(out.String()) != "--help --version --json" {
		t.Fatalf("passthrough = (code=%d out=%q err=%q)", code, out.String(), errBuf.String())
	}

	// Recursive sentinel returns exit 2 with error kind recursive_exec.
	t.Run("recursive", func(t *testing.T) {
		t.Setenv("LEAN_FAST_IN_EXEC", "1")
		var o, e bytes.Buffer
		if c := run(ctx, []string{"exec", "--cache-dir", cacheDir, "--json", "true"}, nil, &o, &e); c != 2 {
			t.Fatalf("recursive exec exit = %d, want 2", c)
		}
		var r execResultJSON
		if err := json.Unmarshal(o.Bytes(), &r); err != nil || r.Failure == nil || r.Failure.Kind != abstract.ErrRecursiveExec {
			t.Fatalf("recursive JSON = %s (err=%v)", o.String(), err)
		}
	})

	// Missing command, bad --env, negative --timeout/--max-ram-mb.
	for _, bad := range [][]string{
		{"exec"},
		{"exec", "--"},
		{"exec", "--env", "NOEQUALS", "true"},
		{"exec", "--env", "=val", "true"},
		{"exec", "--timeout", "-1s", "true"},
		{"exec", "--max-ram-mb", "-1", "true"},
		{"exec", "--version"},
	} {
		var o, e bytes.Buffer
		if c := run(ctx, bad, nil, &o, &e); c != 2 {
			t.Fatalf("bad exec %v exit = %d, want 2", bad, c)
		}
	}

	// Fake canceled exec returns 130.
	cAPI := cliAPI{
		exec: func(context.Context, abstract.Config, abstract.ExecRequest) abstract.ExecResult {
			return abstract.ExecResult{
				ExitCode: 130,
				Failure:  &abstract.Failure{Kind: abstract.ErrCanceled, Message: "canceled"},
			}
		},
	}
	out.Reset()
	errBuf.Reset()
	if c := runWithAPI(ctx, cAPI, []string{"exec", "true"}, nil, &out, &errBuf); c != 130 {
		t.Fatalf("canceled exec exit = %d, want 130", c)
	}
}

func TestFetchDepsCLI(t *testing.T) {
	ctx := context.Background()
	var gotCfg abstract.Config
	var gotReq abstract.FetchDepsRequest
	api := cliAPI{
		fetchDeps: func(_ context.Context, cfg abstract.Config, req abstract.FetchDepsRequest) abstract.FetchDepsResult {
			gotCfg, gotReq = cfg, req
			return abstract.FetchDepsResult{
				DependencyRoots:  []abstract.ModuleName{"Mathlib.Init"},
				UncachedPackages: []string{"localdep"},
				ReclaimedMiB:     12,
				Elapsed:          25 * time.Millisecond,
			}
		},
	}
	var out, errBuf bytes.Buffer
	if c := runWithAPI(ctx, api, []string{"fetch-deps", "--project-dir", "/p", "--dep-cache-dir", "/d", "--dry-run", "--drop-non-proof-files", "Demo.lean"}, nil, &out, &errBuf); c != 0 {
		t.Fatalf("fetch-deps exit = %d (err=%q)", c, errBuf.String())
	}
	if gotCfg.ProjectDir != "/p" || gotCfg.DepCacheDir != "/d" || !gotReq.DryRun || !gotReq.DropNonProofFiles || len(gotReq.Targets) != 1 || gotReq.Targets[0] != "Demo.lean" {
		t.Fatalf("unexpected fetch-deps wiring: cfg=%+v req=%+v", gotCfg, gotReq)
	}
	if !strings.Contains(out.String(), "Mathlib.Init") || !strings.Contains(out.String(), "localdep") {
		t.Fatalf("human output = %q", out.String())
	}
	out.Reset()
	errBuf.Reset()
	if c := runWithAPI(ctx, api, []string{"fetch-deps", "--json"}, nil, &out, &errBuf); c != 0 {
		t.Fatalf("fetch-deps --json exit = %d", c)
	}
	var fj fetchDepsResultJSON
	if err := json.Unmarshal(out.Bytes(), &fj); err != nil || len(fj.DependencyRoots) != 1 || fj.ReclaimedMiB != 12 {
		t.Fatalf("fetch-deps JSON = %q (parsed=%+v err=%v)", out.String(), fj, err)
	}
}

func TestStatusCLI(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	absentCache := filepath.Join(tmp, "absent-cache")
	absentDep := filepath.Join(tmp, "absent-dep")

	t.Setenv("LEAN_FAST_CACHE_DISK_MIB", "")
	t.Setenv("LEAN_FAST_TOTAL_RAM_MIB", "")
	t.Setenv("LEAN_FAST_MAX_CONCURRENT", "")

	var out, errBuf bytes.Buffer
	code := run(ctx, []string{"status", "--cache-dir", absentCache, "--dep-cache-dir", absentDep, "--json"}, nil, &out, &errBuf)
	if code != 0 {
		t.Fatalf("status --json exit = %d (stderr=%q)", code, errBuf.String())
	}
	if _, err := os.Stat(absentCache); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("status created absent cache dir: err=%v", err)
	}
	var sj statusResultJSON
	if err := json.Unmarshal(out.Bytes(), &sj); err != nil {
		t.Fatalf("invalid status JSON: %v\n%s", err, out.String())
	}
	if sj.Failure != nil || sj.ActiveChecks != 0 || sj.CachedModules != 0 {
		t.Fatalf("status JSON = %+v", sj)
	}

	// Reject unexpected positional arg.
	out.Reset()
	errBuf.Reset()
	if c := run(ctx, []string{"status", "extra"}, nil, &out, &errBuf); c != 2 {
		t.Fatalf("status positional arg exit = %d, want 2", c)
	}

	// Human rendering emits warning when evicted_under_24h > 0.
	api := cliAPI{
		status: func(context.Context, abstract.Config) abstract.StatusResult {
			return abstract.StatusResult{
				ActiveChecks:    1,
				ReservedRamMiB:  512,
				Limits:          abstract.HostLimits{MaxCacheDiskMiB: 1024, MaxTotalRamMiB: 4096, MaxConcurrentChecks: 2},
				EvictedTotal:    9,
				EvictedUnder24h: 4,
			}
		},
	}
	out.Reset()
	errBuf.Reset()
	if c := runWithAPI(ctx, api, []string{"status"}, nil, &out, &errBuf); c != 0 {
		t.Fatalf("status human exit = %d", c)
	}
	if !strings.Contains(out.String(), "max_cache_disk_mib=1024") || !strings.Contains(out.String(), "evicted_under_24h: 4") {
		t.Fatalf("status stdout = %q", out.String())
	}
	if !strings.Contains(errBuf.String(), "evicted within 24h") {
		t.Fatalf("expected evicted_under_24h warning on stderr, got %q", errBuf.String())
	}
}

func TestCleanCLI(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")

	// Bare clean without action flags fails closed with exit 2 (both human and JSON).
	var out, errBuf bytes.Buffer
	if c := run(ctx, []string{"clean", "--cache-dir", cacheDir}, nil, &out, &errBuf); c != 2 {
		t.Fatalf("bare clean exit = %d, want 2", c)
	}
	if !strings.Contains(errBuf.String(), "--proofs") {
		t.Fatalf("bare clean message = %q", errBuf.String())
	}
	out.Reset()
	errBuf.Reset()
	if c := run(ctx, []string{"clean", "--cache-dir", cacheDir, "--json"}, nil, &out, &errBuf); c != 2 {
		t.Fatalf("bare clean --json exit = %d, want 2", c)
	}
	var errObj errorResultJSON
	if err := json.Unmarshal(out.Bytes(), &errObj); err != nil || errObj.Failure == nil || errObj.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("bare clean --json stdout = %q", out.String())
	}

	// Reject --trim-dep-cache-mb 0 or negative and positional args.
	for _, bad := range [][]string{
		{"clean", "--trim-dep-cache-mb", "0"},
		{"clean", "--trim-dep-cache-mb", "-5"},
		{"clean", "--proofs", "extra"},
	} {
		out.Reset()
		errBuf.Reset()
		if c := run(ctx, bad, nil, &out, &errBuf); c != 2 {
			t.Fatalf("clean %v exit = %d, want 2", bad, c)
		}
	}

	// --all expands to proofs + modules + dead-worktrees + compact (NOT trim-dep-cache).
	var gotReq abstract.CleanRequest
	api := cliAPI{
		clean: func(_ context.Context, _ abstract.Config, req abstract.CleanRequest) abstract.CleanResult {
			gotReq = req
			return abstract.CleanResult{FilesRemoved: 4, ReclaimedMiB: 12}
		},
	}
	out.Reset()
	errBuf.Reset()
	if c := runWithAPI(ctx, api, []string{"clean", "--all", "--dry-run"}, nil, &out, &errBuf); c != 0 {
		t.Fatalf("clean --all --dry-run exit = %d", c)
	}
	if !gotReq.RemoveProofs || !gotReq.RemoveModules || !gotReq.RemoveDeadWorktrees || !gotReq.CompactStorage || !gotReq.DryRun || gotReq.TrimDepCacheToMiB != 0 {
		t.Fatalf("clean --all req = %+v", gotReq)
	}
	if !strings.Contains(out.String(), "dry-run: would remove 4 file(s), reclaim 12 MiB") {
		t.Fatalf("dry-run stdout = %q", out.String())
	}
	out.Reset()
	errBuf.Reset()
	if c := runWithAPI(ctx, api, []string{"clean", "--trim-dep-cache-mb", "1", "--json"}, nil, &out, &errBuf); c != 0 {
		t.Fatalf("clean --json exit = %d (err=%q)", c, errBuf.String())
	}
	var cl cleanResultJSON
	if err := json.Unmarshal(out.Bytes(), &cl); err != nil || cl.Failure != nil || cl.FilesRemoved != 4 {
		t.Fatalf("clean JSON = %q (parsed=%+v err=%v)", out.String(), cl, err)
	}

	// Failure rendering for clean, status, fetch-deps, and partial clean progress.
	failAPI := cliAPI{
		clean: func(context.Context, abstract.Config, abstract.CleanRequest) abstract.CleanResult {
			return abstract.CleanResult{
				FilesRemoved: 2,
				ReclaimedMiB: 5,
				Failure:      &abstract.Failure{Kind: abstract.ErrCanceled, Message: "canceled by signal"},
			}
		},
		status: func(context.Context, abstract.Config) abstract.StatusResult {
			return abstract.StatusResult{
				Failure: &abstract.Failure{Kind: abstract.ErrInvalidInput, Message: "bad host.json"},
			}
		},
		fetchDeps: func(context.Context, abstract.Config, abstract.FetchDepsRequest) abstract.FetchDepsResult {
			return abstract.FetchDepsResult{
				Failure: &abstract.Failure{Kind: abstract.ErrMissingDep, Message: "missing pkg"},
			}
		},
	}
	out.Reset()
	errBuf.Reset()
	if c := runWithAPI(ctx, failAPI, []string{"clean", "--proofs"}, nil, &out, &errBuf); c != 130 {
		t.Fatalf("clean canceled exit = %d, want 130", c)
	}
	if !strings.Contains(errBuf.String(), "removed 2 file(s)") || !strings.Contains(errBuf.String(), "clean failed [canceled]") {
		t.Fatalf("clean failure stderr = %q", errBuf.String())
	}
	out.Reset()
	errBuf.Reset()
	if c := runWithAPI(ctx, failAPI, []string{"status"}, nil, &out, &errBuf); c != 2 || !strings.Contains(errBuf.String(), "status failed") {
		t.Fatalf("status failure = (%d, %q)", c, errBuf.String())
	}
	out.Reset()
	errBuf.Reset()
	if c := runWithAPI(ctx, failAPI, []string{"fetch-deps"}, nil, &out, &errBuf); c != 2 || !strings.Contains(errBuf.String(), "fetch-deps failed") {
		t.Fatalf("fetch-deps failure = (%d, %q)", c, errBuf.String())
	}

	// normalizeChildExitCode clamps out-of-range non-zero codes cleanly.
	for _, tc := range []struct{ in, want int }{
		{0, 0}, {1, 1}, {7, 7}, {255, 255}, {256, 1}, {258, 2}, {-1, 255},
	} {
		if got := normalizeChildExitCode(tc.in); got != tc.want {
			t.Fatalf("normalizeChildExitCode(%d) = %d, want %d", tc.in, got, tc.want)
		}
	}
}

func TestCheckDependencySkips(t *testing.T) {
	const msg = "skipped because an upstream dependency failed"
	diag := []abstract.Diagnostic{{Line: 1, Severity: abstract.SeverityError, Message: msg}}
	res := abstract.CheckResult{Modules: []abstract.ModuleResult{
		{Module: "A", File: "A.lean", Diagnostics: diag},
		{Module: "B", File: "B.lean", Skipped: true, Diagnostics: diag},
		{Module: "C", File: "C.lean", Skipped: true, Diagnostics: diag},
		{Module: "D", File: "D.lean", Passed: true},
	}}
	api := cliAPI{
		check: func(context.Context, abstract.Config, abstract.CheckRequest) abstract.CheckResult {
			return res
		},
	}

	var out, errBuf bytes.Buffer
	if code := runWithAPI(context.Background(), api, []string{"check", "--all"}, nil, &out, &errBuf); code != 1 {
		t.Fatalf("human exit = %d, want 1", code)
	}
	want := "A.lean:1:0: error: " + msg + "\n" +
		"lean-fast: skipped 2 module(s) because an upstream dependency failed\n" +
		"fail: 1/2 module(s) failed (0s)\n"
	if out.Len() != 0 || errBuf.String() != want {
		t.Fatalf("unexpected human output: stdout=%q stderr=%q", out.String(), errBuf.String())
	}

	out.Reset()
	errBuf.Reset()
	if code := runWithAPI(context.Background(), api, []string{"check", "--all", "--json"}, nil, &out, &errBuf); code != 1 {
		t.Fatalf("json exit = %d, want 1", code)
	}
	if errBuf.Len() != 0 {
		t.Fatalf("unexpected stderr in json mode: %q", errBuf.String())
	}
	var result checkResultJSON
	if err := json.Unmarshal(out.Bytes(), &result); err != nil {
		t.Fatal(err)
	}
	if len(result.Modules) != 4 || strings.Count(out.String(), msg) != 3 {
		t.Fatalf("missing per-module diagnostics in JSON: %s", out.String())
	}
	wantSkipped := []bool{false, true, true, false}
	wantPassed := []bool{false, false, false, true}
	for i, m := range result.Modules {
		if m.Skipped != wantSkipped[i] || m.Passed != wantPassed[i] {
			t.Fatalf("module %d (%s): got passed=%v skipped=%v, want passed=%v skipped=%v",
				i, m.Module, m.Passed, m.Skipped, wantPassed[i], wantSkipped[i])
		}
	}
}

func TestExecExclusiveFlagAndStatusActiveExecs(t *testing.T) {
	var gotReq abstract.ExecRequest
	api := cliAPI{
		exec: func(_ context.Context, _ abstract.Config, req abstract.ExecRequest) abstract.ExecResult {
			gotReq = req
			return abstract.ExecResult{ExitCode: 0}
		},
		status: func(_ context.Context, _ abstract.Config) abstract.StatusResult {
			return abstract.StatusResult{
				ActiveChecks:   1,
				ActiveExecs:    2,
				ReservedRamMiB: 3072,
			}
		},
	}

	var out, errBuf bytes.Buffer
	if code := runWithAPI(context.Background(), api, []string{"exec", "--exclusive", "--max-ram-mb", "2048", "--", "echo", "ok"}, nil, &out, &errBuf); code != 0 {
		t.Fatalf("exec --exclusive exit = %d stderr=%q", code, errBuf.String())
	}
	if !gotReq.Exclusive || gotReq.MaxRamMiB != 2048 || gotReq.Command != "echo" {
		t.Fatalf("unexpected ExecRequest: %+v", gotReq)
	}

	out.Reset()
	errBuf.Reset()
	if code := runWithAPI(context.Background(), api, []string{"status"}, nil, &out, &errBuf); code != 0 {
		t.Fatalf("status human exit = %d stderr=%q", code, errBuf.String())
	}
	if !strings.Contains(out.String(), "active_execs: 2\n") || !strings.Contains(out.String(), "reserved_ram_mib: 3072\n") {
		t.Fatalf("status human output missing active_execs: %q", out.String())
	}

	out.Reset()
	errBuf.Reset()
	if code := runWithAPI(context.Background(), api, []string{"status", "--json"}, nil, &out, &errBuf); code != 0 {
		t.Fatalf("status json exit = %d stderr=%q", code, errBuf.String())
	}
	var st statusResultJSON
	if err := json.Unmarshal(out.Bytes(), &st); err != nil {
		t.Fatal(err)
	}
	if st.ActiveChecks != 1 || st.ActiveExecs != 2 || st.ReservedRamMiB != 3072 {
		t.Fatalf("status json = %+v, want ActiveChecks=1 ActiveExecs=2 ReservedRamMiB=3072", st)
	}
}
