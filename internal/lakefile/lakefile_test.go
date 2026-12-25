package lakefile

import (
	"context"
	"encoding/json"
	"errors"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func TestFoldAndSemanticOptionsHashUnified(t *testing.T) {
	cfg := Config{
		PkgName:        "p",
		PkgBuildType:   "release",
		PkgWeakArgOpts: []LeanOption{{Name: "weak.linter.a", Value: true}},
		Libs: []LibTargetSpec{
			{
				Name:      "Dbg",
				BuildType: "debug",
				LeanOpts:  []LeanOption{{Name: "autoImplicit", Value: false}},
			},
		},
	}
	proj := t.TempDir()
	FinalizeConfig(&cfg, proj)
	want := []LeanOption{
		{Name: "weak.linter.a", Value: true},
		{Name: "autoImplicit", Value: false},
		{Name: "debugAssertions", Value: true},
	}
	if !reflect.DeepEqual(cfg.Libs[0].SemanticOpts, want) {
		t.Fatalf("lib SemanticOpts = %#v, want %#v", cfg.Libs[0].SemanticOpts, want)
	}
	if canon, weak := splitWeakOptionName("weak."); canon != "weak." || weak {
		t.Fatalf("splitWeakOptionName(\"weak.\") = (%q, %v)", canon, weak)
	}
	if canon, weak := splitWeakOptionName("weak.linter.foo"); canon != "linter.foo" || !weak {
		t.Fatalf("splitWeakOptionName(\"weak.linter.foo\") = (%q, %v)", canon, weak)
	}
	for _, v := range []any{int(4), int64(4), uint64(4), json.Number("4"), float64(4)} {
		norm, err := normalizeLeanOption(LeanOption{Name: "n", Value: v})
		if err != nil || norm.Value != int64(4) {
			t.Fatalf("normalizeLeanOption(%T(%v)) = (%#v, %v), want int64(4)", v, v, norm.Value, err)
		}
	}
	for _, bad := range []LeanOption{
		{Name: "", Value: true},
		{Name: "bad\x00name", Value: true},
		{Name: "frac", Value: float64(1.5)},
		{Name: "overflow", Value: uint64(math.MaxUint64)},
		{Name: "jsonfrac", Value: json.Number("2.25")},
		{Name: "slice", Value: []string{"no"}},
	} {
		if _, err := normalizeLeanOption(bad); err == nil {
			t.Fatalf("expected error for invalid option %#v", bad)
		}
	}
}

func TestHashEvalLakeEnvIncludesNonPrefixedKeys(t *testing.T) {
	h1 := hashEvalLakeEnv(map[string]string{
		"PATH":            "/usr/bin",
		"CUSTOM_LAKE_VAR": "alpha",
	})
	h2 := hashEvalLakeEnv(map[string]string{
		"PATH":            "/usr/bin",
		"CUSTOM_LAKE_VAR": "beta",
	})
	if h1 == h2 {
		t.Fatalf("expected non-LAKE_/ELAN_/LEAN_ clientEnv key change to invalidate eval cache hash")
	}
}

func TestLakefileExtractLeanArgsRuntimeFlags(t *testing.T) {
	t.Run("valid runtime flags and -M parsing", func(t *testing.T) {
		cases := []struct {
			name     string
			args     []string
			wantMem  int64
			wantOpts []LeanOption
		}{
			{name: "two-token -M", args: []string{"-M", "2048"}, wantMem: 2048},
			{name: "two-token --memory", args: []string{"--memory", "2048"}, wantMem: 2048},
			{name: "attached -M2048", args: []string{"-M2048"}, wantMem: 2048},
			{name: "eq --memory=2048", args: []string{"--memory=2048"}, wantMem: 2048},
			{name: "two-token --threads", args: []string{"--threads", "4"}},
			{name: "eq --threads=4", args: []string{"--threads=4"}},
			{name: "two-token -j", args: []string{"-j", "4"}},
			{name: "attached -j4", args: []string{"-j4"}},
			{name: "two-token --timeout", args: []string{"--timeout", "100000"}},
			{name: "eq --timeout=100000", args: []string{"--timeout=100000"}},
			{name: "two-token -T", args: []string{"-T", "100"}},
			{name: "attached -T100", args: []string{"-T100"}},
			{name: "two-token --tstack", args: []string{"--tstack", "8192"}},
			{name: "eq --tstack=8192", args: []string{"--tstack=8192"}},
			{name: "two-token -s", args: []string{"-s", "8192"}},
			{name: "attached -s8192", args: []string{"-s8192"}},
			{
				name: "mixed with -D and last -M wins",
				args: []string{
					"-M", "1024",
					"--threads", "4",
					"-DautoImplicit=false",
					"--timeout", "100000",
					"--tstack", "8192",
					"-s", "8192",
					"--memory=4096",
				},
				wantMem:  4096,
				wantOpts: []LeanOption{{Name: "autoImplicit", Value: false}},
			},
			{
				name:    "-M 0 clears previous -M",
				args:    []string{"-M", "2048", "--memory=0"},
				wantMem: 0,
			},
			{
				name:    "positive -M after 0 wins",
				args:    []string{"--memory=0", "-M2048"},
				wantMem: 2048,
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				got, err := extractLeanArgs(tc.args, "moreLeanArgs")
				if err != nil {
					t.Fatalf("ExtractLeanArgs(%v) unexpected error: %v", tc.args, err)
				}
				if got.MaxMemoryMB != tc.wantMem {
					t.Fatalf("ExtractLeanArgs(%v) MaxMemoryMB = %d, want %d", tc.args, got.MaxMemoryMB, tc.wantMem)
				}
				if !reflect.DeepEqual(got.Opts, tc.wantOpts) {
					t.Fatalf("ExtractLeanArgs(%v) Opts = %#v, want %#v", tc.args, got.Opts, tc.wantOpts)
				}
			})
		}
	})

	t.Run("trailing and invalid runtime flags fail cleanly", func(t *testing.T) {
		trailingCases := []struct {
			flag string
			args []string
		}{
			{flag: "-j", args: []string{"-j"}},
			{flag: "--threads", args: []string{"--threads"}},
			{flag: "-M", args: []string{"-DautoImplicit=false", "-M"}},
			{flag: "--memory", args: []string{"--memory"}},
			{flag: "-T", args: []string{"-T"}},
			{flag: "--timeout", args: []string{"--timeout"}},
			{flag: "--tstack", args: []string{"--tstack"}},
			{flag: "-s", args: []string{"-s"}},
		}
		for _, tc := range trailingCases {
			_, err := extractLeanArgs(tc.args, "package.moreLeanArgs")
			if err == nil {
				t.Fatalf("expected error for trailing %s in %v", tc.flag, tc.args)
			}
			want := "package.moreLeanArgs has trailing " + tc.flag + " without value"
			if err.Error() != want {
				t.Fatalf("ExtractLeanArgs(%v) error = %q, want %q", tc.args, err.Error(), want)
			}
		}

		invalidCases := [][]string{
			{"--memory="},
			{"--threads="},
			{"--timeout="},
			{"--tstack="},
			{"-M", "abc"},
			{"-Mabc"},
			{"--memory", "abc"},
			{"--memory=abc"},
			{"-M", "-5"},
			{"-M-5"},
			{"--memory", "-5"},
			{"--memory=-5"},
			{"-M", "+2048"},
			{"-M", "999999999999999999999999"},
			{"-M", ""},
			{"--threads", ""},
			{"-shared"},
		}
		for _, args := range invalidCases {
			if _, err := extractLeanArgs(args, "package.moreLeanArgs"); err == nil {
				t.Fatalf("expected error for invalid args %v", args)
			}
		}
	})

	t.Run("FinalizeConfig memory precedence", func(t *testing.T) {
		proj := t.TempDir()
		cfg := Config{
			PkgName:            "pkg",
			PkgWeakMaxMemoryMB: 1024,
			PkgMoreMaxMemoryMB: 2048,
			Libs: []LibTargetSpec{
				{Name: "InheritPkgMore", WeakMaxMemoryMB: 1536},
				{Name: "OverrideLibMore", WeakMaxMemoryMB: 1536, MoreMaxMemoryMB: 3072},
			},
		}
		FinalizeConfig(&cfg, proj)
		if cfg.PkgMaxMemoryMB != 2048 {
			t.Fatalf("PkgMaxMemoryMB = %d, want 2048", cfg.PkgMaxMemoryMB)
		}
		if cfg.Libs[0].MaxMemoryMB != 2048 {
			t.Fatalf("Libs[0].MaxMemoryMB = %d, want 2048 (pkg.more overrides lib.weak)", cfg.Libs[0].MaxMemoryMB)
		}
		if cfg.Libs[1].MaxMemoryMB != 3072 {
			t.Fatalf("Libs[1].MaxMemoryMB = %d, want 3072 (lib.more overrides pkg.more)", cfg.Libs[1].MaxMemoryMB)
		}

		defaultCfg := Config{
			PkgName:            "defpkg",
			PkgWeakMaxMemoryMB: 1024,
		}
		FinalizeConfig(&defaultCfg, proj)
		if defaultCfg.PkgMaxMemoryMB != 1024 || len(defaultCfg.Libs) != 1 || defaultCfg.Libs[0].MaxMemoryMB != 1024 {
			t.Fatalf("default lib memory mismatch: %+v", defaultCfg)
		}
	})

	t.Run("TOML loader precedence and cache clone", func(t *testing.T) {
		proj := t.TempDir()
		tomlCfg := `name = "memtoml"
weakLeanArgs = ["-M", "1024", "--threads", "4"]
moreLeanArgs = ["--memory=2048", "--timeout", "100000"]

[[lean_lib]]
name = "LibWeak"
weakLeanArgs = ["-M1536", "--tstack", "8192"]

[[lean_lib]]
name = "LibMore"
weakLeanArgs = ["-M", "1536"]
moreLeanArgs = ["-M", "3072", "-s", "8192"]

[[lean_exe]]
name = "ExeMore"
moreLeanArgs = ["--memory", "4096"]
`
		lakePath := filepath.Join(proj, "lakefile.toml")
		if err := os.WriteFile(lakePath, []byte(tomlCfg), 0o644); err != nil {
			t.Fatal(err)
		}
		for pass := 0; pass < 2; pass++ {
			cfg, err := Load(context.Background(), toolchain.Toolchain{}, proj, lakePath, "toml", LoadOptions{})
			if err != nil {
				t.Fatalf("TOML Load pass %d failed: %v", pass, err)
			}
			if cfg.PkgMaxMemoryMB != 2048 {
				t.Fatalf("pass %d PkgMaxMemoryMB = %d, want 2048", pass, cfg.PkgMaxMemoryMB)
			}
			if len(cfg.Libs) != 3 {
				t.Fatalf("pass %d len(Libs) = %d, want 3", pass, len(cfg.Libs))
			}
			if cfg.Libs[0].MaxMemoryMB != 2048 || cfg.Libs[1].MaxMemoryMB != 3072 || cfg.Libs[2].MaxMemoryMB != 4096 {
				t.Fatalf("pass %d lib MaxMemoryMBs = [%d %d %d], want [2048 3072 4096]",
					pass, cfg.Libs[0].MaxMemoryMB, cfg.Libs[1].MaxMemoryMB, cfg.Libs[2].MaxMemoryMB)
			}
		}
	})

	t.Run("declarative loader precedence and cache clone", func(t *testing.T) {
		proj := t.TempDir()
		leanCfg := `import Lake
open Lake DSL

package memdecl where
  weakLeanArgs := #["-M", "1024", "--threads", "4"]
  moreLeanArgs := #["--memory=2048", "--tstack=8192"]

lean_lib LibWeak where
  weakLeanArgs := #["-M1536"]

lean_lib LibMore where
  weakLeanArgs := #["-M", "1536"]
  moreLeanArgs := #["-M", "3072", "--timeout", "100000"]

lean_exe ExeMore where
  moreLeanArgs := #["--memory", "4096", "-s", "8192"]
`
		cfg, err := parseDeclarativeLean(proj, []byte(leanCfg))
		if err != nil {
			t.Fatalf("parseDeclarativeLean failed: %v", err)
		}
		for pass := 0; pass < 2; pass++ {
			got := cfg
			if pass == 1 {
				got = cloneConfigForRoot(cfg, proj)
			}
			if got.PkgMaxMemoryMB != 2048 {
				t.Fatalf("pass %d PkgMaxMemoryMB = %d, want 2048", pass, got.PkgMaxMemoryMB)
			}
			if len(got.Libs) != 3 {
				t.Fatalf("pass %d len(Libs) = %d, want 3", pass, len(got.Libs))
			}
			if got.Libs[0].MaxMemoryMB != 2048 || got.Libs[1].MaxMemoryMB != 3072 || got.Libs[2].MaxMemoryMB != 4096 {
				t.Fatalf("pass %d lib MaxMemoryMBs = [%d %d %d], want [2048 3072 4096]",
					pass, got.Libs[0].MaxMemoryMB, got.Libs[1].MaxMemoryMB, got.Libs[2].MaxMemoryMB)
			}
		}
	})

	t.Run("eval config builder and cloneConfigForRoot", func(t *testing.T) {
		proj := t.TempDir()
		evalRes := evalResultJSON{
			PkgName:     "memeval",
			SrcDir:      ".",
			BuildType:   "release",
			PkgWeakArgs: []string{"-M", "1024", "--threads", "4"},
			PkgMoreArgs: []string{"--memory=2048"},
			Libs: []evalLibJSON{
				{Name: "LibWeak", SrcDir: ".", Roots: []string{"LibWeak"}, WeakArgs: []string{"-M1536"}},
				{Name: "LibMore", SrcDir: ".", Roots: []string{"LibMore"}, WeakArgs: []string{"-M1536"}, MoreArgs: []string{"-M", "3072", "-s", "8192"}},
			},
			Exes: []evalExeJSON{
				{Name: "ExeMore", SrcDir: ".", Root: "ExeMore", MoreArgs: []string{"--memory", "4096"}},
			},
		}
		cfg, err := buildConfigFromEval(proj, evalRes)
		if err != nil {
			t.Fatalf("buildConfigFromEval failed: %v", err)
		}
		cloned := cloneConfigForRoot(cfg, proj)
		if cloned.PkgMaxMemoryMB != 2048 || cloned.PkgWeakMaxMemoryMB != 1024 || cloned.PkgMoreMaxMemoryMB != 2048 {
			t.Fatalf("cloned pkg memory fields = (%d, %d, %d), want (1024, 2048, 2048)",
				cloned.PkgWeakMaxMemoryMB, cloned.PkgMoreMaxMemoryMB, cloned.PkgMaxMemoryMB)
		}
		if len(cloned.Libs) != 3 || cloned.Libs[0].MaxMemoryMB != 2048 || cloned.Libs[1].MaxMemoryMB != 3072 || cloned.Libs[2].MaxMemoryMB != 4096 {
			t.Fatalf("cloned lib memory mismatch: %+v", cloned.Libs)
		}
	})

	t.Run("eval loader hooks and live Lake evaluation", func(t *testing.T) {
		proj := t.TempDir()
		lakePath := filepath.Join(proj, "lakefile.lean")
		if err := os.WriteFile(lakePath, []byte("import Lake\nopen Lake DSL\ndef hookPkgBT : BuildType := .release\npackage hookerr where\n  buildType := hookPkgBT\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		wantHookErr := errors.New("slot queue canceled")
		_, err := Load(context.Background(), toolchain.Toolchain{}, proj, lakePath, "lean", LoadOptions{
			EvalHooks: &EvalHooks{
				AcquireSlot: func(context.Context) (func(), error) {
					return nil, wantHookErr
				},
			},
		})
		if !errors.Is(err, wantHookErr) {
			t.Fatalf("expected AcquireSlot error %v, got %v", wantHookErr, err)
		}

		// Test TrackProcess finish error propagation when child fails (runErr != nil)
		// and release() still runs via defer.
		fakeSysroot := t.TempDir()
		fakeBin := filepath.Join(fakeSysroot, "bin")
		if err := os.MkdirAll(fakeBin, 0o755); err != nil {
			t.Fatal(err)
		}
		fakeLean := filepath.Join(fakeBin, "lean")
		if err := os.WriteFile(fakeLean, []byte("#!/bin/sh\nexit 1\n"), 0o755); err != nil {
			t.Fatal(err)
		}
		fakeTC := toolchain.Toolchain{Sysroot: toolchain.SysrootDir(fakeSysroot)}
		wantKillErr := errors.New("killed by memory monitor")
		var errAcquired, errReleased, errTrackedPID int
		_, err = Load(context.Background(), fakeTC, proj, lakePath, "lean", LoadOptions{
			EvalHooks: &EvalHooks{
				AcquireSlot: func(context.Context) (func(), error) {
					errAcquired++
					return func() { errReleased++ }, nil
				},
				TrackProcess: func(pid int, dispFile string) func() error {
					errTrackedPID = pid
					return func() error { return wantKillErr }
				},
			},
		})
		if !errors.Is(err, wantKillErr) {
			t.Fatalf("expected TrackProcess finish error %v, got %v", wantKillErr, err)
		}
		if errAcquired != 1 || errReleased != 1 || errTrackedPID <= 0 {
			t.Fatalf("expected AcquireSlot/release/TrackProcess on failed eval, got acquired=%d released=%d pid=%d",
				errAcquired, errReleased, errTrackedPID)
		}

		// WrapCommand runs after AcquireSlot and its command replaces lean's.
		marker := filepath.Join(t.TempDir(), "wrapped")
		var wrapOrder []string
		_, err = Load(context.Background(), fakeTC, proj, lakePath, "lean", LoadOptions{
			EvalHooks: &EvalHooks{
				AcquireSlot: func(context.Context) (func(), error) {
					wrapOrder = append(wrapOrder, "acquire")
					return func() { wrapOrder = append(wrapOrder, "release") }, nil
				},
				WrapCommand: func(bin string, args, env []string) (string, []string, []string) {
					wrapOrder = append(wrapOrder, "wrap")
					if bin != fakeLean || len(args) == 0 || args[len(args)-1] != "--stdin" {
						t.Errorf("WrapCommand got (%q, %q)", bin, args)
					}
					script := `printf '%s' "$0" > "` + marker + `"; exec "$0" "$@"`
					return "/bin/sh", append([]string{"-c", script, bin}, args...), env
				},
				TrackProcess: func(int, string) func() error {
					wrapOrder = append(wrapOrder, "track")
					return func() error { return nil }
				},
			},
		})
		if err == nil {
			t.Fatal("wrapped failing lean must still fail")
		}
		if got, _ := os.ReadFile(marker); string(got) != fakeLean {
			t.Fatalf("wrapper did not exec lean: marker=%q", got)
		}
		if strings.Join(wrapOrder, ",") != "acquire,wrap,track,release" {
			t.Fatalf("hook order = %v", wrapOrder)
		}

		if testing.Short() {
			t.Skip("skipping live Lean subprocess test in -short mode")
		}
		tc, ok := resolveInstalledTestToolchain(t)
		if !ok {
			skipWithoutLean(t, "no installed elan toolchain available for live lakefile eval test")
		}
		liveProj := t.TempDir()
		liveLake := filepath.Join(liveProj, "lakefile.lean")
		liveCfg := `import Lake
open Lake DSL

def dynMem : Array String := #["-M", "2048", "--threads", "4", "--timeout", "100000", "--tstack", "8192", "-s", "8192", "-Dpp.all=true"]
def dynBT : BuildType := if 2 + 2 == 4 then .debug else .release

package memlive where
  buildType := dynBT
  moreLeanArgs := dynMem
  leanOptions := #[⟨` + "`autoImplicit" + `, false⟩, ⟨` + "`maxHeartbeats" + `, 400000⟩, ⟨` + "`pp.tag" + `, "ok"⟩]

lean_lib LibInherit where
  roots := #[]
  globs := #[.submodules ` + "`SubOnly" + `, Glob.submodules ` + "`SubOnlyAlt" + `, ` + "`SubMacro.+" + `]

lean_lib LibOverride where
  moreLeanArgs := #["--memory=3072"]
  leanOptions := #[⟨` + "`autoImplicit" + `, true⟩]
  roots := #[]
  globs := #[.andSubmodules ` + "`AndSub" + `, Glob.andSubmodules ` + "`AndSubAlt" + `, ` + "`AndMacro.*" + `, .one ` + "`Single" + `]
`
		if err := os.WriteFile(liveLake, []byte(liveCfg), 0o644); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(liveProj, "lean-toolchain"), []byte(tc.RawID+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
		var acquired, released, trackedPID int
		var trackedFile string
		var finished bool
		hooks := &EvalHooks{
			AcquireSlot: func(context.Context) (func(), error) {
				acquired++
				return func() { released++ }, nil
			},
			TrackProcess: func(pid int, dispFile string) func() error {
				trackedPID = pid
				trackedFile = dispFile
				return func() error {
					finished = true
					return nil
				}
			},
		}
		cfg, err := Load(context.Background(), tc, liveProj, liveLake, "lean", LoadOptions{
			EvalHooks: hooks,
		})
		if err != nil {
			t.Fatalf("live eval Load failed: %v", err)
		}
		if acquired != 1 || released != 1 || trackedPID <= 0 || trackedFile != liveLake || !finished {
			t.Fatalf("unexpected EvalHooks telemetry: acquired=%d released=%d pid=%d file=%q finished=%v",
				acquired, released, trackedPID, trackedFile, finished)
		}
		if cfg.PkgMaxMemoryMB != 2048 || len(cfg.Libs) != 2 || cfg.Libs[0].MaxMemoryMB != 2048 || cfg.Libs[1].MaxMemoryMB != 3072 {
			t.Fatalf("live eval memory mismatch: pkg=%d libs=%+v", cfg.PkgMaxMemoryMB, cfg.Libs)
		}
		if cfg.PkgBuildType != "debug" {
			t.Fatalf("live eval PkgBuildType = %q, want debug", cfg.PkgBuildType)
		}
		wantPkgOpts := []LeanOption{
			{Name: "autoImplicit", Value: false},
			{Name: "maxHeartbeats", Value: int64(400000)},
			{Name: "pp.tag", Value: "ok"},
		}
		if !reflect.DeepEqual(cfg.PkgLeanOpts, wantPkgOpts) {
			t.Fatalf("PkgLeanOpts = %#v, want %#v", cfg.PkgLeanOpts, wantPkgOpts)
		}
		wantMoreOpts := []LeanOption{{Name: "pp.all", Value: true}}
		if !reflect.DeepEqual(cfg.PkgMoreArgOpts, wantMoreOpts) {
			t.Fatalf("PkgMoreArgOpts = %#v, want %#v", cfg.PkgMoreArgOpts, wantMoreOpts)
		}
		wantOverrideOpts := []LeanOption{{Name: "autoImplicit", Value: true}}
		if !reflect.DeepEqual(cfg.Libs[1].LeanOpts, wantOverrideOpts) {
			t.Fatalf("LibOverride LeanOpts = %#v, want %#v", cfg.Libs[1].LeanOpts, wantOverrideOpts)
		}
		wantInheritGlobs := []string{"SubOnly.+", "SubOnlyAlt.+", "SubMacro.+"}
		wantOverrideGlobs := []string{"AndSub.*", "AndSubAlt.*", "AndMacro.*", "Single"}
		if !reflect.DeepEqual(cfg.Libs[0].Globs, wantInheritGlobs) || !reflect.DeepEqual(cfg.Libs[1].Globs, wantOverrideGlobs) {
			t.Fatalf("live eval globs mismatch: got (%#v, %#v)", cfg.Libs[0].Globs, cfg.Libs[1].Globs)
		}
		if _, statErr := os.Stat(filepath.Join(liveProj, ".lake")); !os.IsNotExist(statErr) {
			t.Fatalf("lakefile eval must not create .lake in project root, statErr=%v", statErr)
		}
		cfgCached, err := Load(context.Background(), tc, liveProj, liveLake, "lean", LoadOptions{
			EvalHooks: hooks,
		})
		if err != nil {
			t.Fatalf("cached live eval Load failed: %v", err)
		}
		if acquired != 1 || cfgCached.PkgMaxMemoryMB != 2048 || cfgCached.Libs[1].MaxMemoryMB != 3072 {
			t.Fatalf("unexpected cached eval result: acquired=%d cfg=%+v", acquired, cfgCached)
		}
	})
}

// skipWithoutLean skips a test that needs an installed Lean toolchain. With
// LEAN_FAST_REQUIRE_LEAN_TESTS=1 (set in CI) and no -short, it fails instead.
func skipWithoutLean(t *testing.T, format string, args ...any) {
	t.Helper()
	if os.Getenv("LEAN_FAST_REQUIRE_LEAN_TESTS") == "1" && !testing.Short() {
		t.Fatalf("Lean toolchain required by LEAN_FAST_REQUIRE_LEAN_TESTS=1: "+format, args...)
	}
	t.Skipf(format, args...)
}

func resolveInstalledTestToolchain(t *testing.T) (toolchain.Toolchain, bool) {
	t.Helper()
	elanHome := os.Getenv("ELAN_HOME")
	if elanHome == "" {
		if home, hErr := os.UserHomeDir(); hErr == nil {
			elanHome = filepath.Join(home, ".elan")
		}
	}
	if elanHome == "" {
		return toolchain.Toolchain{}, false
	}
	tcID := ""
	preferred := "leanprover/lean4:v4.36.0"
	if _, stErr := os.Stat(filepath.Join(elanHome, "toolchains", toolchain.SanitizeToolchainID(preferred), "bin", "lake")); stErr == nil {
		tcID = preferred
	} else if ents, rErr := os.ReadDir(filepath.Join(elanHome, "toolchains")); rErr == nil {
		for _, ent := range ents {
			if !ent.IsDir() {
				continue
			}
			if _, stErr := os.Stat(filepath.Join(elanHome, "toolchains", ent.Name(), "bin", "lake")); stErr == nil {
				tcID = strings.NewReplacer("---", ":", "--", "/").Replace(ent.Name())
				break
			}
		}
	}
	if tcID == "" {
		return toolchain.Toolchain{}, false
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "lean-toolchain"), []byte(tcID+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	tc, err := toolchain.Resolve(context.Background(), dir, toolchain.ResolveOptions{})
	if err != nil {
		return toolchain.Toolchain{}, false
	}
	return tc, true
}

func TestLakefileGlobParityWithLake(t *testing.T) {
	// Per Lake/Config/Glob.lean:
	//   .one n           => "n"
	//   .submodules n    => "n.+" (matches submodules only, not n)
	//   .andSubmodules n => "n.*" (matches n and all submodules)
	src := `import Lake
open Lake DSL

package globtest

lean_lib SubOnly where
  roots := #[]
  globs := #[.submodules ` + "`SubOnly" + `, Glob.submodules ` + "`SubOnlyAlt" + `, ` + "`SubMacro.+" + `]

lean_lib AndSub where
  roots := #[]
  globs := #[.andSubmodules ` + "`AndSub" + `, Glob.andSubmodules ` + "`AndSubAlt" + `, ` + "`AndMacro.*" + `]

lean_lib Literal where
  roots := #[]
  globs := #[.one ` + "`Single" + `, Glob.one ` + "`SingleAlt" + `]
`
	proj := t.TempDir()
	lakePath := filepath.Join(proj, "lakefile.lean")
	if err := os.WriteFile(lakePath, []byte(src), 0o644); err != nil {
		t.Fatal(err)
	}

	assertGlobs := func(label string, cfg Config) {
		t.Helper()
		byLib := make(map[string][]string, len(cfg.Libs))
		for _, lib := range cfg.Libs {
			byLib[lib.Name] = lib.Globs
		}
		want := map[string][]string{
			"SubOnly": {"SubOnly.+", "SubOnlyAlt.+", "SubMacro.+"},
			"AndSub":  {"AndSub.*", "AndSubAlt.*", "AndMacro.*"},
			"Literal": {"Single", "SingleAlt"},
		}
		for name, wantGlobs := range want {
			if !reflect.DeepEqual(byLib[name], wantGlobs) {
				t.Fatalf("%s: lib %s globs = %#v, want %#v", label, name, byLib[name], wantGlobs)
			}
		}
	}

	rawLake, err := os.ReadFile(lakePath)
	if err != nil {
		t.Fatal(err)
	}
	declCfg, err := parseDeclarativeLean(proj, rawLake)
	if err != nil {
		t.Fatalf("parseDeclarativeLean: %v", err)
	}
	assertGlobs("declarative", declCfg)
}

func TestDeclarativeFirstZeroSubprocessAndDynamicFallback(t *testing.T) {
	t.Run("declarative_lakefile_spawns_zero_lean_subprocess", func(t *testing.T) {
		proj := t.TempDir()
		lakePath := filepath.Join(proj, "lakefile.lean")
		src := `import Lake
open Lake DSL

package mypkg where
  version := v!"0.1.0"
  buildType := .release
  moreLeanArgs := #["-Dpp.all=true"]
  leanOptions := #[
    ⟨` + "`autoImplicit" + `, false⟩,
    { name := ` + "`linter.unusedVariables" + `, value := true }
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

require "org" / "other" @ git "main"

@[default_target]
lean_lib MyLib where
  srcDir := "src"
  roots := #[` + "`MyLib" + `]
  globs := #[.andSubmodules ` + "`MyLib" + `]

lean_exe myexe where
  root := ` + "`Main" + `
`
		if err := os.WriteFile(lakePath, []byte(src), 0o644); err != nil {
			t.Fatal(err)
		}
		// Point Sysroot at a non-existent dir and wire failing AcquireSlot/TrackProcess hooks:
		// any attempt to invoke Lean subprocess fails the test loudly.
		hookCalls := 0
		badTC := toolchain.Toolchain{Sysroot: toolchain.SysrootDir(filepath.Join(t.TempDir(), "missing-sysroot"))}
		cfg, err := Load(context.Background(), badTC, proj, lakePath, "lean", LoadOptions{
			EvalHooks: &EvalHooks{
				AcquireSlot: func(context.Context) (func(), error) {
					hookCalls++
					return nil, errors.New("unexpected evalViaLean subprocess spawned for declarative lakefile.lean")
				},
				TrackProcess: func(int, string) func() error {
					hookCalls++
					return func() error { return errors.New("unexpected subprocess tracked") }
				},
			},
		})
		if err != nil {
			t.Fatalf("declarative Load failed: %v", err)
		}
		if hookCalls != 0 {
			t.Fatalf("expected zero eval hook calls, got %d", hookCalls)
		}
		if cfg.PkgName != "mypkg" || cfg.PkgBuildType != "release" {
			t.Fatalf("unexpected pkg header: %+v", cfg)
		}
		if !reflect.DeepEqual(cfg.Requires, []string{"mathlib", "other"}) {
			t.Fatalf("requires = %#v, want [mathlib other]", cfg.Requires)
		}
		if !reflect.DeepEqual(cfg.DefaultTargets, []string{"MyLib"}) {
			t.Fatalf("defaultTargets = %#v, want [MyLib]", cfg.DefaultTargets)
		}
		if len(cfg.Libs) != 2 || cfg.Libs[0].Name != "MyLib" || cfg.Libs[1].Name != "myexe" || !cfg.Libs[1].IsExe {
			t.Fatalf("unexpected libs: %+v", cfg.Libs)
		}
		if !reflect.DeepEqual(cfg.Libs[0].Globs, []string{"MyLib.*"}) {
			t.Fatalf("MyLib globs = %#v, want [MyLib.*]", cfg.Libs[0].Globs)
		}
	})

	t.Run("non_declarative_patterns_return_ErrEvalRequired", func(t *testing.T) {
		proj := t.TempDir()
		cases := []struct {
			name string
			src  string
		}{
			{"arbitrary_def", "import Lake\nopen Lake DSL\ndef x := 1\npackage p\n"},
			{"helper_import", "import Lake\nimport HelperMod\nopen Lake DSL\npackage p\n"},
			{"eval_command", "import Lake\nopen Lake DSL\npackage p\n#eval IO.println \"hi\"\n"},
			{"dynamic_require_git_expr", "import Lake\nopen Lake DSL\npackage p\nrequire dep from git depURL @ \"main\"\n"},
			{"require_with_options", "import Lake\nopen Lake DSL\npackage p\nrequire dep from \"../dep\" with NameMap.empty\n"},
			{"dynamic_default_targets", "import Lake\nopen Lake DSL\npackage p where\n  defaultTargets := myTargets\n"},
			{"concat_lean_options", "import Lake\nopen Lake DSL\npackage p where\n  leanOptions := #[⟨`autoImplicit, false⟩] ++ #[⟨`pp.all, true⟩]\n"},
			{"unknown_field", "import Lake\nopen Lake DSL\npackage p where\n  customDynamic := helper\n"},
			{"extern_lib_io", "import Lake\nopen Lake DSL\npackage p\nextern_lib foo pkg := do return default\n"},
			{"missing_package", "import Lake\nopen Lake DSL\nlean_lib Foo\n"},
			{"non_default_attr", "import Lake\nopen Lake DSL\npackage p\n@[test_driver]\nlean_exe t\n"},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				if _, err := parseDeclarativeLean(proj, []byte(tc.src)); !errors.Is(err, ErrEvalRequired) {
					t.Fatalf("%s: expected ErrEvalRequired, got %v", tc.name, err)
				}
			})
		}
	})
}

func TestParseLeanNatLiteralAndSymbolParsing(t *testing.T) {
	// Leading-zero integer literals are decimal in Lean 4 (never Go octal).
	natCases := []struct {
		raw  string
		want int64
		ok   bool
	}{
		{"0", 0, true},
		{"0100", 100, true},
		{"0_100", 100, true},
		{"0x10", 16, true},
		{"0Xff", 255, true},
		{"0o10", 8, true},
		{"0O77", 63, true},
		{"0b1010", 10, true},
		{"0B1_1", 3, true},
		{"0189", 189, true},
		{"_10", 0, false},
		{"10_", 0, false},
		{"0x", 0, false},
		{"0_x10", 0, false},
		{"0x_10", 0, false},
		{"1__0", 0, false},
		{"0x-1", 0, false},
		{"0o8", 0, false},
		{"0b2", 0, false},
		{"-1", 0, false},
	}
	for _, tc := range natCases {
		got, ok := parseLeanNatLiteral(tc.raw)
		if ok != tc.ok || (ok && got != tc.want) {
			t.Fatalf("parseLeanNatLiteral(%q) = (%d, %v), want (%d, %v)", tc.raw, got, ok, tc.want, tc.ok)
		}
	}

	// parseLeanSymbol rejects double-backticks and dynamic expressions,
	// while decoding multi-segment guillemet names cleanly.
	symOK := []struct {
		raw  string
		want string
	}{
		{"`Foo", "Foo"},
		{"`Foo.Bar", "Foo.Bar"},
		{"`Foo.+", "Foo.+"},
		{"`Foo.*", "Foo.*"},
		{"`\u00abFoo\u00bb", "Foo"},
		{"`\u00abFoo\u00bb.\u00abBar\u00bb", "Foo.Bar"},
		{"`\u00abFoo\u00bb.Baz.+", "Foo.Baz.+"},
		{"`\u00abSub Macro\u00bb.*", "Sub Macro.*"},
		{"\"QuotedPkg\"", "QuotedPkg"},
	}
	for _, tc := range symOK {
		got, ok := parseLeanSymbol(tc.raw)
		if !ok || got != tc.want {
			t.Fatalf("parseLeanSymbol(%q) = (%q, %v), want (%q, true)", tc.raw, got, ok, tc.want)
		}
	}
	symBad := []string{
		"``Foo",
		"``Foo.Bar",
		"`\u00abA\u00bb ++ `\u00abB\u00bb",
		"`\u00abA\u00bb\u00abB\u00bb",
		"`\u00ab\u00bb",
		"`\u00abunclosed",
		"`\u00aba.b\u00bb.c",
		"`Foo.",
		"`.Foo",
		"`Foo..Bar",
		"bareIdent",
	}
	for _, raw := range symBad {
		if got, ok := parseLeanSymbol(raw); ok {
			t.Fatalf("parseLeanSymbol(%q) unexpectedly accepted %q", raw, got)
		}
	}
}

func TestLoadDeclarative(t *testing.T) {
	t.Run("toml package", func(t *testing.T) {
		dir := t.TempDir()
		tomlSrc := `
name = "demo_pkg"
defaultTargets = ["Demo"]
[[require]]
name = "batteries"
[[lean_lib]]
name = "Demo"
srcDir = "src"
[[lean_exe]]
name = "cache"
root = "Cache.Main"
`
		if err := os.WriteFile(filepath.Join(dir, "lakefile.toml"), []byte(tomlSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		cfg, err := LoadDeclarative(dir)
		if err != nil {
			t.Fatalf("LoadDeclarative(toml): %v", err)
		}
		if cfg.PkgName != "demo_pkg" {
			t.Fatalf("PkgName = %q, want demo_pkg", cfg.PkgName)
		}
		if len(cfg.Requires) != 1 || cfg.Requires[0] != "batteries" {
			t.Fatalf("Requires = %v, want [batteries]", cfg.Requires)
		}
		if len(cfg.Libs) != 2 {
			t.Fatalf("Libs len = %d, want 2", len(cfg.Libs))
		}
		wantSrc := filepath.Join(dir, "src")
		if cfg.Libs[0].SrcDir != wantSrc {
			t.Fatalf("Libs[0].SrcDir = %q, want %q", cfg.Libs[0].SrcDir, wantSrc)
		}
		if !cfg.Libs[1].IsExe || cfg.Libs[1].Name != "cache" {
			t.Fatalf("Libs[1] = %+v, want exe cache", cfg.Libs[1])
		}

		// Verify mutating returned slices does not corrupt static cache entries.
		cfg.Requires[0] = "corrupted"
		cfg.Libs[0].Name = "Corrupted"
		again, err := LoadDeclarative(dir)
		if err != nil {
			t.Fatalf("LoadDeclarative repeat: %v", err)
		}
		if again.Requires[0] != "batteries" || again.Libs[0].Name != "Demo" {
			t.Fatalf("cache was mutated by caller: req=%v lib=%q", again.Requires, again.Libs[0].Name)
		}
	})

	t.Run("prefers lakefile.lean over lakefile.toml", func(t *testing.T) {
		dir := t.TempDir()
		leanSrc := "import Lake\nopen Lake DSL\npackage fromLean\nlean_lib FromLean\n"
		tomlSrc := "name = \"fromToml\"\n[[lean_lib]]\nname = \"FromToml\"\n"
		if err := os.WriteFile(filepath.Join(dir, "lakefile.lean"), []byte(leanSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dir, "lakefile.toml"), []byte(tomlSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		cfg, err := LoadDeclarative(dir)
		if err != nil {
			t.Fatalf("LoadDeclarative(both): %v", err)
		}
		if cfg.PkgName != "fromLean" {
			t.Fatalf("PkgName = %q, want fromLean", cfg.PkgName)
		}
	})

	t.Run("does not walk ancestor directories", func(t *testing.T) {
		parent := t.TempDir()
		child := filepath.Join(parent, "sub")
		if err := os.MkdirAll(child, 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(parent, "lakefile.toml"), []byte("name = \"parent\"\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		_, err := LoadDeclarative(child)
		if err == nil || !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("expected wrapped os.ErrNotExist for child without lakefile, got %v", err)
		}
	})

	t.Run("rejects empty path, file path, and broken symlink", func(t *testing.T) {
		if _, err := LoadDeclarative(""); err == nil {
			t.Fatal("expected error for empty path")
		}
		dir := t.TempDir()
		f := filepath.Join(dir, "notadir")
		if err := os.WriteFile(f, []byte("x"), 0o600); err != nil {
			t.Fatal(err)
		}
		if _, err := LoadDeclarative(f); err == nil {
			t.Fatal("expected error for regular file path")
		}
		symDir := t.TempDir()
		if err := os.WriteFile(filepath.Join(symDir, "lakefile.toml"), []byte("name = \"fallback\"\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(filepath.Join(symDir, "missing.lean"), filepath.Join(symDir, "lakefile.lean")); err == nil {
			_, err := LoadDeclarative(symDir)
			if err == nil {
				t.Fatal("expected broken lakefile.lean symlink to fail closed instead of reading lakefile.toml")
			}
			if errors.Is(err, os.ErrNotExist) {
				t.Fatalf("broken symlink error should not match os.ErrNotExist: %v", err)
			}
		}
	})

	t.Run("strict Lake DSL require, field, identifier, and option quoting rules", func(t *testing.T) {
		validDir := t.TempDir()
		validSrc := `import Lake
open Lake DSL
package ` + "\u00abmy-pkg\u00bb" + `
require "org" / "subdep" from git "https://example.com/repo.git" / "sub"
require "org" / maindep from git "https://example.com/repo.git" @ "main" / "sub"
require localcopy from copy "../dep"
`
		if err := os.WriteFile(filepath.Join(validDir, "lakefile.lean"), []byte(validSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		cfg, err := LoadDeclarative(validDir)
		if err != nil {
			t.Fatalf("LoadDeclarative(valid DSL): %v", err)
		}
		if cfg.PkgName != "my-pkg" {
			t.Fatalf("PkgName = %q, want my-pkg", cfg.PkgName)
		}
		wantReqs := []string{"subdep", "maindep", "localcopy"}
		if len(cfg.Requires) != len(wantReqs) {
			t.Fatalf("Requires = %v, want %v", cfg.Requires, wantReqs)
		}
		for i, w := range wantReqs {
			if cfg.Requires[i] != w {
				t.Fatalf("Requires[%d] = %q, want %q", i, cfg.Requires[i], w)
			}
		}

		rejectCases := []struct {
			name string
			src  string
		}{
			{"git_subdir_missing_slash", "import Lake\nopen Lake DSL\npackage p\nrequire d from git \"https://example.com/r.git\" \"sub\"\n"},
			{"unquoted_require_scope", "import Lake\nopen Lake DSL\npackage p\nrequire org / dep\n"},
			{"hyphen_unquoted_pkg", "import Lake\nopen Lake DSL\npackage my-pkg\n"},
			{"hyphen_unquoted_lib", "import Lake\nopen Lake DSL\npackage p\nlean_lib my-lib\n"},
			{"pkg_default_targets_field", "import Lake\nopen Lake DSL\npackage p where\n  defaultTargets := #[`Foo]\n"},
			{"exe_precompile_modules", "import Lake\nopen Lake DSL\npackage p\nlean_exe e where\n  precompileModules := true\n"},
			{"guillemet_option_name", "import Lake\nopen Lake DSL\npackage p where\n  leanOptions := #[\u27e8`foo.\u00ab123\u00bb, true\u27e9]\n"},
		}
		for _, tc := range rejectCases {
			t.Run(tc.name, func(t *testing.T) {
				d := t.TempDir()
				if err := os.WriteFile(filepath.Join(d, "lakefile.lean"), []byte(tc.src), 0o600); err != nil {
					t.Fatal(err)
				}
				if _, err := LoadDeclarative(d); !errors.Is(err, ErrEvalRequired) {
					t.Fatalf("%s: got err=%v, want ErrEvalRequired", tc.name, err)
				}
			})
		}
	})
}

func TestParseTOMLLeanOptionsArrayAndSingletonGlobs(t *testing.T) {
	t.Run("array leanOptions and singleton glob", func(t *testing.T) {
		proj := t.TempDir()
		tomlSrc := `name = "demo"
defaultTargets = ["Foo"]
leanOptions = [
  ["autoImplicit", false],
  { name = "pp.all", value = true },
  ["maxSynthPendingDepth", 3]
]

[[lean_lib]]
name = "Foo"
roots = ["Foo"]
globs = "Foo.+"
leanOptions = [
  { name = "weak.linter.unusedVariables", value = false },
  ["format.width", 100]
]
`
		if err := os.WriteFile(filepath.Join(proj, "lakefile.toml"), []byte(tomlSrc), 0o600); err != nil {
			t.Fatal(err)
		}
		cfg, err := LoadDeclarative(proj)
		if err != nil {
			t.Fatalf("LoadDeclarative: %v", err)
		}
		wantPkgOpts := []LeanOption{
			{Name: "autoImplicit", Value: false},
			{Name: "maxSynthPendingDepth", Value: int64(3)},
			{Name: "pp.all", Value: true},
		}
		if !reflect.DeepEqual(cfg.PkgLeanOpts, wantPkgOpts) {
			t.Fatalf("PkgLeanOpts = %#v, want %#v", cfg.PkgLeanOpts, wantPkgOpts)
		}
		if len(cfg.Libs) != 1 {
			t.Fatalf("Libs = %#v", cfg.Libs)
		}
		if !reflect.DeepEqual(cfg.Libs[0].Globs, []string{"Foo.+"}) {
			t.Fatalf("Globs = %#v, want [Foo.+]", cfg.Libs[0].Globs)
		}
		wantLibOpts := []LeanOption{
			{Name: "weak.linter.unusedVariables", Value: false},
			{Name: "format.width", Value: int64(100)},
		}
		if !reflect.DeepEqual(cfg.Libs[0].LeanOpts, wantLibOpts) {
			t.Fatalf("Lib LeanOpts = %#v, want %#v", cfg.Libs[0].LeanOpts, wantLibOpts)
		}
	})

	t.Run("wrong-type globs roots defaultTargets and leanOptions error", func(t *testing.T) {
		badCases := []struct {
			name string
			src  string
		}{
			{"globs_int", "name = \"p\"\n[[lean_lib]]\nname = \"L\"\nglobs = 42\n"},
			{"globs_bad_elem", "name = \"p\"\n[[lean_lib]]\nname = \"L\"\nglobs = [\"L.+\", 42]\n"},
			{"roots_string", "name = \"p\"\n[[lean_lib]]\nname = \"L\"\nroots = \"L\"\n"},
			{"roots_bad_elem", "name = \"p\"\n[[lean_lib]]\nname = \"L\"\nroots = [123]\n"},
			{"defaultTargets_string", "name = \"p\"\ndefaultTargets = \"L\"\n"},
			{"defaultTargets_bad_elem", "name = \"p\"\ndefaultTargets = [123]\n"},
			{"leanOptions_bad_pair_len", "name = \"p\"\nleanOptions = [[\"a\"]]\n"},
			{"leanOptions_bad_table_missing", "name = \"p\"\nleanOptions = [{ name = \"a\" }]\n"},
		}
		for _, tc := range badCases {
			t.Run(tc.name, func(t *testing.T) {
				proj := t.TempDir()
				if err := os.WriteFile(filepath.Join(proj, "lakefile.toml"), []byte(tc.src), 0o600); err != nil {
					t.Fatal(err)
				}
				if _, err := LoadDeclarative(proj); err == nil {
					t.Fatalf("%s: expected error, got nil", tc.name)
				}
			})
		}
	})
}

func TestDeclarativeGuillemetTargetRoot(t *testing.T) {
	proj := t.TempDir()
	src := `import Lake
open Lake DSL
package demo
lean_lib ` + "\u00abFoo.Bar\u00bb" + `
lean_exe ` + "\u00abBaz.Qux\u00bb" + `
lean_lib Plain.Two
`
	if err := os.WriteFile(filepath.Join(proj, "lakefile.lean"), []byte(src), 0o600); err != nil {
		t.Fatal(err)
	}
	cfg, err := LoadDeclarative(proj)
	if err != nil {
		t.Fatalf("LoadDeclarative: %v", err)
	}
	if len(cfg.Libs) != 3 {
		t.Fatalf("Libs len = %d, want 3", len(cfg.Libs))
	}
	if !reflect.DeepEqual(cfg.Libs[0].Roots, []string{"\u00abFoo.Bar\u00bb"}) {
		t.Fatalf("lib 0 Roots = %#v, want [«Foo.Bar»]", cfg.Libs[0].Roots)
	}
	if !reflect.DeepEqual(cfg.Libs[1].Roots, []string{"\u00abBaz.Qux\u00bb"}) {
		t.Fatalf("exe 1 Roots = %#v, want [«Baz.Qux»]", cfg.Libs[1].Roots)
	}
	if !reflect.DeepEqual(cfg.Libs[2].Roots, []string{"Plain.Two"}) {
		t.Fatalf("lib 2 Roots = %#v, want [Plain.Two]", cfg.Libs[2].Roots)
	}
}
