package lakefile

import (
	"context"
	"errors"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func TestNormalizeAndWeakOptionNames(t *testing.T) {
	if isWeakOptionName("weak.") {
		t.Fatal("isWeakOptionName(\"weak.\") = true, want false")
	}
	if !isWeakOptionName("weak.linter.foo") {
		t.Fatal("isWeakOptionName(\"weak.linter.foo\") = false, want true")
	}
	for _, v := range []any{int(4), int64(4), uint32(4), float64(4)} {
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
		{Name: "slice", Value: []string{"no"}},
	} {
		if _, err := normalizeLeanOption(bad); err == nil {
			t.Fatalf("expected error for invalid option %#v", bad)
		}
	}
}

func TestEvalViaLeanSkipsUntrackedMemoizationAndZeroExitTrackError(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX shell wrapper test")
	}

	t.Run("re-evaluates when external config changes", func(t *testing.T) {
		proj := t.TempDir()
		lakePath := filepath.Join(proj, "lakefile.lean")
		if err := os.WriteFile(lakePath, []byte("import Lake\n-- dynamic fixture\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		runs := 0
		hooks := &EvalHooks{
			WrapCommand: func(bin string, args, env []string) (string, []string, []string) {
				runs++
				return "/bin/sh", []string{"-c", `printf 'LF_LAKEVAL_JSON={"pkg_name":"%s"}\n' "$(cat config.txt)"`}, env
			},
		}
		for i, want := range []string{"First", "Second"} {
			if err := os.WriteFile(filepath.Join(proj, "config.txt"), []byte(want), 0o600); err != nil {
				t.Fatal(err)
			}
			cfg, err := evalViaLean(context.Background(), toolchain.Toolchain{}, proj, lakePath, nil, hooks)
			if err != nil {
				t.Fatalf("eval %d (%s): %v", i, want, err)
			}
			if cfg.PkgName != want || runs != i+1 {
				t.Fatalf("eval %d: PkgName=%q runs=%d, want (%q, %d)", i, cfg.PkgName, runs, want, i+1)
			}
		}
	})

	t.Run("propagates TrackProcess error on exit 0 without poisoning", func(t *testing.T) {
		proj := t.TempDir()
		lakePath := filepath.Join(proj, "lakefile.lean")
		if err := os.WriteFile(lakePath, []byte("import Lake\n-- dynamic fixture\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		wantErr := errors.New("lakefile evaluation exceeded RAM limit")
		runs := 0
		failNext := true
		hooks := &EvalHooks{
			WrapCommand: func(bin string, args, env []string) (string, []string, []string) {
				runs++
				return "/bin/sh", []string{"-c", `printf 'LF_LAKEVAL_JSON={"pkg_name":"dyn"}\n'`}, env
			},
			TrackProcess: func(pid, pgid int, dispFile string) func() error {
				if pid <= 0 || pgid != pid {
					t.Errorf("expected pgid==pid>0 on Unix, got pid=%d pgid=%d", pid, pgid)
				}
				return func() error {
					if failNext {
						return wantErr
					}
					return nil
				}
			},
		}
		if _, err := evalViaLean(context.Background(), toolchain.Toolchain{}, proj, lakePath, nil, hooks); !errors.Is(err, wantErr) {
			t.Fatalf("first eval err=%v, want %v", err, wantErr)
		}
		failNext = false
		cfg, err := evalViaLean(context.Background(), toolchain.Toolchain{}, proj, lakePath, nil, hooks)
		if err != nil {
			t.Fatalf("second eval failed: %v", err)
		}
		if cfg.PkgName != "dyn" || runs != 2 {
			t.Fatalf("second eval got PkgName=%q runs=%d, want (dyn, 2)", cfg.PkgName, runs)
		}
	})

	t.Run("sanitizes host environment for nil and non-nil clientEnv", func(t *testing.T) {
		proj := t.TempDir()
		lakePath := filepath.Join(proj, "lakefile.lean")
		if err := os.WriteFile(lakePath, []byte("import Lake\n-- env fixture\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		t.Setenv("HOME", "/tmp/host-leaked-home")
		t.Setenv("CC", "/tmp/host-leaked-cc")
		t.Setenv("HOST_ONLY_VAR", "host-leaked-val")
		t.Setenv("MY_SECRET_TOKEN", "host-secret")
		t.Setenv("LEAN_PATH", "/evil/lean-path")
		t.Setenv("LEAN_FAST_INTERNAL", "internal-val")

		captureEnv := func(clientEnv map[string]string) map[string]string {
			t.Helper()
			var gotEnv []string
			hooks := &EvalHooks{
				WrapCommand: func(bin string, args, env []string) (string, []string, []string) {
					gotEnv = append([]string(nil), env...)
					return "/bin/sh", []string{"-c", `printf 'LF_LAKEVAL_JSON={"pkg_name":"envtest"}\n'`}, env
				},
			}
			if _, err := evalViaLean(context.Background(), toolchain.Toolchain{}, proj, lakePath, clientEnv, hooks); err != nil {
				t.Fatalf("evalViaLean: %v", err)
			}
			m := make(map[string]string, len(gotEnv))
			for _, kv := range gotEnv {
				if k, v, ok := strings.Cut(kv, "="); ok {
					m[k] = v
				}
			}
			return m
		}

		// Non-nil clientEnv: must not inherit host HOME/CC/unrelated/secret/unsafe vars.
		withClient := captureEnv(map[string]string{
			"PATH":       "/usr/bin:/bin",
			"CLIENT_VAR": "ok",
			"LEAN_PATH":  "/evil/client-lean-path",
		})
		if withClient["CLIENT_VAR"] != "ok" || withClient["PATH"] != "/usr/bin:/bin" {
			t.Fatalf("expected clientEnv keys preserved, got %v", withClient)
		}
		for _, forbidden := range []string{"HOME", "CC", "HOST_ONLY_VAR", "MY_SECRET_TOKEN", "LEAN_PATH", "LEAN_FAST_INTERNAL"} {
			if _, exists := withClient[forbidden]; exists {
				t.Fatalf("expected %q omitted when clientEnv != nil, got %v", forbidden, withClient)
			}
		}

		// Nil clientEnv: must sanitize host env, dropping unrelated/secret/unsafe vars.
		withNil := captureEnv(nil)
		if withNil["PATH"] == "" || withNil["HOME"] != "/tmp/host-leaked-home" {
			t.Fatalf("expected allowlisted host env preserved when clientEnv == nil, got %v", withNil)
		}
		for _, forbidden := range []string{"HOST_ONLY_VAR", "MY_SECRET_TOKEN", "LEAN_PATH", "LEAN_FAST_INTERNAL"} {
			if _, exists := withNil[forbidden]; exists {
				t.Fatalf("expected %q stripped when clientEnv == nil, got %v", forbidden, withNil)
			}
		}
	})
}

func TestLakefileExtractLeanArgsRuntimeFlags(t *testing.T) {
	t.Run("valid runtime flags", func(t *testing.T) {
		cases := []struct {
			name     string
			args     []string
			wantOpts []LeanOption
		}{
			{name: "two-token -M", args: []string{"-M", "2048"}},
			{name: "two-token --memory", args: []string{"--memory", "2048"}},
			{name: "attached -M2048", args: []string{"-M2048"}},
			{name: "eq --memory=2048", args: []string{"--memory=2048"}},
			{name: "zero -M 0", args: []string{"-M", "0"}},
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
				name: "mixed with -D",
				args: []string{
					"-M", "1024",
					"--threads", "4",
					"-DautoImplicit=false",
					"--timeout", "100000",
					"--tstack", "8192",
					"-s", "8192",
					"--memory=4096",
				},
				wantOpts: []LeanOption{{Name: "autoImplicit", Value: false}},
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				got, err := extractLeanArgs(tc.args, "moreLeanArgs")
				if err != nil {
					t.Fatalf("ExtractLeanArgs(%v) unexpected error: %v", tc.args, err)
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

	t.Run("eval config builder", func(t *testing.T) {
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
			Exes: []evalLibJSON{
				{Name: "ExeMore", SrcDir: ".", Roots: []string{"ExeMore"}, MoreArgs: []string{"--memory", "4096"}},
			},
		}
		cfg, err := buildConfigFromEval(proj, evalRes)
		if err != nil {
			t.Fatalf("buildConfigFromEval failed: %v", err)
		}
		if len(cfg.Libs) != 3 || !cfg.Libs[2].IsExe || !reflect.DeepEqual(cfg.Libs[2].Roots, []string{"ExeMore"}) {
			t.Fatalf("eval libs mismatch: %+v", cfg.Libs)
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
		var errAcquired, errReleased, errTrackedPID, errTrackedPGID int
		_, err = Load(context.Background(), fakeTC, proj, lakePath, "lean", LoadOptions{
			EvalHooks: &EvalHooks{
				AcquireSlot: func(context.Context) (func(), error) {
					errAcquired++
					return func() { errReleased++ }, nil
				},
				TrackProcess: func(pid, pgid int, dispFile string) func() error {
					errTrackedPID = pid
					errTrackedPGID = pgid
					return func() error { return wantKillErr }
				},
			},
		})
		if !errors.Is(err, wantKillErr) {
			t.Fatalf("expected TrackProcess finish error %v, got %v", wantKillErr, err)
		}
		if errAcquired != 1 || errReleased != 1 || errTrackedPID <= 0 || (runtime.GOOS != "windows" && errTrackedPGID != errTrackedPID) {
			t.Fatalf("expected AcquireSlot/release/TrackProcess on failed eval, got acquired=%d released=%d pid=%d pgid=%d",
				errAcquired, errReleased, errTrackedPID, errTrackedPGID)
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
				TrackProcess: func(int, int, string) func() error {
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
  srcDir := "pkgsrc"
  buildType := dynBT
  weakLeanArgs := #["-Dweak.linter.unusedVariables=false", "-Dpp.all=false"]
  moreLeanArgs := dynMem
  leanOptions := #[⟨` + "`autoImplicit" + `, false⟩, ⟨` + "`maxHeartbeats" + `, 400000⟩, ⟨` + "`pp.tag" + `, "ok"⟩]

@[default_target]
lean_lib LibInherit where
  weakLeanArgs := #["-Dweak.linter.foo=true"]
  globs := #[.submodules ` + "`SubOnly" + `, Glob.submodules ` + "`SubOnlyAlt" + `, ` + "`SubMacro.+" + `]

lean_lib LibOverride where
  srcDir := "sub"
  moreLeanArgs := #["--memory=3072", "-Dpp.explicit=true"]
  leanOptions := #[⟨` + "`autoImplicit" + `, true⟩, ⟨` + "`weak.linter.bar" + `, false⟩]
  roots := #[` + "`CustomRoot" + `, ` + "`OtherRoot" + `]
  globs := #[.andSubmodules ` + "`AndSub" + `, Glob.andSubmodules ` + "`AndSubAlt" + `, ` + "`AndMacro.*" + `, .one ` + "`Single" + `]

lean_exe DemoExe where
  srcDir := "exe"
  root := ` + "`ExeMain" + `
  weakLeanArgs := #["-Dweak.linter.exe=true"]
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
			TrackProcess: func(pid, pgid int, dispFile string) func() error {
				trackedPID = pid
				trackedFile = dispFile
				if runtime.GOOS != "windows" && pgid != pid {
					t.Errorf("live eval pgid=%d, want pid=%d", pgid, pid)
				}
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
		if cfg.PkgName != "memlive" {
			t.Fatalf("live eval PkgName = %q, want memlive", cfg.PkgName)
		}
		if cfg.PkgSrcDir != "pkgsrc" {
			t.Fatalf("live eval PkgSrcDir = %q, want pkgsrc", cfg.PkgSrcDir)
		}
		if cfg.PkgBuildType != "debug" {
			t.Fatalf("live eval PkgBuildType = %q, want debug", cfg.PkgBuildType)
		}
		if !reflect.DeepEqual(cfg.DefaultTargets, []string{"LibInherit"}) {
			t.Fatalf("live eval DefaultTargets = %#v, want [LibInherit]", cfg.DefaultTargets)
		}
		wantPkgWeakOpts := []LeanOption{
			{Name: "weak.linter.unusedVariables", Value: false},
			{Name: "pp.all", Value: false},
		}
		if !reflect.DeepEqual(cfg.PkgWeakArgOpts, wantPkgWeakOpts) {
			t.Fatalf("PkgWeakArgOpts = %#v, want %#v", cfg.PkgWeakArgOpts, wantPkgWeakOpts)
		}
		wantMoreOpts := []LeanOption{{Name: "pp.all", Value: true}}
		if !reflect.DeepEqual(cfg.PkgMoreArgOpts, wantMoreOpts) {
			t.Fatalf("PkgMoreArgOpts = %#v, want %#v", cfg.PkgMoreArgOpts, wantMoreOpts)
		}
		wantPkgOpts := []LeanOption{
			{Name: "autoImplicit", Value: false},
			{Name: "maxHeartbeats", Value: int64(400000)},
			{Name: "pp.tag", Value: "ok"},
		}
		if !reflect.DeepEqual(cfg.PkgLeanOpts, wantPkgOpts) {
			t.Fatalf("PkgLeanOpts = %#v, want %#v", cfg.PkgLeanOpts, wantPkgOpts)
		}
		wantSemanticOpts := []LeanOption{
			{Name: "weak.linter.unusedVariables", Value: false},
			{Name: "autoImplicit", Value: false},
			{Name: "debugAssertions", Value: true},
			{Name: "maxHeartbeats", Value: int64(400000)},
			{Name: "pp.all", Value: true},
			{Name: "pp.tag", Value: "ok"},
		}
		if !reflect.DeepEqual(cfg.SemanticOpts, wantSemanticOpts) {
			t.Fatalf("SemanticOpts = %#v, want %#v", cfg.SemanticOpts, wantSemanticOpts)
		}
		if len(cfg.Libs) != 3 {
			t.Fatalf("live eval len(Libs) = %d, want 3", len(cfg.Libs))
		}
		libInherit := cfg.Libs[0]
		if libInherit.Name != "LibInherit" || libInherit.IsExe {
			t.Fatalf("Libs[0] identity = (%q, isExe=%v), want (LibInherit, false)", libInherit.Name, libInherit.IsExe)
		}
		if wantDir := filepath.Join(liveProj, "pkgsrc"); libInherit.SrcDir != wantDir {
			t.Fatalf("LibInherit srcDir = %q, want %q", libInherit.SrcDir, wantDir)
		}
		if !reflect.DeepEqual(libInherit.Roots, []string{"LibInherit"}) {
			t.Fatalf("LibInherit Roots = %#v, want [LibInherit]", libInherit.Roots)
		}
		wantInheritGlobs := []string{"SubOnly.+", "SubOnlyAlt.+", "SubMacro.+"}
		if !reflect.DeepEqual(libInherit.Globs, wantInheritGlobs) {
			t.Fatalf("LibInherit Globs = %#v, want %#v", libInherit.Globs, wantInheritGlobs)
		}
		wantInheritWeakOpts := []LeanOption{{Name: "weak.linter.foo", Value: true}}
		if !reflect.DeepEqual(libInherit.WeakArgOpts, wantInheritWeakOpts) {
			t.Fatalf("LibInherit WeakArgOpts = %#v, want %#v", libInherit.WeakArgOpts, wantInheritWeakOpts)
		}
		libOverride := cfg.Libs[1]
		if libOverride.Name != "LibOverride" || libOverride.IsExe {
			t.Fatalf("Libs[1] identity = (%q, isExe=%v), want (LibOverride, false)", libOverride.Name, libOverride.IsExe)
		}
		if wantDir := filepath.Join(liveProj, "pkgsrc", "sub"); libOverride.SrcDir != wantDir {
			t.Fatalf("LibOverride srcDir = %q, want %q", libOverride.SrcDir, wantDir)
		}
		if !reflect.DeepEqual(libOverride.Roots, []string{"CustomRoot", "OtherRoot"}) {
			t.Fatalf("LibOverride Roots = %#v, want [CustomRoot OtherRoot]", libOverride.Roots)
		}
		wantOverrideGlobs := []string{"AndSub.*", "AndSubAlt.*", "AndMacro.*", "Single"}
		if !reflect.DeepEqual(libOverride.Globs, wantOverrideGlobs) {
			t.Fatalf("LibOverride Globs = %#v, want %#v", libOverride.Globs, wantOverrideGlobs)
		}
		wantOverrideMoreOpts := []LeanOption{{Name: "pp.explicit", Value: true}}
		if !reflect.DeepEqual(libOverride.MoreArgOpts, wantOverrideMoreOpts) {
			t.Fatalf("LibOverride MoreArgOpts = %#v, want %#v", libOverride.MoreArgOpts, wantOverrideMoreOpts)
		}
		wantOverrideOpts := []LeanOption{
			{Name: "weak.linter.bar", Value: false},
			{Name: "autoImplicit", Value: true},
		}
		if !reflect.DeepEqual(libOverride.LeanOpts, wantOverrideOpts) {
			t.Fatalf("LibOverride LeanOpts = %#v, want %#v", libOverride.LeanOpts, wantOverrideOpts)
		}
		demoExe := cfg.Libs[2]
		if demoExe.Name != "DemoExe" || !demoExe.IsExe {
			t.Fatalf("Libs[2] identity = (%q, isExe=%v), want (DemoExe, true)", demoExe.Name, demoExe.IsExe)
		}
		if wantDir := filepath.Join(liveProj, "pkgsrc", "exe"); demoExe.SrcDir != wantDir {
			t.Fatalf("DemoExe srcDir = %q, want %q", demoExe.SrcDir, wantDir)
		}
		if !reflect.DeepEqual(demoExe.Roots, []string{"ExeMain"}) {
			t.Fatalf("DemoExe Roots = %#v, want [ExeMain]", demoExe.Roots)
		}
		wantExeWeakOpts := []LeanOption{{Name: "weak.linter.exe", Value: true}}
		if !reflect.DeepEqual(demoExe.WeakArgOpts, wantExeWeakOpts) {
			t.Fatalf("DemoExe WeakArgOpts = %#v, want %#v", demoExe.WeakArgOpts, wantExeWeakOpts)
		}
		if _, statErr := os.Stat(filepath.Join(liveProj, ".lake")); !os.IsNotExist(statErr) {
			t.Fatalf("lakefile eval must not create .lake in project root, statErr=%v", statErr)
		}
		cfgSecond, err := Load(context.Background(), tc, liveProj, liveLake, "lean", LoadOptions{
			EvalHooks: hooks,
		})
		if err != nil {
			t.Fatalf("second live eval Load failed: %v", err)
		}
		if acquired != 2 || !reflect.DeepEqual(cfgSecond, cfg) {
			t.Fatalf("unexpected second live eval result: acquired=%d got=%+v want=%+v", acquired, cfgSecond, cfg)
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

func TestDeclarativeGlobParsing(t *testing.T) {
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
	declCfg, err := parseDeclarativeLean(t.TempDir(), []byte(src))
	if err != nil {
		t.Fatalf("parseDeclarativeLean: %v", err)
	}
	byLib := make(map[string][]string, len(declCfg.Libs))
	for _, lib := range declCfg.Libs {
		byLib[lib.Name] = lib.Globs
	}
	want := map[string][]string{
		"SubOnly": {"SubOnly.+", "SubOnlyAlt.+", "SubMacro.+"},
		"AndSub":  {"AndSub.*", "AndSubAlt.*", "AndMacro.*"},
		"Literal": {"Single", "SingleAlt"},
	}
	for name, wantGlobs := range want {
		if !reflect.DeepEqual(byLib[name], wantGlobs) {
			t.Fatalf("lib %s globs = %#v, want %#v", name, byLib[name], wantGlobs)
		}
	}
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
				TrackProcess: func(int, int, string) func() error {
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
		if len(cfg.Libs) != 1 || !reflect.DeepEqual(cfg.Libs[0].Globs, []string{"Foo.+"}) {
			t.Fatalf("Libs = %#v", cfg.Libs)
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

func TestDelimBalanceEquivalenceAndBadConditions(t *testing.T) {
	refBalanced := func(s string) bool {
		depth, inStr := 0, false
		for i := 0; i < len(s); i++ {
			c := s[i]
			if inStr {
				if c == '\\' {
					if i+1 >= len(s) {
						return false
					}
					i++
					continue
				}
				if c == '"' {
					inStr = false
				}
				continue
			}
			if c == 0xE2 && i+2 < len(s) && s[i+1] == 0x9F {
				if s[i+2] == 0xA8 {
					depth++
					i += 2
					continue
				}
				if s[i+2] == 0xA9 {
					if depth == 0 {
						return false
					}
					depth--
					i += 2
					continue
				}
			}
			switch c {
			case '"':
				inStr = true
			case '(', '[', '{':
				depth++
			case ')', ']', '}':
				if depth == 0 {
					return false
				}
				depth--
			}
		}
		return depth == 0 && !inStr
	}

	lineCases := [][]string{
		{`"hello \"[({"`, `still in string \\`, `end \"\\"`},
		{`"line gap \`, `"closed on next line`},
		{`"double backslash \\`, `"closes string`},
		{`#[`, `  ⟨` + "`a" + `, "([{"⟩,`, ``, `  { name := ` + "`b" + `, value := "x\\"}`, `]`},
		{`lean_lib «foo[bar]»`},
		{`lean_lib «foo[bar»`},
		{`)[`},
		{`⟩⟨`},
		{`"trailing esc \`},
		{`⟨` + "`a" + `, true`},
	}
	for ci, lines := range lineCases {
		var d delimBalance
		for k, line := range lines {
			d.feedLine(line)
			joined := strings.Join(lines[:k+1], "\n")
			want := refBalanced(joined)
			if got := d.balanced(); got != want {
				t.Fatalf("case %d prefix %d (%q): delimBalance=%v, want %v", ci, k, joined, got, want)
			}
			if got := balancedDelims(joined); got != want {
				t.Fatalf("case %d prefix %d (%q): balancedDelims=%v, want %v", ci, k, joined, got, want)
			}
		}
	}

	proj := t.TempDir()
	goodSrc := "" +
		"import Lake\nopen Lake DSL\n" +
		"-- line comment with unmatched [ ( { ⟨ \"\n" +
		"/- outer [ ( /- nested { ⟨ \" -/ still comment ] -/\n" +
		"package «pkg[1]» where\n" +
		"  description := \"a \\\"[({\\\" \\\\\n" +
		"  gap \\\n" +
		"  end ]})\"\n" +
		"  leanOptions := #[\n" +
		"⟨`autoImplicit, false⟩, -- trailing [(\n" +
		"\n" +
		"    { name := `pp.tag, value := \"val \\\"[x]\\\" \\\\\" }\n" +
		"  ]\n" +
		"@[\n" +
		"  default_target\n" +
		"]\n" +
		"lean_lib «Lib[0]» where\n" +
		"  roots := #[`«Lib[0]»]\n" +
		"  leanOptions := #[⟨`autoImplicit, true⟩]\n"
	cfg, err := parseDeclarativeLean(proj, []byte(goodSrc))
	if err != nil {
		t.Fatalf("parseDeclarativeLean(good bad-conditions): %v", err)
	}
	if cfg.PkgName != "pkg[1]" || len(cfg.Libs) != 1 || cfg.Libs[0].Name != "Lib[0]" {
		t.Fatalf("unexpected parsed config: pkg=%q libs=%+v", cfg.PkgName, cfg.Libs)
	}
	if !reflect.DeepEqual(cfg.DefaultTargets, []string{"Lib[0]"}) {
		t.Fatalf("DefaultTargets = %v, want [Lib[0]]", cfg.DefaultTargets)
	}
	wantPkgOpts := []LeanOption{
		{Name: "autoImplicit", Value: false},
		{Name: "pp.tag", Value: `val "[x]" \`},
	}
	if !reflect.DeepEqual(cfg.SemanticOpts, wantPkgOpts) {
		t.Fatalf("pkg SemanticOpts = %#v, want %#v", cfg.SemanticOpts, wantPkgOpts)
	}
	wantLibOpts := []LeanOption{{Name: "autoImplicit", Value: true}}
	if !reflect.DeepEqual(cfg.Libs[0].LeanOpts, wantLibOpts) {
		t.Fatalf("lib LeanOpts = %#v, want %#v", cfg.Libs[0].LeanOpts, wantLibOpts)
	}

	badSrcs := []string{
		"import Lake\nopen Lake DSL\npackage p where\n  leanOptions := #[\n    ⟨`a, true⟩\n",
		"import Lake\nopen Lake DSL\npackage p where\n  description := \"unclosed\n",
		"import Lake\nopen Lake DSL\npackage p\nlean_lib «bad[lib»\n",
		"import Lake\nopen Lake DSL\npackage p where\n  leanOptions := #[⟨`a, true⟩]]\n",
	}
	for i, src := range badSrcs {
		if _, err := parseDeclarativeLean(proj, []byte(src)); !errors.Is(err, ErrEvalRequired) {
			t.Fatalf("badSrcs[%d]: got err=%v, want ErrEvalRequired", i, err)
		}
	}
}

func TestDeclarativeBOMCRLFAndOptionConstructors(t *testing.T) {
	proj := t.TempDir()
	src := "\xEF\xBB\xBFimport Lake\r\nopen Lake DSL\r\npackage bompkg where\r\n" +
		"  leanOptions := #[\r\n" +
		"    \u27e8`autoImplicit, .ofBool (false)\u27e9,\r\n" +
		"    \u27e8`maxHeartbeats, LeanOptionValue.ofNat (400000)\u27e9,\r\n" +
		"    \u27e8\"quoted,name\", .ofString \"ok\"\u27e9\r\n" +
		"  ]\r\n" +
		"lean_lib BomLib\r\n"
	cfg, err := parseDeclarativeLean(proj, []byte(src))
	if err != nil {
		t.Fatalf("parseDeclarativeLean(BOM+CRLF): %v", err)
	}
	want := []LeanOption{
		{Name: "autoImplicit", Value: false},
		{Name: "maxHeartbeats", Value: int64(400000)},
		{Name: "quoted,name", Value: "ok"},
	}
	if !reflect.DeepEqual(cfg.PkgLeanOpts, want) {
		t.Fatalf("PkgLeanOpts = %#v, want %#v", cfg.PkgLeanOpts, want)
	}

	for _, badExpr := range []string{
		`.ofBool "true"`,
		`.ofNat true`,
		`.ofString 42`,
		`.ofInt 5`,
	} {
		bad := "import Lake\nopen Lake DSL\npackage p where\n  leanOptions := #[\u27e8`opt, " + badExpr + "\u27e9]\n"
		if _, err := parseDeclarativeLean(proj, []byte(bad)); !errors.Is(err, ErrEvalRequired) {
			t.Fatalf("mismatched constructor %s: got err=%v, want ErrEvalRequired", badExpr, err)
		}
	}
}
