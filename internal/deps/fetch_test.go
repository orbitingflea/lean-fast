package deps

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"strconv"
	"strings"
	"testing"
	"time"
	"unicode/utf8"

	"github.com/orbitingflea/lean-fast/abstract"
)

type recordedCall struct {
	bin     string
	args    []string
	workDir string
	env     []string
}

func envVal(env []string, key string) (string, bool) {
	return lookupEnv(env, key)
}

func TestFetchDepsSignatureMatchesAbstract(t *testing.T) {
	var fn abstract.FetchDepsFn = func(ctx context.Context, cfg abstract.Config, req abstract.FetchDepsRequest) abstract.FetchDepsResult {
		return FetchDeps(ctx, cfg, req)
	}
	if fn == nil {
		t.Fatal("nil FetchDepsFn")
	}
}

func TestFetchDepsLiveFlowEnvAndMaterialization(t *testing.T) {
	root := t.TempDir()
	depCache := filepath.Join(t.TempDir(), "custom-cache")

	// Root lakefile.lean uses declarative DSL handled by lakefile.LoadDeclarative.
	writeFile(t, filepath.Join(root, "lakefile.lean"), ""+
		"import Lake\nopen Lake DSL\npackage myproj\n"+
		"lean_lib MyProj\n")
	writeFile(t, filepath.Join(root, "MyProj.lean"), ""+
		"-- comment referencing import Fake.Mod\n"+
		"import MyProj.Helper\n"+
		"import Mid.Bridge\n"+
		"import Batteries.Util\n"+
		"def s := \"import String.Fake\"\n")
	writeFile(t, filepath.Join(root, "MyProj", "Helper.lean"), ""+
		"/- nested /- import Mathlib.Commented -/ -/\n"+
		"import Mathlib.Data.Nat.Basic\n"+
		"import Init.Core\n")

	writeManifest(t, root, map[string]any{
		"name": "myproj",
		"packages": []map[string]any{
			{"name": "mathlib", "type": "git", "rev": "111111"},
			{"name": "batteries", "type": "git", "rev": "222222"},
			{"name": "mid", "type": "git", "rev": "333333"},
			{"name": "unused", "type": "git", "rev": "444444"},
		},
	})

	// Materialize packages only when fake runner handles `lake script list`.
	var calls []recordedCall
	runner := func(_ context.Context, bin string, args []string, workDir string, env []string) ([]byte, []byte, error) {
		calls = append(calls, recordedCall{bin, append([]string(nil), args...), workDir, append([]string(nil), env...)})
		if len(args) == 2 && args[0] == "script" && args[1] == "list" {
			mDir := filepath.Join(root, ".lake", "packages", "mathlib")
			writeFile(t, filepath.Join(mDir, "lakefile.toml"), ""+
				"name = \"mathlib\"\n"+
				"[[require]]\nname = \"batteries\"\n"+
				"[[lean_lib]]\nname = \"Mathlib\"\n"+
				"[[lean_exe]]\nname = \"cache\"\nroot = \"Cache.Main\"\n")
			writeFile(t, filepath.Join(mDir, "Mathlib", "Data", "Nat", "Basic.lean"), "import Mathlib.Internal.Deep\n")
			writeFile(t, filepath.Join(mDir, "Mathlib", "Logic", "Basic.lean"), "def l := 1\n")

			bDir := filepath.Join(root, ".lake", "packages", "batteries")
			writeFile(t, filepath.Join(bDir, "lakefile.toml"), "name = \"batteries\"\n[[lean_lib]]\nname = \"Batteries\"\n")
			writeFile(t, filepath.Join(bDir, "Batteries", "Util.lean"), "def u := 1\n")

			midDir := filepath.Join(root, ".lake", "packages", "mid")
			writeFile(t, filepath.Join(midDir, "lakefile.toml"), ""+
				"name = \"mid\"\n[[require]]\nname = \"mathlib\"\n[[lean_lib]]\nname = \"Mid\"\n")
			writeFile(t, filepath.Join(midDir, "Mid", "Bridge.lean"), "import Mathlib.Logic.Basic\n")

			unusedDir := filepath.Join(root, ".lake", "packages", "unused")
			writeFile(t, filepath.Join(unusedDir, "lakefile.toml"), "name = \"unused\"\n")
		}
		return nil, nil, nil
	}

	// Provide noisy host env verifying LAKE_CACHE_DIR is always emptied.
	baseEnv := []string{
		"PATH=/usr/bin",
		"LAKE_CACHE_DIR=/bad/lake/cache",
		"MATHLIB_CACHE_DIR=/old/mathlib/cache",
		"GIT_TERMINAL_PROMPT=1",
		"KEEP_ME=ok",
	}
	res := FetchDeps(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(root), DepCacheDir: abstract.DirPath(depCache)},
		abstract.FetchDepsRequest{},
		WithRunner(runner),
		WithEnv(baseEnv),
	)
	if res.Failure != nil {
		t.Fatalf("FetchDeps failed: %+v", res.Failure)
	}
	wantRoots := []abstract.ModuleName{
		"Batteries.Util",
		"Mathlib.Data.Nat.Basic",
		"Mathlib.Logic.Basic",
	}
	if !reflect.DeepEqual(res.DependencyRoots, wantRoots) {
		t.Fatalf("DependencyRoots = %v, want %v", res.DependencyRoots, wantRoots)
	}
	wantUncached := []string{"mid"}
	if !reflect.DeepEqual(res.UncachedPackages, wantUncached) {
		t.Fatalf("UncachedPackages = %v, want %v", res.UncachedPackages, wantUncached)
	}
	if res.ReclaimedMiB != 0 {
		t.Fatalf("ReclaimedMiB = %d, want 0", res.ReclaimedMiB)
	}
	if len(calls) != 2 {
		t.Fatalf("runner calls = %d, want 2: %+v", len(calls), calls)
	}
	if !reflect.DeepEqual(calls[0].args, []string{"script", "list"}) {
		t.Fatalf("call[0].args = %v, want [script list]", calls[0].args)
	}
	wantCacheArgs := []string{"exe", "cache", "get", "Batteries.Util", "Mathlib.Data.Nat.Basic", "Mathlib.Logic.Basic"}
	if !reflect.DeepEqual(calls[1].args, wantCacheArgs) {
		t.Fatalf("call[1].args = %v, want %v", calls[1].args, wantCacheArgs)
	}
	for i, c := range calls {
		if v, ok := envVal(c.env, "LAKE_CACHE_DIR"); !ok || v != "" {
			t.Fatalf("call[%d] LAKE_CACHE_DIR = (%q, %v), want empty string", i, v, ok)
		}
		if v, ok := envVal(c.env, "GIT_TERMINAL_PROMPT"); !ok || v != "0" {
			t.Fatalf("call[%d] GIT_TERMINAL_PROMPT = (%q, %v), want 0", i, v, ok)
		}
		if v, ok := envVal(c.env, "MATHLIB_CACHE_DIR"); !ok || v != depCache {
			t.Fatalf("call[%d] MATHLIB_CACHE_DIR = (%q, %v), want %q", i, v, ok, depCache)
		}
		if v, ok := envVal(c.env, "KEEP_ME"); !ok || v != "ok" {
			t.Fatalf("call[%d] dropped unrelated env KEEP_ME", i)
		}
	}
}

func TestFetchDepsDryRunZeroSubprocessAndMissingDep(t *testing.T) {
	root := t.TempDir()
	called := false
	forbidRunner := func(context.Context, string, []string, string, []string) ([]byte, []byte, error) {
		called = true
		return nil, nil, errors.New("runner must never execute on DryRun")
	}

	// Missing lake-manifest.json -> ErrMissingDep.
	res := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true}, WithRunner(forbidRunner))
	if res.Failure == nil || res.Failure.Kind != abstract.ErrMissingDep || res.Failure.Retryable {
		t.Fatalf("missing manifest = %+v, want ErrMissingDep non-retryable", res.Failure)
	}
	if called {
		t.Fatal("runner invoked on DryRun with missing manifest")
	}

	// Manifest exists, package absent from disk -> ErrMissingDep, untouched disk.
	writeManifest(t, root, map[string]any{
		"name":     "p",
		"packages": []map[string]any{{"name": "mathlib", "type": "git", "rev": "abc"}},
	})
	writeFile(t, filepath.Join(root, "Main.lean"), "import Mathlib.Basic\n")
	res = FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true}, WithRunner(forbidRunner))
	if res.Failure == nil || res.Failure.Kind != abstract.ErrMissingDep || res.Failure.Retryable {
		t.Fatalf("missing pkg dir = %+v, want ErrMissingDep non-retryable", res.Failure)
	}
	if _, err := os.Stat(filepath.Join(root, ".lake")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("DryRun must not create .lake dir, err=%v", err)
	}

	// Dynamic lakefile.lean (`meta if` / `script`) triggers lakefile.ErrEvalRequired
	// fallback without spawning any subprocess.
	mDir := filepath.Join(root, ".lake", "packages", "mathlib")
	writeFile(t, filepath.Join(mDir, "lakefile.lean"), "import Lake\nscript noop := return 0\n")
	writeFile(t, filepath.Join(mDir, "Mathlib", "Basic.lean"), "def x := 1\n")
	res = FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true}, WithRunner(forbidRunner))
	if res.Failure != nil {
		t.Fatalf("DryRun with dynamic mathlib lakefile failed: %+v", res.Failure)
	}
	if !reflect.DeepEqual(res.DependencyRoots, []abstract.ModuleName{"Mathlib.Basic"}) {
		t.Fatalf("DependencyRoots = %v, want [Mathlib.Basic]", res.DependencyRoots)
	}
	if called {
		t.Fatal("runner must NEVER be called during DryRun")
	}
}

func TestFetchDepsInputValidationAndSymlinkEscapes(t *testing.T) {
	root := t.TempDir()
	outside := t.TempDir()
	outsideLean := filepath.Join(outside, "Secret.lean")
	writeFile(t, outsideLean, "import Mathlib.Evil\n")
	writeFile(t, filepath.Join(root, "Good.lean"), "def ok := 1\n")
	writeFile(t, filepath.Join(root, "Readme.txt"), "not lean\n")
	writeManifest(t, root, map[string]any{"name": "proj", "packages": []any{}})
	regDepCache := filepath.Join(t.TempDir(), "not-a-dir")
	writeFile(t, regDepCache, "x")
	symEscape := filepath.Join(root, "Escape.lean")
	_ = os.Symlink(outsideLean, symEscape)
	brokenSym := filepath.Join(root, "Broken.lean")
	_ = os.Symlink(filepath.Join(root, "nope.lean"), brokenSym)
	subDir := filepath.Join(root, "sub")
	_ = os.MkdirAll(subDir, 0o755)

	cases := []struct {
		name string
		cfg  abstract.Config
		req  abstract.FetchDepsRequest
		want abstract.ErrorKind
	}{
		{"empty project dir", abstract.Config{}, abstract.FetchDepsRequest{DryRun: true}, abstract.ErrInvalidInput},
		{"missing project dir", abstract.Config{ProjectDir: abstract.DirPath(filepath.Join(outside, "absent"))}, abstract.FetchDepsRequest{DryRun: true}, abstract.ErrInvalidInput},
		{"file project dir", abstract.Config{ProjectDir: abstract.DirPath(regDepCache)}, abstract.FetchDepsRequest{DryRun: true}, abstract.ErrInvalidInput},
		{"nul project dir", abstract.Config{ProjectDir: abstract.DirPath(root + "\x00")}, abstract.FetchDepsRequest{DryRun: true}, abstract.ErrInvalidInput},
		{"nul dep cache dir", abstract.Config{ProjectDir: abstract.DirPath(root), DepCacheDir: "a\x00b"}, abstract.FetchDepsRequest{DryRun: true}, abstract.ErrInvalidInput},
		{"file dep cache dir", abstract.Config{ProjectDir: abstract.DirPath(root), DepCacheDir: abstract.DirPath(regDepCache)}, abstract.FetchDepsRequest{DryRun: true}, abstract.ErrInvalidInput},
		{"empty target", abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{"  "}}, abstract.ErrInvalidInput},
		{"nul target", abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{"Good\x00.lean"}}, abstract.ErrInvalidInput},
		{"missing target", abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{"Missing.lean"}}, abstract.ErrInvalidInput},
		{"non-lean target", abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{"Readme.txt"}}, abstract.ErrInvalidInput},
		{"dir target", abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{"sub"}}, abstract.ErrInvalidInput},
		{"traversal target", abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{"../outside.lean"}}, abstract.ErrInvalidInput},
		{"abs outside target", abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{abstract.FilePath(outsideLean)}}, abstract.ErrInvalidInput},
		{"broken symlink target", abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{"Broken.lean"}}, abstract.ErrInvalidInput},
		{"symlink escape target", abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{"Escape.lean"}}, abstract.ErrInvalidInput},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if tc.name == "symlink escape target" && runtime.GOOS == "windows" {
				t.Skip("symlinks restricted")
			}
			r := FetchDeps(context.Background(), tc.cfg, tc.req)
			if r.Failure == nil || r.Failure.Kind != tc.want {
				t.Fatalf("got Failure=%+v, want Kind=%q", r.Failure, tc.want)
			}
		})
	}

	// Bad manifest entries rejected cleanly.
	badRoot := t.TempDir()
	writeFile(t, filepath.Join(badRoot, "lake-manifest.json"), "{bad json")
	if r := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(badRoot)}, abstract.FetchDepsRequest{DryRun: true}); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("corrupt manifest = %+v, want ErrInvalidInput", r.Failure)
	}
	writeManifest(t, badRoot, map[string]any{"packages": []map[string]any{{"name": "../evil", "type": "git"}}})
	if r := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(badRoot)}, abstract.FetchDepsRequest{DryRun: true}); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("bad pkg name = %+v, want ErrInvalidInput", r.Failure)
	}
	writeManifest(t, badRoot, map[string]any{"packages": []map[string]any{{"name": "ok", "type": "git", "subDir": "../../etc"}}})
	if r := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(badRoot)}, abstract.FetchDepsRequest{DryRun: true}); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("bad subDir = %+v, want ErrInvalidInput", r.Failure)
	}
}

func TestFetchDepsManifestSubDirPathConfigAndClosures(t *testing.T) {
	root := t.TempDir()
	sibling := t.TempDir()
	relSib, err := filepath.Rel(root, sibling)
	if err != nil {
		t.Fatalf("rel: %v", err)
	}

	writeFile(t, filepath.Join(root, "lakefile.toml"), ""+
		"name = \"app\"\n"+
		"[[lean_lib]]\nname = \"App\"\nglobs = [\"App.*\"]\n"+
		"[[lean_exe]]\nname = \"cli\"\nroot = \"Cli\"\n")
	writeFile(t, filepath.Join(root, "App.lean"), "import App.A\n")
	writeFile(t, filepath.Join(root, "App", "A.lean"), "import App.B\nimport Mono.M\n")
	writeFile(t, filepath.Join(root, "App", "B.lean"), "import App.A\nimport Sib.Helper\n") // cycle!
	writeFile(t, filepath.Join(root, "Cli.lean"), "import Upstream.Mod\n")
	writeFile(t, filepath.Join(root, "Scratch.lean"), "import CustomCache.ShouldIgnore\n") // not in globs!

	// Monorepo package with `subDir` and custom `.toml` `configFile`.
	monoSub := filepath.Join(root, ".lake", "packages", "mono", "pkgs", "sub")
	writeFile(t, filepath.Join(monoSub, "custom.toml"), "name = \"mono\"\n[[lean_lib]]\nname = \"Mono\"\n")
	writeFile(t, filepath.Join(monoSub, "Mono", "M.lean"), "import CustomCache.Entry\n")

	// Sibling uncopied local path package (imports a sparse module only declared by lib root).
	writeFile(t, filepath.Join(sibling, "lakefile.toml"), "name = \"sib\"\n[[lean_lib]]\nname = \"Sib\"\n")
	writeFile(t, filepath.Join(sibling, "Sib", "Helper.lean"), "import Sparse.Mod\n")

	// Non-mathlib package declaring `lean_exe cache` + sub-manifest closure marking `upstream` and `sparse`.
	ccDir := filepath.Join(root, ".lake", "packages", "cc")
	writeFile(t, filepath.Join(ccDir, "lakefile.toml"), ""+
		"name = \"cc\"\n[[lean_lib]]\nname = \"CustomCache\"\n"+
		"[[lean_exe]]\nname = \"cache\"\nroot = \"CacheTool\"\n")
	writeManifest(t, ccDir, map[string]any{
		"packages": []map[string]any{{"name": "upstream"}, {"name": "sparse"}},
	})
	writeFile(t, filepath.Join(ccDir, "CustomCache", "Entry.lean"), "def e := 1\n")

	upDir := filepath.Join(root, ".lake", "packages", "upstream")
	writeFile(t, filepath.Join(upDir, "lakefile.toml"), "name = \"upstream\"\n[[lean_lib]]\nname = \"Upstream\"\n")
	writeFile(t, filepath.Join(upDir, "Upstream", "Mod.lean"), "def u := 1\n")

	spDir := filepath.Join(root, ".lake", "packages", "sparse")
	writeFile(t, filepath.Join(spDir, "lakefile.toml"), "name = \"sparse\"\n[[lean_lib]]\nname = \"Sparse\"\n")
	// Intentionally omit `Sparse/Mod.lean` to verify lib root fallback.

	writeManifest(t, root, map[string]any{
		"name": "app",
		"packages": []map[string]any{
			{"name": "mono", "type": "git", "subDir": "pkgs/sub", "configFile": "custom.toml"},
			{"name": "sib", "type": "path", "dir": filepath.ToSlash(relSib), "copy": false},
			{"name": "cc", "type": "git"},
			{"name": "upstream", "type": "git"},
			{"name": "sparse", "type": "git"},
		},
	})

	res := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true})
	if res.Failure != nil {
		t.Fatalf("FetchDeps DryRun failed: %+v", res.Failure)
	}
	wantRoots := []abstract.ModuleName{"CustomCache.Entry", "Sparse.Mod", "Upstream.Mod"}
	if !reflect.DeepEqual(res.DependencyRoots, wantRoots) {
		t.Fatalf("DependencyRoots = %v, want %v", res.DependencyRoots, wantRoots)
	}
	wantUncached := []string{"mono", "sib"}
	if !reflect.DeepEqual(res.UncachedPackages, wantUncached) {
		t.Fatalf("UncachedPackages = %v, want %v", res.UncachedPackages, wantUncached)
	}

	// Explicit duplicate target filters strictly to `Cli.lean`.
	only := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{
		DryRun:  true,
		Targets: []abstract.FilePath{"Cli.lean", "./Cli.lean"},
	})
	if only.Failure != nil {
		t.Fatalf("explicit target failed: %+v", only.Failure)
	}
	if !reflect.DeepEqual(only.DependencyRoots, []abstract.ModuleName{"Upstream.Mod"}) || len(only.UncachedPackages) != 0 {
		t.Fatalf("explicit got roots=%v uncached=%v", only.DependencyRoots, only.UncachedPackages)
	}
}

func TestFetchDepsErrorClassificationAndSkipOnEmpty(t *testing.T) {
	root := t.TempDir()
	writeManifest(t, root, map[string]any{"name": "solo", "packages": []any{}})
	writeFile(t, filepath.Join(root, "Solo.lean"), "def x := 1\n")

	called := 0
	countRunner := func(context.Context, string, []string, string, []string) ([]byte, []byte, error) {
		called++
		return nil, nil, nil
	}
	// Empty manifest runs NO `lake` command even when DryRun == false.
	r := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{}, WithRunner(countRunner))
	if r.Failure != nil || called != 0 {
		t.Fatalf("empty manifest: failure=%+v called=%d", r.Failure, called)
	}

	// Add mathlib manifest entry and drop-candidate file; verify `cache get` failures do NOT prune!
	mDir := filepath.Join(root, ".lake", "packages", "mathlib")
	writeFile(t, filepath.Join(mDir, "lakefile.toml"), "name = \"mathlib\"\n[[lean_lib]]\nname = \"Mathlib\"\n")
	writeFile(t, filepath.Join(mDir, "Mathlib", "Foo.lean"), "def f := 1\n")
	dropC := filepath.Join(mDir, ".lake", "build", "c", "Mathlib", "Foo.c")
	writeFile(t, dropC, "keep-when-cache-get-fails")
	writeFile(t, filepath.Join(root, "Solo.lean"), "import Mathlib.Foo\n")
	writeManifest(t, root, map[string]any{
		"name":     "solo",
		"packages": []map[string]any{{"name": "mathlib", "type": "git"}},
	})

	for _, stderr := range []string{
		"error: unknown executable `cache`",
		"error: unknown executable 'cache'",
		`error: unknown executable "cache"`,
		"error: unknown executable cache\n",
	} {
		errRunner := func(_ context.Context, _ string, args []string, _ string, _ []string) ([]byte, []byte, error) {
			if args[0] == "exe" {
				return nil, []byte(stderr), errors.New("exit status 1")
			}
			return nil, nil, nil
		}
		res := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DropNonProofFiles: true}, WithRunner(errRunner))
		if res.Failure == nil || res.Failure.Kind != abstract.ErrMissingDep || res.Failure.Retryable {
			t.Fatalf("stderr %q -> failure=%+v, want ErrMissingDep non-retryable", stderr, res.Failure)
		}
		mustExist(t, dropC)
	}

	// `unknown executable cache_helper` must NOT match `cache`!
	otherRunner := func(_ context.Context, _ string, args []string, _ string, _ []string) ([]byte, []byte, error) {
		if args[0] == "exe" {
			return nil, []byte("error: unknown executable cache_helper"), errors.New("exit status 1")
		}
		return nil, nil, nil
	}
	res := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DropNonProofFiles: true}, WithRunner(otherRunner))
	if res.Failure == nil || res.Failure.Kind != abstract.ErrOther || !res.Failure.Retryable {
		t.Fatalf("cache_helper = %+v, want ErrOther retryable", res.Failure)
	}
	mustExist(t, dropC)

	// Exec missing binary error -> ErrMissingDep.
	notFoundRunner := func(context.Context, string, []string, string, []string) ([]byte, []byte, error) {
		return nil, nil, exec.ErrNotFound
	}
	res = FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{}, WithRunner(notFoundRunner))
	if res.Failure == nil || res.Failure.Kind != abstract.ErrMissingDep {
		t.Fatalf("exec.ErrNotFound = %+v, want ErrMissingDep", res.Failure)
	}

	// Canceled and deadline-exceeded contexts.
	cCtx, cCancel := context.WithCancel(context.Background())
	cCancel()
	if res := FetchDeps(cCtx, abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true}); res.Failure == nil || res.Failure.Kind != abstract.ErrCanceled || res.Failure.Retryable {
		t.Fatalf("canceled = %+v, want ErrCanceled non-retryable", res.Failure)
	}
	dCtx, dCancel := context.WithDeadline(context.Background(), time.Now().Add(-time.Second))
	defer dCancel()
	if res := FetchDeps(dCtx, abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true}); res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut || !res.Failure.Retryable {
		t.Fatalf("deadline = %+v, want ErrTimedOut retryable", res.Failure)
	}
}

func TestTailBufUTF8Truncation(t *testing.T) {
	b := &tailBuf{cap: 10}
	// 3-byte UTF-8 sequence repeated inside pure ASCII escapes (\u2603 = snowman).
	chunk := bytes.Repeat([]byte("\u2603"), 6) // 18 bytes
	if _, err := b.Write(chunk); err != nil {
		t.Fatalf("write: %v", err)
	}
	got := b.bytes()
	if len(got) > 10 || len(got) == 0 || !utf8.Valid(got) {
		t.Fatalf("tailBuf truncated invalid UTF-8: len=%d valid=%v", len(got), utf8.Valid(got))
	}
	long := bytes.Repeat([]byte("\u2603"), 300)
	snip := tailUTF8(long)
	if !strings.HasPrefix(snip, "...") || !utf8.ValidString(snip) {
		t.Fatalf("tailUTF8 invalid: %q", snip)
	}
}

func TestResolveLakeBinToolchainAndPath(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX executable bit check")
	}
	proj := t.TempDir()
	writeFile(t, filepath.Join(proj, "lean-toolchain"), "leanprover/lean4:v4.36.0-rc2\n")
	elanHome := t.TempDir()
	tcLake := filepath.Join(elanHome, "toolchains", "leanprover--lean4---v4.36.0-rc2", "bin", "lake")
	writeFile(t, tcLake, "#!/bin/sh\nexit 0\n")
	if err := os.Chmod(tcLake, 0o755); err != nil {
		t.Fatalf("chmod: %v", err)
	}
	pathDir := t.TempDir()
	pathLake := filepath.Join(pathDir, "lake")
	writeFile(t, pathLake, "#!/bin/sh\nexit 0\n")
	_ = os.Chmod(pathLake, 0o755)

	got, err := resolveLakeBin(proj, "", []string{"ELAN_HOME=" + elanHome, "PATH=" + pathDir})
	if err != nil || got != tcLake {
		t.Fatalf("resolveLakeBin toolchain = (%q, %v), want %q", got, err, tcLake)
	}
	// Fallback to PATH when no ELAN_HOME toolchain exists.
	got, err = resolveLakeBin(proj, "", []string{"ELAN_HOME=" + t.TempDir(), "PATH=" + pathDir})
	if err != nil || got != pathLake {
		t.Fatalf("resolveLakeBin PATH = (%q, %v), want %q", got, err, pathLake)
	}
	// Empty PATH fails with missing_dependency.
	if _, err := resolveLakeBin(proj, "", []string{"ELAN_HOME=" + t.TempDir(), "PATH="}); err == nil {
		t.Fatal("expected error with empty PATH and missing toolchain")
	}
	// Explicit path must be executable.
	nonExec := filepath.Join(t.TempDir(), "noexec")
	writeFile(t, nonExec, "#!/bin/sh\n")
	if _, err := resolveLakeBin(proj, nonExec, nil); err == nil {
		t.Fatal("expected error for non-executable explicit lake binary")
	}
}

func TestFetchDepsUnixProcessGroupCancel(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX process-group kill test")
	}
	root := t.TempDir()
	writeManifest(t, root, map[string]any{
		"name":     "pg",
		"packages": []map[string]any{{"name": "mathlib", "type": "git"}},
	})
	pidFile := filepath.Join(t.TempDir(), "child.pid")
	fakeLake := filepath.Join(t.TempDir(), "fake-lake")
	script := fmt.Sprintf("#!/bin/sh\nsleep 30 &\necho $! > %q\nwait\n", pidFile)
	writeFile(t, fakeLake, script)
	if err := os.Chmod(fakeLake, 0o755); err != nil {
		t.Fatalf("chmod: %v", err)
	}

	ctx, cancel := context.WithCancel(context.Background())
	go func() {
		deadline := time.Now().Add(3 * time.Second)
		for time.Now().Before(deadline) {
			if data, err := os.ReadFile(pidFile); err == nil && len(bytes.TrimSpace(data)) > 0 {
				cancel()
				return
			}
			time.Sleep(15 * time.Millisecond)
		}
		cancel()
	}()

	res := FetchDeps(ctx, abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{}, WithLakeBin(fakeLake))
	if res.Failure == nil || res.Failure.Kind != abstract.ErrCanceled {
		t.Fatalf("expected ErrCanceled, got %+v", res.Failure)
	}
	data, err := os.ReadFile(pidFile)
	if err != nil {
		t.Fatalf("read child pid: %v", err)
	}
	pid, err := strconv.Atoi(strings.TrimSpace(string(data)))
	if err != nil || pid <= 0 {
		t.Fatalf("bad child pid %q: %v", string(data), err)
	}
	// Wait briefly for the kernel to tear down the killed background process.
	alive := true
	for i := 0; i < 40; i++ {
		p, err := os.FindProcess(pid)
		if err == nil {
			if exec.Command("kill", "-0", strconv.Itoa(p.Pid)).Run() != nil {
				alive = false
				break
			}
		}
		time.Sleep(25 * time.Millisecond)
	}
	if alive {
		_ = exec.Command("kill", "-9", strconv.Itoa(pid)).Run()
		t.Fatalf("background child process %d survived process-group cancel", pid)
	}
}

func TestScanModuleImportsVariants(t *testing.T) {
	src := "\xef\xbb\xbfmodule\n" +
		"-- import Fake.LineComment\n" +
		"/- outer /- import Fake.Nested -/ still comment -/\n" +
		"public import A.B\n" +
		"public meta import C\n" +
		"meta import all D.E\n" +
		"import Foo.\u00abbar baz\u00bb.Qux\n" +
		"private import E.Priv\n" +
		"private -- gap comment\n" +
		"  meta import all F.PrivMeta\n" +
		"import A.B\n" + // duplicate
		"/-! doc comment terminates header: import Fake.Doc -/\n" +
		"private import Fake.AfterDoc\n" +
		"def s := \"import Fake.String\"\n"
	got, err := scanModuleImports([]byte(src))
	if err != nil {
		t.Fatalf("scanModuleImports: %v", err)
	}
	want := []string{"A.B", "C", "D.E", "Foo.\u00abbar baz\u00bb.Qux", "E.Priv", "F.PrivMeta"}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("got = %v, want %v", got, want)
	}

	// `private def` stops header without failing.
	body := "module\nimport Foo\nprivate def x := 1\n"
	got, err = scanModuleImports([]byte(body))
	if err != nil || !reflect.DeepEqual(got, []string{"Foo"}) {
		t.Fatalf("private def: got (%v, %v)", got, err)
	}

	// Unterminated block comment returns error.
	if _, err := scanModuleImports([]byte("import Foo\n/- unclosed")); err == nil {
		t.Fatal("expected error for unterminated block comment")
	}
}

func TestFetchDepsExtraEdgeCases(t *testing.T) {
	// 1. Submodule glob (`App.+`) skips umbrella `App.lean`, seeds `App/Sub.lean`.
	//    No-umbrella lib (`Extra`) seeds `Extra/Only.lean`. Nested `.git` dir skipped.
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "lakefile.toml"), ""+
		"name = \"g\"\n"+
		"[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\n"+
		"[[lean_lib]]\nname = \"Extra\"\n")
	writeFile(t, filepath.Join(root, "App.lean"), "import Mathlib.ShouldNotSeed\n")
	writeFile(t, filepath.Join(root, "App", "Sub.lean"), "import Mathlib.FromGlob\n")
	writeFile(t, filepath.Join(root, "Extra", "Only.lean"), "import Mathlib.FromDir\n")
	writeFile(t, filepath.Join(root, "Extra", "nested", ".git"), "gitdir: /dev/null\n")
	writeFile(t, filepath.Join(root, "Extra", "nested", "Skip.lean"), "import Mathlib.Ignored\n")
	mDir := filepath.Join(root, ".lake", "packages", "mathlib")
	writeFile(t, filepath.Join(mDir, "lakefile.toml"), "name = \"mathlib\"\n[[lean_lib]]\nname = \"Mathlib\"\n")
	writeManifest(t, root, map[string]any{"packages": []map[string]any{{"name": "mathlib", "type": "git"}}})
	res := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true})
	if res.Failure != nil {
		t.Fatalf("globs DryRun: %+v", res.Failure)
	}
	want := []abstract.ModuleName{"Mathlib.FromDir", "Mathlib.FromGlob"}
	if !reflect.DeepEqual(res.DependencyRoots, want) {
		t.Fatalf("globs roots = %v, want %v", res.DependencyRoots, want)
	}

	// 2. Root package itself declares `lean_exe cache`: its `requires` are marked cached.
	selfRoot := t.TempDir()
	writeFile(t, filepath.Join(selfRoot, "lakefile.toml"), ""+
		"name = \"myhost\"\n"+
		"[[require]]\nname = \"dep\"\n"+
		"[[lean_lib]]\nname = \"Host\"\n"+
		"[[lean_exe]]\nname = \"cache\"\nroot = \"Cache.Main\"\n")
	writeFile(t, filepath.Join(selfRoot, "Host.lean"), "import Dep.Core\n")
	depDir := filepath.Join(selfRoot, ".lake", "packages", "dep")
	writeFile(t, filepath.Join(depDir, "lakefile.toml"), "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n")
	writeFile(t, filepath.Join(depDir, "Dep", "Core.lean"), "def c := 1\n")
	writeManifest(t, selfRoot, map[string]any{"packages": []map[string]any{{"name": "dep", "type": "git"}}})
	res = FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(selfRoot)}, abstract.FetchDepsRequest{DryRun: true})
	if res.Failure != nil || !reflect.DeepEqual(res.DependencyRoots, []abstract.ModuleName{"Dep.Core"}) {
		t.Fatalf("self cache host: roots=%v fail=%+v", res.DependencyRoots, res.Failure)
	}

	// 3. `lake script list` failure halts before `cache get` and pruning.
	dropC := filepath.Join(depDir, ".lake", "build", "c", "Dep", "Core.c")
	writeFile(t, dropC, "must-remain")
	var seq []string
	failMat := func(_ context.Context, _ string, args []string, _ string, _ []string) ([]byte, []byte, error) {
		seq = append(seq, strings.Join(args, " "))
		return nil, []byte("git auth failed"), errors.New("exit status 1")
	}
	res = FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(selfRoot)}, abstract.FetchDepsRequest{DropNonProofFiles: true}, WithRunner(failMat))
	if res.Failure == nil || res.Failure.Kind != abstract.ErrOther || len(seq) != 1 || seq[0] != "script list" {
		t.Fatalf("script list fail: seq=%v fail=%+v", seq, res.Failure)
	}
	mustExist(t, dropC)

	// 4. Relative DepCacheDir is normalized to an absolute path in child env.
	var seenCacheEnv string
	capRunner := func(_ context.Context, _ string, _ []string, _ string, env []string) ([]byte, []byte, error) {
		seenCacheEnv, _ = envVal(env, "MATHLIB_CACHE_DIR")
		return nil, nil, nil
	}
	relCache := abstract.DirPath("rel-cache-dir")
	res = FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(selfRoot), DepCacheDir: relCache}, abstract.FetchDepsRequest{}, WithRunner(capRunner))
	if res.Failure != nil {
		t.Fatalf("rel DepCacheDir fail: %+v", res.Failure)
	}
	if !filepath.IsAbs(seenCacheEnv) {
		t.Fatalf("MATHLIB_CACHE_DIR = %q, want absolute path", seenCacheEnv)
	}

	// 5. NUL byte inside MATHLIB_CACHE_DIR env var rejected as ErrInvalidInput.
	res = FetchDeps(
		context.Background(),
		abstract.Config{ProjectDir: abstract.DirPath(selfRoot)},
		abstract.FetchDepsRequest{},
		WithRunner(capRunner),
		WithEnv([]string{"MATHLIB_CACHE_DIR=bad\x00dir"}),
	)
	if res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("NUL env failure = %+v, want ErrInvalidInput", res.Failure)
	}

	// 6. Unterminated header block comment in target module returns ErrInvalidInput.
	badModRoot := t.TempDir()
	writeManifest(t, badModRoot, map[string]any{"packages": []any{}})
	writeFile(t, filepath.Join(badModRoot, "Bad.lean"), "import Foo\n/- unclosed")
	res = FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(badModRoot)}, abstract.FetchDepsRequest{DryRun: true, Targets: []abstract.FilePath{"Bad.lean"}})
	if res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("bad header failure = %+v, want ErrInvalidInput", res.Failure)
	}

	// 7. Escaping symlink on lake-manifest.json and lakefile.toml rejected on Unix.
	if runtime.GOOS != "windows" {
		escRoot := t.TempDir()
		outside := filepath.Join(t.TempDir(), "manifest.json")
		writeFile(t, outside, `{"packages":[]}`)
		_ = os.Symlink(outside, filepath.Join(escRoot, "lake-manifest.json"))
		if r := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(escRoot)}, abstract.FetchDepsRequest{DryRun: true}); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("escaping manifest symlink = %+v, want ErrInvalidInput", r.Failure)
		}

		escLF := t.TempDir()
		writeManifest(t, escLF, map[string]any{"packages": []any{}})
		outLF := filepath.Join(t.TempDir(), "lakefile.toml")
		writeFile(t, outLF, "name = \"out\"\n")
		_ = os.Symlink(outLF, filepath.Join(escLF, "lakefile.toml"))
		if r := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(escLF)}, abstract.FetchDepsRequest{DryRun: true}); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("escaping lakefile symlink = %+v, want ErrInvalidInput", r.Failure)
		}
	}
}

func TestFetchDepsDynamicMathlibStyleRoot(t *testing.T) {
	// Root checkout mimics a real dynamic Mathlib lakefile.lean triggering ErrEvalRequired
	// (via `abbrev`, `script`, custom `srcDir`, `lean_exe cache`) plus both direct (`batteries`)
	// and inherited transitive (`quote4`) manifest deps behind a dynamic dependency with no sub-manifest.
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "lakefile.lean"), ""+
		"import Lake\n"+
		"open Lake DSL\n\n"+
		"abbrev extraOpts := #[\"-DwarningAsError=true\"]\n\n"+
		"package mymath where\n"+
		"  srcDir := \"src\"\n\n"+
		"require batteries from git \"https://example.com/batteries\" @ \"v4.36.0\"\n\n"+
		"lean_lib MyMath\n\n"+
		"lean_lib Extra where\n"+
		"  srcDir := \"extra\"\n\n"+
		"@[default_target]\n"+
		"lean_exe cache where\n"+
		"  root := `Cache.Main\n")
	writeFile(t, filepath.Join(root, "src", "MyMath", "Basic.lean"), "import Batteries.Util\nimport Extra.Side\n")
	writeFile(t, filepath.Join(root, "src", "extra", "Extra", "Side.lean"), "import Quote4.Core\n")

	batDir := filepath.Join(root, ".lake", "packages", "batteries")
	writeFile(t, filepath.Join(batDir, "lakefile.lean"), ""+
		"import Lake\nopen Lake DSL\n"+
		"abbrev flag := true\n"+
		"package batteries\n")
	writeFile(t, filepath.Join(batDir, "Batteries", "Util.lean"), "def u := 1\n")

	qDir := filepath.Join(root, ".lake", "packages", "quote4")
	writeFile(t, filepath.Join(qDir, "lakefile.toml"), "name = \"quote4\"\n[[lean_lib]]\nname = \"Quote4\"\n")
	writeFile(t, filepath.Join(qDir, "Quote4", "Core.lean"), "def q := 1\n")

	writeManifest(t, root, map[string]any{
		"name": "mymath",
		"packages": []map[string]any{
			{"name": "batteries", "type": "git", "rev": "aaa", "inherited": false},
			{"name": "quote4", "type": "git", "rev": "bbb", "inherited": true},
		},
	})

	called := 0
	var calls [][]string
	cfg := abstract.Config{ProjectDir: abstract.DirPath(root)}
	dry := FetchDeps(context.Background(), cfg, abstract.FetchDepsRequest{DryRun: true}, WithRunner(func(_ context.Context, _ string, args []string, _ string, _ []string) ([]byte, []byte, error) {
		called++
		return nil, nil, nil
	}))
	if dry.Failure != nil {
		t.Fatalf("dry-run dynamic root failed: %+v", dry.Failure)
	}
	if called != 0 {
		t.Fatalf("DryRun called runner %d times, want 0", called)
	}
	wantRoots := []abstract.ModuleName{"Batteries.Util", "Quote4.Core"}
	if !reflect.DeepEqual(dry.DependencyRoots, wantRoots) || len(dry.UncachedPackages) != 0 {
		t.Fatalf("dry got roots=%v uncached=%v, want roots=%v uncached=[]", dry.DependencyRoots, dry.UncachedPackages, wantRoots)
	}

	// Live path issues `lake script list` then `lake exe cache get Batteries.Util Quote4.Core`.
	live := FetchDeps(context.Background(), cfg, abstract.FetchDepsRequest{}, WithRunner(func(_ context.Context, _ string, args []string, _ string, _ []string) ([]byte, []byte, error) {
		calls = append(calls, append([]string(nil), args...))
		return nil, nil, nil
	}))
	if live.Failure != nil {
		t.Fatalf("live dynamic root failed: %+v", live.Failure)
	}
	wantCalls := [][]string{
		{"script", "list"},
		{"exe", "cache", "get", "Batteries.Util", "Quote4.Core"},
	}
	if !reflect.DeepEqual(calls, wantCalls) {
		t.Fatalf("live calls = %v, want %v", calls, wantCalls)
	}

	// Root named "mathlib" via lake-manifest.json ONLY (dynamic lakefile lacks textual `lean_exe cache`).
	mRoot := t.TempDir()
	writeFile(t, filepath.Join(mRoot, "lakefile.lean"), "import Lake\nopen Lake DSL\nabbrev metaCfg := 1\n")
	writeFile(t, filepath.Join(mRoot, "Root.lean"), "import Dep.Core\n")
	depDir := filepath.Join(mRoot, ".lake", "packages", "dep")
	writeFile(t, filepath.Join(depDir, "lakefile.toml"), "name = \"dep\"\n[[lean_lib]]\nname = \"Dep\"\n")
	writeFile(t, filepath.Join(depDir, "Dep", "Core.lean"), "def c := 1\n")
	writeManifest(t, mRoot, map[string]any{
		"name":     "\u00abMathlib\u00bb",
		"packages": []map[string]any{{"name": "dep", "type": "git", "rev": "123", "inherited": true}},
	})
	mRes := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(mRoot)}, abstract.FetchDepsRequest{DryRun: true})
	if mRes.Failure != nil || !reflect.DeepEqual(mRes.DependencyRoots, []abstract.ModuleName{"Dep.Core"}) || len(mRes.UncachedPackages) != 0 {
		t.Fatalf("manifest mathlib name root: roots=%v uncached=%v fail=%+v", mRes.DependencyRoots, mRes.UncachedPackages, mRes.Failure)
	}

	// Declarative non-mathlib root cache host with an inherited transitive dep behind a dynamic dep.
	declRoot := t.TempDir()
	writeFile(t, filepath.Join(declRoot, "lakefile.toml"), ""+
		"name = \"cachehost\"\n"+
		"[[require]]\nname = \"direct\"\n"+
		"[[lean_lib]]\nname = \"Host\"\n"+
		"[[lean_exe]]\nname = \"cache\"\nroot = \"Cache.Main\"\n")
	writeFile(t, filepath.Join(declRoot, "Host.lean"), "import Trans.Mod\n")
	dDir := filepath.Join(declRoot, ".lake", "packages", "direct")
	writeFile(t, filepath.Join(dDir, "lakefile.lean"), "import Lake\nopen Lake DSL\nabbrev dyn := 1\npackage direct\n")
	tDir := filepath.Join(declRoot, ".lake", "packages", "trans")
	writeFile(t, filepath.Join(tDir, "lakefile.toml"), "name = \"trans\"\n[[lean_lib]]\nname = \"Trans\"\n")
	writeFile(t, filepath.Join(tDir, "Trans", "Mod.lean"), "def t := 1\n")
	writeManifest(t, declRoot, map[string]any{
		"name": "cachehost",
		"packages": []map[string]any{
			{"name": "direct", "type": "git", "rev": "a"},
			{"name": "trans", "type": "git", "rev": "b", "inherited": true},
		},
	})
	dRes := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(declRoot)}, abstract.FetchDepsRequest{DryRun: true})
	if dRes.Failure != nil || !reflect.DeepEqual(dRes.DependencyRoots, []abstract.ModuleName{"Trans.Mod"}) || len(dRes.UncachedPackages) != 0 {
		t.Fatalf("transitive behind dynamic dep: roots=%v uncached=%v fail=%+v", dRes.DependencyRoots, dRes.UncachedPackages, dRes.Failure)
	}
}

func TestFetchDepsDynamicLakefileFalsePositiveGuards(t *testing.T) {
	// None of these comments, doc comments, strings, raw strings, interpolated strings,
	// or prefix-similar exe names (`cache_helper`) may trigger cache-host classification.
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "lakefile.lean"), ""+
		"import Lake\nopen Lake DSL\n"+
		"abbrev x := 1\n"+
		"package plainapp\n"+
		"-- lean_exe cache\n"+
		"/- lean_exe cache -/\n"+
		"/- nested /- lean_exe cache -/ still comment -/\n"+
		"/-- doc comment:\nlean_exe cache\n-/\n"+
		"def str1 := \"lean_exe cache\\nrequire fake\"\n"+
		"def str2 := \"line1\nlean_exe cache\nline3\"\n"+
		"def rawStr := r#\"\nlean_exe cache\nrequire fake\n\"#\n"+
		"def rawZero := r\"C:\\\"\n"+
		"def rawZeroFake := r\"\nlean_exe cache\nrequire fake\n\"\n"+
		"def interp := s!\"a {1}\nlean_exe cache\n\"\n"+
		"def q := '\"'\n"+
		"lean_lib Cache\n"+
		"lean_exe cache_helper where\n"+
		"  root := `CacheHelper\n")
	writeFile(t, filepath.Join(root, "App.lean"), "import Plain.Util\n")
	depDir := filepath.Join(root, ".lake", "packages", "plain")
	writeFile(t, filepath.Join(depDir, "lakefile.toml"), "name = \"plain\"\n[[lean_lib]]\nname = \"Plain\"\n")
	writeFile(t, filepath.Join(depDir, "Plain", "Util.lean"), "def u := 1\n")
	writeManifest(t, root, map[string]any{
		"name":     "plainapp",
		"packages": []map[string]any{{"name": "plain", "type": "git", "rev": "1"}},
	})

	res := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true})
	if res.Failure != nil {
		t.Fatalf("unexpected failure: %+v", res.Failure)
	}
	if len(res.DependencyRoots) != 0 || !reflect.DeepEqual(res.UncachedPackages, []string{"plain"}) {
		t.Fatalf("got roots=%v uncached=%v, want roots=[] uncached=[plain]", res.DependencyRoots, res.UncachedPackages)
	}
}

func TestFetchDepsDynamicConsumerWithUncachedMidAndMetaIf(t *testing.T) {
	// Consumer app depends on a dynamic non-mathlib cache host (`customcache`, using custom
	// configFile `alt/custom.lean`), dynamic `batteries`, `aesop`, `doc-gen4`, AND uncached `mid`.
	// `mid` MUST stay in UncachedPackages while the dynamic cache-host closure is cached.
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "lakefile.toml"), "name = \"consumer\"\n[[lean_lib]]\nname = \"App\"\n")
	writeFile(t, filepath.Join(root, "App.lean"), "import Mid.Helper\nimport Aesop.Core\nimport DocGen.Page\n")

	midDir := filepath.Join(root, ".lake", "packages", "mid")
	writeFile(t, filepath.Join(midDir, "lakefile.toml"), "name = \"mid\"\n[[lean_lib]]\nname = \"Mid\"\n")
	writeFile(t, filepath.Join(midDir, "Mid", "Helper.lean"), "import Quote4.Core\n")

	ccDir := filepath.Join(root, ".lake", "packages", "customcache")
	writeFile(t, filepath.Join(ccDir, "alt", "custom.lean"), ""+
		"import Lake\nopen Lake DSL\n"+
		"abbrev extra := 1\n"+
		"package customcache {\n  srcDir := \"src\"\n}\n"+
		"require \"scope\" / \"aesop\" @ git \"main\"\n"+
		"require batteries from git \"https://example.com/batteries\"\n"+
		"meta if get_config? env = some \"dev\" then\n"+
		"  require \u00abdoc-gen4\u00bb from git \"https://example.com/doc-gen4\"\n"+
		"/- multi-line\n  /- nested -/\ncomment -/ lean_exe \u00abcache\u00bb where\n"+
		"  root := `Cache.Main\n")

	batDir := filepath.Join(root, ".lake", "packages", "batteries")
	writeFile(t, filepath.Join(batDir, "lakefile.lean"), ""+
		"import Lake\nopen Lake DSL\n"+
		"abbrev f := 1\n"+
		"package batteries\n"+
		"require quote4 from git \"https://example.com/quote4\"\n")

	aesopDir := filepath.Join(root, ".lake", "packages", "aesop")
	writeFile(t, filepath.Join(aesopDir, "lakefile.toml"), "name = \"aesop\"\n[[lean_lib]]\nname = \"Aesop\"\n")
	writeFile(t, filepath.Join(aesopDir, "Aesop", "Core.lean"), "def a := 1\n")

	dgDir := filepath.Join(root, ".lake", "packages", "doc-gen4")
	writeFile(t, filepath.Join(dgDir, "lakefile.toml"), "name = \"doc-gen4\"\n[[lean_lib]]\nname = \"DocGen\"\n")
	writeFile(t, filepath.Join(dgDir, "DocGen", "Page.lean"), "def p := 1\n")

	qDir := filepath.Join(root, ".lake", "packages", "quote4")
	writeFile(t, filepath.Join(qDir, "lakefile.toml"), "name = \"quote4\"\n[[lean_lib]]\nname = \"Quote4\"\n")
	writeFile(t, filepath.Join(qDir, "Quote4", "Core.lean"), "def q := 1\n")

	writeManifest(t, root, map[string]any{
		"name": "consumer",
		"packages": []map[string]any{
			{"name": "mid", "type": "git", "rev": "1"},
			{"name": "customcache", "type": "git", "rev": "2", "configFile": "alt/custom.lean"},
			{"name": "batteries", "type": "git", "rev": "3"},
			{"name": "aesop", "type": "git", "rev": "4"},
			{"name": "doc-gen4", "type": "git", "rev": "5"},
			{"name": "quote4", "type": "git", "rev": "6"},
		},
	})

	res := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root)}, abstract.FetchDepsRequest{DryRun: true})
	if res.Failure != nil {
		t.Fatalf("unexpected failure: %+v", res.Failure)
	}
	wantRoots := []abstract.ModuleName{"Aesop.Core", "DocGen.Page", "Quote4.Core"}
	wantUncached := []string{"mid"}
	if !reflect.DeepEqual(res.DependencyRoots, wantRoots) || !reflect.DeepEqual(res.UncachedPackages, wantUncached) {
		t.Fatalf("got roots=%v uncached=%v, want roots=%v uncached=%v", res.DependencyRoots, res.UncachedPackages, wantRoots, wantUncached)
	}
}

func TestApplyDynamicLakefileHintsRejectsEscapingSrcDir(t *testing.T) {
	// Escaping `srcDir := "../evil"` in dynamic hints must fall back to default "." safely.
	dir := t.TempDir()
	cfg, _ := applyDynamicLakefileHints(dir, []byte("package bad where\n  srcDir := \"../evil\"\n"))
	if cfg.PkgSrcDir != "." {
		t.Fatalf("PkgSrcDir = %q, want \".\" for escaping srcDir", cfg.PkgSrcDir)
	}
}

func TestSymlinkedParentDirFetchPruneAndDepCache(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("symlink test requires Unix symlink permissions")
	}
	realBase := t.TempDir()
	realProj := filepath.Join(realBase, "proj")
	symBase := filepath.Join(t.TempDir(), "alias")
	if err := os.Symlink(realBase, symBase); err != nil {
		t.Fatalf("symlink: %v", err)
	}
	symProj := filepath.Join(symBase, "proj")

	writeFile(t, filepath.Join(realProj, "lakefile.toml"), "name = \"proj\"\n[[lean_lib]]\nname = \"Proj\"\n")
	writeFile(t, filepath.Join(realProj, "Proj.lean"), "import Mathlib.Data.Basic\n")

	mDir := filepath.Join(realProj, ".lake", "packages", "mathlib")
	writeFile(t, filepath.Join(mDir, "lakefile.toml"), ""+
		"name = \"mathlib\"\n[[lean_lib]]\nname = \"Mathlib\"\n"+
		"[[lean_exe]]\nname = \"cache\"\nroot = \"Cache.Main\"\n")
	writeFile(t, filepath.Join(mDir, "Mathlib", "Data", "Basic.lean"), "def x := 1\n")
	writeFile(t, filepath.Join(mDir, "Cache", "Main.lean"), "def main := ()\n")

	// Set packagesDir to an uncanonicalized absolute path going through the parent symlink.
	writeManifest(t, realProj, map[string]any{
		"name":        "proj",
		"lakeDir":     filepath.Join(symProj, ".lake"),
		"packagesDir": filepath.Join(symProj, ".lake", "packages"),
		"packages":    []map[string]any{{"name": "mathlib", "type": "git", "rev": "abc"}},
	})

	// Internal symlink pointing outside AND self-referencing loop symlink must NOT be pruned.
	outsidePkg := t.TempDir()
	outVictim := filepath.Join(outsidePkg, ".lake", "build", "ir", "Victim.c")
	writeFile(t, outVictim, "survive")
	if err := os.Symlink(outsidePkg, filepath.Join(realProj, ".lake", "packages", "evil")); err != nil {
		t.Fatalf("symlink evil: %v", err)
	}
	if err := os.Symlink(realProj, filepath.Join(realProj, ".lake", "packages", "self")); err != nil {
		t.Fatalf("symlink self: %v", err)
	}
	if _, ok := realDirInside(symProj, filepath.Join(symProj, ".lake", "packages", "self", ".lake", "packages", "mathlib", ".lake", "build")); ok {
		t.Fatal("realDirInside must reject path traversing internal self symlink")
	}

	dropC := filepath.Join(mDir, ".lake", "build", "ir", "Mathlib", "Data", "Basic.c")
	keepOlean := filepath.Join(mDir, ".lake", "build", "lib", "lean", "Mathlib", "Data", "Basic.olean")
	keepCache := filepath.Join(mDir, ".lake", "build", "ir", "Cache", "Main.c")
	keepRootC := filepath.Join(realProj, ".lake", "build", "ir", "Proj.c")
	writeFile(t, dropC, "drop")
	writeFile(t, keepOlean, "keep")
	writeFile(t, keepCache, "keep")
	writeFile(t, keepRootC, "keep")

	// Direct internal calls via the symlinked project root must canonicalize cleanly.
	idx, err := loadProjectIndex(context.Background(), symProj)
	if err != nil {
		t.Fatalf("loadProjectIndex(symProj): %v", err)
	}
	_, dryRm, err := pruneNonProofFiles(context.Background(), symProj, idx, true)
	if err != nil || dryRm != 1 {
		t.Fatalf("dry prune via symProj = (rm=%d, err=%v), want (1, nil)", dryRm, err)
	}

	// FetchDeps with symlinked ProjectDir and symlinked absolute target file.
	noop := func(context.Context, string, []string, string, []string) ([]byte, []byte, error) {
		return nil, nil, nil
	}
	res := FetchDeps(context.Background(), abstract.Config{ProjectDir: abstract.DirPath(symProj)}, abstract.FetchDepsRequest{
		Targets:           []abstract.FilePath{abstract.FilePath(filepath.Join(symProj, "Proj.lean"))},
		DropNonProofFiles: true,
	}, WithRunner(noop))
	if res.Failure != nil {
		t.Fatalf("FetchDeps(symProj) failed: %+v", res.Failure)
	}
	if !reflect.DeepEqual(res.DependencyRoots, []abstract.ModuleName{"Mathlib.Data.Basic"}) {
		t.Fatalf("roots = %v, want [Mathlib.Data.Basic]", res.DependencyRoots)
	}
	mustNotExist(t, dropC)
	mustExist(t, keepOlean)
	mustExist(t, keepCache)
	mustExist(t, keepRootC)
	mustExist(t, outVictim)

	// DepCacheDiskMiB and TrimDepCache via a symlinked cache directory parent.
	realCache := filepath.Join(realBase, "depcache")
	symCache := filepath.Join(symBase, "depcache")
	t0 := time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC)
	oldArc := filepath.Join(realCache, "old.ltar")
	newArc := filepath.Join(realCache, "new.ltar")
	writeFilledFile(t, oldArc, int(bytesPerMiB), t0)
	writeFilledFile(t, newArc, int(bytesPerMiB), t0.Add(time.Hour))
	mib, err := DepCacheDiskMiB(abstract.DirPath(symCache))
	if err != nil || mib < 2 {
		t.Fatalf("DepCacheDiskMiB(symCache) = (%d, %v), want >= 2", mib, err)
	}
	rec, rm, err := TrimDepCache(context.Background(), abstract.DirPath(symCache), 1, false)
	if err != nil || rm != 1 || rec < 1 {
		t.Fatalf("TrimDepCache(symCache) = (rec=%d, rm=%d, err=%v), want rm=1", rec, rm, err)
	}
	mustNotExist(t, oldArc)
	mustExist(t, newArc)
}
