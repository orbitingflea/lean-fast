package leanfast_test

import (
	"bytes"
	"context"
	"database/sql"
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	_ "modernc.org/sqlite"

	leanfast "github.com/orbitingflea/lean-fast"
	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/memgate"
	"github.com/orbitingflea/lean-fast/internal/runner"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

const testToolchainID = "leanprover/lean4:v4.36.0"

func TestMain(m *testing.M) {
	// Keep host.json tests offline even when this host runs memgated; memgate
	// tests opt back in with t.Setenv.
	if _, ok := os.LookupEnv(memgate.EnvToggle); !ok {
		_ = os.Setenv(memgate.EnvToggle, "0")
	}
	os.Exit(m.Run())
}

func TestPackageExportsStrict(t *testing.T) {
	fset := token.NewFileSet()
	pkgs, err := parser.ParseDir(fset, ".", func(fi os.FileInfo) bool {
		return !strings.HasSuffix(fi.Name(), "_test.go")
	}, 0)
	if err != nil {
		t.Fatalf("ParseDir(.): %v", err)
	}
	pkg, ok := pkgs["leanfast"]
	if !ok {
		t.Fatalf("expected package leanfast in repo root, got %v", pkgs)
	}
	if len(pkgs) != 1 {
		t.Fatalf("expected strictly 1 non-test package in root, got %d", len(pkgs))
	}

	var exported []string
	for _, file := range pkg.Files {
		for _, decl := range file.Decls {
			switch d := decl.(type) {
			case *ast.FuncDecl:
				if d.Recv == nil && d.Name.IsExported() {
					exported = append(exported, "func:"+d.Name.Name)
				}
			case *ast.GenDecl:
				for _, spec := range d.Specs {
					switch s := spec.(type) {
					case *ast.TypeSpec:
						if s.Name.IsExported() {
							exported = append(exported, "type:"+s.Name.Name)
						}
					case *ast.ValueSpec:
						for _, id := range s.Names {
							if !id.IsExported() {
								continue
							}
							if d.Tok != token.VAR {
								exported = append(exported, d.Tok.String()+":"+id.Name)
								continue
							}
							exported = append(exported, id.Name)
						}
					}
				}
			}
		}
	}

	slices.Sort(exported)
	want := []string{"Check", "Clean", "Exec", "FetchDeps", "Status"}
	if !slices.Equal(exported, want) {
		t.Fatalf("exported symbols = %v, want strictly %v", exported, want)
	}
}

func TestAbstractImportsStrict(t *testing.T) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, filepath.Join("abstract", "leanfast.go"), nil, parser.ImportsOnly)
	if err != nil {
		t.Fatalf("parse abstract/leanfast.go: %v", err)
	}
	var imps []string
	for _, imp := range file.Imports {
		imps = append(imps, strings.Trim(imp.Path.Value, `"`))
	}
	slices.Sort(imps)
	want := []string{"context", "time"}
	if !slices.Equal(imps, want) {
		t.Fatalf("abstract/leanfast.go imports = %v, want %v", imps, want)
	}
}

func TestCLIDecoupledFromInternal(t *testing.T) {
	fset := token.NewFileSet()
	pkgs, err := parser.ParseDir(fset, filepath.Join("cmd", "lean-fast"), func(fi os.FileInfo) bool {
		return !strings.HasSuffix(fi.Name(), "_test.go")
	}, parser.ImportsOnly)
	if err != nil {
		t.Fatalf("ParseDir(cmd/lean-fast): %v", err)
	}
	for _, pkg := range pkgs {
		for fname, file := range pkg.Files {
			for _, imp := range file.Imports {
				p := strings.Trim(imp.Path.Value, `"`)
				if strings.Contains(p, "/internal/") || strings.HasSuffix(p, "/internal") {
					t.Fatalf("%s must not import internal package %q", fname, p)
				}
			}
		}
	}
}

func TestNilContextRejectedConsistently(t *testing.T) {
	var nilCtx context.Context
	tmp := t.TempDir()
	cfg := abstract.Config{
		ProjectDir:  abstract.DirPath(tmp),
		CacheDir:    abstract.DirPath(filepath.Join(tmp, "cache")),
		DepCacheDir: abstract.DirPath(filepath.Join(tmp, "depcache")),
	}

	if res := leanfast.Check(nilCtx, cfg, abstract.CheckRequest{CheckAll: true}); res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Check(nil) failure = %+v, want ErrInvalidInput", res.Failure)
	}
	if res := leanfast.Exec(nilCtx, cfg, abstract.ExecRequest{Command: "true"}); res.ExitCode != 2 || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Exec(nil) = (exit=%d, failure=%+v), want (2, ErrInvalidInput)", res.ExitCode, res.Failure)
	}
	if res := leanfast.FetchDeps(nilCtx, cfg, abstract.FetchDepsRequest{DryRun: true}); res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("FetchDeps(nil) failure = %+v, want ErrInvalidInput", res.Failure)
	}
	if res := leanfast.Status(nilCtx, cfg); res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Status(nil) failure = %+v, want ErrInvalidInput", res.Failure)
	}
	if res := leanfast.Clean(nilCtx, cfg, abstract.CleanRequest{RemoveProofs: true}); res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Clean(nil) failure = %+v, want ErrInvalidInput", res.Failure)
	}
}

func TestInvalidConfigValidation(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()

	negCfg := abstract.Config{
		ProjectDir:   abstract.DirPath(tmp),
		CacheDir:     abstract.DirPath(filepath.Join(tmp, "cache")),
		DepCacheDir:  abstract.DirPath(filepath.Join(tmp, "depcache")),
		MaxQueueWait: -time.Second,
	}
	if f := leanfast.Check(ctx, negCfg, abstract.CheckRequest{CheckAll: true}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Check negative wait failure = %+v, want ErrInvalidInput", f)
	}
	if r := leanfast.Exec(ctx, negCfg, abstract.ExecRequest{Command: "true"}); r.ExitCode != 2 || r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Exec negative wait = %+v, want exit 2 ErrInvalidInput", r)
	}
	if f := leanfast.FetchDeps(ctx, negCfg, abstract.FetchDepsRequest{DryRun: true}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("FetchDeps negative wait failure = %+v, want ErrInvalidInput", f)
	}
	if f := leanfast.Status(ctx, negCfg).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Status negative wait failure = %+v, want ErrInvalidInput", f)
	}
	if f := leanfast.Clean(ctx, negCfg, abstract.CleanRequest{RemoveProofs: true}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Clean negative wait failure = %+v, want ErrInvalidInput", f)
	}

	nulCfg := abstract.Config{
		ProjectDir:  abstract.DirPath(tmp),
		CacheDir:    abstract.DirPath(tmp + "\x00bad"),
		DepCacheDir: abstract.DirPath(filepath.Join(tmp, "dep")),
	}
	if f := leanfast.Status(ctx, nulCfg).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Status NUL cache_dir failure = %+v, want ErrInvalidInput", f)
	}
	if f := leanfast.Clean(ctx, nulCfg, abstract.CleanRequest{RemoveProofs: true}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Clean NUL cache_dir failure = %+v, want ErrInvalidInput", f)
	}
	if f := leanfast.FetchDeps(ctx, nulCfg, abstract.FetchDepsRequest{DryRun: true}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("FetchDeps NUL cache_dir failure = %+v, want ErrInvalidInput", f)
	}
	if r := leanfast.Exec(ctx, nulCfg, abstract.ExecRequest{Command: "true"}); r.ExitCode != 2 || r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Exec NUL cache_dir = %+v, want exit 2 ErrInvalidInput", r)
	}

	baseCfg := abstract.Config{
		CacheDir:    abstract.DirPath(filepath.Join(tmp, "missing-cache")),
		DepCacheDir: abstract.DirPath(filepath.Join(tmp, "missing-dep")),
	}
	if f := leanfast.Clean(ctx, baseCfg, abstract.CleanRequest{TrimDepCacheToMiB: -1}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("Clean negative trim failure = %+v, want ErrInvalidInput", f)
	}
}

func TestStatusReadOnlyAbsentAnd0500(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	absentCache := filepath.Join(tmp, "no-such-cache")
	absentDep := filepath.Join(tmp, "no-such-dep")

	t.Setenv(tickets.EnvCacheDiskMiB, "")
	t.Setenv(tickets.EnvTotalRamMiB, "")
	t.Setenv(tickets.EnvMaxConcurrent, "")
	t.Setenv(tickets.EnvDefaultExecRamMiB, "")

	res := leanfast.Status(ctx, abstract.Config{
		CacheDir:    abstract.DirPath(absentCache),
		DepCacheDir: abstract.DirPath(absentDep),
	})
	if res.Failure != nil {
		t.Fatalf("Status on absent dirs failed: %+v", res.Failure)
	}
	if res.ActiveChecks != 0 || res.ReservedRamMiB != 0 || res.ExclusiveActive ||
		res.CacheDiskMiB != 0 || res.DepCacheDiskMiB != 0 ||
		res.CachedModules != 0 || res.CachedProofs != 0 ||
		res.EvictedTotal != 0 || res.EvictedUnder24h != 0 {
		t.Fatalf("unexpected non-zero status on absent dirs: %+v", res)
	}
	if _, err := os.Stat(absentCache); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("Status created absent cacheDir %q: err=%v", absentCache, err)
	}
	if _, err := os.Stat(absentDep); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("Status created absent depCacheDir %q: err=%v", absentDep, err)
	}

	// Populate a real store + host.json + dep cache, close the store, then lock down to 0500/0400.
	roCache := filepath.Join(tmp, "ro-cache")
	if err := os.MkdirAll(roCache, 0o700); err != nil {
		t.Fatal(err)
	}
	hostJSON := `{"max_cache_disk_mib": 2048, "max_total_ram_mib": 4096, "max_concurrent_checks": 2}`
	if err := os.WriteFile(filepath.Join(roCache, tickets.HostLimitsFile), []byte(hostJSON), 0o600); err != nil {
		t.Fatal(err)
	}

	st, err := store.Open(roCache)
	if err != nil {
		t.Fatalf("store.Open: %v", err)
	}
	if err := st.PutProof(ctx, "proof-1", bytes.Repeat([]byte("a"), 4096)); err != nil {
		t.Fatalf("PutProof: %v", err)
	}
	modDir := filepath.Join(roCache, store.ModulesDirName, "aa", "aakey")
	if err := os.MkdirAll(modDir, 0o700); err != nil {
		t.Fatal(err)
	}
	// Write a 2 MiB module artifact so CacheDiskMiB rounds > 0.
	modBlob := bytes.Repeat([]byte("m"), 2*1024*1024)
	if err := os.WriteFile(filepath.Join(modDir, "Mod.olean"), modBlob, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := st.RegisterModule(ctx, "mod-1", "aa/aakey", int64(len(modBlob))); err != nil {
		t.Fatalf("RegisterModule: %v", err)
	}
	if err := st.Close(); err != nil {
		t.Fatalf("store.Close: %v", err)
	}
	// Ensure no stale sidecars remain so SQLite opens read-only without writes.
	_ = os.Remove(filepath.Join(roCache, store.DBFileName+"-wal"))
	_ = os.Remove(filepath.Join(roCache, store.DBFileName+"-shm"))

	// Create tickets dir with an inactive gate lock to prove tickets.Inspect works on 0500.
	lease, _, lfail := tickets.AcquireCheck(ctx, roCache, 128, 0)
	if lfail != nil {
		t.Fatalf("AcquireCheck: %+v", lfail)
	}
	if err := lease.Release(); err != nil {
		t.Fatalf("lease.Release: %v", err)
	}

	depDir := filepath.Join(tmp, "ro-dep")
	if err := os.MkdirAll(depDir, 0o700); err != nil {
		t.Fatal(err)
	}
	ltarPath := filepath.Join(depDir, "pkg.ltar")
	if err := os.WriteFile(ltarPath, bytes.Repeat([]byte("d"), 2*1024*1024), 0o400); err != nil {
		t.Fatal(err)
	}

	beforeEntries, err := os.ReadDir(roCache)
	if err != nil {
		t.Fatal(err)
	}
	beforeNames := make([]string, len(beforeEntries))
	for i, e := range beforeEntries {
		beforeNames[i] = e.Name()
	}

	// Lock directory and files to read-only.
	dbFile := filepath.Join(roCache, store.DBFileName)
	ticketsDir := filepath.Join(roCache, "tickets")
	hostFile := filepath.Join(roCache, tickets.HostLimitsFile)
	t.Cleanup(func() {
		_ = os.Chmod(roCache, 0o700)
		_ = os.Chmod(ticketsDir, 0o700)
		_ = os.Chmod(dbFile, 0o600)
		_ = os.Chmod(hostFile, 0o600)
		_ = os.Chmod(depDir, 0o700)
		_ = os.Chmod(ltarPath, 0o600)
	})
	if err := os.Chmod(dbFile, 0o400); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(hostFile, 0o400); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(ticketsDir, 0o500); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(roCache, 0o500); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(depDir, 0o500); err != nil {
		t.Fatal(err)
	}

	roRes := leanfast.Status(ctx, abstract.Config{
		CacheDir:    abstract.DirPath(roCache),
		DepCacheDir: abstract.DirPath(depDir),
	})
	if roRes.Failure != nil {
		t.Fatalf("Status on 0500 read-only cache failed: %+v", roRes.Failure)
	}
	if roRes.Limits.MaxCacheDiskMiB != 2048 || roRes.Limits.MaxTotalRamMiB != 4096 || roRes.Limits.MaxConcurrentChecks != 2 {
		t.Fatalf("limits = %+v, want {2048 4096 2}", roRes.Limits)
	}
	if roRes.CachedModules != 1 || roRes.CachedProofs != 1 {
		t.Fatalf("cached = (modules=%d proofs=%d), want (1, 1)", roRes.CachedModules, roRes.CachedProofs)
	}
	if roRes.CacheDiskMiB < 2 {
		t.Fatalf("CacheDiskMiB = %d, want >= 2", roRes.CacheDiskMiB)
	}
	if roRes.DepCacheDiskMiB != 2 {
		t.Fatalf("DepCacheDiskMiB = %d, want 2", roRes.DepCacheDiskMiB)
	}

	afterEntries, err := os.ReadDir(roCache)
	if err != nil {
		t.Fatal(err)
	}
	afterNames := make([]string, len(afterEntries))
	for i, e := range afterEntries {
		afterNames[i] = e.Name()
	}
	if !slices.Equal(beforeNames, afterNames) {
		t.Fatalf("Status mutated roCache entries: before=%v after=%v", beforeNames, afterNames)
	}
}

func TestStatusLiveTicketsAndErrors(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")
	depDir := filepath.Join(tmp, "dep")
	cfg := abstract.Config{
		CacheDir:    abstract.DirPath(cacheDir),
		DepCacheDir: abstract.DirPath(depDir),
	}

	// Active check reservation is visible via Status.
	lease, _, fail := tickets.AcquireCheck(ctx, cacheDir, 256, 0)
	if fail != nil {
		t.Fatalf("AcquireCheck: %+v", fail)
	}
	got := leanfast.Status(ctx, cfg)
	if got.Failure != nil {
		t.Fatalf("Status: %+v", got.Failure)
	}
	if got.ActiveChecks != 1 || got.ReservedRamMiB != 256 || got.ExclusiveActive {
		t.Fatalf("Status with check lease = %+v, want active=1 reserved=256 excl=false", got)
	}
	_ = lease.Release()

	// Active exclusive reservation is visible via Status.
	exLease, _, exFail := tickets.AcquireExclusive(ctx, cacheDir, 0)
	if exFail != nil {
		t.Fatalf("AcquireExclusive: %+v", exFail)
	}
	got = leanfast.Status(ctx, cfg)
	if got.Failure != nil {
		t.Fatalf("Status with exclusive lease: %+v", got.Failure)
	}
	if got.ActiveChecks != 0 || !got.ExclusiveActive {
		t.Fatalf("Status with exclusive lease = %+v, want active=0 excl=true", got)
	}
	_ = exLease.Release()

	// Malformed host.json returns ErrInvalidInput.
	badCache := filepath.Join(tmp, "bad-host")
	if err := os.MkdirAll(badCache, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(badCache, tickets.HostLimitsFile), []byte(`{"unknown_field": 1}`), 0o600); err != nil {
		t.Fatal(err)
	}
	badRes := leanfast.Status(ctx, abstract.Config{
		CacheDir:    abstract.DirPath(badCache),
		DepCacheDir: abstract.DirPath(depDir),
	})
	if badRes.Failure == nil || badRes.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("malformed host.json status = %+v, want ErrInvalidInput", badRes.Failure)
	}

	// Regular file as CacheDir / DepCacheDir -> ErrInvalidInput.
	regFile := filepath.Join(tmp, "notadir")
	if err := os.WriteFile(regFile, []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	if f := leanfast.Status(ctx, abstract.Config{CacheDir: abstract.DirPath(regFile), DepCacheDir: abstract.DirPath(depDir)}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("file CacheDir failure = %+v, want ErrInvalidInput", f)
	}
	if f := leanfast.Status(ctx, abstract.Config{CacheDir: abstract.DirPath(cacheDir), DepCacheDir: abstract.DirPath(regFile)}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("file DepCacheDir failure = %+v, want ErrInvalidInput", f)
	}

	// Broken symlink as CacheDir -> ErrInvalidInput.
	broken := filepath.Join(tmp, "broken-link")
	if err := os.Symlink(filepath.Join(tmp, "does-not-exist"), broken); err != nil {
		t.Fatal(err)
	}
	if f := leanfast.Status(ctx, abstract.Config{CacheDir: abstract.DirPath(broken), DepCacheDir: abstract.DirPath(depDir)}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("broken symlink CacheDir failure = %+v, want ErrInvalidInput", f)
	}

	// Canceled and deadline-exceeded contexts.
	cCtx, cancel := context.WithCancel(ctx)
	cancel()
	if f := leanfast.Status(cCtx, cfg).Failure; f == nil || f.Kind != abstract.ErrCanceled {
		t.Fatalf("canceled Status failure = %+v, want ErrCanceled", f)
	}
	dCtx, dCancel := context.WithDeadline(ctx, time.Now().Add(-time.Second))
	defer dCancel()
	if f := leanfast.Status(dCtx, cfg).Failure; f == nil || f.Kind != abstract.ErrTimedOut || !f.Retryable {
		t.Fatalf("expired Status failure = %+v, want retryable ErrTimedOut", f)
	}

	// Symlinked cache.sqlite is rejected read-only as ErrInvalidInput.
	symDBCache := filepath.Join(tmp, "symdb")
	if err := os.MkdirAll(symDBCache, 0o700); err != nil {
		t.Fatal(err)
	}
	realTarget := filepath.Join(tmp, "other.sqlite")
	if err := os.WriteFile(realTarget, []byte("not-a-db"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(realTarget, filepath.Join(symDBCache, store.DBFileName)); err != nil {
		t.Fatal(err)
	}
	if f := leanfast.Status(ctx, abstract.Config{
		CacheDir:    abstract.DirPath(symDBCache),
		DepCacheDir: abstract.DirPath(depDir),
	}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("symlink cache.sqlite Status failure = %+v, want ErrInvalidInput", f)
	}
	if f := leanfast.Clean(ctx, abstract.Config{
		CacheDir: abstract.DirPath(symDBCache),
	}, abstract.CleanRequest{RemoveProofs: true, DryRun: true}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("symlink cache.sqlite Clean dry-run failure = %+v, want ErrInvalidInput", f)
	}
	if f := leanfast.Clean(ctx, abstract.Config{
		CacheDir: abstract.DirPath(symDBCache),
	}, abstract.CleanRequest{RemoveProofs: true}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("symlink cache.sqlite Clean live failure = %+v, want ErrInvalidInput", f)
	}

	// Env fallback paths work when Config.CacheDir and Config.DepCacheDir are empty.
	t.Run("default_env_dirs", func(t *testing.T) {
		envCache := filepath.Join(tmp, "env-cache")
		envDep := filepath.Join(tmp, "env-dep")
		t.Setenv("LEAN_FAST_CACHE_DIR", envCache)
		t.Setenv("MATHLIB_CACHE_DIR", envDep)
		t.Setenv(tickets.EnvCacheDiskMiB, "512")
		t.Setenv(tickets.EnvTotalRamMiB, "1024")
		t.Setenv(tickets.EnvMaxConcurrent, "3")
		envRes := leanfast.Status(ctx, abstract.Config{})
		if envRes.Failure != nil {
			t.Fatalf("env fallback Status failed: %+v", envRes.Failure)
		}
		if envRes.Limits.MaxCacheDiskMiB != 512 || envRes.Limits.MaxTotalRamMiB != 1024 || envRes.Limits.MaxConcurrentChecks != 3 {
			t.Fatalf("env limits = %+v, want {512 1024 3}", envRes.Limits)
		}
		if _, err := os.Stat(envCache); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("Status created env cache dir %q", envCache)
		}
	})
}

func TestStatusPopulatedParityAndPreservedErrors(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")
	depDir := filepath.Join(tmp, "dep")
	if err := os.MkdirAll(depDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(depDir, "dep.ltar"), bytes.Repeat([]byte("d"), 2*1024*1024), 0o600); err != nil {
		t.Fatal(err)
	}

	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatalf("store.Open: %v", err)
	}
	for i := 0; i < 3; i++ {
		if err := st.PutProof(ctx, "proof-"+string(rune('a'+i)), bytes.Repeat([]byte("p"), 4096)); err != nil {
			t.Fatalf("PutProof: %v", err)
		}
	}
	modDir := filepath.Join(cacheDir, store.ModulesDirName, "aa", "mod1")
	if err := os.MkdirAll(modDir, 0o700); err != nil {
		t.Fatal(err)
	}
	modBlob := bytes.Repeat([]byte("m"), 2*1024*1024)
	if err := os.WriteFile(filepath.Join(modDir, "Mod.olean"), modBlob, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := st.RegisterModule(ctx, "mod-1", "aa/mod1", int64(len(modBlob))); err != nil {
		t.Fatalf("RegisterModule: %v", err)
	}
	stamps := []store.FileStamp{
		{Path: "/proj/A.olean", SizeBytes: 100, MtimeNS: 1000, Ino: 1, SHA256: bytes.Repeat([]byte{1}, 32), ImportsJSON: `["Init"]`},
		{Path: "/proj/B.olean", SizeBytes: 200, MtimeNS: 2000, Ino: 2, SHA256: bytes.Repeat([]byte{2}, 32), ImportsJSON: `["Init","A"]`},
		{Path: "/proj/C.olean", SizeBytes: 300, MtimeNS: 3000, Ino: 3, SHA256: bytes.Repeat([]byte{3}, 32), ImportsJSON: `["Init","B"]`},
	}
	if err := st.UpsertFileStamps(ctx, stamps); err != nil {
		t.Fatalf("UpsertFileStamps: %v", err)
	}
	liveStats, err := st.Stats(ctx)
	if err != nil {
		t.Fatalf("st.Stats: %v", err)
	}
	if liveStats.CachedFileStamps != len(stamps) {
		t.Fatalf("st.Stats().CachedFileStamps = %d, want %d", liveStats.CachedFileStamps, len(stamps))
	}
	dbPath := st.DBPath()
	if err := st.Close(); err != nil {
		t.Fatalf("st.Close: %v", err)
	}

	rawDB, err := sql.Open("sqlite", dbPath)
	if err != nil {
		t.Fatalf("sql.Open: %v", err)
	}
	if _, err := rawDB.ExecContext(ctx, `UPDATE eviction_counters SET evicted_total = 7, evicted_under_24h = 3 WHERE id = 1`); err != nil {
		_ = rawDB.Close()
		t.Fatalf("update eviction_counters: %v", err)
	}
	if err := rawDB.Close(); err != nil {
		t.Fatalf("rawDB.Close: %v", err)
	}

	offlineStats, err := store.StatsOffline(ctx, cacheDir)
	if err != nil {
		t.Fatalf("store.StatsOffline: %v", err)
	}
	if offlineStats.CachedFileStamps != len(stamps) {
		t.Fatalf("store.StatsOffline().CachedFileStamps = %d, want %d", offlineStats.CachedFileStamps, len(stamps))
	}

	cfg := abstract.Config{
		CacheDir:    abstract.DirPath(cacheDir),
		DepCacheDir: abstract.DirPath(depDir),
	}
	res := leanfast.Status(ctx, cfg)
	if res.Failure != nil {
		t.Fatalf("Status failed: %+v", res.Failure)
	}
	const mib = int64(1024 * 1024)
	wantCacheMiB := abstract.MiB((offlineStats.CacheDiskBytes + mib/2) / mib)
	if res.CacheDiskMiB != wantCacheMiB ||
		res.CachedModules != offlineStats.CachedModules ||
		res.CachedProofs != offlineStats.CachedProofs ||
		res.EvictedTotal != 7 ||
		res.EvictedUnder24h != 3 ||
		res.DepCacheDiskMiB != 2 {
		t.Fatalf("Status mismatch: got %+v, want CacheDiskMiB=%d CachedModules=%d CachedProofs=%d EvictedTotal=7 EvictedUnder24h=3 DepCacheDiskMiB=2",
			res, wantCacheMiB, offlineStats.CachedModules, offlineStats.CachedProofs)
	}

	t.Run("unreadable_worktrees_dir_fails", func(t *testing.T) {
		if runtime.GOOS == "windows" || os.Geteuid() == 0 {
			t.Skip("requires non-root POSIX permissions")
		}
		wtDir := filepath.Join(cacheDir, store.WorktreesDirName)
		if err := os.Chmod(wtDir, 0o000); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() {
			_ = os.Chmod(wtDir, 0o700)
		})
		errRes := leanfast.Status(ctx, cfg)
		if errRes.Failure == nil || errRes.Failure.Kind != abstract.ErrOther {
			t.Fatalf("Status on unreadable worktrees dir = %+v, want ErrOther", errRes.Failure)
		}
	})

	t.Run("missing_file_stamps_table_fails", func(t *testing.T) {
		rawDB, err := sql.Open("sqlite", dbPath)
		if err != nil {
			t.Fatalf("sql.Open: %v", err)
		}
		if _, err := rawDB.ExecContext(ctx, `DROP TABLE file_stamps`); err != nil {
			_ = rawDB.Close()
			t.Fatalf("DROP TABLE file_stamps: %v", err)
		}
		if err := rawDB.Close(); err != nil {
			t.Fatalf("rawDB.Close: %v", err)
		}
		errRes := leanfast.Status(ctx, cfg)
		if errRes.Failure == nil || errRes.Failure.Kind != abstract.ErrOther || !strings.Contains(errRes.Failure.Message, "file_stamps") {
			t.Fatalf("Status on DB missing file_stamps = %+v, want ErrOther mentioning file_stamps", errRes.Failure)
		}
	})
}

func TestCleanZeroDryRunAndDepTrim(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()

	// 1. Zero CleanRequest on absent dirs does nothing and creates nothing.
	absentCache := filepath.Join(tmp, "absent-cache")
	absentDep := filepath.Join(tmp, "absent-dep")
	cfgAbsent := abstract.Config{
		CacheDir:    abstract.DirPath(absentCache),
		DepCacheDir: abstract.DirPath(absentDep),
	}
	if res := leanfast.Clean(ctx, cfgAbsent, abstract.CleanRequest{}); res.Failure != nil || res.FilesRemoved != 0 || res.ReclaimedMiB != 0 {
		t.Fatalf("zero Clean = %+v, want zero CleanResult", res)
	}
	if res := leanfast.Clean(ctx, cfgAbsent, abstract.CleanRequest{RemoveProofs: true, RemoveModules: true, DryRun: true}); res.Failure != nil || res.FilesRemoved != 0 {
		t.Fatalf("dry-run Clean on absent cache = %+v, want empty", res)
	}
	if res := leanfast.Clean(ctx, cfgAbsent, abstract.CleanRequest{RemoveProofs: true, RemoveModules: true, RemoveDeadWorktrees: true, CompactStorage: true}); res.Failure != nil || res.FilesRemoved != 0 {
		t.Fatalf("live Clean on absent cache = %+v, want empty", res)
	}
	if res := leanfast.Clean(ctx, cfgAbsent, abstract.CleanRequest{TrimDepCacheToMiB: 1}); res.Failure != nil || res.FilesRemoved != 0 {
		t.Fatalf("live Clean trim on absent dirs = %+v, want empty", res)
	}
	if _, err := os.Stat(absentCache); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("Clean created absent cacheDir %q: err=%v", absentCache, err)
	}

	// 2. Combined store + dep-cache clean; sub-MiB store bytes round half-up.
	combCache := filepath.Join(tmp, "combined")
	st, err := store.Open(combCache)
	if err != nil {
		t.Fatalf("store.Open: %v", err)
	}
	modDir := filepath.Join(combCache, store.ModulesDirName, "aa", "k1")
	if err := os.MkdirAll(modDir, 0o700); err != nil {
		t.Fatal(err)
	}
	// ~600 KiB module rounds half-up to 1 MiB.
	part := bytes.Repeat([]byte("z"), 600*1024)
	if err := os.WriteFile(filepath.Join(modDir, "M.olean"), part, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := st.RegisterModule(ctx, "k1", "aa/k1", int64(len(part))); err != nil {
		t.Fatal(err)
	}
	if err := st.PutProof(ctx, "pk1", bytes.Repeat([]byte("q"), 1024)); err != nil {
		t.Fatal(err)
	}
	// Dead worktree directory that no longer exists on disk.
	goneWT := filepath.Join(tmp, "gone-wt")
	if err := st.RecordWorktree(ctx, "deadkey", goneWT); err != nil {
		t.Fatal(err)
	}
	deadCacheDir := filepath.Join(combCache, store.WorktreesDirName, "deadkey")
	if err := os.MkdirAll(deadCacheDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(deadCacheDir, "scratch.bin"), []byte("dead"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := st.Close(); err != nil {
		t.Fatal(err)
	}

	// Dep cache containing 3 x 1 MiB .ltar archives plus a protected leantar-* helper binary.
	depDir := filepath.Join(tmp, "depcache")
	if err := os.MkdirAll(depDir, 0o700); err != nil {
		t.Fatal(err)
	}
	oneMiB := bytes.Repeat([]byte("L"), 1024*1024)
	oldTime := time.Now().Add(-3 * time.Hour)
	for i, name := range []string{"a.ltar", "b.ltar", "c.ltar"} {
		p := filepath.Join(depDir, name)
		if err := os.WriteFile(p, oneMiB, 0o600); err != nil {
			t.Fatal(err)
		}
		mt := oldTime.Add(time.Duration(i) * time.Hour)
		if err := os.Chtimes(p, mt, mt); err != nil {
			t.Fatal(err)
		}
	}
	leantar := filepath.Join(depDir, "leantar-0.1.0")
	if err := os.WriteFile(leantar, oneMiB, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Chtimes(leantar, oldTime.Add(-24*time.Hour), oldTime.Add(-24*time.Hour)); err != nil {
		t.Fatal(err)
	}

	combCfg := abstract.Config{
		CacheDir:    abstract.DirPath(combCache),
		DepCacheDir: abstract.DirPath(depDir),
	}
	cleanReq := abstract.CleanRequest{
		RemoveProofs:        true,
		RemoveModules:       true,
		RemoveDeadWorktrees: true,
		CompactStorage:      true,
		TrimDepCacheToMiB:   1,
		DryRun:              true,
	}
	dry := leanfast.Clean(ctx, combCfg, cleanReq)
	if dry.Failure != nil {
		t.Fatalf("dry Clean failed: %+v", dry.Failure)
	}
	// Files: 1 module + 1 dead worktree + 2 oldest .ltar = 4.
	if dry.FilesRemoved != 4 {
		t.Fatalf("dry FilesRemoved = %d, want 4", dry.FilesRemoved)
	}
	// Reclaimed: ~600 KiB (~1 MiB half-up) + 2 MiB .ltar = 3 MiB.
	if dry.ReclaimedMiB != 3 {
		t.Fatalf("dry ReclaimedMiB = %d, want 3", dry.ReclaimedMiB)
	}
	// Dry-run must leave everything on disk.
	for _, mustKeep := range []string{filepath.Join(modDir, "M.olean"), filepath.Join(depDir, "a.ltar"), leantar} {
		if _, err := os.Stat(mustKeep); err != nil {
			t.Fatalf("dry-run deleted %s: %v", mustKeep, err)
		}
	}

	cleanReq.DryRun = false
	live := leanfast.Clean(ctx, combCfg, cleanReq)
	if live.Failure != nil {
		t.Fatalf("live Clean failed: %+v", live.Failure)
	}
	if live.FilesRemoved != 4 {
		t.Fatalf("live FilesRemoved = %d, want 4", live.FilesRemoved)
	}
	if live.ReclaimedMiB < 2 {
		t.Fatalf("live ReclaimedMiB = %d, want >= 2", live.ReclaimedMiB)
	}
	// Newest .ltar and leantar-* helper must remain intact; oldest two removed.
	for _, gone := range []string{filepath.Join(depDir, "a.ltar"), filepath.Join(depDir, "b.ltar"), deadCacheDir} {
		if _, err := os.Stat(gone); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("expected %s to be deleted, err=%v", gone, err)
		}
	}
	for _, keep := range []string{filepath.Join(depDir, "c.ltar"), leantar} {
		if _, err := os.Stat(keep); err != nil {
			t.Fatalf("expected %s to be preserved: %v", keep, err)
		}
	}

	after := leanfast.Status(ctx, combCfg)
	if after.Failure != nil {
		t.Fatalf("post-clean Status: %+v", after.Failure)
	}
	if after.CachedModules != 0 || after.CachedProofs != 0 || after.DepCacheDiskMiB != 1 {
		t.Fatalf("post-clean Status = %+v, want modules=0 proofs=0 dep=1", after)
	}

	// 3. Dry-run Clean works on a 0500 read-only cache dir without writing.
	roDir := filepath.Join(tmp, "ro-clean")
	roSt, err := store.Open(roDir)
	if err != nil {
		t.Fatal(err)
	}
	if err := roSt.PutProof(ctx, "p1", bytes.Repeat([]byte("a"), 8192)); err != nil {
		t.Fatal(err)
	}
	if err := roSt.Close(); err != nil {
		t.Fatal(err)
	}
	_ = os.Remove(filepath.Join(roDir, store.DBFileName+"-wal"))
	_ = os.Remove(filepath.Join(roDir, store.DBFileName+"-shm"))
	t.Cleanup(func() {
		_ = os.Chmod(roDir, 0o700)
		_ = os.Chmod(filepath.Join(roDir, store.DBFileName), 0o600)
	})
	if err := os.Chmod(filepath.Join(roDir, store.DBFileName), 0o400); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(roDir, 0o500); err != nil {
		t.Fatal(err)
	}
	roDry := leanfast.Clean(ctx, abstract.Config{CacheDir: abstract.DirPath(roDir)}, abstract.CleanRequest{
		RemoveProofs:   true,
		RemoveModules:  true,
		CompactStorage: true,
		DryRun:         true,
	})
	if roDry.Failure != nil {
		t.Fatalf("DryRun Clean on 0500 cache failed: %+v", roDry.Failure)
	}

	// 4. Canceled Clean and non-dir DepCacheDir.
	cCtx, cancel := context.WithCancel(ctx)
	cancel()
	if f := leanfast.Clean(cCtx, combCfg, abstract.CleanRequest{RemoveProofs: true}).Failure; f == nil || f.Kind != abstract.ErrCanceled {
		t.Fatalf("canceled Clean = %+v, want ErrCanceled", f)
	}
	depFile := filepath.Join(tmp, "not-a-dir-dep")
	if err := os.WriteFile(depFile, []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	if f := leanfast.Clean(ctx, abstract.Config{
		CacheDir:    abstract.DirPath(combCache),
		DepCacheDir: abstract.DirPath(depFile),
	}, abstract.CleanRequest{TrimDepCacheToMiB: 1}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
		t.Fatalf("non-dir depCacheDir Clean = %+v, want ErrInvalidInput", f)
	}
}

func TestCleanWaitsBehindActiveCheck(t *testing.T) {
	ctx := context.Background()
	cacheDir := filepath.Join(t.TempDir(), "cache")

	lease, _, fail := tickets.AcquireCheck(ctx, cacheDir, 128, 0)
	if fail != nil {
		t.Fatalf("AcquireCheck: %+v", fail)
	}

	// Short queue wait times out politely with ErrQueueTimedOut.
	tmo := leanfast.Clean(ctx, abstract.Config{
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 80 * time.Millisecond,
	}, abstract.CleanRequest{RemoveModules: true})
	if tmo.Failure == nil || tmo.Failure.Kind != abstract.ErrQueueTimedOut || !tmo.Failure.Retryable {
		t.Fatalf("Clean timeout = %+v, want retryable ErrQueueTimedOut", tmo.Failure)
	}

	// Zero CleanRequest must NOT block behind the active check lease.
	noop := leanfast.Clean(ctx, abstract.Config{
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 20 * time.Millisecond,
	}, abstract.CleanRequest{})
	if noop.Failure != nil {
		t.Fatalf("noop Clean unexpectedly failed behind active lease: %+v", noop.Failure)
	}

	releaseDone := releaseAfterQueuedTicket(filepath.Join(cacheDir, "tickets"), "exec-wait-", lease.Release)
	start := time.Now()
	okRes := leanfast.Clean(ctx, abstract.Config{
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 2 * time.Second,
	}, abstract.CleanRequest{RemoveModules: true})
	<-releaseDone
	if okRes.Failure != nil {
		t.Fatalf("Clean after release failed: %+v", okRes.Failure)
	}
	if elapsed := time.Since(start); elapsed < 40*time.Millisecond {
		t.Fatalf("Clean completed too fast (%s); expected it to wait for active check lease", elapsed)
	}
}

func TestExecContract(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")
	cfg := abstract.Config{
		ProjectDir: abstract.DirPath(tmp),
		CacheDir:   abstract.DirPath(cacheDir),
	}

	t.Setenv(tickets.EnvCacheDiskMiB, "")
	t.Setenv(tickets.EnvTotalRamMiB, "")
	t.Setenv(tickets.EnvMaxConcurrent, "")
	t.Setenv(tickets.EnvDefaultExecRamMiB, "")

	// Empty command fails fast without creating missing cacheDir.
	res := leanfast.Exec(ctx, cfg, abstract.ExecRequest{})
	if res.ExitCode != 2 || res.Failure == nil || res.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("empty cmd = %+v, want exit 2 ErrInvalidInput", res)
	}
	if _, err := os.Stat(cacheDir); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("pre-flight empty command created cacheDir: err=%v", err)
	}

	// Recursive sentinel rejection.
	t.Run("recursive_sentinel", func(t *testing.T) {
		t.Setenv(runner.SentinelEnvVar, "1")
		rec := leanfast.Exec(ctx, cfg, abstract.ExecRequest{Command: "true"})
		if rec.ExitCode != 2 || rec.Failure == nil || rec.Failure.Kind != abstract.ErrRecursiveExec {
			t.Fatalf("recursive exec = %+v, want exit 2 ErrRecursiveExec", rec)
		}
	})

	// Host limit enforcement: req.MaxRamMiB > MaxTotalRamMiB fails fast without clamping or blocking.
	limitedCache := filepath.Join(tmp, "limited")
	if err := os.MkdirAll(limitedCache, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(limitedCache, tickets.HostLimitsFile),
		[]byte(`{"max_total_ram_mib": 128}`), 0o600); err != nil {
		t.Fatal(err)
	}
	holdLease, _, hfail := tickets.AcquireCheck(ctx, limitedCache, 64, 0)
	if hfail != nil {
		t.Fatalf("AcquireCheck: %+v", hfail)
	}
	defer func() { _ = holdLease.Release() }()

	overStart := time.Now()
	over := leanfast.Exec(ctx, abstract.Config{
		ProjectDir:   abstract.DirPath(tmp),
		CacheDir:     abstract.DirPath(limitedCache),
		MaxQueueWait: 5 * time.Second,
	}, abstract.ExecRequest{
		Command:   "/bin/sh",
		Args:      []string{"-c", "exit 0"},
		MaxRamMiB: 256,
	})
	if over.ExitCode != 2 || over.Failure == nil || over.Failure.Kind != abstract.ErrTotalRamExceeded || over.Failure.Retryable {
		t.Fatalf("oversized MaxRamMiB = %+v, want exit 2 non-retryable ErrTotalRamExceeded", over)
	}
	if time.Since(overStart) > 4*time.Second {
		t.Fatalf("oversized MaxRamMiB should fail fast before waiting on queue, took %s", time.Since(overStart))
	}

	// Malformed host.json returns ErrInvalidInput.
	badHost := filepath.Join(tmp, "badhost")
	if err := os.MkdirAll(badHost, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(badHost, tickets.HostLimitsFile), []byte("{bad"), 0o600); err != nil {
		t.Fatal(err)
	}
	badRes := leanfast.Exec(ctx, abstract.Config{
		ProjectDir: abstract.DirPath(tmp),
		CacheDir:   abstract.DirPath(badHost),
	}, abstract.ExecRequest{Command: "true"})
	if badRes.ExitCode != 2 || badRes.Failure == nil || badRes.Failure.Kind != abstract.ErrInvalidInput {
		t.Fatalf("bad host.json exec = %+v, want exit 2 ErrInvalidInput", badRes)
	}
}

func TestExecWaitsBehindActiveCheck(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")

	t.Setenv(tickets.EnvTotalRamMiB, "")
	t.Setenv(tickets.EnvDefaultExecRamMiB, "")

	lease, _, fail := tickets.AcquireCheck(ctx, cacheDir, 128, 0)
	if fail != nil {
		t.Fatalf("AcquireCheck: %+v", fail)
	}

	// Queue wait expiry MUST classify as ErrQueueTimedOut (retryable), never ErrTimedOut.
	tmo := leanfast.Exec(ctx, abstract.Config{
		ProjectDir:   abstract.DirPath(tmp),
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 80 * time.Millisecond,
	}, abstract.ExecRequest{
		Command:       "/bin/sh",
		Args:          []string{"-c", "echo hi"},
		CaptureOutput: true,
	})
	if tmo.ExitCode != 2 || tmo.Failure == nil || tmo.Failure.Kind != abstract.ErrQueueTimedOut || !tmo.Failure.Retryable {
		t.Fatalf("Exec queue timeout = (exit=%d queueWait=%s failure=%+v), want exit 2 retryable ErrQueueTimedOut",
			tmo.ExitCode, tmo.QueueWait, tmo.Failure)
	}
	if tmo.QueueWait < 50*time.Millisecond {
		t.Fatalf("QueueWait = %s, want >= 50ms", tmo.QueueWait)
	}

	releaseDone := releaseAfterQueuedTicket(filepath.Join(cacheDir, "tickets"), "exec-wait-", lease.Release)
	okRes := leanfast.Exec(ctx, abstract.Config{
		ProjectDir:   abstract.DirPath(tmp),
		CacheDir:     abstract.DirPath(cacheDir),
		MaxQueueWait: 2 * time.Second,
	}, abstract.ExecRequest{
		Command:       "/bin/sh",
		Args:          []string{"-c", "printf ok"},
		CaptureOutput: true,
	})
	<-releaseDone
	if okRes.Failure != nil || okRes.ExitCode != 0 || string(okRes.Stdout) != "ok" {
		t.Fatalf("Exec after drain = (exit=%d stdout=%q failure=%+v)", okRes.ExitCode, okRes.Stdout, okRes.Failure)
	}
	if okRes.QueueWait < 40*time.Millisecond {
		t.Fatalf("QueueWait = %s, want >= 40ms", okRes.QueueWait)
	}
}

func TestFetchDepsDryRunAndMissingDep(t *testing.T) {
	ctx := context.Background()
	tmp := t.TempDir()

	// Empty dependency-free project: DryRun succeeds with zero writes.
	proj := filepath.Join(tmp, "proj")
	if err := os.MkdirAll(proj, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(proj, "lakefile.toml"),
		[]byte("name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	emptyManifest := `{"version":"1.1.0","packagesDir":".lake/packages","packages":[]}`
	if err := os.WriteFile(filepath.Join(proj, "lake-manifest.json"), []byte(emptyManifest), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(proj, "Demo.lean"),
		[]byte("theorem one : 1 = 1 := rfl\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	depCache := filepath.Join(tmp, "absent-depcache")
	res := leanfast.FetchDeps(ctx, abstract.Config{
		ProjectDir:  abstract.DirPath(proj),
		DepCacheDir: abstract.DirPath(depCache),
	}, abstract.FetchDepsRequest{
		Targets: []abstract.FilePath{"Demo.lean"},
		DryRun:  true,
	})
	if res.Failure != nil {
		t.Fatalf("FetchDeps DryRun failed: %+v", res.Failure)
	}
	if _, err := os.Stat(filepath.Join(proj, ".lake")); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("FetchDeps DryRun created .lake dir: err=%v", err)
	}
	if _, err := os.Stat(depCache); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("FetchDeps DryRun created depCache dir: err=%v", err)
	}

	// Absent manifest package triggers ErrMissingDep under DryRun.
	manifest := `{"version":"1.1.0","packagesDir":".lake/packages","packages":[{"type":"git","name":"foo","url":"https://example.invalid/foo","rev":"0123456789abcdef0123456789abcdef01234567"}]}`
	if err := os.WriteFile(filepath.Join(proj, "lake-manifest.json"), []byte(manifest), 0o644); err != nil {
		t.Fatal(err)
	}
	miss := leanfast.FetchDeps(ctx, abstract.Config{
		ProjectDir:  abstract.DirPath(proj),
		DepCacheDir: abstract.DirPath(depCache),
	}, abstract.FetchDepsRequest{
		Targets: []abstract.FilePath{"Demo.lean"},
		DryRun:  true,
	})
	if miss.Failure == nil || miss.Failure.Kind != abstract.ErrMissingDep {
		t.Fatalf("FetchDeps missing pkg = %+v, want ErrMissingDep", miss.Failure)
	}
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

func TestCheckStatusCleanRealLeanLifecycle(t *testing.T) {
	if testing.Short() {
		t.Skip("skipping real Lean v4.36.0 lifecycle test under -short")
	}
	probeDir := t.TempDir()
	if err := os.WriteFile(filepath.Join(probeDir, "lean-toolchain"), []byte(testToolchainID+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()
	if _, err := toolchain.Resolve(ctx, probeDir, toolchain.ResolveOptions{}); err != nil {
		skipWithoutLean(t, "toolchain %s not installed: %v", testToolchainID, err)
	}

	tmp := t.TempDir()
	proj := filepath.Join(tmp, "proj")
	if err := os.MkdirAll(filepath.Join(proj, "Sample"), 0o755); err != nil {
		t.Fatal(err)
	}
	for rel, body := range map[string]string{
		"lean-toolchain":   testToolchainID + "\n",
		"lakefile.toml":    "name = \"sample\"\ndefaultTargets = [\"Sample\"]\n\n[[lean_lib]]\nname = \"Sample\"\n",
		"Sample/Base.lean": "def helper (n : Nat) : Nat := n + 1\ntheorem base_one (n : Nat) : helper n = n + 1 := rfl\ntheorem base_two (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
		"Sample.lean":      "import Sample.Base\n\ntheorem main_one (x : Nat) : x + 0 = x := by simp\ntheorem main_two (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
	} {
		p := filepath.Join(proj, filepath.FromSlash(rel))
		if err := os.WriteFile(p, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}

	cacheDir := filepath.Join(tmp, "cache")
	depDir := filepath.Join(tmp, "depcache")
	cfg := abstract.Config{
		ProjectDir:  abstract.DirPath(proj),
		CacheDir:    abstract.DirPath(cacheDir),
		DepCacheDir: abstract.DirPath(depDir),
	}

	// Cold check.
	cold := leanfast.Check(ctx, cfg, abstract.CheckRequest{CheckAll: true})
	if cold.Failure != nil || !cold.Passed {
		t.Fatalf("cold Check failed: passed=%v failure=%+v modules=%+v", cold.Passed, cold.Failure, cold.Modules)
	}
	if len(cold.Modules) != 2 {
		t.Fatalf("cold Modules count = %d, want 2", len(cold.Modules))
	}
	for _, m := range cold.Modules {
		if m.ModuleCacheHit {
			t.Fatalf("cold module %s unexpectedly hit cache", m.Module)
		}
	}

	// Status reports cached modules and proofs.
	stBefore := leanfast.Status(ctx, cfg)
	if stBefore.Failure != nil {
		t.Fatalf("Status failed: %+v", stBefore.Failure)
	}
	if stBefore.CachedModules != 2 || stBefore.CachedProofs < 1 {
		t.Fatalf("Status after check = (modules=%d proofs=%d), want modules=2 proofs>=1", stBefore.CachedModules, stBefore.CachedProofs)
	}
	if stBefore.ActiveChecks != 0 || stBefore.ExclusiveActive {
		t.Fatalf("unexpected held tickets after Check: %+v", stBefore)
	}

	// Live clean drops cached modules and proofs to 0.
	live := leanfast.Clean(ctx, cfg, abstract.CleanRequest{
		RemoveProofs:        true,
		RemoveModules:       true,
		RemoveDeadWorktrees: true,
		CompactStorage:      true,
	})
	if live.Failure != nil || live.FilesRemoved == 0 {
		t.Fatalf("live Clean = %+v, want FilesRemoved > 0", live)
	}
	stAfter := leanfast.Status(ctx, cfg)
	if stAfter.Failure != nil {
		t.Fatalf("Status after clean failed: %+v", stAfter.Failure)
	}
	if stAfter.CachedModules != 0 || stAfter.CachedProofs != 0 {
		t.Fatalf("Status after live clean = (modules=%d proofs=%d), want (0, 0)",
			stAfter.CachedModules, stAfter.CachedProofs)
	}
}

func releaseAfterQueuedTicket(ticketsDir, prefix string, release func() error) <-chan struct{} {
	done := make(chan struct{})
	go func() {
		defer close(done)
		deadline := time.Now().Add(2 * time.Second)
		for time.Now().Before(deadline) {
			if ents, err := os.ReadDir(ticketsDir); err == nil {
				for _, e := range ents {
					if strings.HasPrefix(e.Name(), prefix) {
						time.Sleep(60 * time.Millisecond)
						_ = release()
						return
					}
				}
			}
			time.Sleep(5 * time.Millisecond)
		}
		_ = release()
	}()
	return done
}

func isNestedCacheTestChild(marker string) bool {
	if marker == "" || os.Getenv(runner.SentinelEnvVar) != "1" || os.Getenv(runner.ExecCacheEnvVar) == "" {
		return false
	}
	if _, err := os.Stat(marker); err != nil {
		return false
	}
	cwdInfo, err := os.Stat(".")
	if err != nil {
		return false
	}
	dirInfo, err := os.Stat(filepath.Dir(marker))
	return err == nil && os.SameFile(cwdInfo, dirInfo)
}

func TestExecNestedCacheOperations(t *testing.T) {
	ctx := t.Context()
	if isNestedCacheTestChild(os.Getenv("LEAN_FAST_TEST_NESTED_CACHE_MARKER")) {
		cfg := abstract.Config{ProjectDir: ".", MaxQueueWait: 100 * time.Millisecond}
		checkReq := abstract.CheckRequest{CheckAll: true}
		cleanReq := abstract.CleanRequest{RemoveModules: true}
		if r := leanfast.Check(ctx, cfg, checkReq); r.Failure == nil || r.Failure.Kind != abstract.ErrRecursiveExec || r.Failure.Retryable || r.QueueWait != 0 {
			t.Errorf("same-cache check = %+v, wait %v", r.Failure, r.QueueWait)
		}
		if f := leanfast.Clean(ctx, cfg, cleanReq).Failure; f == nil || f.Kind != abstract.ErrRecursiveExec || f.Retryable {
			t.Errorf("same-cache clean = %+v", f)
		}
		if f := leanfast.Clean(ctx, cfg, abstract.CleanRequest{RemoveModules: true, DryRun: true}).Failure; f != nil {
			t.Errorf("dry run = %+v", f)
		}

		// Distinct cache dir sharing the parent's tickets directory via symlink.
		sharedTicketsCfg := abstract.Config{ProjectDir: ".", CacheDir: "shared-tickets-cache", MaxQueueWait: 100 * time.Millisecond}
		if r := leanfast.Check(ctx, sharedTicketsCfg, checkReq); r.Failure == nil || r.Failure.Kind != abstract.ErrRecursiveExec || r.Failure.Retryable || r.QueueWait != 0 {
			t.Errorf("symlinked-tickets check = %+v, wait %v", r.Failure, r.QueueWait)
		}
		if f := leanfast.Clean(ctx, sharedTicketsCfg, cleanReq).Failure; f == nil || f.Kind != abstract.ErrRecursiveExec || f.Retryable {
			t.Errorf("symlinked-tickets clean = %+v", f)
		}
		if f := leanfast.Clean(ctx, sharedTicketsCfg, abstract.CleanRequest{RemoveModules: true, DryRun: true}).Failure; f != nil {
			t.Errorf("symlinked-tickets dry run = %+v", f)
		}

		// Canceled, expired, and invalid-input requests take precedence over ErrRecursiveExec.
		for _, tc := range []struct {
			name string
			cfg  abstract.Config
		}{
			{name: "same-cache", cfg: cfg},
			{name: "symlinked-tickets", cfg: sharedTicketsCfg},
		} {
			cCtx, cancel := context.WithCancel(ctx)
			cancel()
			if f := leanfast.Check(cCtx, tc.cfg, checkReq).Failure; f == nil || f.Kind != abstract.ErrCanceled {
				t.Errorf("canceled %s check = %+v, want ErrCanceled", tc.name, f)
			}
			dCtx, dCancel := context.WithDeadline(ctx, time.Now().Add(-time.Second))
			if f := leanfast.Check(dCtx, tc.cfg, checkReq).Failure; f == nil || f.Kind != abstract.ErrTimedOut || !f.Retryable {
				t.Errorf("expired %s check = %+v, want retryable ErrTimedOut", tc.name, f)
			}
			dCancel()
			negQueueCfg := tc.cfg
			negQueueCfg.MaxQueueWait = -time.Second
			if f := leanfast.Check(ctx, negQueueCfg, checkReq).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
				t.Errorf("negative queue wait %s check = %+v, want ErrInvalidInput", tc.name, f)
			}
			missingProjCfg := tc.cfg
			missingProjCfg.ProjectDir = ""
			if f := leanfast.Check(ctx, missingProjCfg, checkReq).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
				t.Errorf("missing project_dir %s check = %+v, want ErrInvalidInput", tc.name, f)
			}
			if f := leanfast.Check(ctx, tc.cfg, abstract.CheckRequest{CheckAll: true, ModuleTimeout: -time.Second}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
				t.Errorf("negative module_timeout %s check = %+v, want ErrInvalidInput", tc.name, f)
			}
			if f := leanfast.Check(ctx, tc.cfg, abstract.CheckRequest{}).Failure; f == nil || f.Kind != abstract.ErrInvalidInput {
				t.Errorf("empty targets %s check = %+v, want ErrInvalidInput", tc.name, f)
			}
		}

		cfg.CacheDir = "other"
		lease, _, fail := tickets.AcquireExclusive(ctx, string(cfg.CacheDir), 0)
		if fail != nil {
			t.Fatal(fail)
		}
		defer lease.Release()
		if f := leanfast.Check(ctx, cfg, checkReq).Failure; f == nil || f.Kind != abstract.ErrQueueTimedOut {
			t.Errorf("check behind unrelated lock = %+v", f)
		}
		if f := leanfast.Clean(ctx, cfg, cleanReq).Failure; f == nil || f.Kind != abstract.ErrQueueTimedOut {
			t.Errorf("clean behind unrelated lock = %+v", f)
		}
		return
	}

	dir := t.TempDir()
	cacheDir := filepath.Join(dir, "cache")
	if err := os.Symlink("cache", filepath.Join(dir, "alias")); err != nil {
		t.Fatal(err)
	}
	sharedTicketsCache := filepath.Join(dir, "shared-tickets-cache")
	if err := os.MkdirAll(sharedTicketsCache, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(filepath.Join(cacheDir, "tickets"), filepath.Join(sharedTicketsCache, "tickets")); err != nil {
		t.Fatal(err)
	}
	marker := filepath.Join(dir, ".nested-cache-child")
	if err := os.WriteFile(marker, []byte("1"), 0o600); err != nil {
		t.Fatal(err)
	}
	bin, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv(tickets.EnvCacheDiskMiB, "")
	t.Setenv(tickets.EnvTotalRamMiB, "")
	t.Setenv(tickets.EnvMaxConcurrent, "")
	t.Setenv(tickets.EnvDefaultExecRamMiB, "")
	t.Setenv("LEAN_FAST_CACHE_DIR", cacheDir)
	childReq := abstract.ExecRequest{
		Command: bin, Args: []string{"-test.run=^TestExecNestedCacheOperations$"},
		ExtraEnv: map[string]string{
			"LEAN_FAST_TEST_NESTED_CACHE_MARKER": marker,
			"LEAN_FAST_CACHE_DIR":                "alias",
			"LEAN_FAST_EXEC_CACHE_DIR":           "other",
		},
		CaptureOutput: true, Timeout: 10 * time.Second,
	}
	t.Run("exclusive", func(t *testing.T) {
		req := childReq
		req.Exclusive = true
		res := leanfast.Exec(ctx, abstract.Config{ProjectDir: abstract.DirPath(dir)}, req)
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("exec failed (%d): %+v\n%s%s", res.ExitCode, res.Failure, res.Stdout, res.Stderr)
		}
	})
	t.Run("shared_ram_budgeted", func(t *testing.T) {
		res := runner.Run(ctx, abstract.Config{
			ProjectDir: abstract.DirPath(dir),
			CacheDir:   abstract.DirPath(cacheDir),
		}, childReq, runner.WithLock(func(context.Context) (runner.ReleaseFunc, error) {
			lease, _, f := tickets.AcquireExec(ctx, cacheDir, 256, time.Second)
			if f != nil {
				return nil, &runner.FailureError{Failure: *f}
			}
			return func() { _ = lease.Release() }, nil
		}))
		if res.Failure != nil || res.ExitCode != 0 {
			t.Fatalf("shared runner exec failed (%d): %+v\n%s%s", res.ExitCode, res.Failure, res.Stdout, res.Stderr)
		}
		if err := runner.ProbeMemoryCap(ctx); err == nil {
			req := childReq
			req.MaxRamMiB = 256
			res = leanfast.Exec(ctx, abstract.Config{ProjectDir: abstract.DirPath(dir)}, req)
			if res.Failure != nil || res.ExitCode != 0 {
				t.Fatalf("shared leanfast.Exec failed (%d): %+v\n%s%s", res.ExitCode, res.Failure, res.Stdout, res.Stderr)
			}
		}
	})
}

func TestNestedCacheTestIgnoresInheritedEnv(t *testing.T) {
	t.Setenv("TEST_NESTED_CACHE", "1")
	if isNestedCacheTestChild(filepath.Join(t.TempDir(), "nonexistent")) {
		t.Fatal("missing marker must not trigger child mode")
	}
	marker := filepath.Join(t.TempDir(), "marker")
	if err := os.WriteFile(marker, []byte("1"), 0o600); err != nil {
		t.Fatal(err)
	}
	if isNestedCacheTestChild(marker) {
		t.Fatal("marker outside exec sentinel and cwd must not trigger child mode")
	}
}

func TestStatusReportsActiveSharedExecReservations(t *testing.T) {
	ctx := t.Context()
	tmp := t.TempDir()
	cacheDir := filepath.Join(tmp, "cache")
	if err := os.MkdirAll(cacheDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(cacheDir, tickets.HostLimitsFile),
		[]byte(`{"max_total_ram_mib": 4096, "max_concurrent_checks": 1}`), 0o600); err != nil {
		t.Fatal(err)
	}
	t.Setenv(tickets.EnvTotalRamMiB, "")
	t.Setenv(tickets.EnvMaxConcurrent, "")

	chk, _, fail := tickets.AcquireCheck(ctx, cacheDir, 512, time.Second)
	if fail != nil {
		t.Fatalf("AcquireCheck: %+v", fail)
	}
	defer chk.Release()

	ex, _, fail := tickets.AcquireExec(ctx, cacheDir, 1024, time.Second)
	if fail != nil {
		t.Fatalf("AcquireExec: %+v", fail)
	}
	defer ex.Release()

	st := leanfast.Status(ctx, abstract.Config{
		ProjectDir:  abstract.DirPath(tmp),
		CacheDir:    abstract.DirPath(cacheDir),
		DepCacheDir: abstract.DirPath(filepath.Join(tmp, "deps")),
	})
	if st.Failure != nil {
		t.Fatalf("Status: %+v", st.Failure)
	}
	if st.ActiveChecks != 1 || st.ActiveExecs != 1 || st.ReservedRamMiB != 1536 || st.ExclusiveActive {
		t.Fatalf("Status = %+v, want ActiveChecks=1 ActiveExecs=1 ReservedRamMiB=1536 ExclusiveActive=false", st)
	}
}
