//go:build formal

package leanfast

import (
	"context"
	"os"
	"path/filepath"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/runner"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/tickets"
)

func clearRootHostEnv(t *testing.T) {
	t.Helper()
	t.Setenv(tickets.EnvCacheDiskMiB, "")
	t.Setenv(tickets.EnvTotalRamMiB, "")
	t.Setenv(tickets.EnvMaxConcurrent, "")
	t.Setenv(tickets.EnvDynamicRamMultiplier, "")
	t.Setenv(runner.SentinelEnvVar, "")
}

// TestFormalReadOnlyAndTopLevelContracts exhaustively verifies I9 top-level API
// invariants across Status, Clean (DryRun & real), Check, Exec, and FetchDeps:
//   - Status and Clean(DryRun=true) create ZERO files or directories on nonexistent
//     cache/dep paths and succeed cleanly on quiescent 0500 read-only cache trees.
//   - All 5 entrypoints fail fast with ErrInvalidInput on nil ctx, negative
//     MaxQueueWait, and NUL-byte config paths.
//   - Exec rejects nested calls via LEAN_FAST_IN_EXEC=1 before touching CacheDir.
func TestFormalReadOnlyAndTopLevelContracts(t *testing.T) {
	clearRootHostEnv(t)

	// 1. Nonexistent CacheDir and DepCacheDir: Status and Clean(DryRun) must NOT create them.
	root := t.TempDir()
	missingCache := filepath.Join(root, "absent-cache")
	missingDep := filepath.Join(root, "absent-dep")
	missingCfg := abstract.Config{
		CacheDir:    abstract.DirPath(missingCache),
		DepCacheDir: abstract.DirPath(missingDep),
	}

	stRes := Status(context.Background(), missingCfg)
	if stRes.Failure != nil {
		t.Fatalf("I9 violation: Status on absent cache failed: %+v", stRes.Failure)
	}
	for _, p := range []string{missingCache, missingDep} {
		if _, err := os.Lstat(p); !os.IsNotExist(err) {
			t.Fatalf("I9 violation: Status created absent directory %q", p)
		}
	}

	clRes := Clean(context.Background(), missingCfg, abstract.CleanRequest{
		RemoveProofs:        true,
		RemoveModules:       true,
		RemoveDeadWorktrees: true,
		CompactStorage:      true,
		TrimDepCacheToMiB:   1,
		DryRun:              true,
	})
	if clRes.Failure != nil || clRes.FilesRemoved != 0 || clRes.ReclaimedMiB != 0 {
		t.Fatalf("I9 violation: Clean(DryRun) on absent cache failed: %+v", clRes)
	}
	for _, p := range []string{missingCache, missingDep} {
		if _, err := os.Lstat(p); !os.IsNotExist(err) {
			t.Fatalf("I9 violation: Clean(DryRun) created absent directory %q", p)
		}
	}

	// Real Clean on absent dirs must also be a zero-write no-op (not creating cacheDir/tickets).
	realMissingClean := Clean(context.Background(), missingCfg, abstract.CleanRequest{
		RemoveProofs:  true,
		RemoveModules: true,
	})
	if realMissingClean.Failure != nil {
		t.Fatalf("I9 violation: Clean on absent cache failed: %+v", realMissingClean.Failure)
	}
	if _, err := os.Lstat(missingCache); !os.IsNotExist(err) {
		t.Fatalf("I9 violation: Clean created absent cacheDir %q", missingCache)
	}

	// 2. Quiescent 0500 read-only cache tree: Status and Clean(DryRun) must succeed with zero writes.
	roCache := filepath.Join(root, "ro-cache")
	st, err := store.Open(roCache)
	if err != nil {
		t.Fatal(err)
	}
	if err := st.PutProof(context.Background(), "k1", []byte("payload")); err != nil {
		t.Fatal(err)
	}
	if err := st.Close(); err != nil {
		t.Fatal(err)
	}
	// Ensure no pending WAL/SHM sidecars so quiescent read-only mode is exercised.
	for _, sidecar := range []string{"cache.sqlite-wal", "cache.sqlite-shm"} {
		_ = os.Remove(filepath.Join(roCache, sidecar))
	}
	if err := os.Chmod(filepath.Join(roCache, store.DBFileName), 0o400); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(roCache, 0o500); err != nil {
		t.Fatal(err)
	}
	defer func() {
		_ = os.Chmod(roCache, 0o700)
		_ = os.Chmod(filepath.Join(roCache, store.DBFileName), 0o600)
	}()

	roCfg := abstract.Config{
		CacheDir:    abstract.DirPath(roCache),
		DepCacheDir: abstract.DirPath(missingDep),
	}
	roStatus := Status(context.Background(), roCfg)
	if roStatus.Failure != nil || roStatus.CachedProofs != 1 {
		t.Fatalf("I9 violation: Status on 0500 quiescent cache failed: %+v", roStatus)
	}
	roDryClean := Clean(context.Background(), roCfg, abstract.CleanRequest{
		RemoveProofs: true,
		DryRun:       true,
	})
	if roDryClean.Failure != nil {
		t.Fatalf("I9 violation: Clean(DryRun) on 0500 quiescent cache failed: %+v", roDryClean.Failure)
	}

	// 3. Exhaustive fail-fast input boundary across all 5 exported API entrypoints.
	badCfgs := []struct {
		name string
		ctx  context.Context
		cfg  abstract.Config
	}{
		{"nil_ctx", nil, abstract.Config{ProjectDir: abstract.DirPath(root), CacheDir: abstract.DirPath(missingCache)}},
		{"neg_queue_wait", context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root), CacheDir: abstract.DirPath(missingCache), MaxQueueWait: -time.Millisecond}},
		{"nul_cache_dir", context.Background(), abstract.Config{ProjectDir: abstract.DirPath(root), CacheDir: abstract.DirPath(missingCache + "\x00")}},
	}
	for _, bc := range badCfgs {
		if r := Check(bc.ctx, bc.cfg, abstract.CheckRequest{CheckAll: true}); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("I9 violation: Check(%s) got %+v want ErrInvalidInput", bc.name, r.Failure)
		}
		if r := Exec(bc.ctx, bc.cfg, abstract.ExecRequest{Command: "true"}); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("I9 violation: Exec(%s) got %+v want ErrInvalidInput", bc.name, r.Failure)
		}
		if r := FetchDeps(bc.ctx, bc.cfg, abstract.FetchDepsRequest{DryRun: true}); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("I9 violation: FetchDeps(%s) got %+v want ErrInvalidInput", bc.name, r.Failure)
		}
		if r := Status(bc.ctx, bc.cfg); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("I9 violation: Status(%s) got %+v want ErrInvalidInput", bc.name, r.Failure)
		}
		if r := Clean(bc.ctx, bc.cfg, abstract.CleanRequest{RemoveProofs: true, DryRun: true}); r.Failure == nil || r.Failure.Kind != abstract.ErrInvalidInput {
			t.Fatalf("I9 violation: Clean(%s) got %+v want ErrInvalidInput", bc.name, r.Failure)
		}
	}

	// 4. Top-level Exec rejects nested invocation before touching broken host.json or CacheDir.
	t.Setenv(runner.SentinelEnvVar, "1")
	badHostCache := t.TempDir()
	if err := os.WriteFile(filepath.Join(badHostCache, tickets.HostLimitsFile), []byte("{invalid"), 0o600); err != nil {
		t.Fatal(err)
	}
	nestedRes := Exec(context.Background(), abstract.Config{CacheDir: abstract.DirPath(badHostCache)}, abstract.ExecRequest{Command: "true"})
	if nestedRes.Failure == nil || nestedRes.Failure.Kind != abstract.ErrRecursiveExec || nestedRes.ExitCode != 2 {
		t.Fatalf("I9 violation: nested Exec did not fail fast with ErrRecursiveExec before reading host.json: %+v", nestedRes)
	}

	t.Logf("I9 verified read-only 0500/absent cache guarantees, %d fail-fast config cases across 5 APIs, and nested Exec pre-flight", len(badCfgs))
}
