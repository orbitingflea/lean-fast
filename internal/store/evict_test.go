package store

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestEnforceBudgetEvictsFileStampsToMeetBudget(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(1_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithTouchInterval(0))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	pad := `["` + strings.Repeat("Mod", 200) + `"]`
	stamps := make([]FileStamp, 2500)
	for i := range stamps {
		stamps[i] = FileStamp{
			Path:        fmt.Sprintf("/proj/src/Mod%05d.lean", i),
			SizeBytes:   128,
			MtimeNS:     int64(i + 1),
			Ino:         uint64(i + 1),
			SHA256:      make([]byte, 32),
			ImportsJSON: pad,
		}
	}
	if err := s.UpsertFileStamps(ctx, stamps); err != nil {
		t.Fatal(err)
	}

	clk.Advance(time.Hour)
	if err := s.PutProof(ctx, "fresh-proof", []byte("proof-payload")); err != nil {
		t.Fatal(err)
	}
	alloc := writeModuleBundle(t, s, "ab/fresh-mod", 2, 4096)
	if err := s.RegisterModule(ctx, "fresh-mod", "ab/fresh-mod", alloc); err != nil {
		t.Fatal(err)
	}

	before, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	budget := int64(512 * 1024)
	if before <= budget {
		t.Fatalf("test setup: liveDiskBytes = %d, want > %d", before, budget)
	}

	rep, err := s.EnforceBudget(ctx, budget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget: %v", err)
	}
	if rep.DiskBytesAfter > budget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d (report=%+v)", rep.DiskBytesAfter, budget, rep)
	}
	if rep.EvictedModules != 0 || rep.EvictedProofs != 0 {
		t.Fatalf("fresh module/proof evicted instead of older file_stamps: %+v", rep)
	}
	if _, hit, err := s.GetProof(ctx, "fresh-proof"); err != nil || !hit {
		t.Fatalf("fresh-proof missing after budget enforcement: hit=%v err=%v", hit, err)
	}
	if ok, err := s.HasModule(ctx, "fresh-mod"); err != nil || !ok {
		t.Fatalf("fresh-mod missing after budget enforcement: ok=%v err=%v", ok, err)
	}
	st, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.CachedFileStamps >= len(stamps) {
		t.Fatalf("CachedFileStamps = %d, expected eviction below %d", st.CachedFileStamps, len(stamps))
	}

	clk.Advance(time.Hour)
	if err := s.UpsertFileStamps(ctx, stamps); err != nil {
		t.Fatal(err)
	}
	tightBudget := int64(256 * 1024)
	rep2, err := s.EnforceBudget(ctx, tightBudget, clk.Now())
	if err != nil {
		t.Fatalf("second EnforceBudget: %v", err)
	}
	if rep2.DiskBytesAfter > tightBudget {
		t.Fatalf("second DiskBytesAfter = %d, want <= %d (report=%+v)", rep2.DiskBytesAfter, tightBudget, rep2)
	}
}

func TestSweepDeadWorktreesSkipsLivePIDTempDirs(t *testing.T) {
	ctx := context.Background()
	clk := newFakeClock(2_000_000)
	s, err := Open(t.TempDir(), WithNow(clk.Now), WithOrphanTempGrace(time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = s.Close() }()

	cmd := exec.Command("true")
	if err := cmd.Run(); err != nil {
		t.Fatalf("run true for dead pid: %v", err)
	}
	deadPID := cmd.Process.Pid
	livePID := os.Getpid()

	liveDirs := []string{
		filepath.Join(s.ModulesDir(), fmt.Sprintf("tmp.%d.1", livePID)),
		filepath.Join(s.WorktreesDir(), fmt.Sprintf("run.%d.2", livePID)),
		filepath.Join(s.ModulesDir(), fmt.Sprintf("tmp.del.%d.3", livePID)),
	}
	deadDirs := []string{
		filepath.Join(s.ModulesDir(), fmt.Sprintf("tmp.%d.1", deadPID)),
		filepath.Join(s.WorktreesDir(), fmt.Sprintf("run.%d.2", deadPID)),
		filepath.Join(s.ModulesDir(), fmt.Sprintf("tmp.del.%d.3", deadPID)),
		filepath.Join(s.CacheDir(), "tmp.stale"),
	}

	oldTime := clk.Now().Add(-2 * time.Hour)
	for _, dir := range append(append([]string(nil), liveDirs...), deadDirs...) {
		if err := os.MkdirAll(dir, 0o700); err != nil {
			t.Fatal(err)
		}
		f := filepath.Join(dir, "artifact.tmp")
		if err := os.WriteFile(f, []byte("data"), 0o600); err != nil {
			t.Fatal(err)
		}
		_ = os.Chtimes(f, oldTime, oldTime)
		_ = os.Chtimes(dir, oldTime, oldTime)
	}

	if _, _, err := s.SweepDeadWorktrees(ctx, false); err != nil {
		t.Fatalf("SweepDeadWorktrees: %v", err)
	}

	for _, dir := range liveDirs {
		if _, err := os.Stat(dir); err != nil {
			t.Fatalf("live PID temp dir %s was removed: %v", dir, err)
		}
	}
	for _, dir := range deadDirs {
		if _, err := os.Stat(dir); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("dead/stale temp dir %s was not removed: err=%v", dir, err)
		}
	}
}
