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
	if err := s.PutProof(ctx, "proof1", []byte("proof-payload")); err != nil {
		t.Fatal(err)
	}
	alloc := writeModuleBundle(t, s, "ab/mod1", 8, 32*1024)
	if err := s.RegisterModule(ctx, "mod1", "ab/mod1", alloc); err != nil {
		t.Fatal(err)
	}

	stampsOnlyBytes, err := s.liveDiskBytes()
	if err != nil {
		t.Fatal(err)
	}
	modBudget := stampsOnlyBytes - alloc/2
	repMod, err := s.EnforceBudget(ctx, modBudget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(modBudget): %v", err)
	}
	if repMod.DiskBytesAfter > modBudget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d", repMod.DiskBytesAfter, modBudget)
	}
	stAfterMod, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if stAfterMod.CachedFileStamps != len(stamps) {
		t.Fatalf("CachedFileStamps = %d, want %d preserved when module eviction suffices", stAfterMod.CachedFileStamps, len(stamps))
	}

	tightBudget := int64(512 * 1024)
	if repMod.DiskBytesAfter <= tightBudget {
		t.Fatalf("test setup: DiskBytesAfter = %d, want > %d", repMod.DiskBytesAfter, tightBudget)
	}
	rep, err := s.EnforceBudget(ctx, tightBudget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(tightBudget): %v", err)
	}
	if rep.DiskBytesAfter > tightBudget {
		t.Fatalf("DiskBytesAfter = %d, want <= %d (report=%+v)", rep.DiskBytesAfter, tightBudget, rep)
	}
	st, err := s.Stats(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if st.CachedFileStamps >= len(stamps) {
		t.Fatalf("CachedFileStamps = %d, expected eviction below %d", st.CachedFileStamps, len(stamps))
	}

	alloc2 := writeModuleBundle(t, s, "cd/mod2", 2, 16*1024)
	if err := s.RegisterModule(ctx, "mod2", "cd/mod2", alloc2); err != nil {
		t.Fatal(err)
	}
	repNext, err := s.EnforceBudget(ctx, tightBudget, clk.Now())
	if err != nil {
		t.Fatalf("EnforceBudget(follow-up): %v", err)
	}
	if repNext.EvictedModules != 0 {
		t.Fatalf("follow-up check evicted new module due to zero headroom after file_stamps trim: %+v", repNext)
	}
	if ok, err := s.HasModule(ctx, "mod2"); err != nil || !ok {
		t.Fatalf("mod2 missing after follow-up EnforceBudget: ok=%v err=%v", ok, err)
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

	clk.Advance(24 * time.Hour)
	if _, _, err := s.SweepDeadWorktrees(ctx, false); err != nil {
		t.Fatalf("SweepDeadWorktrees(after max age): %v", err)
	}
	for _, dir := range liveDirs {
		if _, err := os.Stat(dir); !errors.Is(err, os.ErrNotExist) {
			t.Fatalf("live PID temp dir %s past max age was not removed: err=%v", dir, err)
		}
	}
}
