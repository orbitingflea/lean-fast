package store

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"testing"
	"time"
)

func seedBenchModules(b *testing.B, s *Store, count int, baseUnix int64) (baseModBytes int64) {
	b.Helper()
	ctx := context.Background()

	payload := makeBlob(42, 1024)
	var sampleAlloc int64

	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		b.Fatal(err)
	}
	stmt, err := tx.PrepareContext(ctx, `
		INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix)
		VALUES (?, ?, ?, ?, ?)
	`)
	if err != nil {
		_ = tx.Rollback()
		b.Fatal(err)
	}

	for shard := 0; shard < 256; shard++ {
		if err := os.MkdirAll(filepath.Join(s.ModulesDir(), fmt.Sprintf("%02x", shard)), 0o700); err != nil {
			_ = stmt.Close()
			_ = tx.Rollback()
			b.Fatal(err)
		}
	}

	for i := 0; i < count; i++ {
		key := fmt.Sprintf("%02x%062d", i%256, i)
		rel := fmt.Sprintf("%02x/%s", i%256, key)
		dir := filepath.Join(s.ModulesDir(), fmt.Sprintf("%02x", i%256), key)
		if err := os.Mkdir(dir, 0o700); err != nil {
			_ = stmt.Close()
			_ = tx.Rollback()
			b.Fatal(err)
		}
		for _, name := range []string{"module.olean", "module.ilean", "module.c"} {
			if err := os.WriteFile(filepath.Join(dir, name), payload, 0o600); err != nil {
				_ = stmt.Close()
				_ = tx.Rollback()
				b.Fatal(err)
			}
		}
		if sampleAlloc == 0 {
			alloc, aerr := ComputeAllocBytes(dir)
			if aerr != nil {
				_ = stmt.Close()
				_ = tx.Rollback()
				b.Fatal(aerr)
			}
			sampleAlloc = alloc
		}
		ts := baseUnix + int64(i) + 1
		if _, err := stmt.ExecContext(ctx, key, rel, sampleAlloc, ts, ts); err != nil {
			_ = stmt.Close()
			_ = tx.Rollback()
			b.Fatal(err)
		}
	}
	if err := stmt.Close(); err != nil {
		_ = tx.Rollback()
		b.Fatal(err)
	}
	if err := tx.Commit(); err != nil {
		b.Fatal(err)
	}
	if _, err := s.walCheckpointTruncate(ctx); err != nil {
		b.Fatal(err)
	}

	_, modBytes, err := s.measureLiveDiskSplit()
	if err != nil {
		b.Fatal(err)
	}
	return modBytes
}

func BenchmarkEnforceBudget(b *testing.B) {
	ctx := context.Background()
	const baseUnix = int64(1_700_000_000)

	for _, count := range []int{1000, 10000} {
		label := fmt.Sprintf("%dk", count/1000)
		b.Run(label, func(b *testing.B) {
			clk := newFakeClock(baseUnix + int64(count) + 100)
			s, err := Open(b.TempDir(), WithNow(clk.Now))
			if err != nil {
				b.Fatal(err)
			}
			defer func() { _ = s.Close() }()

			baseModBytes := seedBenchModules(b, s, count, baseUnix)
			dbBytes, err := s.dbDiskBytes()
			if err != nil {
				b.Fatal(err)
			}
			comfortableBudget := (dbBytes + baseModBytes) * 2
			if comfortableBudget < 64<<20 {
				comfortableBudget = 64 << 20
			}

			warmupNow := clk.Now()
			if rep, err := s.EnforceBudget(ctx, comfortableBudget, warmupNow); err != nil || rep.EvictedCount != 0 {
				b.Fatalf("warmup EnforceBudget: rep=%+v err=%v", rep, err)
			}

			b.Run("under_budget", func(b *testing.B) {
				checkNow := warmupNow.Add(5 * time.Minute)
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					rep, err := s.EnforceBudget(ctx, comfortableBudget, checkNow)
					if err != nil {
						b.Fatal(err)
					}
					if rep.EvictedCount != 0 || rep.DiskBytesAfter <= 0 {
						b.Fatalf("unexpected report: %+v", rep)
					}
				}
			})

			b.Run("disabled", func(b *testing.B) {
				checkNow := warmupNow.Add(5 * time.Minute)
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					rep, err := s.EnforceBudget(ctx, 0, checkNow)
					if err != nil {
						b.Fatal(err)
					}
					if rep.EvictedCount != 0 {
						b.Fatalf("unexpected eviction when disabled: %+v", rep)
					}
				}
			})

			b.Run("just_exceeded", func(b *testing.B) {
				extraPayload := makeBlob(99, 64*1024)
				checkNow := warmupNow.Add(5 * time.Minute)
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					b.StopTimer()
					key := fmt.Sprintf("extra-%08d", i)
					rel := fmt.Sprintf("00/%s", key)
					dir := filepath.Join(s.ModulesDir(), "00", key)
					if err := os.MkdirAll(dir, 0o700); err != nil {
						b.Fatal(err)
					}
					if err := os.WriteFile(filepath.Join(dir, "module.olean"), extraPayload, 0o600); err != nil {
						b.Fatal(err)
					}
					extraAlloc, err := ComputeAllocBytes(dir)
					if err != nil {
						b.Fatal(err)
					}
					oldTS := baseUnix - int64(i) - 10
					if _, err := s.writeDB.ExecContext(ctx, `
						INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix)
						VALUES (?, ?, ?, ?, ?)
					`, key, rel, extraAlloc, oldTS, oldTS); err != nil {
						b.Fatal(err)
					}
					if _, err := s.walCheckpointTruncate(ctx); err != nil {
						b.Fatal(err)
					}
					curDB, err := s.dbDiskBytes()
					if err != nil {
						b.Fatal(err)
					}
					budget := curDB + baseModBytes + extraAlloc/2
					b.StartTimer()

					rep, err := s.EnforceBudget(ctx, budget, checkNow)

					b.StopTimer()
					if err != nil {
						b.Fatal(err)
					}
					if rep.EvictedModules != 1 || rep.DiskBytesAfter > budget {
						b.Fatalf("just_exceeded unexpected report: %+v (budget=%d)", rep, budget)
					}
				}
			})

			b.Run("just_exceeded_with_prepare", func(b *testing.B) {
				extraPayload := makeBlob(101, 64*1024)
				checkNow := warmupNow.Add(5 * time.Minute)
				prepOpts := BudgetOptions{
					PrepareModuleEviction: func(context.Context) bool { return true },
				}
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					b.StopTimer()
					key := fmt.Sprintf("extra-prep-%08d", i)
					rel := fmt.Sprintf("00/%s", key)
					dir := filepath.Join(s.ModulesDir(), "00", key)
					if err := os.MkdirAll(dir, 0o700); err != nil {
						b.Fatal(err)
					}
					if err := os.WriteFile(filepath.Join(dir, "module.olean"), extraPayload, 0o600); err != nil {
						b.Fatal(err)
					}
					extraAlloc, err := ComputeAllocBytes(dir)
					if err != nil {
						b.Fatal(err)
					}
					oldTS := baseUnix - int64(i) - 10
					if _, err := s.writeDB.ExecContext(ctx, `
						INSERT INTO modules (key, rel_dir, alloc_bytes, last_used_unix, created_unix)
						VALUES (?, ?, ?, ?, ?)
					`, key, rel, extraAlloc, oldTS, oldTS); err != nil {
						b.Fatal(err)
					}
					if _, err := s.walCheckpointTruncate(ctx); err != nil {
						b.Fatal(err)
					}
					curDB, err := s.dbDiskBytes()
					if err != nil {
						b.Fatal(err)
					}
					budget := curDB + baseModBytes + extraAlloc/2
					b.StartTimer()

					rep, err := s.EnforceBudgetWithOptions(ctx, budget, checkNow, prepOpts)

					b.StopTimer()
					if err != nil {
						b.Fatal(err)
					}
					if rep.EvictedModules != 1 || rep.DiskBytesAfter > budget {
						b.Fatalf("just_exceeded_with_prepare unexpected report: %+v (budget=%d)", rep, budget)
					}
				}
			})
		})
	}
}
