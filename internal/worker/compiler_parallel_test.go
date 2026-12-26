package worker

import (
	"context"
	"errors"
	"io"
	"path/filepath"
	"runtime"
	"strings"
	"sync/atomic"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func TestWorkerCCompileJobsBound(t *testing.T) {
	prev := runtime.GOMAXPROCS(0)
	defer runtime.GOMAXPROCS(prev)

	for _, procs := range []int{1, 2, 4, 16} {
		runtime.GOMAXPROCS(procs)
		for _, n := range []int{0, 1, 2, 4, 7, 32} {
			got := workerCCompileJobs(n)
			if got < 1 {
				t.Fatalf("workerCCompileJobs(%d) with GOMAXPROCS=%d = %d, want >= 1", n, procs, got)
			}
			if got > maxParallelCJobs {
				t.Fatalf("workerCCompileJobs(%d) with GOMAXPROCS=%d = %d, exceeds cap %d", n, procs, got, maxParallelCJobs)
			}
			if n >= 1 && got > n {
				t.Fatalf("workerCCompileJobs(%d) with GOMAXPROCS=%d = %d, exceeds n", n, procs, got)
			}
			if got > procs {
				t.Fatalf("workerCCompileJobs(%d) with GOMAXPROCS=%d = %d, exceeds GOMAXPROCS", n, procs, got)
			}
		}
	}
}

func TestCompileWorkerCFilesFixedErrorOrder(t *testing.T) {
	tc := toolchain.Toolchain{
		RawID:     "fake/lean4:test",
		Sanitized: "fake--lean4---test",
		Digest:    fsutil.Hash256{1, 2, 3},
		Sysroot:   toolchain.SysrootDir(t.TempDir()),
	}
	buildDir := t.TempDir()
	cFiles := []string{
		filepath.Join(buildDir, "a.c"),
		filepath.Join(buildDir, "b.c"),
		filepath.Join(buildDir, "c.c"),
		filepath.Join(buildDir, "d.c"),
	}

	t.Run("later index fails first, earlier real error still wins in fixed order", func(t *testing.T) {
		if runtime.GOOS == "windows" {
			t.Skip("non-windows cancellation classification")
		}
		dFailed := make(chan struct{})
		aStarted := make(chan struct{})
		bStarted := make(chan struct{})
		cStarted := make(chan struct{})
		var aCanceled atomic.Bool

		runner := func(ctx context.Context, _ string, args []string, _ string, _ []string, out io.Writer) error {
			base := filepath.Base(args[2])
			switch base {
			case "a.c":
				close(aStarted)
				<-ctx.Done()
				aCanceled.Store(true)
				return ctx.Err()
			case "c.c":
				close(cStarted)
				<-ctx.Done()
				return ctx.Err()
			case "d.c":
				<-aStarted
				<-bStarted
				<-cStarted
				_, _ = io.WriteString(out, "err-from-d\n")
				close(dFailed)
				return errors.New("exit status 1")
			case "b.c":
				close(bStarted)
				<-dFailed
				<-ctx.Done()
				_, _ = io.WriteString(out, "err-from-b\n")
				return errors.New("exit status 1")
			default:
				return nil
			}
		}

		_, err := compileWorkerCFiles(context.Background(), tc, buildDir, nil, cFiles, 4, runner)
		if err == nil {
			t.Fatal("expected compile error")
		}
		if !aCanceled.Load() {
			t.Fatal("expected sibling a.c to be canceled")
		}
		if !strings.Contains(err.Error(), "b.c") || !strings.Contains(err.Error(), "err-from-b") {
			t.Fatalf("expected deterministic lowest-index error b.c, got: %v", err)
		}
	})

	t.Run("later index fails and earlier healthy sibling is canceled", func(t *testing.T) {
		aStarted := make(chan struct{})
		runner := func(ctx context.Context, _ string, args []string, _ string, _ []string, out io.Writer) error {
			base := filepath.Base(args[2])
			switch base {
			case "a.c":
				close(aStarted)
				<-ctx.Done()
				return ctx.Err()
			case "d.c":
				<-aStarted
				_, _ = io.WriteString(out, "only-d-failed\n")
				return errors.New("exit status 1")
			default:
				<-ctx.Done()
				return ctx.Err()
			}
		}

		_, err := compileWorkerCFiles(context.Background(), tc, buildDir, nil, cFiles, 4, runner)
		if err == nil {
			t.Fatal("expected compile error")
		}
		if !strings.Contains(err.Error(), "d.c") || !strings.Contains(err.Error(), "only-d-failed") {
			t.Fatalf("expected primary error d.c rather than canceled sibling, got: %v", err)
		}
	})

	t.Run("pre-canceled parent context invokes no jobs", func(t *testing.T) {
		var calls atomic.Int32
		runner := func(_ context.Context, _ string, _ []string, _ string, _ []string, _ io.Writer) error {
			calls.Add(1)
			return nil
		}
		ctx, cancel := context.WithCancel(context.Background())
		cancel()
		_, err := compileWorkerCFiles(ctx, tc, buildDir, nil, cFiles, 4, runner)
		if !errors.Is(err, context.Canceled) {
			t.Fatalf("expected context.Canceled, got: %v", err)
		}
		if got := calls.Load(); got != 0 {
			t.Fatalf("expected 0 runner calls on pre-canceled context, got %d", got)
		}
	})
}
