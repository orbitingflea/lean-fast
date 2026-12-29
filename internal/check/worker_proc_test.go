package check

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"sync/atomic"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

func TestModuleTimeoutWithDetachedOutputPipes(t *testing.T) {
	if _, err := exec.LookPath("setsid"); err != nil {
		t.Skip("setsid unavailable")
	}
	proj, cache, env := makeFakeProject(t, map[string]string{"Demo/A.lean": "def a := 1\n"})
	bin := filepath.Join(proj, "worker")
	script := `#!/bin/sh
setsid -f sh -c '
  echo detached > detached
  i=0
  while test -f worker && test $i -lt 100; do
    sleep 0.05
    i=$((i + 1))
  done
  echo done > done
' 3>&- </dev/null || exit 1
echo ready > ready
exec sleep 30
`
	if err := os.WriteFile(bin, []byte(script), 0700); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 15*time.Second)
	defer cancel()
	var firedAt atomic.Int64
	res := Check(ctx,
		abstract.Config{ProjectDir: abstract.DirPath(proj), CacheDir: abstract.DirPath(cache)},
		abstract.CheckRequest{Targets: []abstract.FilePath{"Demo/A.lean"}, ModuleTimeout: 50 * time.Millisecond, SkipReverseDeps: true},
		WithBaseEnv(env), withWorkerBinary(bin), withTimeoutAfterFiles(&firedAt, filepath.Join(proj, "ready"), filepath.Join(proj, "detached")),
	)
	elapsed := time.Since(time.Unix(0, firedAt.Load()))
	if err := os.Remove(bin); err != nil {
		t.Fatal(err)
	}
	if firedAt.Load() == 0 || res.Failure == nil || res.Failure.Kind != abstract.ErrTimedOut {
		t.Fatalf("expected module timeout after detached child started, got %+v", res)
	}
	if !waitForFiles(ctx, nil, filepath.Join(proj, "done")) {
		t.Fatal("detached process did not finish")
	}
	if elapsed > 2*time.Second {
		t.Fatalf("worker output pipes delayed timeout by %s", elapsed)
	}
}
