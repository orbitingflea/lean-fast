//go:build unix

package worker

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

func makeFakeWorkerToolchain(t *testing.T, leancScript string) toolchain.Toolchain {
	t.Helper()
	sysroot := t.TempDir()
	binDir := filepath.Join(sysroot, "bin")
	if err := os.MkdirAll(binDir, 0o700); err != nil {
		t.Fatal(err)
	}
	leanScript := `#!/bin/sh
set -eu
out_o=""
out_c=""
while [ $# -gt 0 ]; do
  case "$1" in
    -o) out_o="$2"; shift 2 ;;
    -c) out_c="$2"; shift 2 ;;
    *) shift ;;
  esac
done
if [ -n "$out_o" ]; then : > "$out_o"; fi
if [ -n "$out_c" ]; then printf '/* fake */\n' > "$out_c"; fi
`
	if err := os.WriteFile(filepath.Join(binDir, "lean"), []byte(leanScript), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(binDir, "leanc"), []byte(leancScript), 0o700); err != nil {
		t.Fatal(err)
	}
	return toolchain.Toolchain{
		RawID:     "fake/lean4:test",
		Sanitized: "fake--lean4---test",
		Digest:    fsutil.Hash256{9, 8, 7},
		Sysroot:   toolchain.SysrootDir(sysroot),
	}
}

func TestEnsureWorkerBinaryParallelCCompileBoundedAndCanonicalLink(t *testing.T) {
	prev := runtime.GOMAXPROCS(16)
	defer runtime.GOMAXPROCS(prev)

	stateDir := t.TempDir()
	lockDir := filepath.Join(stateDir, "lock")
	activeFile := filepath.Join(stateDir, "active")
	maxFile := filepath.Join(stateDir, "max")
	compileLog := filepath.Join(stateDir, "compiles.log")
	linkLog := filepath.Join(stateDir, "link.log")

	leancScript := fmt.Sprintf(`#!/bin/sh
set -eu
lock_dir=%s
active_file=%s
max_file=%s
compile_log=%s
link_log=%s

acquire() {
  while ! mkdir "$lock_dir" 2>/dev/null; do
    sleep 0.005
  done
}
release() {
  rmdir "$lock_dir" 2>/dev/null || true
}

is_compile=0
out_path=""
src_path=""
prev=""
for arg in "$@"; do
  if [ "$arg" = "-c" ]; then
    is_compile=1
  fi
  if [ "$prev" = "-o" ]; then
    out_path="$arg"
  fi
  case "$arg" in
    *.c) src_path="$arg" ;;
  esac
  prev="$arg"
done

if [ "$is_compile" -eq 1 ]; then
  acquire
  cur=$(cat "$active_file" 2>/dev/null || echo 0)
  cur=$((cur + 1))
  printf '%%s\n' "$cur" > "$active_file"
  mx=$(cat "$max_file" 2>/dev/null || echo 0)
  if [ "$cur" -gt "$mx" ]; then
    printf '%%s\n' "$cur" > "$max_file"
  fi
  release

  sleep 0.12
  printf 'obj:%%s\n' "$src_path" > "$out_path"

  acquire
  cur=$(cat "$active_file" 2>/dev/null || echo 1)
  cur=$((cur - 1))
  printf '%%s\n' "$cur" > "$active_file"
  printf '%%s\n' "$*" >> "$compile_log"
  release
  exit 0
fi

for arg in "$@"; do
  case "$arg" in
    *.o)
      if [ ! -f "$arg" ]; then
        printf 'missing object %%s\n' "$arg" >&2
        exit 2
      fi
      ;;
  esac
done
printf '%%s\n' "$*" >> "$link_log"
printf '#!/bin/sh\nexit 0\n' > "$out_path"
`, shSingleQuote(lockDir), shSingleQuote(activeFile), shSingleQuote(maxFile), shSingleQuote(compileLog), shSingleQuote(linkLog))

	tc := makeFakeWorkerToolchain(t, leancScript)
	cacheDir := t.TempDir()
	binPath, err := EnsureWorkerBinary(context.Background(), cacheDir, tc)
	if err != nil {
		t.Fatalf("EnsureWorkerBinary: %v", err)
	}
	if !fsutil.IsExecutableFile(binPath) {
		t.Fatalf("worker binary not executable: %s", binPath)
	}

	rawMax, err := os.ReadFile(maxFile)
	if err != nil {
		t.Fatalf("read max concurrency: %v", err)
	}
	maxConc, err := strconv.Atoi(strings.TrimSpace(string(rawMax)))
	if err != nil {
		t.Fatalf("parse max concurrency %q: %v", string(rawMax), err)
	}
	if maxConc < 2 || maxConc > maxParallelCJobs {
		t.Fatalf("observed concurrency = %d, want in [2, %d]", maxConc, maxParallelCJobs)
	}

	rawCompiles, err := os.ReadFile(compileLog)
	if err != nil {
		t.Fatalf("read compile log: %v", err)
	}
	compileLines := strings.Split(strings.TrimSpace(string(rawCompiles)), "\n")
	wantCFiles := len(workerModuleOrder) + 1
	if len(compileLines) != wantCFiles {
		t.Fatalf("expected %d compile invocations, got %d:\n%s", wantCFiles, len(compileLines), string(rawCompiles))
	}
	for _, line := range compileLines {
		if !strings.HasPrefix(line, "-O3 -c ") {
			t.Fatalf("expected compile invocation to start with '-O3 -c ', got: %q", line)
		}
	}

	rawLink, err := os.ReadFile(linkLog)
	if err != nil {
		t.Fatalf("read link log: %v", err)
	}
	linkLines := strings.Split(strings.TrimSpace(string(rawLink)), "\n")
	if len(linkLines) != 1 {
		t.Fatalf("expected 1 link invocation, got %d:\n%s", len(linkLines), string(rawLink))
	}
	linkFields := strings.Fields(linkLines[0])
	wantObjSuffixes := make([]string, 0, wantCFiles)
	wantObjSuffixes = append(wantObjSuffixes, "/worker_io.o")
	for _, mod := range workerModuleOrder {
		wantObjSuffixes = append(wantObjSuffixes, "/Worker/"+mod+".o")
	}
	if len(linkFields) < len(wantObjSuffixes) {
		t.Fatalf("link args too short: %v", linkFields)
	}
	for i, suffix := range wantObjSuffixes {
		if !strings.HasSuffix(filepath.ToSlash(linkFields[i]), suffix) {
			t.Fatalf("link object[%d] = %q, want suffix %q", i, linkFields[i], suffix)
		}
	}

	entries, err := os.ReadDir(filepath.Dir(binPath))
	if err != nil {
		t.Fatalf("readdir tcDir: %v", err)
	}
	for _, entry := range entries {
		if strings.HasPrefix(entry.Name(), ".build-worker-") {
			t.Fatalf("leftover temp build dir: %s", entry.Name())
		}
	}
}

func TestEnsureWorkerBinaryCancelsSiblingsAndWaitsBeforeCleanup(t *testing.T) {
	prev := runtime.GOMAXPROCS(4)
	defer runtime.GOMAXPROCS(prev)

	stateDir := t.TempDir()
	startedDir := filepath.Join(stateDir, "started")
	pidDir := filepath.Join(stateDir, "pids")
	postMarker := filepath.Join(stateDir, "leaked-after-cancel")
	if err := os.MkdirAll(startedDir, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(pidDir, 0o700); err != nil {
		t.Fatal(err)
	}

	leancScript := fmt.Sprintf(`#!/bin/sh
set -eu
started_dir=%s
pid_dir=%s
post_marker=%s

src=""
for arg in "$@"; do
  case "$arg" in
    *.c) src="$arg" ;;
  esac
done
base=$(basename "$src")

if [ "$base" = "Main.c" ]; then
  i=0
  while [ "$i" -lt 200 ]; do
    if [ -n "$(ls -A "$started_dir" 2>/dev/null)" ]; then
      break
    fi
    sleep 0.01
    i=$((i + 1))
  done
  printf 'fatal error in Main.c\n' >&2
  exit 1
fi

sh -c 'printf "%%s\n" "$$" > "$1/$2.tmp" && mv "$1/$2.tmp" "$1/$2.pid" && : > "$3/$2.started" && sleep 30 && : > "$4"' _ "$pid_dir" "$base" "$started_dir" "$post_marker" &
wait $!
`, shSingleQuote(startedDir), shSingleQuote(pidDir), shSingleQuote(postMarker))

	tc := makeFakeWorkerToolchain(t, leancScript)
	cacheDir := t.TempDir()
	start := time.Now()
	_, err := EnsureWorkerBinary(context.Background(), cacheDir, tc)
	elapsed := time.Since(start)
	if err == nil {
		t.Fatal("expected EnsureWorkerBinary to fail")
	}
	if elapsed > 5*time.Second {
		t.Fatalf("EnsureWorkerBinary took %v to cancel slow siblings, want < 5s", elapsed)
	}
	if !strings.Contains(err.Error(), "Worker/Main.c") || !strings.Contains(err.Error(), "fatal error in Main.c") {
		t.Fatalf("expected primary Worker/Main.c error, got: %v", err)
	}

	pidFiles, err := os.ReadDir(pidDir)
	if err != nil {
		t.Fatalf("readdir pidDir: %v", err)
	}
	checkedPIDs := 0
	for _, pf := range pidFiles {
		if !strings.HasSuffix(pf.Name(), ".pid") {
			continue
		}
		raw, rErr := os.ReadFile(filepath.Join(pidDir, pf.Name()))
		if rErr != nil {
			t.Fatalf("read pid file %s: %v", pf.Name(), rErr)
		}
		pid, pErr := strconv.Atoi(strings.TrimSpace(string(raw)))
		if pErr != nil {
			t.Fatalf("parse pid %q: %v", string(raw), pErr)
		}
		checkedPIDs++
		deadline := time.Now().Add(2 * time.Second)
		for time.Now().Before(deadline) && workerTestProcessAlive(pid) {
			time.Sleep(15 * time.Millisecond)
		}
		if workerTestProcessAlive(pid) {
			_ = syscall.Kill(pid, syscall.SIGKILL)
			t.Fatalf("grandchild pid %d (%s) still alive after EnsureWorkerBinary returned", pid, pf.Name())
		}
	}
	if checkedPIDs == 0 {
		t.Fatal("expected at least one sibling grandchild to have started before cancellation")
	}

	key, err := workerBuildKey(tc)
	if err != nil {
		t.Fatal(err)
	}
	tcDir := filepath.Join(cacheDir, "toolchains", key)
	entries, err := os.ReadDir(tcDir)
	if err != nil {
		t.Fatalf("readdir tcDir: %v", err)
	}
	for _, entry := range entries {
		if strings.HasPrefix(entry.Name(), ".build-worker-") {
			t.Fatalf("temp build dir leaked after error: %s", entry.Name())
		}
	}
	if _, statErr := os.Stat(postMarker); !errors.Is(statErr, os.ErrNotExist) {
		t.Fatalf("canceled grandchild wrote post-cancel marker: %v", statErr)
	}
}

func workerTestProcessAlive(pid int) bool {
	if runtime.GOOS == "linux" {
		data, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
		if err != nil {
			return false
		}
		if idx := strings.LastIndexByte(string(data), ')'); idx >= 0 && idx+2 < len(data) {
			if data[idx+2] == 'Z' || data[idx+2] == 'X' {
				return false
			}
		}
		return true
	}
	return !errors.Is(syscall.Kill(pid, 0), syscall.ESRCH)
}
