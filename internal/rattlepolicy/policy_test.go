//go:build linux && amd64

package rattlepolicy

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
	"testing"
)

func TestEmbeddedBinaryDigestMatchesManifest(t *testing.T) {
	actual, expected := BinarySHA256()
	if expected == "" || actual != expected {
		t.Fatalf("embedded Rattle binary digest mismatch: got %q, want %q", actual, expected)
	}
}

func TestEmbeddedBinaryMatchesVerifiedSources(t *testing.T) {
	repoRoot := filepath.Join("..", "..")
	want := strings.TrimSpace(expectedSourcesSHA256)
	if want == "" {
		t.Fatal("missing embedded sources SHA-256 manifest")
	}
	var paths []string
	for _, root := range []string{".bazelrc", ".bazelversion", "MODULE.bazel", "verified"} {
		abs := filepath.Join(repoRoot, root)
		err := filepath.WalkDir(abs, func(p string, d fs.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if d.IsDir() {
				return nil
			}
			name := d.Name()
			if name == ".bazelrc" || name == ".bazelversion" || name == "MODULE.bazel" ||
				name == "BUILD.bazel" || strings.HasSuffix(name, ".rt") || strings.HasSuffix(name, ".antt") {
				rel, err := filepath.Rel(repoRoot, p)
				if err != nil {
					return err
				}
				paths = append(paths, filepath.ToSlash(rel))
			}
			return nil
		})
		if err != nil {
			t.Fatalf("walk %s: %v", root, err)
		}
	}
	sort.Strings(paths)
	h := sha256.New()
	for _, rel := range paths {
		data, err := os.ReadFile(filepath.Join(repoRoot, filepath.FromSlash(rel)))
		if err != nil {
			t.Fatalf("read %s: %v", rel, err)
		}
		sum := sha256.Sum256(data)
		fmt.Fprintf(h, "%s  %s\n", hex.EncodeToString(sum[:]), rel)
	}
	got := hex.EncodeToString(h.Sum(nil))
	if got != want {
		t.Fatalf("verified sources changed without syncing binary: got %s, manifest %s (run ./verified/sync_binary.sh)", got, want)
	}
}

func TestPooledCallsAndBoundedBurst(t *testing.T) {
	cases := []struct {
		req, want string
	}{
		{"TV check 0 4", "OK 4 wait check"},
		{"HE 0 8192", "OK 4096"},
		{"EF 1000 3600000000000 1 100 200 300 400", "SKIP 700"},
		{"EP 3 100 200 1 0 0", "WAL_BUSY"},
		{"EC 100 200 1 150", "OK 1 1"},
	}
	ctx := context.Background()
	var wg sync.WaitGroup
	// Exceed poolCapacity to exercise active-worker semaphore backpressure.
	for range poolCapacity * 4 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for _, tc := range cases {
				got, err := Call(ctx, tc.req)
				if err != nil {
					t.Errorf("Call(%q): %v", tc.req, err)
					return
				}
				if got != tc.want {
					t.Errorf("Call(%q) = %q, want %q", tc.req, got, tc.want)
					return
				}
			}
		}()
	}
	wg.Wait()
	if got := len(workerPool); got > poolCapacity {
		t.Fatalf("idle pool exceeded capacity: got %d > %d", got, poolCapacity)
	}
}

func TestCallRespectsContextCancellation(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, err := Call(ctx, "HE 0 8192"); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled Call error = %v, want context.Canceled", err)
	}
}

func TestQueryOKRejectsErrReply(t *testing.T) {
	var v int64
	if err := QueryOK(context.Background(), "EB -1 0 0 0 0", &v); err == nil {
		t.Fatal("QueryOK succeeded on ERR reply, want error")
	}
}

func TestCloseIdleDrainsWorkerPool(t *testing.T) {
	if _, err := Call(context.Background(), "HE 0 8192"); err != nil {
		t.Fatalf("Call: %v", err)
	}
	CloseIdle()
	if got := len(workerPool); got != 0 {
		t.Fatalf("idle pool not drained after CloseIdle: got %d", got)
	}
}
