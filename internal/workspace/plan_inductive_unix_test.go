//go:build unix

package workspace

import (
	"os"
	"path/filepath"
	"syscall"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

func TestComputeModuleKeysShadowedExternalFIFO(t *testing.T) {
	tc, pkgDirs, pkgDir := makeTestExternalToolchain(t, map[string][]string{
		"Init":   nil,
		"ExtTop": {"Shadowed.Sub"},
	})
	shadowDir := filepath.Join(pkgDir, "Shadowed")
	if err := os.MkdirAll(shadowDir, 0o755); err != nil {
		t.Fatal(err)
	}
	fifoPath := filepath.Join(shadowDir, "Sub.olean")
	if err := syscall.Mkfifo(fifoPath, 0o644); err != nil {
		t.Fatal(err)
	}

	layout := &ProjectLayout{Toolchain: tc, PackageSearchDirs: pkgDirs}
	nodes := map[string]*PlannedModule{
		"Shadowed.Sub": {
			Module:  "Shadowed.Sub",
			AbsFile: "Shadowed/Sub.lean",
			Header:  ParsedHeader{Prelude: true},
		},
		"Consumer": {
			Module:    "Consumer",
			AbsFile:   "Consumer.lean",
			LocalDeps: []string{"Shadowed.Sub"},
			Header: ParsedHeader{
				Prelude: true,
				Imports: []leanlex.ImportSpec{{Module: "Shadowed.Sub"}, {Module: "ExtTop"}},
			},
		},
	}
	levelNames, err := levelModuleGraph(nodes)
	if err != nil {
		t.Fatal(err)
	}

	gotNodes := cloneInductiveNodes(nodes)
	refNodes := cloneInductiveNodes(nodes)
	if _, err := referenceComputeModuleKeys(layout, refNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false)); err != nil {
		t.Fatalf("reference failed unexpectedly: %v", err)
	}

	done := make(chan error, 1)
	go func() {
		_, err := computeModuleKeys(layout, gotNodes, levelNames, newExternalImportCache(tc, pkgDirs, nil, nil, false))
		done <- err
	}()

	select {
	case err := <-done:
		if err != nil {
			t.Fatalf("computeModuleKeys failed: %v", err)
		}
	case <-time.After(2 * time.Second):
		if f, err := os.OpenFile(fifoPath, os.O_WRONLY|syscall.O_NONBLOCK, 0); err == nil {
			_ = f.Close()
		}
		select {
		case <-done:
		case <-time.After(time.Second):
		}
		t.Fatalf("computeModuleKeys blocked opening shadowed external FIFO %s", fifoPath)
	}

	if gotNodes["Consumer"].ExternalEnvDigest != refNodes["Consumer"].ExternalEnvDigest {
		t.Fatalf("Consumer ExternalEnvDigest mismatch: got %x want %x",
			gotNodes["Consumer"].ExternalEnvDigest, refNodes["Consumer"].ExternalEnvDigest)
	}
}
