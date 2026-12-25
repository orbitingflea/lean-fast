package workspace

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

// buildTestOleanV2 synthesizes a valid Lean 4 `.olean` v2 binary carrying imports.
// When padBeforeNames or padBeforeArray are non-zero, zero-filled gaps separate
// regions across multiple pages to exercise bounded page-buffered reads.
func buildTestOleanV2(imports []string, padBeforeNames, padBeforeArray int) []byte {
	const baseAddr uint64 = 0x10000000
	buf := make([]byte, oleanV2HeaderSize, oleanV2HeaderSize+padBeforeNames+padBeforeArray+len(imports)*128+512)
	copy(buf[0:5], oleanMagicPrefix)
	buf[5] = oleanVersion2

	align8 := func() {
		for len(buf)%8 != 0 {
			buf = append(buf, 0)
		}
	}
	appendU64 := func(v uint64) {
		var tmp [8]byte
		binary.LittleEndian.PutUint64(tmp[:], v)
		buf = append(buf, tmp[:]...)
	}
	appendHeader := func(numObjs uint8, tag uint8) uint64 {
		align8()
		ptr := baseAddr + uint64(len(buf))
		buf = append(buf, 0, 0, 0, 0, 0, 0, numObjs, tag)
		return ptr
	}
	writeString := func(s string) uint64 {
		ptr := appendHeader(0, oleanTagString)
		sz := uint64(len(s) + 1)
		appendU64(sz)
		appendU64(sz)
		appendU64(uint64(len(s)))
		buf = append(buf, s...)
		buf = append(buf, 0)
		align8()
		return ptr
	}

	nameCache := make(map[string]uint64)
	var writeName func(segs []string) uint64
	writeName = func(segs []string) uint64 {
		if len(segs) == 0 {
			return 1 // Name.anonymous (scalar 0)
		}
		key := strings.Join(segs, "\x00")
		if p, ok := nameCache[key]; ok {
			return p
		}
		pre := writeName(segs[:len(segs)-1])
		strPtr := writeString(segs[len(segs)-1])
		ptr := appendHeader(2, 1) // Name.str
		appendU64(pre)
		appendU64(strPtr)
		nameCache[key] = ptr
		return ptr
	}

	if padBeforeNames > 0 {
		buf = append(buf, make([]byte, padBeforeNames)...)
		align8()
	}

	impPtrs := make([]uint64, len(imports))
	for i, mod := range imports {
		segs := leanlex.SplitModuleSegments(mod)
		namePtr := writeName(segs)
		impPtr := appendHeader(1, 0)
		appendU64(namePtr)
		impPtrs[i] = impPtr
	}

	if padBeforeArray > 0 {
		buf = append(buf, make([]byte, padBeforeArray)...)
		align8()
	}

	arrPtr := appendHeader(0, oleanTagArray)
	appendU64(uint64(len(impPtrs)))
	appendU64(uint64(len(impPtrs)))
	for _, p := range impPtrs {
		appendU64(p)
	}

	rootPtr := appendHeader(1, 0)
	appendU64(arrPtr)

	binary.LittleEndian.PutUint64(buf[80:88], baseAddr)
	binary.LittleEndian.PutUint64(buf[88:96], rootPtr)
	return buf
}

func makeSyntheticToolchain(t *testing.T) Toolchain {
	t.Helper()
	sysroot := filepath.Join(t.TempDir(), "sysroot")
	sysLib := filepath.Join(sysroot, "lib", "lean")
	if err := os.MkdirAll(filepath.Join(sysLib, "Init"), 0o755); err != nil {
		t.Fatal(err)
	}
	mustWriteFile(t, filepath.Join(sysLib, "Init.olean"), "sys-init")
	mustWriteFile(t, filepath.Join(sysLib, "Init", "Core.olean"), "sys-core")
	mustWriteFile(t, filepath.Join(sysLib, "Init", "Prelude.olean"), "sys-prelude")
	return Toolchain{
		Sysroot: toolchain.SysrootDir(sysroot),
		Digest:  sha256.Sum256([]byte("synthetic-tc")),
	}
}

func TestOleanPagedReaderBoundariesEvictionAndErrors(t *testing.T) {
	t.Run("page_boundary_spanning_strings_and_eviction", func(t *testing.T) {
		// Place strings across exact 32 KiB page boundaries and span > 10 pages (> 8 cache slots)
		// to exercise both cross-page reads and page-slot eviction/reload.
		want := []string{
			"Init.Prelude",
			"Init.Core",
			"«My.Pkg».«Has Space».Mod",
			"Pkg.Unicode.«A\u00a0B»",
			"Deep.A.B.C.D.E.F",
		}
		// Pad so names straddle the first 32 KiB boundary and array sits > 320 KiB away (10+ pages).
		padNames := oleanPageSize - oleanV2HeaderSize - 24
		padArray := oleanPageSize * 10
		data := buildTestOleanV2(want, padNames, padArray)
		p := filepath.Join(t.TempDir(), "Boundary.olean")
		if err := os.WriteFile(p, data, 0o644); err != nil {
			t.Fatal(err)
		}
		got, ok, err := readOleanImports(p)
		if err != nil || !ok {
			t.Fatalf("readOleanImports(Boundary) = (%v, %v, %v)", got, ok, err)
		}
		if !slices.Equal(got, want) {
			t.Fatalf("imports = %v, want %v", got, want)
		}
	})

	t.Run("large_import_array_bypasses_page_cache", func(t *testing.T) {
		// > 4096 imports => rawPtrs > 32 KiB (exercises direct ReadAt bypass in readFullAt).
		const count = 4500
		want := make([]string, count)
		for i := 0; i < count; i++ {
			want[i] = fmt.Sprintf("Pkg.Sub%d.M%d", i%32, i)
		}
		// Duplicate one import to verify deduplication order is preserved.
		withDup := append(slices.Clone(want), want[0], want[100])
		p := filepath.Join(t.TempDir(), "LargeArr.olean")
		if err := os.WriteFile(p, buildTestOleanV2(withDup, 0, 0), 0o644); err != nil {
			t.Fatal(err)
		}
		got, ok, err := readOleanImports(p)
		if err != nil || !ok {
			t.Fatalf("readOleanImports(LargeArr) = (%d, %v, %v)", len(got), ok, err)
		}
		if !slices.Equal(got, want) {
			t.Fatalf("large array mismatch: len=%d want=%d", len(got), len(want))
		}
	})

	t.Run("name_num_and_empty_imports", func(t *testing.T) {
		// Empty imports array.
		emptyPath := filepath.Join(t.TempDir(), "Empty.olean")
		if err := os.WriteFile(emptyPath, buildTestOleanV2(nil, 0, 0), 0o644); err != nil {
			t.Fatal(err)
		}
		got, ok, err := readOleanImports(emptyPath)
		if err != nil || !ok || len(got) != 0 {
			t.Fatalf("Empty.olean = (%v, %v, %v), want (nil, true, nil)", got, ok, err)
		}

		// Hand-craft a Name.num (tag 2): Root.42.
		const baseAddr uint64 = 0x20000000
		buf := make([]byte, oleanV2HeaderSize)
		copy(buf[0:5], oleanMagicPrefix)
		buf[5] = oleanVersion2
		appendU64 := func(v uint64) {
			var tmp [8]byte
			binary.LittleEndian.PutUint64(tmp[:], v)
			buf = append(buf, tmp[:]...)
		}
		appendHdr := func(numObjs, tag uint8) uint64 {
			for len(buf)%8 != 0 {
				buf = append(buf, 0)
			}
			ptr := baseAddr + uint64(len(buf))
			buf = append(buf, 0, 0, 0, 0, 0, 0, numObjs, tag)
			return ptr
		}
		strPtr := appendHdr(0, oleanTagString)
		appendU64(5) // "Root\0"
		appendU64(5)
		appendU64(4)
		buf = append(buf, "Root\x00"...)
		rootName := appendHdr(2, 1) // Name.str(anonymous, "Root")
		appendU64(1)
		appendU64(strPtr)
		numName := appendHdr(2, 2) // Name.num(rootName, 42)
		appendU64(rootName)
		appendU64((42 << 1) | 1)
		impPtr := appendHdr(1, 0)
		appendU64(numName)
		arrPtr := appendHdr(0, oleanTagArray)
		appendU64(1)
		appendU64(1)
		appendU64(impPtr)
		modPtr := appendHdr(1, 0)
		appendU64(arrPtr)
		binary.LittleEndian.PutUint64(buf[80:88], baseAddr)
		binary.LittleEndian.PutUint64(buf[88:96], modPtr)

		numPath := filepath.Join(t.TempDir(), "Num.olean")
		if err := os.WriteFile(numPath, buf, 0o644); err != nil {
			t.Fatal(err)
		}
		gotNum, ok, err := readOleanImports(numPath)
		if err != nil || !ok || !slices.Equal(gotNum, []string{"Root.42"}) {
			t.Fatalf("Num.olean = (%v, %v, %v), want ([Root.42], true, nil)", gotNum, ok, err)
		}
	})

	t.Run("truncation_depth_limit_and_cycle_fail_closed", func(t *testing.T) {
		dir := t.TempDir()
		// Short non-olean (< 5 bytes).
		tiny := filepath.Join(dir, "Tiny.olean")
		mustWriteFile(t, tiny, "ole")
		if imps, ok, err := readOleanImports(tiny); err != nil || ok || len(imps) != 0 {
			t.Fatalf("tiny file = (%v, %v, %v), want (nil, false, nil)", imps, ok, err)
		}

		// Mid-file truncation of a valid multi-page olean.
		valid := buildTestOleanV2([]string{"Alpha.Beta.Gamma"}, oleanPageSize, 0)
		for _, cut := range []int{oleanV2HeaderSize, oleanPageSize + 8, len(valid) - 8} {
			p := filepath.Join(dir, fmt.Sprintf("Cut%d.olean", cut))
			if err := os.WriteFile(p, valid[:cut], 0o644); err != nil {
				t.Fatal(err)
			}
			if _, ok, err := readOleanImports(p); err == nil || ok {
				t.Fatalf("Cut%d expected error, got ok=%v err=%v", cut, ok, err)
			}
		}

		// Depth boundary: 64 segments allowed, 65 segments rejected.
		segs64 := make([]string, oleanMaxNameDepth)
		for i := range segs64 {
			segs64[i] = "A"
		}
		p64 := filepath.Join(dir, "Depth64.olean")
		if err := os.WriteFile(p64, buildTestOleanV2([]string{strings.Join(segs64, ".")}, 0, 0), 0o644); err != nil {
			t.Fatal(err)
		}
		if got, ok, err := readOleanImports(p64); err != nil || !ok || len(got) != 1 {
			t.Fatalf("Depth64 failed: (%v, %v, %v)", got, ok, err)
		}
		segs65 := append(segs64, "B")
		p65 := filepath.Join(dir, "Depth65.olean")
		if err := os.WriteFile(p65, buildTestOleanV2([]string{strings.Join(segs65, ".")}, 0, 0), 0o644); err != nil {
			t.Fatal(err)
		}
		if _, ok, err := readOleanImports(p65); err == nil || ok {
			t.Fatalf("Depth65 should fail closed, got ok=%v err=%v", ok, err)
		}

		// Self-referential Name cycle must fail via depth limit.
		const baseAddr uint64 = 0x30000000
		buf := make([]byte, oleanV2HeaderSize)
		copy(buf[0:5], oleanMagicPrefix)
		buf[5] = oleanVersion2
		appendU64 := func(v uint64) {
			var tmp [8]byte
			binary.LittleEndian.PutUint64(tmp[:], v)
			buf = append(buf, tmp[:]...)
		}
		appendHdr := func(numObjs, tag uint8) uint64 {
			for len(buf)%8 != 0 {
				buf = append(buf, 0)
			}
			ptr := baseAddr + uint64(len(buf))
			buf = append(buf, 0, 0, 0, 0, 0, 0, numObjs, tag)
			return ptr
		}
		strPtr := appendHdr(0, oleanTagString)
		appendU64(2)
		appendU64(2)
		appendU64(1)
		buf = append(buf, "X\x00"...)
		cycPtr := appendHdr(2, 1)
		appendU64(cycPtr) // cycle back to itself
		appendU64(strPtr)
		impPtr := appendHdr(1, 0)
		appendU64(cycPtr)
		arrPtr := appendHdr(0, oleanTagArray)
		appendU64(1)
		appendU64(1)
		appendU64(impPtr)
		modPtr := appendHdr(1, 0)
		appendU64(arrPtr)
		binary.LittleEndian.PutUint64(buf[80:88], baseAddr)
		binary.LittleEndian.PutUint64(buf[88:96], modPtr)

		cycPath := filepath.Join(dir, "Cycle.olean")
		if err := os.WriteFile(cycPath, buf, 0o644); err != nil {
			t.Fatal(err)
		}
		if _, ok, err := readOleanImports(cycPath); err == nil || ok {
			t.Fatalf("Cycle.olean should fail closed, got ok=%v err=%v", ok, err)
		}
	})

	t.Run("shrunk_underlying_reader_returns_unexpected_eof", func(t *testing.T) {
		// Simulate a file that shrank between f.Stat() and ReadAt().
		shrunk := &shortReaderAt{data: []byte("0123456789")}
		pr := acquireOleanPagedReader(shrunk, 1024)
		defer pr.release()

		if _, err := pr.sliceAt(0, 16); err != io.ErrUnexpectedEOF {
			t.Fatalf("sliceAt beyond shrunk EOF = %v, want ErrUnexpectedEOF", err)
		}
		dst := make([]byte, 16)
		if err := pr.readFullAt(0, dst); err != io.ErrUnexpectedEOF {
			t.Fatalf("readFullAt beyond shrunk EOF = %v, want ErrUnexpectedEOF", err)
		}
	})
}

type shortReaderAt struct {
	data []byte
}

func (s *shortReaderAt) ReadAt(p []byte, off int64) (int, error) {
	if off >= int64(len(s.data)) {
		return 0, io.EOF
	}
	n := copy(p, s.data[off:])
	if n < len(p) {
		return n, io.EOF
	}
	return n, nil
}

func TestLocateModuleRootDirIndexEdgeCases(t *testing.T) {
	tc := makeSyntheticToolchain(t)
	root := t.TempDir()

	pkg0 := filepath.Join(root, "pkg0", ".lake", "build", "lib", "lean")
	pkg1 := filepath.Join(root, "pkg1", ".lake", "build", "lib", "lean")
	missingPkg := filepath.Join(root, "nonexistent", ".lake", "build", "lib", "lean")
	symlinkTargetDir := filepath.Join(root, "real_sym_dir")
	symlinkTargetFile := filepath.Join(root, "real_root.olean")
	symlinkTargetSrv := filepath.Join(root, "real_root.olean.server")

	if err := os.MkdirAll(filepath.Join(pkg0, "Shared"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(pkg1, "Shared"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(symlinkTargetDir, 0o755); err != nil {
		t.Fatal(err)
	}
	mustWriteFile(t, filepath.Join(pkg0, "Shared", "Both.olean"), "pkg0-both")
	mustWriteFile(t, filepath.Join(pkg0, "Shared", "Both.olean.server"), "pkg0-both-srv")
	mustWriteFile(t, filepath.Join(pkg1, "Shared", "Both.olean"), "pkg1-both")
	mustWriteFile(t, filepath.Join(pkg1, "Shared", "OnlyPkg1.olean"), "pkg1-only")
	mustWriteFile(t, filepath.Join(pkg0, "TopMod.olean"), "top-mod")
	mustWriteFile(t, filepath.Join(symlinkTargetDir, "Sub.olean"), "sym-sub")
	mustWriteFile(t, symlinkTargetFile, "sym-root")
	mustWriteFile(t, symlinkTargetSrv, "sym-root-srv")

	if err := os.Symlink(symlinkTargetDir, filepath.Join(pkg1, "SymDir")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(symlinkTargetFile, filepath.Join(pkg1, "SymRoot.olean")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(symlinkTargetSrv, filepath.Join(pkg1, "SymRoot.olean.server")); err != nil {
		t.Fatal(err)
	}

	pkgDirs := []ReadOnlySearchDir{
		ReadOnlySearchDir(missingPkg),
		ReadOnlySearchDir(pkg0),
		ReadOnlySearchDir(pkg1),
	}
	cache := newExternalImportCache(tc, pkgDirs, nil, nil, true)

	// Priority order: pkg0 wins for Shared.Both and includes optional .olean.server.
	loc, err := cache.locateModule("Shared.Both")
	if err != nil || loc.status != 2 || loc.searchDir != pkg0 || len(loc.parts) != 2 {
		t.Fatalf("Shared.Both = (%+v, %v), want pkg0 with 2 parts", loc, err)
	}

	// Fallback across same top-level dir name: Shared exists in pkg0 and pkg1, OnlyPkg1 is in pkg1.
	loc, err = cache.locateModule("Shared.OnlyPkg1")
	if err != nil || loc.status != 2 || loc.searchDir != pkg1 {
		t.Fatalf("Shared.OnlyPkg1 = (%+v, %v), want pkg1", loc, err)
	}

	// Top-level root module.
	loc, err = cache.locateModule("TopMod")
	if err != nil || loc.status != 2 || loc.searchDir != pkg0 {
		t.Fatalf("TopMod = (%+v, %v), want pkg0", loc, err)
	}

	// Symlinked top-level directory and symlinked root `.olean` + `.olean.server`.
	loc, err = cache.locateModule("SymDir.Sub")
	if err != nil || loc.status != 2 || loc.searchDir != pkg1 {
		t.Fatalf("SymDir.Sub = (%+v, %v), want pkg1", loc, err)
	}
	loc, err = cache.locateModule("SymRoot")
	if err != nil || loc.status != 2 || loc.searchDir != pkg1 || len(loc.parts) != 2 {
		t.Fatalf("SymRoot = (%+v, %v), want pkg1 with 2 parts", loc, err)
	}

	// Sysroot vs missing vs unsafe segments.
	loc, err = cache.locateModule("Init.Core")
	if err != nil || loc.status != 1 {
		t.Fatalf("Init.Core = (%+v, %v), want status 1", loc, err)
	}
	loc, err = cache.locateModule("Init")
	if err != nil || loc.status != 1 {
		t.Fatalf("Init = (%+v, %v), want status 1", loc, err)
	}
	loc, err = cache.locateModule("NoSuch.Module")
	if err != nil || loc.status != 0 {
		t.Fatalf("NoSuch.Module = (%+v, %v), want status 0", loc, err)
	}
	loc, err = cache.locateModule("../Escape")
	if err != nil || loc.status != 0 {
		t.Fatalf("../Escape = (%+v, %v), want status 0", loc, err)
	}

	// Unreadable pkgDir & exec-only subdirectory fallback (skip when running as root).
	if os.Geteuid() != 0 && runtime.GOOS != "windows" {
		unrPkg := filepath.Join(root, "unreadable_pkg")
		if err := os.MkdirAll(unrPkg, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Chmod(unrPkg, 0o000); err != nil {
			t.Fatal(err)
		}
		defer func() { _ = os.Chmod(unrPkg, 0o755) }()

		// pkg0 before unreadable pkg: pkg0 match succeeds without hitting unreadable pkg.
		cOrder := newExternalImportCache(tc, []ReadOnlySearchDir{
			ReadOnlySearchDir(pkg0),
			ReadOnlySearchDir(unrPkg),
		}, nil, nil, true)
		if loc, err := cOrder.locateModule("TopMod"); err != nil || loc.status != 2 || loc.searchDir != pkg0 {
			t.Fatalf("TopMod before unreadable pkg = (%+v, %v), want pkg0", loc, err)
		}
		// Unreadable pkg before pkg0: must propagate stat error (fail loudly).
		cFail := newExternalImportCache(tc, []ReadOnlySearchDir{
			ReadOnlySearchDir(unrPkg),
			ReadOnlySearchDir(pkg0),
		}, nil, nil, true)
		if _, err := cFail.locateModule("TopMod"); err == nil {
			t.Fatalf("expected error probing unreadable pkgDir before pkg0")
		}

		// Exec-only subdirectory (0111): ReadDir fails, os.Stat fallback still finds optional suffix.
		execPkg := filepath.Join(root, "exec_only_pkg")
		execSub := filepath.Join(execPkg, "ExecMod")
		if err := os.MkdirAll(execSub, 0o755); err != nil {
			t.Fatal(err)
		}
		mustWriteFile(t, filepath.Join(execSub, "A.olean"), "a")
		mustWriteFile(t, filepath.Join(execSub, "A.ir"), "a-ir")
		if err := os.Chmod(execSub, 0o111); err != nil {
			t.Fatal(err)
		}
		defer func() { _ = os.Chmod(execSub, 0o755) }()
		cExec := newExternalImportCache(tc, []ReadOnlySearchDir{ReadOnlySearchDir(execPkg)}, nil, nil, true)
		loc, err := cExec.locateModule("ExecMod.A")
		if err != nil || loc.status != 2 || len(loc.parts) != 2 {
			t.Fatalf("exec-only subdir locate = (%+v, %v), want status 2 with 2 parts", loc, err)
		}
	}
}

func TestSeedCacheReuseAndLocalShadowsExternalParity(t *testing.T) {
	tc := makeSyntheticToolchain(t)
	root := t.TempDir()
	sd := filepath.Join(root, "dep", ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(filepath.Join(sd, "Dep"), 0o755); err != nil {
		t.Fatal(err)
	}

	// Dep.Top -> Dep.Mid -> Dep.Leaf -> Init.Core + Ghost.Missing (status 0).
	if err := os.WriteFile(filepath.Join(sd, "Dep", "Top.olean"), buildTestOleanV2([]string{"Dep.Mid", "Ghost.Missing"}, 0, 0), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sd, "Dep", "Mid.olean"), buildTestOleanV2([]string{"Dep.Leaf"}, 0, 0), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(sd, "Dep", "Leaf.olean"), buildTestOleanV2([]string{"Init.Core"}, 0, 0), 0o644); err != nil {
		t.Fatal(err)
	}
	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(sd)}

	// 1. 50-module local DAG with growing non-shadowing localMods MUST hit digestBySeeds
	// after the first computation (1 compute total instead of 50) and match uncached ground truth.
	cache := newExternalImportCache(tc, pkgDirs, nil, nil, true)
	golden, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Init", "Dep.Top"}, nil, nil, nil, true)
	if err != nil {
		t.Fatal(err)
	}
	comp0 := extDigestComputeCounter.Load()
	for i := 0; i < 50; i++ {
		localMods := make(map[string]bool, i+2)
		for j := 0; j < i; j++ {
			localMods[fmt.Sprintf("App.M%d", j)] = true
		}
		// Even a local module sharing the `Dep` root that is NOT visited by Dep.Top must reuse cache.
		localMods["Dep.UnrelatedLocal"] = true
		localMods["«App.Quoted».Local"] = true

		got, err := cache.computeDigest(tc, []string{"Init", "Dep.Top"}, localMods)
		if err != nil {
			t.Fatalf("local DAG step %d: %v", i, err)
		}
		if got != golden {
			t.Fatalf("step %d digest %s != golden %s", i, got.Hex(), golden.Hex())
		}
	}
	if comps := extDigestComputeCounter.Load() - comp0; comps != 1 {
		t.Fatalf("expected 1 uncached digest compute across 50 non-shadowing local DAG nodes, got %d", comps)
	}

	// 2. Shadowing cases on the SAME warm cache: direct seed, transitive mid, leaf,
	// sysroot Init.Core, and missing status==0 module Ghost.Missing.
	// Every case must match a fresh uncached computation byte-for-byte.
	shadowCases := []struct {
		name      string
		localMods map[string]bool
		differ    bool
	}{
		{"shadow_direct_seed", map[string]bool{"Dep.Top": true}, true},
		{"shadow_transitive_mid", map[string]bool{"App.M0": true, "Dep.Mid": true}, true},
		{"shadow_transitive_leaf", map[string]bool{"App.M0": true, "Dep.Leaf": true}, true},
		{"shadow_sysroot_init_core", map[string]bool{"App.M0": true, "Init.Core": true}, true},
		{"shadow_missing_ghost", map[string]bool{"App.M0": true, "Ghost.Missing": true}, true},
		{"shadow_mid_plus_unrelated", map[string]bool{"App.M0": true, "App.M1": true, "Dep.Mid": true}, true},
		{"non_shadow_again_after_shadows", map[string]bool{"App.M99": true}, false},
	}
	for _, sc := range shadowCases {
		want, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Init", "Dep.Top"}, sc.localMods, nil, nil, true)
		if err != nil {
			t.Fatalf("%s ground truth: %v", sc.name, err)
		}
		got, err := cache.computeDigest(tc, []string{"Init", "Dep.Top"}, sc.localMods)
		if err != nil {
			t.Fatalf("%s cached: %v", sc.name, err)
		}
		if got != want {
			t.Fatalf("%s parity mismatch: got %s, want %s", sc.name, got.Hex(), want.Hex())
		}
		if sc.differ && got == golden {
			t.Fatalf("%s expected digest to differ from unshadowed golden %s", sc.name, golden.Hex())
		}
		if !sc.differ && got != golden {
			t.Fatalf("%s expected digest to equal unshadowed golden %s, got %s", sc.name, golden.Hex(), got.Hex())
		}
	}
}

func TestParallelWaveHashingDeterminismAndDeepChain(t *testing.T) {
	tc := makeSyntheticToolchain(t)
	root := t.TempDir()

	// Create 4 pkgDirs with 64 external modules across 3 wide BFS waves plus a native .so lib
	// and a sibling `.lean` stub module to exercise concurrent candidateSourceRoots & dirEnts.
	const nPkgs = 4
	const nMods = 64
	pkgDirs := make([]ReadOnlySearchDir, nPkgs)
	for p := 0; p < nPkgs; p++ {
		pkgRoot := filepath.Join(root, fmt.Sprintf("pkg%d", p))
		sd := filepath.Join(pkgRoot, ".lake", "build", "lib", "lean")
		pkgName := fmt.Sprintf("Pkg%d", p)
		if err := os.MkdirAll(filepath.Join(sd, pkgName), 0o755); err != nil {
			t.Fatal(err)
		}
		mustWriteFile(t, filepath.Join(pkgRoot, ".lake", "build", "lib", fmt.Sprintf("libpkg%d.so", p)), fmt.Sprintf("native-%d", p))
		pkgDirs[p] = ReadOnlySearchDir(sd)
	}
	modName := func(i int) string {
		return fmt.Sprintf("Pkg%d.M%d", i%nPkgs, i)
	}
	for i := 0; i < nMods; i++ {
		p := i % nPkgs
		pkgRoot := filepath.Join(root, fmt.Sprintf("pkg%d", p))
		sd := string(pkgDirs[p])
		pkgName := fmt.Sprintf("Pkg%d", p)
		var imps []string
		imps = append(imps, "Init.Core")
		if i < 16 {
			// Wave 0 -> Wave 1 (indices 16..47)
			imps = append(imps, modName(16+(i*2)%32), modName(16+(i*2+1)%32))
		} else if i < 48 {
			// Wave 1 -> Wave 2 (indices 48..63)
			imps = append(imps, modName(48+i%16))
		}
		fp := filepath.Join(sd, pkgName, fmt.Sprintf("M%d.olean", i))
		if i%11 == 0 {
			// Synthetic non-olean stub with sibling `.lean` file to test concurrent scanSiblingLeanImports.
			mustWriteFile(t, fp, fmt.Sprintf("stub-%d", i))
			var sb strings.Builder
			for _, imp := range imps {
				sb.WriteString("import " + imp + "\n")
			}
			mustWriteFile(t, filepath.Join(pkgRoot, pkgName, fmt.Sprintf("M%d.lean", i)), sb.String())
		} else {
			if err := os.WriteFile(fp, buildTestOleanV2(imps, 0, 0), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		if i%3 == 0 {
			mustWriteFile(t, filepath.Join(sd, pkgName, fmt.Sprintf("M%d.olean.server", i)), fmt.Sprintf("srv-%d", i))
		}
	}

	seeds := make([]string, 16)
	for i := 0; i < 16; i++ {
		seeds[i] = modName(i)
	}

	// Serial ground truth with GOMAXPROCS(1).
	prevProcs := runtime.GOMAXPROCS(1)
	serialDig, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, seeds, nil, nil, nil, true)
	runtime.GOMAXPROCS(prevProcs)
	if err != nil {
		t.Fatalf("serial digest: %v", err)
	}

	// Parallel runs with persistent cache + cold noCache must all match serial ground truth identically.
	mock := newMockExternalStampCache()
	for run := 0; run < 4; run++ {
		noCache := run%2 == 0
		got, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, seeds, nil, mock, mock, noCache)
		if err != nil {
			t.Fatalf("parallel run %d: %v", run, err)
		}
		if got != serialDig {
			t.Fatalf("parallel run %d digest %s != serial %s", run, got.Hex(), serialDig.Hex())
		}
	}

	// Deep transitive chain (60 deep) matches across cold and warm runs.
	chainSD := filepath.Join(root, "chain", ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(filepath.Join(chainSD, "Chain"), 0o755); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 60; i++ {
		var imps []string
		if i+1 < 60 {
			imps = []string{fmt.Sprintf("Chain.N%d", i+1)}
		}
		if err := os.WriteFile(filepath.Join(chainSD, "Chain", fmt.Sprintf("N%d.olean", i)), buildTestOleanV2(imps, 0, 0), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	chainDirs := []ReadOnlySearchDir{ReadOnlySearchDir(chainSD)}
	d1, err := ComputeModuleExternalEnvDigestWithCache(tc, chainDirs, []string{"Chain.N0"}, nil, nil, nil, true)
	if err != nil {
		t.Fatal(err)
	}
	d2, err := ComputeModuleExternalEnvDigestWithCache(tc, chainDirs, []string{"Chain.N0"}, nil, mock, mock, false)
	if err != nil {
		t.Fatal(err)
	}
	if d1 != d2 {
		t.Fatalf("deep chain mismatch: %s != %s", d1.Hex(), d2.Hex())
	}

	// Unreadable module inside a parallel wave must fail deterministically.
	if os.Geteuid() != 0 && runtime.GOOS != "windows" {
		badFile := filepath.Join(string(pkgDirs[2]), "Pkg2", "M22.olean")
		if err := os.Chmod(badFile, 0o000); err != nil {
			t.Fatal(err)
		}
		defer func() { _ = os.Chmod(badFile, 0o644) }()
		if _, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, seeds, nil, nil, nil, true); err == nil {
			t.Fatal("expected error when an external .olean in a parallel wave is unreadable")
		}
	}
}

func TestSyntheticPersistentCacheWaveBatchAndTOCTOU(t *testing.T) {
	if runtime.GOOS != "linux" && runtime.GOOS != "darwin" {
		t.Skip("StrictFileStamp requires linux or darwin")
	}
	tc := makeSyntheticToolchain(t)
	pkgLib := filepath.Join(t.TempDir(), "dep", ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(pkgLib, 0o755); err != nil {
		t.Fatal(err)
	}
	fooPath := filepath.Join(pkgLib, "Foo.olean")
	barPath := filepath.Join(pkgLib, "Bar.olean")
	if err := os.WriteFile(fooPath, buildTestOleanV2([]string{"Init.Core"}, 0, 0), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(barPath, buildTestOleanV2([]string{"Init.Prelude"}, 0, 0), 0o644); err != nil {
		t.Fatal(err)
	}
	pkgDirs := []ReadOnlySearchDir{ReadOnlySearchDir(pkgLib)}

	// Isolate in-memory oleanImportsCache.
	oleanImportsMu.Lock()
	prev := oleanImportsCache
	oleanImportsCache = make(map[fsutil.StrictFileStamp]oleanImportsCacheEntry, 64)
	oleanImportsMu.Unlock()
	t.Cleanup(func() {
		oleanImportsMu.Lock()
		oleanImportsCache = prev
		oleanImportsMu.Unlock()
	})

	golden, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Foo", "Bar"}, nil, nil, nil, true)
	if err != nil {
		t.Fatal(err)
	}
	mock := newMockExternalStampCache()
	dec0 := oleanHeaderDecodeCount.Load()
	cold, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Foo", "Bar"}, nil, mock, mock, false)
	if err != nil {
		t.Fatal(err)
	}
	if cold != golden {
		t.Fatalf("cold %s != golden %s", cold.Hex(), golden.Hex())
	}
	if mock.prefetchBat != 1 {
		t.Fatalf("expected 1 wave PrefetchPaths batch, got %d", mock.prefetchBat)
	}
	if got := oleanHeaderDecodeCount.Load() - dec0; got != 2 {
		t.Fatalf("expected 2 cold decodes, got %d", got)
	}

	// Simulate fresh process: clear in-memory cache and re-run against persistent mock cache.
	oleanImportsMu.Lock()
	oleanImportsCache = make(map[fsutil.StrictFileStamp]oleanImportsCacheEntry, 64)
	oleanImportsMu.Unlock()
	dec1 := oleanHeaderDecodeCount.Load()
	warm, err := ComputeModuleExternalEnvDigestWithCache(tc, pkgDirs, []string{"Foo", "Bar"}, nil, mock, mock, false)
	if err != nil {
		t.Fatal(err)
	}
	if warm != golden {
		t.Fatalf("warm %s != golden %s", warm.Hex(), golden.Hex())
	}
	if got := oleanHeaderDecodeCount.Load() - dec1; got != 0 {
		t.Fatalf("warm persistent cache decoded %d headers, want 0", got)
	}
}
