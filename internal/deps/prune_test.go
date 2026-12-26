package deps

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"runtime"
	"testing"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

func writeFile(t *testing.T, path, content string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatalf("mkdir %s: %v", path, err)
	}
	if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
		t.Fatalf("write %s: %v", path, err)
	}
}

func writeManifest(t *testing.T, dir string, body any) {
	t.Helper()
	data, err := json.MarshalIndent(body, "", "  ")
	if err != nil {
		t.Fatalf("marshal manifest: %v", err)
	}
	writeFile(t, filepath.Join(dir, "lake-manifest.json"), string(data))
}

func mustExist(t *testing.T, path string) {
	t.Helper()
	if _, err := os.Lstat(path); err != nil {
		t.Fatalf("expected %s to still exist: %v", path, err)
	}
}

func mustNotExist(t *testing.T, path string) {
	t.Helper()
	if _, err := os.Lstat(path); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("expected %s to be deleted, stat err=%v", path, err)
	}
}

func TestPruneNonProofFilesSafetyGuards(t *testing.T) {
	root := t.TempDir()
	siblingPathPkg := t.TempDir()
	outside := t.TempDir()

	writeFile(t, filepath.Join(root, "lakefile.toml"), "name = \"proj\"\n[[lean_lib]]\nname = \"Proj\"\n")
	writeFile(t, filepath.Join(root, "Proj.lean"), "import Mathlib.Data.Basic\n")

	// Manifest: git mathlib, git batteries, git proofwidgets, uncopied path dep, in-tree uncopied path dep.
	inTreeLocal := filepath.Join(root, "vendor", "localdep")
	writeFile(t, filepath.Join(siblingPathPkg, "lakefile.toml"), "name = \"sibling\"\n")
	writeFile(t, filepath.Join(inTreeLocal, "lakefile.toml"), "name = \"localdep\"\n")

	mathlibDir := filepath.Join(root, ".lake", "packages", "mathlib")
	writeFile(t, filepath.Join(mathlibDir, "lakefile.toml"), ""+
		"name = \"mathlib\"\n"+
		"[[lean_lib]]\nname = \"Mathlib\"\n"+
		"[[lean_lib]]\nname = \"Cache\"\n"+
		"[[lean_exe]]\nname = \"cache\"\nroot = \"Cache.Main\"\n")
	writeFile(t, filepath.Join(mathlibDir, "Mathlib", "Data", "Basic.lean"), "def x := 1\n")
	writeFile(t, filepath.Join(mathlibDir, "Cache", "Main.lean"), "import Batteries.CacheHelper\ndef main := ()\n")

	batDir := filepath.Join(root, ".lake", "packages", "batteries")
	writeFile(t, filepath.Join(batDir, "lakefile.toml"), "name = \"batteries\"\n[[lean_lib]]\nname = \"Batteries\"\n")
	writeFile(t, filepath.Join(batDir, "Batteries", "CacheHelper.lean"), "def h := 1\n")
	writeFile(t, filepath.Join(batDir, "Batteries", "Other.lean"), "def o := 2\n")

	pwDir := filepath.Join(root, ".lake", "packages", "proofwidgets")
	writeFile(t, filepath.Join(pwDir, "lakefile.toml"), "name = \"proofwidgets\"\n")

	relSibling, err := filepath.Rel(root, siblingPathPkg)
	if err != nil {
		t.Fatalf("rel: %v", err)
	}
	writeManifest(t, root, map[string]any{
		"name":        "proj",
		"lakeDir":     ".lake",
		"packagesDir": ".lake/packages",
		"packages": []map[string]any{
			{"name": "mathlib", "type": "git", "rev": "deadbeef"},
			{"name": "batteries", "type": "git", "rev": "cafebabe"},
			{"name": "proofwidgets", "type": "git", "rev": "01234567"},
			{"name": "sibling", "type": "path", "dir": filepath.ToSlash(relSibling), "copy": false},
			{"name": "localdep", "type": "path", "dir": "vendor/localdep", "copy": false},
		},
	})

	// Files that MUST NEVER be deleted:
	var kept []string
	// 1. Root project `.lake/build`
	for _, rel := range []string{"ir/Proj.c", "ir/Proj.c.o", "lib/lean/Proj.ilean", "ir/Proj.setup.json", "lib/lean/Proj.olean"} {
		p := filepath.Join(root, ".lake", "build", rel)
		writeFile(t, p, "root-artifact")
		kept = append(kept, p)
	}
	// 2. Uncopied sibling & in-tree local path deps
	for _, base := range []string{siblingPathPkg, inTreeLocal} {
		p := filepath.Join(base, ".lake", "build", "ir", "Keep.c")
		writeFile(t, p, "local-path-dep")
		kept = append(kept, p)
	}
	// 3. Mathlib protected artifacts (.olean*, .ir*, .trace, native libs, .ltar*, dot-files, bin/, Cache exe + helpers)
	for _, rel := range []string{
		"lib/lean/Mathlib/Data/Basic.olean",
		"lib/lean/Mathlib/Data/Basic.olean.server",
		"lib/lean/Mathlib/Data/Basic.olean.private",
		"lib/lean/Mathlib/Data/Basic.olean.hash",
		"lib/lean/Mathlib/Data/Basic.olean.server.hash",
		"lib/lean/Mathlib/Data/Basic.olean.private.hash",
		"ir/Mathlib/Data/Basic.ir",
		"ir/Mathlib/Data/Basic.ir.sig",
		"ir/Mathlib/Data/Basic.ir.hash",
		"ir/Mathlib/Data/Basic.ir.sig.hash",
		"lib/lean/Mathlib/Data/Basic.trace",
		"lib/lean/Mathlib/Data/Basic.trace.hash",
		"lib/libMathlib.so",
		"lib/libMathlib.dylib",
		"lib/libMathlib.dll",
		"lib/libMathlib.a",
		"cache/abc.ltar",
		"cache/abc.ltar.hash",
		"bin/cache",
		"bin/cache.c",
		"ir/.hidden.c",
		"ir/Cache/Main.c",
		"ir/Cache/Main.c.o.export",
		"lib/lean/Cache/Main.ilean",
		"ir/Cache/Main.setup.json",
		"ir/Cache/Helper.c",
	} {
		p := filepath.Join(mathlibDir, ".lake", "build", rel)
		writeFile(t, p, "keep-mathlib")
		kept = append(kept, p)
	}
	// 4. Transitive `cache` exe dependency inside batteries (`Batteries.CacheHelper`).
	for _, rel := range []string{"ir/Batteries/CacheHelper.c", "lib/lean/Batteries/CacheHelper.ilean"} {
		p := filepath.Join(batDir, ".lake", "build", rel)
		writeFile(t, p, "keep-cache-dep")
		kept = append(kept, p)
	}
	// 5. ProofWidgets JS/WASM assets
	for _, rel := range []string{"js/widget.js", "js/widget.js.map", "wasm/mod.wasm"} {
		p := filepath.Join(pwDir, ".lake", "build", rel)
		writeFile(t, p, "keep-pw")
		kept = append(kept, p)
	}
	// 6. Symlink inside package `.lake/build` escaping to outside directory
	outsideFile := filepath.Join(outside, "victim.c")
	writeFile(t, outsideFile, "must-survive")
	kept = append(kept, outsideFile)
	symOutside := filepath.Join(mathlibDir, ".lake", "build", "ir", "escape.c")
	if err := os.Symlink(outsideFile, symOutside); err == nil {
		kept = append(kept, symOutside)
	}
	if runtime.GOOS != "windows" {
		symDir := filepath.Join(root, ".lake", "packages", "evil")
		outsidePkg := t.TempDir()
		outsideBuild := filepath.Join(outsidePkg, ".lake", "build", "ir", "Escape.c")
		writeFile(t, outsideBuild, "must-survive")
		kept = append(kept, outsideBuild)
		_ = os.Symlink(outsidePkg, symDir)
	}

	// Files that MUST be pruned (all expendable non-proof suffixes):
	var expendable []string
	for _, rel := range []string{
		"ir/Mathlib/Data/Basic.c",
		"ir/Mathlib/Data/Basic.c.hash",
		"ir/Mathlib/Data/Basic.c.o",
		"ir/Mathlib/Data/Basic.c.o.hash",
		"ir/Mathlib/Data/Basic.c.o.export",
		"ir/Mathlib/Data/Basic.c.o.export.hash",
		"ir/Mathlib/Data/Basic.c.o.noexport",
		"ir/Mathlib/Data/Basic.c.o.noexport.hash",
		"lib/lean/Mathlib/Data/Basic.ilean",
		"lib/lean/Mathlib/Data/Basic.ilean.hash",
		"ir/Mathlib/Data/Basic.setup.json",
		"ir/Mathlib/Data/Basic.setup.json.hash",
	} {
		p := filepath.Join(mathlibDir, ".lake", "build", rel)
		writeFile(t, p, "drop-me")
		expendable = append(expendable, p)
	}
	batOther := filepath.Join(batDir, ".lake", "build", "ir", "Batteries", "Other.c")
	writeFile(t, batOther, "drop-other-batteries")
	expendable = append(expendable, batOther)

	idx, err := loadProjectIndex(context.Background(), root)
	if err != nil {
		t.Fatalf("loadProjectIndex: %v", err)
	}

	// Dry-run must leave every expendable file intact and match live count.
	dryBytes, dryCount, err := pruneNonProofFiles(context.Background(), root, idx, true)
	if err != nil {
		t.Fatalf("dry prune: %v", err)
	}
	if dryCount != len(expendable) {
		t.Fatalf("dry removed=%d, want %d", dryCount, len(expendable))
	}
	for _, p := range expendable {
		mustExist(t, p)
	}

	// Live prune deletes ONLY expendable files and leaves every guarded file intact.
	liveBytes, liveCount, err := pruneNonProofFiles(context.Background(), root, idx, false)
	if err != nil {
		t.Fatalf("live prune: %v", err)
	}
	if liveCount != len(expendable) || liveBytes != dryBytes {
		t.Fatalf("live = (%d bytes, %d files), want (%d, %d)", liveBytes, liveCount, dryBytes, len(expendable))
	}
	for _, p := range expendable {
		mustNotExist(t, p)
	}
	for _, p := range kept {
		mustExist(t, p)
	}
}

func TestPruneHardlinkAccountingAndMiB(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "lakefile.toml"), "name = \"proj\"\n[[lean_lib]]\nname = \"Proj\"\n")
	writeFile(t, filepath.Join(root, "Proj.lean"), "import Mathlib.Foo\n")

	mDir := filepath.Join(root, ".lake", "packages", "mathlib")
	writeFile(t, filepath.Join(mDir, "lakefile.toml"), "name = \"mathlib\"\n[[lean_lib]]\nname = \"Mathlib\"\n")
	writeFile(t, filepath.Join(mDir, "Mathlib", "Foo.lean"), "def foo := 1\n")
	writeManifest(t, root, map[string]any{
		"name":     "proj",
		"packages": []map[string]any{{"name": "mathlib", "type": "git", "rev": "abc"}},
	})

	// Two hardlinked expendable 1 MiB `.c` files -> deleted once, reclaimed 1 MiB (not 2 MiB).
	c1 := filepath.Join(mDir, ".lake", "build", "c", "Mathlib", "Foo.c")
	alloc1 := writeFilledFile(t, c1, int(bytesPerMiB), time.Time{})
	c2 := filepath.Join(mDir, ".lake", "build", "c", "Mathlib", "FooDup.c")
	if err := os.Link(c1, c2); err != nil {
		t.Skipf("hardlinks unsupported: %v", err)
	}

	// Expendable `.c` hardlinked to a protected `.olean` -> removed count incremented, 0 extra bytes reclaimed!
	olean := filepath.Join(mDir, ".lake", "build", "lib", "lean", "Mathlib", "Foo.olean")
	writeFilledFile(t, olean, int(bytesPerMiB), time.Time{})
	cShared := filepath.Join(mDir, ".lake", "build", "c", "Mathlib", "Shared.c")
	if err := os.Link(olean, cShared); err != nil {
		t.Fatalf("link: %v", err)
	}

	// DryRun preview via FetchDeps reports 1 MiB, deletes nothing.
	cfg := abstract.Config{ProjectDir: abstract.DirPath(root)}
	dry := FetchDeps(context.Background(), cfg, abstract.FetchDepsRequest{DryRun: true, DropNonProofFiles: true})
	if dry.Failure != nil {
		t.Fatalf("dry FetchDeps failed: %+v", dry.Failure)
	}
	if dry.ReclaimedMiB != bytesToMiB(alloc1) {
		t.Fatalf("dry ReclaimedMiB = %d, want %d", dry.ReclaimedMiB, bytesToMiB(alloc1))
	}
	mustExist(t, c1)
	mustExist(t, c2)
	mustExist(t, cShared)

	// No-op mock runner for live prune through FetchDeps.
	noop := func(context.Context, string, []string, string, []string) ([]byte, []byte, error) {
		return nil, nil, nil
	}
	live := fetchDeps(context.Background(), cfg, abstract.FetchDepsRequest{DropNonProofFiles: true}, fetchOptions{runner: noop})
	if live.Failure != nil {
		t.Fatalf("live FetchDeps failed: %+v", live.Failure)
	}
	if live.ReclaimedMiB != bytesToMiB(alloc1) {
		t.Fatalf("live ReclaimedMiB = %d, want %d", live.ReclaimedMiB, bytesToMiB(alloc1))
	}
	mustNotExist(t, c1)
	mustNotExist(t, c2)
	mustNotExist(t, cShared)
	mustExist(t, olean)
}

func TestPruneOtherLibNamespaceNotOverProtected(t *testing.T) {
	// If lean_exe cache root lives inside package's main library `Foo.CacheMain`,
	// unrelated `Foo.Heavy.c` must still be pruned!
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "lakefile.toml"), "name = \"proj\"\n")
	pkgDir := filepath.Join(root, ".lake", "packages", "foo")
	writeFile(t, filepath.Join(pkgDir, "lakefile.toml"), ""+
		"name = \"foo\"\n"+
		"[[lean_lib]]\nname = \"Foo\"\n"+
		"[[lean_exe]]\nname = \"cache\"\nroot = \"Foo.CacheMain\"\n")
	writeFile(t, filepath.Join(pkgDir, "Foo", "CacheMain.lean"), "def main := ()\n")
	writeManifest(t, root, map[string]any{
		"name":     "proj",
		"packages": []map[string]any{{"name": "foo", "type": "git", "rev": "abc"}},
	})
	mainC := filepath.Join(pkgDir, ".lake", "build", "ir", "Foo", "CacheMain.c")
	heavyC := filepath.Join(pkgDir, ".lake", "build", "ir", "Foo", "Heavy.c")
	writeFile(t, mainC, "keep-cache-main")
	writeFile(t, heavyC, "drop-heavy")

	idx, err := loadProjectIndex(context.Background(), root)
	if err != nil {
		t.Fatalf("loadProjectIndex: %v", err)
	}
	_, removed, err := pruneNonProofFiles(context.Background(), root, idx, false)
	if err != nil {
		t.Fatalf("prune: %v", err)
	}
	if removed != 1 {
		t.Fatalf("removed = %d, want 1", removed)
	}
	mustExist(t, mainC)
	mustNotExist(t, heavyC)
}

func TestPruneExternalHardlinkAndMidLoopAbort(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("st_nlink hardlink accounting is Unix-only")
	}
	root := t.TempDir()
	extDir := t.TempDir()
	writeFile(t, filepath.Join(root, "lakefile.toml"), "name = \"proj\"\n")
	mDir := filepath.Join(root, ".lake", "packages", "mathlib")
	writeFile(t, filepath.Join(mDir, "lakefile.toml"), "name = \"mathlib\"\n[[lean_lib]]\nname = \"Mathlib\"\n")
	writeManifest(t, root, map[string]any{
		"name":     "proj",
		"packages": []map[string]any{{"name": "mathlib", "type": "git", "rev": "abc"}},
	})

	// 1. Expendable file hardlinked outside `.lake/build` (st_nlink == 2) -> unlinked, 0 bytes reclaimed.
	extC := filepath.Join(mDir, ".lake", "build", "c", "a_ext", "Link.c")
	writeFilledFile(t, extC, 65536, time.Time{})
	extPin := filepath.Join(extDir, "pinned.c")
	if err := os.Link(extC, extPin); err != nil {
		t.Skipf("hardlinks unsupported: %v", err)
	}
	idx, err := loadProjectIndex(context.Background(), root)
	if err != nil {
		t.Fatalf("loadProjectIndex: %v", err)
	}
	dryBytes, dryRm, err := pruneNonProofFiles(context.Background(), root, idx, true)
	if err != nil || dryRm != 1 || dryBytes != 0 {
		t.Fatalf("external hardlink dry = (%d bytes, %d rm, %v), want (0, 1, nil)", dryBytes, dryRm, err)
	}
	liveBytes, liveRm, err := pruneNonProofFiles(context.Background(), root, idx, false)
	if err != nil || liveRm != 1 || liveBytes != 0 {
		t.Fatalf("external hardlink live = (%d bytes, %d rm, %v), want (0, 1, nil)", liveBytes, liveRm, err)
	}
	mustNotExist(t, extC)
	mustExist(t, extPin)

	// 2. Two in-tree hardlinked candidates; mid-loop removal error stops after the 1st unlink.
	// Bytes MUST remain 0 until the 2nd (final) link is also unlinked.
	if os.Geteuid() == 0 {
		t.Skip("chmod 0555 does not deny unlink to root")
	}
	dirA := filepath.Join(mDir, ".lake", "build", "c", "a_drop")
	dirZ := filepath.Join(mDir, ".lake", "build", "c", "z_ro")
	if err := os.MkdirAll(dirA, 0o755); err != nil {
		t.Fatalf("mkdir dirA: %v", err)
	}
	if err := os.MkdirAll(dirZ, 0o755); err != nil {
		t.Fatalf("mkdir dirZ: %v", err)
	}
	f1 := filepath.Join(dirA, "Pair.c")
	f2 := filepath.Join(dirZ, "Pair.c")
	allocPair := writeFilledFile(t, f1, 65536, time.Time{})
	if err := os.Link(f1, f2); err != nil {
		t.Fatalf("link pair: %v", err)
	}
	if err := os.Chmod(dirZ, 0o555); err != nil {
		t.Fatalf("chmod dirZ: %v", err)
	}
	t.Cleanup(func() { _ = os.Chmod(dirZ, 0o755) })

	reclaimed, removed, pErr := pruneNonProofFiles(context.Background(), root, idx, false)
	if pErr == nil {
		t.Fatalf("expected permission error removing %s", f2)
	}
	if removed != 1 || reclaimed != 0 {
		t.Fatalf("partial hardlink prune = (reclaimed=%d, removed=%d), want (0, 1) (allocPair=%d)", reclaimed, removed, allocPair)
	}
	mustNotExist(t, f1)
	mustExist(t, f2)

	// Restoring write permission and re-pruning deletes the final link (now st_nlink == 1) and credits allocPair.
	if err := os.Chmod(dirZ, 0o755); err != nil {
		t.Fatalf("restore chmod: %v", err)
	}
	reclaimed2, removed2, err := pruneNonProofFiles(context.Background(), root, idx, false)
	if err != nil || removed2 != 1 || reclaimed2 != allocPair {
		t.Fatalf("final hardlink prune = (reclaimed=%d, removed=%d, err=%v), want (%d, 1, nil)", reclaimed2, removed2, err, allocPair)
	}
}

func TestPruneDynamicCacheExeProtection(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "lakefile.toml"), "name = \"proj\"\n")

	// Non-mathlib dynamic lakefile declaring `lean_exe cache` with custom srcDir and root.
	toolDir := filepath.Join(root, ".lake", "packages", "customtool")
	writeFile(t, filepath.Join(toolDir, "lakefile.lean"), ""+
		"import Lake\nopen Lake DSL\n"+
		"abbrev dynFlag := #[]\n"+
		"package customtool\n"+
		"lean_lib Custom\n"+
		"lean_exe cache where\n"+
		"  srcDir := \"tools\"\n"+
		"  root := `CacheTool.Main\n")
	writeFile(t, filepath.Join(toolDir, "tools", "CacheTool", "Main.lean"), "import Batteries.CacheHelper\ndef main := ()\n")

	// Dynamic dep where `lean_exe cache` lives inside main library namespace `OwnLib.CacheMain`.
	ownDir := filepath.Join(root, ".lake", "packages", "ownpkg")
	writeFile(t, filepath.Join(ownDir, "lakefile.lean"), ""+
		"import Lake\nopen Lake DSL\n"+
		"abbrev dynFlag := #[]\n"+
		"package ownpkg\n"+
		"lean_lib OwnLib\n"+
		"lean_exe cache where\n"+
		"  root := `OwnLib.CacheMain\n")
	writeFile(t, filepath.Join(ownDir, "OwnLib", "CacheMain.lean"), "def main := ()\n")

	batDir := filepath.Join(root, ".lake", "packages", "batteries")
	writeFile(t, filepath.Join(batDir, "lakefile.toml"), "name = \"batteries\"\n[[lean_lib]]\nname = \"Batteries\"\n")
	writeFile(t, filepath.Join(batDir, "Batteries", "CacheHelper.lean"), "def h := 1\n")

	writeManifest(t, root, map[string]any{
		"name": "proj",
		"packages": []map[string]any{
			{"name": "customtool", "type": "git", "rev": "a"},
			{"name": "ownpkg", "type": "git", "rev": "b"},
			{"name": "batteries", "type": "git", "rev": "c"},
		},
	})

	keepFiles := []string{
		filepath.Join(toolDir, ".lake", "build", "ir", "CacheTool", "Main.c"),
		filepath.Join(toolDir, ".lake", "build", "ir", "CacheTool", "Sub.c"),
		filepath.Join(batDir, ".lake", "build", "ir", "Batteries", "CacheHelper.c"),
		filepath.Join(ownDir, ".lake", "build", "ir", "OwnLib", "CacheMain.c"),
	}
	dropFiles := []string{
		filepath.Join(toolDir, ".lake", "build", "ir", "Custom", "Drop.c"),
		filepath.Join(batDir, ".lake", "build", "ir", "Batteries", "Other.c"),
		filepath.Join(ownDir, ".lake", "build", "ir", "OwnLib", "Heavy.c"),
	}
	for _, p := range keepFiles {
		writeFile(t, p, "keep")
	}
	for _, p := range dropFiles {
		writeFile(t, p, "drop")
	}

	idx, err := loadProjectIndex(context.Background(), root)
	if err != nil {
		t.Fatalf("loadProjectIndex: %v", err)
	}
	_, removed, err := pruneNonProofFiles(context.Background(), root, idx, false)
	if err != nil || removed != len(dropFiles) {
		t.Fatalf("prune = (removed=%d, err=%v), want %d", removed, err, len(dropFiles))
	}
	for _, p := range keepFiles {
		mustExist(t, p)
	}
	for _, p := range dropFiles {
		mustNotExist(t, p)
	}
}

func TestPruneRejectsEscapingManagedLakeDirAndHonorsInPackageLakeDir(t *testing.T) {
	root := t.TempDir()
	writeFile(t, filepath.Join(root, "lakefile.toml"), "name = \"proj\"\n")

	// Project's own non-default build directory and sibling package build directory.
	projCustomC := filepath.Join(root, "custom_out", "build", "ir", "Proj.c")
	projRootBuildC := filepath.Join(root, "build", "ir", "RootOut.c")
	writeFile(t, projCustomC, "keep-project-custom")
	writeFile(t, projRootBuildC, "keep-project-build")

	// Evil managed package tries to escape into root/custom_out/build via relative lakeDir.
	evilDir := filepath.Join(root, ".lake", "packages", "evil")
	writeFile(t, filepath.Join(evilDir, "lakefile.toml"), "name = \"evil\"\n[[lean_lib]]\nname = \"Evil\"\n")
	writeManifest(t, evilDir, map[string]any{"name": "evil", "lakeDir": "../../../custom_out"})

	// Second evil managed package tries to escape into root/build via relative lakeDir.
	evil2Dir := filepath.Join(root, ".lake", "packages", "evil2")
	writeFile(t, filepath.Join(evil2Dir, "lakefile.toml"), "name = \"evil2\"\n[[lean_lib]]\nname = \"Evil2\"\n")
	writeManifest(t, evil2Dir, map[string]any{"name": "evil2", "lakeDir": "../../.."})

	// Good managed package uses a legitimate custom lakeDir inside its own package dir.
	goodDir := filepath.Join(root, ".lake", "packages", "good")
	writeFile(t, filepath.Join(goodDir, "lakefile.toml"), ""+
		"name = \"good\"\n[[lean_lib]]\nname = \"Good\"\n[[lean_exe]]\nname = \"cache\"\nroot = \"Cache.Main\"\n")
	writeFile(t, filepath.Join(goodDir, "Cache", "Main.lean"), "def main := ()\n")
	writeManifest(t, goodDir, map[string]any{"name": "good", "lakeDir": "alt_lake"})
	goodDropC := filepath.Join(goodDir, "alt_lake", "build", "ir", "Good", "Drop.c")
	goodKeepCacheC := filepath.Join(goodDir, "alt_lake", "build", "ir", "Cache", "Main.c")
	writeFile(t, goodDropC, "drop-good")
	writeFile(t, goodKeepCacheC, "keep-good-cache")

	// Evil managed package pointing via symlink inside package to root/custom_out.
	evilSymDir := filepath.Join(root, ".lake", "packages", "evilsym")
	writeFile(t, filepath.Join(evilSymDir, "lakefile.toml"), "name = \"evilsym\"\n")
	if runtime.GOOS != "windows" {
		if err := os.Symlink(filepath.Join(root, "custom_out"), filepath.Join(evilSymDir, "link_lake")); err != nil {
			t.Fatalf("symlink: %v", err)
		}
		writeManifest(t, evilSymDir, map[string]any{"name": "evilsym", "lakeDir": "link_lake"})
	}

	writeManifest(t, root, map[string]any{
		"name": "proj",
		"packages": []map[string]any{
			{"name": "evil", "type": "git", "rev": "1"},
			{"name": "evil2", "type": "git", "rev": "2"},
			{"name": "good", "type": "git", "rev": "3"},
			{"name": "evilsym", "type": "git", "rev": "4"},
		},
	})

	idx, err := loadProjectIndex(context.Background(), root)
	if err != nil {
		t.Fatalf("loadProjectIndex: %v", err)
	}
	_, removed, err := pruneNonProofFiles(context.Background(), root, idx, false)
	if err != nil {
		t.Fatalf("pruneNonProofFiles: %v", err)
	}
	if removed != 1 {
		t.Fatalf("removed = %d, want 1", removed)
	}
	mustExist(t, projCustomC)
	mustExist(t, projRootBuildC)
	mustExist(t, goodKeepCacheC)
	mustNotExist(t, goodDropC)
}

func TestPruneFailsLoudOnCacheProtectionErrors(t *testing.T) {
	makeFixture := func(t *testing.T) (root, mDir, batDir, dropC, batHelperC string) {
		t.Helper()
		root = t.TempDir()
		writeFile(t, filepath.Join(root, "lakefile.toml"), "name = \"proj\"\n")
		mDir = filepath.Join(root, ".lake", "packages", "mathlib")
		writeFile(t, filepath.Join(mDir, "lakefile.toml"), ""+
			"name = \"mathlib\"\n[[lean_lib]]\nname = \"Mathlib\"\n[[lean_exe]]\nname = \"cache\"\nroot = \"Cache.Main\"\n")
		writeFile(t, filepath.Join(mDir, "Cache", "Main.lean"), "import Batteries.CacheHelper\ndef main := ()\n")
		batDir = filepath.Join(root, ".lake", "packages", "batteries")
		writeFile(t, filepath.Join(batDir, "lakefile.toml"), "name = \"batteries\"\n[[lean_lib]]\nname = \"Batteries\"\n")
		writeFile(t, filepath.Join(batDir, "Batteries", "CacheHelper.lean"), "def h := 1\n")
		writeManifest(t, root, map[string]any{
			"name": "proj",
			"packages": []map[string]any{
				{"name": "mathlib", "type": "git", "rev": "a"},
				{"name": "batteries", "type": "git", "rev": "b"},
			},
		})
		dropC = filepath.Join(mDir, ".lake", "build", "ir", "Mathlib", "Drop.c")
		batHelperC = filepath.Join(batDir, ".lake", "build", "ir", "Batteries", "CacheHelper.c")
		writeFile(t, dropC, "drop")
		writeFile(t, batHelperC, "helper")
		return
	}

	t.Run("malformed_import_header_in_cache_exe", func(t *testing.T) {
		root, mDir, _, dropC, batHelperC := makeFixture(t)
		writeFile(t, filepath.Join(mDir, "Cache", "Main.lean"), "/- unterminated block comment\nimport Batteries.CacheHelper\n")
		idx, err := loadProjectIndex(context.Background(), root)
		if err != nil {
			t.Fatalf("loadProjectIndex: %v", err)
		}
		if _, _, err := pruneNonProofFiles(context.Background(), root, idx, false); err == nil {
			t.Fatal("expected error on malformed cache exe import header")
		}
		mustExist(t, dropC)
		mustExist(t, batHelperC)
	})

	t.Run("malformed_lakefile_in_extra_pkg_dir", func(t *testing.T) {
		root, _, _, dropC, batHelperC := makeFixture(t)
		extraDir := filepath.Join(root, ".lake", "packages", "extra")
		writeFile(t, filepath.Join(extraDir, "lakefile.toml"), "[[broken toml")
		idx, err := loadProjectIndex(context.Background(), root)
		if err != nil {
			t.Fatalf("loadProjectIndex: %v", err)
		}
		if _, _, err := pruneNonProofFiles(context.Background(), root, idx, false); err == nil {
			t.Fatal("expected error on malformed extra package lakefile")
		}
		mustExist(t, dropC)
		mustExist(t, batHelperC)
	})

	t.Run("malformed_managed_pkg_manifest", func(t *testing.T) {
		root, mDir, _, dropC, batHelperC := makeFixture(t)
		writeFile(t, filepath.Join(mDir, "lake-manifest.json"), "{bad json")
		idx, err := loadProjectIndex(context.Background(), root)
		if err != nil {
			t.Fatalf("loadProjectIndex: %v", err)
		}
		if _, _, err := pruneNonProofFiles(context.Background(), root, idx, false); err == nil {
			t.Fatal("expected error on malformed managed package lake-manifest.json")
		}
		mustExist(t, dropC)
		mustExist(t, batHelperC)
	})

	if runtime.GOOS != "windows" && os.Geteuid() != 0 {
		t.Run("unreadable_cache_source_file", func(t *testing.T) {
			root, mDir, _, dropC, batHelperC := makeFixture(t)
			mainPath := filepath.Join(mDir, "Cache", "Main.lean")
			if err := os.Chmod(mainPath, 0o000); err != nil {
				t.Fatalf("chmod: %v", err)
			}
			t.Cleanup(func() { _ = os.Chmod(mainPath, 0o644) })
			idx, err := loadProjectIndex(context.Background(), root)
			if err != nil {
				t.Fatalf("loadProjectIndex: %v", err)
			}
			if _, _, err := pruneNonProofFiles(context.Background(), root, idx, false); err == nil {
				t.Fatal("expected error on unreadable cache exe source file")
			}
			mustExist(t, dropC)
			mustExist(t, batHelperC)
		})

		t.Run("unreadable_cache_tree_dir", func(t *testing.T) {
			root, mDir, _, dropC, batHelperC := makeFixture(t)
			// Use a cache library so enqTree traverses Cache/.
			writeFile(t, filepath.Join(mDir, "lakefile.toml"), ""+
				"name = \"mathlib\"\n[[lean_lib]]\nname = \"Mathlib\"\n[[lean_lib]]\nname = \"Cache\"\n[[lean_exe]]\nname = \"cache\"\nroot = \"Cache.Main\"\n")
			subDir := filepath.Join(mDir, "Cache", "Sub")
			writeFile(t, filepath.Join(subDir, "Helper.lean"), "import Batteries.CacheHelper\n")
			if err := os.Chmod(subDir, 0o000); err != nil {
				t.Fatalf("chmod: %v", err)
			}
			t.Cleanup(func() { _ = os.Chmod(subDir, 0o755) })
			idx, err := loadProjectIndex(context.Background(), root)
			if err != nil {
				t.Fatalf("loadProjectIndex: %v", err)
			}
			if _, _, err := pruneNonProofFiles(context.Background(), root, idx, false); err == nil {
				t.Fatal("expected error traversing unreadable cache source dir")
			}
			mustExist(t, dropC)
			mustExist(t, batHelperC)
		})
	}
}
