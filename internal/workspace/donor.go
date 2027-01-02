package workspace

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

// donorRecord persists the donor checkout associated with a worktree inside the cache overlay.
type donorRecord struct {
	SchemaVersion int    `json:"schema_version"`
	WorktreeDir   string `json:"worktree_dir"`
	DonorDir      string `json:"donor_dir"`
	RecordedUnix  int64  `json:"recorded_unix"`
}

// readDonorRecord reads an explicit `donor.json` binding inside ovDir
// (`<cacheDir>/worktrees/<key>/donor.json`), or "" if absent/invalid.
// Prior `<cacheDir>/overlays/<key>/donor.json` records from the old cache
// layout are not read automatically; pass an explicit CheckRequest.SharedDepsDir
// (`LEAN_FAST_DONOR`) or use native `git worktree add`.
func readDonorRecord(ovDir OverlayDir) string {
	data, err := os.ReadFile(ovDir.DonorRecordPath())
	if err != nil {
		return ""
	}
	var rec donorRecord
	if err := json.Unmarshal(data, &rec); err != nil || rec.SchemaVersion != 1 {
		return ""
	}
	return strings.TrimSpace(rec.DonorDir)
}

// resolvePackagesDirPath resolves the `.lake/packages` root declared in m.
func resolvePackagesDirPath(root string, m *manifestInfo) string {
	rel := filepath.Join(".lake", "packages")
	if m != nil && strings.TrimSpace(m.PackagesDir) != "" {
		rel = m.PackagesDir
	}
	if filepath.IsAbs(rel) {
		return filepath.Clean(rel)
	}
	return filepath.Join(root, rel)
}

// manifestPkgSourceDir returns the resolved source directory for a `type: "path"` manifest package.
func manifestPkgSourceDir(baseRoot string, pkg manifestPackage) string {
	if pkg.Type != "path" {
		return ""
	}
	d := filepath.FromSlash(strings.TrimSpace(pkg.Dir))
	if d == "" {
		return filepath.Clean(baseRoot)
	}
	if !filepath.IsAbs(d) {
		d = filepath.Join(baseRoot, d)
	}
	return filepath.Clean(d)
}

// manifestPkgLibDir returns the `.lake/build/lib/lean` directory for pkg under baseRoot/pkgsRoot.
func manifestPkgLibDir(baseRoot, pkgsRoot string, pkg manifestPackage) string {
	var pkgDir string
	if pkg.Type == "path" && !pkg.Copy {
		pkgDir = manifestPkgSourceDir(baseRoot, pkg)
	} else {
		pkgDir = filepath.Join(pkgsRoot, pkg.Name)
	}
	if pkg.SubDir != "" {
		pkgDir = filepath.Join(pkgDir, filepath.FromSlash(pkg.SubDir))
	}
	return filepath.Join(pkgDir, ".lake", "build", "lib", "lean")
}

func donorRootPackageName(pkgDir string, cachedManifest *manifestInfo, readManifest bool) string {
	if cachedManifest != nil {
		if n := strings.TrimSpace(lakefile.TrimGuillemets(cachedManifest.Name)); n != "" {
			return n
		}
	} else if readManifest {
		if m, err := lakefile.ReadManifest(pkgDir); err == nil && m != nil {
			if n := strings.TrimSpace(lakefile.TrimGuillemets(m.Name)); n != "" {
				return n
			}
		}
	}
	if cfg, err := lakefile.LoadDeclarative(pkgDir); err == nil && cfg != nil {
		if n := strings.TrimSpace(lakefile.TrimGuillemets(cfg.PkgName)); n != "" {
			return n
		}
	}
	return ""
}

// donorRootPkgLibDir resolves `<donorRoot>/<subDir>/.lake/build/lib/lean` when donorRoot itself
// is a verified checkout of manifest dependency wp (matching package name and git rev or path).
func donorRootPkgLibDir(ctx context.Context, projRoot, donorRoot string, donorManifest *manifestInfo, wp manifestPackage) (string, bool) {
	if donorRoot == "" || donorRoot == projRoot {
		return "", false
	}
	wantName := strings.TrimSpace(lakefile.TrimGuillemets(wp.Name))
	if wantName == "" {
		return "", false
	}
	pkgDir := donorRoot
	pkgManifest := donorManifest
	readManifest := false
	if sub := strings.TrimSpace(wp.SubDir); sub != "" {
		relSub := filepath.Clean(filepath.FromSlash(sub))
		if !IsCleanSubpath(relSub) {
			return "", false
		}
		pkgDir = filepath.Join(donorRoot, relSub)
		realDonor, err1 := toolchain.CanonicalPathAllowMissingTail(donorRoot)
		realPkg, err2 := toolchain.CanonicalPathAllowMissingTail(pkgDir)
		if err1 != nil || err2 != nil {
			return "", false
		}
		relReal, rErr := filepath.Rel(realDonor, realPkg)
		if rErr != nil || !IsCleanSubpath(relReal) {
			return "", false
		}
		pkgManifest = nil
		readManifest = true
	}
	if donorRootPackageName(pkgDir, pkgManifest, readManifest) != wantName {
		return "", false
	}
	if wp.Type == "path" {
		if projRoot == "" {
			return "", false
		}
		wSrc, err1 := toolchain.CanonicalPathAllowMissingTail(manifestPkgSourceDir(projRoot, wp))
		dSrc, err2 := toolchain.CanonicalPathAllowMissingTail(donorRoot)
		if err1 != nil || err2 != nil || wSrc != dSrc {
			return "", false
		}
	} else {
		wantRev := strings.ToLower(strings.TrimSpace(wp.Rev))
		if wantRev == "" || gitExactDirHeadCommit(ctx, donorRoot) != wantRev {
			return "", false
		}
	}
	return filepath.Join(pkgDir, ".lake", "build", "lib", "lean"), true
}

// manifestPkgMatchesDonor reports whether wt's manifest package wp is revision/path-identical to dp.
func manifestPkgMatchesDonor(projRoot, donorRoot string, wp, dp manifestPackage) bool {
	if wp.Type != dp.Type || wp.SubDir != dp.SubDir || wp.ConfigFile != dp.ConfigFile || wp.Scope != dp.Scope || wp.Copy != dp.Copy {
		return false
	}
	if wp.Type == "path" {
		if projRoot == "" || donorRoot == "" {
			return false
		}
		wSrc, err1 := toolchain.CanonicalPathAllowMissingTail(manifestPkgSourceDir(projRoot, wp))
		dSrc, err2 := toolchain.CanonicalPathAllowMissingTail(manifestPkgSourceDir(donorRoot, dp))
		return err1 == nil && err2 == nil && wSrc == dSrc
	}
	return wp.Rev != "" && wp.Rev == dp.Rev && wp.URL == dp.URL
}

func readExactDirToolchain(dir string) (string, error) {
	b, err := os.ReadFile(filepath.Join(dir, "lean-toolchain"))
	if err != nil {
		return "", err
	}
	return fsutil.FirstNonEmptyLine(b), nil
}

type donorCandidate struct {
	path   string
	strict bool
}

func hasDonorBaseline(ovDir OverlayDir) bool {
	if ovDir == "" {
		return false
	}
	st, err := os.Stat(filepath.Join(string(ovDir), "last_hashes.json"))
	return err == nil && st.Mode().IsRegular()
}

// resolveDonorAndPackages chooses the verified donor directory (writing zero bytes to it) and resolves
// read-only search paths for external Lake dependencies.
func resolveDonorAndPackages(
	ctx context.Context,
	cacheRoot string,
	canonicalWT string,
	projRoot string,
	tc Toolchain,
	wtManifest *manifestInfo,
	explicitDonor, envDonor, recordedDonor, commondirDonor string,
) (string, []ReadOnlySearchDir, ReadOnlySearchDir, OverlayLibDir, []string, error) {
	var cands []donorCandidate
	addCand := func(p string, strict bool) {
		if strings.TrimSpace(p) == "" {
			return
		}
		cands = append(cands, donorCandidate{path: p, strict: strict})
	}
	addCand(explicitDonor, true)
	addCand(envDonor, true)
	addCand(recordedDonor, false)
	addCand(commondirDonor, false)
	if projRoot != "" {
		addCand(projRoot, false)
	}

	chosenDonor, donorManifest, err := chooseDonor(ctx, cacheRoot, canonicalWT, projRoot, tc, wtManifest, cands)
	if err != nil {
		return "", nil, "", "", nil, err
	}
	pkgs := resolvePackageSearchDirs(ctx, donorPackageSources{
		projRoot:      projRoot,
		wtManifest:    wtManifest,
		donorRoot:     chosenDonor,
		donorManifest: donorManifest,
	})

	var donorLocalBuild ReadOnlySearchDir
	var donorOverlayLib OverlayLibDir
	if projRoot != "" && chosenDonor != "" && pkgs.allManifestRevsMatch {
		cand := filepath.Join(chosenDonor, ".lake", "build", "lib", "lean")
		if isDir(cand) {
			donorLocalBuild = ReadOnlySearchDir(filepath.Clean(cand))
		}
		if chosenDonor != canonicalWT {
			if dOvDir, dOvLib, _, ovErr := overlayPaths(cacheRoot, chosenDonor); ovErr == nil && hasDonorBaseline(dOvDir) {
				donorOverlayLib = dOvLib
			}
		}
	}

	sort.Strings(pkgs.missing)
	return chosenDonor, pkgs.searchDirs, donorLocalBuild, donorOverlayLib, pkgs.missing, nil
}

// chooseDonor returns the first usable candidate (canonicalized) and its manifest, or "" if
// none qualifies. A strict candidate that fails validation is an error; others are skipped.
func chooseDonor(
	ctx context.Context,
	cacheRoot, canonicalWT, projRoot string,
	tc Toolchain,
	wtManifest *manifestInfo,
	cands []donorCandidate,
) (string, *manifestInfo, error) {
	type fallback struct {
		root       string
		overlay    OverlayDir
		manifest   *manifestInfo
		manifestOK bool
	}
	var fallbacks []fallback
	var incompatibleDonor string
	var incompatibleManifest *manifestInfo
	seenCand := make(map[string]bool)
	for _, c := range cands {
		realD, err := toolchain.CanonicalPathAllowMissingTail(c.path)
		if err != nil {
			if c.strict {
				return "", nil, fmt.Errorf("invalid donor directory %q: %w", c.path, err)
			}
			continue
		}
		if seenCand[realD] {
			continue
		}
		seenCand[realD] = true
		st, err := os.Stat(realD)
		if err != nil || !st.IsDir() {
			if c.strict {
				return "", nil, fmt.Errorf("donor directory %q does not exist", c.path)
			}
			continue
		}
		dTC, dErr := readExactDirToolchain(realD)
		if realD != canonicalWT && realD != projRoot && (dErr != nil || dTC == "") {
			if c.strict {
				return "", nil, fmt.Errorf("donor %s missing lean-toolchain (workspace requires %q)", realD, tc.RawID)
			}
			continue
		}
		if dErr == nil && dTC != "" && dTC != tc.RawID {
			if c.strict {
				return "", nil, fmt.Errorf("donor %s uses toolchain %q, workspace requires %q", realD, dTC, tc.RawID)
			}
			continue
		}
		dm, dmErr := lakefile.ReadManifest(realD)
		manifestOK := dmErr == nil || errors.Is(dmErr, os.ErrNotExist)
		pkgsDir := resolvePackagesDirPath(realD, dm)
		localBuild := filepath.Join(realD, ".lake", "build", "lib", "lean")
		if c.strict {
			return realD, dm, nil
		}
		if isDir(pkgsDir) || isDir(localBuild) {
			if projRoot == "" || (manifestOK && donorManifestMatchesWorktree(projRoot, realD, wtManifest, dm)) {
				return realD, dm, nil
			}
			if incompatibleDonor == "" {
				incompatibleDonor = realD
				incompatibleManifest = dm
			}
			continue
		}
		candOvDir, _, _, ovErr := overlayPaths(cacheRoot, realD)
		if ovErr == nil && realD != canonicalWT && hasDonorBaseline(candOvDir) {
			fallbacks = append(fallbacks, fallback{realD, candOvDir, dm, manifestOK})
		}
	}
	if len(fallbacks) != 0 {
		if projRoot == "" {
			return fallbacks[0].root, fallbacks[0].manifest, nil
		}
		head := gitHeadCommit(ctx, projRoot)
		store := NewBaselineStoreWithContext(ctx)
		for _, f := range fallbacks {
			if f.manifestOK &&
				donorManifestMatchesWorktree(projRoot, f.root, wtManifest, f.manifest) &&
				store.donorBaselineFile(string(f.overlay), head) != nil {
				return f.root, f.manifest, nil
			}
		}
	}
	if incompatibleDonor != "" {
		return incompatibleDonor, incompatibleManifest, nil
	}
	return "", nil, nil
}

func donorManifestMatchesWorktree(projRoot, donorRoot string, wtManifest, donorManifest *manifestInfo) bool {
	if projRoot == "" || donorRoot == "" || donorRoot == projRoot {
		return true
	}
	if wtManifest == nil || len(wtManifest.Packages) == 0 {
		return donorManifest == nil || len(donorManifest.Packages) == 0
	}
	if donorManifest == nil || len(donorManifest.Packages) != len(wtManifest.Packages) {
		return false
	}
	donorPkgs := make(map[string]manifestPackage, len(donorManifest.Packages))
	for _, dp := range donorManifest.Packages {
		donorPkgs[dp.Name] = dp
	}
	for _, wp := range wtManifest.Packages {
		dp, hasDP := donorPkgs[wp.Name]
		if !hasDP || !manifestPkgMatchesDonor(projRoot, donorRoot, wp, dp) {
			return false
		}
	}
	return true
}

// donorPackageSources names the worktree and chosen donor whose Lake packages feed the
// external search path. donorRoot is "" when no donor was chosen.
type donorPackageSources struct {
	projRoot      string
	wtManifest    *manifestInfo
	donorRoot     string
	donorManifest *manifestInfo
}

// packageSearchDirs is the external package search path resolved from donorPackageSources.
type packageSearchDirs struct {
	searchDirs           []ReadOnlySearchDir
	missing              []string // worktree manifest packages with no built lib dir (unsorted)
	allManifestRevsMatch bool     // donor packages match the worktree manifest exactly
}

// resolvePackageSearchDirs finds each worktree manifest package's built lib dir, preferring
// direct path packages, then donor packages with matching revisions, then the worktree's own
// packages dir. Without a project root it falls back to every donor package.
func resolvePackageSearchDirs(ctx context.Context, s donorPackageSources) packageSearchDirs {
	out := packageSearchDirs{allManifestRevsMatch: true}
	seenDir := make(map[string]bool)
	addSearch := func(dir string) bool {
		if !isDir(dir) {
			return false
		}
		clean := filepath.Clean(dir)
		if !seenDir[clean] {
			seenDir[clean] = true
			out.searchDirs = append(out.searchDirs, ReadOnlySearchDir(clean))
		}
		return true
	}
	projRoot, chosenDonor := s.projRoot, s.donorRoot

	if s.wtManifest != nil && len(s.wtManifest.Packages) > 0 {
		donorPkgs := make(map[string]manifestPackage, len(s.wtManifest.Packages))
		if s.donorManifest != nil {
			for _, dp := range s.donorManifest.Packages {
				donorPkgs[dp.Name] = dp
			}
		}
		donorPkgsRoot := ""
		if chosenDonor != "" {
			donorPkgsRoot = resolvePackagesDirPath(chosenDonor, s.donorManifest)
		}
		localPkgsRoot := resolvePackagesDirPath(projRoot, s.wtManifest)

		for _, wp := range s.wtManifest.Packages {
			found := false
			isPathDirect := wp.Type == "path" && !wp.Copy
			if isPathDirect && projRoot != "" {
				if addSearch(manifestPkgLibDir(projRoot, localPkgsRoot, wp)) {
					found = true
				}
				if chosenDonor != "" && chosenDonor != projRoot {
					dp, hasDP := donorPkgs[wp.Name]
					if !hasDP || !manifestPkgMatchesDonor(projRoot, chosenDonor, wp, dp) {
						out.allManifestRevsMatch = false
					}
				}
			}
			if !found && donorPkgsRoot != "" {
				if chosenDonor == projRoot {
					if addSearch(manifestPkgLibDir(projRoot, donorPkgsRoot, wp)) {
						found = true
					}
				} else {
					dp, hasDP := donorPkgs[wp.Name]
					if hasDP && manifestPkgMatchesDonor(projRoot, chosenDonor, wp, dp) {
						if addSearch(manifestPkgLibDir(chosenDonor, donorPkgsRoot, dp)) {
							found = true
						}
					} else {
						out.allManifestRevsMatch = false
						if rootLibDir, ok := donorRootPkgLibDir(ctx, projRoot, chosenDonor, s.donorManifest, wp); ok {
							if addSearch(rootLibDir) {
								found = true
							}
						}
					}
				}
			} else if !isPathDirect {
				out.allManifestRevsMatch = false
			}
			if !found && projRoot != "" && projRoot != chosenDonor && localPkgsRoot != "" {
				if addSearch(manifestPkgLibDir(projRoot, localPkgsRoot, wp)) {
					found = true
				}
			}
			if !found {
				out.missing = append(out.missing, wp.Name)
			}
		}
	} else if chosenDonor != "" && projRoot == "" {
		pkgsRoot := resolvePackagesDirPath(chosenDonor, s.donorManifest)
		if s.donorManifest != nil && len(s.donorManifest.Packages) > 0 {
			pkgs := append([]manifestPackage(nil), s.donorManifest.Packages...)
			sort.Slice(pkgs, func(i, j int) bool { return pkgs[i].Name < pkgs[j].Name })
			for _, dp := range pkgs {
				addSearch(manifestPkgLibDir(chosenDonor, pkgsRoot, dp))
			}
		} else if entries, err := os.ReadDir(pkgsRoot); err == nil {
			names := make([]string, 0, len(entries))
			for _, e := range entries {
				names = append(names, e.Name())
			}
			sort.Strings(names)
			for _, n := range names {
				addSearch(filepath.Join(pkgsRoot, n, ".lake", "build", "lib", "lean"))
			}
		}
		addSearch(filepath.Join(chosenDonor, ".lake", "build", "lib", "lean"))
	} else if projRoot != "" && s.donorManifest != nil && len(s.donorManifest.Packages) > 0 {
		out.allManifestRevsMatch = false
	}
	return out
}

// computeManifestEnvDigest computes a lightweight digest of the toolchain, manifest package
// metadata, and canonical package search directory ordering without walking `.lake/packages/`.
// Per-module external `.olean*`/`.ir*` content is hashed transitively in PlanCheck via
// externalImportCache so unrelated external modules never invalidate cache keys.
func computeManifestEnvDigest(tc Toolchain, m *manifestInfo, pkgDirs []ReadOnlySearchDir) Hash256 {
	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFMANIFEST1"))
	fsutil.WriteFramed(h, tc.Digest[:])
	if m != nil {
		if m.FixedToolchain {
			_, _ = h.Write([]byte{1})
		} else {
			_, _ = h.Write([]byte{0})
		}
		pkgs := append([]manifestPackage(nil), m.Packages...)
		sort.Slice(pkgs, func(i, j int) bool { return pkgs[i].Name < pkgs[j].Name })
		for _, p := range pkgs {
			fsutil.WriteFramed(h, []byte(p.Name))
			fsutil.WriteFramed(h, []byte(p.Scope))
			fsutil.WriteFramed(h, []byte(p.Type))
			fsutil.WriteFramed(h, []byte(p.Dir))
			if p.Copy {
				_, _ = h.Write([]byte{1})
			} else {
				_, _ = h.Write([]byte{0})
			}
			fsutil.WriteFramed(h, []byte(p.URL))
			fsutil.WriteFramed(h, []byte(p.Rev))
			fsutil.WriteFramed(h, []byte(p.InputRev))
			fsutil.WriteFramed(h, []byte(p.SubDir))
			fsutil.WriteFramed(h, []byte(p.ConfigFile))
			fsutil.WriteFramed(h, []byte(p.ManifestFile))
			if p.Inherited {
				_, _ = h.Write([]byte{1})
			} else {
				_, _ = h.Write([]byte{0})
			}
		}
	}
	sortedDirs := make([]string, 0, len(pkgDirs))
	seen := make(map[string]bool, len(pkgDirs))
	for _, d := range pkgDirs {
		s := filepath.Clean(string(d))
		if s == "" || seen[s] {
			continue
		}
		seen[s] = true
		sortedDirs = append(sortedDirs, s)
	}
	sort.Strings(sortedDirs)
	for _, d := range sortedDirs {
		fsutil.WriteFramed(h, []byte(d))
	}
	var out Hash256
	copy(out[:], h.Sum(nil))
	return out
}

func computePkgSearchTreeHash(d string) (Hash256, error) {
	return computePkgSearchTreeHashWithOptions(d, fsutil.HashOptions{})
}

func computePkgSearchTreeHashWithOptions(d string, hashOpts fsutil.HashOptions) (Hash256, error) {
	sum, _, err := computePkgSearchTreeHashAndMTime(d, hashOpts)
	return sum, err
}

func computePkgSearchTreeHashAndMTime(d string, hashOpts fsutil.HashOptions) (Hash256, time.Time, error) {
	realRoot, err := filepath.EvalSymlinks(d)
	if err != nil {
		if os.IsNotExist(err) {
			return emptySearchTreeHash(), time.Time{}, nil
		}
		return Hash256{}, time.Time{}, err
	}
	parentLib := filepath.Dir(d)
	withParentNatLibs := filepath.Base(d) == "lean" && filepath.Base(parentLib) == "lib"
	h := sha256.New()
	entries, cErr := fsutil.CollectDirTree(realRoot, nil)
	if cErr != nil {
		if os.IsNotExist(cErr) {
			return emptySearchTreeHash(), time.Time{}, nil
		}
		return Hash256{}, time.Time{}, cErr
	}
	var maxMTime time.Time
	for _, e := range entries {
		if e.Info != nil && e.Info.ModTime().After(maxMTime) {
			maxMTime = e.Info.ModTime()
		}
	}
	if !hashOpts.NoCache && hashOpts.Cache != nil && len(entries) > 0 {
		hashOpts.Cache.PrefetchDir(realRoot)
	}
	if err := fsutil.WriteTreeFileHashesWithOptions(h, entries, hashOpts); err != nil {
		return Hash256{}, time.Time{}, err
	}
	if withParentNatLibs {
		natMax, err := hashNativeLibsInDir(h, parentLib, hashOpts)
		if err != nil {
			return Hash256{}, time.Time{}, err
		}
		if natMax.After(maxMTime) {
			maxMTime = natMax
		}
	}
	var sum Hash256
	copy(sum[:], h.Sum(nil))
	return sum, maxMTime, nil
}

func emptySearchTreeHash() Hash256 {
	sum := sha256.Sum256(nil)
	return Hash256(sum)
}

func hashNativeLibsInDir(h io.Writer, dir string, hashOpts fsutil.HashOptions) (time.Time, error) {
	ents, err := os.ReadDir(dir)
	if err != nil {
		if os.IsNotExist(err) {
			return time.Time{}, nil
		}
		return time.Time{}, err
	}
	sort.Slice(ents, func(i, j int) bool { return ents[i].Name() < ents[j].Name() })
	type natFile struct {
		name string
		path string
		info os.FileInfo
	}
	var libs []natFile
	var maxMTime time.Time
	for _, ent := range ents {
		if ent.IsDir() {
			continue
		}
		name := ent.Name()
		if !isNativeLibFileName(name) {
			continue
		}
		fullPath := filepath.Join(dir, name)
		st, sErr := os.Stat(fullPath)
		if sErr != nil {
			return time.Time{}, sErr
		}
		if st.IsDir() {
			continue
		}
		if mt := donorPartFreshMTime(fullPath, st); mt.After(maxMTime) {
			maxMTime = mt
		}
		libs = append(libs, natFile{name: name, path: fullPath, info: st})
	}
	if !hashOpts.NoCache && hashOpts.Cache != nil && len(libs) > 0 {
		paths := make([]string, len(libs))
		for i, lf := range libs {
			paths[i] = lf.path
		}
		hashOpts.Cache.PrefetchPaths(paths)
	}
	for _, lf := range libs {
		fsutil.WriteFramed(h, []byte("natlib:"+lf.name))
		if err := fsutil.WriteFileHashWithOptions(h, lf.path, lf.info, hashOpts); err != nil {
			return time.Time{}, err
		}
	}
	return maxMTime, nil
}

func isNativeLibFileName(name string) bool {
	return strings.HasSuffix(name, ".so") ||
		strings.Contains(name, ".so.") ||
		strings.HasSuffix(name, ".dylib") ||
		strings.HasSuffix(name, ".dll") ||
		strings.HasSuffix(name, ".a")
}

func externalPackageTreesMatchDonor(layout, donorLayout *ProjectLayout, hashOpts fsutil.HashOptions) bool {
	if layout == nil || donorLayout == nil {
		return false
	}
	if layout.Toolchain.Digest != donorLayout.Toolchain.Digest {
		return false
	}
	if layout.ExternalEnvDigest == donorLayout.ExternalEnvDigest {
		return true
	}
	if len(layout.PackageSearchDirs) != len(donorLayout.PackageSearchDirs) {
		return false
	}
	donorRoot := donorLayout.DonorRoot
	if donorRoot == "" {
		donorRoot = donorLayout.ProjectRoot
	}
	wtManifest, wtErr := lakefile.ReadManifest(layout.ProjectRoot)
	if wtErr != nil {
		if !errors.Is(wtErr, os.ErrNotExist) {
			return false
		}
		wtManifest = &manifestInfo{}
	}
	donorManifest, donorErr := lakefile.ReadManifest(donorRoot)
	if donorErr != nil {
		if !errors.Is(donorErr, os.ErrNotExist) {
			return false
		}
		donorManifest = &manifestInfo{}
	}
	if wtManifest != nil && donorManifest != nil {
		if wtManifest.FixedToolchain != donorManifest.FixedToolchain || len(wtManifest.Packages) != len(donorManifest.Packages) {
			return false
		}
		donorByName := make(map[string]manifestPackage, len(donorManifest.Packages))
		for _, dp := range donorManifest.Packages {
			donorByName[dp.Name] = dp
		}
		for _, wp := range wtManifest.Packages {
			dp, ok := donorByName[wp.Name]
			if !ok || !manifestPkgMatchesDonor(layout.ProjectRoot, donorRoot, wp, dp) || wp.Inherited != dp.Inherited {
				return false
			}
		}
	}
	normHashes := func(root string, dirs []ReadOnlySearchDir) ([]string, bool) {
		out := make([]string, 0, len(dirs))
		for _, pd := range dirs {
			s := filepath.Clean(string(pd))
			rel := s
			if root != "" {
				if r, err := filepath.Rel(root, s); err == nil && IsCleanSubpath(r) {
					rel = filepath.ToSlash(r)
				}
			}
			dHash, err := computePkgSearchTreeHashWithOptions(s, hashOpts)
			if err != nil {
				return nil, false
			}
			out = append(out, rel+"="+dHash.Hex())
		}
		sort.Strings(out)
		return out, true
	}
	wtHashes, okWT := normHashes(layout.ProjectRoot, layout.PackageSearchDirs)
	donorHashes, okDonor := normHashes(donorRoot, donorLayout.PackageSearchDirs)
	if !okWT || !okDonor {
		return false
	}
	for i := range wtHashes {
		if wtHashes[i] != donorHashes[i] {
			return false
		}
	}
	return true
}

// donorContext captures pre-verified donor configuration and freshness timestamps for PlanCheck.
type donorContext struct {
	Layout      *ProjectLayout
	Disabled    bool
	MaxCfgMTime time.Time
}

func donorMaxConfigModTime(donorRoot string) time.Time {
	var maxT time.Time
	for _, name := range []string{"lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json"} {
		st, err := os.Stat(filepath.Join(donorRoot, name))
		if err != nil || st.IsDir() {
			continue
		}
		if st.ModTime().After(maxT) {
			maxT = st.ModTime()
		}
	}
	return maxT
}

type donorContextLoader struct {
	initialized bool
	ctx         *donorContext
}

func (l *donorContextLoader) unusable() bool {
	return l.initialized && (l.ctx == nil || l.ctx.Disabled || l.ctx.Layout == nil)
}

func (l *donorContextLoader) get(ctx context.Context, layout *ProjectLayout, in CheckPlanInput) *donorContext {
	if !l.initialized {
		l.ctx = buildDonorContext(ctx, layout, in)
		l.initialized = true
	}
	return l.ctx
}

// buildDonorContext discovers and validates the donor project's layout compatibility.
func buildDonorContext(ctx context.Context, layout *ProjectLayout, in CheckPlanInput) *donorContext {
	if layout == nil || layout.DonorRoot == "" || layout.DonorLocalBuildDir == "" {
		return nil
	}
	if layout.DonorRoot == layout.ProjectRoot {
		return &donorContext{
			Layout:      layout,
			MaxCfgMTime: donorMaxConfigModTime(layout.DonorRoot),
		}
	}
	hashOpts := fsutil.HashOptions{NoCache: in.NoCache}
	if !in.NoCache {
		hashOpts.Cache = in.DigestCache
	}
	donorLayout, err := discoverProjectWithOptions(ctx, layout.CacheRoot, layout.DonorRoot, "", discoverOptions{
		ClientEnv:      in.ClientEnv,
		EvalHooks:      in.EvalHooks,
		DigestCache:    hashOpts.Cache,
		NoCache:        in.NoCache,
		ReuseToolchain: &layout.Toolchain,
	})
	if err != nil {
		return &donorContext{Disabled: true}
	}
	if !donorLayoutsCompatible(layout, donorLayout, hashOpts) {
		return &donorContext{Disabled: true}
	}
	return &donorContext{
		Layout:      donorLayout,
		MaxCfgMTime: donorMaxConfigModTime(layout.DonorRoot),
	}
}

func cleanStringSlicesEqual(a, b []string) bool {
	ca := mergeCleanStringLists(a)
	cb := mergeCleanStringLists(b)
	if len(ca) != len(cb) {
		return false
	}
	for i := range ca {
		if ca[i] != cb[i] {
			return false
		}
	}
	return true
}

func leanOptsEqual(a, b []LeanOption) bool {
	hA, errA := lakefile.SemanticOptionsHash(a, Hash256{})
	hB, errB := lakefile.SemanticOptionsHash(b, Hash256{})
	return errA == nil && errB == nil && hA == hB
}

func setupSpecsEqual(a, b ModuleSetupSpec) bool {
	return leanOptsEqual(a.SemanticOpts, b.SemanticOpts) &&
		cleanStringSlicesEqual(a.Dynlibs, b.Dynlibs) &&
		cleanStringSlicesEqual(a.Plugins, b.Plugins)
}

func donorLayoutsCompatible(wt, donor *ProjectLayout, hashOpts fsutil.HashOptions) bool {
	if wt == nil || donor == nil {
		return false
	}
	if wt.PackageName != donor.PackageName ||
		wt.PkgBuildType != donor.PkgBuildType ||
		wt.PrecompileModules != donor.PrecompileModules ||
		wt.RequiresModuleSystem != donor.RequiresModuleSystem ||
		wt.AllowNonModules != donor.AllowNonModules {
		return false
	}
	if !leanOptsEqual(wt.SemanticOpts, donor.SemanticOpts) {
		return false
	}
	return externalPackageTreesMatchDonor(wt, donor, hashOpts)
}

type donorLakeTraceOutputs struct {
	IsModule *bool    `json:"m,omitempty"`
	O        []string `json:"o,omitempty"`
}

type donorLakeTraceDoc struct {
	SchemaVersion string                 `json:"schemaVersion,omitempty"`
	DepHash       string                 `json:"depHash,omitempty"`
	Log           *[]donorLakeTraceEntry `json:"log"`
	Outputs       *donorLakeTraceOutputs `json:"outputs,omitempty"`
	Synthetic     bool                   `json:"synthetic,omitempty"`
}

type donorLakeTraceEntry struct {
	Level   string `json:"level"`
	Message string `json:"message"`
}

// donorLakeTraceInfo describes the diagnostics and trust classification extracted
// from a Lake `.trace` sidecar beside a donor `.olean`.
type donorLakeTraceInfo struct {
	Diags         []CachedModuleDiag
	WarnCount     int
	SorryCount    int
	RejectPlan    bool
	TraceOK       bool
	RemoteCacheOK bool
}

// donorTraceSpec names the inputs for reading the Lake `.trace` sidecar of one donor module.
// Worktree paths (projectRoot, modAbsFile, srcDirs) are rehomed under donorRoot to match the
// file names Lake wrote into the donor's trace log.
type donorTraceSpec struct {
	donorBase     string // donor `.olean` path; the trace sits beside it
	projectRoot   string
	donorRoot     string
	modAbsFile    string // worktree module source
	wantIsModule  bool
	minFreshMTime time.Time
	srcDirs       []string // worktree source dirs
}

// parseDonorLakeTraceInfo reads a Lake `.trace` sidecar beside spec.donorBase and extracts
// diagnostics, counts, remote-cache trust status, and rejection status when malformed,
// errored, stale, or mismatched on module mode.
func parseDonorLakeTraceInfo(spec donorTraceSpec) donorLakeTraceInfo {
	if strings.TrimSpace(spec.donorBase) == "" {
		return donorLakeTraceInfo{}
	}
	tracePath := strings.TrimSuffix(spec.donorBase, ".olean") + ".trace"
	traceSt, err := os.Stat(tracePath)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return donorLakeTraceInfo{}
		}
		return donorLakeTraceInfo{RejectPlan: true}
	}
	if traceSt.IsDir() {
		return donorLakeTraceInfo{RejectPlan: true}
	}

	donorModAbs, donorSrcDirs := spec.donorPaths()
	if donorModAbs != "" {
		if srcSt, sErr := os.Stat(donorModAbs); sErr == nil && !srcSt.IsDir() && traceSt.ModTime().Before(srcSt.ModTime()) {
			return donorLakeTraceInfo{}
		}
	}
	if !spec.minFreshMTime.IsZero() && traceSt.ModTime().Before(spec.minFreshMTime) {
		return donorLakeTraceInfo{}
	}

	raw, err := os.ReadFile(tracePath)
	if err != nil {
		return donorLakeTraceInfo{RejectPlan: true}
	}
	var doc donorLakeTraceDoc
	if err := json.Unmarshal(raw, &doc); err != nil {
		return donorLakeTraceInfo{RejectPlan: true}
	}
	if doc.Outputs != nil && doc.Outputs.IsModule != nil && *doc.Outputs.IsModule != spec.wantIsModule {
		return donorLakeTraceInfo{RejectPlan: true}
	}
	if doc.Log == nil {
		if doc.Synthetic {
			return donorLakeTraceInfo{}
		}
		// Lake's remote cache (`lake cache get`) stores `schemaVersion`, `depHash`, and
		// `outputs` without uploading build `log` or `inputs`.
		if strings.TrimSpace(doc.DepHash) != "" && doc.Outputs != nil && len(doc.Outputs.O) > 0 {
			return donorLakeTraceInfo{RemoteCacheOK: true}
		}
		return donorLakeTraceInfo{RejectPlan: true}
	}

	dehydrateRoot := spec.donorRoot
	if dehydrateRoot == "" {
		dehydrateRoot = spec.projectRoot
	}
	info, hasError := summarizeLakeTraceLog(*doc.Log, donorModAbs, dehydrateRoot, donorSrcDirs)
	if hasError {
		return donorLakeTraceInfo{RejectPlan: true}
	}
	if doc.Synthetic {
		return donorLakeTraceInfo{}
	}
	info.TraceOK = true
	return info
}

// donorPaths rehomes the worktree module file and source dirs under the donor root.
// Without both roots it returns them unchanged.
func (spec donorTraceSpec) donorPaths() (string, []string) {
	if spec.projectRoot == "" || spec.donorRoot == "" {
		return spec.modAbsFile, spec.srcDirs
	}
	donorModAbs := spec.modAbsFile
	if rel, rErr := filepath.Rel(spec.projectRoot, spec.modAbsFile); rErr == nil {
		donorModAbs = filepath.Clean(filepath.Join(spec.donorRoot, rel))
	}
	var donorSrcDirs []string
	for _, sd := range spec.srcDirs {
		if strings.TrimSpace(sd) == "" {
			continue
		}
		if rel, rErr := filepath.Rel(spec.projectRoot, sd); rErr == nil {
			donorSrcDirs = append(donorSrcDirs, filepath.Clean(filepath.Join(spec.donorRoot, rel)))
		} else {
			donorSrcDirs = append(donorSrcDirs, sd)
		}
	}
	return donorModAbs, donorSrcDirs
}

// summarizeLakeTraceLog converts Lake trace log entries into cached diagnostics with
// warning and sorry counts, and reports whether any entry is an error.
func summarizeLakeTraceLog(
	entries []donorLakeTraceEntry,
	donorModAbs, dehydrateRoot string,
	donorSrcDirs []string,
) (donorLakeTraceInfo, bool) {
	var info donorLakeTraceInfo
	hasError := false
	for _, entry := range entries {
		lvl := strings.ToLower(strings.TrimSpace(entry.Level))
		switch lvl {
		case "", "trace":
			continue
		case "information":
			lvl = "info"
		case "warn":
			lvl = "warning"
		case "info", "warning", "error":
		default:
			continue
		}
		if lvl == "error" {
			hasError = true
		}
		filePart, line, col, body, hasPos := splitLakeTraceDiagMessage(entry.Message)
		relFile := ""
		if hasPos {
			relFile = DehydrateCachedDiagFile(filePart, donorModAbs, dehydrateRoot, donorSrcDirs...)
		} else {
			line = 1
			col = 0
			body = entry.Message
		}
		isSorry := strings.Contains(body, "declaration uses `sorry`") || strings.Contains(body, "declaration uses 'sorry'")
		if isSorry {
			info.SorryCount++
		}
		if lvl == "warning" {
			info.WarnCount++
		}
		info.Diags = append(info.Diags, CachedModuleDiag{
			RelFile:  relFile,
			Line:     line,
			Col:      col,
			EndLine:  line,
			EndCol:   col,
			Severity: lvl,
			IsSorry:  isSorry,
			Message:  body,
		})
	}
	return info, hasError
}

// splitLakeTraceDiagMessage extracts `<file>:<line>:<col>: <message>` from a Lake trace log entry.
func splitLakeTraceDiagMessage(msg string) (string, int, int, string, bool) {
	firstLine := msg
	tail := ""
	if nl := strings.IndexByte(msg, '\n'); nl >= 0 {
		firstLine = msg[:nl]
		tail = msg[nl:]
	}
	trimmedCR := strings.TrimSuffix(firstLine, "\r")
	searchFrom := 1
	if len(trimmedCR) >= 3 && trimmedCR[1] == ':' && (trimmedCR[2] == '/' || trimmedCR[2] == '\\') {
		searchFrom = 3
	}
	for i := searchFrom; i < len(trimmedCR); i++ {
		if trimmedCR[i] != ':' {
			continue
		}
		c2Rel := strings.IndexByte(trimmedCR[i+1:], ':')
		if c2Rel <= 0 {
			continue
		}
		c2 := i + 1 + c2Rel
		c3Rel := strings.IndexByte(trimmedCR[c2+1:], ':')
		if c3Rel <= 0 {
			continue
		}
		c3 := c2 + 1 + c3Rel
		lineNum, err1 := strconv.Atoi(trimmedCR[i+1 : c2])
		colNum, err2 := strconv.Atoi(trimmedCR[c2+1 : c3])
		if err1 != nil || err2 != nil || lineNum < 1 || colNum < 0 {
			continue
		}
		after := trimmedCR[c3+1:]
		if after != "" && !strings.HasPrefix(after, " ") {
			continue
		}
		headBody := strings.TrimPrefix(after, " ")
		body := headBody + tail
		if headBody == "" && strings.HasPrefix(tail, "\n") {
			body = tail[1:]
		}
		return trimmedCR[:i], lineNum, colNum, body, true
	}
	return "", 0, 0, msg, false
}

var (
	sorryAxNeedle  = []byte("sorryAx")
	sorryAxBufPool = sync.Pool{New: func() any { b := make([]byte, 64*1024+len(sorryAxNeedle)-1); return &b }}
)

// oleanPartsMentionSorryAx conservatively scans `.olean*` binaries for interned `"sorryAx"`.
func oleanPartsMentionSorryAx(oleanParts []string) bool {
	if len(oleanParts) == 0 {
		return true
	}
	bufPtr := sorryAxBufPool.Get().(*[]byte)
	defer sorryAxBufPool.Put(bufPtr)
	for _, p := range oleanParts {
		if fileMentionsSorryAx(p, *bufPtr) {
			return true
		}
	}
	return false
}

func fileMentionsSorryAx(path string, buf []byte) bool {
	f, err := os.Open(path)
	if err != nil {
		return true
	}
	defer func() { _ = f.Close() }()
	overlap := len(sorryAxNeedle) - 1
	for carry := 0; ; {
		n, rErr := f.Read(buf[carry:])
		if n > 0 {
			win := buf[:carry+n]
			if bytes.Contains(win, sorryAxNeedle) {
				return true
			}
			carry = min(len(win), overlap)
			copy(buf[:carry], win[len(win)-carry:])
		}
		if rErr != nil {
			return rErr != io.EOF
		}
	}
}

func donorAssetMatchesWorktree(donorAsset string, olMTime time.Time, wtStamp TrackedAssetStamp) bool {
	if wtStamp.SHA256 == "missing" || wtStamp.SHA256 == "" {
		return false
	}
	dSt, dErr := os.Stat(donorAsset)
	if dErr != nil || dSt.IsDir() || dSt.ModTime().After(olMTime) {
		return false
	}
	donorStamp := readTrackedAssetStamp(donorAsset)
	return donorStamp.SHA256 == wtStamp.SHA256 && donorStamp.Size == wtStamp.Size
}

// donorTrackedInputsFresh verifies tracked include assets and binary deps match the donor build.
func donorTrackedInputsFresh(wtRoot, donorRoot string, pm *PlannedModule, donorLean, donorBaseOlean string) bool {
	if len(pm.TrackedEnvVars) > 0 || pm.HasDynamicEnv {
		return false
	}
	an := pm.Analysis
	if !pm.HasAnalysis {
		an = leanlex.AnalyzeSource(pm.Source)
	}
	if len(an.LiteralGetEnvKeys) > 0 {
		return false
	}
	if len(pm.TrackedAssets) == 0 {
		return true
	}
	olSt, err := os.Stat(donorBaseOlean)
	if err != nil {
		return false
	}
	olMTime := donorPartFreshMTime(donorBaseOlean, olSt)
	assetPaths := an.LiteralIncludePaths
	checkedKeys := make(map[string]struct{}, len(assetPaths))
	for _, rawRel := range assetPaths {
		wtAsset := resolveTrackedAssetPath(wtRoot, pm.AbsFile, rawRel)
		donorAsset := resolveTrackedAssetPath(donorRoot, donorLean, rawRel)
		checkedKeys[trackedAssetKey(wtRoot, wtAsset, rawRel)] = struct{}{}
		if !donorAssetMatchesWorktree(donorAsset, olMTime, readTrackedAssetStamp(wtAsset)) {
			return false
		}
	}
	for k, wtStamp := range pm.TrackedAssets {
		if _, done := checkedKeys[k]; done {
			continue
		}
		if !donorAssetMatchesWorktree(ResolveProjectBinaryPath(donorRoot, filepath.FromSlash(k)), olMTime, wtStamp) {
			return false
		}
	}
	return true
}
