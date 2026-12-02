package workspace

import (
	"context"
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

// Type aliases re-exporting lower-layer value types used throughout workspace planning.
type (
	Hash256           = fsutil.Hash256
	Toolchain         = toolchain.Toolchain
	OverlayDir        = toolchain.OverlayDir
	OverlayLibDir     = toolchain.OverlayLibDir
	ReadOnlySearchDir = toolchain.ReadOnlySearchDir

	LeanOption      = lakefile.LeanOption
	LibTargetSpec   = lakefile.LibTargetSpec
	manifestPackage = lakefile.ManifestPackage
	manifestInfo    = lakefile.ManifestInfo

	ImportSpec       = leanlex.ImportSpec
	ParsedHeader     = leanlex.ParsedHeader
	HeaderRootStatus = leanlex.HeaderRootStatus
)

const (
	HeaderRootAbsent    = leanlex.HeaderRootAbsent
	HeaderRootSelf      = leanlex.HeaderRootSelf
	HeaderRootListed    = leanlex.HeaderRootListed
	HeaderRootUnlisted  = leanlex.HeaderRootUnlisted
	HeaderRootMalformed = leanlex.HeaderRootMalformed
)

// WorktreeKey returns the deterministic single-segment hex key identifying canonWT
// inside `<cacheDir>/worktrees/<key>`.
func WorktreeKey(canonWT string) string {
	sum := sha256.Sum256([]byte("overlay-v1:" + filepath.Clean(canonWT)))
	return fsutil.Hash256(sum).Hex()
}

// overlayPaths returns the per-worktree scratch directory under `<cacheDir>/worktrees/<key>`,
// its lib dir, and the canonicalized worktree directory.
func overlayPaths(cacheRoot, worktreeDir string) (OverlayDir, OverlayLibDir, string, error) {
	resolvedCache, err := fsutil.ResolveCacheDir(cacheRoot)
	if err != nil {
		return "", "", "", err
	}
	canonWT, err := toolchain.CanonicalPathAllowMissingTail(worktreeDir)
	if err != nil {
		return "", "", "", err
	}
	key := WorktreeKey(canonWT)
	ovRoot := OverlayDir(filepath.Join(resolvedCache, "worktrees", key))
	return ovRoot, ovRoot.LibDir(), canonWT, nil
}

// ProjectLayout is the discovered project configuration, toolchain, donor, and search environment.
type ProjectLayout struct {
	ProjectRoot          string
	WorktreeKeyDir       string
	DonorRoot            string
	PackageName          string
	PkgBuildType         string
	PrecompileModules    bool
	RequiresModuleSystem bool
	AllowNonModules      bool
	Requires             []string
	ExternLibs           []string
	PkgDynlibs           []string
	PkgPlugins           []string
	DefaultTargets       []string
	SrcDirs              []string
	Libs                 []LibTargetSpec
	PkgWeakArgOpts       []LeanOption
	PkgMoreArgOpts       []LeanOption
	PkgWeakMaxMemoryMB   int64
	PkgMoreMaxMemoryMB   int64
	MaxMemoryMB          int64
	PkgLeanOpts          []LeanOption
	SemanticOpts         []LeanOption
	Toolchain            Toolchain
	MaxInstanceMB        int64
	ProjectConfigPath    string
	CacheRoot            string
	OverlayRoot          OverlayDir
	OverlayLib           OverlayLibDir
	DonorOverlayLib      OverlayLibDir
	PackageSearchDirs    []ReadOnlySearchDir
	DonorLocalBuildDir   ReadOnlySearchDir
	MissingPackages      []string
	ExternalEnvDigest    Hash256
}

// discoverOptions configures project discovery.
type discoverOptions struct {
	ClientEnv   map[string]string
	EvalHooks   *lakefile.EvalHooks
	DigestCache fsutil.FileDigestCache
	NoCache     bool
}

// ModuleSetupSpec contains the per-module Lean options, target flags, and native plugin/dynlib dependencies.
type ModuleSetupSpec struct {
	PackageName          string       `json:"package_name,omitempty"`
	LibName              string       `json:"lib_name,omitempty"`
	BuildType            string       `json:"build_type,omitempty"`
	PrecompileModules    bool         `json:"precompile_modules,omitempty"`
	RequiresModuleSystem bool         `json:"requires_module_system,omitempty"`
	AllowNonModules      bool         `json:"allow_non_modules,omitempty"`
	CLIArgOpts           []LeanOption `json:"cli_arg_opts,omitempty"`
	SetupOpts            []LeanOption `json:"setup_opts,omitempty"`
	SemanticOpts         []LeanOption `json:"semantic_opts,omitempty"`
	Dynlibs              []string     `json:"dynlibs,omitempty"`
	Plugins              []string     `json:"plugins,omitempty"`
	MaxMemoryMB          int64        `json:"max_memory_mb,omitempty"`
}

// discoverProject discovers a project workspace using default fail-closed options.
func discoverProject(ctx context.Context, cacheRoot, worktreeOrFile, donorOverride string) (*ProjectLayout, error) {
	return discoverProjectWithOptions(ctx, cacheRoot, worktreeOrFile, donorOverride, discoverOptions{})
}

// discoverProjectWithOptions resolves project root, Lake configuration, toolchain, donor packages,
// and external dependency digest for a worktree or standalone file.
func discoverProjectWithOptions(ctx context.Context, cacheRoot, worktreeOrFile, donorOverride string, opts discoverOptions) (*ProjectLayout, error) {
	resolvedCache, err := fsutil.ResolveCacheDir(cacheRoot)
	if err != nil {
		return nil, err
	}
	startPath := strings.TrimSpace(worktreeOrFile)
	if startPath == "" {
		wd, wErr := os.Getwd()
		if wErr != nil {
			return nil, wErr
		}
		startPath = wd
	}
	canonStart, err := toolchain.CanonicalPathAllowMissingTail(startPath)
	if err != nil {
		return nil, err
	}
	searchDir, err := toolchain.AnchorExistingDir(canonStart)
	if err != nil {
		return nil, err
	}
	if st, sErr := os.Stat(canonStart); sErr == nil && !st.IsDir() {
		searchDir = filepath.Dir(canonStart)
	}

	projRoot, lakePath, lakeKind := lakefile.FindLakeProjectRoot(searchDir)
	wtKeyDir := projRoot
	if wtKeyDir == "" {
		wtKeyDir = searchDir
	}
	ovRoot, ovLib, canonicalWT, err := overlayPaths(resolvedCache, wtKeyDir)
	if err != nil {
		return nil, err
	}

	explicitDonor := strings.TrimSpace(donorOverride)
	envDonor := ""
	if opts.ClientEnv != nil {
		envDonor = strings.TrimSpace(opts.ClientEnv["LEAN_FAST_DONOR"])
	}
	recordedDonor := readDonorRecord(ovRoot)
	commondirDonor := DetectGitWorktreePrimaryRepo(canonicalWT)

	var fallbackTCDirs []string
	for _, d := range []string{explicitDonor, envDonor, recordedDonor, commondirDonor} {
		if strings.TrimSpace(d) != "" {
			fallbackTCDirs = append(fallbackTCDirs, d)
		}
	}

	tcStart := canonicalWT
	if projRoot != "" {
		tcStart = projRoot
	}
	var tcCache fsutil.FileDigestCache
	if !opts.NoCache {
		tcCache = opts.DigestCache
	}
	tc, err := toolchain.Resolve(ctx, tcStart, toolchain.ResolveOptions{
		ClientEnv:    opts.ClientEnv,
		FallbackDirs: fallbackTCDirs,
		DigestCache:  tcCache,
		BypassCache:  opts.NoCache,
	})
	if err != nil {
		return nil, err
	}

	projCfg, projCfgPath, err := LoadProjectConfig(projRoot, canonicalWT, commondirDonor)
	if err != nil {
		return nil, err
	}

	var cfg lakefile.Config
	if lakePath != "" {
		cfg, err = lakefile.Load(ctx, tc, projRoot, lakePath, lakeKind, lakefile.LoadOptions{
			ClientEnv: opts.ClientEnv,
			EvalHooks: opts.EvalHooks,
		})
		if err != nil {
			return nil, err
		}
	}

	var wtManifest *manifestInfo
	if projRoot != "" {
		if m, mErr := lakefile.ReadManifest(projRoot); mErr == nil {
			wtManifest = m
		} else if !os.IsNotExist(mErr) {
			return nil, fmt.Errorf("read %s: %w", filepath.Join(projRoot, "lake-manifest.json"), mErr)
		}
	}

	srcDirs := buildProjectSrcDirs(projRoot, canonicalWT, cfg)

	donorRoot, pkgDirs, donorLocalBuild, donorOverlayLib, missingPkgs, err := resolveDonorAndPackages(
		resolvedCache, canonicalWT, projRoot, tc, wtManifest, explicitDonor, envDonor, recordedDonor, commondirDonor,
	)
	if err != nil {
		return nil, err
	}
	if projCfgPath == "" && donorAppliesToProjectConfig(ctx, tc, opts, projRoot, cfg.PkgName, donorRoot, recordedDonor, commondirDonor) {
		projCfg, projCfgPath, err = LoadProjectConfig(donorRoot)
		if err != nil {
			return nil, err
		}
	}
	if len(cfg.Requires) > 0 {
		haveManifest := make(map[string]bool)
		if wtManifest != nil {
			for _, wp := range wtManifest.Packages {
				haveManifest[strings.ToLower(wp.Name)] = true
			}
		}
		haveMissing := make(map[string]bool, len(missingPkgs))
		for _, m := range missingPkgs {
			haveMissing[strings.ToLower(m)] = true
		}
		for _, req := range cfg.Requires {
			low := strings.ToLower(req)
			if !haveManifest[low] && !haveMissing[low] {
				haveMissing[low] = true
				missingPkgs = append(missingPkgs, req)
			}
		}
		sort.Strings(missingPkgs)
	}

	extDigest := computeManifestEnvDigest(tc, wtManifest, pkgDirs)

	return &ProjectLayout{
		ProjectRoot:          projRoot,
		WorktreeKeyDir:       canonicalWT,
		DonorRoot:            donorRoot,
		PackageName:          cfg.PkgName,
		PkgBuildType:         cfg.PkgBuildType,
		PrecompileModules:    cfg.PrecompileModules,
		RequiresModuleSystem: cfg.RequiresModuleSystem,
		AllowNonModules:      cfg.AllowNonModules,
		Requires:             cfg.Requires,
		ExternLibs:           cfg.ExternLibs,
		PkgDynlibs:           cfg.PkgDynlibs,
		PkgPlugins:           cfg.PkgPlugins,
		DefaultTargets:       cfg.DefaultTargets,
		SrcDirs:              srcDirs,
		Libs:                 cfg.Libs,
		PkgWeakArgOpts:       cfg.PkgWeakArgOpts,
		PkgMoreArgOpts:       cfg.PkgMoreArgOpts,
		PkgWeakMaxMemoryMB:   cfg.PkgWeakMaxMemoryMB,
		PkgMoreMaxMemoryMB:   cfg.PkgMoreMaxMemoryMB,
		MaxMemoryMB:          cfg.PkgMaxMemoryMB,
		PkgLeanOpts:          cfg.PkgLeanOpts,
		SemanticOpts:         cfg.SemanticOpts,
		Toolchain:            tc,
		MaxInstanceMB:        projCfg.MaxInstanceMB,
		ProjectConfigPath:    projCfgPath,
		CacheRoot:            resolvedCache,
		OverlayRoot:          ovRoot,
		OverlayLib:           ovLib,
		DonorOverlayLib:      donorOverlayLib,
		PackageSearchDirs:    pkgDirs,
		DonorLocalBuildDir:   donorLocalBuild,
		MissingPackages:      missingPkgs,
		ExternalEnvDigest:    extDigest,
	}, nil
}

// SetupSpecForFile resolves effective Lean options, target flags, dynlibs, and plugins for absFile.
func (p *ProjectLayout) SetupSpecForFile(absFile string) ModuleSetupSpec {
	if p == nil {
		return ModuleSetupSpec{}
	}
	clean := filepath.Clean(absFile)
	if lib, ok := selectBestMatchingLib(clean, p.Libs); ok {
		bt := lakefile.EffectiveBuildType(p.PkgBuildType, lib.BuildType)
		cliOpts := lakefile.FoldLeanOptions(p.PkgWeakArgOpts, lib.WeakArgOpts, p.PkgMoreArgOpts, lib.MoreArgOpts)
		setupOpts := lakefile.FoldLeanOptions(lakefile.BuildTypeLeanOptions(bt), p.PkgLeanOpts, lib.LeanOpts)
		return ModuleSetupSpec{
			PackageName:          p.PackageName,
			LibName:              lib.Name,
			BuildType:            bt,
			PrecompileModules:    p.PrecompileModules || lib.PrecompileModules,
			RequiresModuleSystem: p.RequiresModuleSystem || lib.RequiresModuleSystem,
			AllowNonModules:      p.AllowNonModules || lib.AllowNonModules,
			CLIArgOpts:           cliOpts,
			SetupOpts:            setupOpts,
			SemanticOpts:         lakefile.FoldLeanOptions(cliOpts, setupOpts),
			Dynlibs:              mergeCleanStringLists(p.PkgDynlibs, lib.Dynlibs),
			Plugins:              mergeCleanStringLists(p.PkgPlugins, lib.Plugins),
			MaxMemoryMB:          lib.MaxMemoryMB,
		}
	}
	bt := lakefile.EffectiveBuildType(p.PkgBuildType, "")
	cliOpts := lakefile.FoldLeanOptions(p.PkgWeakArgOpts, p.PkgMoreArgOpts)
	setupOpts := lakefile.FoldLeanOptions(lakefile.BuildTypeLeanOptions(bt), p.PkgLeanOpts)
	return ModuleSetupSpec{
		PackageName:          p.PackageName,
		BuildType:            bt,
		PrecompileModules:    p.PrecompileModules,
		RequiresModuleSystem: p.RequiresModuleSystem,
		AllowNonModules:      p.AllowNonModules,
		CLIArgOpts:           cliOpts,
		SetupOpts:            setupOpts,
		SemanticOpts:         lakefile.FoldLeanOptions(cliOpts, setupOpts),
		Dynlibs:              mergeCleanStringLists(p.PkgDynlibs),
		Plugins:              mergeCleanStringLists(p.PkgPlugins),
		MaxMemoryMB:          p.MaxMemoryMB,
	}
}

// semanticOptsForFile returns effective Lean semantic options for absFile.
func (p *ProjectLayout) semanticOptsForFile(absFile string) []LeanOption {
	return p.SetupSpecForFile(absFile).SemanticOpts
}

func mergeCleanStringLists(lists ...[]string) []string {
	seen := make(map[string]bool)
	var out []string
	for _, list := range lists {
		for _, item := range list {
			c := strings.TrimSpace(item)
			if c == "" || seen[c] {
				continue
			}
			seen[c] = true
			out = append(out, c)
		}
	}
	return out
}

// buildProjectSrcDirs returns unique candidate Lean source roots in search precedence order.
func buildProjectSrcDirs(projRoot, canonicalWT string, cfg lakefile.Config) []string {
	if projRoot == "" {
		return []string{canonicalWT}
	}
	seen := make(map[string]bool)
	var out []string
	add := func(d string) {
		c := filepath.Clean(d)
		if !seen[c] {
			seen[c] = true
			out = append(out, c)
		}
	}
	for _, lib := range cfg.Libs {
		if !lib.IsExe {
			add(lib.SrcDir)
		}
	}
	pkgSrc := projRoot
	if cfg.PkgSrcDir != "" && cfg.PkgSrcDir != "." {
		pkgSrc = lakefile.ResolveSubPath(projRoot, cfg.PkgSrcDir)
	}
	add(pkgSrc)
	for _, lib := range cfg.Libs {
		if lib.IsExe {
			add(lib.SrcDir)
		}
	}
	return out
}

// IsCleanSubpath reports whether rel stays strictly within its base directory.
func IsCleanSubpath(rel string) bool {
	return rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator)) && !filepath.IsAbs(rel)
}

func isDir(p string) bool {
	if p == "" {
		return false
	}
	st, err := os.Stat(p)
	return err == nil && st.IsDir()
}

type libFileMatch struct {
	mod       string
	tier      int
	specScore int
	srcDirLen int
	isExe     bool
}

func matchFileToLib(absFile string, lib LibTargetSpec) (libFileMatch, bool) {
	rel, err := filepath.Rel(lib.SrcDir, absFile)
	if err != nil || !IsCleanSubpath(rel) || filepath.Ext(rel) != ".lean" {
		return libFileMatch{}, false
	}
	mod := leanlex.SlashPathToModule(filepath.ToSlash(strings.TrimSuffix(rel, ".lean")))
	if len(lib.Roots) == 0 && len(lib.Globs) == 0 {
		if lib.IsExe {
			return libFileMatch{}, false
		}
		return libFileMatch{
			mod:       mod,
			tier:      1,
			specScore: 0,
			srcDirLen: len(lib.SrcDir),
		}, true
	}

	bestTier := 0
	bestScore := -1
	update := func(tier, score int) {
		if tier > bestTier || (tier == bestTier && score > bestScore) {
			bestTier = tier
			bestScore = score
		}
	}
	for _, r := range lib.Roots {
		if mod == r {
			update(3, len(r)*2+1)
		} else if !lib.IsExe && strings.HasPrefix(mod, r+".") {
			update(2, len(r))
		}
	}
	for _, g := range lib.Globs {
		if !matchLakeGlob(g, mod) {
			continue
		}
		switch {
		case strings.HasSuffix(g, ".*"):
			update(3, len(strings.TrimSuffix(g, ".*"))*2)
		case strings.HasSuffix(g, ".+"):
			update(3, len(strings.TrimSuffix(g, ".+"))*2)
		default:
			update(3, len(g)*2+1)
		}
	}
	if bestTier == 0 {
		return libFileMatch{}, false
	}
	return libFileMatch{
		mod:       mod,
		tier:      bestTier,
		specScore: bestScore,
		srcDirLen: len(lib.SrcDir),
		isExe:     lib.IsExe,
	}, true
}

func libMatchBetter(cand, cur libFileMatch) bool {
	if cand.tier != cur.tier {
		return cand.tier > cur.tier
	}
	if cand.specScore != cur.specScore {
		return cand.specScore > cur.specScore
	}
	if cand.srcDirLen != cur.srcDirLen {
		return cand.srcDirLen > cur.srcDirLen
	}
	return !cand.isExe && cur.isExe
}

// selectBestMatchingLib chooses the most specific library or executable target owning cleanAbsFile.
func selectBestMatchingLib(cleanAbsFile string, libs []LibTargetSpec) (LibTargetSpec, bool) {
	var bestLib LibTargetSpec
	var bestMatch libFileMatch
	matched := false
	for _, lib := range libs {
		m, ok := matchFileToLib(cleanAbsFile, lib)
		if !ok {
			continue
		}
		if !matched || libMatchBetter(m, bestMatch) {
			bestLib = lib
			bestMatch = m
			matched = true
		}
	}
	return bestLib, matched
}

// matchLakeGlob reports whether mod matches a Lake glob specification (`X`, `X.*`, or `X.+`).
func matchLakeGlob(glob, mod string) bool {
	switch {
	case strings.HasSuffix(glob, ".*"):
		prefix := strings.TrimSuffix(glob, ".*")
		return mod == prefix || strings.HasPrefix(mod, prefix+".")
	case strings.HasSuffix(glob, ".+"):
		prefix := strings.TrimSuffix(glob, ".+")
		return strings.HasPrefix(mod, prefix+".")
	default:
		return mod == glob
	}
}

func sameCanonicalDir(a, b string) bool {
	if strings.TrimSpace(a) == "" || strings.TrimSpace(b) == "" {
		return false
	}
	ca, errA := toolchain.CanonicalPathAllowMissingTail(a)
	cb, errB := toolchain.CanonicalPathAllowMissingTail(b)
	if errA != nil || errB != nil {
		return filepath.Clean(a) == filepath.Clean(b)
	}
	return ca == cb
}

func donorAppliesToProjectConfig(
	ctx context.Context,
	tc Toolchain,
	opts discoverOptions,
	projRoot, projPkgName, donorRoot, recordedDonor, commondirDonor string,
) bool {
	if strings.TrimSpace(donorRoot) == "" {
		return false
	}
	// Standalone files outside any Lake project inherit the resolved donor's defaults.
	if strings.TrimSpace(projRoot) == "" {
		return true
	}
	if sameCanonicalDir(donorRoot, recordedDonor) || sameCanonicalDir(donorRoot, commondirDonor) {
		return true
	}
	if strings.TrimSpace(projPkgName) == "" {
		return false
	}
	dRoot, dLakePath, dKind := lakefile.FindLakeProjectRoot(donorRoot)
	if dLakePath == "" {
		return false
	}
	dCfg, err := lakefile.Load(ctx, tc, dRoot, dLakePath, dKind, lakefile.LoadOptions{
		ClientEnv: opts.ClientEnv,
		EvalHooks: opts.EvalHooks,
	})
	if err != nil || strings.TrimSpace(dCfg.PkgName) == "" {
		return false
	}
	return strings.EqualFold(strings.TrimSpace(dCfg.PkgName), strings.TrimSpace(projPkgName))
}
