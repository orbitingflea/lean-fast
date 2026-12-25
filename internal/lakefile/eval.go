package lakefile

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
	"sync"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

type evalOptJSON struct {
	Name  string `json:"name"`
	Value any    `json:"value"`
}

type evalResultJSON struct {
	PkgName              string        `json:"pkg_name"`
	SrcDir               string        `json:"src_dir"`
	PackagesDir          string        `json:"packages_dir"`
	BuildType            string        `json:"build_type"`
	PrecompileModules    bool          `json:"precompile_modules"`
	RequiresModuleSystem bool          `json:"requires_module_system"`
	AllowNonModules      bool          `json:"allow_non_modules"`
	PkgWeakArgs          []string      `json:"pkg_weak_args"`
	PkgMoreArgs          []string      `json:"pkg_more_args"`
	PkgLeanOptions       []evalOptJSON `json:"pkg_lean_options"`
	Requires             []string      `json:"requires"`
	ExternLibs           []string      `json:"extern_libs"`
	DefaultTargets       []string      `json:"default_targets"`
	Libs                 []evalLibJSON `json:"libs"`
	Exes                 []evalExeJSON `json:"exes"`
}

type evalLibJSON struct {
	Name                 string        `json:"name"`
	SrcDir               string        `json:"src_dir"`
	Roots                []string      `json:"roots"`
	Globs                []string      `json:"globs"`
	BuildType            string        `json:"build_type"`
	PrecompileModules    bool          `json:"precompile_modules"`
	RequiresModuleSystem bool          `json:"requires_module_system"`
	AllowNonModules      bool          `json:"allow_non_modules"`
	WeakArgs             []string      `json:"weak_args"`
	MoreArgs             []string      `json:"more_args"`
	LeanOptions          []evalOptJSON `json:"lean_options"`
}

type evalExeJSON struct {
	Name                 string        `json:"name"`
	SrcDir               string        `json:"src_dir"`
	Root                 string        `json:"root"`
	BuildType            string        `json:"build_type"`
	RequiresModuleSystem bool          `json:"requires_module_system"`
	AllowNonModules      bool          `json:"allow_non_modules"`
	WeakArgs             []string      `json:"weak_args"`
	MoreArgs             []string      `json:"more_args"`
	LeanOptions          []evalOptJSON `json:"lean_options"`
}

type evalCacheKey struct {
	fileHash string
	depsHash string
	tcDigest fsutil.Hash256
	envHash  fsutil.Hash256
}

var evalCache struct {
	mu sync.Mutex
	m  map[evalCacheKey]Config
}

const lakeEvalScript = `
import Lake
import Lake.Load
open Lake Lean System

private def lfOptValJson : LeanOptionValue → Json
  | .ofString s => Json.str s
  | .ofBool b => Json.bool b
  | .ofNat n => Json.num n

private def lfOptsJson (opts : Array LeanOption) : Json :=
  Json.arr <| opts.map fun o =>
    Json.mkObj [("name", Json.str o.name.toString), ("value", lfOptValJson o.value)]

-- Matches Lake.Glob.toString: .submodules is ".+" (excludes root), .andSubmodules is ".*" (includes root).
private def lfGlobStr : Glob → String
  | .one n => n.toString
  | .submodules n => n.toString ++ ".+"
  | .andSubmodules n => n.toString ++ ".*"

#eval show IO Unit from do
  let some sysStr ← IO.getEnv "LF_EVAL_SYSROOT" | throw <| IO.userError "missing LF_EVAL_SYSROOT"
  let some wsStr ← IO.getEnv "LF_EVAL_WSDIR" | throw <| IO.userError "missing LF_EVAL_WSDIR"
  let some cfgStr ← IO.getEnv "LF_EVAL_CFGFILE" | throw <| IO.userError "missing LF_EVAL_CFGFILE"
  let sysroot : FilePath := sysStr
  let leanInst ← LeanInstall.get sysroot
  let lakeInst : LakeInstall := { home := sysroot, lake := sysroot / "bin" / "lake" }
  let lakeEnv ← match ← (Lake.Env.compute lakeInst leanInst none).toIO' with
    | .ok e => pure e
    | .error e => throw <| IO.userError e
  let cfg : LoadConfig := {
    lakeEnv
    wsDir := wsStr
    pkgDir := wsStr
    configFile := cfgStr
    configLang? := some .lean
    reconfigure := true
    updateDeps := false
    updateToolchain := false
  }
  let ws ← match ← (Lake.loadWorkspaceRoot cfg).run with
    | .ok ws _ => pure ws
    | .error _ log =>
      let msgs := log.entries.map (·.message)
      throw <| IO.userError s!"load failed: {String.intercalate "; " msgs.toList}"
  let r := ws.root
  let j := Json.mkObj [
    ("pkg_name", Json.str r.prettyName),
    ("src_dir", Json.str r.config.srcDir.toString),
    ("packages_dir", Json.str r.config.packagesDir.toString),
    ("build_type", Json.str (toString r.buildType)),
    ("precompile_modules", Json.bool r.config.precompileModules),
    ("requires_module_system", Json.bool r.config.requiresModuleSystem),
    ("allow_non_modules", Json.bool r.config.allowNonModules),
    ("pkg_weak_args", toJson r.config.weakLeanArgs),
    ("pkg_more_args", toJson r.config.moreLeanArgs),
    ("pkg_lean_options", lfOptsJson r.config.leanOptions),
    ("requires", toJson <| r.depConfigs.map (·.name.toString)),
    ("extern_libs", toJson <| r.externLibs.map (·.name.toString)),
    ("default_targets", toJson <| r.defaultTargets.map (·.toString)),
    ("libs", Json.arr <| r.leanLibs.map fun l => Json.mkObj [
      ("name", Json.str l.name.toString),
      ("src_dir", Json.str l.config.srcDir.toString),
      ("roots", toJson <| l.roots.map (·.toString)),
      ("globs", toJson <| l.config.globs.map lfGlobStr),
      ("build_type", Json.str (toString l.buildType)),
      ("precompile_modules", Json.bool l.config.precompileModules),
      ("requires_module_system", Json.bool l.config.requiresModuleSystem),
      ("allow_non_modules", Json.bool l.config.allowNonModules),
      ("weak_args", toJson l.config.weakLeanArgs),
      ("more_args", toJson l.config.moreLeanArgs),
      ("lean_options", lfOptsJson l.config.leanOptions)
    ]),
    ("exes", Json.arr <| r.leanExes.map fun e => Json.mkObj [
      ("name", Json.str e.name.toString),
      ("src_dir", Json.str e.config.srcDir.toString),
      ("root", Json.str e.config.root.toString),
      ("build_type", Json.str (toString e.toLeanLib.buildType)),
      ("requires_module_system", Json.bool e.config.toLeanConfig.requiresModuleSystem),
      ("allow_non_modules", Json.bool e.config.toLeanConfig.allowNonModules),
      ("weak_args", toJson e.config.weakLeanArgs),
      ("more_args", toJson e.config.moreLeanArgs),
      ("lean_options", lfOptsJson e.config.leanOptions)
    ])
  ]
  IO.println ("LF_LAKEVAL_JSON=" ++ j.compress)
`

func evalViaLean(ctx context.Context, tc toolchain.Toolchain, projRoot, lakePath string, clientEnv map[string]string, hooks *EvalHooks) (Config, error) {
	data, err := os.ReadFile(lakePath)
	if err != nil {
		return Config{}, err
	}
	fSum := sha256.Sum256(data)
	depsHash := hashLakeHelperImports(projRoot, data)
	key := evalCacheKey{
		fileHash: hex.EncodeToString(fSum[:]),
		depsHash: depsHash,
		tcDigest: tc.Digest,
		envHash:  hashEvalLakeEnv(clientEnv),
	}
	evalCache.mu.Lock()
	cached, ok := evalCache.m[key]
	evalCache.mu.Unlock()
	if ok {
		return cloneConfigForRoot(cached, projRoot), nil
	}

	tmpDir, err := os.MkdirTemp("", "lean-fast-lakeeval-*")
	if err != nil {
		return Config{}, err
	}
	defer func() { _ = os.RemoveAll(tmpDir) }()

	entries, err := os.ReadDir(projRoot)
	if err != nil {
		return Config{}, err
	}
	for _, ent := range entries {
		if ent.Name() == ".lake" {
			continue
		}
		_ = os.Symlink(filepath.Join(projRoot, ent.Name()), filepath.Join(tmpDir, ent.Name()))
	}
	tmpCfg := filepath.Join(tmpDir, "lakefile.lean")
	if _, err := os.Lstat(tmpCfg); err != nil {
		if err := os.WriteFile(tmpCfg, data, 0o600); err != nil {
			return Config{}, err
		}
	}

	var args []string
	shlibName := "libLake_shared.so"
	if runtime.GOOS == "darwin" {
		shlibName = "libLake_shared.dylib"
	} else if runtime.GOOS == "windows" {
		shlibName = "libLake_shared.dll"
	}
	shlibPath := filepath.Join(string(tc.Sysroot.LibLeanDir()), shlibName)
	if _, sErr := os.Stat(shlibPath); sErr == nil {
		args = append(args, "--load-dynlib="+shlibPath)
	}
	args = append(args, "--stdin")

	if hooks != nil && hooks.AcquireSlot != nil {
		release, aErr := hooks.AcquireSlot(ctx)
		if aErr != nil {
			return Config{}, aErr
		}
		if release != nil {
			defer release()
		}
	}

	baseEnv := toolchain.StripUnsafeToolchainEnv(os.Environ(), clientEnv)
	baseEnv = append(baseEnv,
		"LF_EVAL_SYSROOT="+string(tc.Sysroot),
		"LF_EVAL_WSDIR="+tmpDir,
		"LF_EVAL_CFGFILE="+tmpCfg,
	)
	bin := tc.Sysroot.BinLean()
	if hooks != nil && hooks.WrapCommand != nil {
		bin, args, baseEnv = hooks.WrapCommand(bin, args, baseEnv)
	}
	cmd := exec.CommandContext(ctx, bin, args...)
	cmd.Dir = tmpDir
	cmd.Env = baseEnv
	cmd.Stdin = strings.NewReader(lakeEvalScript)
	var outBuf bytes.Buffer
	cmd.Stdout = &outBuf
	cmd.Stderr = &outBuf
	setEvalProcAttrs(cmd)
	if startErr := cmd.Start(); startErr != nil {
		return Config{}, fmt.Errorf("evaluate %s via Lake: %w", lakePath, startErr)
	}
	var finish func() error
	if hooks != nil && hooks.TrackProcess != nil && cmd.Process != nil {
		finish = hooks.TrackProcess(cmd.Process.Pid, lakePath)
	}
	runErr := cmd.Wait()
	if finish != nil {
		if kErr := finish(); kErr != nil && runErr != nil {
			return Config{}, kErr
		}
	}

	const marker = "LF_LAKEVAL_JSON="
	var rawJSON string
	for _, line := range strings.Split(outBuf.String(), "\n") {
		if strings.HasPrefix(line, marker) {
			rawJSON = strings.TrimPrefix(line, marker)
			break
		}
	}
	if runErr != nil || rawJSON == "" {
		msg := strings.TrimSpace(outBuf.String())
		if runErr != nil && msg == "" {
			msg = runErr.Error()
		}
		return Config{}, fmt.Errorf("evaluate %s via Lake: %s", lakePath, msg)
	}

	var evalRes evalResultJSON
	if err := json.Unmarshal([]byte(rawJSON), &evalRes); err != nil {
		return Config{}, fmt.Errorf("decode evaluated %s: %w", lakePath, err)
	}
	cfg, err := buildConfigFromEval(projRoot, evalRes)
	if err != nil {
		return Config{}, err
	}

	evalCache.mu.Lock()
	if evalCache.m == nil {
		evalCache.m = make(map[evalCacheKey]Config)
	}
	evalCache.m[key] = cloneConfigForRoot(cfg, projRoot)
	evalCache.mu.Unlock()
	return cfg, nil
}

// hashLakeHelperImports hashes any local helper `.lean` files transitively imported by lakefile.lean
// inside projRoot so edits to local lakefile support modules invalidate evalCache.
func hashLakeHelperImports(projRoot string, lakeData []byte) string {
	visited := make(map[string]bool)
	var files []string
	var scanImports func(src []byte)
	scanImports = func(src []byte) {
		hdr, err := leanlex.ScanHeader(src)
		if err != nil {
			return
		}
		for _, imp := range hdr.Imports {
			if imp.Module == "Init" || imp.Module == "Lake" || strings.HasPrefix(imp.Module, "Lake.") || strings.HasPrefix(imp.Module, "Lean.") {
				continue
			}
			segs := leanlex.SplitModuleSegments(imp.Module)
			if len(segs) == 0 {
				continue
			}
			cand := filepath.Join(append([]string{projRoot}, segs...)...) + ".lean"
			if visited[cand] {
				continue
			}
			data, rErr := os.ReadFile(cand)
			if rErr != nil {
				continue
			}
			visited[cand] = true
			files = append(files, cand)
			scanImports(data)
		}
	}
	scanImports(lakeData)
	if len(files) == 0 {
		return ""
	}
	sort.Strings(files)
	h := sha256.New()
	for _, f := range files {
		rel, _ := filepath.Rel(projRoot, f)
		fsutil.WriteFramed(h, []byte(filepath.ToSlash(rel)))
		if sum, err := fsutil.StrictHashFile(f); err == nil {
			fsutil.WriteFramed(h, sum[:])
		} else {
			fsutil.WriteFramed(h, []byte(err.Error()))
		}
	}
	return hex.EncodeToString(h.Sum(nil))
}

func hashEvalLakeEnv(clientEnv map[string]string) fsutil.Hash256 {
	h := sha256.New()
	if clientEnv != nil {
		keys := make([]string, 0, len(clientEnv))
		for k := range clientEnv {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			fsutil.WriteFramed(h, []byte(k))
			fsutil.WriteFramed(h, []byte(clientEnv[k]))
		}
	}
	var out fsutil.Hash256
	copy(out[:], h.Sum(nil))
	return out
}

func cloneConfigForRoot(src Config, projRoot string) Config {
	out := Config{
		PkgName:              src.PkgName,
		PkgSrcDir:            src.PkgSrcDir,
		PkgBuildType:         src.PkgBuildType,
		PrecompileModules:    src.PrecompileModules,
		RequiresModuleSystem: src.RequiresModuleSystem,
		AllowNonModules:      src.AllowNonModules,
		Requires:             append([]string(nil), src.Requires...),
		ExternLibs:           append([]string(nil), src.ExternLibs...),
		PkgDynlibs:           append([]string(nil), src.PkgDynlibs...),
		PkgPlugins:           append([]string(nil), src.PkgPlugins...),
		DefaultTargets:       append([]string(nil), src.DefaultTargets...),
		PkgWeakArgOpts:       append([]LeanOption(nil), src.PkgWeakArgOpts...),
		PkgMoreArgOpts:       append([]LeanOption(nil), src.PkgMoreArgOpts...),
		PkgLeanOpts:          append([]LeanOption(nil), src.PkgLeanOpts...),
		SemanticOpts:         append([]LeanOption(nil), src.SemanticOpts...),
		PkgWeakMaxMemoryMB:   src.PkgWeakMaxMemoryMB,
		PkgMoreMaxMemoryMB:   src.PkgMoreMaxMemoryMB,
		PkgMaxMemoryMB:       src.PkgMaxMemoryMB,
	}
	if len(src.Libs) > 0 {
		out.Libs = make([]LibTargetSpec, len(src.Libs))
		for i, l := range src.Libs {
			nl := LibTargetSpec{
				Name:                 l.Name,
				RelSrcDir:            l.RelSrcDir,
				Roots:                append([]string(nil), l.Roots...),
				Globs:                append([]string(nil), l.Globs...),
				WeakArgOpts:          append([]LeanOption(nil), l.WeakArgOpts...),
				MoreArgOpts:          append([]LeanOption(nil), l.MoreArgOpts...),
				LeanOpts:             append([]LeanOption(nil), l.LeanOpts...),
				SemanticOpts:         append([]LeanOption(nil), l.SemanticOpts...),
				WeakMaxMemoryMB:      l.WeakMaxMemoryMB,
				MoreMaxMemoryMB:      l.MoreMaxMemoryMB,
				MaxMemoryMB:          l.MaxMemoryMB,
				BuildType:            l.BuildType,
				PrecompileModules:    l.PrecompileModules,
				Dynlibs:              append([]string(nil), l.Dynlibs...),
				Plugins:              append([]string(nil), l.Plugins...),
				RequiresModuleSystem: l.RequiresModuleSystem,
				AllowNonModules:      l.AllowNonModules,
				IsExe:                l.IsExe,
			}
			nl.SrcDir = ResolveSubPath(projRoot, l.RelSrcDir)
			out.Libs[i] = nl
		}
	}
	return out
}

func buildConfigFromEval(projRoot string, evalRes evalResultJSON) (Config, error) {
	pkgBT, err := normalizeBuildType(evalRes.BuildType)
	if err != nil {
		return Config{}, err
	}
	out := Config{
		PkgName:              evalRes.PkgName,
		PkgSrcDir:            evalRes.SrcDir,
		PkgBuildType:         pkgBT,
		PrecompileModules:    evalRes.PrecompileModules,
		RequiresModuleSystem: evalRes.RequiresModuleSystem,
		AllowNonModules:      evalRes.AllowNonModules,
		Requires:             cleanTargetNames(evalRes.Requires),
		ExternLibs:           cleanTargetNames(evalRes.ExternLibs),
		DefaultTargets:       cleanTargetNames(evalRes.DefaultTargets),
	}
	pkgWeak, err := extractLeanArgs(evalRes.PkgWeakArgs, "package.weakLeanArgs")
	if err != nil {
		return Config{}, err
	}
	out.PkgWeakArgOpts = pkgWeak.Opts
	out.PkgWeakMaxMemoryMB = pkgWeak.MaxMemoryMB
	out.PkgDynlibs = append(out.PkgDynlibs, pkgWeak.Dynlibs...)
	out.PkgPlugins = append(out.PkgPlugins, pkgWeak.Plugins...)
	pkgMore, err := extractLeanArgs(evalRes.PkgMoreArgs, "package.moreLeanArgs")
	if err != nil {
		return Config{}, err
	}
	out.PkgMoreArgOpts = pkgMore.Opts
	out.PkgMoreMaxMemoryMB = pkgMore.MaxMemoryMB
	out.PkgDynlibs = append(out.PkgDynlibs, pkgMore.Dynlibs...)
	out.PkgPlugins = append(out.PkgPlugins, pkgMore.Plugins...)

	out.PkgLeanOpts, err = decodeEvalLeanOpts(evalRes.PkgLeanOptions)
	if err != nil {
		return Config{}, err
	}

	for _, lib := range evalRes.Libs {
		wRes, err := extractLeanArgs(lib.WeakArgs, "lean_lib."+lib.Name+".weakLeanArgs")
		if err != nil {
			return Config{}, err
		}
		mRes, err := extractLeanArgs(lib.MoreArgs, "lean_lib."+lib.Name+".moreLeanArgs")
		if err != nil {
			return Config{}, err
		}
		lOpts, err := decodeEvalLeanOpts(lib.LeanOptions)
		if err != nil {
			return Config{}, err
		}
		bt, err := normalizeBuildType(lib.BuildType)
		if err != nil {
			return Config{}, err
		}
		out.Libs = append(out.Libs, LibTargetSpec{
			Name:                 lib.Name,
			RelSrcDir:            strings.TrimSpace(lib.SrcDir),
			Roots:                cleanModList(lib.Roots),
			Globs:                cleanModList(lib.Globs),
			WeakArgOpts:          wRes.Opts,
			MoreArgOpts:          mRes.Opts,
			LeanOpts:             lOpts,
			WeakMaxMemoryMB:      wRes.MaxMemoryMB,
			MoreMaxMemoryMB:      mRes.MaxMemoryMB,
			BuildType:            bt,
			PrecompileModules:    lib.PrecompileModules,
			Dynlibs:              append(wRes.Dynlibs, mRes.Dynlibs...),
			Plugins:              append(wRes.Plugins, mRes.Plugins...),
			RequiresModuleSystem: lib.RequiresModuleSystem,
			AllowNonModules:      lib.AllowNonModules,
		})
	}
	for _, exe := range evalRes.Exes {
		wRes, err := extractLeanArgs(exe.WeakArgs, "lean_exe."+exe.Name+".weakLeanArgs")
		if err != nil {
			return Config{}, err
		}
		mRes, err := extractLeanArgs(exe.MoreArgs, "lean_exe."+exe.Name+".moreLeanArgs")
		if err != nil {
			return Config{}, err
		}
		lOpts, err := decodeEvalLeanOpts(exe.LeanOptions)
		if err != nil {
			return Config{}, err
		}
		bt, err := normalizeBuildType(exe.BuildType)
		if err != nil {
			return Config{}, err
		}
		rootMod := strings.TrimSpace(exe.Root)
		if rootMod == "" {
			rootMod = exe.Name
		}
		out.Libs = append(out.Libs, LibTargetSpec{
			Name:                 exe.Name,
			RelSrcDir:            strings.TrimSpace(exe.SrcDir),
			Roots:                cleanModList([]string{rootMod}),
			WeakArgOpts:          wRes.Opts,
			MoreArgOpts:          mRes.Opts,
			LeanOpts:             lOpts,
			WeakMaxMemoryMB:      wRes.MaxMemoryMB,
			MoreMaxMemoryMB:      mRes.MaxMemoryMB,
			BuildType:            bt,
			Dynlibs:              append(wRes.Dynlibs, mRes.Dynlibs...),
			Plugins:              append(wRes.Plugins, mRes.Plugins...),
			RequiresModuleSystem: exe.RequiresModuleSystem,
			AllowNonModules:      exe.AllowNonModules,
			IsExe:                true,
		})
	}

	FinalizeConfig(&out, projRoot)
	return out, nil
}

func decodeEvalLeanOpts(raw []evalOptJSON) ([]LeanOption, error) {
	if len(raw) == 0 {
		return nil, nil
	}
	out := make([]LeanOption, 0, len(raw))
	for _, r := range raw {
		norm, err := normalizeLeanOption(LeanOption{Name: r.Name, Value: r.Value})
		if err != nil {
			return nil, err
		}
		out = append(out, norm)
	}
	return FoldLeanOptions(out), nil
}
