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
	Exes                 []evalLibJSON `json:"exes"`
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

type evalCacheKey struct {
	fileHash string
	depsHash string
	tcDigest fsutil.Hash256
	envHash  fsutil.Hash256
}

var evalCache struct {
	mu sync.Mutex
	m  map[evalCacheKey]evalResultJSON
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
      ("roots", toJson #[e.config.root.toString]),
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
		return buildConfigFromEval(projRoot, cached)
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
		if err := os.Symlink(filepath.Join(projRoot, ent.Name()), filepath.Join(tmpDir, ent.Name())); err != nil {
			return Config{}, err
		}
	}
	tmpCfg := filepath.Join(tmpDir, "lakefile.lean")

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
		evalCache.m = make(map[evalCacheKey]evalResultJSON)
	}
	evalCache.m[key] = evalRes
	evalCache.mu.Unlock()
	return cfg, nil
}

// hashLakeHelperImports hashes any local helper `.lean` files transitively imported by lakefile.lean
// inside projRoot so edits to local lakefile support modules invalidate evalCache.
func hashLakeHelperImports(projRoot string, lakeData []byte) string {
	contents := make(map[string][]byte)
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
			if _, seen := contents[cand]; seen {
				continue
			}
			data, rErr := os.ReadFile(cand)
			if rErr != nil {
				continue
			}
			contents[cand] = data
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
		sum := sha256.Sum256(contents[f])
		fsutil.WriteFramed(h, sum[:])
	}
	return hex.EncodeToString(h.Sum(nil))
}

func hashEvalLakeEnv(clientEnv map[string]string) fsutil.Hash256 {
	h := sha256.New()
	keys := make([]string, 0, len(clientEnv))
	for k := range clientEnv {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		fsutil.WriteFramed(h, []byte(k))
		fsutil.WriteFramed(h, []byte(clientEnv[k]))
	}
	var out fsutil.Hash256
	copy(out[:], h.Sum(nil))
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
	out.PkgDynlibs = append(out.PkgDynlibs, pkgWeak.Dynlibs...)
	out.PkgPlugins = append(out.PkgPlugins, pkgWeak.Plugins...)
	pkgMore, err := extractLeanArgs(evalRes.PkgMoreArgs, "package.moreLeanArgs")
	if err != nil {
		return Config{}, err
	}
	out.PkgMoreArgOpts = pkgMore.Opts
	out.PkgDynlibs = append(out.PkgDynlibs, pkgMore.Dynlibs...)
	out.PkgPlugins = append(out.PkgPlugins, pkgMore.Plugins...)

	out.PkgLeanOpts, err = decodeEvalLeanOpts(evalRes.PkgLeanOptions)
	if err != nil {
		return Config{}, err
	}

	if err := appendEvalTargets(&out, evalRes.Libs, false); err != nil {
		return Config{}, err
	}
	if err := appendEvalTargets(&out, evalRes.Exes, true); err != nil {
		return Config{}, err
	}

	FinalizeConfig(&out, projRoot)
	return out, nil
}

func appendEvalTargets(out *Config, targets []evalLibJSON, isExe bool) error {
	prefix := "lean_lib."
	if isExe {
		prefix = "lean_exe."
	}
	for _, t := range targets {
		wRes, err := extractLeanArgs(t.WeakArgs, prefix+t.Name+".weakLeanArgs")
		if err != nil {
			return err
		}
		mRes, err := extractLeanArgs(t.MoreArgs, prefix+t.Name+".moreLeanArgs")
		if err != nil {
			return err
		}
		lOpts, err := decodeEvalLeanOpts(t.LeanOptions)
		if err != nil {
			return err
		}
		bt, err := normalizeBuildType(t.BuildType)
		if err != nil {
			return err
		}
		roots := cleanModList(t.Roots)
		if isExe && len(roots) == 0 && t.Name != "" {
			roots = cleanModList([]string{t.Name})
		}
		spec := LibTargetSpec{
			Name:                 t.Name,
			RelSrcDir:            strings.TrimSpace(t.SrcDir),
			Roots:                roots,
			WeakArgOpts:          wRes.Opts,
			MoreArgOpts:          mRes.Opts,
			LeanOpts:             lOpts,
			BuildType:            bt,
			Dynlibs:              append(wRes.Dynlibs, mRes.Dynlibs...),
			Plugins:              append(wRes.Plugins, mRes.Plugins...),
			RequiresModuleSystem: t.RequiresModuleSystem,
			AllowNonModules:      t.AllowNonModules,
			IsExe:                isExe,
		}
		if !isExe {
			spec.Globs = cleanModList(t.Globs)
			spec.PrecompileModules = t.PrecompileModules
		}
		out.Libs = append(out.Libs, spec)
	}
	return nil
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
