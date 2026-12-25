package lakefile

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"

	"github.com/orbitingflea/lean-fast/internal/toml"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

// LibTargetSpec describes one `lean_lib` or `lean_exe` target inside a Lake package.
type LibTargetSpec struct {
	Name                 string       `json:"name"`
	SrcDir               string       `json:"src_dir"`
	RelSrcDir            string       `json:"rel_src_dir,omitempty"`
	Roots                []string     `json:"roots"`
	Globs                []string     `json:"globs,omitempty"`
	WeakArgOpts          []LeanOption `json:"weak_arg_opts,omitempty"`
	MoreArgOpts          []LeanOption `json:"more_arg_opts,omitempty"`
	LeanOpts             []LeanOption `json:"lean_opts,omitempty"`
	SemanticOpts         []LeanOption `json:"semantic_opts,omitempty"`
	WeakMaxMemoryMB      int64        `json:"weak_max_memory_mb,omitempty"`
	MoreMaxMemoryMB      int64        `json:"more_max_memory_mb,omitempty"`
	MaxMemoryMB          int64        `json:"max_memory_mb,omitempty"`
	BuildType            string       `json:"build_type,omitempty"`
	PrecompileModules    bool         `json:"precompile_modules,omitempty"`
	Dynlibs              []string     `json:"dynlibs,omitempty"`
	Plugins              []string     `json:"plugins,omitempty"`
	RequiresModuleSystem bool         `json:"requires_module_system,omitempty"`
	AllowNonModules      bool         `json:"allow_non_modules,omitempty"`
	IsExe                bool         `json:"is_exe,omitempty"`
}

// Config is the canonical parsed Lake configuration for a workspace.
type Config struct {
	PkgName              string
	PkgSrcDir            string
	PkgBuildType         string
	PrecompileModules    bool
	RequiresModuleSystem bool
	AllowNonModules      bool
	Requires             []string
	ExternLibs           []string
	PkgDynlibs           []string
	PkgPlugins           []string
	DefaultTargets       []string
	PkgWeakArgOpts       []LeanOption
	PkgMoreArgOpts       []LeanOption
	PkgLeanOpts          []LeanOption
	SemanticOpts         []LeanOption
	PkgWeakMaxMemoryMB   int64
	PkgMoreMaxMemoryMB   int64
	PkgMaxMemoryMB       int64
	Libs                 []LibTargetSpec
}

// ManifestPackage describes a dependency entry in `lake-manifest.json`.
type ManifestPackage struct {
	Name         string `json:"name"`
	Scope        string `json:"scope,omitempty"`
	ConfigFile   string `json:"configFile,omitempty"`
	ManifestFile string `json:"manifestFile,omitempty"`
	Inherited    bool   `json:"inherited,omitempty"`
	Type         string `json:"type,omitempty"`
	Dir          string `json:"dir,omitempty"`
	Copy         bool   `json:"copy,omitempty"`
	URL          string `json:"url,omitempty"`
	Rev          string `json:"rev"`
	InputRev     string `json:"inputRev,omitempty"`
	SubDir       string `json:"subDir,omitempty"`
}

// ManifestInfo models `lake-manifest.json`.
type ManifestInfo struct {
	Name           string            `json:"name"`
	LakeDir        string            `json:"lakeDir"`
	PackagesDir    string            `json:"packagesDir"`
	FixedToolchain bool              `json:"fixedToolchain,omitempty"`
	Packages       []ManifestPackage `json:"packages"`
}

// EvalHooks supplies optional slot-admission, command-wrapping, and
// process-tracking hooks for `evalViaLean`, invoked serially on one goroutine
// as AcquireSlot -> WrapCommand -> TrackProcess -> finish -> release.
type EvalHooks struct {
	AcquireSlot  func(ctx context.Context) (release func(), err error)
	TrackProcess func(pid int, dispFile string) (finish func() error)
	// WrapCommand optionally rewrites the lean command line and environment
	// before launch; the wrapper must exec bin in place to preserve the tracked PID.
	WrapCommand func(bin string, args, env []string) (string, []string, []string)
}

// LoadOptions configures Lake configuration loading.
type LoadOptions struct {
	ClientEnv map[string]string
	EvalHooks *EvalHooks
}

type staticCacheKey struct {
	path     string
	kind     string
	fileHash string
}

const maxStaticCacheEntries = 512

var staticCache struct {
	mu sync.Mutex
	m  map[staticCacheKey]Config
}

// FindLakeProjectRoot walks upward from startDir looking for `lakefile.lean` (preferred over
// `lakefile.toml`, matching Lake itself) or `lakefile.toml`.
func FindLakeProjectRoot(startDir string) (projRoot, lakePath, kind string) {
	dir := filepath.Clean(startDir)
	for {
		leanCfg := filepath.Join(dir, "lakefile.lean")
		if st, err := os.Stat(leanCfg); err == nil && !st.IsDir() {
			return dir, leanCfg, "lean"
		}
		tomlCfg := filepath.Join(dir, "lakefile.toml")
		if st, err := os.Stat(tomlCfg); err == nil && !st.IsDir() {
			return dir, tomlCfg, "toml"
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", "", ""
		}
		dir = parent
	}
}

// ReadManifest parses `<dir>/lake-manifest.json`.
func ReadManifest(dir string) (*ManifestInfo, error) {
	data, err := os.ReadFile(filepath.Join(dir, "lake-manifest.json"))
	if err != nil {
		return nil, err
	}
	var m ManifestInfo
	if err := json.Unmarshal(data, &m); err != nil {
		return nil, err
	}
	return &m, nil
}

// LoadDeclarative reads `<dir>/lakefile.lean` (preferred) or `<dir>/lakefile.toml`
// strictly inside dir without walking ancestor directories or spawning any Lean or
// Lake subprocess. Returns an error wrapping os.ErrNotExist when neither file exists,
// and an error wrapping ErrEvalRequired when lakefile.lean uses dynamic syntax.
func LoadDeclarative(dir string) (*Config, error) {
	trimmed := strings.TrimSpace(dir)
	if trimmed == "" {
		return nil, errors.New("load lakefile: empty directory path")
	}
	cleanDir := filepath.Clean(trimmed)
	dirInfo, err := os.Stat(cleanDir)
	if err != nil {
		return nil, fmt.Errorf("stat lakefile dir %s: %w", cleanDir, err)
	}
	if !dirInfo.IsDir() {
		return nil, fmt.Errorf("lakefile path %s is not a directory", cleanDir)
	}

	candidates := []struct {
		name string
		kind string
	}{
		{name: "lakefile.lean", kind: "lean"},
		{name: "lakefile.toml", kind: "toml"},
	}
	for _, c := range candidates {
		p := filepath.Join(cleanDir, c.name)
		st, statErr := os.Stat(p)
		if statErr == nil {
			if st.IsDir() {
				continue
			}
			cfg, err := loadStatic(cleanDir, p, c.kind)
			if err != nil {
				return nil, err
			}
			return &cfg, nil
		}
		if !errors.Is(statErr, os.ErrNotExist) {
			return nil, fmt.Errorf("stat %s: %w", p, statErr)
		}
		if _, lErr := os.Lstat(p); lErr == nil {
			return nil, fmt.Errorf("stat %s: broken symlink (%v)", p, statErr)
		}
	}
	return nil, fmt.Errorf("no lakefile.lean or lakefile.toml in %s: %w", cleanDir, os.ErrNotExist)
}

func loadStatic(projRoot, lakePath, kind string) (Config, error) {
	if kind != "lean" && kind != "toml" {
		return Config{}, fmt.Errorf("unknown lakefile kind %q", kind)
	}
	data, err := os.ReadFile(lakePath)
	if err != nil {
		return Config{}, err
	}
	cachePath := filepath.Clean(lakePath)
	if absPath, aErr := filepath.Abs(cachePath); aErr == nil {
		cachePath = absPath
	}
	sum := sha256.Sum256(data)
	key := staticCacheKey{path: cachePath, kind: kind, fileHash: hex.EncodeToString(sum[:])}
	staticCache.mu.Lock()
	cached, hit := staticCache.m[key]
	staticCache.mu.Unlock()
	if hit {
		return cloneConfigForRoot(cached, projRoot), nil
	}

	var cfg Config
	if kind == "lean" {
		cfg, err = parseDeclarativeLean(projRoot, data)
	} else {
		cfg, err = parseTOMLConfig(projRoot, data)
	}
	if err != nil {
		return Config{}, fmt.Errorf("parse %s: %w", lakePath, err)
	}
	staticCache.mu.Lock()
	if staticCache.m == nil {
		staticCache.m = make(map[staticCacheKey]Config)
	} else if _, exists := staticCache.m[key]; !exists && len(staticCache.m) >= maxStaticCacheEntries {
		staticCache.m = make(map[staticCacheKey]Config)
	}
	staticCache.m[key] = cloneConfigForRoot(cfg, projRoot)
	staticCache.mu.Unlock()
	return cfg, nil
}

// Load parses a Lake project configuration via `toml.ParseMap` for `lakefile.toml`
// or declarative-first parsing for `lakefile.lean`, falling back to `evalViaLean`
// only when the file uses dynamic/unsupported syntax (`ErrEvalRequired`).
func Load(ctx context.Context, tc toolchain.Toolchain, projRoot, lakePath, kind string, opts LoadOptions) (Config, error) {
	cfg, err := loadStatic(projRoot, lakePath, kind)
	if err != nil {
		if kind == "lean" && errors.Is(err, ErrEvalRequired) {
			return evalViaLean(ctx, tc, projRoot, lakePath, opts.ClientEnv, opts.EvalHooks)
		}
		return Config{}, err
	}
	return cfg, nil
}

func parseTOMLConfig(projRoot string, data []byte) (Config, error) {
	doc, err := toml.ParseMap(data)
	if err != nil {
		return Config{}, err
	}
	var out Config
	if s, ok := doc["name"].(string); ok {
		out.PkgName = TrimGuillemets(s)
	}
	if s, ok := doc["srcDir"].(string); ok {
		out.PkgSrcDir = s
	}
	if rawBT, ok := doc["buildType"].(string); ok {
		bt, err := normalizeBuildType(rawBT)
		if err != nil {
			return Config{}, err
		}
		out.PkgBuildType = bt
	}
	out.PrecompileModules, _ = doc["precompileModules"].(bool)
	out.RequiresModuleSystem, _ = doc["requiresModuleSystem"].(bool)
	out.AllowNonModules, _ = doc["allowNonModules"].(bool)
	if reqsAny, ok := doc["require"].([]any); ok {
		for _, item := range reqsAny {
			if rm, ok := item.(map[string]any); ok {
				if name, _ := rm["name"].(string); strings.TrimSpace(name) != "" {
					out.Requires = append(out.Requires, CleanTargetName(name))
				}
			}
		}
	}
	if extAny, ok := doc["extern_lib"].([]any); ok {
		for _, item := range extAny {
			if em, ok := item.(map[string]any); ok {
				if name, _ := em["name"].(string); strings.TrimSpace(name) != "" {
					out.ExternLibs = append(out.ExternLibs, CleanTargetName(name))
				}
			}
		}
	}
	defTargets, err := parseTOMLStringArrayField(doc, "defaultTargets")
	if err != nil {
		return Config{}, err
	}
	out.DefaultTargets = cleanTargetNames(defTargets)
	pkgWeakArgs, err := parseTOMLStringArrayField(doc, "weakLeanArgs")
	if err != nil {
		return Config{}, err
	}
	weakRes, err := extractLeanArgs(pkgWeakArgs, "package.weakLeanArgs")
	if err != nil {
		return Config{}, err
	}
	out.PkgWeakArgOpts = weakRes.Opts
	out.PkgWeakMaxMemoryMB = weakRes.MaxMemoryMB
	pkgMoreArgs, err := parseTOMLStringArrayField(doc, "moreLeanArgs")
	if err != nil {
		return Config{}, err
	}
	moreRes, err := extractLeanArgs(pkgMoreArgs, "package.moreLeanArgs")
	if err != nil {
		return Config{}, err
	}
	out.PkgMoreArgOpts = moreRes.Opts
	out.PkgMoreMaxMemoryMB = moreRes.MaxMemoryMB
	out.PkgDynlibs = append(weakRes.Dynlibs, moreRes.Dynlibs...)
	out.PkgPlugins = append(weakRes.Plugins, moreRes.Plugins...)
	out.PkgLeanOpts, err = parseTOMLLeanOptionsField(doc, "leanOptions")
	if err != nil {
		return Config{}, err
	}

	if libsAny, ok := doc["lean_lib"].([]any); ok {
		for _, item := range libsAny {
			lm, ok := item.(map[string]any)
			if !ok {
				continue
			}
			name, _ := lm["name"].(string)
			name = CleanTargetName(name)
			relSrc := ""
			if sd, ok := lm["srcDir"].(string); ok {
				relSrc = sd
			}
			var libBT string
			if rawBT, ok := lm["buildType"].(string); ok {
				libBT, err = normalizeBuildType(rawBT)
				if err != nil {
					return Config{}, err
				}
			}
			precompileLib, _ := lm["precompileModules"].(bool)
			var roots []string
			if _, hasRoots := lm["roots"]; hasRoots {
				rawRoots, err := parseTOMLStringArrayField(lm, "roots")
				if err != nil {
					return Config{}, err
				}
				roots = cleanModList(rawRoots)
			} else if name != "" {
				roots = cleanModList([]string{name})
			}
			rawGlobs, err := parseTOMLStringOrArrayField(lm, "globs")
			if err != nil {
				return Config{}, err
			}
			globs := cleanModList(rawGlobs)
			weakArgs, err := parseTOMLStringArrayField(lm, "weakLeanArgs")
			if err != nil {
				return Config{}, err
			}
			weakLibRes, err := extractLeanArgs(weakArgs, "lean_lib."+name+".weakLeanArgs")
			if err != nil {
				return Config{}, err
			}
			moreArgs, err := parseTOMLStringArrayField(lm, "moreLeanArgs")
			if err != nil {
				return Config{}, err
			}
			moreLibRes, err := extractLeanArgs(moreArgs, "lean_lib."+name+".moreLeanArgs")
			if err != nil {
				return Config{}, err
			}
			libOpts, err := parseTOMLLeanOptionsField(lm, "leanOptions")
			if err != nil {
				return Config{}, err
			}
			allowNonMod, _ := lm["allowNonModules"].(bool)
			reqModSys, _ := lm["requiresModuleSystem"].(bool)
			out.Libs = append(out.Libs, LibTargetSpec{
				Name:                 name,
				RelSrcDir:            relSrc,
				Roots:                roots,
				Globs:                globs,
				WeakArgOpts:          weakLibRes.Opts,
				MoreArgOpts:          moreLibRes.Opts,
				LeanOpts:             libOpts,
				WeakMaxMemoryMB:      weakLibRes.MaxMemoryMB,
				MoreMaxMemoryMB:      moreLibRes.MaxMemoryMB,
				BuildType:            libBT,
				PrecompileModules:    precompileLib,
				Dynlibs:              append(weakLibRes.Dynlibs, moreLibRes.Dynlibs...),
				Plugins:              append(weakLibRes.Plugins, moreLibRes.Plugins...),
				RequiresModuleSystem: reqModSys,
				AllowNonModules:      allowNonMod,
			})
		}
	}

	if exesAny, ok := doc["lean_exe"].([]any); ok {
		for _, item := range exesAny {
			em, ok := item.(map[string]any)
			if !ok {
				continue
			}
			name, _ := em["name"].(string)
			name = CleanTargetName(name)
			relSrc := ""
			if sd, ok := em["srcDir"].(string); ok {
				relSrc = sd
			}
			var exeBT string
			if rawBT, ok := em["buildType"].(string); ok {
				exeBT, err = normalizeBuildType(rawBT)
				if err != nil {
					return Config{}, err
				}
			}
			rootMod, _ := em["root"].(string)
			rootMod = strings.TrimSpace(rootMod)
			if rootMod == "" {
				rootMod = name
			}
			weakArgs, err := parseTOMLStringArrayField(em, "weakLeanArgs")
			if err != nil {
				return Config{}, err
			}
			weakExeRes, err := extractLeanArgs(weakArgs, "lean_exe."+name+".weakLeanArgs")
			if err != nil {
				return Config{}, err
			}
			moreArgs, err := parseTOMLStringArrayField(em, "moreLeanArgs")
			if err != nil {
				return Config{}, err
			}
			moreExeRes, err := extractLeanArgs(moreArgs, "lean_exe."+name+".moreLeanArgs")
			if err != nil {
				return Config{}, err
			}
			exeOpts, err := parseTOMLLeanOptionsField(em, "leanOptions")
			if err != nil {
				return Config{}, err
			}
			allowNonMod, _ := em["allowNonModules"].(bool)
			reqModSys, _ := em["requiresModuleSystem"].(bool)
			out.Libs = append(out.Libs, LibTargetSpec{
				Name:                 name,
				RelSrcDir:            relSrc,
				Roots:                cleanModList([]string{rootMod}),
				WeakArgOpts:          weakExeRes.Opts,
				MoreArgOpts:          moreExeRes.Opts,
				LeanOpts:             exeOpts,
				WeakMaxMemoryMB:      weakExeRes.MaxMemoryMB,
				MoreMaxMemoryMB:      moreExeRes.MaxMemoryMB,
				BuildType:            exeBT,
				Dynlibs:              append(weakExeRes.Dynlibs, moreExeRes.Dynlibs...),
				Plugins:              append(weakExeRes.Plugins, moreExeRes.Plugins...),
				RequiresModuleSystem: reqModSys,
				AllowNonModules:      allowNonMod,
				IsExe:                true,
			})
		}
	}

	FinalizeConfig(&out, projRoot)
	return out, nil
}

func parseTOMLStringArrayField(m map[string]any, key string) ([]string, error) {
	raw, exists := m[key]
	if !exists {
		return nil, nil
	}
	arr, ok := raw.([]any)
	if !ok {
		return nil, fmt.Errorf("TOML field %q must be an array of strings, got %T", key, raw)
	}
	out := make([]string, 0, len(arr))
	for _, x := range arr {
		s, ok := x.(string)
		if !ok {
			return nil, fmt.Errorf("TOML field %q element must be a string, got %T", key, x)
		}
		out = append(out, s)
	}
	return out, nil
}

func parseTOMLStringOrArrayField(m map[string]any, key string) ([]string, error) {
	raw, exists := m[key]
	if !exists {
		return nil, nil
	}
	if s, ok := raw.(string); ok {
		return []string{s}, nil
	}
	return parseTOMLStringArrayField(m, key)
}

func decodeTOMLLeanOptionScalar(name string, v any) (LeanOption, error) {
	var scalar any
	switch tv := v.(type) {
	case bool, string:
		scalar = tv
	case uint64:
		if tv > math.MaxInt64 {
			return LeanOption{}, fmt.Errorf("lean option %q integer %d overflows int64", name, tv)
		}
		scalar = int64(tv)
	case int64:
		if tv < 0 {
			return LeanOption{}, fmt.Errorf("lean option %q expected string, boolean, or nonnegative integer, got %d", name, tv)
		}
		scalar = tv
	case int:
		if tv < 0 {
			return LeanOption{}, fmt.Errorf("lean option %q expected string, boolean, or nonnegative integer, got %d", name, tv)
		}
		scalar = int64(tv)
	default:
		return LeanOption{}, fmt.Errorf("lean option %q expected string, boolean, or nonnegative integer, got %T", name, v)
	}
	return normalizeLeanOption(LeanOption{Name: name, Value: scalar})
}

func parseTOMLLeanOptionsField(m map[string]any, key string) ([]LeanOption, error) {
	raw, exists := m[key]
	if !exists {
		return nil, nil
	}
	var rawOpts []LeanOption
	switch tv := raw.(type) {
	case map[string]any:
		var walk func(p string, cur map[string]any) error
		walk = func(p string, cur map[string]any) error {
			keys := make([]string, 0, len(cur))
			for k := range cur {
				keys = append(keys, k)
			}
			sort.Strings(keys)
			for _, k := range keys {
				if k == "" {
					return errors.New("lean option key segment is empty")
				}
				v := cur[k]
				seg := formatTOMLOptionKeySegment(k)
				full := seg
				if p != "" {
					full = p + "." + seg
				}
				if sub, ok := v.(map[string]any); ok {
					if err := walk(full, sub); err != nil {
						return err
					}
					continue
				}
				norm, err := decodeTOMLLeanOptionScalar(full, v)
				if err != nil {
					return err
				}
				rawOpts = append(rawOpts, norm)
			}
			return nil
		}
		if err := walk("", tv); err != nil {
			return nil, err
		}
	case []any:
		for _, item := range tv {
			switch elem := item.(type) {
			case []any:
				if len(elem) != 2 {
					return nil, fmt.Errorf("TOML field %q array entry must have length 2, got %d", key, len(elem))
				}
				name, ok := elem[0].(string)
				if !ok {
					return nil, fmt.Errorf("TOML field %q option name must be a string, got %T", key, elem[0])
				}
				norm, err := decodeTOMLLeanOptionScalar(name, elem[1])
				if err != nil {
					return nil, err
				}
				rawOpts = append(rawOpts, norm)
			case map[string]any:
				rawName, hasName := elem["name"]
				rawVal, hasVal := elem["value"]
				if !hasName || !hasVal {
					return nil, fmt.Errorf("TOML field %q option table must contain name and value", key)
				}
				name, ok := rawName.(string)
				if !ok {
					return nil, fmt.Errorf("TOML field %q option name must be a string, got %T", key, rawName)
				}
				norm, err := decodeTOMLLeanOptionScalar(name, rawVal)
				if err != nil {
					return nil, err
				}
				rawOpts = append(rawOpts, norm)
			default:
				return nil, fmt.Errorf("TOML field %q element must be a pair array or table, got %T", key, item)
			}
		}
	default:
		return nil, fmt.Errorf("TOML field %q must be a table or array, got %T", key, raw)
	}
	return FoldLeanOptions(rawOpts), nil
}

func formatTOMLOptionKeySegment(seg string) string {
	if strings.HasPrefix(seg, "«") && strings.HasSuffix(seg, "»") && len(seg) >= len("«»") {
		return seg
	}
	for _, r := range seg {
		if r == '.' || r == ' ' || r == '\t' {
			return "«" + seg + "»"
		}
	}
	return seg
}
