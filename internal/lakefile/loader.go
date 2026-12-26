package lakefile

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/orbitingflea/lean-fast/internal/leanlex"
	"github.com/orbitingflea/lean-fast/internal/toml"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
)

// LibTargetSpec describes one `lean_lib` or `lean_exe` target inside a Lake package.
type LibTargetSpec struct {
	Name                 string       `json:"name"`
	SrcDir               string       `json:"src_dir"`
	Roots                []string     `json:"roots"`
	Globs                []string     `json:"globs,omitempty"`
	WeakArgOpts          []LeanOption `json:"weak_arg_opts,omitempty"`
	MoreArgOpts          []LeanOption `json:"more_arg_opts,omitempty"`
	LeanOpts             []LeanOption `json:"lean_opts,omitempty"`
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
	PkgDynlibs           []string
	PkgPlugins           []string
	DefaultTargets       []string
	PkgWeakArgOpts       []LeanOption
	PkgMoreArgOpts       []LeanOption
	PkgLeanOpts          []LeanOption
	SemanticOpts         []LeanOption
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
// On Linux, finish runs after the child exits and its process group is swept,
// before the leader PID is reaped.
type EvalHooks struct {
	AcquireSlot  func(ctx context.Context) (release func(), err error)
	TrackProcess func(pid, pgid int, dispFile string) (finish func() error)
	// WrapCommand optionally rewrites the lean command line and environment
	// before launch; the wrapper must exec bin in place to preserve the tracked PID.
	WrapCommand func(bin string, args, env []string) (string, []string, []string)
}

// LoadOptions configures Lake configuration loading.
type LoadOptions struct {
	ClientEnv map[string]string
	EvalHooks *EvalHooks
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
	data, err := os.ReadFile(lakePath)
	if err != nil {
		return Config{}, err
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
	defTargets, err := parseTOMLStringArrayField(doc, "defaultTargets")
	if err != nil {
		return Config{}, err
	}
	out.DefaultTargets = cleanTargetNames(defTargets)
	weakRes, err := parseTOMLLeanArgs(doc, "weakLeanArgs", "package.weakLeanArgs")
	if err != nil {
		return Config{}, err
	}
	out.PkgWeakArgOpts = weakRes.Opts
	moreRes, err := parseTOMLLeanArgs(doc, "moreLeanArgs", "package.moreLeanArgs")
	if err != nil {
		return Config{}, err
	}
	out.PkgMoreArgOpts = moreRes.Opts
	out.PkgDynlibs = append(weakRes.Dynlibs, moreRes.Dynlibs...)
	out.PkgPlugins = append(weakRes.Plugins, moreRes.Plugins...)
	out.PkgLeanOpts, err = parseTOMLLeanOptionsField(doc, "leanOptions")
	if err != nil {
		return Config{}, err
	}

	for _, kind := range []struct {
		key   string
		isExe bool
	}{
		{"lean_lib", false},
		{"lean_exe", true},
	} {
		items, ok := doc[kind.key].([]any)
		if !ok {
			continue
		}
		for _, item := range items {
			tm, ok := item.(map[string]any)
			if !ok {
				continue
			}
			spec, err := parseTOMLTarget(tm, kind.isExe)
			if err != nil {
				return Config{}, err
			}
			out.Libs = append(out.Libs, spec)
		}
	}

	FinalizeConfig(&out, projRoot)
	return out, nil
}

func parseTOMLTarget(m map[string]any, isExe bool) (LibTargetSpec, error) {
	rawName, _ := m["name"].(string)
	name := CleanTargetName(rawName)
	relSrc, _ := m["srcDir"].(string)
	var bt string
	if rawBT, ok := m["buildType"].(string); ok {
		var err error
		bt, err = normalizeBuildType(rawBT)
		if err != nil {
			return LibTargetSpec{}, err
		}
	}
	prefix := "lean_lib."
	if isExe {
		prefix = "lean_exe."
	}
	weakRes, err := parseTOMLLeanArgs(m, "weakLeanArgs", prefix+name+".weakLeanArgs")
	if err != nil {
		return LibTargetSpec{}, err
	}
	moreRes, err := parseTOMLLeanArgs(m, "moreLeanArgs", prefix+name+".moreLeanArgs")
	if err != nil {
		return LibTargetSpec{}, err
	}
	opts, err := parseTOMLLeanOptionsField(m, "leanOptions")
	if err != nil {
		return LibTargetSpec{}, err
	}
	allowNonMod, _ := m["allowNonModules"].(bool)
	reqModSys, _ := m["requiresModuleSystem"].(bool)
	spec := LibTargetSpec{
		Name:                 name,
		SrcDir:               relSrc,
		WeakArgOpts:          weakRes.Opts,
		MoreArgOpts:          moreRes.Opts,
		LeanOpts:             opts,
		BuildType:            bt,
		Dynlibs:              append(weakRes.Dynlibs, moreRes.Dynlibs...),
		Plugins:              append(weakRes.Plugins, moreRes.Plugins...),
		RequiresModuleSystem: reqModSys,
		AllowNonModules:      allowNonMod,
		IsExe:                isExe,
	}
	if isExe {
		rootMod, _ := m["root"].(string)
		rootMod = strings.TrimSpace(rootMod)
		if rootMod == "" {
			rootMod = name
		}
		spec.Roots = cleanModList([]string{rootMod})
		return spec, nil
	}
	spec.PrecompileModules, _ = m["precompileModules"].(bool)
	if _, hasRoots := m["roots"]; hasRoots {
		rawRoots, err := parseTOMLStringArrayField(m, "roots")
		if err != nil {
			return LibTargetSpec{}, err
		}
		spec.Roots = cleanModList(rawRoots)
	} else if name != "" {
		spec.Roots = cleanModList([]string{name})
	}
	rawGlobs, err := parseTOMLStringOrArrayField(m, "globs")
	if err != nil {
		return LibTargetSpec{}, err
	}
	spec.Globs = cleanModList(rawGlobs)
	return spec, nil
}

func parseTOMLLeanArgs(m map[string]any, key, fieldName string) (extractedLeanArgs, error) {
	args, err := parseTOMLStringArrayField(m, key)
	if err != nil {
		return extractedLeanArgs{}, err
	}
	return extractLeanArgs(args, fieldName)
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
	return leanlex.FormatModuleSegments([]string{seg})
}
