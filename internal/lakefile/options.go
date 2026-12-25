package lakefile

import (
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"math"
	"path/filepath"
	"sort"
	"strconv"
	"strings"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// LeanOption represents a single Lean kernel/elaborator option entry.
type LeanOption struct {
	Name  string `json:"name"`
	Value any    `json:"value"`
}

func isWeakOptionName(name string) bool {
	return strings.HasPrefix(name, "weak.") && len(name) > len("weak.")
}

// normalizeLeanOption validates name/value domains and normalizes integral numeric types to int64.
func normalizeLeanOption(opt LeanOption) (LeanOption, error) {
	if opt.Name == "" {
		return LeanOption{}, errors.New("lean option name is empty")
	}
	if strings.IndexByte(opt.Name, 0) >= 0 {
		return LeanOption{}, fmt.Errorf("lean option name %q contains NUL byte", opt.Name)
	}
	switch v := opt.Value.(type) {
	case bool:
		return LeanOption{Name: opt.Name, Value: v}, nil
	case int:
		return LeanOption{Name: opt.Name, Value: int64(v)}, nil
	case int64:
		return LeanOption{Name: opt.Name, Value: v}, nil
	case uint32:
		return LeanOption{Name: opt.Name, Value: int64(v)}, nil
	case float64:
		iv, ok := exactFloat64ToInt64(v)
		if !ok {
			return LeanOption{}, fmt.Errorf("lean option %q requires integral value, got %v", opt.Name, v)
		}
		return LeanOption{Name: opt.Name, Value: iv}, nil
	case string:
		return LeanOption{Name: opt.Name, Value: v}, nil
	default:
		return LeanOption{}, fmt.Errorf("lean option %q has unsupported value type %T", opt.Name, opt.Value)
	}
}

func exactFloat64ToInt64(v float64) (int64, bool) {
	if math.IsNaN(v) || math.IsInf(v, 0) || math.Trunc(v) != v {
		return 0, false
	}
	const minI64 = -0x1p63
	const maxExcl = 0x1p63
	if v < minI64 || v >= maxExcl {
		return 0, false
	}
	return int64(v), true
}

// FoldLeanOptions merges option layers in Lean `reparseOptions` order (`weak.*` sorted before
// strict options so weak defaults never mask explicit settings).
func FoldLeanOptions(layers ...[]LeanOption) []LeanOption {
	byName := make(map[string]any)
	for _, layer := range layers {
		for _, raw := range layer {
			norm, err := normalizeLeanOption(raw)
			if err != nil {
				continue
			}
			byName[norm.Name] = norm.Value
		}
	}
	if len(byName) == 0 {
		return nil
	}
	keys := make([]string, 0, len(byName))
	for k := range byName {
		keys = append(keys, k)
	}
	sort.Slice(keys, func(i, j int) bool {
		wi := isWeakOptionName(keys[i])
		wj := isWeakOptionName(keys[j])
		if wi != wj {
			return wi
		}
		return keys[i] < keys[j]
	})
	out := make([]LeanOption, 0, len(keys))
	for _, k := range keys {
		out = append(out, LeanOption{Name: k, Value: byName[k]})
	}
	return out
}

// encodeLeanOptionTyped returns the normalized name, type tag (`b`/`i`/`s`), and payload bytes.
func encodeLeanOptionTyped(opt LeanOption) (string, byte, []byte, error) {
	norm, err := normalizeLeanOption(opt)
	if err != nil {
		return "", 0, nil, err
	}
	switch v := norm.Value.(type) {
	case bool:
		if v {
			return norm.Name, 'b', []byte{1}, nil
		}
		return norm.Name, 'b', []byte{0}, nil
	case int64:
		var buf [8]byte
		binary.BigEndian.PutUint64(buf[:], uint64(v))
		return norm.Name, 'i', buf[:], nil
	case string:
		return norm.Name, 's', []byte(v), nil
	default:
		return "", 0, nil, fmt.Errorf("lean option %q normalized to unexpected %T", norm.Name, norm.Value)
	}
}

// writeLeanOptionHash writes a type-tagged canonical representation of opt to w.
func writeLeanOptionHash(w io.Writer, opt LeanOption) error {
	name, tag, valBytes, err := encodeLeanOptionTyped(opt)
	if err != nil {
		return err
	}
	fsutil.WriteFramed(w, []byte(name))
	fsutil.WriteFramed(w, []byte{tag})
	fsutil.WriteFramed(w, valBytes)
	return nil
}

// SemanticOptionsHash computes the domain-tagged LFOPTS2 digest over sorted typed options and extDigest.
func SemanticOptionsHash(opts []LeanOption, extDigest fsutil.Hash256) (fsutil.Hash256, error) {
	sorted := append([]LeanOption(nil), opts...)
	sort.Slice(sorted, func(i, j int) bool { return sorted[i].Name < sorted[j].Name })
	h := sha256.New()
	fsutil.WriteFramed(h, []byte("LFOPTS2"))
	fsutil.WriteFramed(h, extDigest[:])
	for _, o := range sorted {
		if err := writeLeanOptionHash(h, o); err != nil {
			return fsutil.Hash256{}, err
		}
	}
	var out fsutil.Hash256
	copy(out[:], h.Sum(nil))
	return out, nil
}

var canonicalBuildTypes = [...]string{"debug", "relWithDebInfo", "minSizeRel", "release"}

func buildTypeRank(s string) int {
	for i, bt := range canonicalBuildTypes {
		if strings.EqualFold(s, bt) {
			return i
		}
	}
	return -1
}

// normalizeBuildType parses and canonicalizes a Lake `BuildType` string.
func normalizeBuildType(raw string) (string, error) {
	s := strings.TrimSpace(raw)
	if s == "" {
		return "", nil
	}
	s = strings.TrimPrefix(s, "BuildType.")
	s = strings.TrimPrefix(s, ".")
	s = strings.TrimSpace(strings.Trim(s, `"'`))
	if s == "" {
		return "", nil
	}
	idx := buildTypeRank(s)
	if idx < 0 {
		return "", fmt.Errorf("unsupported buildType %q", raw)
	}
	return canonicalBuildTypes[idx], nil
}

// EffectiveBuildType returns `min(pkgBT, targetBT)` matching Lake's build-type lattice.
func EffectiveBuildType(pkgBT, targetBT string) string {
	p := pkgBT
	if p == "" {
		p = "release"
	}
	t := targetBT
	if t == "" {
		t = "release"
	}
	pr := buildTypeRank(p)
	tr := buildTypeRank(t)
	if pr < 0 {
		return t
	}
	if tr < 0 || pr <= tr {
		return p
	}
	return t
}

// BuildTypeLeanOptions returns implicit Lean options implied by bt.
func BuildTypeLeanOptions(bt string) []LeanOption {
	if strings.EqualFold(strings.TrimSpace(bt), "debug") {
		return []LeanOption{{Name: "debugAssertions", Value: true}}
	}
	return nil
}

type extractedLeanArgs struct {
	Opts    []LeanOption
	Dynlibs []string
	Plugins []string
}

func extractLeanArgs(args []string, fieldName string) (extractedLeanArgs, error) {
	if len(args) == 0 {
		return extractedLeanArgs{}, nil
	}
	var out extractedLeanArgs
	for i := 0; i < len(args); i++ {
		arg := args[i]
		switch {
		case arg == "-D":
			if i+1 >= len(args) {
				return extractedLeanArgs{}, fmt.Errorf("%s has trailing -D without option value", fieldName)
			}
			i++
			opt, err := parseDefineFlag(args[i])
			if err != nil {
				return extractedLeanArgs{}, fmt.Errorf("%s -D%s: %w", fieldName, args[i], err)
			}
			out.Opts = append(out.Opts, opt)
		case strings.HasPrefix(arg, "-D"):
			opt, err := parseDefineFlag(strings.TrimPrefix(arg, "-D"))
			if err != nil {
				return extractedLeanArgs{}, fmt.Errorf("%s %s: %w", fieldName, arg, err)
			}
			out.Opts = append(out.Opts, opt)
		case arg == "--load-dynlib":
			if i+1 >= len(args) {
				return extractedLeanArgs{}, fmt.Errorf("%s has trailing --load-dynlib without path", fieldName)
			}
			i++
			out.Dynlibs = append(out.Dynlibs, args[i])
		case strings.HasPrefix(arg, "--load-dynlib="):
			out.Dynlibs = append(out.Dynlibs, strings.TrimPrefix(arg, "--load-dynlib="))
		case arg == "--plugin":
			if i+1 >= len(args) {
				return extractedLeanArgs{}, fmt.Errorf("%s has trailing --plugin without path", fieldName)
			}
			i++
			out.Plugins = append(out.Plugins, args[i])
		case strings.HasPrefix(arg, "--plugin="):
			out.Plugins = append(out.Plugins, strings.TrimPrefix(arg, "--plugin="))
		case arg == "-M" || arg == "--memory":
			if i+1 >= len(args) {
				return extractedLeanArgs{}, fmt.Errorf("%s has trailing %s without value", fieldName, arg)
			}
			i++
			if err := validateMemoryLimitMB(args[i], fieldName, arg); err != nil {
				return extractedLeanArgs{}, err
			}
		case strings.HasPrefix(arg, "-M") && len(arg) > 2:
			if err := validateMemoryLimitMB(arg[2:], fieldName, "-M"); err != nil {
				return extractedLeanArgs{}, err
			}
		case strings.HasPrefix(arg, "--memory="):
			if err := validateMemoryLimitMB(strings.TrimPrefix(arg, "--memory="), fieldName, "--memory"); err != nil {
				return extractedLeanArgs{}, err
			}
		case isTwoTokenRuntimeFlag(arg):
			if i+1 >= len(args) {
				return extractedLeanArgs{}, fmt.Errorf("%s has trailing %s without value", fieldName, arg)
			}
			i++
			if args[i] == "" {
				return extractedLeanArgs{}, fmt.Errorf("%s has empty %s value", fieldName, arg)
			}
		case isEqRuntimeFlag(arg):
			flag, val, _ := strings.Cut(arg, "=")
			if val == "" {
				return extractedLeanArgs{}, fmt.Errorf("%s has empty %s value", fieldName, flag)
			}
		case isShortAttachedRuntimeFlag(arg):
			continue
		default:
			return extractedLeanArgs{}, fmt.Errorf("unsupported Lean CLI flag %q in %s", arg, fieldName)
		}
	}
	return out, nil
}

func parseDefineFlag(rest string) (LeanOption, error) {
	eq := strings.IndexByte(rest, '=')
	if eq <= 0 {
		return LeanOption{}, fmt.Errorf("invalid -D parameter %q in Lean args", "-D"+rest)
	}
	name := rest[:eq]
	valStr := rest[eq+1:]
	var val any
	switch {
	case valStr == "true":
		val = true
	case valStr == "false":
		val = false
	default:
		if valStr != "" && !strings.HasPrefix(valStr, "+") {
			if iv, err := strconv.ParseInt(valStr, 10, 64); err == nil {
				val = iv
			}
		}
		if val == nil {
			val = valStr
		}
	}
	return normalizeLeanOption(LeanOption{Name: name, Value: val})
}

func validateMemoryLimitMB(raw, fieldName, flag string) error {
	if raw == "" {
		return fmt.Errorf("%s has empty %s value", fieldName, flag)
	}
	if strings.HasPrefix(raw, "+") {
		return fmt.Errorf("%s %s expects non-negative integer MiB, got %q", fieldName, flag, raw)
	}
	mb, err := strconv.ParseInt(raw, 10, 64)
	if err != nil || mb < 0 {
		return fmt.Errorf("%s %s expects non-negative integer MiB, got %q", fieldName, flag, raw)
	}
	return nil
}

func isTwoTokenRuntimeFlag(arg string) bool {
	return arg == "-j" || arg == "--threads" ||
		arg == "-T" || arg == "--timeout" ||
		arg == "--tstack" || arg == "-s"
}

func isEqRuntimeFlag(arg string) bool {
	return strings.HasPrefix(arg, "--threads=") ||
		strings.HasPrefix(arg, "--timeout=") ||
		strings.HasPrefix(arg, "--tstack=")
}

func isShortAttachedRuntimeFlag(arg string) bool {
	if len(arg) <= 2 {
		return false
	}
	if !strings.HasPrefix(arg, "-j") && !strings.HasPrefix(arg, "-T") && !strings.HasPrefix(arg, "-s") {
		return false
	}
	for i := 2; i < len(arg); i++ {
		if arg[i] < '0' || arg[i] > '9' {
			return false
		}
	}
	return true
}

// TrimGuillemets removes outer `«...»` delimiters if present.
func TrimGuillemets(s string) string {
	s = strings.TrimSpace(s)
	if strings.HasPrefix(s, "«") && strings.HasSuffix(s, "»") && len(s) >= len("«»") {
		return s[len("«") : len(s)-len("»")]
	}
	return s
}

// CleanTargetName normalizes a Lean target identifier.
func CleanTargetName(s string) string {
	s = strings.TrimSpace(s)
	s = strings.TrimLeft(s, "`")
	return TrimGuillemets(s)
}

// cleanTargetNames strips empty entries from target names.
func cleanTargetNames(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := make([]string, 0, len(in))
	for _, s := range in {
		if c := CleanTargetName(s); c != "" {
			out = append(out, c)
		}
	}
	return out
}

// normalizeGlobOrModuleSpec normalizes a Lake module name or glob pattern (`Foo.*`, `Foo.+`).
func normalizeGlobOrModuleSpec(s string) string {
	s = strings.TrimSpace(s)
	s = strings.TrimLeft(s, "`")
	s = strings.TrimSpace(s)
	if s == "" {
		return ""
	}
	suffix := ""
	switch {
	case strings.HasSuffix(s, ".*"):
		suffix = ".*"
		s = strings.TrimSuffix(s, ".*")
	case strings.HasSuffix(s, ".+"):
		suffix = ".+"
		s = strings.TrimSuffix(s, ".+")
	}
	if s == "" {
		return ""
	}
	segs := leanlex.SplitModuleSegments(s)
	clean := make([]string, 0, len(segs))
	for _, seg := range segs {
		seg = TrimGuillemets(seg)
		if seg == "" {
			return ""
		}
		clean = append(clean, seg)
	}
	return leanlex.FormatModuleSegments(clean) + suffix
}

// cleanModList normalizes a list of module names or globs.
func cleanModList(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := make([]string, 0, len(in))
	for _, s := range in {
		if c := normalizeGlobOrModuleSpec(s); c != "" {
			out = append(out, c)
		}
	}
	return out
}

// ResolveSubPath resolves rel beneath root when relative or empty.
func ResolveSubPath(root, rel string) string {
	if rel == "" || rel == "." {
		return filepath.Clean(root)
	}
	if filepath.IsAbs(rel) {
		return filepath.Clean(rel)
	}
	return filepath.Join(root, filepath.FromSlash(rel))
}

// FinalizeConfig applies one canonical option-folding, srcDir resolution, and target-inheritance
// pass regardless of whether Config originated from `lakefile.toml`, declarative `lakefile.lean`,
// or Lean evaluation fallback.
func FinalizeConfig(cfg *Config, projRoot string) {
	if strings.TrimSpace(cfg.PkgSrcDir) == "" {
		cfg.PkgSrcDir = "."
	} else {
		cfg.PkgSrcDir = filepath.Clean(filepath.FromSlash(strings.TrimSpace(cfg.PkgSrcDir)))
	}
	cfg.SemanticOpts = FoldLeanOptions(
		cfg.PkgWeakArgOpts,
		cfg.PkgMoreArgOpts,
		BuildTypeLeanOptions(EffectiveBuildType(cfg.PkgBuildType, "")),
		cfg.PkgLeanOpts,
	)
	baseSrc := ResolveSubPath(projRoot, cfg.PkgSrcDir)
	if len(cfg.Libs) == 0 && cfg.PkgName != "" {
		cfg.Libs = append(cfg.Libs, LibTargetSpec{
			Name:      cfg.PkgName,
			Roots:     cleanModList([]string{cfg.PkgName}),
			BuildType: cfg.PkgBuildType,
		})
	}
	for i := range cfg.Libs {
		l := &cfg.Libs[i]
		l.SrcDir = ResolveSubPath(baseSrc, strings.TrimSpace(l.RelSrcDir))
		if rel, err := filepath.Rel(projRoot, l.SrcDir); err == nil {
			l.RelSrcDir = filepath.ToSlash(rel)
		} else {
			l.RelSrcDir = "."
		}
		l.PrecompileModules = cfg.PrecompileModules || l.PrecompileModules
		l.RequiresModuleSystem = cfg.RequiresModuleSystem || l.RequiresModuleSystem
		l.AllowNonModules = cfg.AllowNonModules || l.AllowNonModules
	}
}
