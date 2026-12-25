package lakefile

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// ErrEvalRequired is returned by the declarative `lakefile.lean` parser when a file uses
// non-declarative expressions that require Lean/Lake evaluation.
var ErrEvalRequired = errors.New("lakefile.lean requires Lake evaluation")

const (
	guilOpen  = "\u00ab"
	guilClose = "\u00bb"
)

// parseDeclarativeLean parses strictly declarative `lakefile.lean` manifests (`import Lake`,
// `open Lake DSL`, `package`, `lean_lib`, `lean_exe`, literal `require`, `@[default_target]`,
// and `attribute [default_target]`). Any dynamic expression, unsupported top-level declaration,
// or unknown field fails closed with ErrEvalRequired so Load falls back to `evalViaLean`.
func parseDeclarativeLean(projRoot string, data []byte) (Config, error) {
	stripped := leanlex.StripCommentsPreserveLines(data)
	if !balancedDelims(stripped) {
		return Config{}, fmt.Errorf("%w: unbalanced delimiters", ErrEvalRequired)
	}
	blocks := splitTopLevelBlocks(stripped)

	var out Config
	var attrDefaults []string
	sawPackage := false

	for _, blk := range blocks {
		blk = strings.TrimSpace(blk)
		if blk == "" {
			continue
		}
		kw0, afterKW0 := splitFirstWord(blk)
		if kw0 == "attribute" {
			defTargets, ok := parseAttributeDefaultTarget(afterKW0)
			if !ok {
				return Config{}, fmt.Errorf("%w: unsupported attribute directive %q", ErrEvalRequired, firstLinePreview(blk))
			}
			attrDefaults = append(attrDefaults, defTargets...)
			continue
		}
		hasDef, rest, err := stripStrictLeadingAttrs(blk)
		if err != nil {
			return Config{}, err
		}
		kw, afterKW := splitFirstWord(rest)
		switch kw {
		case "import":
			if hasDef {
				return Config{}, fmt.Errorf("%w: attribute on import", ErrEvalRequired)
			}
			if !isDeclarativeImport(afterKW) {
				return Config{}, fmt.Errorf("%w: non-Lake import %q", ErrEvalRequired, firstLinePreview(blk))
			}
		case "open":
			if hasDef {
				return Config{}, fmt.Errorf("%w: attribute on open", ErrEvalRequired)
			}
			if !isDeclarativeOpen(afterKW) {
				return Config{}, fmt.Errorf("%w: unsupported open %q", ErrEvalRequired, firstLinePreview(blk))
			}
		case "require":
			if hasDef {
				return Config{}, fmt.Errorf("%w: attribute on require", ErrEvalRequired)
			}
			dep, err := parseStrictLeanRequire(afterKW)
			if err != nil {
				return Config{}, err
			}
			out.Requires = append(out.Requires, dep)
		case "package":
			if hasDef {
				return Config{}, fmt.Errorf("%w: attribute on package", ErrEvalRequired)
			}
			if sawPackage {
				return Config{}, fmt.Errorf("%w: duplicate package declaration", ErrEvalRequired)
			}
			sawPackage = true
			if err := parsePackageDecl(afterKW, &out); err != nil {
				return Config{}, err
			}
		case "lean_lib":
			lib, err := parseDeclarativeTarget(afterKW, false)
			if err != nil {
				return Config{}, err
			}
			if hasDef && lib.Name != "" {
				out.DefaultTargets = append(out.DefaultTargets, lib.Name)
			}
			out.Libs = append(out.Libs, lib)
		case "lean_exe":
			exe, err := parseDeclarativeTarget(afterKW, true)
			if err != nil {
				return Config{}, err
			}
			if hasDef && exe.Name != "" {
				out.DefaultTargets = append(out.DefaultTargets, exe.Name)
			}
			out.Libs = append(out.Libs, exe)
		default:
			return Config{}, fmt.Errorf("%w: unsupported top-level declaration %q", ErrEvalRequired, kw)
		}
	}

	if !sawPackage {
		return Config{}, fmt.Errorf("%w: missing package declaration", ErrEvalRequired)
	}

	out.DefaultTargets = cleanTargetNames(append(out.DefaultTargets, attrDefaults...))
	FinalizeConfig(&out, projRoot)
	return out, nil
}

func firstLinePreview(s string) string {
	s = strings.TrimSpace(s)
	if nl := strings.IndexByte(s, '\n'); nl >= 0 {
		s = strings.TrimSpace(s[:nl])
	}
	if len(s) > 80 {
		return s[:80] + "..."
	}
	return s
}

func isDeclarativeImport(afterKW string) bool {
	toks := strings.Fields(afterKW)
	if len(toks) != 1 {
		return false
	}
	return toks[0] == "Lake" || toks[0] == "Lake.DSL"
}

func isDeclarativeOpen(afterKW string) bool {
	toks := strings.Fields(afterKW)
	if len(toks) == 0 {
		return false
	}
	for _, t := range toks {
		switch t {
		case "Lake", "DSL", "Lake.DSL":
		default:
			return false
		}
	}
	return true
}

func stripStrictLeadingAttrs(blk string) (hasDefaultTarget bool, rest string, err error) {
	s := strings.TrimSpace(blk)
	for strings.HasPrefix(s, "@[") {
		end := findMatchingBracket(s, 1, '[', ']')
		if end < 0 {
			return false, "", fmt.Errorf("%w: unclosed attribute %q", ErrEvalRequired, firstLinePreview(s))
		}
		inner := strings.TrimSpace(s[2:end])
		for _, part := range strings.Split(inner, ",") {
			p := strings.TrimSpace(part)
			if p == "default_target" {
				hasDefaultTarget = true
				continue
			}
			return false, "", fmt.Errorf("%w: unsupported attribute %q", ErrEvalRequired, p)
		}
		s = strings.TrimSpace(s[end+1:])
	}
	return hasDefaultTarget, s, nil
}

func parsePackageDecl(afterKW string, out *Config) error {
	name, body, hasWhere, err := splitStrictDeclHeaderAndBody(afterKW, "package")
	if err != nil {
		return err
	}
	out.PkgName = CleanTargetName(name)
	if !hasWhere || strings.TrimSpace(body) == "" {
		return nil
	}
	fields, err := parseWhereFields(body, "package")
	if err != nil {
		return err
	}
	for _, f := range fields {
		switch f.name {
		case "srcDir":
			s, ok := parseStringLiteral(f.expr)
			if !ok {
				return fmt.Errorf("%w: package.srcDir %q", ErrEvalRequired, f.expr)
			}
			out.PkgSrcDir = s
		case "buildType":
			bt, err := normalizeBuildType(f.expr)
			if err != nil {
				return fmt.Errorf("%w: package.buildType %q (%v)", ErrEvalRequired, f.expr, err)
			}
			out.PkgBuildType = bt
		case "precompileModules":
			v, ok := parseBoolLiteral(f.expr)
			if !ok {
				return fmt.Errorf("%w: package.precompileModules %q", ErrEvalRequired, f.expr)
			}
			out.PrecompileModules = v
		case "requiresModuleSystem":
			v, ok := parseBoolLiteral(f.expr)
			if !ok {
				return fmt.Errorf("%w: package.requiresModuleSystem %q", ErrEvalRequired, f.expr)
			}
			out.RequiresModuleSystem = v
		case "allowNonModules":
			v, ok := parseBoolLiteral(f.expr)
			if !ok {
				return fmt.Errorf("%w: package.allowNonModules %q", ErrEvalRequired, f.expr)
			}
			out.AllowNonModules = v
		case "weakLeanArgs":
			arr, ok := parseStringArrayLiteral(f.expr)
			if !ok {
				return fmt.Errorf("%w: package.weakLeanArgs %q", ErrEvalRequired, f.expr)
			}
			res, err := extractLeanArgs(arr, "package.weakLeanArgs")
			if err != nil {
				return err
			}
			out.PkgWeakArgOpts = append(out.PkgWeakArgOpts, res.Opts...)
			out.PkgDynlibs = append(out.PkgDynlibs, res.Dynlibs...)
			out.PkgPlugins = append(out.PkgPlugins, res.Plugins...)
		case "moreLeanArgs":
			arr, ok := parseStringArrayLiteral(f.expr)
			if !ok {
				return fmt.Errorf("%w: package.moreLeanArgs %q", ErrEvalRequired, f.expr)
			}
			res, err := extractLeanArgs(arr, "package.moreLeanArgs")
			if err != nil {
				return err
			}
			out.PkgMoreArgOpts = append(out.PkgMoreArgOpts, res.Opts...)
			out.PkgDynlibs = append(out.PkgDynlibs, res.Dynlibs...)
			out.PkgPlugins = append(out.PkgPlugins, res.Plugins...)
		case "leanOptions":
			opts, ok := parseOptionArrayLiteral(f.expr)
			if !ok {
				return fmt.Errorf("%w: package.leanOptions %q", ErrEvalRequired, f.expr)
			}
			out.PkgLeanOpts = append(out.PkgLeanOpts, opts...)
		case "version":
			if !isSemverOrStringLiteral(f.expr) {
				return fmt.Errorf("%w: package.version %q", ErrEvalRequired, f.expr)
			}
		case "description", "license", "homepage", "readmeFile", "buildArchive", "releaseRepo", "testDriver", "lintDriver":
			if _, ok := parseStringLiteral(f.expr); !ok {
				return fmt.Errorf("%w: package.%s %q", ErrEvalRequired, f.name, f.expr)
			}
		case "keywords", "moreServerArgs", "moreLinkArgs", "weakLinkArgs", "moreLeancArgs", "weakLeancArgs":
			if _, ok := parseStringArrayLiteral(f.expr); !ok {
				return fmt.Errorf("%w: package.%s %q", ErrEvalRequired, f.name, f.expr)
			}
		case "reservoir", "platformIndependent", "preferReleaseBuild", "supportInterpreter":
			if _, ok := parseBoolLiteral(f.expr); !ok {
				return fmt.Errorf("%w: package.%s %q", ErrEvalRequired, f.name, f.expr)
			}
		default:
			return fmt.Errorf("%w: unsupported package field %q", ErrEvalRequired, f.name)
		}
	}
	return nil
}

func parseDeclarativeTarget(afterKW string, isExe bool) (LibTargetSpec, error) {
	declKind := "lean_lib"
	if isExe {
		declKind = "lean_exe"
	}
	rawName, body, hasWhere, err := splitStrictDeclHeaderAndBody(afterKW, declKind)
	if err != nil {
		return LibTargetSpec{}, err
	}
	name := CleanTargetName(rawName)
	spec := LibTargetSpec{
		Name:  name,
		IsExe: isExe,
	}
	hasExplicitRoots := false
	hasExplicitRoot := false
	kind := declKind + "." + name

	if hasWhere && strings.TrimSpace(body) != "" {
		fields, err := parseWhereFields(body, kind)
		if err != nil {
			return LibTargetSpec{}, err
		}
		for _, f := range fields {
			switch f.name {
			case "srcDir":
				s, ok := parseStringLiteral(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.srcDir %q", ErrEvalRequired, name, f.expr)
				}
				spec.RelSrcDir = s
			case "buildType":
				bt, err := normalizeBuildType(f.expr)
				if err != nil {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.buildType %q (%v)", ErrEvalRequired, name, f.expr, err)
				}
				spec.BuildType = bt
			case "precompileModules":
				if isExe {
					return LibTargetSpec{}, fmt.Errorf("%w: lean_exe %s does not accept precompileModules", ErrEvalRequired, name)
				}
				v, ok := parseBoolLiteral(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.precompileModules %q", ErrEvalRequired, name, f.expr)
				}
				spec.PrecompileModules = v
			case "requiresModuleSystem":
				v, ok := parseBoolLiteral(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.requiresModuleSystem %q", ErrEvalRequired, name, f.expr)
				}
				spec.RequiresModuleSystem = v
			case "allowNonModules":
				v, ok := parseBoolLiteral(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.allowNonModules %q", ErrEvalRequired, name, f.expr)
				}
				spec.AllowNonModules = v
			case "root":
				if !isExe {
					return LibTargetSpec{}, fmt.Errorf("%w: unsupported lean_lib field %q", ErrEvalRequired, f.name)
				}
				sym, ok := parseLeanSymbol(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.root %q", ErrEvalRequired, name, f.expr)
				}
				spec.Roots = cleanModList([]string{sym})
				hasExplicitRoot = true
			case "roots":
				if isExe {
					return LibTargetSpec{}, fmt.Errorf("%w: unsupported lean_exe field %q", ErrEvalRequired, f.name)
				}
				arr, ok := parseSymbolArrayLiteral(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.roots %q", ErrEvalRequired, name, f.expr)
				}
				spec.Roots = cleanModList(arr)
				hasExplicitRoots = true
			case "globs":
				if isExe {
					return LibTargetSpec{}, fmt.Errorf("%w: unsupported lean_exe field %q", ErrEvalRequired, f.name)
				}
				globs, ok := parseGlobArrayLiteral(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.globs %q", ErrEvalRequired, name, f.expr)
				}
				spec.Globs = cleanModList(globs)
			case "weakLeanArgs":
				arr, ok := parseStringArrayLiteral(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.weakLeanArgs %q", ErrEvalRequired, name, f.expr)
				}
				res, err := extractLeanArgs(arr, kind+".weakLeanArgs")
				if err != nil {
					return LibTargetSpec{}, err
				}
				spec.WeakArgOpts = res.Opts
				spec.Dynlibs = append(spec.Dynlibs, res.Dynlibs...)
				spec.Plugins = append(spec.Plugins, res.Plugins...)
			case "moreLeanArgs":
				arr, ok := parseStringArrayLiteral(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.moreLeanArgs %q", ErrEvalRequired, name, f.expr)
				}
				res, err := extractLeanArgs(arr, kind+".moreLeanArgs")
				if err != nil {
					return LibTargetSpec{}, err
				}
				spec.MoreArgOpts = res.Opts
				spec.Dynlibs = append(spec.Dynlibs, res.Dynlibs...)
				spec.Plugins = append(spec.Plugins, res.Plugins...)
			case "leanOptions":
				opts, ok := parseOptionArrayLiteral(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.leanOptions %q", ErrEvalRequired, name, f.expr)
				}
				spec.LeanOpts = opts
			case "moreServerArgs", "moreLinkArgs", "weakLinkArgs", "moreLeancArgs", "weakLeancArgs":
				if _, ok := parseStringArrayLiteral(f.expr); !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.%s %q", ErrEvalRequired, name, f.name, f.expr)
				}
			case "supportInterpreter":
				if _, ok := parseBoolLiteral(f.expr); !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.%s %q", ErrEvalRequired, name, f.name, f.expr)
				}
			default:
				return LibTargetSpec{}, fmt.Errorf("%w: unsupported %s field %q", ErrEvalRequired, declKind, f.name)
			}
		}
	}

	if isExe && !hasExplicitRoot && rawName != "" {
		spec.Roots = cleanModList([]string{rawName})
	}
	if !isExe && !hasExplicitRoots && rawName != "" {
		spec.Roots = cleanModList([]string{rawName})
	}
	return spec, nil
}

type whereField struct {
	name string
	expr string
}

func parseWhereFields(body, owner string) ([]whereField, error) {
	lines := strings.Split(body, "\n")
	var out []whereField
	seen := make(map[string]bool)
	for i := 0; i < len(lines); i++ {
		trim := strings.TrimSpace(lines[i])
		if trim == "" {
			continue
		}
		name, rhs, ok := splitFieldAssignLine(trim)
		if !ok {
			return nil, fmt.Errorf("%w: unsupported line in %s body: %q", ErrEvalRequired, owner, trim)
		}
		if seen[name] {
			return nil, fmt.Errorf("%w: duplicate field %s.%s", ErrEvalRequired, owner, name)
		}
		seen[name] = true
		baseIndent := leadingSpaces(lines[i])
		valLines := []string{rhs}
		var bal delimBalance
		bal.feedLine(rhs)
		for i+1 < len(lines) {
			nextRaw := lines[i+1]
			nextTrim := strings.TrimSpace(nextRaw)
			if nextTrim == "" {
				if !bal.balanced() {
					valLines = append(valLines, "")
					bal.feedLine("")
				}
				i++
				continue
			}
			if bal.balanced() && leadingSpaces(nextRaw) <= baseIndent {
				if _, _, isAssign := splitFieldAssignLine(nextTrim); isAssign {
					break
				}
				return nil, fmt.Errorf("%w: unexpected trailing line in %s.%s: %q", ErrEvalRequired, owner, name, nextTrim)
			}
			i++
			valLines = append(valLines, nextRaw)
			bal.feedLine(nextRaw)
		}
		expr := strings.TrimSpace(strings.Join(valLines, "\n"))
		if expr == "" || !bal.balanced() {
			return nil, fmt.Errorf("%w: malformed expression for %s.%s", ErrEvalRequired, owner, name)
		}
		out = append(out, whereField{name: name, expr: expr})
	}
	return out, nil
}

func leadingSpaces(s string) int {
	return len(s) - len(strings.TrimLeft(s, " \t"))
}

func splitFieldAssignLine(trim string) (name, rhs string, ok bool) {
	idx := strings.Index(trim, ":=")
	if idx <= 0 {
		return "", "", false
	}
	lhs := strings.TrimSpace(trim[:idx])
	if !isPlainIdent(lhs) {
		return "", "", false
	}
	return lhs, strings.TrimSpace(trim[idx+2:]), true
}

func isPlainIdent(s string) bool {
	if s == "" {
		return false
	}
	for i, r := range s {
		if i == 0 {
			if !unicode.IsLetter(r) && r != '_' {
				return false
			}
			continue
		}
		if !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '_' && r != '\'' && r != '?' {
			return false
		}
	}
	return true
}

func isSemverOrStringLiteral(expr string) bool {
	s := strings.TrimSpace(expr)
	if _, ok := parseStringLiteral(s); ok {
		return true
	}
	if strings.HasPrefix(s, "v!") {
		_, ok := parseStringLiteral(strings.TrimSpace(s[2:]))
		return ok
	}
	return false
}

func parseStrictLeanRequire(afterKW string) (string, error) {
	s := strings.TrimSpace(afterKW)
	if s == "" {
		return "", fmt.Errorf("%w: empty require declaration", ErrEvalRequired)
	}
	isQuotedScope := strings.HasPrefix(s, "\"")
	name, rest, ok := consumeDeclNameToken(s)
	if !ok {
		return "", fmt.Errorf("%w: unsupported require syntax %q", ErrEvalRequired, firstLinePreview(afterKW))
	}
	rest = strings.TrimSpace(rest)
	// Match Lake.DSL.depName: `atomic(str " / ")? identOrStr` (scope must be a quoted string literal).
	if strings.HasPrefix(rest, "/") {
		if !isQuotedScope {
			return "", fmt.Errorf("%w: unquoted require scope %q", ErrEvalRequired, firstLinePreview(afterKW))
		}
		rest = strings.TrimSpace(rest[1:])
		pkg, tail, ok := consumeDeclNameToken(rest)
		if !ok {
			return "", fmt.Errorf("%w: unsupported scoped require %q", ErrEvalRequired, firstLinePreview(afterKW))
		}
		name = pkg
		rest = strings.TrimSpace(tail)
	}
	// Accept optional `@ "rev"` or `@ git "rev"` before/without `from`.
	if strings.HasPrefix(rest, "@") {
		var ok bool
		rest, ok = consumeRequireAtSpec(strings.TrimSpace(rest[1:]))
		if !ok {
			return "", fmt.Errorf("%w: non-literal require version/rev %q", ErrEvalRequired, firstLinePreview(afterKW))
		}
		rest = strings.TrimSpace(rest)
	}
	if afterFrom, ok := cutKeyword(rest, "from"); ok {
		tail := strings.TrimSpace(afterFrom)
		if afterGit, ok := cutKeyword(tail, "git"); ok {
			_, next, ok := consumeStringToken(strings.TrimSpace(afterGit))
			if !ok {
				return "", fmt.Errorf("%w: non-literal require from git URL %q", ErrEvalRequired, firstLinePreview(afterKW))
			}
			next = strings.TrimSpace(next)
			if strings.HasPrefix(next, "@") {
				_, next, ok = consumeStringToken(strings.TrimSpace(next[1:]))
				if !ok {
					return "", fmt.Errorf("%w: non-literal require from git rev %q", ErrEvalRequired, firstLinePreview(afterKW))
				}
				next = strings.TrimSpace(next)
			}
			// Match Lake.DSL.fromGit: optional `/ "subDir"` clause.
			if strings.HasPrefix(next, "/") {
				_, next, ok = consumeStringToken(strings.TrimSpace(next[1:]))
				if !ok {
					return "", fmt.Errorf("%w: non-literal require subdir %q", ErrEvalRequired, firstLinePreview(afterKW))
				}
				next = strings.TrimSpace(next)
			}
			rest = next
		} else {
			pathTail := tail
			if afterCopy, ok := cutKeyword(pathTail, "copy"); ok {
				pathTail = strings.TrimSpace(afterCopy)
			}
			if !strings.HasPrefix(pathTail, "\"") {
				return "", fmt.Errorf("%w: dynamic require source %q", ErrEvalRequired, firstLinePreview(afterKW))
			}
			_, next, ok := consumeStringToken(pathTail)
			if !ok {
				return "", fmt.Errorf("%w: non-literal require path %q", ErrEvalRequired, firstLinePreview(afterKW))
			}
			rest = strings.TrimSpace(next)
		}
	}
	if rest != "" {
		return "", fmt.Errorf("%w: dynamic require clause %q", ErrEvalRequired, firstLinePreview(rest))
	}
	cleaned := CleanTargetName(name)
	if cleaned == "" {
		return "", fmt.Errorf("%w: empty require package name", ErrEvalRequired)
	}
	return cleaned, nil
}

func cutKeyword(s, kw string) (string, bool) {
	tail, ok := strings.CutPrefix(s, kw)
	if !ok {
		return "", false
	}
	if tail == "" {
		return "", true
	}
	r, _ := utf8.DecodeRuneInString(tail)
	if !unicode.IsSpace(r) {
		return "", false
	}
	return tail, true
}

func readGuillemet(s string) (inner, rest string, ok bool) {
	body, found := strings.CutPrefix(s, guilOpen)
	if !found {
		return "", "", false
	}
	inner, rest, found = strings.Cut(body, guilClose)
	if !found {
		return "", "", false
	}
	return inner, rest, true
}

func consumeRequireAtSpec(s string) (string, bool) {
	s = strings.TrimSpace(s)
	if after, ok := cutKeyword(s, "git"); ok {
		s = strings.TrimSpace(after)
	}
	_, rest, ok := consumeStringToken(s)
	return rest, ok
}

func consumeStringToken(s string) (val, rest string, ok bool) {
	s = strings.TrimSpace(s)
	val, end, parsed := leanlex.ParseLeanStringAt(s, 0)
	if !parsed {
		return "", "", false
	}
	return val, s[end:], true
}

func consumeDeclNameToken(s string) (name, rest string, ok bool) {
	s = strings.TrimSpace(s)
	if s == "" {
		return "", "", false
	}
	if s[0] == '"' {
		val, tail, ok := consumeStringToken(s)
		if !ok || val == "" {
			return "", "", false
		}
		return leanlex.FormatModuleSegments([]string{val}), tail, true
	}
	if strings.HasPrefix(s, guilOpen) {
		inner, tail, found := readGuillemet(s)
		if !found || inner == "" {
			return "", "", false
		}
		return guilOpen + inner + guilClose, tail, true
	}
	i := 0
	for i < len(s) {
		r, w := utf8.DecodeRuneInString(s[i:])
		if r == '.' || r == '_' || r == '\'' || unicode.IsLetter(r) || unicode.IsDigit(r) {
			if i == 0 && (r == '.' || unicode.IsDigit(r)) {
				return "", "", false
			}
			i += w
			continue
		}
		break
	}
	if i == 0 {
		return "", "", false
	}
	return s[:i], s[i:], true
}

func splitStrictDeclHeaderAndBody(afterKW, kind string) (name, body string, hasWhere bool, err error) {
	name, rest, ok := consumeDeclNameToken(afterKW)
	if !ok {
		return "", "", false, fmt.Errorf("%w: expected %s name in %q", ErrEvalRequired, kind, firstLinePreview(afterKW))
	}
	restTrim := strings.TrimSpace(rest)
	if restTrim == "" {
		return name, "", false, nil
	}
	if after, ok := cutKeyword(restTrim, "where"); ok {
		rawAfter := strings.TrimLeft(after, " \t")
		rawAfter = strings.TrimLeft(rawAfter, "\r\n")
		rawAfter = strings.TrimRight(rawAfter, " \t\r\n")
		return name, rawAfter, true, nil
	}
	return "", "", false, fmt.Errorf("%w: non-declarative %s body syntax near %q", ErrEvalRequired, kind, firstLinePreview(restTrim))
}

func splitTopLevelBlocks(stripped string) []string {
	lines := strings.Split(stripped, "\n")
	var blocks []string
	var cur []string
	var bal delimBalance
	onlyAttrs := true
	attrChecked := 0
	flush := func() {
		if len(cur) > 0 {
			blocks = append(blocks, strings.Join(cur, "\n"))
			cur = nil
			bal = delimBalance{}
			onlyAttrs = true
			attrChecked = 0
		}
	}
	for _, line := range lines {
		trim := strings.TrimSpace(line)
		if trim == "" {
			if len(cur) > 0 {
				cur = append(cur, "")
				bal.feedLine("")
			}
			continue
		}
		indented := len(line) > 0 && (line[0] == ' ' || line[0] == '\t')
		if !indented && !declContinues(cur, trim, &bal, &onlyAttrs, &attrChecked) {
			flush()
		}
		cur = append(cur, line)
		bal.feedLine(line)
	}
	flush()
	return blocks
}

func declContinues(cur []string, nextTrim string, bal *delimBalance, onlyAttrs *bool, attrChecked *int) bool {
	if len(cur) == 0 {
		return false
	}
	if strings.HasPrefix(nextTrim, "|") || strings.HasPrefix(nextTrim, "where") || strings.HasPrefix(nextTrim, "]") {
		return true
	}
	if !bal.balanced() {
		return true
	}
	if !*onlyAttrs {
		return false
	}
	for *attrChecked < len(cur) && strings.TrimSpace(cur[*attrChecked]) == "" {
		*attrChecked++
	}
	if *attrChecked >= len(cur) {
		return true
	}
	if !strings.HasPrefix(strings.TrimSpace(cur[*attrChecked]), "@[") {
		*onlyAttrs = false
		return false
	}
	// Only continue if every accumulated line so far is still inside leading `@[...]` attribute(s).
	if stripLeadingAttrs(strings.Join(cur[*attrChecked:], "\n")) == "" {
		*attrChecked = len(cur)
		return true
	}
	*onlyAttrs = false
	return false
}

func stripLeadingAttrs(s string) string {
	for {
		s = strings.TrimSpace(s)
		if !strings.HasPrefix(s, "@[") {
			return s
		}
		end := findMatchingBracket(s, 1, '[', ']')
		if end < 0 {
			return ""
		}
		s = s[end+1:]
	}
}

type delimBalance struct {
	depth      int
	inStr      bool
	pendingEsc bool
	underflow  bool
	hasLines   bool
}

func (d *delimBalance) feed(s string) {
	if d.underflow {
		return
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if d.inStr {
			if d.pendingEsc {
				d.pendingEsc = false
				continue
			}
			if c == '\\' {
				d.pendingEsc = true
				continue
			}
			if c == '"' {
				d.inStr = false
			}
			continue
		}
		if c == 0xE2 && i+2 < len(s) && s[i+1] == 0x9F {
			if s[i+2] == 0xA8 {
				d.depth++
				i += 2
				continue
			}
			if s[i+2] == 0xA9 {
				if d.depth == 0 {
					d.underflow = true
					return
				}
				d.depth--
				i += 2
				continue
			}
		}
		switch c {
		case '"':
			d.inStr = true
		case '(', '[', '{':
			d.depth++
		case ')', ']', '}':
			if d.depth == 0 {
				d.underflow = true
				return
			}
			d.depth--
		}
	}
}

func (d *delimBalance) feedLine(line string) {
	if d.hasLines && d.pendingEsc {
		d.pendingEsc = false
	}
	d.hasLines = true
	d.feed(line)
}

func (d *delimBalance) balanced() bool {
	return !d.underflow && d.depth == 0 && !d.inStr
}

func balancedDelims(s string) bool {
	var d delimBalance
	d.feed(s)
	return d.balanced()
}

func findMatchingBracket(s string, openIdx int, openChar, closeChar byte) int {
	if openIdx < 0 || openIdx >= len(s) || s[openIdx] != openChar {
		return -1
	}
	depth := 1
	for i := openIdx + 1; i < len(s); {
		if next, ok := skipLeanLit(s, i, 0); ok {
			i = next
			continue
		}
		switch s[i] {
		case openChar:
			depth++
		case closeChar:
			depth--
			if depth == 0 {
				return i
			}
		}
		i++
	}
	return -1
}

func parseAttributeDefaultTarget(rest string) ([]string, bool) {
	rest = strings.TrimSpace(rest)
	if !strings.HasPrefix(rest, "[") {
		return nil, false
	}
	closeIdx := findMatchingBracket(rest, 0, '[', ']')
	if closeIdx < 0 {
		return nil, false
	}
	if strings.TrimSpace(rest[1:closeIdx]) != "default_target" {
		return nil, false
	}
	tail := strings.TrimSpace(rest[closeIdx+1:])
	var names []string
	for tail != "" {
		tok, next, ok := consumeDeclNameToken(tail)
		if !ok {
			return nil, false
		}
		names = append(names, CleanTargetName(tok))
		tail = strings.TrimSpace(next)
	}
	return names, len(names) > 0
}

func splitFirstWord(s string) (string, string) {
	s = strings.TrimSpace(s)
	i := 0
	for i < len(s) && !unicode.IsSpace(rune(s[i])) {
		i++
	}
	return s[:i], strings.TrimSpace(s[i:])
}

func parseBoolLiteral(expr string) (bool, bool) {
	switch strings.TrimSpace(expr) {
	case "true":
		return true, true
	case "false":
		return false, true
	default:
		return false, false
	}
}

func parseStringLiteral(expr string) (string, bool) {
	s := strings.TrimSpace(expr)
	val, end, ok := leanlex.ParseLeanStringAt(s, 0)
	return val, ok && end == len(s)
}

func parseLeanSymbol(expr string) (string, bool) {
	s := strings.TrimSpace(expr)
	if val, ok := parseStringLiteral(s); ok {
		return val, true
	}
	if !strings.HasPrefix(s, "`") {
		// Unquoted non-backtick names may reference dynamic Lean bindings; fail closed.
		return "", false
	}
	// Double-backtick names resolve in the elaboration environment; require Lean eval.
	if strings.HasPrefix(s, "``") {
		return "", false
	}
	body := s[1:]
	globSuffix := ""
	switch {
	case strings.HasSuffix(body, ".*"):
		globSuffix = ".*"
		body = body[:len(body)-2]
	case strings.HasSuffix(body, ".+"):
		globSuffix = ".+"
		body = body[:len(body)-2]
	}
	if body == "" {
		return "", false
	}
	var parts []string
	for len(body) > 0 {
		if strings.HasPrefix(body, guilOpen) {
			seg, rest, ok := readGuillemet(body)
			if !ok || seg == "" || strings.Contains(seg, guilOpen) || strings.ContainsRune(seg, '.') {
				return "", false
			}
			parts = append(parts, seg)
			body = rest
		} else {
			dot := strings.IndexByte(body, '.')
			var seg string
			if dot < 0 {
				seg = body
				body = ""
			} else {
				seg = body[:dot]
				body = body[dot:]
			}
			if seg == "" || strings.ContainsAny(seg, " \t\r\n()[]{},+-/\\*:;=@#$%^&|<>~`\"«»") {
				return "", false
			}
			parts = append(parts, seg)
		}
		if body == "" {
			break
		}
		if body[0] != '.' {
			return "", false
		}
		body = body[1:]
		if body == "" {
			return "", false
		}
	}
	return strings.Join(parts, ".") + globSuffix, true
}

func splitTopLevelCommas(s string) []string {
	var elems []string
	var cur strings.Builder
	depth := 0
	inStr := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if inStr {
			cur.WriteByte(c)
			if c == '\\' && i+1 < len(s) {
				i++
				cur.WriteByte(s[i])
				continue
			}
			if c == '"' {
				inStr = false
			}
			continue
		}
		if c == 0xE2 && i+2 < len(s) && s[i+1] == 0x9F && (s[i+2] == 0xA8 || s[i+2] == 0xA9) {
			if s[i+2] == 0xA8 {
				depth++
			} else if depth > 0 {
				depth--
			}
			cur.WriteString(s[i : i+3])
			i += 2
			continue
		}
		switch c {
		case '"':
			inStr = true
			cur.WriteByte(c)
		case '(', '[', '{':
			depth++
			cur.WriteByte(c)
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
			cur.WriteByte(c)
		case ',':
			if depth == 0 {
				t := strings.TrimSpace(cur.String())
				if t != "" {
					elems = append(elems, t)
				}
				cur.Reset()
				continue
			}
			cur.WriteByte(c)
		default:
			cur.WriteByte(c)
		}
	}
	if t := strings.TrimSpace(cur.String()); t != "" {
		elems = append(elems, t)
	}
	return elems
}

func parseArrayElements(expr string) ([]string, bool) {
	s := strings.TrimSpace(expr)
	var openIdx int
	switch {
	case strings.HasPrefix(s, "#["):
		openIdx = 1
	case strings.HasPrefix(s, "["):
		openIdx = 0
	default:
		return nil, false
	}
	closeIdx := findMatchingBracket(s, openIdx, '[', ']')
	if closeIdx != len(s)-1 {
		// Reject compound expressions like `#[a] ++ #[b]`.
		return nil, false
	}
	return splitTopLevelCommas(s[openIdx+1 : closeIdx]), true
}

func parseMappedArray[T any](expr string, parse func(string) (T, bool)) ([]T, bool) {
	elems, ok := parseArrayElements(expr)
	if !ok {
		return nil, false
	}
	out := make([]T, 0, len(elems))
	for _, el := range elems {
		v, ok := parse(el)
		if !ok {
			return nil, false
		}
		out = append(out, v)
	}
	return out, true
}

func parseStringArrayLiteral(expr string) ([]string, bool) {
	return parseMappedArray(expr, parseStringLiteral)
}

func parseSymbolArrayLiteral(expr string) ([]string, bool) {
	return parseMappedArray(expr, parseLeanSymbol)
}

func parseGlobLiteral(el string) (string, bool) {
	s := strings.TrimSpace(el)
	// Match Lake.Glob.toString: .submodules -> ".+", .andSubmodules -> ".*".
	for _, spec := range []struct{ pfx, suf string }{
		{"Glob.submodules ", ".+"},
		{".submodules ", ".+"},
		{"Glob.andSubmodules ", ".*"},
		{".andSubmodules ", ".*"},
		{"Glob.one ", ""},
		{".one ", ""},
	} {
		if arg, ok := strings.CutPrefix(s, spec.pfx); ok {
			sym, ok := parseLeanSymbol(arg)
			if !ok {
				return "", false
			}
			return sym + spec.suf, true
		}
	}
	return parseLeanSymbol(s)
}

func parseGlobArrayLiteral(expr string) ([]string, bool) {
	return parseMappedArray(expr, parseGlobLiteral)
}

func parseOptionArrayLiteral(expr string) ([]LeanOption, bool) {
	out, ok := parseMappedArray(expr, parseSingleOptionLiteral)
	if !ok {
		return nil, false
	}
	return FoldLeanOptions(out), true
}

func parseOptionNameSymbol(raw string) (string, bool) {
	if strings.ContainsRune(raw, '\u00ab') {
		// Delegate guillemet-escaped option names to evalViaLean so Name.toString quoting matches Lean 4.
		return "", false
	}
	return parseLeanSymbol(raw)
}

func parseSingleOptionLiteral(el string) (LeanOption, bool) {
	s := strings.TrimSpace(el)
	if strings.HasPrefix(s, "⟨") && strings.HasSuffix(s, "⟩") {
		inside := s[len("⟨") : len(s)-len("⟩")]
		kRaw, vRaw, ok := strings.Cut(inside, ",")
		if !ok {
			return LeanOption{}, false
		}
		k, ok1 := parseOptionNameSymbol(kRaw)
		v, ok2 := parseOptionValLiteral(vRaw)
		if !ok1 || !ok2 {
			return LeanOption{}, false
		}
		norm, err := normalizeLeanOption(LeanOption{Name: k, Value: v})
		return norm, err == nil
	}
	if strings.HasPrefix(s, "{") && strings.HasSuffix(s, "}") {
		inside := s[1 : len(s)-1]
		var name string
		var val any
		var hasN, hasV bool
		for _, part := range splitTopLevelCommas(inside) {
			fk, fv, ok := strings.Cut(part, ":=")
			if !ok {
				return LeanOption{}, false
			}
			switch strings.TrimSpace(fk) {
			case "name":
				if hasN {
					return LeanOption{}, false
				}
				name, hasN = parseOptionNameSymbol(fv)
			case "value":
				if hasV {
					return LeanOption{}, false
				}
				val, hasV = parseOptionValLiteral(fv)
			default:
				return LeanOption{}, false
			}
		}
		if !hasN || !hasV {
			return LeanOption{}, false
		}
		norm, err := normalizeLeanOption(LeanOption{Name: name, Value: val})
		return norm, err == nil
	}
	return LeanOption{}, false
}

func parseOptionValLiteral(expr string) (any, bool) {
	s := strings.TrimSpace(expr)
	for strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") && findMatchingBracket(s, 0, '(', ')') == len(s)-1 {
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
stripPfx:
	for _, pfx := range []string{"Lean.LeanOptionValue.", "LeanOptionValue.", "Lean.DataValue.", "DataValue.", "."} {
		for _, ctor := range []string{"ofBool ", "ofNat ", "ofInt ", "ofString "} {
			if rest, ok := strings.CutPrefix(s, pfx+ctor); ok {
				s = strings.TrimSpace(rest)
				break stripPfx
			}
		}
	}
	if s == "true" {
		return true, true
	}
	if s == "false" {
		return false, true
	}
	if val, ok := parseStringLiteral(s); ok {
		return val, true
	}
	if iv, ok := parseLeanNatLiteral(s); ok {
		return iv, true
	}
	return nil, false
}

// parseLeanNatLiteral parses non-negative Lean 4 natural literals without Go's leading-zero
// octal ambiguity: `0100` is decimal 100 in Lean, while `0x`/`0o`/`0b` select non-decimal bases.
func parseLeanNatLiteral(raw string) (int64, bool) {
	s := strings.TrimSpace(raw)
	if s == "" || strings.HasPrefix(s, "_") || strings.HasSuffix(s, "_") || strings.Contains(s, "__") {
		return 0, false
	}
	base := 10
	digitsRaw := s
	if len(s) >= 2 && s[0] == '0' {
		switch s[1] {
		case 'x', 'X':
			base = 16
			digitsRaw = s[2:]
		case 'o', 'O':
			base = 8
			digitsRaw = s[2:]
		case 'b', 'B':
			base = 2
			digitsRaw = s[2:]
		}
	}
	if digitsRaw == "" || strings.HasPrefix(digitsRaw, "_") || strings.HasSuffix(digitsRaw, "_") {
		return 0, false
	}
	digits := strings.ReplaceAll(digitsRaw, "_", "")
	uv, err := strconv.ParseUint(digits, base, 63)
	if err != nil {
		return 0, false
	}
	return int64(uv), true
}
