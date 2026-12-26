package lakefile

import (
	"errors"
	"fmt"
	"strings"

	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

// ErrEvalRequired is returned by the declarative `lakefile.lean` parser when a file uses
// non-declarative expressions that require Lean/Lake evaluation.
var ErrEvalRequired = errors.New("lakefile.lean requires Lake evaluation")

func parseDeclarativeLean(projRoot string, data []byte) (Config, error) {
	stripped := leanlex.StripCommentsPreserveLines(normalizeLeanSource(data))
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
	return len(toks) == 1 && (toks[0] == "Lake" || toks[0] == "Lake.DSL")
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

type commonLeanConfigFields struct {
	srcDir               *string
	buildType            *string
	precompileModules    *bool
	requiresModuleSystem *bool
	allowNonModules      *bool
	weakArgOpts          *[]LeanOption
	moreArgOpts          *[]LeanOption
	leanOpts             *[]LeanOption
	dynlibs              *[]string
	plugins              *[]string
}

func applyCommonDeclField(f whereField, errOwner, argOwner string, allowPrecompile bool, dst commonLeanConfigFields) (bool, error) {
	switch f.name {
	case "srcDir":
		s, ok := parseStringLiteral(f.expr)
		if !ok {
			return true, fmt.Errorf("%w: %s.srcDir %q", ErrEvalRequired, errOwner, f.expr)
		}
		*dst.srcDir = s
	case "buildType":
		bt, err := normalizeBuildType(f.expr)
		if err != nil {
			return true, fmt.Errorf("%w: %s.buildType %q (%v)", ErrEvalRequired, errOwner, f.expr, err)
		}
		*dst.buildType = bt
	case "precompileModules":
		if !allowPrecompile {
			return true, fmt.Errorf("%w: %s does not accept precompileModules", ErrEvalRequired, errOwner)
		}
		v, ok := parseBoolLiteral(f.expr)
		if !ok {
			return true, fmt.Errorf("%w: %s.precompileModules %q", ErrEvalRequired, errOwner, f.expr)
		}
		*dst.precompileModules = v
	case "requiresModuleSystem":
		v, ok := parseBoolLiteral(f.expr)
		if !ok {
			return true, fmt.Errorf("%w: %s.requiresModuleSystem %q", ErrEvalRequired, errOwner, f.expr)
		}
		*dst.requiresModuleSystem = v
	case "allowNonModules":
		v, ok := parseBoolLiteral(f.expr)
		if !ok {
			return true, fmt.Errorf("%w: %s.allowNonModules %q", ErrEvalRequired, errOwner, f.expr)
		}
		*dst.allowNonModules = v
	case "weakLeanArgs", "moreLeanArgs":
		arr, ok := parseStringArrayLiteral(f.expr)
		if !ok {
			return true, fmt.Errorf("%w: %s.%s %q", ErrEvalRequired, errOwner, f.name, f.expr)
		}
		res, err := extractLeanArgs(arr, argOwner+"."+f.name)
		if err != nil {
			return true, err
		}
		if f.name == "weakLeanArgs" {
			*dst.weakArgOpts = append(*dst.weakArgOpts, res.Opts...)
		} else {
			*dst.moreArgOpts = append(*dst.moreArgOpts, res.Opts...)
		}
		*dst.dynlibs = append(*dst.dynlibs, res.Dynlibs...)
		*dst.plugins = append(*dst.plugins, res.Plugins...)
	case "leanOptions":
		opts, ok := parseOptionArrayLiteral(f.expr)
		if !ok {
			return true, fmt.Errorf("%w: %s.leanOptions %q", ErrEvalRequired, errOwner, f.expr)
		}
		*dst.leanOpts = append(*dst.leanOpts, opts...)
	case "moreServerArgs", "moreLinkArgs", "weakLinkArgs", "moreLeancArgs", "weakLeancArgs":
		if _, ok := parseStringArrayLiteral(f.expr); !ok {
			return true, fmt.Errorf("%w: %s.%s %q", ErrEvalRequired, errOwner, f.name, f.expr)
		}
	case "supportInterpreter":
		if _, ok := parseBoolLiteral(f.expr); !ok {
			return true, fmt.Errorf("%w: %s.%s %q", ErrEvalRequired, errOwner, f.name, f.expr)
		}
	default:
		return false, nil
	}
	return true, nil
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
	common := commonLeanConfigFields{
		srcDir:               &out.PkgSrcDir,
		buildType:            &out.PkgBuildType,
		precompileModules:    &out.PrecompileModules,
		requiresModuleSystem: &out.RequiresModuleSystem,
		allowNonModules:      &out.AllowNonModules,
		weakArgOpts:          &out.PkgWeakArgOpts,
		moreArgOpts:          &out.PkgMoreArgOpts,
		leanOpts:             &out.PkgLeanOpts,
		dynlibs:              &out.PkgDynlibs,
		plugins:              &out.PkgPlugins,
	}
	for _, f := range fields {
		handled, err := applyCommonDeclField(f, "package", "package", true, common)
		if err != nil {
			return err
		}
		if handled {
			continue
		}
		switch f.name {
		case "version":
			if !isSemverOrStringLiteral(f.expr) {
				return fmt.Errorf("%w: package.version %q", ErrEvalRequired, f.expr)
			}
		case "description", "license", "homepage", "readmeFile", "buildArchive", "releaseRepo", "testDriver", "lintDriver":
			if _, ok := parseStringLiteral(f.expr); !ok {
				return fmt.Errorf("%w: package.%s %q", ErrEvalRequired, f.name, f.expr)
			}
		case "keywords":
			if _, ok := parseStringArrayLiteral(f.expr); !ok {
				return fmt.Errorf("%w: package.%s %q", ErrEvalRequired, f.name, f.expr)
			}
		case "reservoir", "platformIndependent", "preferReleaseBuild":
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
	kind := declKind + "." + name

	if hasWhere && strings.TrimSpace(body) != "" {
		fields, err := parseWhereFields(body, kind)
		if err != nil {
			return LibTargetSpec{}, err
		}
		common := commonLeanConfigFields{
			srcDir:               &spec.SrcDir,
			buildType:            &spec.BuildType,
			precompileModules:    &spec.PrecompileModules,
			requiresModuleSystem: &spec.RequiresModuleSystem,
			allowNonModules:      &spec.AllowNonModules,
			weakArgOpts:          &spec.WeakArgOpts,
			moreArgOpts:          &spec.MoreArgOpts,
			leanOpts:             &spec.LeanOpts,
			dynlibs:              &spec.Dynlibs,
			plugins:              &spec.Plugins,
		}
		for _, f := range fields {
			handled, err := applyCommonDeclField(f, name, kind, !isExe, common)
			if err != nil {
				return LibTargetSpec{}, err
			}
			if handled {
				continue
			}
			switch f.name {
			case "root":
				if !isExe {
					return LibTargetSpec{}, fmt.Errorf("%w: unsupported lean_lib field %q", ErrEvalRequired, f.name)
				}
				sym, ok := parseLeanSymbol(f.expr)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.root %q", ErrEvalRequired, name, f.expr)
				}
				spec.Roots = cleanModList([]string{sym})
				hasExplicitRoots = true
			case "roots":
				if isExe {
					return LibTargetSpec{}, fmt.Errorf("%w: unsupported lean_exe field %q", ErrEvalRequired, f.name)
				}
				arr, ok := parseMappedArray(f.expr, parseLeanSymbol)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.roots %q", ErrEvalRequired, name, f.expr)
				}
				spec.Roots = cleanModList(arr)
				hasExplicitRoots = true
			case "globs":
				if isExe {
					return LibTargetSpec{}, fmt.Errorf("%w: unsupported lean_exe field %q", ErrEvalRequired, f.name)
				}
				globs, ok := parseMappedArray(f.expr, parseGlobLiteral)
				if !ok {
					return LibTargetSpec{}, fmt.Errorf("%w: %s.globs %q", ErrEvalRequired, name, f.expr)
				}
				spec.Globs = cleanModList(globs)
			default:
				return LibTargetSpec{}, fmt.Errorf("%w: unsupported %s field %q", ErrEvalRequired, declKind, f.name)
			}
		}
	}

	if !hasExplicitRoots && rawName != "" {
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
	if strings.HasPrefix(rest, "@") {
		atTail := strings.TrimSpace(rest[1:])
		if after, ok := cutKeyword(atTail, "git"); ok {
			atTail = strings.TrimSpace(after)
		}
		var ok bool
		_, rest, ok = consumeStringToken(atTail)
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
