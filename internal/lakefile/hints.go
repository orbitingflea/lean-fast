package lakefile

import (
	"bytes"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

const maxScanDepth = 64

// DynamicCacheExe records a `lean_exe cache` declaration scanned from a dynamic
// `lakefile.lean`.
type DynamicCacheExe struct {
	Root   string
	SrcDir string
}

// DynamicHints holds narrow, zero-subprocess metadata extracted from a dynamic
// `lakefile.lean` when LoadDeclarative returns ErrEvalRequired (or for an
// explicit non-default `.lean` config file).
type DynamicHints struct {
	PkgName     string
	PkgSrcDir   string
	Requires    []string
	LibSrcDirs  []string
	LibNames    []string
	HasCacheExe bool
	CacheExes   []DynamicCacheExe
}

func isCacheTargetName(s string) bool {
	return strings.EqualFold(TrimGuillemets(s), "cache")
}

// ScanDynamicHints scans top-level package, require, lean_lib, and cache
// lean_exe declarations (including `meta if` / `else` branches) from raw
// `lakefile.lean` source without spawning any subprocesses.
func ScanDynamicHints(data []byte) DynamicHints {
	raw := bytes.TrimPrefix(data, []byte{0xEF, 0xBB, 0xBF})
	raw = bytes.ReplaceAll(raw, []byte("\r\n"), []byte("\n"))
	raw = bytes.ReplaceAll(raw, []byte("\r"), []byte("\n"))
	stripped := realignCommentLead(string(raw), leanlex.StripCommentsPreserveLines(raw))

	var h DynamicHints
	seenReq, seenLib, seenDir := map[string]bool{}, map[string]bool{}, map[string]bool{}
	addReq := func(name string) {
		n := strings.TrimSpace(TrimGuillemets(name))
		if n == "" || fsutil.ContainsNUL(n) {
			return
		}
		lk := strings.ToLower(n)
		if !seenReq[lk] {
			seenReq[lk] = true
			h.Requires = append(h.Requires, n)
		}
	}
	addLibName := func(name string) {
		n := strings.TrimSpace(TrimGuillemets(name))
		if n == "" || isCacheTargetName(n) || seenLib[n] {
			return
		}
		seenLib[n] = true
		h.LibNames = append(h.LibNames, n)
	}
	addLibDir := func(rel string) {
		if rel == "" || fsutil.ContainsNUL(rel) || seenDir[rel] {
			return
		}
		seenDir[rel] = true
		h.LibSrcDirs = append(h.LibSrcDirs, rel)
	}

	type metaState uint8
	const (
		metaNone metaState = iota
		metaExpectThen
		metaAfterThen
		metaExpectElse
	)

	var visitBlock func(blk string, depth int, st metaState) metaState
	visitSeq := func(raw string, depth int) {
		sub := metaNone
		for _, b := range splitTopLevelLeanBlocks(dedentBlock(raw)) {
			sub = visitBlock(b, depth, sub)
		}
	}
	visitCmdDo := func(raw string, depth int) {
		t := strings.TrimSpace(raw)
		if t == "" {
			return
		}
		if kw, rest := readWord(t); kw == "do" {
			t = rest
		}
		visitSeq(t, depth)
	}
	var visitMetaIf func(afterIf string, depth int) metaState
	visitElse := func(raw string, depth int) metaState {
		t := strings.TrimSpace(raw)
		if t == "" {
			return metaExpectElse
		}
		if kw, rem := readWord(t); kw == "meta" {
			if k2, afterIf := readWord(rem); k2 == "if" {
				return visitMetaIf(afterIf, depth)
			}
		}
		visitCmdDo(raw, depth)
		return metaNone
	}
	visitMetaIf = func(afterIf string, depth int) metaState {
		if depth > 32 {
			return metaNone
		}
		thenPart, elsePart, hasThen, hasElse := splitMetaIfBranches(afterIf)
		if !hasThen {
			return metaNone
		}
		if hasElse {
			visitCmdDo(thenPart, depth+1)
			return visitElse(elsePart, depth+1)
		}
		if strings.TrimSpace(thenPart) == "" {
			return metaExpectThen
		}
		visitCmdDo(thenPart, depth+1)
		return metaAfterThen
	}
	visitBlock = func(blk string, depth int, st metaState) metaState {
		if depth > 32 {
			return metaNone
		}
		s := stripLeadingAttrs(blk)
		if s == "" {
			return st
		}
		nextState := metaNone
		if st == metaExpectThen {
			nextState = metaAfterThen
		}
		kw, rest := readWord(s)
		switch kw {
		case "meta":
			if k2, afterIf := readWord(rest); k2 == "if" {
				inner := visitMetaIf(afterIf, depth)
				if st == metaExpectThen && inner == metaNone {
					return metaAfterThen
				}
				return inner
			}
		case "do":
			if st == metaExpectThen || st == metaExpectElse {
				visitSeq(rest, depth+1)
				return nextState
			}
		case "else":
			if st == metaAfterThen {
				return visitElse(rest, depth+1)
			}
		case "require":
			if name, ok := readRequirePkgName(rest); ok {
				addReq(name)
			}
		case "package":
			if name, body, ok := splitLakeDecl(rest); ok {
				if h.PkgName == "" {
					h.PkgName = strings.TrimSpace(TrimGuillemets(name))
				}
				if sd, _ := scanBodyFields(body, false); sd != "" && !fsutil.ContainsNUL(sd) {
					h.PkgSrcDir = sd
				}
			}
		case "lean_lib":
			if name, body, ok := splitLakeDecl(rest); ok {
				addLibName(name)
				if sd, _ := scanBodyFields(body, false); sd != "" {
					addLibDir(sd)
				}
			}
		case "lean_exe":
			if name, body, ok := splitLakeDecl(rest); ok && isCacheTargetName(name) {
				h.HasCacheExe = true
				sd, root := scanBodyFields(body, true)
				h.CacheExes = append(h.CacheExes, DynamicCacheExe{Root: root, SrcDir: sd})
			}
		}
		return nextState
	}

	st := metaNone
	for _, blk := range splitTopLevelLeanBlocks(stripped) {
		st = visitBlock(blk, 0, st)
	}
	return h
}

// realignCommentLead trims synthetic leading whitespace that
// StripCommentsPreserveLines emits after stripping a column-0 `/- ... -/`
// block comment directly before a top-level declaration on the same line.
// Literals and `--` line comments are skipped so `/-` inside literals never
// perturbs comment tracking, and indented `where` fields / `do` body statements
// are never dedented.
func realignCommentLead(orig, stripped string) string {
	sl := strings.Split(stripped, "\n")
	realign := make([]bool, len(sl))
	line, atLineStart := 0, true
	for i := 0; i < len(orig) && line < len(sl); {
		if orig[i] == '\n' {
			line++
			atLineStart = true
			i++
			continue
		}
		if atLineStart && strings.HasPrefix(orig[i:], "/-") {
			cur := i
			for {
				var added int
				var closed bool
				cur, added, closed = skipBlockComment(orig, cur)
				line += added
				if !closed {
					i = len(orig)
					break
				}
				spaces := 0
				for cur < len(orig) && (orig[cur] == ' ' || orig[cur] == '\t') {
					if orig[cur] == '\t' {
						spaces += 2
					} else {
						spaces++
					}
					cur++
				}
				if strings.HasPrefix(orig[cur:], "/-") {
					continue
				}
				// Only realign declarations whose comment started at column 0
				// and whose following token on the same line begins a top-level
				// declaration (excluding `where` fields such as `srcDir :=`).
				if cur < len(orig) && orig[cur] != '\n' && !strings.HasPrefix(orig[cur:], "--") {
					tail := orig[cur:]
					if nl := strings.IndexByte(tail, '\n'); nl >= 0 {
						tail = tail[:nl]
					}
					isDecl, isReq := startsTopLevelDecl(tail)
					if line < len(realign) && isDecl && (spaces <= 1 || !isReq) {
						realign[line] = true
					}
				}
				i = cur
				atLineStart = false
				break
			}
			continue
		}
		if next, ok := skipLeanLit(orig, i, 0); ok {
			line += strings.Count(orig[i:next], "\n")
			atLineStart = false
			i = next
			continue
		}
		if strings.HasPrefix(orig[i:], "--") {
			i, _ = skipLeanComment(orig, i)
			continue
		}
		if strings.HasPrefix(orig[i:], "/-") {
			next, added, closed := skipBlockComment(orig, i)
			i = next
			line += added
			atLineStart = false
			if !closed {
				break
			}
			continue
		}
		atLineStart = false
		i++
	}
	for ln, ok := range realign {
		if ok {
			sl[ln] = strings.TrimLeft(sl[ln], " \t")
		}
	}
	return strings.Join(sl, "\n")
}

func startsTopLevelDecl(tail string) (isDecl, isRequire bool) {
	t := strings.TrimLeft(tail, " \t")
	if strings.HasPrefix(t, "@[") {
		return true, false
	}
	kw, rem := readWord(t)
	if kw == "" || strings.HasPrefix(strings.TrimLeft(rem, " \t"), ":=") {
		return false, false
	}
	switch kw {
	case "require":
		return true, true
	case "import", "open", "package", "lean_lib", "lean_exe",
		"extern_lib", "target", "input_file", "input_dir", "script",
		"meta", "else", "def", "abbrev", "attribute", "private", "local",
		"scoped", "section", "namespace", "end", "structure", "inductive",
		"class", "instance", "theorem", "lemma", "variable", "universe",
		"set_option", "syntax", "macro", "elab":
		return true, false
	}
	return false, false
}

func skipBlockComment(s string, i int) (next, lines int, closed bool) {
	depth := 1
	for i += 2; i < len(s) && depth > 0; {
		switch {
		case s[i] == '\n':
			lines++
			i++
		case strings.HasPrefix(s[i:], "/-"):
			depth++
			i += 2
		case strings.HasPrefix(s[i:], "-/"):
			depth--
			i += 2
		default:
			i++
		}
	}
	return i, lines, depth == 0
}

func skipLeanComment(s string, i int) (int, bool) {
	if strings.HasPrefix(s[i:], "--") {
		if nl := strings.IndexByte(s[i:], '\n'); nl >= 0 {
			return i + nl, true
		}
		return len(s), true
	}
	if strings.HasPrefix(s[i:], "/-") {
		next, _, _ := skipBlockComment(s, i)
		return next, true
	}
	return i, false
}

func skipLeanLit(s string, i, nest int) (int, bool) {
	if i >= len(s) {
		return i, false
	}
	if end, ok := leanlex.ScanGuillemetEnd(s, i); ok {
		return end, true
	}
	if _, _, end, ok := leanlex.ScanRawStringEnd(s, i); ok {
		return end, true
	}
	if end, ok := leanlex.ScanCharLiteralEnd(s, i); ok {
		return end, true
	}
	if s[i] == '"' {
		interp := leanlex.IsInterpStringStart(s, i)
		for j := i + 1; j < len(s); {
			if s[j] == '\\' && j+1 < len(s) {
				j += 2
				continue
			}
			if interp && s[j] == '{' {
				j = skipInterpBraces(s, j+1, nest+1)
				continue
			}
			if s[j] == '"' {
				return j + 1, true
			}
			j++
		}
		return len(s), true
	}
	return i, false
}

func skipInterpBraces(s string, i, nest int) int {
	if nest > maxScanDepth {
		return len(s)
	}
	for depth := 1; i < len(s) && depth > 0; {
		if next, ok := skipLeanComment(s, i); ok {
			i = next
			continue
		}
		if next, ok := skipLeanLit(s, i, nest); ok {
			i = next
			continue
		}
		switch s[i] {
		case '{':
			depth++
		case '}':
			depth--
		}
		i++
	}
	return i
}

func stepDelim(b byte, depth int) (int, bool) {
	switch b {
	case '(', '[', '{':
		return depth + 1, true
	case ')', ']', '}':
		if depth > 0 {
			return depth - 1, true
		}
		return 0, true
	}
	return depth, false
}

func splitTopLevelLeanBlocks(s string) []string {
	var blocks []string
	depth, start := 0, 0
	for i := 0; i < len(s); {
		if next, ok := skipLeanLit(s, i, 0); ok {
			i = next
			continue
		}
		if d, ok := stepDelim(s[i], depth); ok {
			depth = d
		} else if s[i] == '\n' && depth == 0 && i+1 < len(s) {
			if c := s[i+1]; c != ' ' && c != '\t' && c != '\n' {
				if blk := strings.TrimSpace(s[start:i]); blk != "" {
					blocks = append(blocks, blk)
				}
				start = i + 1
			}
		}
		i++
	}
	if blk := strings.TrimSpace(s[start:]); blk != "" {
		blocks = append(blocks, blk)
	}
	return blocks
}

func matchWordAt(src string, i int, kw string) bool {
	if !strings.HasPrefix(src[i:], kw) {
		return false
	}
	prevOK := i == 0 || (!isWordChar(src[i-1]) && src[i-1] != '.')
	end := i + len(kw)
	nextOK := end == len(src) || (!isWordChar(src[end]) && src[end] != '\'')
	return prevOK && nextOK
}

func splitMetaIfBranches(s string) (thenPart, elsePart string, hasThen, hasElse bool) {
	findUnnested := func(src, target string) int {
		for i, delim, ifDepth := 0, 0, 0; i < len(src); {
			if next, ok := skipLeanLit(src, i, 0); ok {
				i = next
				continue
			}
			if d, ok := stepDelim(src[i], delim); ok {
				delim = d
			} else if delim == 0 {
				if matchWordAt(src, i, "if") {
					ifDepth++
					i += len("if")
					continue
				}
				if matchWordAt(src, i, target) && ifDepth == 0 {
					return i
				}
				if matchWordAt(src, i, "else") && ifDepth > 0 {
					ifDepth--
					i += len("else")
					continue
				}
			}
			i++
		}
		return -1
	}
	ti := findUnnested(s, "then")
	if ti < 0 {
		return "", "", false, false
	}
	tail := s[ti+len("then"):]
	ei := findUnnested(tail, "else")
	if ei < 0 {
		return tail, "", true, false
	}
	return tail[:ei], tail[ei+len("else"):], true, true
}

func dedentBlock(s string) string {
	lines := strings.Split(s, "\n")
	minInd := -1
	for _, ln := range lines {
		ind := leadingSpaces(ln)
		if ind == len(ln) {
			continue
		}
		if minInd < 0 || ind < minInd {
			minInd = ind
		}
	}
	if minInd <= 0 {
		return strings.TrimSpace(s)
	}
	for i, ln := range lines {
		if len(ln) >= minInd {
			lines[i] = ln[minInd:]
		} else {
			lines[i] = strings.TrimLeft(ln, " \t")
		}
	}
	return strings.TrimSpace(strings.Join(lines, "\n"))
}

func isWordChar(b byte) bool {
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9') || b == '_'
}

func readWord(s string) (word, rest string) {
	s = strings.TrimSpace(s)
	i := 0
	for i < len(s) && isWordChar(s[i]) {
		i++
	}
	return s[:i], s[i:]
}

func readLakeAtom(s string) (val, rest string, ok bool) {
	s = strings.TrimSpace(s)
	if s == "" {
		return "", "", false
	}
	if strings.HasPrefix(s, guilOpen) {
		inner, tail, found := readGuillemet(s)
		return inner, tail, found && inner != ""
	}
	if s[0] == '"' {
		lit, tail, parsed := consumeStringToken(s)
		return lit, tail, parsed && lit != ""
	}
	i := 0
	for i < len(s) {
		r, w := utf8.DecodeRuneInString(s[i:])
		if unicode.IsSpace(r) || strings.ContainsRune(":;,()[]{}/@\"`=", r) {
			break
		}
		i += w
	}
	return s[:i], s[i:], i > 0
}

func readRequirePkgName(rest string) (string, bool) {
	a, rem, ok := readLakeAtom(rest)
	if !ok {
		return "", false
	}
	rem = strings.TrimSpace(rem)
	if after, slashed := strings.CutPrefix(rem, "/"); slashed {
		b, rem2, ok2 := readLakeAtom(after)
		if !ok2 {
			return "", false
		}
		a, rem = b, strings.TrimSpace(rem2)
	}
	if rem != "" && (rem[0] == ':' || rem[0] == '=') {
		return "", false
	}
	a = strings.TrimSpace(TrimGuillemets(a))
	switch a {
	case "", "from", "git", "with":
		return "", false
	}
	return a, true
}

func splitLakeDecl(rest string) (name, body string, ok bool) {
	a, rem, parsed := readLakeAtom(rest)
	if !parsed {
		return "", "", false
	}
	rem = strings.TrimSpace(rem)
	if rem == "" {
		return a, "", true
	}
	if inner, braced := strings.CutPrefix(rem, "{"); braced {
		if j := strings.LastIndexByte(inner, '}'); j >= 0 {
			inner = inner[:j]
		}
		return a, inner, true
	}
	if kw, after := readWord(rem); kw == "where" {
		return a, after, true
	}
	return "", "", false
}

func skipSpaceAndNL(s string, i int) int {
	for i < len(s) && (s[i] == ' ' || s[i] == '\t' || s[i] == '\n') {
		i++
	}
	return i
}

func scanBodyFields(body string, wantRoot bool) (srcDir, root string) {
	depth := 0
	for i := 0; i < len(body); {
		if next, ok := skipLeanLit(body, i, 0); ok {
			i = next
			continue
		}
		if d, ok := stepDelim(body[i], depth); ok {
			depth = d
			i++
			continue
		}
		if depth == 0 {
			matched := ""
			switch {
			case matchWordAt(body, i, "srcDir"):
				matched = "srcDir"
			case wantRoot && matchWordAt(body, i, "root"):
				matched = "root"
			}
			if matched != "" {
				j := skipSpaceAndNL(body, i+len(matched))
				if strings.HasPrefix(body[j:], ":=") {
					j = skipSpaceAndNL(body, j+2)
					if matched == "srcDir" && j < len(body) && body[j] == '"' {
						if v, end, ok := leanlex.ParseLeanStringAt(body, j); ok {
							srcDir = strings.TrimSpace(v)
							i = end
							continue
						}
					} else if matched == "root" && j < len(body) && body[j] == '`' {
						if v, end := readLeanNameLit(body, j+1); v != "" {
							root = v
							i = end
							continue
						}
					}
				}
			}
		}
		i++
	}
	return srcDir, root
}

func readLeanNameLit(s string, i int) (string, int) {
	var b strings.Builder
	for i < len(s) {
		if strings.HasPrefix(s[i:], guilOpen) {
			inner, _, ok := readGuillemet(s[i:])
			if !ok {
				return "", i
			}
			b.WriteString(guilOpen)
			b.WriteString(inner)
			b.WriteString(guilClose)
			i += len(guilOpen) + len(inner) + len(guilClose)
			continue
		}
		r, w := utf8.DecodeRuneInString(s[i:])
		if r == '.' || r == '_' || r == '-' || r == '\'' || unicode.IsLetter(r) || unicode.IsDigit(r) {
			b.WriteRune(r)
			i += w
			continue
		}
		break
	}
	return strings.Trim(b.String(), "."), i
}
