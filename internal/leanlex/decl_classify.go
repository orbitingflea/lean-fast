package leanlex

import "strings"

func scanAttributeDecls(masked string) (hasMeta, hasInit, hasExtern bool) {
	classifyList := func(openBracket int) int {
		closeIdx := scanBalancedEnd(masked, openBracket, '[', ']')
		if closeIdx < 0 {
			return len(masked)
		}
		for _, entry := range splitTopLevelCommas(masked[openBracket+1 : closeIdx]) {
			head := firstAttrToken(entry)
			if dot := strings.LastIndexByte(head, '.'); dot >= 0 {
				head = head[dot+1:]
			}
			switch head {
			case "init", "builtin_init":
				hasInit = true
			case "extern", "implemented_by":
				hasExtern = true
			case "tactic", "builtin_tactic",
				"command_elab", "builtin_command_elab",
				"term_elab", "builtin_term_elab",
				"macro", "builtin_macro",
				"app_unexpander", "delab", "builtin_delab", "app_delab",
				"simproc", "dsimproc", "builtin_simproc", "builtin_dsimproc",
				"cbv_simproc", "builtin_cbv_simproc",
				"derive_handler", "linter":
				hasMeta = true
			}
		}
		return closeIdx + 1
	}
	for i := 0; i < len(masked); {
		if masked[i] == '@' && i+1 < len(masked) && masked[i+1] == '[' {
			i = classifyList(i + 1)
			continue
		}
		if hasWordAt(masked, i, "attribute") && !prevContinuesIdent(masked, i) {
			p := skipWS(masked, i+len("attribute"))
			if p < len(masked) && masked[p] == '[' {
				i = classifyList(p)
				continue
			}
		}
		i++
	}
	return hasMeta, hasInit, hasExtern
}

func splitTopLevelCommas(s string) []string {
	var parts []string
	start, depth := 0, 0
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
		case ',':
			if depth == 0 {
				parts = append(parts, s[start:i])
				start = i + 1
			}
		}
	}
	return append(parts, s[start:])
}

func firstAttrToken(entry string) string {
	s := strings.TrimSpace(entry)
	for {
		trimmed := false
		for _, mod := range []string{"local", "scoped"} {
			if strings.HasPrefix(s, mod) && (len(s) == len(mod) || isASCIIWS(s[len(mod)])) {
				s = strings.TrimSpace(s[len(mod):])
				trimmed = true
			}
		}
		if !trimmed {
			break
		}
	}
	if s == "" || s[0] == '-' {
		return ""
	}
	return readQualIdent(s, 0)
}

func scanBalancedEnd(s string, openPos int, openCh, closeCh byte) int {
	if openPos >= len(s) || s[openPos] != openCh {
		return -1
	}
	depth := 1
	for i := openPos + 1; i < len(s); {
		if end, ok := ScanGuillemetEnd(s, i); ok {
			i = end
			continue
		}
		if _, _, end, ok := ScanRawStringEnd(s, i); ok {
			i = end
			continue
		}
		if end, ok := ScanCharLiteralEnd(s, i); ok {
			i = end
			continue
		}
		if s[i] == '"' {
			if _, end, ok := ParseLeanStringAt(s, i); ok {
				i = end
				continue
			}
		}
		if s[i] == openCh {
			depth++
		} else if s[i] == closeCh {
			depth--
			if depth == 0 {
				return i
			}
		}
		i++
	}
	return -1
}

var (
	pureInitAllocators = []string{
		"_root_.IO.mkRef", "IO.mkRef",
		"_root_.Std.Mutex.new", "Std.Mutex.new",
		"_root_.IO.Mutex.new", "IO.Mutex.new",
	}
	forbiddenTypeTokens = []string{
		"by", "do", "where", "with", "unsafe", "unsafeIO", "unsafeBaseIO", "unsafeEIO",
		"include_str", "include_bin",
		"run_cmd", "run_meta", "run_io", "run_tac", "native_decide",
	}
	declStarterKeywords = map[string]bool{
		"private": true, "protected": true, "public": true, "local": true, "scoped": true,
		"meta": true, "noncomputable": true, "partial": true, "unsafe": true,
		"def": true, "abbrev": true, "theorem": true, "lemma": true, "opaque": true,
		"axiom": true, "example": true, "inductive": true, "coinductive": true,
		"structure": true, "class": true, "instance": true, "namespace": true,
		"section": true, "end": true, "open": true, "variable": true, "universe": true,
		"initialize": true, "builtin_initialize": true, "macro": true, "macro_rules": true,
		"elab": true, "elab_rules": true, "syntax": true, "declare_syntax_cat": true,
		"notation": true, "infix": true, "infixl": true, "infixr": true,
		"prefix": true, "postfix": true, "set_option": true, "attribute": true,
		"include": true, "omit": true, "export": true, "mutual": true,
		"deriving": true, "recall": true, "recall?": true,
		"with_weak_namespace": true, "end_local_scope": true,
		"assert_not_exists": true, "assert_not_imported": true,
		"deprecated_syntax": true, "deprecated_module": true,
		"init_quot": true, "docs_to_verso": true, "unlock_limits": true,
		"add_decl_doc": true, "register_tactic_tag": true, "tactic_extension": true,
		"recommended_spelling": true, "register_error_explanation": true,
		"binder_predicate": true, "seal": true, "unseal": true,
		"run_cmd": true, "run_meta": true, "run_elab": true, "run_io": true,
		"register_option": true,
		"register_linter": true, "register_simp_attr": true, "register_linter_set": true,
		"register_tactic_extension": true, "register_builtin_attribute": true,
		"register_command_elab": true, "register_term_elab": true,
		"command_elab": true, "term_elab": true, "simproc": true, "dsimproc": true,
		"builtin_simproc": true, "builtin_dsimproc": true, "cbv_simproc": true,
		"builtin_cbv_simproc": true, "simproc_decl": true, "dsimproc_decl": true,
		"builtin_simproc_decl": true, "builtin_dsimproc_decl": true,
		"cbv_simproc_decl": true, "builtin_cbv_simproc_decl": true,
		"grind_pattern": true, "init_grind_norm": true,
		"grind_propagator": true, "builtin_grind_propagator": true, "grind_annotated": true,
		"set_library_suggestions": true, "norm_cast_add_elim": true,
		"test_extern": true, "reprove": true,
		"unexpander": true, "app_unexpander": true,
		"delab": true, "builtin_delab": true, "app_delab": true,
	}
)

func classifyInitializers(masked string, shadowed bool) (hasPure, hasImpure, hasOpaque bool) {
	for _, kw := range []string{"initialize", "builtin_initialize"} {
		forEachKeywordPos(masked, kw, func(start, end int) bool {
			if shadowed {
				hasImpure, hasOpaque = true, true
				return false
			}
			if parenDepthAt(masked, start) > 0 {
				hasImpure, hasOpaque = true, true
				return false
			}
			pure, opaque := classifySingleInit(masked, start, end)
			if pure {
				hasPure = true
			} else {
				hasImpure = true
			}
			if opaque {
				hasOpaque = true
			}
			return true
		})
	}
	return hasPure, hasImpure, hasOpaque
}

func parenDepthAt(masked string, target int) int {
	d := 0
	for i := 0; i < target; {
		if end, ok := ScanGuillemetEnd(masked, i); ok {
			i = end
			continue
		}
		if end, ok := ScanCharLiteralEnd(masked, i); ok {
			i = end
			continue
		}
		if masked[i] == '(' || masked[i] == '[' || masked[i] == '{' {
			d++
		} else if (masked[i] == ')' || masked[i] == ']' || masked[i] == '}') && d > 0 {
			d--
		}
		i++
	}
	return d
}

func shadowsPureInitAllocator(masked string) bool {
	if containsKeyword(masked, "renaming") {
		return true
	}
	shadowed := false
	for _, nsKw := range []string{"namespace", "structure", "inductive", "class"} {
		forEachKeywordPos(masked, nsKw, func(_, end int) bool {
			name := readUnwrappedIdent(masked, skipWS(masked, end))
			last := name
			if dot := strings.LastIndexByte(name, '.'); dot >= 0 {
				last = name[dot+1:]
			}
			if last == "IO" || last == "Std" || last == "Mutex" {
				shadowed = true
				return false
			}
			return true
		})
		if shadowed {
			return true
		}
	}
	for _, declKw := range []string{"def", "abbrev", "opaque", "axiom", "constant"} {
		forEachKeywordPos(masked, declKw, func(_, end int) bool {
			name := readUnwrappedIdent(masked, skipWS(masked, end))
			if name == "mkRef" || name == "Mutex.new" ||
				strings.HasSuffix(name, ".mkRef") || strings.HasSuffix(name, ".Mutex.new") {
				shadowed = true
				return false
			}
			return true
		})
		if shadowed {
			return true
		}
	}
	forEachKeywordPos(masked, "export", func(start, end int) bool {
		p := skipWS(masked, end)
		clause := masked[p:scanDeclBlockEnd(masked, p, lineIndentOf(masked, start))]
		if lp := strings.IndexByte(clause, '('); lp >= 0 {
			if rp := scanBalancedEnd(clause, lp, '(', ')'); rp > lp {
				body := clause[lp+1 : rp]
				for _, name := range []string{"IO", "Std", "Mutex", "mkRef", "new"} {
					if containsKeyword(body, name) || strings.Contains(body, "«"+name+"»") {
						shadowed = true
						return false
					}
				}
			}
		}
		return true
	})
	return shadowed
}

func classifySingleInit(masked string, kwStart, kwEnd int) (pure, opaque bool) {
	if !hasSafeDeclLinePrefix(masked, kwStart) {
		return false, true
	}
	indent := lineIndentOf(masked, kwStart)
	p := skipWS(masked, kwEnd)
	if p >= len(masked) {
		return false, true
	}
	if isDeterministicLinterOrNoopInit(masked, p, indent) {
		return false, false
	}
	nameEnd := readBareIdentEnd(masked, p)
	if nameEnd == p || (nameEnd < len(masked) && masked[nameEnd] == '.') {
		return false, true
	}
	afterName := skipWS(masked, nameEnd)
	if arrowEnd, ok := consumeArrow(masked, afterName); ok {
		if isPureInitRHS(masked, arrowEnd, indent) {
			return true, false
		}
		return false, true
	}
	if afterName < len(masked) && masked[afterName] == ':' && (afterName+1 >= len(masked) || masked[afterName+1] != '=') {
		arrowEnd, ok := scanPureTypeUntilArrow(masked, afterName+1, indent)
		if ok && isPureInitRHS(masked, arrowEnd, indent) {
			return true, false
		}
	}
	return false, true
}

func isDeterministicLinterOrNoopInit(masked string, p, indent int) bool {
	if strings.HasPrefix(masked[p:], "pure") && (p+4 < len(masked) && isASCIIWS(masked[p+4])) {
		q := skipWS(masked, p+4)
		if strings.HasPrefix(masked[q:], "()") {
			return isCleanDeclEnd(masked, q+2, indent)
		}
	}
	fn := readQualIdent(masked, p)
	switch fn {
	case "addLinter", "Lean.Elab.Command.addLinter", "Elab.Command.addLinter", "Command.addLinter":
		q := skipWS(masked, p+len(fn))
		if arg := readQualIdent(masked, q); arg != "" {
			return isCleanDeclEnd(masked, q+len(arg), indent)
		}
	}
	return false
}

func scanDeclBlockEnd(masked string, start, declIndent int) int {
	for i := start; i < len(masked); i++ {
		if masked[i] != '\n' {
			continue
		}
		j := i + 1
		for j < len(masked) && (masked[j] == ' ' || masked[j] == '\t' || masked[j] == '\r') {
			j++
		}
		if j < len(masked) && masked[j] != '\n' && lineIndentOf(masked, j) <= declIndent {
			return i
		}
	}
	return len(masked)
}

func scanPureTypeUntilArrow(masked string, pos, declIndent int) (int, bool) {
	depth := 0
	for i := pos; i < len(masked); {
		b := masked[i]
		if b == '\n' {
			j := i + 1
			for j < len(masked) && (masked[j] == ' ' || masked[j] == '\t' || masked[j] == '\r') {
				j++
			}
			if j >= len(masked) || (depth == 0 && masked[j] != '\n' && lineIndentOf(masked, j) <= declIndent) {
				return 0, false
			}
			i = j
			continue
		}
		if end, ok := consumeArrow(masked, i); ok {
			return end, depth == 0
		}
		switch b {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth == 0 {
				return 0, false
			}
			depth--
		case ';':
			return 0, false
		case ':':
			if i+1 < len(masked) && masked[i+1] == '=' {
				return 0, false
			}
		case '=':
			if i+1 < len(masked) && masked[i+1] == '>' {
				return 0, false
			}
		default:
			if b == '#' {
				if tokEnd := scanHashCmdEnd(masked, i); tokEnd > i {
					if isEvalHashCmd(masked[i:tokEnd]) {
						return 0, false
					}
					i = tokEnd
					continue
				}
			} else if nextContinuesIdent(masked, i) {
				tokEnd := identEnd(masked, i, true)
				tok := masked[i:tokEnd]
				for _, bad := range forbiddenTypeTokens {
					if tok == bad {
						return 0, false
					}
				}
				i = tokEnd
				continue
			}
		}
		i++
	}
	return 0, false
}

func isPureInitRHS(masked string, pos, declIndent int) bool {
	p := skipWS(masked, pos)
	allocLen := 0
	for _, alloc := range pureInitAllocators {
		if strings.HasPrefix(masked[p:], alloc) && p+len(alloc) < len(masked) {
			next := masked[p+len(alloc)]
			if isASCIIWS(next) || next == '(' {
				allocLen = len(alloc)
				break
			}
		}
	}
	if allocLen == 0 {
		return false
	}
	argEnd, ok := parsePureInitArg(masked, skipWS(masked, p+allocLen), 0)
	return ok && isCleanDeclEnd(masked, argEnd, declIndent)
}

func parsePureInitArg(masked string, p, depth int) (int, bool) {
	if p >= len(masked) || depth > 4 {
		return 0, false
	}
	for _, lit := range []string{"none", "true", "false"} {
		if hasWordAt(masked, p, lit) {
			return p + len(lit), true
		}
	}
	for _, empty := range []string{"()", "[]", "#[]", "{}", "∅"} {
		if strings.HasPrefix(masked[p:], empty) {
			return p + len(empty), true
		}
	}
	if masked[p] == '"' {
		if _, end, ok := ParseLeanStringAt(masked, p); ok {
			return end, true
		}
		return 0, false
	}
	if end, ok := ScanCharLiteralEnd(masked, p); ok {
		return end, true
	}
	if masked[p] >= '0' && masked[p] <= '9' {
		end := p
		for end < len(masked) && masked[end] >= '0' && masked[end] <= '9' {
			end++
		}
		if nextContinuesIdent(masked, end) {
			return 0, false
		}
		return end, true
	}
	if masked[p] == '(' {
		closePos := scanBalancedEnd(masked, p, '(', ')')
		if closePos < 0 {
			return 0, false
		}
		inner := skipWS(masked, p+1)
		if inner == closePos {
			return closePos + 1, true
		}
		valEnd, ok := parsePureInitArg(masked, inner, depth+1)
		if !ok && hasWordAt(masked, inner, "some") {
			valEnd, ok = parsePureInitArg(masked, skipWS(masked, inner+4), depth+1)
		}
		if !ok || valEnd > closePos {
			return 0, false
		}
		rest := skipWS(masked, valEnd)
		if rest == closePos {
			return closePos + 1, true
		}
		if masked[rest] == ':' && (rest+1 >= closePos || masked[rest+1] != '=') {
			span := masked[rest+1 : closePos]
			if isPureTypeSpan(span) {
				return closePos + 1, true
			}
		}
	}
	return 0, false
}

func isPureTypeSpan(span string) bool {
	if strings.Contains(span, "←") || strings.Contains(span, "<-") ||
		strings.Contains(span, ":=") || strings.Contains(span, "=>") || strings.Contains(span, ";") {
		return false
	}
	if containsEvalHashCmd(span) {
		return false
	}
	for _, bad := range forbiddenTypeTokens {
		if containsKeyword(span, bad) {
			return false
		}
	}
	return true
}

func allMacrosArePureQuotations(masked string) bool {
	allPure := true
	forEachKeywordPos(masked, "macro", func(start, end int) bool {
		if !isSinglePureMacro(masked, start, end) {
			allPure = false
			return false
		}
		return true
	})
	return allPure
}

func isSinglePureMacro(masked string, kwStart, kwEnd int) bool {
	if !hasSafeDeclLinePrefix(masked, kwStart) {
		return false
	}
	indent := lineIndentOf(masked, kwStart)
	depth := 0
	arrowEnd := -1
	for i := kwEnd; i < len(masked); i++ {
		if masked[i] == '"' {
			if _, e, ok := ParseLeanStringAt(masked, i); ok {
				i = e - 1
				continue
			}
			return false
		}
		if masked[i] == '\n' && depth == 0 {
			j := i + 1
			for j < len(masked) && (masked[j] == ' ' || masked[j] == '\t' || masked[j] == '\r') {
				j++
			}
			if j >= len(masked) || (masked[j] != '\n' && lineIndentOf(masked, j) <= indent) {
				return false
			}
		}
		switch masked[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth == 0 {
				return false
			}
			depth--
		case '=':
			if depth == 0 && i+1 < len(masked) && masked[i+1] == '>' {
				arrowEnd = i + 2
			}
		}
		if arrowEnd >= 0 {
			break
		}
	}
	if arrowEnd < 0 {
		return false
	}
	p := skipWS(masked, arrowEnd)
	if p+1 >= len(masked) || masked[p] != '`' || masked[p+1] != '(' {
		return false
	}
	closePos := scanBalancedEnd(masked, p+1, '(', ')')
	if closePos < 0 {
		return false
	}
	body := masked[p+1 : closePos+1]
	// Reject arbitrary `$(...)` antiquotations and nested command initializers/attributes inside quotations.
	if strings.Contains(body, "$(") || containsKeyword(body, "initialize") ||
		containsKeyword(body, "builtin_initialize") || containsKeyword(body, "attribute") {
		return false
	}
	return isCleanDeclEnd(masked, closePos+1, indent)
}

func hasSafeDeclLinePrefix(masked string, kwStart int) bool {
	ls := kwStart
	for ls > 0 && masked[ls-1] != '\n' {
		ls--
	}
	prefix := strings.TrimSpace(masked[ls:kwStart])
	if prefix == "" {
		return true
	}
	if idx := strings.LastIndex(prefix, " in"); idx >= 0 {
		after := idx + 3
		if after == len(prefix) || prefix[after] == ' ' || prefix[after] == '\t' {
			before := strings.TrimSpace(prefix[:idx])
			if (strings.HasPrefix(before, "open ") || strings.HasPrefix(before, "set_option ")) &&
				strings.Count(before, "(") == strings.Count(before, ")") &&
				strings.Count(before, "[") == strings.Count(before, "]") &&
				strings.Count(before, "{") == strings.Count(before, "}") {
				prefix = strings.TrimSpace(prefix[after:])
			}
		}
	}
	for _, field := range strings.Fields(prefix) {
		switch field {
		case "private", "protected", "public", "local", "scoped", "meta", "noncomputable", "partial":
		default:
			return false
		}
	}
	return true
}

func isCleanDeclEnd(masked string, pos, declIndent int) bool {
	i := pos
	for i < len(masked) && masked[i] != '\n' {
		if masked[i] != ' ' && masked[i] != '\t' && masked[i] != '\r' {
			return false
		}
		i++
	}
	i = skipWS(masked, i)
	if i >= len(masked) {
		return true
	}
	if lineIndentOf(masked, i) > declIndent {
		return false
	}
	if masked[i] == '@' || masked[i] == '#' {
		return true
	}
	return declStarterKeywords[readBareIdent(masked, i)]
}

func lineIndentOf(s string, pos int) int {
	ls := pos
	for ls > 0 && s[ls-1] != '\n' {
		ls--
	}
	n := 0
	for ls+n < len(s) && (s[ls+n] == ' ' || s[ls+n] == '\t') {
		n++
	}
	return n
}

func isASCIIWS(b byte) bool { return b == ' ' || b == '\t' || b == '\r' || b == '\n' }

func skipWS(s string, p int) int {
	for p < len(s) && isASCIIWS(s[p]) {
		p++
	}
	return p
}

func consumeArrow(s string, p int) (int, bool) {
	if strings.HasPrefix(s[p:], "←") {
		return p + len("←"), true
	}
	if strings.HasPrefix(s[p:], "<-") {
		return p + 2, true
	}
	return p, false
}
