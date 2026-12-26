package leanlex

import (
	"sort"
	"strings"
)

// SourceAnalysis summarizes statically detectable side-effect, environment, asset, axiom, and
// linter traits of a Lean source file using one comment/string-aware pass.
type SourceAnalysis struct {
	LiteralGetEnvKeys    []string
	LiteralIncludePaths  []string
	DynamicIOGetEnv      bool
	NonLiteralInclude    bool
	HasRelativeIO        bool
	HasEvalOrRunCmd      bool
	HasPureInit          bool
	HasImpureInit        bool
	HasOpaqueInit        bool
	HasNativeDecide      bool
	HasUnsafeOrExtern    bool
	ShadowsInitAlloc     bool
	DefinesMetaprogram   bool
	DefinesIOMetaprogram bool
	InspectsAxioms       bool
	PrintsProofs         bool
	MentionsMinImports   bool
}

// HasUnkeyedAmbientIO reports whether the source references ambient filesystem, process, clock,
// RNG, dynamic IO.getEnv, or non-literal include I/O not already tracked in CAS keys.
func (a SourceAnalysis) HasUnkeyedAmbientIO() bool {
	return a.DynamicIOGetEnv || a.NonLiteralInclude || a.HasRelativeIO
}

// HasAmbientSource reports whether this module exposes unkeyed ambient I/O or FFI/unsafe hooks
// that can produce non-deterministic side effects if executed at compile or module-init time.
func (a SourceAnalysis) HasAmbientSource() bool {
	return a.HasUnkeyedAmbientIO() || a.HasUnsafeOrExtern
}

// ExecutesAmbientIO reports whether elaborating this module in isolation can execute unkeyed
// ambient I/O at elaboration or module-init time, as opposed to only compiling runtime `def` bodies.
func (a SourceAnalysis) ExecutesAmbientIO() bool {
	if a.NonLiteralInclude || a.HasOpaqueInit {
		return true
	}
	execSite := a.HasEvalOrRunCmd || a.HasImpureInit || a.DefinesIOMetaprogram || a.HasNativeDecide
	return execSite && a.HasAmbientSource()
}

// NeedsDirectNoCache reports whether this module must bypass CAS and ProofCache on its own before
// considering transitive imports.
func (a SourceAnalysis) NeedsDirectNoCache() bool {
	if a.PrintsProofs || a.HasEvalOrRunCmd || a.ExecutesAmbientIO() {
		return true
	}
	hasTracked := len(a.LiteralGetEnvKeys) > 0 || len(a.LiteralIncludePaths) > 0
	return (a.HasImpureInit || a.DefinesIOMetaprogram) && hasTracked
}

var ambientIOTokens = []string{
	"FS.Handle.mk", "FS.Handle.lock", "FS.Handle.tryLock", "FS.Handle.unlock",
	"FS.Handle.read", "FS.Handle.readToEnd", "FS.Handle.readBinToEnd", "FS.Handle.readBinToEndInto",
	"FS.Handle.getLine", "FS.Handle.lines", "FS.Handle.write", "FS.Handle.truncate", "FS.Handle.isTty",
	"FS.readFile", "FS.lines", "FS.readBinFile", "FS.writeFile", "FS.writeBinFile",
	"FS.createDir", "FS.createDirAll", "FS.removeFile", "FS.removeDir", "FS.removeDirAll",
	"FS.rename", "FS.realPath", "FS.dirExists", "FS.fileExists", "FS.pathExists",
	"FS.isDir", "FS.walkDir", "FS.readDir", "FS.withFile",
	"FS.createTempFile", "FS.withTempFile", "FS.createTempDir", "FS.withTempDir", "FS.hardLink",
	"Process.run", "Process.output", "Process.spawn", "Process.exit", "Process.forceExit",
	"Process.getCurrentDir", "Process.setCurrentDir", "Process.getPID",
	"IO.currentDir", "realPathNormalized", "IO.appPath", "IO.appDir", "IO.realPath",
	"IO.setEnv", "IO.setAccessRights", "IO.getStdin", "IO.getTID",
	"IO.rand", "IO.getRandomBytes", "IO.monoMsNow", "IO.monoNanosNow",
	"IO.Prim.getEnv", "IO.Prim.Handle.mk", "IO.Prim.readDir", "IO.Prim.realPath",
	"IO.Prim.getRandomBytes", "IO.Prim.monoMsNow", "IO.Prim.monoNanosNow", "IO.Prim.setAccessRights",
	"IO.Prim.currentDir", "IO.Prim.appPath", "IO.Prim.removeFile", "IO.Prim.removeDir",
	"IO.Prim.createDir", "IO.Prim.rename", "IO.Prim.hardLink", "IO.Prim.createTempFile",
	"IO.Prim.createTempDir", "IO.Prim.metadata", "IO.Prim.symlinkMetadata",
	"Timestamp.now", "PlainDateTime.now", "PlainDate.now", "ZonedDateTime.now", "DateTime.now",
	"System.FilePath.readDir", "System.FilePath.walkDir", "System.FilePath.pathExists",
	"System.FilePath.isDir", "System.FilePath.metadata", "System.FilePath.symlinkMetadata",
	"FilePath.readDir", "FilePath.walkDir", "FilePath.pathExists", "FilePath.isDir", "FilePath.metadata",
	"FilePath.symlinkMetadata",
	".pathExists", ".readDir", ".walkDir", ".isDir", ".metadata", ".symlinkMetadata",
	"unsafeIO", "unsafeBaseIO", "unsafeEIO",
}

var evalExecKeywords = []string{"#eval", "#guard", "run_cmd", "run_meta", "run_io", "run_tac"}

var ioMetaprogramKeywords = []string{
	"macro_rules", "elab", "elab_rules",
	"register_linter", "register_tactic_extension", "register_builtin_attribute",
	"register_command_elab", "register_term_elab",
	"command_elab", "term_elab",
	"simproc", "dsimproc", "builtin_simproc", "builtin_dsimproc",
	"cbv_simproc", "builtin_cbv_simproc",
	"unexpander", "app_unexpander", "delab", "builtin_delab", "app_delab",
}

var declMetaprogramKeywords = []string{
	"syntax", "declare_syntax_cat", "register_option", "register_simp_attr",
}

var metaprogramTypeTokens = []string{
	"CommandElab", "TermElab", "TacticM", "MacroM", "Elab.Macro", "Simproc", "DSimproc",
}

var axiomInspectorTokens = []string{
	"collectAxioms", "CollectAxioms", "ExportedAxiomsState",
	"exportedAxiomsExt", "elabPrintAxioms", "printAxiomsOf",
}

var minImportsTokens = []string{"minImports", "min_imports", "import_bumps", "linter.all"}

var (
	openedIOFSBareTokens = []string{
		"Handle.mk", "Handle.lock", "Handle.tryLock", "Handle.unlock",
		"Handle.read", "Handle.readToEnd", "Handle.readBinToEnd", "Handle.readBinToEndInto",
		"Handle.getLine", "Handle.lines", "Handle.write", "Handle.truncate", "Handle.isTty",
		"readFile", "lines", "readBinFile", "writeFile", "writeBinFile",
		"createDir", "createDirAll", "removeFile", "removeDir", "removeDirAll",
		"rename", "realPath", "dirExists", "fileExists", "pathExists",
		"isDir", "walkDir", "readDir", "withFile",
		"createTempFile", "withTempFile", "createTempDir", "withTempDir", "hardLink",
	}
	openedIOFSHandleBareTokens = []string{
		"mk", "lock", "tryLock", "unlock",
		"readToEnd", "readBinToEnd", "readBinToEndInto", "truncate", "isTty",
	}
	openedIOPrimBareTokens = []string{
		"getEnv", "Handle.mk", "readDir", "realPath", "getRandomBytes", "monoMsNow",
		"monoNanosNow", "setAccessRights", "currentDir", "appPath", "removeFile",
		"removeDir", "createDir", "rename", "hardLink", "createTempFile",
		"createTempDir", "metadata", "symlinkMetadata",
	}
	openedIOProcessBareTokens = []string{"run", "output", "spawn", "exit", "forceExit", "getCurrentDir", "setCurrentDir", "getPID"}
	openedFilePathBareTokens  = []string{"readDir", "walkDir", "pathExists", "isDir", "metadata", "symlinkMetadata"}
	openedIOBareTokens        = []string{
		"currentDir", "appPath", "appDir", "realPath", "setEnv", "setAccessRights",
		"getStdin", "getTID", "rand", "getRandomBytes", "monoMsNow", "monoNanosNow",
		"Prim.getEnv", "Prim.Handle.mk", "Prim.readDir", "Prim.realPath",
		"Prim.getRandomBytes", "Prim.monoMsNow", "Prim.monoNanosNow", "Prim.setAccessRights",
		"Prim.currentDir", "Prim.appPath", "Prim.removeFile", "Prim.removeDir",
		"Prim.createDir", "Prim.rename", "Prim.hardLink", "Prim.createTempFile",
		"Prim.createTempDir", "Prim.metadata", "Prim.symlinkMetadata",
	}
)

// AnalyzeSource inspects Lean source code after stripping comments and masking string literals,
// eliminating drift between planner, CLI env capture, CAS tainting, and worker replay gates.
func AnalyzeSource(src []byte) SourceAnalysis {
	if len(src) == 0 {
		return SourceAnalysis{}
	}
	noComments := StripCommentsPreserveLines(src)
	masked := maskStrings(noComments)

	var out SourceAnalysis
	out.LiteralGetEnvKeys = extractLiteralCallsFromStripped(masked, noComments, []string{"IO.getEnv", "getEnv"})
	out.LiteralIncludePaths = extractLiteralCallsFromStripped(masked, noComments, []string{"include_str", "include_bin"})
	out.DynamicIOGetEnv = hasNonLiteralCallArg(masked, noComments, "IO.getEnv") ||
		(hasOpenNamespace(masked, "IO") && hasNonLiteralCallArg(masked, noComments, "getEnv"))
	out.NonLiteralInclude = hasNonLiteralCallArg(masked, noComments, "include_str") ||
		hasNonLiteralCallArg(masked, noComments, "include_bin")

	for _, tok := range ambientIOTokens {
		if containsQualifiedOrWordToken(masked, tok) {
			out.HasRelativeIO = true
			break
		}
	}
	if !out.HasRelativeIO && (hasOpenedAmbientNamespaceCall(masked) || out.DynamicIOGetEnv || out.NonLiteralInclude) {
		out.HasRelativeIO = true
	}

	for _, kw := range evalExecKeywords {
		if containsKeyword(masked, kw) {
			out.HasEvalOrRunCmd = true
			break
		}
	}
	out.HasNativeDecide = containsKeyword(masked, "native_decide")
	out.HasUnsafeOrExtern = containsKeyword(masked, "unsafe")
	out.ShadowsInitAlloc = shadowsPureInitAllocator(masked)

	attrMeta, attrInit, attrExtern := scanAttributeDecls(masked)
	if attrExtern {
		out.HasUnsafeOrExtern = true
	}
	if attrInit {
		out.HasImpureInit, out.HasOpaqueInit = true, true
		out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
	}
	if attrMeta {
		out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
	}

	pureInit, impureInit, opaqueInit := classifyInitializers(masked, out.ShadowsInitAlloc)
	out.HasPureInit = pureInit
	if impureInit {
		out.HasImpureInit = true
		out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
	}
	if opaqueInit {
		out.HasOpaqueInit = true
	}

	for _, kw := range ioMetaprogramKeywords {
		if containsKeyword(masked, kw) {
			out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
			break
		}
	}
	if !out.DefinesIOMetaprogram && containsAnyToken(masked, metaprogramTypeTokens) {
		out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
	}
	for _, kw := range declMetaprogramKeywords {
		if containsKeyword(masked, kw) {
			out.DefinesMetaprogram = true
			break
		}
	}
	if containsKeyword(masked, "macro") {
		out.DefinesMetaprogram = true
		if !out.DefinesIOMetaprogram {
			// Pure `macro ... => \`(...)` tactics run in pure `MacroM` and cannot lift `IO`.
			hasTracked := len(out.LiteralGetEnvKeys) > 0 || len(out.LiteralIncludePaths) > 0
			if out.HasEvalOrRunCmd || out.HasNativeDecide || out.HasImpureInit ||
				out.HasAmbientSource() || hasTracked || !allMacrosArePureQuotations(masked) {
				out.DefinesIOMetaprogram = true
			}
		}
	}

	out.InspectsAxioms = containsAnyToken(masked, axiomInspectorTokens)
	forEachKeywordPos(masked, "#print", func(_, end int) bool {
		out.InspectsAxioms = true
		out.PrintsProofs = !hasWordAt(masked, skipWS(masked, end), "axioms")
		return !out.PrintsProofs
	})
	for _, tok := range minImportsTokens {
		if strings.Contains(masked, tok) {
			out.MentionsMinImports = true
			break
		}
	}
	return out
}

// maskStrings preserves exact byte offsets into noComments so literal extraction can index both.
func maskStrings(noComments string) string {
	var b strings.Builder
	b.Grow(len(noComments))
	maskStringsRange(noComments, 0, len(noComments), false, &b)
	return b.String()
}

func writeMaskedSpan(s string, start, end int, b *strings.Builder) {
	for j := start; j < end; j++ {
		if s[j] == '\n' {
			b.WriteByte('\n')
		} else {
			b.WriteByte(' ')
		}
	}
}

func maskStringsRange(s string, i, limit int, stopAtRBrace bool, b *strings.Builder) int {
	braceDepth := 0
	for i < limit {
		if stopAtRBrace && s[i] == '}' && braceDepth == 0 {
			return i
		}
		if end, ok := ScanGuillemetEnd(s, i); ok {
			b.WriteString(s[i:end])
			i = end
			continue
		}
		if openQ, closeQ, end, ok := ScanRawStringEnd(s, i); ok {
			b.WriteString(s[i : openQ+1])
			writeMaskedSpan(s, openQ+1, closeQ, b)
			if closeQ < end {
				b.WriteString(s[closeQ:end])
			}
			i = end
			continue
		}
		if end, ok := ScanCharLiteralEnd(s, i); ok {
			b.WriteString(s[i:end])
			i = end
			continue
		}
		if s[i] == '"' {
			if IsInterpStringStart(s, i) {
				b.WriteByte('"')
				i++
				for i < limit {
					if s[i] == '\\' && i+1 < limit {
						writeMaskedSpan(s, i, i+2, b)
						i += 2
						continue
					}
					if s[i] == '{' {
						b.WriteByte('{')
						i = maskStringsRange(s, i+1, limit, true, b)
						if i < limit && s[i] == '}' {
							b.WriteByte('}')
							i++
						}
						continue
					}
					if s[i] == '"' {
						b.WriteByte('"')
						i++
						break
					}
					writeMaskedSpan(s, i, i+1, b)
					i++
				}
				continue
			}
			if _, end, ok := ParseLeanStringAt(s, i); ok && end >= i+2 {
				b.WriteByte('"')
				writeMaskedSpan(s, i+1, end-1, b)
				b.WriteByte('"')
				i = end
				continue
			}
		}
		if stopAtRBrace {
			if s[i] == '{' {
				braceDepth++
			} else if s[i] == '}' {
				braceDepth--
			}
		}
		b.WriteByte(s[i])
		i++
	}
	return i
}

func scanLiteralCallArg(noComments string, pos int) (string, bool) {
	pos = skipWS(noComments, pos)
	openParens := 0
	for pos < len(noComments) && noComments[pos] == '(' {
		openParens++
		pos = skipWS(noComments, pos+1)
	}
	if pos >= len(noComments) || noComments[pos] != '"' {
		return "", false
	}
	val, end, ok := ParseLeanStringAt(noComments, pos)
	if !ok {
		return "", false
	}
	// If wrapped in parens (e.g. `IO.getEnv ("SECRET_" ++ suffix)`), closing `)` must follow immediately.
	p := end
	for k := 0; k < openParens; k++ {
		p = skipWS(noComments, p)
		if p >= len(noComments) || noComments[p] != ')' {
			return "", false
		}
		p++
	}
	return val, true
}

func extractLiteralCallsFromStripped(masked, noComments string, markers []string) []string {
	var out []string
	seen := make(map[string]bool)
	for _, marker := range markers {
		forEachCallPos(masked, marker, func(pos int) bool {
			if val, ok := scanLiteralCallArg(noComments, pos); ok && val != "" && !seen[val] {
				seen[val] = true
				out = append(out, val)
			}
			return true
		})
	}
	sort.Strings(out)
	return out
}

func hasNonLiteralCallArg(masked, noComments, marker string) bool {
	found := false
	forEachCallPos(masked, marker, func(pos int) bool {
		if _, ok := scanLiteralCallArg(noComments, pos); !ok {
			found = true
			return false
		}
		return true
	})
	return found
}

func forEachCallPos(masked, marker string, fn func(afterMarker int) bool) {
	off := 0
	for {
		idx := strings.Index(masked[off:], marker)
		if idx < 0 {
			return
		}
		start := off + idx
		pos := start + len(marker)
		off = pos
		prevOK := start == 0 || !isIdentContinueByte(masked[start-1]) || masked[start-1] == '.'
		nextOK := pos >= len(masked) || !isIdentContinueByte(masked[pos])
		if prevOK && nextOK && !fn(pos) {
			return
		}
	}
}

func containsAnyToken(masked string, tokens []string) bool {
	for _, tok := range tokens {
		if containsQualifiedOrWordToken(masked, tok) {
			return true
		}
	}
	return false
}

func containsQualifiedOrWordToken(masked, token string) bool {
	off := 0
	for {
		idx := strings.Index(masked[off:], token)
		if idx < 0 {
			return false
		}
		start := off + idx
		end := start + len(token)
		off = end
		prevOK := start == 0 || !isIdentContinueByte(masked[start-1]) || masked[start-1] == '.' || strings.HasPrefix(token, ".")
		nextOK := end >= len(masked) || !isIdentContinueByte(masked[end]) || masked[end] == '.' || strings.HasSuffix(token, ".")
		if prevOK && nextOK {
			return true
		}
	}
}

func forEachKeywordPos(masked, kw string, fn func(start, end int) bool) {
	off := 0
	for {
		idx := strings.Index(masked[off:], kw)
		if idx < 0 {
			return
		}
		start := off + idx
		end := start + len(kw)
		off = end
		prevOK := start == 0 || !isIdentContinueByte(masked[start-1])
		nextOK := end >= len(masked) || !isIdentContinueByte(masked[end])
		if prevOK && nextOK && !fn(start, end) {
			return
		}
	}
}

func containsKeyword(masked, kw string) bool {
	found := false
	forEachKeywordPos(masked, kw, func(_, _ int) bool {
		found = true
		return false
	})
	return found
}

func containsAnyKeyword(masked string, tokens []string) bool {
	for _, tok := range tokens {
		if containsKeyword(masked, tok) {
			return true
		}
	}
	return false
}

func hasOpenedAmbientNamespaceCall(masked string) bool {
	openedIO := hasOpenNamespace(masked, "IO")
	openedSys := hasOpenNamespace(masked, "System")
	openedFS := hasOpenNamespace(masked, "IO.FS") || (openedIO && hasOpenNamespace(masked, "FS"))
	openedFSHandle := hasOpenNamespace(masked, "IO.FS.Handle") ||
		(openedIO && hasOpenNamespace(masked, "FS.Handle")) ||
		(openedFS && hasOpenNamespace(masked, "Handle"))
	openedPrim := hasOpenNamespace(masked, "IO.Prim") || (openedIO && hasOpenNamespace(masked, "Prim"))
	openedPrimHandle := hasOpenNamespace(masked, "IO.Prim.Handle") ||
		(openedIO && hasOpenNamespace(masked, "Prim.Handle")) ||
		(openedPrim && hasOpenNamespace(masked, "Handle"))
	openedProc := hasOpenNamespace(masked, "IO.Process") || (openedIO && hasOpenNamespace(masked, "Process"))
	openedPath := hasOpenNamespace(masked, "System.FilePath") || (openedSys && hasOpenNamespace(masked, "FilePath"))
	if openedFS && containsAnyToken(masked, openedIOFSBareTokens) {
		return true
	}
	if (openedFSHandle || openedPrimHandle) && containsAnyKeyword(masked, openedIOFSHandleBareTokens) {
		return true
	}
	if openedPrim && containsAnyKeyword(masked, openedIOPrimBareTokens) {
		return true
	}
	if openedProc && containsAnyKeyword(masked, openedIOProcessBareTokens) {
		return true
	}
	if openedPath && containsAnyKeyword(masked, openedFilePathBareTokens) {
		return true
	}
	if openedIO && containsAnyKeyword(masked, openedIOBareTokens) {
		return true
	}
	return false
}

func hasOpenNamespace(masked, ns string) bool {
	found := false
	rootNS := "_root_." + ns
	forEachKeywordPos(masked, "open", func(start, end int) bool {
		p := end
		if p >= len(masked) || (masked[p] != ' ' && masked[p] != '\t' && masked[p] != '\r' && masked[p] != '\n') {
			return true
		}
		indent := lineIndentOf(masked, start)
		clauseEnd := scanDeclBlockEnd(masked, p, indent)
		clause := masked[p:clauseEnd]
		if inIdx := indexKeyword(clause, "in"); inIdx >= 0 {
			clause = clause[:inIdx]
		}
		if containsKeyword(clause, ns) || containsKeyword(clause, rootNS) {
			found = true
			return false
		}
		return true
	})
	return found
}

func indexKeyword(s, kw string) int {
	pos := -1
	forEachKeywordPos(s, kw, func(start, _ int) bool {
		pos = start
		return false
	})
	return pos
}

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
		if hasWordAt(masked, i, "attribute") && (i == 0 || !isIdentContinueByte(masked[i-1])) {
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
		"include_str", "include_bin", "#eval", "#guard",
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
		"export": true, "mutual": true, "run_cmd": true, "register_option": true,
		"register_linter": true, "register_simp_attr": true, "register_linter_set": true,
		"register_tactic_extension": true, "register_builtin_attribute": true,
		"register_command_elab": true, "register_term_elab": true,
		"command_elab": true, "term_elab": true, "simproc": true, "dsimproc": true,
		"builtin_simproc": true, "builtin_dsimproc": true, "cbv_simproc": true,
		"builtin_cbv_simproc": true, "unexpander": true, "app_unexpander": true,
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
			if isIdentContinueByte(b) || b == '#' {
				tokEnd := i + 1
				for tokEnd < len(masked) && isIdentContinueByte(masked[tokEnd]) {
					tokEnd++
				}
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
		if end < len(masked) && (isIdentContinueByte(masked[end]) || masked[end] == '.') {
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

func hasWordAt(s string, p int, kw string) bool {
	return strings.HasPrefix(s[p:], kw) && (p+len(kw) >= len(s) || !isIdentContinueByte(s[p+len(kw)]))
}

func readBareIdentEnd(s string, p int) int {
	i := p
	if i >= len(s) || (s[i] >= '0' && s[i] <= '9') {
		return p
	}
	for i < len(s) && ((s[i] >= 'a' && s[i] <= 'z') || (s[i] >= 'A' && s[i] <= 'Z') ||
		(s[i] >= '0' && s[i] <= '9') || s[i] == '_' || s[i] == '\'') {
		i++
	}
	return i
}

func readBareIdent(s string, p int) string { return s[p:readBareIdentEnd(s, p)] }

func readQualIdent(s string, p int) string {
	end := p
	for end < len(s) && isIdentContinueByte(s[end]) {
		end++
	}
	return strings.TrimRight(s[p:end], ".")
}

func readUnwrappedIdent(s string, p int) string {
	var b strings.Builder
	i := p
	for i < len(s) {
		if end, ok := ScanGuillemetEnd(s, i); ok {
			inner := s[i+len("«") : end]
			inner = strings.TrimSuffix(inner, "»")
			b.WriteString(inner)
			i = end
		} else if isIdentContinueByte(s[i]) && s[i] != '.' {
			b.WriteByte(s[i])
			i++
		} else if s[i] == '.' && i+1 < len(s) && s[i+1] != '{' && (isIdentContinueByte(s[i+1]) || (i+2 < len(s) && s[i+1] == 0xC2 && s[i+2] == 0xAB)) {
			b.WriteByte('.')
			i++
		} else {
			break
		}
	}
	return b.String()
}
