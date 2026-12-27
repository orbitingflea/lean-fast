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

var evalExecKeywords = []string{"#guard", "run_cmd", "run_meta", "run_io", "run_tac"}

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
	"collectAxioms", "collectAxiomsCore", "CollectAxioms", "CollectedAxioms",
	"ExportedAxiomsState", "exportedAxiomsExt", "elabPrintAxioms", "printAxiomsOf",
}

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

	out.HasRelativeIO = out.DynamicIOGetEnv || out.NonLiteralInclude ||
		containsAnyToken(masked, ambientIOTokens) || hasOpenedAmbientNamespaceCall(masked)
	out.HasEvalOrRunCmd = strings.Contains(masked, "#eval") || containsAnyKeyword(masked, evalExecKeywords)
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
	for rest := masked; ; {
		_, cmd, found := strings.Cut(rest, "#print")
		if !found {
			break
		}
		rest = cmd
		p := skipWS(cmd, 0)
		word := readBareIdent(cmd, p)
		if word == "sig" || word == "axioms" {
			q := skipWS(cmd, p+len(word))
			name := readBareIdent(cmd, q)
			if (name != "" && !declStarterKeywords[name]) || strings.HasPrefix(cmd[q:], "«") {
				out.InspectsAxioms = out.InspectsAxioms || word == "axioms"
				continue
			}
		}
		out.InspectsAxioms, out.PrintsProofs = true, true
		break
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
		prevOK := !prevContinuesIdent(masked, start) || masked[start-1] == '.'
		nextOK := !nextContinuesIdent(masked, pos)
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
		prevOK := !prevContinuesIdent(masked, start) || masked[start-1] == '.' || strings.HasPrefix(token, ".")
		nextOK := !nextContinuesIdent(masked, end) || masked[end] == '.' || strings.HasSuffix(token, ".")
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
		prevOK := !prevContinuesIdent(masked, start)
		nextOK := !nextContinuesIdent(masked, end)
		if prevOK && nextOK && !fn(start, end) {
			return
		}
	}
}

func containsKeyword(masked, kw string) bool {
	return indexKeyword(masked, kw) >= 0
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
