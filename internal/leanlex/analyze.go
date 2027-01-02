package leanlex

import (
	"sort"
	"strings"
	"unicode/utf8"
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

var evalExecKeywords = []string{"run_cmd", "run_meta", "run_io", "run_tac"}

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

const (
	tokAmbientIO uint32 = 1 << iota
	tokDotAmbientIO
	tokMetaType
	tokAxiomInsp
	tokEvalExecKw
	tokIOMetaKw
	tokDeclMetaKw
	tokOpenFSWord
	tokOpenFSHandleKw
	tokOpenPrimKw
	tokOpenProcKw
	tokOpenPathKw
	tokOpenIOKw
	tokMultiPrefix
	tokSpecialKw
	tokCallSuffix
)

const (
	openNSIO uint16 = 1 << iota
	openNSSystem
	openNSIOFS
	openNSFS
	openNSIOFSHandle
	openNSFSHandle
	openNSHandle
	openNSIOPrim
	openNSPrim
	openNSIOPrimHandle
	openNSPrimHandle
	openNSIOProcess
	openNSProcess
	openNSSystemFilePath
	openNSFilePath
)

var (
	asciiIdentStart      [128]bool
	asciiIdentCont       [128]bool
	singleSegLenMask     [128]uint64
	singleSegFlags       map[string]uint32
	multiSegTokenFlags   map[string]uint32
	multiSegExactKwFlags map[string]uint32
	openNamespaceBits    = map[string]uint16{
		"IO":              openNSIO,
		"System":          openNSSystem,
		"IO.FS":           openNSIOFS,
		"FS":              openNSFS,
		"IO.FS.Handle":    openNSIOFSHandle,
		"FS.Handle":       openNSFSHandle,
		"Handle":          openNSHandle,
		"IO.Prim":         openNSIOPrim,
		"Prim":            openNSPrim,
		"IO.Prim.Handle":  openNSIOPrimHandle,
		"Prim.Handle":     openNSPrimHandle,
		"IO.Process":      openNSIOProcess,
		"Process":         openNSProcess,
		"System.FilePath": openNSSystemFilePath,
		"FilePath":        openNSFilePath,
	}
)

func init() {
	for c := 'a'; c <= 'z'; c++ {
		asciiIdentStart[c] = true
		asciiIdentCont[c] = true
	}
	for c := 'A'; c <= 'Z'; c++ {
		asciiIdentStart[c] = true
		asciiIdentCont[c] = true
	}
	for c := '0'; c <= '9'; c++ {
		asciiIdentStart[c] = true
		asciiIdentCont[c] = true
	}
	asciiIdentStart['_'] = true
	asciiIdentCont['_'] = true
	asciiIdentStart['\''] = true
	asciiIdentCont['\''] = true
	asciiIdentCont['!'] = true
	asciiIdentCont['?'] = true

	singleSegFlags = make(map[string]uint32, 256)
	multiSegTokenFlags = make(map[string]uint32, 128)
	multiSegExactKwFlags = make(map[string]uint32, 32)

	addTokenList := func(tokens []string, flag uint32) {
		for _, tok := range tokens {
			if strings.HasPrefix(tok, ".") {
				singleSegFlags[tok[1:]] |= tokDotAmbientIO
				continue
			}
			if dot := strings.IndexByte(tok, '.'); dot >= 0 {
				multiSegTokenFlags[tok] |= flag
				singleSegFlags[tok[:dot]] |= tokMultiPrefix
				continue
			}
			singleSegFlags[tok] |= flag
		}
	}
	addKeywordList := func(tokens []string, flag uint32) {
		for _, tok := range tokens {
			if dot := strings.IndexByte(tok, '.'); dot >= 0 {
				multiSegExactKwFlags[tok] |= flag
				singleSegFlags[tok[:dot]] |= tokMultiPrefix
				continue
			}
			singleSegFlags[tok] |= flag
		}
	}

	addTokenList(ambientIOTokens, tokAmbientIO)
	addTokenList(metaprogramTypeTokens, tokMetaType)
	addTokenList(axiomInspectorTokens, tokAxiomInsp)
	addTokenList(openedIOFSBareTokens, tokOpenFSWord)

	addKeywordList(evalExecKeywords, tokEvalExecKw)
	addKeywordList(ioMetaprogramKeywords, tokIOMetaKw)
	addKeywordList(declMetaprogramKeywords, tokDeclMetaKw)
	addKeywordList(openedIOFSHandleBareTokens, tokOpenFSHandleKw)
	addKeywordList(openedIOPrimBareTokens, tokOpenPrimKw)
	addKeywordList(openedIOProcessBareTokens, tokOpenProcKw)
	addKeywordList(openedFilePathBareTokens, tokOpenPathKw)
	addKeywordList(openedIOBareTokens, tokOpenIOKw)

	for _, kw := range []string{
		"open", "attribute", "native_decide", "unsafe", "macro",
		"initialize", "builtin_initialize", "renaming",
		"namespace", "structure", "inductive", "class",
		"def", "abbrev", "opaque", "axiom", "constant", "export",
	} {
		singleSegFlags[kw] |= tokSpecialKw
	}
	for _, call := range []string{"getEnv", "include_str", "include_bin"} {
		singleSegFlags[call] |= tokCallSuffix
	}
	for tok := range singleSegFlags {
		if len(tok) > 0 && len(tok) < 64 && tok[0] < utf8.RuneSelf {
			singleSegLenMask[tok[0]] |= uint64(1) << uint(len(tok))
		}
	}
}

type tokSpan struct {
	start, end int
}

func isSegStartAt(s string, i int) bool {
	b := s[i]
	if b < utf8.RuneSelf {
		return asciiIdentStart[b]
	}
	r, _ := utf8.DecodeRuneInString(s[i:])
	return isIdentRune(r)
}

func scanIdentSegEnd(s string, i int) int {
	n := len(s)
	for i < n {
		b := s[i]
		if b < utf8.RuneSelf {
			if !asciiIdentCont[b] {
				break
			}
			i++
			continue
		}
		r, sz := utf8.DecodeRuneInString(s[i:])
		if !isIdentRune(r) {
			break
		}
		i += sz
	}
	return i
}

func scanOpenClauseNamespaces(clause string) uint16 {
	var mask uint16
	n := len(clause)
	for i := 0; i < n; {
		hasLeadingDot := false
		if clause[i] == '.' {
			if i+1 < n && isSegStartAt(clause, i+1) {
				hasLeadingDot = true
				i++
			} else {
				i++
				continue
			}
		} else if !isSegStartAt(clause, i) {
			i++
			continue
		}
		chainStart := i
		hasTrailingDot := false
		for {
			i = scanIdentSegEnd(clause, i)
			if i < n && clause[i] == '.' {
				if i+1 < n && isSegStartAt(clause, i+1) {
					i++
					continue
				}
				hasTrailingDot = true
				i++
			}
			break
		}
		chainEnd := i
		if hasTrailingDot {
			chainEnd--
		}
		if hasLeadingDot || hasTrailingDot {
			continue
		}
		chain := clause[chainStart:chainEnd]
		if chain == "in" {
			break
		}
		if bits, ok := openNamespaceBits[strings.TrimPrefix(chain, "_root_.")]; ok {
			mask |= bits
		}
	}
	return mask
}

// AnalyzeSource inspects Lean source code after stripping comments and masking string literals,
// eliminating drift between planner, CLI env capture, CAS tainting, and worker replay gates.
func AnalyzeSource(src []byte) SourceAnalysis {
	if len(src) == 0 {
		return SourceAnalysis{}
	}
	noComments := StripCommentsPreserveLines(src)
	masked := maskStrings(noComments)
	return analyzeMaskedSinglePass(masked, noComments)
}

func analyzeMaskedSinglePass(masked, noComments string) SourceAnalysis {
	var out SourceAnalysis
	var (
		literalGetEnv        []string
		seenGetEnv           map[string]bool
		literalInclude       []string
		seenInclude          map[string]bool
		seenNonLitBareGetEnv bool
		openedNS             uint16
		seenOpened           uint32
		attrSkipUntil        int
		initSpans            []tokSpan
		builtinInitSpans     []tokSpan
		macroSpans           []tokSpan
		segBuf               [16]tokSpan
	)

	recordLiteral := func(dst *[]string, seen *map[string]bool, val string) {
		if val == "" {
			return
		}
		if *seen == nil {
			*seen = make(map[string]bool, 4)
		}
		if !(*seen)[val] {
			(*seen)[val] = true
			*dst = append(*dst, val)
		}
	}

	applyAttr := func(openBracket int) {
		nextPos, aMeta, aInit, aExtern := classifyAttributeList(masked, openBracket)
		attrSkipUntil = nextPos
		if aExtern {
			out.HasUnsafeOrExtern = true
		}
		if aInit {
			out.HasImpureInit, out.HasOpaqueInit = true, true
			out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
		}
		if aMeta {
			out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
		}
	}

	n := len(masked)
	for i := 0; i < n; {
		b := masked[i]
		if b == '#' {
			rem := masked[i:]
			if strings.HasPrefix(rem, "#eval!") {
				out.HasEvalOrRunCmd = true
				i += len("#eval!")
				continue
			}
			if strings.HasPrefix(rem, "#eval") {
				out.HasEvalOrRunCmd = true
				i += len("#eval")
				continue
			}
			if strings.HasPrefix(rem, "#guard") && (len(rem) == len("#guard") || rem[len("#guard")] != '_') {
				out.HasEvalOrRunCmd = true
				i += len("#guard")
				continue
			}
			if !out.PrintsProofs && strings.HasPrefix(rem, "#print") {
				cmd := rem[len("#print"):]
				p := skipWS(cmd, 0)
				word := readBareIdent(cmd, p)
				handled := false
				if word == "sig" || word == "axioms" {
					q := skipWS(cmd, p+len(word))
					name := readBareIdent(cmd, q)
					if (name != "" && !declStarterKeywords[name]) || strings.HasPrefix(cmd[q:], "«") {
						out.InspectsAxioms = out.InspectsAxioms || word == "axioms"
						handled = true
					}
				}
				if !handled {
					out.InspectsAxioms, out.PrintsProofs = true, true
				}
			}
			i++
			continue
		}
		if b == '@' && i+1 < n && masked[i+1] == '[' {
			if i >= attrSkipUntil {
				applyAttr(i + 1)
			}
			i += 2
			continue
		}

		hasLeadingDot := false
		if b == '.' {
			if i+1 < n && isSegStartAt(masked, i+1) {
				hasLeadingDot = true
				i++
			} else {
				i++
				continue
			}
		} else if b < utf8.RuneSelf {
			if !asciiIdentStart[b] {
				i++
				continue
			}
		} else {
			r, sz := utf8.DecodeRuneInString(masked[i:])
			if !isIdentRune(r) {
				i += sz
				continue
			}
		}

		segs := segBuf[:0]
		hasTrailingDot := false
		for {
			segStart := i
			for i < n && masked[i] < utf8.RuneSelf && asciiIdentCont[masked[i]] {
				i++
			}
			if i < n && masked[i] >= utf8.RuneSelf {
				i = scanIdentSegEnd(masked, i)
			}
			segs = append(segs, tokSpan{start: segStart, end: i})
			if i < n && masked[i] == '.' {
				if i+1 < n && isSegStartAt(masked, i+1) {
					i++
					continue
				}
				hasTrailingDot = true
				i++
			}
			break
		}

		var firstFlags, lastFlags uint32
		numSegs := len(segs)
		for k := 0; k < numSegs; k++ {
			sp := segs[k]
			segLen := sp.end - sp.start
			var f uint32
			if b0 := masked[sp.start]; b0 < utf8.RuneSelf && segLen < 64 && singleSegLenMask[b0]&(uint64(1)<<uint(segLen)) != 0 {
				f = singleSegFlags[masked[sp.start:sp.end]]
			}
			if k == 0 {
				firstFlags = f
			}
			if k == numSegs-1 {
				lastFlags = f
			}
			if f == 0 {
				continue
			}
			if f&tokAmbientIO != 0 {
				out.HasRelativeIO = true
			}
			if f&tokDotAmbientIO != 0 && (k > 0 || hasLeadingDot) {
				out.HasRelativeIO = true
			}
			if f&tokMetaType != 0 {
				out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
			}
			if f&tokAxiomInsp != 0 {
				out.InspectsAxioms = true
			}
			if f&tokOpenFSWord != 0 {
				seenOpened |= tokOpenFSWord
			}
			if f&tokMultiPrefix != 0 && k+1 < numSegs {
				maxEnd := min(k+4, numSegs)
				for endIdx := k + 2; endIdx <= maxEnd; endIdx++ {
					if mf := multiSegTokenFlags[masked[sp.start:segs[endIdx-1].end]]; mf != 0 {
						if mf&tokAmbientIO != 0 {
							out.HasRelativeIO = true
						}
						if mf&tokMetaType != 0 {
							out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
						}
						if mf&tokOpenFSWord != 0 {
							seenOpened |= tokOpenFSWord
						}
					}
				}
			}
		}

		chainStart := segs[0].start
		chainEnd := segs[numSegs-1].end

		if !hasTrailingDot && lastFlags&tokCallSuffix != 0 {
			lastSeg := masked[segs[numSegs-1].start:chainEnd]
			val, isLit := scanLiteralCallArg(noComments, chainEnd)
			switch lastSeg {
			case "getEnv":
				if isLit {
					recordLiteral(&literalGetEnv, &seenGetEnv, val)
				} else if numSegs >= 2 && masked[segs[numSegs-2].start:segs[numSegs-2].end] == "IO" {
					out.DynamicIOGetEnv = true
				} else {
					seenNonLitBareGetEnv = true
				}
			case "include_str", "include_bin":
				if isLit {
					recordLiteral(&literalInclude, &seenInclude, val)
				} else {
					out.NonLiteralInclude = true
				}
			}
		}

		if hasLeadingDot || hasTrailingDot {
			continue
		}

		if numSegs == 1 {
			if firstFlags == 0 {
				continue
			}
			if firstFlags&tokEvalExecKw != 0 {
				out.HasEvalOrRunCmd = true
			}
			if firstFlags&tokIOMetaKw != 0 {
				out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
			}
			if firstFlags&tokDeclMetaKw != 0 {
				out.DefinesMetaprogram = true
			}
			if openMask := firstFlags & (tokOpenFSHandleKw | tokOpenPrimKw | tokOpenProcKw | tokOpenPathKw | tokOpenIOKw); openMask != 0 {
				seenOpened |= openMask
			}
			if firstFlags&tokSpecialKw != 0 {
				kw := masked[chainStart:chainEnd]
				switch kw {
				case "native_decide":
					out.HasNativeDecide = true
				case "unsafe":
					out.HasUnsafeOrExtern = true
				case "macro":
					out.DefinesMetaprogram = true
					macroSpans = append(macroSpans, tokSpan{start: chainStart, end: chainEnd})
				case "initialize":
					initSpans = append(initSpans, tokSpan{start: chainStart, end: chainEnd})
				case "builtin_initialize":
					builtinInitSpans = append(builtinInitSpans, tokSpan{start: chainStart, end: chainEnd})
				case "renaming":
					out.ShadowsInitAlloc = true
				case "attribute":
					if chainStart >= attrSkipUntil {
						p := skipWS(masked, chainEnd)
						if p < n && masked[p] == '[' {
							applyAttr(p)
						}
					}
				case "open":
					if chainEnd < n && isASCIIWS(masked[chainEnd]) {
						indent := lineIndentOf(masked, chainStart)
						clauseEnd := scanDeclBlockEnd(masked, chainEnd, indent)
						openedNS |= scanOpenClauseNamespaces(masked[chainEnd:clauseEnd])
					}
				case "namespace", "structure", "inductive", "class":
					if !out.ShadowsInitAlloc {
						name := readUnwrappedIdent(masked, skipWS(masked, chainEnd))
						last := name
						if dot := strings.LastIndexByte(name, '.'); dot >= 0 {
							last = name[dot+1:]
						}
						if last == "IO" || last == "Std" || last == "Mutex" {
							out.ShadowsInitAlloc = true
						}
					}
				case "def", "abbrev", "opaque", "axiom", "constant":
					if !out.ShadowsInitAlloc {
						name := readUnwrappedIdent(masked, skipWS(masked, chainEnd))
						if name == "mkRef" || name == "Mutex.new" ||
							strings.HasSuffix(name, ".mkRef") || strings.HasSuffix(name, ".Mutex.new") {
							out.ShadowsInitAlloc = true
						}
					}
				case "export":
					if !out.ShadowsInitAlloc && exportShadowsInitAlloc(masked, chainStart, chainEnd) {
						out.ShadowsInitAlloc = true
					}
				}
			}
		} else if numSegs <= 3 && firstFlags&tokMultiPrefix != 0 {
			if mf := multiSegExactKwFlags[masked[chainStart:chainEnd]]; mf != 0 {
				seenOpened |= mf
			}
		}
	}

	sort.Strings(literalGetEnv)
	sort.Strings(literalInclude)
	out.LiteralGetEnvKeys = literalGetEnv
	out.LiteralIncludePaths = literalInclude

	openedIO := openedNS&openNSIO != 0
	if openedIO && seenNonLitBareGetEnv {
		out.DynamicIOGetEnv = true
	}
	if out.DynamicIOGetEnv || out.NonLiteralInclude {
		out.HasRelativeIO = true
	}
	if !out.HasRelativeIO && openedNS != 0 && seenOpened != 0 {
		openedSys := openedNS&openNSSystem != 0
		openedFS := openedNS&openNSIOFS != 0 || (openedIO && openedNS&openNSFS != 0)
		openedFSHandle := openedNS&openNSIOFSHandle != 0 ||
			(openedIO && openedNS&openNSFSHandle != 0) ||
			(openedFS && openedNS&openNSHandle != 0)
		openedPrim := openedNS&openNSIOPrim != 0 || (openedIO && openedNS&openNSPrim != 0)
		openedPrimHandle := openedNS&openNSIOPrimHandle != 0 ||
			(openedIO && openedNS&openNSPrimHandle != 0) ||
			(openedPrim && openedNS&openNSHandle != 0)
		openedProc := openedNS&openNSIOProcess != 0 || (openedIO && openedNS&openNSProcess != 0)
		openedPath := openedNS&openNSSystemFilePath != 0 || (openedSys && openedNS&openNSFilePath != 0)
		if (openedFS && seenOpened&tokOpenFSWord != 0) ||
			((openedFSHandle || openedPrimHandle) && seenOpened&tokOpenFSHandleKw != 0) ||
			(openedPrim && seenOpened&tokOpenPrimKw != 0) ||
			(openedProc && seenOpened&tokOpenProcKw != 0) ||
			(openedPath && seenOpened&tokOpenPathKw != 0) ||
			(openedIO && seenOpened&tokOpenIOKw != 0) {
			out.HasRelativeIO = true
		}
	}

	classifyInitGroup := func(spans []tokSpan) {
		for _, sp := range spans {
			if out.ShadowsInitAlloc || parenDepthAt(masked, sp.start) > 0 {
				out.HasImpureInit, out.HasOpaqueInit = true, true
				out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
				return
			}
			pure, opaque := classifySingleInit(masked, sp.start, sp.end)
			if pure {
				out.HasPureInit = true
			} else {
				out.HasImpureInit = true
				out.DefinesMetaprogram, out.DefinesIOMetaprogram = true, true
			}
			if opaque {
				out.HasOpaqueInit = true
			}
		}
	}
	if len(initSpans) > 0 {
		classifyInitGroup(initSpans)
	}
	if len(builtinInitSpans) > 0 {
		classifyInitGroup(builtinInitSpans)
	}

	if len(macroSpans) > 0 && !out.DefinesIOMetaprogram {
		hasTracked := len(out.LiteralGetEnvKeys) > 0 || len(out.LiteralIncludePaths) > 0
		if out.HasEvalOrRunCmd || out.HasNativeDecide || out.HasImpureInit ||
			out.HasAmbientSource() || hasTracked {
			out.DefinesIOMetaprogram = true
		} else {
			for _, sp := range macroSpans {
				if !isSinglePureMacro(masked, sp.start, sp.end) {
					out.DefinesIOMetaprogram = true
					break
				}
			}
		}
	}
	return out
}

// maskStrings preserves exact byte offsets into noComments so literal extraction can index both.
func maskStrings(noComments string) string {
	if strings.IndexByte(noComments, '"') < 0 {
		return noComments
	}
	var b strings.Builder
	b.Grow(len(noComments))
	maskStringsRange(noComments, 0, len(noComments), false, &b)
	return b.String()
}

const maskSpaces64 = "                                                                "

func writeMaskedSpaces(n int, b *strings.Builder) {
	for n >= len(maskSpaces64) {
		b.WriteString(maskSpaces64)
		n -= len(maskSpaces64)
	}
	if n > 0 {
		b.WriteString(maskSpaces64[:n])
	}
}

func writeMaskedSpan(s string, start, end int, b *strings.Builder) {
	for start < end {
		nl := strings.IndexByte(s[start:end], '\n')
		if nl < 0 {
			writeMaskedSpaces(end-start, b)
			return
		}
		writeMaskedSpaces(nl, b)
		b.WriteByte('\n')
		start += nl + 1
	}
}

func maskStringsRange(s string, i, limit int, stopAtRBrace bool, b *strings.Builder) int {
	braceDepth := 0
	runStart := i
	for i < limit {
		switch s[i] {
		case '}':
			if stopAtRBrace {
				if braceDepth == 0 {
					b.WriteString(s[runStart:i])
					return i
				}
				braceDepth--
			}
			i++
		case '{':
			if stopAtRBrace {
				braceDepth++
			}
			i++
		case 0xC2:
			if i+1 < limit && s[i+1] == 0xAB {
				if end, ok := ScanGuillemetEnd(s, i); ok {
					i = end
					continue
				}
			}
			i++
		case 'r':
			if i+1 < limit && (s[i+1] == '"' || s[i+1] == '#') {
				if openQ, closeQ, end, ok := ScanRawStringEnd(s, i); ok {
					b.WriteString(s[runStart : openQ+1])
					writeMaskedSpan(s, openQ+1, closeQ, b)
					runStart = closeQ
					i = end
					continue
				}
			}
			i++
		case '\'':
			if end, ok := ScanCharLiteralEnd(s, i); ok {
				i = end
				continue
			}
			i++
		case '"':
			if IsInterpStringStart(s, i) {
				b.WriteString(s[runStart : i+1])
				i++
				for i < limit {
					c := s[i]
					if c == '\\' && i+1 < limit {
						writeMaskedSpan(s, i, i+2, b)
						i += 2
						continue
					}
					if c == '{' {
						b.WriteByte('{')
						i = maskStringsRange(s, i+1, limit, true, b)
						if i < limit && s[i] == '}' {
							b.WriteByte('}')
							i++
						}
						continue
					}
					if c == '"' {
						b.WriteByte('"')
						i++
						break
					}
					if c == '\n' {
						b.WriteByte('\n')
					} else {
						b.WriteByte(' ')
					}
					i++
				}
				runStart = i
				continue
			}
			if _, end, ok := ParseLeanStringAt(s, i); ok && end >= i+2 {
				b.WriteString(s[runStart : i+1])
				writeMaskedSpan(s, i+1, end-1, b)
				b.WriteByte('"')
				runStart = end
				i = end
				continue
			}
			i++
		default:
			i++
		}
	}
	b.WriteString(s[runStart:i])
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
	found := false
	forEachKeywordPos(masked, kw, func(_, _ int) bool {
		found = true
		return false
	})
	return found
}
