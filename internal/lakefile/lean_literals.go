package lakefile

import (
	"bytes"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/orbitingflea/lean-fast/internal/leanlex"
)

const (
	guilOpen  = "\u00ab"
	guilClose = "\u00bb"
)

func normalizeLeanSource(data []byte) []byte {
	raw := bytes.TrimPrefix(data, []byte{0xEF, 0xBB, 0xBF})
	raw = bytes.ReplaceAll(raw, []byte("\r\n"), []byte("\n"))
	return bytes.ReplaceAll(raw, []byte("\r"), []byte("\n"))
}

func leadingSpaces(s string) int {
	return len(s) - len(strings.TrimLeft(s, " \t"))
}

func splitFirstWord(s string) (string, string) {
	s = strings.TrimSpace(s)
	i := 0
	for i < len(s) && !unicode.IsSpace(rune(s[i])) {
		i++
	}
	return s[:i], strings.TrimSpace(s[i:])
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
	if stripLeadingAttrs(strings.Join(cur[*attrChecked:], "\n")) == "" {
		*attrChecked = len(cur)
		return true
	}
	*onlyAttrs = false
	return false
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
	if !strings.HasPrefix(s, "`") || strings.HasPrefix(s, "``") {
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

func parseMappedArray[T any](expr string, parse func(string) (T, bool)) ([]T, bool) {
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
		return nil, false
	}
	elems := splitTopLevelCommas(s[openIdx+1 : closeIdx])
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

func parseGlobLiteral(el string) (string, bool) {
	s := strings.TrimSpace(el)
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

func parseOptionArrayLiteral(expr string) ([]LeanOption, bool) {
	out, ok := parseMappedArray(expr, parseSingleOptionLiteral)
	if !ok {
		return nil, false
	}
	return FoldLeanOptions(out), true
}

func parseOptionNameSymbol(raw string) (string, bool) {
	if strings.ContainsRune(raw, '\u00ab') {
		return "", false
	}
	return parseLeanSymbol(raw)
}

func parseSingleOptionLiteral(el string) (LeanOption, bool) {
	s := strings.TrimSpace(el)
	if strings.HasPrefix(s, "⟨") && strings.HasSuffix(s, "⟩") {
		inside := s[len("⟨") : len(s)-len("⟩")]
		parts := splitTopLevelCommas(inside)
		if len(parts) != 2 {
			return LeanOption{}, false
		}
		k, ok1 := parseOptionNameSymbol(parts[0])
		v, ok2 := parseOptionValLiteral(parts[1])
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

func stripOuterParens(s string) string {
	s = strings.TrimSpace(s)
	for strings.HasPrefix(s, "(") && strings.HasSuffix(s, ")") && findMatchingBracket(s, 0, '(', ')') == len(s)-1 {
		s = strings.TrimSpace(s[1 : len(s)-1])
	}
	return s
}

func parseOptionValLiteral(expr string) (any, bool) {
	s := stripOuterParens(expr)
	wantKind := byte(0)
stripPfx:
	for _, pfx := range []string{"Lean.LeanOptionValue.", "LeanOptionValue.", "Lean.DataValue.", "DataValue.", "."} {
		for _, spec := range []struct {
			ctor string
			kind byte
		}{
			{"ofBool ", 'b'},
			{"ofNat ", 'n'},
			{"ofString ", 's'},
		} {
			if rest, ok := strings.CutPrefix(s, pfx+spec.ctor); ok {
				s = stripOuterParens(rest)
				wantKind = spec.kind
				break stripPfx
			}
		}
	}
	switch wantKind {
	case 'b':
		return parseBoolLiteral(s)
	case 'n':
		return parseLeanNatLiteral(s)
	case 's':
		return parseStringLiteral(s)
	}
	if b, ok := parseBoolLiteral(s); ok {
		return b, true
	}
	if val, ok := parseStringLiteral(s); ok {
		return val, true
	}
	if iv, ok := parseLeanNatLiteral(s); ok {
		return iv, true
	}
	return nil, false
}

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
