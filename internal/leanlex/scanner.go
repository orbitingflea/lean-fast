package leanlex

import (
	"bytes"
	"errors"
	"fmt"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// ImportSpec describes a parsed Lean module import directive.
type ImportSpec struct {
	Module     string `json:"module"`
	ImportAll  bool   `json:"import_all"`
	IsExported bool   `json:"is_exported"`
	IsMeta     bool   `json:"is_meta"`
}

// ParsedHeader holds the Lean 4.36 module header and direct import edges.
type ParsedHeader struct {
	IsModule      bool         `json:"is_module"`
	Prelude       bool         `json:"prelude"`
	Imports       []ImportSpec `json:"imports"`
	HeaderEndByte int          `json:"-"`
}

type headerScanner struct {
	src []byte
	pos int
}

// ScanHeader parses a Lean 4.36 module header in microseconds without elaborating the body.
// Doc comments (`/--`, `/-!`) terminate header scanning, while nested `/- ... -/` block comments
// are treated as whitespace trivia, matching `Lean/Parser/Basic.lean`.
func ScanHeader(src []byte) (ParsedHeader, error) {
	s := headerScanner{src: src}
	if bytes.HasPrefix(s.src, []byte{0xEF, 0xBB, 0xBF}) {
		s.pos = 3
	}
	var out ParsedHeader
	if err := s.skipTrivia(); err != nil {
		return out, err
	}

	if s.consumeKeyword("module") {
		out.IsModule = true
		out.HeaderEndByte = s.pos
		if err := s.skipTrivia(); err != nil {
			return out, err
		}
	}
	if s.consumeKeyword("prelude") {
		out.Prelude = true
		out.HeaderEndByte = s.pos
		if err := s.skipTrivia(); err != nil {
			return out, err
		}
	}

	if !out.Prelude {
		out.Imports = append(out.Imports,
			ImportSpec{Module: "Init", IsExported: true, IsMeta: false},
			ImportSpec{Module: "Init", IsExported: true, IsMeta: true},
		)
	}

	for {
		if err := s.skipTrivia(); err != nil {
			return out, err
		}
		mark := s.pos
		hasPublic := false
		if s.consumeKeyword("public") {
			hasPublic = true
			if err := s.skipTrivia(); err != nil {
				return out, err
			}
		}
		hasMeta := false
		if s.consumeKeyword("meta") {
			hasMeta = true
			if err := s.skipTrivia(); err != nil {
				return out, err
			}
		}
		if !s.consumeKeyword("import") {
			s.pos = mark
			break
		}
		if err := s.skipTrivia(); err != nil {
			return out, err
		}
		hasAll := false
		if s.consumeKeyword("all") {
			hasAll = true
			if err := s.skipTrivia(); err != nil {
				return out, err
			}
		}
		modStr, err := s.parseModuleIdent()
		if err != nil {
			return out, err
		}
		out.HeaderEndByte = s.pos
		out.Imports = append(out.Imports, ImportSpec{
			Module:     modStr,
			ImportAll:  hasAll,
			IsExported: hasPublic || !out.IsModule,
			IsMeta:     hasMeta,
		})
	}
	return out, nil
}

func (s *headerScanner) skipTrivia() error {
	n := len(s.src)
	for s.pos < n {
		b := s.src[s.pos]
		if b == ' ' || b == '\n' || b == '\r' || b == '\t' || b == '\f' || b == '\v' {
			s.pos++
			continue
		}
		if b >= utf8.RuneSelf {
			r, w := utf8.DecodeRune(s.src[s.pos:])
			if unicode.IsSpace(r) {
				s.pos += w
				continue
			}
			return nil
		}
		if b == '-' && s.pos+1 < n && s.src[s.pos+1] == '-' {
			s.pos += 2
			for s.pos < n && s.src[s.pos] != '\n' {
				s.pos++
			}
			continue
		}
		if b == '/' && s.pos+1 < n && s.src[s.pos+1] == '-' {
			if s.pos+2 < n && (s.src[s.pos+2] == '-' || s.src[s.pos+2] == '!') {
				return nil
			}
			s.pos += 2
			depth := 1
			for s.pos < n && depth > 0 {
				if s.src[s.pos] == '/' && s.pos+1 < n && s.src[s.pos+1] == '-' {
					depth++
					s.pos += 2
					continue
				}
				if s.src[s.pos] == '-' && s.pos+1 < n && s.src[s.pos+1] == '/' {
					depth--
					s.pos += 2
					continue
				}
				s.pos++
			}
			if depth != 0 {
				return errors.New("unterminated block comment in module header")
			}
			continue
		}
		return nil
	}
	return nil
}

func (s *headerScanner) consumeKeyword(kw string) bool {
	end := s.pos + len(kw)
	if end > len(s.src) || string(s.src[s.pos:end]) != kw {
		return false
	}
	if end < len(s.src) && isIdentContinueAt(s.src, end) {
		return false
	}
	s.pos = end
	return true
}

func (s *headerScanner) parseModuleIdent() (string, error) {
	if s.pos >= len(s.src) {
		return "", errors.New("expected module identifier after import")
	}
	modStart := s.pos
	var segs []string
	anyGuil := false
	for {
		seg, hadGuil, err := s.parseSingleIdentSegment()
		if err != nil {
			return "", err
		}
		if hadGuil && !anyGuil {
			if modStart < s.pos {
				prev := string(s.src[modStart : s.pos-len(seg)-len("«»")])
				prev = strings.TrimSuffix(prev, ".")
				if prev != "" {
					segs = append(segs, strings.Split(prev, ".")...)
				}
			}
			anyGuil = true
		}
		if anyGuil {
			segs = append(segs, seg)
		}
		if s.pos >= len(s.src) || s.src[s.pos] != '.' {
			break
		}
		if s.pos+1 >= len(s.src) || (!bytes.HasPrefix(s.src[s.pos+1:], []byte("«")) && isIdentTerminatorAt(s.src, s.pos+1)) {
			return "", fmt.Errorf("trailing dot after import %q", string(s.src[modStart:s.pos]))
		}
		s.pos++
	}
	if !anyGuil {
		return string(s.src[modStart:s.pos]), nil
	}
	return FormatModuleSegments(segs), nil
}

func (s *headerScanner) parseSingleIdentSegment() (string, bool, error) {
	if s.pos >= len(s.src) {
		return "", false, errors.New("expected module identifier segment")
	}
	if s.src[s.pos] == 0xC2 && s.pos+1 < len(s.src) && s.src[s.pos+1] == 0xAB {
		s.pos += 2
		start := s.pos
		endRel := bytes.Index(s.src[start:], []byte("»"))
		if endRel < 0 {
			return "", true, errors.New("unterminated guillemet identifier «...» in header")
		}
		seg := string(s.src[start : start+endRel])
		if seg == "" {
			return "", true, errors.New("empty guillemet identifier «» in header")
		}
		s.pos = start + endRel + len("»")
		return seg, true, nil
	}
	start := s.pos
	for s.pos < len(s.src) && !isIdentTerminatorAt(s.src, s.pos) {
		if s.src[s.pos] < utf8.RuneSelf {
			s.pos++
		} else {
			_, w := utf8.DecodeRune(s.src[s.pos:])
			s.pos += w
		}
	}
	if s.pos == start {
		r, _ := utf8.DecodeRune(s.src[s.pos:])
		return "", false, fmt.Errorf("unexpected character %q in import module name", r)
	}
	return string(s.src[start:s.pos]), false, nil
}

func isIdentContinueAt(src []byte, pos int) bool {
	return !isIdentTerminatorAt(src, pos)
}

func isIdentTerminatorAt(src []byte, pos int) bool {
	b := src[pos]
	if b < utf8.RuneSelf {
		switch b {
		case ' ', '\t', '\n', '\r', '\f', '\v', '.', ':', ';', ',', '(', ')', '[', ']', '{', '}', '"', '`', '@', '#':
			return true
		case '/':
			return pos+1 < len(src) && src[pos+1] == '-'
		case '-':
			return pos+1 < len(src) && src[pos+1] == '-'
		default:
			return false
		}
	}
	r, _ := utf8.DecodeRune(src[pos:])
	return unicode.IsSpace(r) || r == '«' || r == '»' || r == '⟨' || r == '⟩'
}

// SplitModuleSegments splits a Lean module name into path segments, respecting guillemets.
func SplitModuleSegments(mod string) []string {
	if mod == "" {
		return nil
	}
	var segs []string
	var cur strings.Builder
	inGuil := false
	for _, r := range mod {
		switch {
		case inGuil:
			if r == '»' {
				inGuil = false
			} else {
				cur.WriteRune(r)
			}
		case r == '«':
			inGuil = true
		case r == '.':
			segs = append(segs, cur.String())
			cur.Reset()
		default:
			cur.WriteRune(r)
		}
	}
	segs = append(segs, cur.String())
	return segs
}

// FormatModuleSegments formats module path segments back into Lean dot notation.
func FormatModuleSegments(segs []string) string {
	parts := make([]string, len(segs))
	for i, s := range segs {
		if needsGuillemets(s) {
			parts[i] = "«" + s + "»"
		} else {
			parts[i] = s
		}
	}
	return strings.Join(parts, ".")
}

func needsGuillemets(seg string) bool {
	for _, r := range seg {
		if r == '.' || unicode.IsSpace(r) {
			return true
		}
	}
	return false
}

// SlashPathToModule converts a slash-separated relative file path without extension to a Lean
// module name.
func SlashPathToModule(slashNoExt string) string {
	return FormatModuleSegments(strings.Split(slashNoExt, "/"))
}

func isIdentRune(r rune) bool {
	return r == '_' || r == '\'' || r == '!' || r == '?' || unicode.IsLetter(r) || unicode.IsNumber(r) ||
		(0x2100 <= r && r <= 0x214f)
}

func isHashCmdRune(r rune) bool {
	return r == '_' || unicode.IsLetter(r)
}

func scanHashCmdEnd(s string, start int) int {
	if start < 0 || start >= len(s) || s[start] != '#' {
		return start
	}
	rem := s[start:]
	switch {
	case strings.HasPrefix(rem, "#eval!"):
		return start + len("#eval!")
	case strings.HasPrefix(rem, "#eval"):
		return start + len("#eval")
	case strings.HasPrefix(rem, "#guard") && (len(rem) == len("#guard") || rem[len("#guard")] != '_'):
		return start + len("#guard")
	}
	end := start + 1
	for end < len(s) {
		r, sz := utf8.DecodeRuneInString(s[end:])
		if !isHashCmdRune(r) {
			break
		}
		end += sz
	}
	if end == start+1 {
		return start
	}
	return end
}

func isEvalHashCmd(tok string) bool {
	return tok == "#eval" || tok == "#eval!" || tok == "#guard"
}

func containsEvalHashCmd(s string) bool {
	for i := 0; i < len(s); {
		idx := strings.IndexByte(s[i:], '#')
		if idx < 0 {
			return false
		}
		start := i + idx
		if end := scanHashCmdEnd(s, start); end > start {
			if isEvalHashCmd(s[start:end]) {
				return true
			}
			i = end
		} else {
			i = start + 1
		}
	}
	return false
}

func hasEvalOrGuardPrefixAtEnd(s string, i int) bool {
	return strings.HasSuffix(s[:i], "#eval!") ||
		strings.HasSuffix(s[:i], "#eval") ||
		strings.HasSuffix(s[:i], "#guard")
}

func prevContinuesIdent(s string, i int) bool {
	if i <= 0 || hasEvalOrGuardPrefixAtEnd(s, i) {
		return false
	}
	r, _ := utf8.DecodeLastRuneInString(s[:i])
	if r == '.' {
		return true
	}
	if !isIdentRune(r) {
		return false
	}
	if r != '!' && r != '?' {
		return true
	}
	j := i
	for j > 0 && (s[j-1] == '!' || s[j-1] == '?') {
		j--
	}
	if j == 0 || hasEvalOrGuardPrefixAtEnd(s, j) {
		return false
	}
	pr, _ := utf8.DecodeLastRuneInString(s[:j])
	return isIdentRune(pr)
}

func nextContinuesIdent(s string, i int) bool {
	r, _ := utf8.DecodeRuneInString(s[i:])
	return r == '.' || isIdentRune(r)
}

func hasWordAt(s string, p int, kw string) bool {
	return strings.HasPrefix(s[p:], kw) && !nextContinuesIdent(s, p+len(kw))
}

func identEnd(s string, pos int, qualified bool) int {
	for i, r := range s[pos:] {
		if !isIdentRune(r) && !(qualified && r == '.') {
			return pos + i
		}
	}
	return len(s)
}

func readBareIdentEnd(s string, p int) int {
	if p >= len(s) || (s[p] >= '0' && s[p] <= '9') {
		return p
	}
	return identEnd(s, p, false)
}

func readBareIdent(s string, p int) string { return s[p:readBareIdentEnd(s, p)] }

func readQualIdent(s string, p int) string {
	return strings.TrimRight(s[p:identEnd(s, p, true)], ".")
}

func readUnwrappedIdent(s string, p int) string {
	var b strings.Builder
	for p < len(s) {
		if end, ok := ScanGuillemetEnd(s, p); ok {
			b.WriteString(strings.TrimSuffix(s[p+len("«"):end], "»"))
			p = end
		} else if end := identEnd(s, p, true); end > p {
			b.WriteString(s[p:end])
			p = end
		} else {
			break
		}
	}
	return strings.TrimRight(b.String(), ".")
}

// ScanCharLiteralEnd reports the end byte offset of a Lean character literal starting at s[i].
func ScanCharLiteralEnd(s string, i int) (int, bool) {
	if i < 0 || i >= len(s) || s[i] != '\'' || prevContinuesIdent(s, i) {
		return 0, false
	}
	if i+2 < len(s) && s[i+1] == '\\' {
		limit := min(len(s), i+12)
		for k := i + 3; k < limit && s[k] != '\n'; k++ {
			if s[k] == '\'' {
				return k + 1, true
			}
		}
		return 0, false
	}
	if i+1 < len(s) && s[i+1] != '\'' && s[i+1] != '\\' && s[i+1] != '\n' {
		_, sz := utf8.DecodeRuneInString(s[i+1:])
		if sz > 0 && i+1+sz < len(s) && s[i+1+sz] == '\'' {
			return i + 1 + sz + 1, true
		}
	}
	return 0, false
}

// ScanRawStringEnd scans a Lean raw string literal (`r"..."` or `r#"..."#`) starting at s[i].
func ScanRawStringEnd(s string, i int) (openQuote, closeQuote, end int, ok bool) {
	if i < 0 || i >= len(s) || s[i] != 'r' || prevContinuesIdent(s, i) || (i > 0 && s[i-1] == '`') {
		return 0, 0, 0, false
	}
	j := i + 1
	for j < len(s) && s[j] == '#' {
		j++
	}
	hashes := j - (i + 1)
	if j >= len(s) || s[j] != '"' {
		return 0, 0, 0, false
	}
	for k := j + 1; k < len(s); k++ {
		if s[k] == '"' {
			m := 0
			for m < hashes && k+1+m < len(s) && s[k+1+m] == '#' {
				m++
			}
			if m == hashes {
				return j, k, k + 1 + hashes, true
			}
		}
	}
	return j, len(s), len(s), true
}

// ScanGuillemetEnd reports the end byte offset of a Lean escaped identifier starting at s[i].
func ScanGuillemetEnd(s string, i int) (int, bool) {
	const open, closeMark = "\u00ab", "\u00bb"
	if i >= 0 && i < len(s) && strings.HasPrefix(s[i:], open) {
		start := i + len(open)
		if rel := strings.Index(s[start:], closeMark); rel >= 0 {
			return start + rel + len(closeMark), true
		}
		return len(s), true
	}
	return 0, false
}

// IsInterpStringStart reports whether the '"' at s[quoteIdx] opens an interpolated string (`s!"..."`).
func IsInterpStringStart(s string, quoteIdx int) bool {
	if quoteIdx < 2 || quoteIdx >= len(s) || s[quoteIdx] != '"' || s[quoteIdx-1] != '!' {
		return false
	}
	b := s[quoteIdx-2]
	return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || b == '_'
}

// StripCommentsPreserveLines removes `--` and nested `/- ... -/` comments while keeping line
// counts intact and skipping comments inside string, raw-string, and guillemet literals.
func StripCommentsPreserveLines(src []byte) string {
	if !bytes.Contains(src, []byte("--")) && !bytes.Contains(src, []byte("/-")) {
		return string(src)
	}
	var out strings.Builder
	out.Grow(len(src))
	stripLeanCode(string(src), 0, len(src), false, &out)
	return out.String()
}

func stripLeanCode(s string, i, limit int, stopAtRBrace bool, out *strings.Builder) int {
	braceDepth := 0
	runStart := i
	for i < limit {
		b := s[i]
		switch b {
		case '}':
			if stopAtRBrace {
				if braceDepth == 0 {
					out.WriteString(s[runStart:i])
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
				if _, _, end, ok := ScanRawStringEnd(s, i); ok {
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
			interp := IsInterpStringStart(s, i)
			i++
			for i < limit {
				c := s[i]
				if c == '\\' && i+1 < limit {
					i += 2
					continue
				}
				if interp && c == '{' {
					i++
					out.WriteString(s[runStart:i])
					i = stripLeanCode(s, i, limit, true, out)
					if i < limit && s[i] == '}' {
						out.WriteByte('}')
						i++
					}
					runStart = i
					continue
				}
				i++
				if c == '"' {
					break
				}
			}
		case '-':
			if i+1 < limit && s[i+1] == '-' {
				out.WriteString(s[runStart:i])
				i += 2
				for i < limit && s[i] != '\n' {
					i++
				}
				runStart = i
				continue
			}
			i++
		case '/':
			if i+1 < limit && s[i+1] == '-' {
				out.WriteString(s[runStart:i])
				depth := 1
				i += 2
				for i < limit && depth > 0 {
					c := s[i]
					if c == '\n' {
						out.WriteByte('\n')
						i++
						continue
					}
					if c == '/' && i+1 < limit && s[i+1] == '-' {
						depth++
						i += 2
						continue
					}
					if c == '-' && i+1 < limit && s[i+1] == '/' {
						depth--
						i += 2
						out.WriteByte(' ')
						continue
					}
					i++
				}
				runStart = i
				continue
			}
			i++
		default:
			i++
		}
	}
	out.WriteString(s[runStart:i])
	return i
}

// ParseLeanStringAt parses a Lean string literal starting at s[start] == '"'.
func ParseLeanStringAt(s string, start int) (string, int, bool) {
	if start >= len(s) || s[start] != '"' {
		return "", 0, false
	}
	var sb strings.Builder
	i := start + 1
	for i < len(s) {
		c := s[i]
		if c == '"' {
			return sb.String(), i + 1, true
		}
		if c == '\\' {
			i++
			if i >= len(s) {
				return "", 0, false
			}
			esc := s[i]
			i++
			switch esc {
			case 'n':
				sb.WriteByte('\n')
			case 'r':
				sb.WriteByte('\r')
			case 't':
				sb.WriteByte('\t')
			case '"':
				sb.WriteByte('"')
			case '\\':
				sb.WriteByte('\\')
			case '\'':
				sb.WriteByte('\'')
			case 'x':
				if i+2 > len(s) {
					return "", 0, false
				}
				v, err := strconv.ParseUint(s[i:i+2], 16, 8)
				if err != nil {
					return "", 0, false
				}
				sb.WriteRune(rune(v))
				i += 2
			case 'u':
				if i+4 > len(s) {
					return "", 0, false
				}
				v, err := strconv.ParseUint(s[i:i+4], 16, 32)
				if err != nil {
					return "", 0, false
				}
				sb.WriteRune(rune(v))
				i += 4
			case '\r':
				if i >= len(s) || s[i] != '\n' {
					sb.WriteByte(esc)
					continue
				}
				i++
				fallthrough
			case '\n':
				for i < len(s) && (s[i] == ' ' || s[i] == '\t') {
					i++
				}
			default:
				sb.WriteByte(esc)
			}
			continue
		}
		sb.WriteByte(c)
		i++
	}
	return "", 0, false
}
