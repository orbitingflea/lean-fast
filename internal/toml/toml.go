package toml

import (
	"bytes"
	"fmt"
	"math"
	"strconv"
	"strings"
	"time"
)

type parser struct {
	src []byte
	pos int
}

type tableNode struct {
	m               map[string]any
	sub             map[string]*tableNode
	arr             map[string][]*tableNode
	explicit        bool
	inline          bool
	definedByDotted bool
}

func newTableNode(explicit, inline, definedByDotted bool) *tableNode {
	return &tableNode{
		m:               make(map[string]any),
		sub:             make(map[string]*tableNode),
		arr:             make(map[string][]*tableNode),
		explicit:        explicit,
		inline:          inline,
		definedByDotted: definedByDotted,
	}
}

// ParseMap parses a TOML document into nested Go maps, slices, strings, booleans, int64/uint64,
// and float64 values. Used as the single TOML parser for `lakefile.toml` and `elan/settings.toml`.
func ParseMap(data []byte) (map[string]any, error) {
	b := bytes.TrimPrefix(data, []byte{0xEF, 0xBB, 0xBF})
	p := &parser{src: b}
	root := newTableNode(true, false, false)
	cur := root

	for {
		p.skipSpaceAndComments(true)
		if p.eof() {
			break
		}
		ch := p.src[p.pos]
		if ch == '[' {
			isArr := p.pos+1 < len(p.src) && p.src[p.pos+1] == '['
			if isArr {
				p.pos += 2
			} else {
				p.pos++
			}
			keys, err := p.parseKeyPath()
			if err != nil {
				return nil, err
			}
			p.skipInlineSpace()
			if isArr {
				if p.pos+1 >= len(p.src) || p.src[p.pos] != ']' || p.src[p.pos+1] != ']' {
					return nil, p.errf("expected ']]' closing array table")
				}
				p.pos += 2
				cur, err = ensureArrayTableTarget(root, keys)
				if err != nil {
					return nil, err
				}
			} else {
				if p.eof() || p.src[p.pos] != ']' {
					return nil, p.errf("expected ']' closing table")
				}
				p.pos++
				cur, err = ensureTableTarget(root, keys)
				if err != nil {
					return nil, err
				}
			}
			if err := p.consumeLineRemainder(); err != nil {
				return nil, err
			}
			continue
		}

		keys, err := p.parseKeyPath()
		if err != nil {
			return nil, err
		}
		p.skipInlineSpace()
		if p.eof() || p.src[p.pos] != '=' {
			return nil, p.errf("expected '=' after key %v", keys)
		}
		p.pos++
		p.skipInlineSpace()
		val, valNode, err := p.parseValue()
		if err != nil {
			return nil, err
		}
		if err := assignDottedKey(cur, keys, val, valNode); err != nil {
			return nil, err
		}
		if err := p.consumeLineRemainder(); err != nil {
			return nil, err
		}
	}
	return root.m, nil
}

func descendTableParents(root *tableNode, keys []string, forDotted bool) (*tableNode, error) {
	cur := root
	for _, k := range keys {
		if arr, ok := cur.arr[k]; ok {
			if forDotted {
				return nil, fmt.Errorf("cannot extend array table %q with dotted key", k)
			}
			if len(arr) == 0 {
				return nil, fmt.Errorf("empty array table %q", k)
			}
			cur = arr[len(arr)-1]
			continue
		}
		if sub, ok := cur.sub[k]; ok {
			if sub.inline {
				return nil, fmt.Errorf("cannot extend inline table %q", k)
			}
			if forDotted && sub.explicit {
				return nil, fmt.Errorf("cannot reopen explicit table %q with dotted key", k)
			}
			cur = sub
			continue
		}
		if _, exists := cur.m[k]; exists {
			return nil, fmt.Errorf("key %q conflicts with scalar", k)
		}
		next := newTableNode(false, false, forDotted)
		cur.m[k] = next.m
		cur.sub[k] = next
		cur = next
	}
	return cur, nil
}

func ensureTableTarget(root *tableNode, keys []string) (*tableNode, error) {
	parent, err := descendTableParents(root, keys[:len(keys)-1], false)
	if err != nil {
		return nil, err
	}
	last := keys[len(keys)-1]
	if sub, ok := parent.sub[last]; ok {
		if sub.explicit || sub.inline || sub.definedByDotted {
			return nil, fmt.Errorf("duplicate table %q", last)
		}
		sub.explicit = true
		return sub, nil
	}
	if _, exists := parent.m[last]; exists {
		return nil, fmt.Errorf("key %q conflicts with existing value", last)
	}
	next := newTableNode(true, false, false)
	parent.m[last] = next.m
	parent.sub[last] = next
	return next, nil
}

func ensureArrayTableTarget(root *tableNode, keys []string) (*tableNode, error) {
	parent, err := descendTableParents(root, keys[:len(keys)-1], false)
	if err != nil {
		return nil, err
	}
	last := keys[len(keys)-1]
	elem := newTableNode(true, false, false)
	if arr, ok := parent.arr[last]; ok {
		parent.arr[last] = append(arr, elem)
		parent.m[last] = append(parent.m[last].([]any), elem.m)
		return elem, nil
	}
	if _, exists := parent.m[last]; exists {
		return nil, fmt.Errorf("key %q already defined as non-array", last)
	}
	parent.arr[last] = []*tableNode{elem}
	parent.m[last] = []any{elem.m}
	return elem, nil
}

func assignDottedKey(dst *tableNode, keys []string, val any, valNode *tableNode) error {
	sub, err := descendTableParents(dst, keys[:len(keys)-1], true)
	if err != nil {
		return err
	}
	last := keys[len(keys)-1]
	if _, exists := sub.m[last]; exists {
		return fmt.Errorf("duplicate key %q", last)
	}
	sub.m[last] = val
	if valNode != nil {
		sub.sub[last] = valNode
	}
	return nil
}

func (p *parser) eof() bool { return p.pos >= len(p.src) }

func (p *parser) errf(format string, args ...any) error {
	line := 1 + bytes.Count(p.src[:p.pos], []byte{'\n'})
	return fmt.Errorf("line %d: %s", line, fmt.Sprintf(format, args...))
}

func (p *parser) skipInlineSpace() {
	for !p.eof() && (p.src[p.pos] == ' ' || p.src[p.pos] == '\t' || p.src[p.pos] == '\r') {
		p.pos++
	}
}

func (p *parser) skipSpaceAndComments(allowNewline bool) {
	for !p.eof() {
		c := p.src[p.pos]
		if c == ' ' || c == '\t' || c == '\r' || (allowNewline && c == '\n') {
			p.pos++
			continue
		}
		if c == '#' {
			for !p.eof() && p.src[p.pos] != '\n' {
				p.pos++
			}
			continue
		}
		break
	}
}

func (p *parser) consumeLineRemainder() error {
	p.skipInlineSpace()
	if !p.eof() && p.src[p.pos] == '#' {
		for !p.eof() && p.src[p.pos] != '\n' {
			p.pos++
		}
	}
	if p.eof() {
		return nil
	}
	if p.src[p.pos] == '\n' {
		p.pos++
		return nil
	}
	return p.errf("unexpected trailing character %q", p.src[p.pos])
}

func (p *parser) parseKeyPath() ([]string, error) {
	var keys []string
	for {
		p.skipInlineSpace()
		k, err := p.parseSingleKey()
		if err != nil {
			return nil, err
		}
		keys = append(keys, k)
		p.skipInlineSpace()
		if p.eof() || p.src[p.pos] != '.' {
			break
		}
		p.pos++
	}
	return keys, nil
}

func (p *parser) parseSingleKey() (string, error) {
	if p.eof() {
		return "", p.errf("unexpected EOF expecting key")
	}
	switch p.src[p.pos] {
	case '"':
		return p.parseBasicString()
	case '\'':
		return p.parseLiteralString()
	default:
		start := p.pos
		for !p.eof() {
			c := p.src[p.pos]
			if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' || c == '-' {
				p.pos++
			} else {
				break
			}
		}
		if p.pos == start {
			return "", p.errf("invalid bare key starting with %q", p.src[p.pos])
		}
		return string(p.src[start:p.pos]), nil
	}
}

func (p *parser) parseValue() (any, *tableNode, error) {
	if p.eof() {
		return nil, nil, p.errf("unexpected EOF expecting value")
	}
	switch p.src[p.pos] {
	case '"':
		s, err := p.parseBasicString()
		return s, nil, err
	case '\'':
		s, err := p.parseLiteralString()
		return s, nil, err
	case '[':
		p.pos++
		var arr []any
		for {
			p.skipSpaceAndComments(true)
			if p.eof() {
				return nil, nil, p.errf("unterminated array")
			}
			if p.src[p.pos] == ']' {
				p.pos++
				return arr, nil, nil
			}
			v, _, err := p.parseValue()
			if err != nil {
				return nil, nil, err
			}
			arr = append(arr, v)
			p.skipSpaceAndComments(true)
			if !p.eof() && p.src[p.pos] == ',' {
				p.pos++
				continue
			}
			p.skipSpaceAndComments(true)
			if !p.eof() && p.src[p.pos] == ']' {
				p.pos++
				return arr, nil, nil
			}
			return nil, nil, p.errf("expected ',' or ']' in array")
		}
	case '{':
		p.pos++
		tbl := newTableNode(false, true, false)
		for {
			p.skipSpaceAndComments(true)
			if p.eof() {
				return nil, nil, p.errf("unterminated inline table")
			}
			if p.src[p.pos] == '}' {
				p.pos++
				return tbl.m, tbl, nil
			}
			ks, err := p.parseKeyPath()
			if err != nil {
				return nil, nil, err
			}
			p.skipSpaceAndComments(true)
			if p.eof() || p.src[p.pos] != '=' {
				return nil, nil, p.errf("expected '=' in inline table")
			}
			p.pos++
			p.skipSpaceAndComments(true)
			v, vNode, err := p.parseValue()
			if err != nil {
				return nil, nil, err
			}
			if err := assignDottedKey(tbl, ks, v, vNode); err != nil {
				return nil, nil, err
			}
			p.skipSpaceAndComments(true)
			if !p.eof() && p.src[p.pos] == ',' {
				p.pos++
				continue
			}
			p.skipSpaceAndComments(true)
			if !p.eof() && p.src[p.pos] == '}' {
				p.pos++
				return tbl.m, tbl, nil
			}
			return nil, nil, p.errf("expected ',' or '}' in inline table")
		}
	default:
		start := p.pos
		for !p.eof() {
			c := p.src[p.pos]
			if c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == ',' || c == ']' || c == '}' || c == '#' {
				break
			}
			p.pos++
		}
		tok := string(p.src[start:p.pos])
		if tok == "" {
			return nil, nil, p.errf("expected value")
		}
		if tok == "true" {
			return true, nil, nil
		}
		if tok == "false" {
			return false, nil, nil
		}
		if iv, ok := parseTOMLInt(tok); ok {
			return iv, nil, nil
		}
		if fv, ok := parseTOMLFloat(tok); ok {
			return fv, nil, nil
		}
		if dt, ok := p.parseTOMLDateTime(tok); ok {
			return dt, nil, nil
		}
		return nil, nil, p.errf("invalid value %q", tok)
	}
}

func (p *parser) parseTOMLDateTime(tok string) (string, bool) {
	if isTOMLDate(tok) {
		if !p.eof() && p.src[p.pos] == ' ' {
			saved := p.pos
			p.pos++
			tStart := p.pos
			for !p.eof() {
				c := p.src[p.pos]
				if c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == ',' || c == ']' || c == '}' || c == '#' {
					break
				}
				p.pos++
			}
			tTok := string(p.src[tStart:p.pos])
			if isTOMLTimeOrOffset(tTok) {
				return tok + " " + tTok, true
			}
			p.pos = saved
		}
		return tok, true
	}
	if isTOMLDateTime(tok) || isTOMLLocalTime(tok) {
		return tok, true
	}
	return "", false
}

func isTOMLDate(s string) bool {
	if len(s) != 10 {
		return false
	}
	_, err := time.Parse("2006-01-02", s)
	return err == nil
}

func isTOMLLocalTime(s string) bool {
	if len(s) < 8 {
		return false
	}
	_, err := time.Parse("15:04:05.999999999", s)
	return err == nil
}

func isTOMLTimeOrOffset(s string) bool {
	if isTOMLLocalTime(s) {
		return true
	}
	norm := strings.Replace(s, "z", "Z", 1)
	_, err := time.Parse("2006-01-02T15:04:05.999999999Z07:00", "2000-01-01T"+norm)
	return err == nil
}

func isTOMLDateTime(s string) bool {
	if len(s) < 19 || (s[10] != 'T' && s[10] != 't') {
		return false
	}
	return isTOMLDate(s[:10]) && isTOMLTimeOrOffset(s[11:])
}

func validDigitRun(s string, isDigit func(byte) bool) bool {
	if len(s) == 0 || !isDigit(s[0]) || !isDigit(s[len(s)-1]) {
		return false
	}
	prevUnderscore := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c == '_' {
			if prevUnderscore {
				return false
			}
			prevUnderscore = true
			continue
		}
		if !isDigit(c) {
			return false
		}
		prevUnderscore = false
	}
	return true
}

func isDecDigit(c byte) bool { return c >= '0' && c <= '9' }
func isOctDigit(c byte) bool { return c >= '0' && c <= '7' }
func isBinDigit(c byte) bool { return c == '0' || c == '1' }
func isHexDigit(c byte) bool {
	return (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
}

func validDecimalIntPart(s string) bool {
	if s == "0" {
		return true
	}
	if len(s) == 0 || s[0] < '1' || s[0] > '9' {
		return false
	}
	return validDigitRun(s, isDecDigit)
}

func parseTOMLInt(tok string) (any, bool) {
	if len(tok) > 2 && tok[0] == '0' {
		var base int
		var isDig func(byte) bool
		switch tok[1] {
		case 'x':
			base, isDig = 16, isHexDigit
		case 'o':
			base, isDig = 8, isOctDigit
		case 'b':
			base, isDig = 2, isBinDigit
		}
		if base != 0 {
			digits := tok[2:]
			if !validDigitRun(digits, isDig) {
				return nil, false
			}
			iv, err := strconv.ParseInt(strings.ReplaceAll(digits, "_", ""), base, 64)
			if err != nil {
				return nil, false
			}
			return uint64(iv), true
		}
	}
	sign := ""
	rest := tok
	if len(rest) > 0 && (rest[0] == '+' || rest[0] == '-') {
		sign = rest[:1]
		rest = rest[1:]
	}
	if !validDecimalIntPart(rest) {
		return nil, false
	}
	iv, err := strconv.ParseInt(sign+strings.ReplaceAll(rest, "_", ""), 10, 64)
	if err != nil {
		return nil, false
	}
	if iv >= 0 {
		return uint64(iv), true
	}
	return iv, true
}

func parseTOMLFloat(tok string) (float64, bool) {
	switch tok {
	case "inf", "+inf":
		return math.Inf(1), true
	case "-inf":
		return math.Inf(-1), true
	case "nan", "+nan", "-nan":
		return math.NaN(), true
	}
	rest := tok
	if len(rest) > 0 && (rest[0] == '+' || rest[0] == '-') {
		rest = rest[1:]
	}
	expIdx := strings.IndexAny(rest, "eE")
	mantissa := rest
	if expIdx >= 0 {
		expPart := rest[expIdx+1:]
		if len(expPart) > 0 && (expPart[0] == '+' || expPart[0] == '-') {
			expPart = expPart[1:]
		}
		if !validDigitRun(expPart, isDecDigit) {
			return 0, false
		}
		mantissa = rest[:expIdx]
	}
	dotIdx := strings.IndexByte(mantissa, '.')
	if dotIdx < 0 && expIdx < 0 {
		return 0, false
	}
	if dotIdx >= 0 {
		if !validDecimalIntPart(mantissa[:dotIdx]) || !validDigitRun(mantissa[dotIdx+1:], isDecDigit) {
			return 0, false
		}
	} else if !validDecimalIntPart(mantissa) {
		return 0, false
	}
	fv, err := strconv.ParseFloat(strings.ReplaceAll(tok, "_", ""), 64)
	if err != nil {
		return 0, false
	}
	return fv, true
}

func (p *parser) parseBasicString() (string, error) {
	if bytes.HasPrefix(p.src[p.pos:], []byte(`"""`)) {
		p.pos += 3
		if !p.eof() && p.src[p.pos] == '\n' {
			p.pos++
		}
		var sb strings.Builder
		for !p.eof() {
			if bytes.HasPrefix(p.src[p.pos:], []byte(`"""`)) {
				p.pos += 3
				return sb.String(), nil
			}
			if p.src[p.pos] == '\\' {
				r, err := p.parseEscape()
				if err != nil {
					return "", err
				}
				sb.WriteString(r)
				continue
			}
			sb.WriteByte(p.src[p.pos])
			p.pos++
		}
		return "", p.errf("unterminated multiline string")
	}
	p.pos++
	var sb strings.Builder
	for !p.eof() {
		c := p.src[p.pos]
		if c == '"' {
			p.pos++
			return sb.String(), nil
		}
		if c == '\n' {
			return "", p.errf("newline in basic string")
		}
		if c == '\\' {
			r, err := p.parseEscape()
			if err != nil {
				return "", err
			}
			sb.WriteString(r)
			continue
		}
		sb.WriteByte(c)
		p.pos++
	}
	return "", p.errf("unterminated string")
}

func (p *parser) parseEscape() (string, error) {
	p.pos++
	if p.eof() {
		return "", p.errf("dangling escape")
	}
	c := p.src[p.pos]
	p.pos++
	switch c {
	case 'b':
		return "\b", nil
	case 't':
		return "\t", nil
	case 'n':
		return "\n", nil
	case 'f':
		return "\f", nil
	case 'r':
		return "\r", nil
	case '"':
		return `"`, nil
	case '\\':
		return `\`, nil
	case 'u', 'U':
		n := 4
		if c == 'U' {
			n = 8
		}
		if p.pos+n > len(p.src) {
			return "", p.errf("short unicode escape")
		}
		v, err := strconv.ParseUint(string(p.src[p.pos:p.pos+n]), 16, 32)
		if err != nil {
			return "", err
		}
		p.pos += n
		return string(rune(v)), nil
	case '\n', '\r', ' ', '\t':
		for !p.eof() && (p.src[p.pos] == ' ' || p.src[p.pos] == '\t' || p.src[p.pos] == '\r' || p.src[p.pos] == '\n') {
			p.pos++
		}
		return "", nil
	default:
		return string(c), nil
	}
}

func (p *parser) parseLiteralString() (string, error) {
	if bytes.HasPrefix(p.src[p.pos:], []byte(`'''`)) {
		p.pos += 3
		if !p.eof() && p.src[p.pos] == '\n' {
			p.pos++
		}
		idx := bytes.Index(p.src[p.pos:], []byte(`'''`))
		if idx < 0 {
			return "", p.errf("unterminated multiline literal string")
		}
		s := string(p.src[p.pos : p.pos+idx])
		p.pos += idx + 3
		return s, nil
	}
	p.pos++
	idx := bytes.IndexByte(p.src[p.pos:], '\'')
	if idx < 0 {
		return "", p.errf("unterminated literal string")
	}
	s := string(p.src[p.pos : p.pos+idx])
	p.pos += idx + 1
	return s, nil
}
