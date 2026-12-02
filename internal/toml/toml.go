package toml

import (
	"bytes"
	"fmt"
	"strconv"
	"strings"
)

type parser struct {
	src []byte
	pos int
}

// ParseMap parses a TOML document into nested Go maps, slices, strings, booleans, int64/uint64,
// and float64 values. Used as the single TOML parser for `lakefile.toml` and `elan/settings.toml`.
func ParseMap(data []byte) (map[string]any, error) {
	b := bytes.TrimPrefix(data, []byte{0xEF, 0xBB, 0xBF})
	p := &parser{src: b}
	root := make(map[string]any)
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
			p.consumeLineRemainder()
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
		val, err := p.parseValue()
		if err != nil {
			return nil, err
		}
		if err := assignDottedKey(cur, keys, val); err != nil {
			return nil, err
		}
		p.consumeLineRemainder()
	}
	return root, nil
}

func ensureTableTarget(root map[string]any, keys []string) (map[string]any, error) {
	cur := root
	for _, k := range keys {
		existing, ok := cur[k]
		if !ok {
			next := make(map[string]any)
			cur[k] = next
			cur = next
			continue
		}
		switch tv := existing.(type) {
		case map[string]any:
			cur = tv
		case []any:
			if len(tv) == 0 {
				return nil, fmt.Errorf("empty array table %q", k)
			}
			last, ok := tv[len(tv)-1].(map[string]any)
			if !ok {
				return nil, fmt.Errorf("non-table element in %q", k)
			}
			cur = last
		default:
			return nil, fmt.Errorf("key %q conflicts with scalar", k)
		}
	}
	return cur, nil
}

func ensureArrayTableTarget(root map[string]any, keys []string) (map[string]any, error) {
	parent, err := ensureTableTarget(root, keys[:len(keys)-1])
	if err != nil {
		return nil, err
	}
	last := keys[len(keys)-1]
	elem := make(map[string]any)
	if existing, ok := parent[last]; ok {
		arr, ok := existing.([]any)
		if !ok {
			return nil, fmt.Errorf("key %q already defined as non-array", last)
		}
		parent[last] = append(arr, elem)
	} else {
		parent[last] = []any{elem}
	}
	return elem, nil
}

func assignDottedKey(dst map[string]any, keys []string, val any) error {
	sub, err := ensureTableTarget(dst, keys[:len(keys)-1])
	if err != nil {
		return err
	}
	sub[keys[len(keys)-1]] = val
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

func (p *parser) consumeLineRemainder() {
	p.skipInlineSpace()
	if !p.eof() && p.src[p.pos] == '#' {
		for !p.eof() && p.src[p.pos] != '\n' {
			p.pos++
		}
	}
	if !p.eof() && p.src[p.pos] == '\n' {
		p.pos++
	}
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

func (p *parser) parseValue() (any, error) {
	if p.eof() {
		return nil, p.errf("unexpected EOF expecting value")
	}
	switch p.src[p.pos] {
	case '"':
		return p.parseBasicString()
	case '\'':
		return p.parseLiteralString()
	case '[':
		p.pos++
		var arr []any
		for {
			p.skipSpaceAndComments(true)
			if p.eof() {
				return nil, p.errf("unterminated array")
			}
			if p.src[p.pos] == ']' {
				p.pos++
				return arr, nil
			}
			v, err := p.parseValue()
			if err != nil {
				return nil, err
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
				return arr, nil
			}
			return nil, p.errf("expected ',' or ']' in array")
		}
	case '{':
		p.pos++
		tbl := make(map[string]any)
		for {
			p.skipSpaceAndComments(true)
			if p.eof() {
				return nil, p.errf("unterminated inline table")
			}
			if p.src[p.pos] == '}' {
				p.pos++
				return tbl, nil
			}
			ks, err := p.parseKeyPath()
			if err != nil {
				return nil, err
			}
			p.skipSpaceAndComments(true)
			if p.eof() || p.src[p.pos] != '=' {
				return nil, p.errf("expected '=' in inline table")
			}
			p.pos++
			p.skipSpaceAndComments(true)
			v, err := p.parseValue()
			if err != nil {
				return nil, err
			}
			if err := assignDottedKey(tbl, ks, v); err != nil {
				return nil, err
			}
			p.skipSpaceAndComments(true)
			if !p.eof() && p.src[p.pos] == ',' {
				p.pos++
				continue
			}
			p.skipSpaceAndComments(true)
			if !p.eof() && p.src[p.pos] == '}' {
				p.pos++
				return tbl, nil
			}
			return nil, p.errf("expected ',' or '}' in inline table")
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
		if tok == "true" {
			return true, nil
		}
		if tok == "false" {
			return false, nil
		}
		cleaned := strings.ReplaceAll(tok, "_", "")
		if iv, err := strconv.ParseInt(cleaned, 0, 64); err == nil {
			if iv >= 0 {
				return uint64(iv), nil
			}
			return iv, nil
		}
		if fv, err := strconv.ParseFloat(cleaned, 64); err == nil {
			return fv, nil
		}
		return tok, nil
	}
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
