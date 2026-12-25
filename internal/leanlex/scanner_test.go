package leanlex

import (
	"testing"
	"unicode/utf8"
)

func TestParseLeanStringAtEscapes(t *testing.T) {
	valid := []struct {
		name string
		src  string
		want string
	}{
		{"basic_escapes", `"a\nb\rc\td\"\\'"`, "a\nb\rc\td\"\\'"},
		{"string_gap_lf", "\"hello\\\n    world\"", "helloworld"},
		{"string_gap_crlf", "\"hello\\\r\n\t  world\"", "helloworld"},
		{"hex_ascii", `"\x41"`, "A"},
		{"hex_high_utf8", `"\xe9"`, "\u00e9"},
		{"hex_0x80_utf8", `"\x80"`, "\u0080"},
		{"unicode_escape", `"\u03b1"`, "α"},
	}
	for _, tc := range valid {
		t.Run(tc.name, func(t *testing.T) {
			got, end, ok := ParseLeanStringAt(tc.src, 0)
			if !ok || end != len(tc.src) {
				t.Fatalf("ParseLeanStringAt(%q) = (%q, %d, %v), want ok end=%d", tc.src, got, end, ok, len(tc.src))
			}
			if !utf8.ValidString(got) || got != tc.want {
				t.Fatalf("ParseLeanStringAt(%q) = %q (%x), want %q (%x)", tc.src, got, []byte(got), tc.want, []byte(tc.want))
			}
		})
	}

	invalid := []struct {
		name string
		src  string
	}{
		{"unknown_escape_q", `"\q"`},
		{"unknown_escape_a", `"\a"`},
		{"unknown_escape_space", `"\ "`},
		{"string_gap_double_newline", "\"a\\\n\nb\""},
		{"truncated_hex", `"\x4"`},
		{"truncated_unicode", `"\u03b"`},
	}
	for _, tc := range invalid {
		t.Run(tc.name, func(t *testing.T) {
			if got, end, ok := ParseLeanStringAt(tc.src, 0); ok {
				t.Fatalf("ParseLeanStringAt(%q) = (%q, %d, true), want false", tc.src, got, end)
			}
		})
	}
}
