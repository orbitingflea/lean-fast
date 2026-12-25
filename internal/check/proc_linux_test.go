//go:build linux

package check

import (
	"fmt"
	"os"
	"strings"
	"testing"
)

func isPIDAlive(pid int) bool {
	data, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid))
	if err != nil {
		return false
	}
	closeP := strings.LastIndexByte(string(data), ')')
	if closeP > 0 && closeP+2 < len(data) {
		state := strings.Fields(string(data[closeP+1:]))
		if len(state) > 0 && state[0] == "Z" {
			return false
		}
	}
	return true
}

func TestParseProcStatPGRP(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		line string
		want int
		ok   bool
	}{
		{
			name: "simple_comm",
			line: "1234 (lean-fast-worker) S 100 1234 100 0 -1",
			want: 1234,
			ok:   true,
		},
		{
			name: "comm_with_spaces_and_parens",
			line: "5678 (my (weird) proc ) name) R 42 555 42 0 -1",
			want: 555,
			ok:   true,
		},
		{
			name: "missing_close_paren",
			line: "1234 (broken",
			ok:   false,
		},
		{
			name: "too_few_fields",
			line: "1234 (ok) S 1",
			ok:   false,
		},
		{
			name: "non_positive_pgrp",
			line: "1234 (ok) S 1 0 1",
			ok:   false,
		},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			got, ok := parseProcStatPGRP(tc.line)
			if ok != tc.ok || got != tc.want {
				t.Fatalf("parseProcStatPGRP(%q) = (%d, %v), want (%d, %v)", tc.line, got, ok, tc.want, tc.ok)
			}
		})
	}
}

func TestReadProcStatusSelfAnon(t *testing.T) {
	t.Parallel()
	pid := os.Getpid()
	if _, ok := readProcStatusAnonBytes(pid); !ok {
		t.Fatalf("expected /proc/%d/status to be readable on Linux", pid)
	}
	if got := parseProcKBLine("RssAnon:\t  4096 kB\n"); got != 4096*1024 {
		t.Fatalf("parseProcKBLine = %d, want %d", got, 4096*1024)
	}
	if got := parseProcKBLine("RssAnon: -1 kB"); got != 0 {
		t.Fatalf("parseProcKBLine negative = %d, want 0", got)
	}
}
