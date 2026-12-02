package workspace

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLoadProjectConfigValidationAndPriority(t *testing.T) {
	t.Run("missing_returns_zero", func(t *testing.T) {
		dir := t.TempDir()
		cfg, p, err := LoadProjectConfig(dir)
		if err != nil || cfg.MaxInstanceMB != 0 || p != "" {
			t.Fatalf("expected empty config when absent, got cfg=%+v path=%q err=%v", cfg, p, err)
		}
	})

	t.Run("valid_config_and_donor_fallback", func(t *testing.T) {
		wt := t.TempDir()
		donor := t.TempDir()
		if err := os.WriteFile(filepath.Join(donor, ProjectConfigFileName), []byte(`{"max_private_mb": 1024}`), 0o644); err != nil {
			t.Fatal(err)
		}
		cfg, p, err := LoadProjectConfig(wt, donor)
		if err != nil {
			t.Fatalf("LoadProjectConfig fallback: %v", err)
		}
		if cfg.MaxInstanceMB != 1024 || p != filepath.Join(donor, ProjectConfigFileName) {
			t.Fatalf("unexpected fallback result cfg=%+v path=%q", cfg, p)
		}

		if err := os.WriteFile(filepath.Join(wt, ProjectConfigFileName), []byte(`{"max_private_mb": 512}`), 0o644); err != nil {
			t.Fatal(err)
		}
		cfg, p, err = LoadProjectConfig(wt, donor)
		if err != nil || cfg.MaxInstanceMB != 512 || p != filepath.Join(wt, ProjectConfigFileName) {
			t.Fatalf("expected worktree override 512, got cfg=%+v path=%q err=%v", cfg, p, err)
		}
	})

	t.Run("fail_closed_invalid_cases", func(t *testing.T) {
		cases := map[string]string{
			"unknown_field":   `{"max_private_mb": 1024, "extra": true}`,
			"old_key_name":    `{"max_instance_mb": 1024}`,
			"too_small":       `{"max_private_mb": 63}`,
			"zero_or_missing": `{}`,
			"negative":        `{"max_private_mb": -1}`,
			"malformed_json":  `{"max_private_mb": `,
			"trailing_token":  `{"max_private_mb": 1024} {}`,
		}
		for name, raw := range cases {
			dir := t.TempDir()
			cfgPath := filepath.Join(dir, ProjectConfigFileName)
			if err := os.WriteFile(cfgPath, []byte(raw), 0o644); err != nil {
				t.Fatal(err)
			}
			_, _, err := LoadProjectConfig(dir)
			if err == nil || !strings.Contains(err.Error(), cfgPath) {
				t.Fatalf("case %s: expected error naming %s, got %v", name, cfgPath, err)
			}
		}
	})
}
