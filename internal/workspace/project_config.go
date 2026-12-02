package workspace

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
)

const (
	// ProjectConfigFileName is the tool-neutral per-project configuration file at a repository or donor root.
	ProjectConfigFileName = ".proof-memory.json"

	// minProjectMaxInstanceMB is the minimum valid `max_private_mb` value in `.proof-memory.json`.
	minProjectMaxInstanceMB = 64
)

// ProjectConfig holds per-project verification limits read from `.proof-memory.json`.
type ProjectConfig struct {
	MaxInstanceMB int64 `json:"max_private_mb"`
}

// LoadProjectConfig searches dirs in priority order for `.proof-memory.json`, validating JSON syntax,
// disallowing unknown fields and trailing tokens, and enforcing `max_private_mb >= 64`.
func LoadProjectConfig(dirs ...string) (ProjectConfig, string, error) {
	seen := make(map[string]bool, len(dirs))
	for _, dir := range dirs {
		trimmed := strings.TrimSpace(dir)
		if trimmed == "" {
			continue
		}
		cleanDir := filepath.Clean(trimmed)
		if seen[cleanDir] {
			continue
		}
		seen[cleanDir] = true

		cfgPath := filepath.Join(cleanDir, ProjectConfigFileName)
		st, err := os.Stat(cfgPath)
		if err != nil {
			if os.IsNotExist(err) {
				continue
			}
			return ProjectConfig{}, cfgPath, fmt.Errorf("read %s: %w", cfgPath, err)
		}
		if st.IsDir() {
			return ProjectConfig{}, cfgPath, fmt.Errorf("invalid %s: path is a directory", cfgPath)
		}

		data, err := os.ReadFile(cfgPath)
		if err != nil {
			return ProjectConfig{}, cfgPath, fmt.Errorf("read %s: %w", cfgPath, err)
		}
		var cfg ProjectConfig
		dec := json.NewDecoder(bytes.NewReader(data))
		dec.DisallowUnknownFields()
		if err := dec.Decode(&cfg); err != nil {
			return ProjectConfig{}, cfgPath, fmt.Errorf("parse %s: %w", cfgPath, err)
		}
		var trailing any
		if err := dec.Decode(&trailing); !errors.Is(err, io.EOF) {
			if err == nil {
				return ProjectConfig{}, cfgPath, fmt.Errorf("parse %s: unexpected trailing JSON data", cfgPath)
			}
			return ProjectConfig{}, cfgPath, fmt.Errorf("parse %s: %w", cfgPath, err)
		}
		if cfg.MaxInstanceMB < minProjectMaxInstanceMB {
			return ProjectConfig{}, cfgPath, fmt.Errorf("invalid %s: max_private_mb (%d) must be >= %d", cfgPath, cfg.MaxInstanceMB, minProjectMaxInstanceMB)
		}
		return cfg, cfgPath, nil
	}
	return ProjectConfig{}, "", nil
}
