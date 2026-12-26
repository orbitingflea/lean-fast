package check

import (
	"context"
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strings"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

const (
	ramHistoryStampVersion = 3
	ramHistoryKeyPrefix    = "ram_peak:"
	dynamicRamFloorMiB     = abstract.MiB(256)
	dynamicRamDecayFactor  = 0.9
)

type ramHistoryPayload struct {
	V      int   `json:"v"`
	EstMiB int64 `json:"est_mib"`
}

func dynamicRamSizingSupported(o checkOptions) bool {
	return runtime.GOOS == "linux" || o.memSampleFn != nil
}

// moduleRamHistoryKey builds a worktree-invariant key shared across sibling
// checkouts of the same repository under the existing file_stamps table.
func moduleRamHistoryKey(layout *workspace.ProjectLayout, canonProj string, pm workspace.PlannedModule) string {
	projRoot := ""
	if layout != nil && layout.ProjectRoot != "" {
		projRoot = layout.ProjectRoot
	}
	if projRoot == "" {
		projRoot = canonProj
	}
	canonRoot := canonicalizePathBestEffort(projRoot)
	absFile := canonicalizePathBestEffort(pm.AbsFile)

	baseRoot := canonRoot
	relBase := canonRoot
	if wtRoot, isLinked := findGitCheckoutRoot(canonRoot); wtRoot != "" {
		relBase = wtRoot
		if isLinked {
			if primary := workspace.DetectGitWorktreePrimaryRepo(wtRoot); primary != "" {
				baseRoot = canonicalizePathBestEffort(primary)
			} else {
				baseRoot = wtRoot
			}
		} else {
			baseRoot = wtRoot
		}
	}
	projKey := workspace.WorktreeKey(baseRoot)

	rel := ""
	if relBase != "" && absFile != "" {
		if r, err := filepath.Rel(relBase, absFile); err == nil && workspace.IsCleanSubpath(r) {
			rel = filepath.ToSlash(filepath.Clean(r))
		}
	}
	if rel == "" && canonRoot != "" && absFile != "" {
		if r, err := filepath.Rel(canonRoot, absFile); err == nil && workspace.IsCleanSubpath(r) {
			rel = filepath.ToSlash(filepath.Clean(r))
		}
	}
	if rel == "" {
		rel = pm.Module
	}
	if rel == "" {
		return ""
	}
	return ramHistoryKeyPrefix + projKey + "/" + rel
}

func canonicalizePathBestEffort(p string) string {
	if p == "" {
		return ""
	}
	if realPath, err := toolchain.CanonicalPathAllowMissingTail(p); err == nil {
		return filepath.Clean(realPath)
	}
	return filepath.Clean(p)
}

// findGitCheckoutRoot walks upward from dir to find the enclosing git checkout
// root (the directory containing a .git file or directory) and reports whether
// it is a linked worktree (.git is a regular file).
func findGitCheckoutRoot(dir string) (root string, isLinked bool) {
	if dir == "" {
		return "", false
	}
	cur := filepath.Clean(dir)
	for {
		st, err := os.Lstat(filepath.Join(cur, ".git"))
		if err == nil {
			if st.Mode().IsRegular() {
				return cur, true
			}
			if st.IsDir() {
				return cur, false
			}
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return "", false
		}
		cur = parent
	}
}

func loadModuleRamEstimate(ctx context.Context, st *store.Store, key string) (abstract.MiB, bool) {
	if st == nil || key == "" || ctx.Err() != nil {
		return 0, false
	}
	rows, err := st.LoadFileStamps(ctx, []string{key})
	if err != nil {
		return 0, false
	}
	row, ok := rows[key]
	if !ok {
		return 0, false
	}
	return decodeRamHistoryJSON(row.ImportsJSON)
}

// recordModuleRamEstimate persists an updated peak RAM estimate for key.
// When allowDecay is true (normal worker completion), it applies fast-up,
// slow-down decay via nextRamEstimate. When allowDecay is false (RAM-killed
// incomplete run), it only initializes missing rows or raises a lower prior
// estimate so an aborted run never decays a higher historical peak.
func recordModuleRamEstimate(ctx context.Context, st *store.Store, key string, peakMiB abstract.MiB, allowDecay bool) bool {
	if st == nil || key == "" || peakMiB <= 0 || ctx.Err() != nil {
		return false
	}
	updated, err := st.UpdateFileStamp(ctx, key, func(cur store.FileStamp, exists bool) (store.FileStamp, bool, error) {
		next := peakMiB
		if exists {
			if prev, ok := decodeRamHistoryJSON(cur.ImportsJSON); ok && prev > 0 {
				if allowDecay {
					next = nextRamEstimate(prev, peakMiB)
				} else {
					if peakMiB <= prev {
						return store.FileStamp{}, false, nil
					}
					next = peakMiB
				}
			}
		}
		raw, err := json.Marshal(ramHistoryPayload{
			V:      ramHistoryStampVersion,
			EstMiB: int64(next),
		})
		if err != nil {
			return store.FileStamp{}, false, err
		}
		return store.FileStamp{
			Path:        key,
			SizeBytes:   int64(next),
			ImportsJSON: string(raw),
		}, true, nil
	})
	return err == nil && updated
}

func decodeRamHistoryJSON(raw string) (abstract.MiB, bool) {
	trimmed := strings.TrimSpace(raw)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		return 0, false
	}
	var p ramHistoryPayload
	if err := json.Unmarshal([]byte(trimmed), &p); err != nil {
		return 0, false
	}
	if p.V != ramHistoryStampVersion || p.EstMiB <= 0 || p.EstMiB > maxAllowedMiB {
		return 0, false
	}
	return abstract.MiB(p.EstMiB), true
}

// nextRamEstimate applies fast-up, slow-down asymmetric decay:
// est = max(sample, ceil(0.9 * prev)).
func nextRamEstimate(prev, sample abstract.MiB) abstract.MiB {
	if prev <= 0 {
		return sample
	}
	decayed := abstract.MiB(math.Ceil(float64(prev) * dynamicRamDecayFactor))
	if decayed >= prev && prev > 1 {
		decayed = prev - 1
	}
	if sample > decayed {
		return sample
	}
	return decayed
}

// computeDynamicClaimMiB returns min(max(256 MiB, ceil(mult * est)), fixedCapMiB).
// It never exceeds fixedCapMiB, and returns fixedCapMiB unchanged when dynamic
// sizing is disabled (mult <= 0), unsupported, or no prior estimate exists.
func computeDynamicClaimMiB(fixedCapMiB, estMiB abstract.MiB, mult float64, supported bool) (abstract.MiB, bool) {
	if !supported || mult <= 0 || fixedCapMiB <= 0 || estMiB <= 0 {
		return fixedCapMiB, false
	}
	scaledF := math.Ceil(float64(estMiB) * mult)
	var scaled abstract.MiB
	if math.IsNaN(scaledF) || math.IsInf(scaledF, 0) || scaledF >= float64(fixedCapMiB) {
		scaled = fixedCapMiB
	} else {
		scaled = abstract.MiB(scaledF)
	}
	if scaled < dynamicRamFloorMiB {
		scaled = dynamicRamFloorMiB
	}
	if scaled >= fixedCapMiB {
		return fixedCapMiB, false
	}
	return scaled, true
}

func cleanPartialEmittedArtifacts(emitBase string) {
	if emitBase == "" {
		return
	}
	stem := strings.TrimSuffix(emitBase, ".olean")
	for _, p := range []string{
		emitBase,
		emitBase + ".private",
		emitBase + ".server",
		stem + ".ir",
		stem + ".ir.sig",
	} {
		_ = os.Remove(p)
	}
	parent := filepath.Dir(emitBase)
	entries, err := os.ReadDir(parent)
	if err != nil {
		return
	}
	for _, ent := range entries {
		if strings.HasPrefix(ent.Name(), ".tmp.mod.") {
			_ = os.RemoveAll(filepath.Join(parent, ent.Name()))
		}
	}
}
