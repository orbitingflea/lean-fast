package main

import (
	"encoding/json"
	"fmt"
	"io"
	"strings"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

type failureJSON struct {
	Kind      abstract.ErrorKind `json:"kind"`
	Message   string             `json:"message"`
	Retryable bool               `json:"retryable"`
}

type errorResultJSON struct {
	Failure *failureJSON `json:"failure"`
}

type diagnosticJSON struct {
	File     string            `json:"file"`
	Line     int               `json:"line"`
	Col      int               `json:"col"`
	Severity abstract.Severity `json:"severity"`
	IsSorry  bool              `json:"is_sorry"`
	Message  string            `json:"message"`
}

type moduleResultJSON struct {
	Module         string           `json:"module"`
	File           string           `json:"file"`
	Passed         bool             `json:"passed"`
	Skipped        bool             `json:"skipped"`
	ModuleCacheHit bool             `json:"module_cache_hit"`
	TheoremsTotal  int              `json:"theorems_total"`
	TheoremsReused int              `json:"theorems_reused"`
	PeakRamMiB     int64            `json:"peak_ram_mib"`
	ElapsedMS      int64            `json:"elapsed_ms"`
	Diagnostics    []diagnosticJSON `json:"diagnostics"`
	Failure        *failureJSON     `json:"failure,omitempty"`
}

type checkResultJSON struct {
	Passed          bool               `json:"passed"`
	Modules         []moduleResultJSON `json:"modules"`
	QueueWaitMS     int64              `json:"queue_wait_ms"`
	TotalElapsedMS  int64              `json:"total_elapsed_ms"`
	EvictedUnder24h int                `json:"evicted_under_24h"`
	Failure         *failureJSON       `json:"failure,omitempty"`
}

type execResultJSON struct {
	ExitCode    int          `json:"exit_code"`
	PeakRamMiB  int64        `json:"peak_ram_mib"`
	QueueWaitMS int64        `json:"queue_wait_ms"`
	ElapsedMS   int64        `json:"elapsed_ms"`
	Stdout      string       `json:"stdout"`
	Stderr      string       `json:"stderr"`
	Failure     *failureJSON `json:"failure,omitempty"`
}

type fetchDepsResultJSON struct {
	DependencyRoots  []string     `json:"dependency_roots"`
	UncachedPackages []string     `json:"uncached_packages"`
	ReclaimedMiB     int64        `json:"reclaimed_mib"`
	ElapsedMS        int64        `json:"elapsed_ms"`
	Failure          *failureJSON `json:"failure,omitempty"`
}

type hostLimitsJSON struct {
	MaxCacheDiskMiB     int64 `json:"max_cache_disk_mib"`
	MaxTotalRamMiB      int64 `json:"max_total_ram_mib"`
	MaxConcurrentChecks int   `json:"max_concurrent_checks"`
}

type statusResultJSON struct {
	ActiveChecks    int            `json:"active_checks"`
	ActiveExecs     int            `json:"active_execs"`
	ReservedRamMiB  int64          `json:"reserved_ram_mib"`
	ExclusiveActive bool           `json:"exclusive_active"`
	Limits          hostLimitsJSON `json:"limits"`
	CacheDiskMiB    int64          `json:"cache_disk_mib"`
	DepCacheDiskMiB int64          `json:"dep_cache_disk_mib"`
	CachedModules   int            `json:"cached_modules"`
	CachedProofs    int            `json:"cached_proofs"`
	EvictedTotal    int            `json:"evicted_total"`
	EvictedUnder24h int            `json:"evicted_under_24h"`
	Failure         *failureJSON   `json:"failure,omitempty"`
}

type cleanResultJSON struct {
	ReclaimedMiB int64        `json:"reclaimed_mib"`
	FilesRemoved int          `json:"files_removed"`
	Failure      *failureJSON `json:"failure,omitempty"`
}

func toFailureJSON(f *abstract.Failure) *failureJSON {
	if f == nil {
		return nil
	}
	return &failureJSON{
		Kind:      f.Kind,
		Message:   f.Message,
		Retryable: f.Retryable,
	}
}

func durationMS(d time.Duration) int64 {
	if d <= 0 {
		return 0
	}
	return d.Milliseconds()
}

func writeJSON(w io.Writer, v any) {
	enc := json.NewEncoder(w)
	enc.SetEscapeHTML(false)
	_ = enc.Encode(v)
}

func emitUsageError(asJSON bool, stdout, stderr io.Writer, msg string) int {
	if asJSON {
		writeJSON(stdout, errorResultJSON{
			Failure: &failureJSON{
				Kind:      abstract.ErrInvalidInput,
				Message:   msg,
				Retryable: false,
			},
		})
		return 2
	}
	_, _ = fmt.Fprintf(stderr, "lean-fast: %s\n", msg)
	return 2
}

func exitCodeForFailure(f *abstract.Failure) int {
	if f == nil {
		return 0
	}
	if f.Kind == abstract.ErrCanceled {
		return 130
	}
	return 2
}

func normalizeChildExitCode(code int) int {
	if code >= 0 && code <= 255 {
		return code
	}
	masked := code & 0xff
	if masked == 0 {
		return 1
	}
	return masked
}

func writeCheckJSON(w io.Writer, res abstract.CheckResult) {
	mods := make([]moduleResultJSON, len(res.Modules))
	for i, m := range res.Modules {
		diags := make([]diagnosticJSON, len(m.Diagnostics))
		for j, d := range m.Diagnostics {
			diags[j] = diagnosticJSON{
				File:     string(d.File),
				Line:     d.Line,
				Col:      d.Col,
				Severity: d.Severity,
				IsSorry:  d.IsSorry,
				Message:  d.Message,
			}
		}
		mods[i] = moduleResultJSON{
			Module:         string(m.Module),
			File:           string(m.File),
			Passed:         m.Passed,
			Skipped:        m.Skipped,
			ModuleCacheHit: m.ModuleCacheHit,
			TheoremsTotal:  m.TheoremsTotal,
			TheoremsReused: m.TheoremsReused,
			PeakRamMiB:     int64(m.PeakRamMiB),
			ElapsedMS:      durationMS(m.Elapsed),
			Diagnostics:    diags,
			Failure:        toFailureJSON(m.Failure),
		}
	}
	writeJSON(w, checkResultJSON{
		Passed:          res.Passed,
		Modules:         mods,
		QueueWaitMS:     durationMS(res.QueueWait),
		TotalElapsedMS:  durationMS(res.TotalElapsed),
		EvictedUnder24h: res.EvictedUnder24h,
		Failure:         toFailureJSON(res.Failure),
	})
}

func writeCheckHuman(stdout, stderr io.Writer, res abstract.CheckResult) {
	var hits, failed, skipped, reused, total int
	for _, m := range res.Modules {
		if m.Skipped {
			skipped++
			continue
		}
		if m.ModuleCacheHit {
			hits++
		}
		if !m.Passed {
			failed++
		}
		reused += m.TheoremsReused
		total += m.TheoremsTotal
		for _, d := range m.Diagnostics {
			file := string(d.File)
			if file == "" {
				file = string(m.File)
			}
			_, _ = fmt.Fprintf(stderr, "%s:%d:%d: %s: %s\n", file, d.Line, d.Col, d.Severity, d.Message)
		}
	}
	if res.EvictedUnder24h > 0 {
		_, _ = fmt.Fprintf(stderr,
			"lean-fast: warning: %d cache entry(s) evicted within 24h; max_cache_disk_mib in host.json may be too small\n",
			res.EvictedUnder24h)
	}
	if skipped > 0 {
		_, _ = fmt.Fprintf(stderr, "lean-fast: skipped %d module(s) because an upstream dependency failed\n", skipped)
	}
	if res.Failure != nil {
		_, _ = fmt.Fprintf(stderr, "lean-fast: check failed [%s]: %s\n", res.Failure.Kind, res.Failure.Message)
		return
	}
	elapsed := res.TotalElapsed.Round(time.Millisecond)
	if res.Passed {
		_, _ = fmt.Fprintf(stdout, "ok: %d module(s) checked (%d cached, %d/%d theorems reused, %s)\n",
			len(res.Modules), hits, reused, total, elapsed)
		return
	}
	_, _ = fmt.Fprintf(stderr, "fail: %d/%d module(s) failed (%s)\n", failed, len(res.Modules)-skipped, elapsed)
}

func writeExecJSON(w io.Writer, res abstract.ExecResult) {
	writeJSON(w, execResultJSON{
		ExitCode:    res.ExitCode,
		PeakRamMiB:  int64(res.PeakRamMiB),
		QueueWaitMS: durationMS(res.QueueWait),
		ElapsedMS:   durationMS(res.Elapsed),
		Stdout:      string(res.Stdout),
		Stderr:      string(res.Stderr),
		Failure:     toFailureJSON(res.Failure),
	})
}

func writeExecHuman(stdout, stderr io.Writer, captured bool, res abstract.ExecResult) {
	if captured {
		if len(res.Stdout) > 0 {
			_, _ = stdout.Write(res.Stdout)
		}
		if len(res.Stderr) > 0 {
			_, _ = stderr.Write(res.Stderr)
		}
	}
	if res.Failure != nil {
		_, _ = fmt.Fprintf(stderr, "lean-fast: exec failed [%s]: %s\n", res.Failure.Kind, res.Failure.Message)
	}
}

func writeFetchDepsJSON(w io.Writer, res abstract.FetchDepsResult) {
	roots := make([]string, len(res.DependencyRoots))
	for i, r := range res.DependencyRoots {
		roots[i] = string(r)
	}
	uncached := append([]string(nil), res.UncachedPackages...)
	if uncached == nil {
		uncached = []string{}
	}
	writeJSON(w, fetchDepsResultJSON{
		DependencyRoots:  roots,
		UncachedPackages: uncached,
		ReclaimedMiB:     int64(res.ReclaimedMiB),
		ElapsedMS:        durationMS(res.Elapsed),
		Failure:          toFailureJSON(res.Failure),
	})
}

func writeFetchDepsHuman(stdout, stderr io.Writer, dryRun bool, res abstract.FetchDepsResult) {
	if res.Failure != nil {
		_, _ = fmt.Fprintf(stderr, "lean-fast: fetch-deps failed [%s]: %s\n", res.Failure.Kind, res.Failure.Message)
		return
	}
	prefix := "ok"
	if dryRun {
		prefix = "dry-run"
	}
	roots := make([]string, len(res.DependencyRoots))
	for i, r := range res.DependencyRoots {
		roots[i] = string(r)
	}
	_, _ = fmt.Fprintf(stdout, "%s: %d dependency root(s), %d uncached package(s), reclaimed %d MiB (%s)\n",
		prefix, len(res.DependencyRoots), len(res.UncachedPackages), res.ReclaimedMiB, res.Elapsed.Round(time.Millisecond))
	if len(roots) > 0 {
		_, _ = fmt.Fprintf(stdout, "roots: %s\n", strings.Join(roots, ", "))
	}
	if len(res.UncachedPackages) > 0 {
		_, _ = fmt.Fprintf(stdout, "uncached: %s\n", strings.Join(res.UncachedPackages, ", "))
	}
}

func writeStatusJSON(w io.Writer, res abstract.StatusResult) {
	writeJSON(w, statusResultJSON{
		ActiveChecks:    res.ActiveChecks,
		ActiveExecs:     res.ActiveExecs,
		ReservedRamMiB:  int64(res.ReservedRamMiB),
		ExclusiveActive: res.ExclusiveActive,
		Limits: hostLimitsJSON{
			MaxCacheDiskMiB:     int64(res.Limits.MaxCacheDiskMiB),
			MaxTotalRamMiB:      int64(res.Limits.MaxTotalRamMiB),
			MaxConcurrentChecks: res.Limits.MaxConcurrentChecks,
		},
		CacheDiskMiB:    int64(res.CacheDiskMiB),
		DepCacheDiskMiB: int64(res.DepCacheDiskMiB),
		CachedModules:   res.CachedModules,
		CachedProofs:    res.CachedProofs,
		EvictedTotal:    res.EvictedTotal,
		EvictedUnder24h: res.EvictedUnder24h,
		Failure:         toFailureJSON(res.Failure),
	})
}

func writeStatusHuman(stdout, stderr io.Writer, res abstract.StatusResult) {
	if res.Failure != nil {
		_, _ = fmt.Fprintf(stderr, "lean-fast: status failed [%s]: %s\n", res.Failure.Kind, res.Failure.Message)
		return
	}
	_, _ = fmt.Fprintf(stdout, "active_checks: %d\n", res.ActiveChecks)
	_, _ = fmt.Fprintf(stdout, "active_execs: %d\n", res.ActiveExecs)
	_, _ = fmt.Fprintf(stdout, "reserved_ram_mib: %d\n", res.ReservedRamMiB)
	_, _ = fmt.Fprintf(stdout, "exclusive_active: %v\n", res.ExclusiveActive)
	_, _ = fmt.Fprintf(stdout, "limits: max_cache_disk_mib=%d max_total_ram_mib=%d max_concurrent_checks=%d\n",
		res.Limits.MaxCacheDiskMiB, res.Limits.MaxTotalRamMiB, res.Limits.MaxConcurrentChecks)
	_, _ = fmt.Fprintf(stdout, "cache_disk_mib: %d\n", res.CacheDiskMiB)
	_, _ = fmt.Fprintf(stdout, "dep_cache_disk_mib: %d\n", res.DepCacheDiskMiB)
	_, _ = fmt.Fprintf(stdout, "cached_modules: %d\n", res.CachedModules)
	_, _ = fmt.Fprintf(stdout, "cached_proofs: %d\n", res.CachedProofs)
	_, _ = fmt.Fprintf(stdout, "evicted_total: %d\n", res.EvictedTotal)
	_, _ = fmt.Fprintf(stdout, "evicted_under_24h: %d\n", res.EvictedUnder24h)
	if res.EvictedUnder24h > 0 {
		_, _ = fmt.Fprintf(stderr,
			"lean-fast: warning: %d cache entry(s) evicted within 24h; max_cache_disk_mib in host.json may be too small\n",
			res.EvictedUnder24h)
	}
}

func writeCleanJSON(w io.Writer, res abstract.CleanResult) {
	writeJSON(w, cleanResultJSON{
		ReclaimedMiB: int64(res.ReclaimedMiB),
		FilesRemoved: res.FilesRemoved,
		Failure:      toFailureJSON(res.Failure),
	})
}

func writeCleanHuman(stdout, stderr io.Writer, dryRun bool, res abstract.CleanResult) {
	if res.Failure != nil {
		if res.FilesRemoved > 0 {
			_, _ = fmt.Fprintf(stderr, "lean-fast: removed %d file(s), reclaimed %d MiB before failure\n", res.FilesRemoved, res.ReclaimedMiB)
		}
		_, _ = fmt.Fprintf(stderr, "lean-fast: clean failed [%s]: %s\n", res.Failure.Kind, res.Failure.Message)
		return
	}
	if dryRun {
		_, _ = fmt.Fprintf(stdout, "dry-run: would remove %d file(s), reclaim %d MiB\n", res.FilesRemoved, res.ReclaimedMiB)
		return
	}
	_, _ = fmt.Fprintf(stdout, "ok: removed %d file(s), reclaimed %d MiB\n", res.FilesRemoved, res.ReclaimedMiB)
}
