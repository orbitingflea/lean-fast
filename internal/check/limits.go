package check

import (
	"context"
	"errors"
	"fmt"
	"math"
	"strings"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/lakefile"
	"github.com/orbitingflea/lean-fast/internal/tickets"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

const (
	mibBytes      = int64(1024 * 1024)
	maxAllowedMiB = math.MaxInt64 / mibBytes
)

type resolvedRamBudget struct {
	limits        abstract.HostLimits
	dynamicMult   float64
	claimMiB      abstract.MiB
	claimSource   string
	projConfigSet bool
	// hostRamLifted is true when memgated admits RAM, so host
	// max_total_ram_mib neither defaults nor bounds the per-file claim.
	hostRamLifted bool
}

// resolveRamBudget loads machine-wide host limits from <cacheDir>/host.json
// (with env fallbacks via internal/tickets) and resolves the effective per-file
// RAM claim using this strict precedence:
//  1. Explicit req.MaxRamPerFileMiB (> 0)
//  2. Project .proof-memory.json max_private_mb
//  3. Host limits.MaxTotalRamMiB (0 means unlimited; runs alone when host is limited)
//
// If host MaxTotalRamMiB > 0 and the resolved claim exceeds it, it fails fast
// with abstract.ErrTotalRamExceeded (Retryable: false). It never silently clamps.
// When hostRamLifted is true, step 3 and the host check are skipped and a
// zero claim is left for the caller to fill from memgated.
func resolveRamBudget(ctx context.Context, cacheDir, canonProj, canonSharedDeps string, reqMaxMiB abstract.MiB, hostRamLifted bool) (resolvedRamBudget, *abstract.Failure) {
	hostCfg, err := tickets.LoadHostConfigContext(ctx, cacheDir)
	if err != nil {
		if f := failureFromContext(ctx); f != nil {
			return resolvedRamBudget{}, f
		}
		if errors.Is(err, context.Canceled) {
			return resolvedRamBudget{}, makeFailure(abstract.ErrCanceled, false, "check canceled: %v", err)
		}
		if errors.Is(err, context.DeadlineExceeded) {
			return resolvedRamBudget{}, makeFailure(abstract.ErrTimedOut, true, "check timed out: %v", err)
		}
		if errors.Is(err, tickets.ErrInvalidInput) {
			return resolvedRamBudget{}, makeFailure(abstract.ErrInvalidInput, false, "%s", err.Error())
		}
		return resolvedRamBudget{}, makeFailure(abstract.ErrOther, false, "%s", err.Error())
	}
	limits := hostCfg.Limits
	if limits.MaxTotalRamMiB < 0 || int64(limits.MaxTotalRamMiB) > maxAllowedMiB {
		return resolvedRamBudget{}, makeFailure(abstract.ErrInvalidInput, false, "host max_total_ram_mib %d out of range", limits.MaxTotalRamMiB)
	}
	if limits.MaxCacheDiskMiB < 0 || int64(limits.MaxCacheDiskMiB) > maxAllowedMiB {
		return resolvedRamBudget{}, makeFailure(abstract.ErrInvalidInput, false, "host max_cache_disk_mib %d out of range", limits.MaxCacheDiskMiB)
	}

	// Validate .proof-memory.json eagerly even when caller overrides MaxRamPerFileMiB
	// or uses a separate cache limit, matching workspace discovery validation.
	projRoot, _, _ := lakefile.FindLakeProjectRoot(canonProj)
	commondirDonor := workspace.DetectGitWorktreePrimaryRepo(canonProj)
	projDirs := make([]string, 0, 4)
	if projRoot != "" {
		projDirs = append(projDirs, projRoot)
	}
	projDirs = append(projDirs, canonProj)
	if commondirDonor != "" {
		projDirs = append(projDirs, commondirDonor)
	}
	projCfg, cfgPath, cfgErr := workspace.LoadProjectConfig(projDirs...)
	if cfgErr != nil {
		return resolvedRamBudget{}, makeFailure(abstract.ErrInvalidInput, false, "invalid project config: %v", cfgErr)
	}
	if cfgPath == "" && canonSharedDeps != "" && sharedDepsSharesProject(projRoot, canonSharedDeps) {
		projCfg, cfgPath, cfgErr = workspace.LoadProjectConfig(canonSharedDeps)
		if cfgErr != nil {
			return resolvedRamBudget{}, makeFailure(abstract.ErrInvalidInput, false, "invalid shared deps project config: %v", cfgErr)
		}
	}
	if projCfg.MaxInstanceMB > maxAllowedMiB {
		return resolvedRamBudget{}, makeFailure(abstract.ErrInvalidInput, false, "project max_private_mb %d overflows byte limit", projCfg.MaxInstanceMB)
	}

	res := resolvedRamBudget{
		limits:        limits,
		dynamicMult:   hostCfg.DynamicRamMultiplier,
		projConfigSet: cfgPath != "",
		hostRamLifted: hostRamLifted,
	}
	switch {
	case reqMaxMiB > 0:
		res.claimMiB = reqMaxMiB
		res.claimSource = "request max_ram_per_file_mib"
	case projCfg.MaxInstanceMB > 0:
		res.claimMiB = abstract.MiB(projCfg.MaxInstanceMB)
		res.claimSource = workspace.ProjectConfigFileName
	case limits.MaxTotalRamMiB > 0 && !hostRamLifted:
		res.claimMiB = limits.MaxTotalRamMiB
		res.claimSource = "host max_total_ram_mib"
	default:
		res.claimMiB = 0
		res.claimSource = "unlimited"
	}

	if !hostRamLifted {
		if f := checkClaimAgainstHostTotal(res.claimMiB, res.claimSource, limits.MaxTotalRamMiB); f != nil {
			return resolvedRamBudget{}, f
		}
	}
	return res, nil
}

func checkClaimAgainstHostTotal(claimMiB abstract.MiB, source string, hostMaxMiB abstract.MiB) *abstract.Failure {
	if hostMaxMiB > 0 && claimMiB > hostMaxMiB {
		return makeFailure(
			abstract.ErrTotalRamExceeded,
			false,
			"per-file RAM claim %d MiB (%s) exceeds host max_total_ram_mib %d MiB",
			claimMiB, source, hostMaxMiB,
		)
	}
	return nil
}

// refinePerFileLimit re-checks a layout-discovered .proof-memory.json
// against host MaxTotalRamMiB when no explicit caller request was given and
// no local project config existed prior to dynamic donor resolution.
func refinePerFileLimit(reqMaxMiB abstract.MiB, budget resolvedRamBudget, layout *workspace.ProjectLayout) (int64, *abstract.Failure) {
	effMiB := budget.claimMiB
	if reqMaxMiB == 0 && !budget.projConfigSet && layout != nil && layout.MaxInstanceMB > 0 {
		if layout.MaxInstanceMB > maxAllowedMiB {
			return 0, makeFailure(abstract.ErrInvalidInput, false, "project max_private_mb %d overflows byte limit", layout.MaxInstanceMB)
		}
		cand := abstract.MiB(layout.MaxInstanceMB)
		if !budget.hostRamLifted {
			if f := checkClaimAgainstHostTotal(cand, workspace.ProjectConfigFileName, budget.limits.MaxTotalRamMiB); f != nil {
				return 0, f
			}
		}
		effMiB = cand
	}
	if effMiB <= 0 {
		return 0, nil
	}
	return int64(effMiB) * mibBytes, nil
}

// sharedDepsSharesProject reports whether sharedDeps is eligible to supply
// .proof-memory.json prior to full dynamic Lakefile evaluation (zero subprocess).
func sharedDepsSharesProject(projRoot, sharedDeps string) bool {
	if strings.TrimSpace(sharedDeps) == "" {
		return false
	}
	if strings.TrimSpace(projRoot) == "" {
		return true
	}
	pCfg, pErr := lakefile.LoadDeclarative(projRoot)
	if pErr != nil || pCfg == nil || strings.TrimSpace(pCfg.PkgName) == "" {
		return false
	}
	dCfg, dErr := lakefile.LoadDeclarative(sharedDeps)
	if dErr != nil || dCfg == nil || strings.TrimSpace(dCfg.PkgName) == "" {
		return false
	}
	return strings.EqualFold(strings.TrimSpace(pCfg.PkgName), strings.TrimSpace(dCfg.PkgName))
}

func bytesToMiB(n int64) abstract.MiB { return abstract.MiB(fsutil.BytesToMiBCeil(n)) }

func makeFailure(kind abstract.ErrorKind, retryable bool, format string, args ...any) *abstract.Failure {
	return &abstract.Failure{
		Kind:      kind,
		Message:   fmt.Sprintf(format, args...),
		Retryable: retryable,
	}
}
