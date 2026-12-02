//go:build unix && !linux

package runner

import (
	"context"

	"github.com/orbitingflea/lean-fast/abstract"
)

func runPlatform(ctx context.Context, p runParams) abstract.ExecResult {
	if p.maxRamMiB > 0 {
		return failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing, unsupportedMemoryCapMessage(), false)
	}
	return runUncappedUnix(ctx, p)
}
