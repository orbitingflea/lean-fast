//go:build unix && !linux

package runner

import (
	"context"
	"errors"
	"fmt"
	"runtime"

	"github.com/orbitingflea/lean-fast/abstract"
)

const defaultCgroupRoot = ""

func unsupportedMemoryCapMessage() string {
	return fmt.Sprintf("hard memory cap unavailable on %s: requires Linux systemd cgroup v2 user scope", runtime.GOOS)
}

func probeMemoryCapWithRoot(_ context.Context, _ []string, _ string) (scopeProbeInfo, error) {
	return scopeProbeInfo{}, errors.New(unsupportedMemoryCapMessage())
}

func runPlatform(ctx context.Context, p runParams) abstract.ExecResult {
	if p.maxRamMiB > 0 {
		return failedResult(exitCodeInfra, abstract.ErrMemoryCapMissing, unsupportedMemoryCapMessage(), false)
	}
	return runUncappedUnix(ctx, p)
}
