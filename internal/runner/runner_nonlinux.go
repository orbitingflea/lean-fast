//go:build !linux

package runner

import (
	"context"
	"errors"
	"fmt"
	"runtime"
)

const defaultCgroupRoot = ""

func unsupportedMemoryCapMessage() string {
	return fmt.Sprintf("hard memory cap unavailable on %s: requires Linux systemd cgroup v2 user scope", runtime.GOOS)
}

func probeMemoryCapWithRoot(_ context.Context, _ []string, _ string) (string, error) {
	return "", errors.New(unsupportedMemoryCapMessage())
}

func killScopePlatform(_ context.Context, _ []string, _, _, _ string) error {
	return nil
}

func resetFailedScopePlatform(_ context.Context, _ []string, _ string) error {
	return nil
}
