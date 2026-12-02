//go:build linux

package memgate

import "context"

// ProbeScopeForTest runs the real systemd and cgroup probe.
func ProbeScopeForTest(ctx context.Context, env []string) (string, bool, error) {
	return probeScope(ctx, env)
}

// SetCgroupRootForTest points the cgroup v2 probe at dir.
func SetCgroupRootForTest(dir string) (restore func()) {
	prev := cgroupRoot
	cgroupRoot = dir
	return func() { cgroupRoot = prev }
}
