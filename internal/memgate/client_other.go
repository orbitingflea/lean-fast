//go:build !linux

package memgate

import (
	"context"
	"errors"
	"time"

	"github.com/orbitingflea/lean-fast/abstract"
)

var errUnsupported = errors.New("memgate: unsupported on this OS")

// Client is never constructed off Linux.
type Client struct{}

// Lease is never constructed off Linux.
type Lease struct{}

// Unit returns "".
func (l *Lease) Unit() string { return "" }

// Release does nothing.
func (l *Lease) Release() error { return nil }

// Discover always returns nil off Linux.
func Discover(context.Context, []string) *Client { return nil }

// InJob always reports false off Linux.
func InJob([]string) bool { return false }

// Status always fails off Linux.
func (c *Client) Status(context.Context) (Budget, error) { return Budget{}, errUnsupported }

// Claim always fails off Linux.
func (c *Client) Claim(ctx context.Context, claimBytes int64, maxWait time.Duration, name string) (*Lease, time.Duration, *abstract.Failure) {
	return c.ClaimUnit(ctx, "", claimBytes, maxWait, name)
}

// ClaimUnit always fails off Linux.
func (c *Client) ClaimUnit(context.Context, string, int64, time.Duration, string) (*Lease, time.Duration, *abstract.Failure) {
	return nil, 0, &abstract.Failure{Kind: abstract.ErrOther, Message: errUnsupported.Error()}
}

// WrapUncappedScope returns bin, args, and env unchanged off Linux.
func (c *Client) WrapUncappedScope(_, bin string, args, env []string) (string, []string, []string) {
	return bin, args, env
}

// SetScopeProbeForTest does nothing off Linux.
func SetScopeProbeForTest(string, bool) (restore func()) { return func() {} }

// SetSelfCgroupFileForTest does nothing off Linux.
func SetSelfCgroupFileForTest(string) (restore func()) { return func() {} }
