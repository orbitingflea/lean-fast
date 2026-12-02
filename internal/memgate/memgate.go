// Package memgate provides an optional Linux client for memgated, a same-user
// FIFO memory admission daemon shared across tools on one machine.
//
// Callers use Discover to probe for a live memgated socket and systemd user
// scope support, falling back to local <cacheDir>/tickets admission when nil.
package memgate

import (
	"crypto/rand"
	"encoding/hex"
	"fmt"
	"math"
	"os"
	"time"
)

const (
	// EnvToggle disables discovery when set to 0, false, off, or no.
	EnvToggle = "LEAN_FAST_MEMGATE"
	// EnvSocket overrides the memgated socket path.
	EnvSocket = "MEMGATED_SOCKET"
	// EnvJob names the memgate.slice scope unit a process runs in.
	EnvJob = "MEMRUN_JOB"
	// Slice is the systemd user slice that holds memgate-admitted scopes.
	Slice = "memgate.slice"
	// MinClaim is the smallest claim memgated accepts.
	MinClaim int64 = 16 << 20

	unitPrefix   = "lean-fast-"
	probeTimeout = 500 * time.Millisecond
	statusWait   = 2 * time.Second
)

// Budget is the memgated status reply in bytes.
type Budget struct {
	MemTotal     int64 `json:"mem_total"`
	MemAvailable int64 `json:"mem_available"`
	Reserve      int64 `json:"reserve"`
	MaxClaim     int64 `json:"max_claim"`
	UnusedClaims int64 `json:"unused_claims"`
}

// NewUnitName returns a fresh scope unit name lean-fast-<pid>-<8hex>.scope.
func NewUnitName() string {
	var b [4]byte
	if _, err := rand.Read(b[:]); err != nil {
		n := uint32(time.Now().UnixNano())
		b = [4]byte{byte(n >> 24), byte(n >> 16), byte(n >> 8), byte(n)}
	}
	return fmt.Sprintf("%s%d-%s.scope", unitPrefix, os.Getpid(), hex.EncodeToString(b[:]))
}

// DefaultCapMiB returns a whole-MiB default cap at 90% of memgated's current
// max_claim (at least MinClaim), leaving headroom so live MemAvailable jitter
// between status and claim does not trigger a non-retryable refusal.
func DefaultCapMiB(b Budget) int64 {
	return max(MinClaim, b.MaxClaim/10*9) >> 20
}

// normalizeClaim raises claimBytes to MinClaim and rounds it up to a page.
func normalizeClaim(claimBytes int64) int64 {
	page := int64(os.Getpagesize())
	if page <= 0 {
		page = 4096
	}
	c := max(claimBytes, MinClaim)
	if r := c % page; r != 0 {
		if c > math.MaxInt64-page {
			return c - r
		}
		c += page - r
	}
	return c
}
