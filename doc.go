// Package leanfast provides the public entry points for checking Lean 4
// files and managing the shared verification cache without a background server.
//
// The package exports exactly five function variables matching the types
// declared in package abstract: Check, Exec, FetchDeps, Status, and Clean.
// Passing a nil context.Context returns an abstract.Failure with
// Kind == abstract.ErrInvalidInput across all five entry points.
package leanfast
