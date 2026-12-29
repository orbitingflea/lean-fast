//go:build !unix

package store

import (
	"context"
	"os"
)

func lockCacheDir(ctx context.Context, cacheDir string, _ bool) (*os.File, error) {
	if ctx != nil {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
	}
	return os.Open(cacheDir)
}
