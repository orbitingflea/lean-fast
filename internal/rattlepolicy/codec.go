//go:build linux && amd64

package rattlepolicy

import (
	"context"
	"encoding/hex"
	"fmt"
	"strconv"
	"strings"
)

func EncodeHexOrDash(b []byte) string {
	if len(b) == 0 {
		return "-"
	}
	return hex.EncodeToString(b)
}

func BoolArg(v bool) string {
	if v {
		return "1"
	}
	return "0"
}

func ParseBool(s string) (bool, error) {
	switch s {
	case "1":
		return true, nil
	case "0":
		return false, nil
	default:
		return false, fmt.Errorf("rattlepolicy: invalid bool token %q", s)
	}
}

func ParseOKFields(resp string, want int) ([]string, error) {
	fields := strings.Fields(resp)
	if len(fields) == 0 || fields[0] != "OK" || (want >= 0 && len(fields) != want+1) {
		return nil, fmt.Errorf("rattlepolicy: unexpected reply %q", resp)
	}
	return fields[1:], nil
}

// Query executes req via the verified Rattle policy worker, returning the reply
// tag (or "ERR <code>") and scanning reply fields into out pointers.
func Query(ctx context.Context, req string, out ...any) (string, error) {
	resp, err := Call(ctx, req)
	if err != nil {
		return "", err
	}
	fields := strings.Fields(resp)
	if len(fields) == 0 {
		return "", fmt.Errorf("rattlepolicy: empty reply")
	}
	tag := fields[0]
	if tag == "ERR" {
		if len(fields) > 1 {
			return "ERR " + fields[1], nil
		}
		return "ERR", nil
	}
	args := fields[1:]
	if len(args) == 0 && tag != "OK" {
		return tag, nil
	}
	if len(args) < len(out) {
		return "", fmt.Errorf("rattlepolicy: short reply %q", resp)
	}
	for i, dst := range out {
		switch p := dst.(type) {
		case *int64:
			v, perr := strconv.ParseInt(args[i], 10, 64)
			if perr != nil {
				return "", fmt.Errorf("rattlepolicy: bad int64 %q in %q", args[i], resp)
			}
			*p = v
		case *int:
			v, perr := strconv.Atoi(args[i])
			if perr != nil {
				return "", fmt.Errorf("rattlepolicy: bad int %q in %q", args[i], resp)
			}
			*p = v
		case *bool:
			v, perr := ParseBool(args[i])
			if perr != nil {
				return "", perr
			}
			*p = v
		case *string:
			*p = args[i]
		default:
			return "", fmt.Errorf("rattlepolicy: unsupported destination %T", dst)
		}
	}
	return tag, nil
}

// QueryOK executes req and requires an "OK" reply tag, returning an error on
// any "ERR" or unexpected reply tag so callers cannot silently use zero values.
func QueryOK(ctx context.Context, req string, out ...any) error {
	tag, err := Query(ctx, req, out...)
	if err != nil {
		return err
	}
	if tag != "OK" {
		return fmt.Errorf("rattlepolicy: %s", tag)
	}
	return nil
}
