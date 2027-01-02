//go:build linux && amd64

package rattlepolicy

import (
	"bufio"
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"
	"unsafe"
)

//go:embed bin/lean_fast_policy_linux_amd64
var policyBinary []byte

//go:embed bin/lean_fast_policy_linux_amd64.sha256
var expectedSHA256 string

//go:embed bin/lean_fast_policy_linux_amd64.sources.sha256
var expectedSourcesSHA256 string

const (
	sysMemfdCreate     = 319
	mfdCloexec         = 0x0001
	mfdAllowSealing    = 0x0002
	mfdExec            = 0x0010
	fAddSeals          = 1033
	fSealAll           = 0x0001 | 0x0002 | 0x0004 | 0x0008
	maxLineBytes       = 4 << 20
	poolCapacity       = 8
	defaultCallTimeout = 5 * time.Second
)

var (
	memfdMu    sync.Mutex
	memfdFD    int = -1
	memfdPath  string
	workerSem  = make(chan struct{}, poolCapacity)
	workerPool = make(chan *worker, poolCapacity)
)

type worker struct {
	cmd       *exec.Cmd
	stdin     *os.File
	stdout    *os.File
	reader    *bufio.Reader
	killed    atomic.Bool
	closeOnce sync.Once
}

func binaryPath() (string, error) {
	memfdMu.Lock()
	defer memfdMu.Unlock()
	if memfdPath != "" {
		return memfdPath, nil
	}
	name := append([]byte("lean_fast_policy"), 0)
	// Request MFD_EXEC on Linux 6.3+ so hosts with vm.memfd_noexec=1 allow
	// executing the sealed memfd without writing to disk; fall back on older
	// kernels returning EINVAL.
	fd, _, errno := syscall.Syscall(
		sysMemfdCreate,
		uintptr(unsafe.Pointer(&name[0])),
		uintptr(mfdCloexec|mfdAllowSealing|mfdExec),
		0,
	)
	if errno == syscall.EINVAL {
		fd, _, errno = syscall.Syscall(
			sysMemfdCreate,
			uintptr(unsafe.Pointer(&name[0])),
			uintptr(mfdCloexec|mfdAllowSealing),
			0,
		)
	}
	if errno != 0 {
		return "", fmt.Errorf("rattlepolicy: memfd_create: %w", errno)
	}
	ifd := int(fd)
	written := 0
	for written < len(policyBinary) {
		n, err := syscall.Write(ifd, policyBinary[written:])
		if err == syscall.EINTR {
			continue
		}
		if err != nil {
			_ = syscall.Close(ifd)
			return "", fmt.Errorf("rattlepolicy: write memfd: %w", err)
		}
		written += n
	}
	_, _, sealErr := syscall.Syscall(syscall.SYS_FCNTL, fd, uintptr(fAddSeals), uintptr(fSealAll))
	if sealErr != 0 {
		_ = syscall.Close(ifd)
		return "", fmt.Errorf("rattlepolicy: seal memfd: %w", sealErr)
	}
	memfdFD = ifd
	memfdPath = "/proc/self/fd/" + strconv.Itoa(ifd)
	return memfdPath, nil
}

func startWorker() (*worker, error) {
	bin, err := binaryPath()
	if err != nil {
		return nil, err
	}
	inR, inW, err := os.Pipe()
	if err != nil {
		return nil, err
	}
	outR, outW, err := os.Pipe()
	if err != nil {
		_ = inR.Close()
		_ = inW.Close()
		return nil, err
	}
	cmd := exec.Command(bin)
	cmd.Stdin = inR
	cmd.Stdout = outW
	if err := cmd.Start(); err != nil {
		_ = inR.Close()
		_ = inW.Close()
		_ = outR.Close()
		_ = outW.Close()
		return nil, err
	}
	_ = inR.Close()
	_ = outW.Close()
	return &worker{
		cmd:    cmd,
		stdin:  inW,
		stdout: outR,
		reader: bufio.NewReaderSize(outR, 8192),
	}, nil
}

func (w *worker) roundTrip(req string) (string, error) {
	if _, err := io.WriteString(w.stdin, req+"\n"); err != nil {
		return "", fmt.Errorf("rattlepolicy: write command: %w", err)
	}
	line, err := w.reader.ReadString('\n')
	if err != nil {
		return "", fmt.Errorf("rattlepolicy: read reply: %w", err)
	}
	if len(line) > maxLineBytes {
		return "", errors.New("rattlepolicy: reply exceeded limit")
	}
	return strings.TrimRight(line, "\r\n"), nil
}

func (w *worker) kill() {
	w.killed.Store(true)
	if w.cmd.Process != nil {
		_ = w.cmd.Process.Kill()
	}
	_ = w.stdin.Close()
	_ = w.stdout.Close()
}

func (w *worker) close() {
	w.closeOnce.Do(func() {
		_ = w.stdin.Close()
		_ = w.stdout.Close()
		_ = w.cmd.Wait()
	})
}

// CloseIdle terminates and reaps all idle pooled policy workers so callers
// leave zero background subprocesses running after returning.
func CloseIdle() {
	for {
		select {
		case w := <-workerPool:
			w.close()
		default:
			return
		}
	}
}

// BinarySHA256 returns the actual and expected SHA-256 hex digests of the embedded binary.
func BinarySHA256() (actual, expected string) {
	sum := sha256.Sum256(policyBinary)
	return hex.EncodeToString(sum[:]), strings.TrimSpace(expectedSHA256)
}

// Call executes one stateless policy command against a bounded pool of verified
// Rattle workers, respecting ctx cancellation and a default per-call timeout.
func Call(ctx context.Context, req string) (string, error) {
	if strings.ContainsAny(req, "\r\n") {
		return "", errors.New("rattlepolicy: command must be single-line")
	}
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return "", err
	}
	callCtx := ctx
	var cancel context.CancelFunc
	if _, ok := ctx.Deadline(); !ok {
		callCtx, cancel = context.WithTimeout(ctx, defaultCallTimeout)
		defer cancel()
	}
	select {
	case workerSem <- struct{}{}:
	case <-callCtx.Done():
		return "", callCtx.Err()
	}
	defer func() { <-workerSem }()

	for attempt := range 2 {
		if err := callCtx.Err(); err != nil {
			return "", err
		}
		var w *worker
		var fromPool bool
		select {
		case w = <-workerPool:
			fromPool = true
		default:
			var err error
			if w, err = startWorker(); err != nil {
				return "", err
			}
		}
		stop := context.AfterFunc(callCtx, w.kill)
		resp, err := w.roundTrip(req)
		stopped := stop()
		if !stopped || err != nil || w.killed.Load() {
			w.kill()
			w.close()
			if callCtx.Err() != nil {
				return "", callCtx.Err()
			}
			if fromPool && attempt == 0 {
				continue
			}
			return "", err
		}
		select {
		case workerPool <- w:
		default:
			w.close()
		}
		return resp, nil
	}
	return "", errors.New("rattlepolicy: exhausted retries")
}
