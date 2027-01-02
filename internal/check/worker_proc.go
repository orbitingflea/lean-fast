package check

import (
	"bufio"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/orbitingflea/lean-fast/internal/procutil"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/worker"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

const (
	gracefulExitWait          = 300 * time.Millisecond
	controlWriteWait          = 100 * time.Millisecond
	pipeDrainWait             = 100 * time.Millisecond
	stderrTailLimit           = 16 * 1024
	defaultWorkerBuildTimeout = 5 * time.Minute
)

type workerRunSpec struct {
	CacheDir                string
	Store                   *store.Store
	WorkerBinOverride       string
	BaseEnv                 []string
	ClientEnv               map[string]string
	Toolchain               toolchain.Toolchain
	SearchDirs              []workspace.ReadOnlySearchDir
	ProjectRoot             string
	ExternalEnvDigest       workspace.Hash256
	Header                  workspace.ParsedHeader
	HeaderRootStatus        workspace.HeaderRootStatus
	LocalArts               []workspace.LocalArtSpec
	AxiomArts               []workspace.LocalArtSpec
	axiomArtsPath           string
	SemanticOpts            []workspace.LeanOption
	Dynlibs                 []string
	Plugins                 []string
	Module                  string
	PackageName             string
	FileName                string
	Content                 []byte
	LocalModules            []string
	LocalModAutoDigest      string
	ExportedModAutoDigest   string
	TrackedInputsDigest     string
	UpstreamExportHashes    map[string]string
	AllUpstreamExportHashes map[string]string
	NoCache                 bool
	WriteIR                 bool
	EmitOleanBase           string
	LimitAnonBytes          int64
	// WrapCommand, when set, rewrites the worker command line and environment
	// to start it in a scope; the wrapper execs the worker in place.
	WrapCommand    func(bin string, args, env []string) (string, []string, []string)
	Timeout        time.Duration
	BuildTimeout   time.Duration
	TimeoutCtxFn   func(context.Context, time.Duration) (context.Context, context.CancelFunc)
	SampleInterval time.Duration
	MemSampleFn    func(pid, pgid int) int64
}

type workerRunOutcome struct {
	InitRejected  bool
	InitDiags     []workerDiagJSON
	Resp          workerCheckResp
	PeakAnonBytes int64
	KilledByRAM   bool
	TimedOut      bool
	BuildTimedOut bool
	BuildTimeout  time.Duration
	Canceled      bool
	StoredProofs  int
	Elapsed       time.Duration
	Err           error
}

// runOneShotWorker spawns a single lean-fast-worker subprocess for ONE module
// check, drives the JSON-lines protocol (init -> optional proof_get RPC loop ->
// check_resp -> shutdown), monitors its process-tree RssAnon against
// LimitAnonBytes, and synchronously shuts down, kills, and reaps the child
// process group before returning so zero idle or orphan processes remain.
func effectiveWorkerBuildTimeout(spec workerRunSpec) time.Duration {
	if spec.BuildTimeout > 0 {
		return spec.BuildTimeout
	}
	return max(defaultWorkerBuildTimeout, spec.Timeout)
}

func runOneShotWorker(ctx context.Context, spec workerRunSpec) workerRunOutcome {
	start := time.Now()
	if err := ctx.Err(); err != nil {
		return ctxErrOutcome(err, 0, 0)
	}

	binPath := spec.WorkerBinOverride
	if binPath == "" {
		buildTimeout := effectiveWorkerBuildTimeout(spec)
		buildCtx, cancelBuild := context.WithTimeout(ctx, buildTimeout)
		var err error
		binPath, err = worker.EnsureWorkerBinary(buildCtx, spec.CacheDir, spec.Toolchain)
		buildErr := buildCtx.Err()
		cancelBuild()
		if err != nil {
			if ctxErr := ctx.Err(); ctxErr != nil {
				return ctxErrOutcome(ctxErr, 0, time.Since(start))
			}
			if errors.Is(buildErr, context.DeadlineExceeded) {
				return workerRunOutcome{
					TimedOut:      true,
					BuildTimedOut: true,
					BuildTimeout:  buildTimeout,
					Elapsed:       time.Since(start),
					Err:           fmt.Errorf("worker binary build timed out after %s: %w", buildTimeout, err),
				}
			}
			return workerRunOutcome{
				Elapsed: time.Since(start),
				Err:     fmt.Errorf("prepare worker binary: %w", err),
			}
		}
	}

	runCtx := ctx
	if spec.Timeout > 0 {
		timeoutCtx := spec.TimeoutCtxFn
		if timeoutCtx == nil {
			timeoutCtx = context.WithTimeout
		}
		var cancelTimeout context.CancelFunc
		runCtx, cancelTimeout = timeoutCtx(ctx, spec.Timeout)
		defer cancelTimeout()
	}

	if spec.AxiomArts != nil {
		artsPath, err := writeAxiomArtsFile(spec.AxiomArts)
		if err != nil {
			return workerRunOutcome{Elapsed: time.Since(start), Err: err}
		}
		defer os.Remove(artsPath)
		spec.axiomArtsPath = artsPath
	}

	p, err := startWorkerProc(ctx, runCtx, spec, binPath, start)
	if err != nil {
		return workerRunOutcome{Elapsed: time.Since(start), Err: err}
	}
	// Ensure even a panic cannot leak the child process or open pipe descriptors.
	defer func() {
		if !p.reaped {
			_, _ = p.mon.stop(false)
			p.reap(false)
		}
	}()
	return p.converse()
}

// ctxErrOutcome reports a run ended by the caller's context: a deadline is a
// timeout, anything else a cancellation.
func ctxErrOutcome(err error, peak int64, elapsed time.Duration) workerRunOutcome {
	timedOut := errors.Is(err, context.DeadlineExceeded)
	return workerRunOutcome{
		PeakAnonBytes: peak,
		Canceled:      !timedOut,
		TimedOut:      timedOut,
		Elapsed:       elapsed,
		Err:           err,
	}
}

// workerProc is a started one-shot worker: its process group, its NDJSON
// stdin and response pipes, and the RAM watchdog and cancel watcher around it.
type workerProc struct {
	ctx    context.Context // the caller's context
	runCtx context.Context // ctx bounded by spec.Timeout
	spec   workerRunSpec
	start  time.Time
	// proofRPC serves the worker's proof_get requests from spec.Store.
	proofRPC bool
	stderr   *tailBuffer

	pid, pgid int
	reapMu    sync.Mutex
	reaping   bool // set true in beforeReap, before cmd.Wait reaps pid
	procDone  chan struct{} // closed once the worker and its group are reaped
	monExited chan struct{}
	mon       *memWatchdog

	respR      *os.File
	respClosed bool

	writeMu      sync.Mutex
	stdinW       *os.File
	stdinClosed  bool // guarded by writeMu
	stdinAborted atomic.Bool

	stopCancelWatch chan struct{}
	cancelWatchDone chan struct{}
	reaped          bool
}

// startWorkerProc starts the worker with its response pipe on fd 3, then
// starts the RAM watchdog and the cancel watcher.
func startWorkerProc(ctx, runCtx context.Context, spec workerRunSpec, binPath string, start time.Time) (*workerProc, error) {
	respR, respW, err := os.Pipe()
	if err != nil {
		return nil, fmt.Errorf("create worker response pipe: %w", err)
	}
	p := &workerProc{
		ctx:      ctx,
		runCtx:   runCtx,
		spec:     spec,
		start:    start,
		proofRPC: spec.Store != nil && !spec.NoCache,
		stderr:   newTailBuffer(stderrTailLimit),
		respR:    respR,
	}

	cmd := workerCommand(spec, binPath, p.proofRPC, p.stderr)
	cmd.ExtraFiles = []*os.File{respW}

	stdinR, stdinW, err := os.Pipe()
	if err != nil {
		_ = respW.Close()
		p.closeResp()
		return nil, fmt.Errorf("create worker stdin pipe: %w", err)
	}
	cmd.Stdin = stdinR

	if err := cmd.Start(); err != nil {
		_ = stdinR.Close()
		_ = stdinW.Close()
		_ = respW.Close()
		p.closeResp()
		return nil, fmt.Errorf("start worker process: %w", err)
	}
	// Close child-owned pipe ends immediately so EOF propagates when the child exits.
	_ = stdinR.Close()
	_ = respW.Close()
	p.stdinW = stdinW

	p.pid = cmd.Process.Pid
	p.pgid = procutil.ChildPGID(p.pid)
	p.procDone = make(chan struct{})
	p.monExited = make(chan struct{})
	p.mon = startMemWatchdog(p.pid, p.pgid, spec.LimitAnonBytes, spec.SampleInterval, spec.MemSampleFn, killPGID, p.monExited)
	go func() {
		_ = procutil.WaitAndSweep(cmd, p.pid, p.pgid, func() {
			close(p.monExited)
			_, _ = p.mon.stop(false)
			p.reapMu.Lock()
			p.reaping = true
			p.reapMu.Unlock()
		})
		close(p.procDone)
	}()

	p.stopCancelWatch = make(chan struct{})
	p.cancelWatchDone = make(chan struct{})
	go p.watchCancel()
	return p, nil
}

// workerCommand builds the worker command line, environment, and working
// directory, wrapped in a scope when spec.WrapCommand is set.
func workerCommand(spec workerRunSpec, binPath string, proofRPC bool, stderr io.Writer) *exec.Cmd {
	args := []string{
		"--sysroot", string(spec.Toolchain.Sysroot),
		"--out-fd", "3",
	}
	if proofRPC {
		args = append(args, "--proof-cache-rpc")
	}
	for _, sd := range spec.SearchDirs {
		args = append(args, "--search-path", string(sd))
	}

	cmdBin, cmdEnv := binPath, buildWorkerEnv(spec.BaseEnv, spec.ClientEnv)
	if spec.axiomArtsPath != "" {
		cmdEnv = append(cmdEnv, "LAKE="+binPath, "LEAN_FAST_AXIOM_ARTS="+spec.axiomArtsPath)
	}
	if spec.WrapCommand != nil {
		cmdBin, args, cmdEnv = spec.WrapCommand(cmdBin, args, cmdEnv)
	}
	cmd := exec.Command(cmdBin, args...)
	procutil.ConfigureChildProc(cmd)
	if spec.ProjectRoot != "" {
		if info, sErr := os.Stat(spec.ProjectRoot); sErr == nil && info.IsDir() {
			cmd.Dir = spec.ProjectRoot
		}
	}
	cmd.Env = cmdEnv
	cmd.WaitDelay = pipeDrainWait
	cmd.Stderr = stderr
	return cmd
}

func (p *workerProc) sendFrame(v any) error {
	payload, mErr := json.Marshal(v)
	if mErr != nil {
		return mErr
	}
	payload = append(payload, '\n')
	p.writeMu.Lock()
	defer p.writeMu.Unlock()
	if p.stdinClosed || p.stdinAborted.Load() {
		return io.ErrClosedPipe
	}
	_, wErr := p.stdinW.Write(payload)
	return wErr
}

// sendControlAndClose writes one control frame with a short deadline and
// closes stdin. It gives up when another write holds stdin.
func (p *workerProc) sendControlAndClose(v any) bool {
	payload, mErr := json.Marshal(v)
	if mErr != nil {
		return false
	}
	payload = append(payload, '\n')
	if !p.writeMu.TryLock() {
		return false
	}
	defer p.writeMu.Unlock()
	if p.stdinClosed {
		return false
	}
	_ = p.stdinW.SetWriteDeadline(time.Now().Add(controlWriteWait))
	_, wErr := p.stdinW.Write(payload)
	p.stdinClosed = true
	_ = p.stdinW.Close()
	return wErr == nil
}

func (p *workerProc) closeStdin() {
	p.writeMu.Lock()
	if !p.stdinClosed {
		p.stdinClosed = true
		_ = p.stdinW.Close()
	}
	p.writeMu.Unlock()
}

func (p *workerProc) closeResp() {
	if !p.respClosed {
		p.respClosed = true
		_ = p.respR.Close()
	}
}

var workerKillPGID = killPGID

func (p *workerProc) killTree() {
	p.reapMu.Lock()
	defer p.reapMu.Unlock()
	if p.reaping {
		return
	}
	_ = workerKillPGID(p.pgid, p.pid)
}

// watchCancel asks the worker to cancel when runCtx ends, kills its group if
// it does not exit in time, and unblocks the response reader.
func (p *workerProc) watchCancel() {
	defer close(p.cancelWatchDone)
	select {
	case <-p.stopCancelWatch:
		return
	case <-p.runCtx.Done():
		p.stdinAborted.Store(true)
		// Unblock any in-flight blocking stdin write without acquiring writeMu.
		_ = p.stdinW.SetWriteDeadline(time.Now())
		sentCancel := p.sendControlAndClose(workerCancelFrame{Op: "cancel", ReqID: 1})
		if sentCancel {
			t := time.NewTimer(gracefulExitWait / 2)
			select {
			case <-p.procDone:
				t.Stop()
			case <-t.C:
				p.killTree()
			}
		} else {
			select {
			case <-p.procDone:
			default:
				p.killTree()
			}
		}
		_ = p.respR.SetReadDeadline(time.Now())
	}
}

// reap stops the cancel watcher and waits for the worker group to exit. A
// graceful reap sends shutdown first; otherwise the group is killed at once.
func (p *workerProc) reap(graceful bool) {
	close(p.stopCancelWatch)
	<-p.cancelWatchDone
	if graceful {
		_ = p.sendControlAndClose(workerShutdownFrame{Op: "shutdown"})
		p.closeStdin()
		t := time.NewTimer(gracefulExitWait)
		select {
		case <-p.procDone:
			t.Stop()
		case <-t.C:
			p.killTree()
			<-p.procDone
		}
	} else {
		p.stdinAborted.Store(true)
		_ = p.stdinW.SetWriteDeadline(time.Now())
		select {
		case <-p.procDone:
		default:
			p.killTree()
			<-p.procDone
		}
		p.closeStdin()
	}
	p.closeResp()
	p.reaped = true
}

// overLimit reports whether peak exceeds the worker's RAM limit.
func (p *workerProc) overLimit(peak int64) bool {
	return p.spec.LimitAnonBytes > 0 && peak > p.spec.LimitAnonBytes
}

// abort kills and reaps the worker after a protocol failure and classifies
// the run: RAM kill, caller cancellation, module timeout, or readErr with the
// worker's stderr tail.
func (p *workerProc) abort(readErr error) workerRunOutcome {
	peak, killed := p.mon.stop(false)
	p.reap(false)
	elapsed := time.Since(p.start)
	if killed {
		return workerRunOutcome{
			PeakAnonBytes: peak,
			KilledByRAM:   true,
			Elapsed:       elapsed,
		}
	}
	if err := p.ctx.Err(); err != nil {
		return ctxErrOutcome(err, peak, elapsed)
	}
	if p.runCtx.Err() != nil && p.spec.Timeout > 0 {
		return workerRunOutcome{
			PeakAnonBytes: peak,
			TimedOut:      true,
			Elapsed:       elapsed,
			Err:           p.runCtx.Err(),
		}
	}
	if detail := p.stderr.String(); detail != "" {
		readErr = fmt.Errorf("%w (%s)", readErr, detail)
	}
	return workerRunOutcome{
		PeakAnonBytes: peak,
		Elapsed:       elapsed,
		Err:           readErr,
	}
}

// converse drives init, the check request with its proof_get RPC loop, and
// the final reap.
func (p *workerProc) converse() workerRunOutcome {
	reader := bufio.NewReaderSize(p.respR, 64*1024)
	ack, err := p.initialize(reader)
	if err != nil {
		return p.abort(err)
	}
	if !ack.OK {
		return p.rejectInit(ack)
	}
	resp, err := p.check(reader)
	if err != nil {
		return p.abort(err)
	}
	return p.finishCheck(ack, resp)
}

func (p *workerProc) initialize(reader *bufio.Reader) (workerInitAck, error) {
	spec := p.spec
	initFrame := workerInitFrame{
		Op:                "init",
		ToolchainDigest:   spec.Toolchain.Digest.Hex(),
		ExternalEnvDigest: spec.ExternalEnvDigest.Hex(),
		ProjectRoot:       spec.ProjectRoot,
		IsModule:          spec.Header.IsModule,
		Prelude:           spec.Header.Prelude,
		HeaderRootStatus:  spec.HeaderRootStatus,
		Imports:           spec.Header.Imports,
		LocalArts:         spec.LocalArts,
		SemanticOpts:      spec.SemanticOpts,
		Dynlibs:           resolveWorkerBinaryPaths(spec.ProjectRoot, spec.Dynlibs),
		Plugins:           resolveWorkerBinaryPaths(spec.ProjectRoot, spec.Plugins),
	}
	if wErr := p.sendFrame(initFrame); wErr != nil {
		return workerInitAck{}, fmt.Errorf("send worker init frame: %w", wErr)
	}

	initLine, rErr := reader.ReadBytes('\n')
	if rErr != nil {
		return workerInitAck{}, fmt.Errorf("read worker init ack: %w", rErr)
	}
	var ack workerInitAck
	if uErr := json.Unmarshal(initLine, &ack); uErr != nil || ack.Op != "init_ack" {
		return workerInitAck{}, fmt.Errorf("malformed worker init ack: %s", strings.TrimSpace(string(initLine)))
	}
	return ack, nil
}

// rejectInit reaps a worker that refused init and reports its diagnostics.
func (p *workerProc) rejectInit(ack workerInitAck) workerRunOutcome {
	peak, killed := p.mon.stop(true)
	p.reap(true)
	if killed || p.overLimit(peak) {
		return workerRunOutcome{PeakAnonBytes: peak, KilledByRAM: true, Elapsed: time.Since(p.start)}
	}
	diags := append([]workerDiagJSON(nil), ack.Diags...)
	if len(diags) == 0 && ack.FatalErr != "" {
		diags = []workerDiagJSON{{File: p.spec.FileName, Line: 1, Col: 0, Severity: "error", Message: ack.FatalErr}}
	}
	return workerRunOutcome{InitRejected: true, InitDiags: diags, PeakAnonBytes: peak, Elapsed: time.Since(p.start)}
}

// check sends the check request and serves proof_get requests until the
// worker answers with check_resp for request 1.
func (p *workerProc) check(reader *bufio.Reader) (workerCheckResp, error) {
	spec := p.spec
	checkFrame := workerCheckFrame{
		Op:                      "check",
		ReqID:                   1,
		Module:                  spec.Module,
		PackageName:             spec.PackageName,
		ProjectRoot:             spec.ProjectRoot,
		Exclusive:               true,
		FileName:                spec.FileName,
		Content:                 string(spec.Content),
		LocalModules:            nonNilStrings(spec.LocalModules),
		LocalModAutoDigest:      spec.LocalModAutoDigest,
		ExportedModAutoDigest:   spec.ExportedModAutoDigest,
		TrackedInputsDigest:     spec.TrackedInputsDigest,
		UpstreamExportHashes:    spec.UpstreamExportHashes,
		AllUpstreamExportHashes: spec.AllUpstreamExportHashes,
		NoCache:                 spec.NoCache,
		WriteIR:                 spec.WriteIR,
		VerifyCodegen:           true,
		EmitOleanBase:           spec.EmitOleanBase,
		LimitAnonBytes:          spec.LimitAnonBytes,
	}
	if wErr := p.sendFrame(checkFrame); wErr != nil {
		return workerCheckResp{}, fmt.Errorf("send worker check frame: %w", wErr)
	}

	for {
		line, lErr := reader.ReadBytes('\n')
		if lErr != nil {
			return workerCheckResp{}, fmt.Errorf("read worker response: %w", lErr)
		}
		var hdr workerFrameHeader
		if uErr := json.Unmarshal(line, &hdr); uErr != nil {
			return workerCheckResp{}, fmt.Errorf("malformed worker frame: %w", uErr)
		}
		switch hdr.Op {
		case "proof_get":
			if err := p.serveProofGet(line); err != nil {
				return workerCheckResp{}, err
			}
		case "check_resp":
			var resp workerCheckResp
			if uErr := json.Unmarshal(line, &resp); uErr != nil {
				return workerCheckResp{}, fmt.Errorf("malformed check_resp frame: %w", uErr)
			}
			if resp.ReqID == 0 || resp.ReqID == 1 {
				return resp, nil
			}
		}
	}
}

func (p *workerProc) serveProofGet(line []byte) error {
	var req workerProofGetReq
	if uErr := json.Unmarshal(line, &req); uErr != nil {
		return fmt.Errorf("malformed proof_get frame: %w", uErr)
	}
	reply := workerProofGetResp{Op: "proof_get_resp", ID: req.ID}
	if p.proofRPC && isValidProofKey(req.Key) {
		if blob, found, gErr := p.spec.Store.GetProof(p.runCtx, req.Key); gErr == nil && found && validateLFPCv5Payload(blob) {
			reply.Found = true
			reply.Payload = string(blob)
		}
	}
	if wErr := p.sendFrame(reply); wErr != nil {
		return fmt.Errorf("send proof_get_resp: %w", wErr)
	}
	return nil
}

// finishCheck reaps the worker after its check response and classifies the
// run: RAM kill, cancellation or timeout (both discard emitted artifacts), or
// a result whose new proofs go to the store.
func (p *workerProc) finishCheck(ack workerInitAck, checkResp workerCheckResp) workerRunOutcome {
	peak, killed := p.mon.stop(true)
	if checkResp.PeakAnonBytes > peak {
		peak = checkResp.PeakAnonBytes
	}
	p.reap(true)
	elapsed := time.Since(p.start)

	if killed || p.overLimit(peak) {
		cleanupEmittedArtifacts(checkResp.OleanParts, checkResp.IRParts)
		return workerRunOutcome{
			PeakAnonBytes: peak,
			KilledByRAM:   true,
			Elapsed:       elapsed,
		}
	}

	if checkResp.Cancelled || p.ctx.Err() != nil || p.runCtx.Err() != nil {
		cleanupEmittedArtifacts(checkResp.OleanParts, checkResp.IRParts)
		if ctxErr := p.ctx.Err(); ctxErr != nil {
			return ctxErrOutcome(ctxErr, peak, elapsed)
		}
		if p.spec.Timeout > 0 && errors.Is(p.runCtx.Err(), context.DeadlineExceeded) {
			return workerRunOutcome{
				PeakAnonBytes: peak,
				TimedOut:      true,
				Elapsed:       elapsed,
				Err:           p.runCtx.Err(),
			}
		}
		return workerRunOutcome{
			PeakAnonBytes: peak,
			Canceled:      true,
			Elapsed:       elapsed,
		}
	}

	if len(ack.Diags) > 0 {
		merged := make([]workerDiagJSON, 0, len(ack.Diags)+len(checkResp.Diags))
		merged = append(merged, ack.Diags...)
		merged = append(merged, checkResp.Diags...)
		checkResp.Diags = merged
	}

	return workerRunOutcome{
		Resp:          checkResp,
		PeakAnonBytes: peak,
		StoredProofs:  p.storeProofs(checkResp.StoredProofs),
		Elapsed:       elapsed,
	}
}

// storeProofs saves the worker's valid new proofs and returns how many it saved.
func (p *workerProc) storeProofs(proofs []workerStoredProof) int {
	if p.spec.NoCache || p.spec.Store == nil {
		return 0
	}
	storedCount := 0
	for _, sp := range proofs {
		keyHex := strings.TrimSpace(sp.Key)
		if !isValidProofKey(keyHex) || !validateLFPCv5Payload([]byte(sp.Payload)) {
			continue
		}
		if pErr := p.spec.Store.PutProof(p.ctx, keyHex, []byte(sp.Payload)); pErr == nil {
			storedCount++
		}
	}
	return storedCount
}

func nonNilStrings(in []string) []string {
	if in == nil {
		return []string{}
	}
	return in
}

// tailBuffer captures the trailing bytes written to a worker's stderr within a
// fixed memory cap so runaway error output cannot exhaust caller RAM.
type tailBuffer struct {
	mu  sync.Mutex
	max int
	buf []byte
}

func newTailBuffer(max int) *tailBuffer {
	if max <= 0 {
		max = stderrTailLimit
	}
	return &tailBuffer{max: max}
}

func (b *tailBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	n := len(p)
	if n >= b.max {
		b.buf = append(b.buf[:0], p[n-b.max:]...)
		return n, nil
	}
	if len(b.buf)+n > b.max {
		drop := len(b.buf) + n - b.max
		copy(b.buf, b.buf[drop:])
		b.buf = b.buf[:len(b.buf)-drop]
	}
	b.buf = append(b.buf, p...)
	return n, nil
}

func (b *tailBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return strings.TrimSpace(string(b.buf))
}
