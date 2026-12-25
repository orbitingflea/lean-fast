package check

import (
	"bytes"
	"encoding/json"
	"strings"

	"github.com/orbitingflea/lean-fast/internal/workspace"
)

const (
	proofCacheSchemaVersion = "LFPCv5"
	maxProofPayloadBytes    = 64 << 20
)

type workerInitFrame struct {
	Op                string                     `json:"op"`
	ToolchainDigest   string                     `json:"toolchain_digest"`
	ExternalEnvDigest string                     `json:"external_env_digest"`
	ProjectRoot       string                     `json:"project_root,omitempty"`
	IsModule          bool                       `json:"is_module"`
	Prelude           bool                       `json:"prelude"`
	HeaderRootStatus  workspace.HeaderRootStatus `json:"header_root_status"`
	Imports           []workspace.ImportSpec     `json:"imports"`
	LocalArts         []workspace.LocalArtSpec   `json:"local_arts"`
	SemanticOpts      []workspace.LeanOption     `json:"semantic_opts"`
	Dynlibs           []string                   `json:"dynlibs,omitempty"`
	Plugins           []string                   `json:"plugins,omitempty"`
}

type workerDiagJSON struct {
	File     string `json:"file"`
	Line     int    `json:"line"`
	Col      int    `json:"col"`
	EndLine  int    `json:"end_line,omitempty"`
	EndCol   int    `json:"end_col,omitempty"`
	Severity string `json:"severity"`
	IsSorry  bool   `json:"is_sorry,omitempty"`
	Message  string `json:"message"`
}

type workerInitAck struct {
	Op       string           `json:"op"`
	OK       bool             `json:"ok"`
	ImportMS int64            `json:"import_ms"`
	Diags    []workerDiagJSON `json:"diags"`
	FatalErr string           `json:"fatal_err"`
}

type workerCheckFrame struct {
	Op                      string            `json:"op"`
	ReqID                   uint64            `json:"req_id"`
	Module                  string            `json:"module"`
	PackageName             string            `json:"package_name,omitempty"`
	ProjectRoot             string            `json:"project_root,omitempty"`
	Exclusive               bool              `json:"exclusive"`
	FileName                string            `json:"file_name"`
	Content                 string            `json:"content"`
	LocalModules            []string          `json:"local_modules"`
	LocalModAutoDigest      string            `json:"local_module_auto_digest,omitempty"`
	ExportedModAutoDigest   string            `json:"exported_module_auto_digest,omitempty"`
	TrackedInputsDigest     string            `json:"tracked_inputs_digest,omitempty"`
	UpstreamExportHashes    map[string]string `json:"upstream_export_hashes,omitempty"`
	AllUpstreamExportHashes map[string]string `json:"all_upstream_export_hashes,omitempty"`
	NoCache                 bool              `json:"no_cache"`
	WriteIR                 bool              `json:"write_ir"`
	VerifyCodegen           bool              `json:"verify_codegen"`
	EmitOleanBase           string            `json:"emit_olean_base,omitempty"`
	LimitAnonBytes          int64             `json:"limit_anon_bytes,omitempty"`
}

type workerCancelFrame struct {
	Op    string `json:"op"`
	ReqID uint64 `json:"req_id"`
}

type workerShutdownFrame struct {
	Op string `json:"op"`
}

type workerFrameHeader struct {
	Op string `json:"op"`
}

type workerProofGetReq struct {
	Op  string `json:"op"`
	ID  uint64 `json:"id"`
	Key string `json:"key"`
}

type workerProofGetResp struct {
	Op      string `json:"op"`
	ID      uint64 `json:"id"`
	Found   bool   `json:"found"`
	Payload string `json:"payload,omitempty"`
}

type workerStoredProof struct {
	Key     string `json:"key"`
	Payload string `json:"payload"`
}

type workerCheckResp struct {
	Op                   string              `json:"op"`
	ReqID                uint64              `json:"req_id"`
	OK                   bool                `json:"ok"`
	Cancelled            bool                `json:"cancelled"`
	TaintedWorker        bool                `json:"tainted_worker,omitempty"`
	TheoremsTotal        int                 `json:"theorems_total"`
	TheoremHits          int                 `json:"theorem_hits"`
	TheoremMisses        int                 `json:"theorem_misses"`
	SorryCount           int                 `json:"sorry_count"`
	SorryDecls           []string            `json:"sorry_decls"`
	OleanParts           []string            `json:"olean_parts"`
	IRParts              []string            `json:"ir_parts"`
	OleanExportHash      string              `json:"olean_export_hash"`
	PrivateExportHash    string              `json:"private_export_hash"`
	ModuleAutomationHash string              `json:"module_automation_hash"`
	AxiomDigest          string              `json:"axiom_digest"`
	DetectedExclusive    bool                `json:"detected_exclusive"`
	Notices              []string            `json:"notices"`
	ElapsedMS            int64               `json:"elapsed_ms"`
	Diags                []workerDiagJSON    `json:"diags"`
	PeakAnonBytes        int64               `json:"peak_anon_bytes,omitempty"`
	StoredProofs         []workerStoredProof `json:"stored_proofs,omitempty"`
	StubbedAuxDecls      []json.RawMessage   `json:"stubbed_aux_decls,omitempty"`
}

type proofPayloadEnvelope struct {
	Schema  string               `json:"schema"`
	Records []proofRecordSummary `json:"records"`
}

type proofRecordSummary struct {
	Added      []json.RawMessage `json:"added"`
	Deps       []json.RawMessage `json:"deps"`
	DeclAxioms []json.RawMessage `json:"decl_axioms"`
	SorryDecls []json.RawMessage `json:"sorry_decls"`
	Diags      []proofDiagStub   `json:"diags"`
}

type proofDiagStub struct {
	Severity string `json:"s"`
}

func isValidProofKey(s string) bool {
	if len(s) == 0 || len(s) > 128 {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')) {
			return false
		}
	}
	return true
}

// validateLFPCv5Payload verifies that raw is a well-formed LFPCv5 proof record
// bundle matching internal/worker/src/Worker/ProofCache.lean and rejects any
// record containing an error-severity cached diagnostic.
func validateLFPCv5Payload(raw []byte) bool {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || len(trimmed) > maxProofPayloadBytes || trimmed[0] != '{' {
		return false
	}
	var env proofPayloadEnvelope
	if err := json.Unmarshal(trimmed, &env); err != nil {
		return false
	}
	if env.Schema != proofCacheSchemaVersion || env.Records == nil {
		return false
	}
	for _, rec := range env.Records {
		if rec.Added == nil || rec.Deps == nil || rec.DeclAxioms == nil || rec.SorryDecls == nil || rec.Diags == nil {
			return false
		}
		for _, d := range rec.Diags {
			switch strings.ToLower(strings.TrimSpace(d.Severity)) {
			case "warning", "information":
			default:
				return false
			}
		}
	}
	return true
}
