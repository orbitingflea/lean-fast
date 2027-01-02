package workspace

import (
	"encoding/json"
	"maps"
	"slices"
)

const baselineSchemaVersion = 2

type baselineFile struct {
	Version int                       `json:"v"`
	Gen     uint64                    `json:"gen"`
	Modules map[string]baselineRecord `json:"modules"`
}

type baselineHashSpan struct {
	UntilGen          uint64 `json:"until"`
	OleanExportHash   string `json:"olean_export_hash,omitempty"`
	PrivateExportHash string `json:"private_export_hash,omitempty"`
	AxiomDigest       string `json:"axiom_digest,omitempty"`
	SourceHash        string `json:"source_hash,omitempty"`
}

type baselineDepsSpan struct {
	UntilGen       uint64   `json:"until"`
	LocalDeps      []string `json:"local_deps,omitempty"`
	AllDepsPrivate bool     `json:"all_deps_private,omitempty"`
	ImportAllDeps  []string `json:"import_all_deps,omitempty"`
}

type baselineRecord struct {
	OleanExportHash      string             `json:"olean_export_hash,omitempty"`
	PrivateExportHash    string             `json:"private_export_hash,omitempty"`
	AxiomDigest          string             `json:"axiom_digest,omitempty"`
	SourceHash           string             `json:"source_hash,omitempty"`
	GitHead              string             `json:"git_head,omitempty"`
	CleanGitHead         string             `json:"clean_git_head,omitempty"`
	DepOnly              bool               `json:"dep_only,omitempty"`
	CheckedGen           uint64             `json:"checked_gen,omitempty"`
	LocalDeps            []string           `json:"local_deps,omitempty"`
	AllDepsPrivate       bool               `json:"all_deps_private,omitempty"`
	ImportAllDeps        []string           `json:"import_all_deps,omitempty"`
	InspectsAxioms       bool               `json:"inspects_axioms,omitempty"`
	PrintsProofs         bool               `json:"prints_proofs,omitempty"`
	HashHistory          []baselineHashSpan `json:"hash_history,omitempty"`
	DepsHistory          []baselineDepsSpan `json:"deps_history,omitempty"`
	PrivateExportDeps    map[string]bool    `json:"private_export_deps,omitempty"`
	UpstreamExportHashes map[string]string  `json:"upstream_export_hashes,omitempty"`
	UpstreamAxiomDigests map[string]string  `json:"upstream_axiom_digests,omitempty"`
	UpstreamSourceHashes map[string]string  `json:"upstream_source_hashes,omitempty"`
}

func (r baselineRecord) effectiveGitHead() string {
	if r.GitHead != "" {
		return r.GitHead
	}
	return r.CleanGitHead
}

func (r baselineRecord) effectivePrivateExportHash() string {
	if r.PrivateExportHash != "" {
		return r.PrivateExportHash
	}
	return r.OleanExportHash
}

func (s baselineHashSpan) effectivePrivateExportHash() string {
	if s.PrivateExportHash != "" {
		return s.PrivateExportHash
	}
	return s.OleanExportHash
}

func (r baselineRecord) hasOverrides() bool {
	return len(r.PrivateExportDeps) > 0 ||
		len(r.UpstreamExportHashes) > 0 ||
		len(r.UpstreamAxiomDigests) > 0 ||
		len(r.UpstreamSourceHashes) > 0
}

func (r baselineRecord) toModuleBaseline() ModuleBaseline {
	return ModuleBaseline{
		OleanExportHash:      r.OleanExportHash,
		PrivateExportHash:    r.effectivePrivateExportHash(),
		AxiomDigest:          r.AxiomDigest,
		SourceHash:           r.SourceHash,
		PrivateExportDeps:    maps.Clone(r.PrivateExportDeps),
		UpstreamExportHashes: maps.Clone(r.UpstreamExportHashes),
		UpstreamAxiomDigests: maps.Clone(r.UpstreamAxiomDigests),
		UpstreamSourceHashes: maps.Clone(r.UpstreamSourceHashes),
		GitHead:              r.GitHead,
		CleanGitHead:         r.CleanGitHead,
	}
}

func baselineRecordFromModuleBaseline(mb ModuleBaseline) baselineRecord {
	priv := mb.PrivateExportHash
	if priv == mb.OleanExportHash {
		priv = ""
	}
	return baselineRecord{
		OleanExportHash:      mb.OleanExportHash,
		PrivateExportHash:    priv,
		AxiomDigest:          mb.AxiomDigest,
		SourceHash:           mb.SourceHash,
		GitHead:              mb.GitHead,
		CleanGitHead:         mb.CleanGitHead,
		PrivateExportDeps:    maps.Clone(mb.PrivateExportDeps),
		UpstreamExportHashes: maps.Clone(mb.UpstreamExportHashes),
		UpstreamAxiomDigests: maps.Clone(mb.UpstreamAxiomDigests),
		UpstreamSourceHashes: maps.Clone(mb.UpstreamSourceHashes),
	}
}

func cloneBaselineRecord(r baselineRecord) baselineRecord {
	r.LocalDeps = slices.Clone(r.LocalDeps)
	r.ImportAllDeps = slices.Clone(r.ImportAllDeps)
	r.HashHistory = slices.Clone(r.HashHistory)
	if len(r.DepsHistory) > 0 {
		dh := make([]baselineDepsSpan, len(r.DepsHistory))
		for i, sp := range r.DepsHistory {
			sp.LocalDeps = slices.Clone(sp.LocalDeps)
			sp.ImportAllDeps = slices.Clone(sp.ImportAllDeps)
			dh[i] = sp
		}
		r.DepsHistory = dh
	}
	r.PrivateExportDeps = maps.Clone(r.PrivateExportDeps)
	r.UpstreamExportHashes = maps.Clone(r.UpstreamExportHashes)
	r.UpstreamAxiomDigests = maps.Clone(r.UpstreamAxiomDigests)
	r.UpstreamSourceHashes = maps.Clone(r.UpstreamSourceHashes)
	return r
}

func cloneBaselineFile(f *baselineFile) *baselineFile {
	if f == nil {
		return nil
	}
	out := &baselineFile{
		Version: f.Version,
		Gen:     f.Gen,
		Modules: make(map[string]baselineRecord, len(f.Modules)),
	}
	for mod, rec := range f.Modules {
		out.Modules[mod] = cloneBaselineRecord(rec)
	}
	return out
}

func decodeBaselineFile(raw []byte) (*baselineFile, bool) {
	var env struct {
		Version int                       `json:"v"`
		Gen     uint64                    `json:"gen"`
		Modules map[string]baselineRecord `json:"modules"`
	}
	if err := json.Unmarshal(raw, &env); err == nil && env.Version == baselineSchemaVersion {
		if env.Modules == nil {
			return nil, false
		}
		return &baselineFile{
			Version: baselineSchemaVersion,
			Gen:     env.Gen,
			Modules: env.Modules,
		}, true
	}
	var legacy map[string]ModuleBaseline
	if err := json.Unmarshal(raw, &legacy); err != nil || legacy == nil {
		return nil, false
	}
	mods := make(map[string]baselineRecord, len(legacy))
	for mod, mb := range legacy {
		mods[mod] = baselineRecordFromModuleBaseline(mb)
	}
	return &baselineFile{
		Version: 1,
		Modules: mods,
	}, true
}

func (f *baselineFile) verifiedCount() int {
	if f == nil {
		return 0
	}
	n := 0
	for _, rec := range f.Modules {
		if !rec.DepOnly {
			n++
		}
	}
	return n
}

func hashAtGen(r baselineRecord, gen uint64) (pub, priv, ax, src string) {
	if gen == 0 {
		return "", "", "", ""
	}
	for _, sp := range r.HashHistory {
		if gen < sp.UntilGen {
			return sp.OleanExportHash, sp.effectivePrivateExportHash(), sp.AxiomDigest, sp.SourceHash
		}
	}
	return r.OleanExportHash, r.effectivePrivateExportHash(), r.AxiomDigest, r.SourceHash
}

func depsAtGen(r baselineRecord, gen uint64) (localDeps []string, allPriv bool, importAllDeps []string) {
	if gen == 0 {
		return nil, false, nil
	}
	for _, sp := range r.DepsHistory {
		if gen < sp.UntilGen {
			return sp.LocalDeps, sp.AllDepsPrivate, sp.ImportAllDeps
		}
	}
	return r.LocalDeps, r.AllDepsPrivate, r.ImportAllDeps
}

func recordChangeGens(r baselineRecord) (pub, priv, ax, src, deps uint64) {
	if n := len(r.DepsHistory); n > 0 {
		deps = r.DepsHistory[n-1].UntilGen
	}
	curPriv := r.effectivePrivateExportHash()
	for _, sp := range r.HashHistory {
		if sp.OleanExportHash != r.OleanExportHash {
			pub = sp.UntilGen
		}
		if sp.effectivePrivateExportHash() != curPriv {
			priv = sp.UntilGen
		}
		if sp.AxiomDigest != r.AxiomDigest {
			ax = sp.UntilGen
		}
		if sp.SourceHash != r.SourceHash {
			src = sp.UntilGen
		}
	}
	return pub, priv, ax, src, deps
}

func reachesAtGen(modules map[string]baselineRecord, consumer, target string, gen uint64, importAllOnly bool) bool {
	rec, ok := modules[consumer]
	if !ok || gen == 0 {
		return false
	}
	startDeps := rec.LocalDeps
	if importAllOnly {
		startDeps = rec.ImportAllDeps
	}
	if len(startDeps) == 0 {
		return false
	}
	visited := make(map[string]struct{}, len(startDeps)+4)
	queue := make([]string, 0, len(startDeps))
	for _, d := range startDeps {
		if d == target {
			return true
		}
		if _, seen := visited[d]; !seen {
			visited[d] = struct{}{}
			queue = append(queue, d)
		}
	}
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		curRec, exists := modules[cur]
		if !exists {
			continue
		}
		localDeps, _, importAllDeps := depsAtGen(curRec, gen)
		nextDeps := localDeps
		if importAllOnly {
			nextDeps = importAllDeps
		}
		for _, d := range nextDeps {
			if d == target {
				return true
			}
			if _, seen := visited[d]; !seen {
				visited[d] = struct{}{}
				queue = append(queue, d)
			}
		}
	}
	return false
}

// BaselineSnapshot is an immutable, O(N + E) view of persisted module baselines.
// It is not safe for concurrent use across goroutines.
type BaselineSnapshot struct {
	file                 *baselineFile
	verified             int
	overrideMods         []string
	hasDepsHistory       bool
	hasAnyAxiomInspector bool
	hasAnyProofPrinter   bool

	revBuilt     bool
	revAll       map[string][]string
	revImportAll map[string][]string
}

func newBaselineSnapshot(f *baselineFile) *BaselineSnapshot {
	if f == nil || len(f.Modules) == 0 {
		return &BaselineSnapshot{}
	}
	s := &BaselineSnapshot{file: f}
	for mod, rec := range f.Modules {
		if len(rec.DepsHistory) > 0 {
			s.hasDepsHistory = true
		}
		if rec.DepOnly {
			continue
		}
		s.verified++
		if rec.hasOverrides() {
			s.overrideMods = append(s.overrideMods, mod)
		}
		if rec.InspectsAxioms || len(rec.UpstreamAxiomDigests) > 0 {
			s.hasAnyAxiomInspector = true
		}
		if rec.PrintsProofs || len(rec.UpstreamSourceHashes) > 0 {
			s.hasAnyProofPrinter = true
		}
	}
	return s
}

// BaselineSnapshotFromMap constructs a BaselineSnapshot from an explicit ModuleBaseline map.
func BaselineSnapshotFromMap(m map[string]ModuleBaseline) *BaselineSnapshot {
	if len(m) == 0 {
		return &BaselineSnapshot{}
	}
	mods := make(map[string]baselineRecord, len(m))
	for mod, mb := range m {
		mods[mod] = baselineRecordFromModuleBaseline(mb)
	}
	return newBaselineSnapshot(&baselineFile{Version: 1, Modules: mods})
}

// Len returns the number of verified modules in the snapshot.
func (s *BaselineSnapshot) Len() int {
	if s == nil {
		return 0
	}
	return s.verified
}

// Has reports whether mod has a verified baseline entry.
func (s *BaselineSnapshot) Has(mod string) bool {
	if s == nil || s.file == nil {
		return false
	}
	rec, ok := s.file.Modules[mod]
	return ok && !rec.DepOnly
}

// Get returns the verified ModuleBaseline for mod.
func (s *BaselineSnapshot) Get(mod string) (ModuleBaseline, bool) {
	if s == nil || s.file == nil {
		return ModuleBaseline{}, false
	}
	rec, ok := s.file.Modules[mod]
	if !ok || rec.DepOnly {
		return ModuleBaseline{}, false
	}
	return rec.toModuleBaseline(), true
}

// ForEach invokes fn for every verified module in the snapshot until fn returns false.
func (s *BaselineSnapshot) ForEach(fn func(mod string, mb ModuleBaseline) bool) {
	if s == nil || s.file == nil || s.verified == 0 {
		return
	}
	for mod, rec := range s.file.Modules {
		if rec.DepOnly {
			continue
		}
		if !fn(mod, rec.toModuleBaseline()) {
			return
		}
	}
}

func (s *BaselineSnapshot) getVerifiedRecord(mod string) (baselineRecord, bool) {
	if s == nil || s.file == nil {
		return baselineRecord{}, false
	}
	rec, ok := s.file.Modules[mod]
	if !ok || rec.DepOnly {
		return baselineRecord{}, false
	}
	return rec, true
}

// ObservedExportHash returns the export hash of dep observed when consumer was last baselined.
func (s *BaselineSnapshot) ObservedExportHash(consumer, dep string) (hash string, isPrivate bool, ok bool) {
	rec, exists := s.getVerifiedRecord(consumer)
	if !exists {
		return "", false, false
	}
	if h := rec.UpstreamExportHashes[dep]; h != "" {
		return h, rec.PrivateExportDeps[dep], true
	}
	if rec.CheckedGen == 0 {
		return "", false, false
	}
	depRec, hasDep := s.file.Modules[dep]
	if !hasDep {
		return "", false, false
	}
	if rec.AllDepsPrivate {
		if reachesAtGen(s.file.Modules, consumer, dep, rec.CheckedGen, false) {
			_, priv, _, _ := hashAtGen(depRec, rec.CheckedGen)
			return priv, true, priv != ""
		}
		return "", false, false
	}
	if len(rec.ImportAllDeps) > 0 && reachesAtGen(s.file.Modules, consumer, dep, rec.CheckedGen, true) {
		_, priv, _, _ := hashAtGen(depRec, rec.CheckedGen)
		return priv, true, priv != ""
	}
	if slices.Contains(rec.LocalDeps, dep) {
		pub, _, _, _ := hashAtGen(depRec, rec.CheckedGen)
		return pub, false, pub != ""
	}
	return "", false, false
}

// ObservedAxiomDigest returns the axiom digest of dep observed when consumer was last baselined.
func (s *BaselineSnapshot) ObservedAxiomDigest(consumer, dep string) (string, bool) {
	rec, exists := s.getVerifiedRecord(consumer)
	if !exists {
		return "", false
	}
	if h := rec.UpstreamAxiomDigests[dep]; h != "" {
		return h, true
	}
	if rec.CheckedGen == 0 || !rec.InspectsAxioms {
		return "", false
	}
	depRec, hasDep := s.file.Modules[dep]
	if !hasDep {
		return "", false
	}
	if reachesAtGen(s.file.Modules, consumer, dep, rec.CheckedGen, false) {
		_, _, ax, _ := hashAtGen(depRec, rec.CheckedGen)
		return ax, ax != ""
	}
	return "", false
}

// ObservedSourceHash returns the source hash of dep observed when consumer was last baselined.
func (s *BaselineSnapshot) ObservedSourceHash(consumer, dep string) (string, bool) {
	rec, exists := s.getVerifiedRecord(consumer)
	if !exists {
		return "", false
	}
	if h := rec.UpstreamSourceHashes[dep]; h != "" {
		return h, true
	}
	if rec.CheckedGen == 0 || !rec.PrintsProofs {
		return "", false
	}
	depRec, hasDep := s.file.Modules[dep]
	if !hasDep {
		return "", false
	}
	if reachesAtGen(s.file.Modules, consumer, dep, rec.CheckedGen, false) {
		_, _, _, src := hashAtGen(depRec, rec.CheckedGen)
		return src, src != ""
	}
	return "", false
}

func (s *BaselineSnapshot) ensureRevGraph() {
	if s.revBuilt || s.file == nil {
		return
	}
	s.revBuilt = true
	s.revAll = make(map[string][]string, len(s.file.Modules))
	s.revImportAll = make(map[string][]string)
	addEdges := func(dst map[string][]string, seen map[string]struct{}, mod string, deps []string) {
		for _, d := range deps {
			if _, ok := seen[d]; !ok {
				seen[d] = struct{}{}
				dst[d] = append(dst[d], mod)
			}
		}
	}
	for mod, rec := range s.file.Modules {
		seenAll := make(map[string]struct{}, len(rec.LocalDeps)+len(rec.ImportAllDeps))
		seenPriv := make(map[string]struct{}, len(rec.ImportAllDeps))
		addEdges(s.revAll, seenAll, mod, rec.LocalDeps)
		addEdges(s.revAll, seenAll, mod, rec.ImportAllDeps)
		addEdges(s.revImportAll, seenPriv, mod, rec.ImportAllDeps)
		for _, sp := range rec.DepsHistory {
			addEdges(s.revAll, seenAll, mod, sp.LocalDeps)
			addEdges(s.revAll, seenAll, mod, sp.ImportAllDeps)
			addEdges(s.revImportAll, seenPriv, mod, sp.ImportAllDeps)
		}
	}
}

func walkRevMap(rev map[string][]string, root string) map[string]struct{} {
	direct := rev[root]
	if len(direct) == 0 {
		return nil
	}
	visited := make(map[string]struct{}, len(direct)*2)
	queue := make([]string, 0, len(direct)*2)
	for _, u := range direct {
		if _, seen := visited[u]; !seen {
			visited[u] = struct{}{}
			queue = append(queue, u)
		}
	}
	for head := 0; head < len(queue); head++ {
		cur := queue[head]
		for _, nxt := range rev[cur] {
			if _, seen := visited[nxt]; !seen {
				visited[nxt] = struct{}{}
				queue = append(queue, nxt)
			}
		}
	}
	return visited
}

type depReachSet struct {
	dep       string
	depRec    baselineRecord
	hasDep    bool
	allReach  map[string]struct{}
	privReach map[string]struct{}
	exact     bool
}

func (s *BaselineSnapshot) buildDepReachSet(dep string) depReachSet {
	if s == nil || s.file == nil {
		return depReachSet{dep: dep}
	}
	depRec, hasDep := s.file.Modules[dep]
	if !hasDep {
		return depReachSet{dep: dep}
	}
	s.ensureRevGraph()
	return depReachSet{
		dep:       dep,
		depRec:    depRec,
		hasDep:    true,
		allReach:  walkRevMap(s.revAll, dep),
		privReach: walkRevMap(s.revImportAll, dep),
		exact:     !s.hasDepsHistory,
	}
}

func (s *BaselineSnapshot) observedWithReach(rs *depReachSet, consumer string, kind rippleDigestKind) (digest string, found bool) {
	rec, exists := s.getVerifiedRecord(consumer)
	if !exists {
		return "", false
	}
	switch kind {
	case rippleAxiom:
		if h := rec.UpstreamAxiomDigests[rs.dep]; h != "" {
			return h, true
		}
		if rec.CheckedGen == 0 || !rec.InspectsAxioms || !rs.hasDep {
			return "", true
		}
		if _, cand := rs.allReach[consumer]; !cand {
			return "", true
		}
		if !rs.exact && !reachesAtGen(s.file.Modules, consumer, rs.dep, rec.CheckedGen, false) {
			return "", true
		}
		_, _, ax, _ := hashAtGen(rs.depRec, rec.CheckedGen)
		return ax, true
	case rippleSource:
		if h := rec.UpstreamSourceHashes[rs.dep]; h != "" {
			return h, true
		}
		if rec.CheckedGen == 0 || !rec.PrintsProofs || !rs.hasDep {
			return "", true
		}
		if _, cand := rs.allReach[consumer]; !cand {
			return "", true
		}
		if !rs.exact && !reachesAtGen(s.file.Modules, consumer, rs.dep, rec.CheckedGen, false) {
			return "", true
		}
		_, _, _, src := hashAtGen(rs.depRec, rec.CheckedGen)
		return src, true
	default:
		if h := rec.UpstreamExportHashes[rs.dep]; h != "" {
			return h, true
		}
		if rec.CheckedGen == 0 || !rs.hasDep {
			return "", true
		}
		if rec.AllDepsPrivate {
			if _, cand := rs.allReach[consumer]; !cand {
				return "", true
			}
			if !rs.exact && !reachesAtGen(s.file.Modules, consumer, rs.dep, rec.CheckedGen, false) {
				return "", true
			}
			_, priv, _, _ := hashAtGen(rs.depRec, rec.CheckedGen)
			return priv, true
		}
		if len(rec.ImportAllDeps) > 0 {
			if _, cand := rs.privReach[consumer]; cand {
				if rs.exact || reachesAtGen(s.file.Modules, consumer, rs.dep, rec.CheckedGen, true) {
					_, priv, _, _ := hashAtGen(rs.depRec, rec.CheckedGen)
					return priv, true
				}
			}
		}
		if slices.Contains(rec.LocalDeps, rs.dep) {
			pub, _, _, _ := hashAtGen(rs.depRec, rec.CheckedGen)
			return pub, true
		}
		return "", true
	}
}

func depHasPotentiallyStaleHash(depRec baselineRecord, st *staleCheckState, checkAx, checkSrc bool) (mayExp, mayPriv, mayAx, maySrc bool) {
	check := func(pub, priv, ax, src string) {
		if st.needExp && pub != "" && pub != st.expHash {
			mayExp = true
		}
		if st.needPrivExp && priv != "" && priv != st.privExpHash {
			mayPriv = true
		}
		if checkAx && st.needAx && ax != "" && ax != st.axDigest {
			mayAx = true
		}
		if checkSrc && st.needSrc && src != "" && src != st.srcHash {
			maySrc = true
		}
	}
	check(depRec.OleanExportHash, depRec.effectivePrivateExportHash(), depRec.AxiomDigest, depRec.SourceHash)
	for _, sp := range depRec.HashHistory {
		check(sp.OleanExportHash, sp.effectivePrivateExportHash(), sp.AxiomDigest, sp.SourceHash)
	}
	return mayExp, mayPriv, mayAx, maySrc
}

func shiftRecordGens(rec baselineRecord, offset uint64) baselineRecord {
	if offset == 0 {
		return rec
	}
	if rec.CheckedGen > 0 {
		rec.CheckedGen += offset
	}
	if len(rec.HashHistory) > 0 {
		hh := make([]baselineHashSpan, len(rec.HashHistory))
		for i, sp := range rec.HashHistory {
			sp.UntilGen += offset
			hh[i] = sp
		}
		rec.HashHistory = hh
	}
	if len(rec.DepsHistory) > 0 {
		dh := make([]baselineDepsSpan, len(rec.DepsHistory))
		for i, sp := range rec.DepsHistory {
			sp.UntilGen += offset
			sp.LocalDeps = slices.Clone(sp.LocalDeps)
			sp.ImportAllDeps = slices.Clone(sp.ImportAllDeps)
			dh[i] = sp
		}
		rec.DepsHistory = dh
	}
	return rec
}

func maxRecordGen(rec baselineRecord) uint64 {
	g := rec.CheckedGen
	if n := len(rec.HashHistory); n > 0 && rec.HashHistory[n-1].UntilGen > g {
		g = rec.HashHistory[n-1].UntilGen
	}
	if n := len(rec.DepsHistory); n > 0 && rec.DepsHistory[n-1].UntilGen > g {
		g = rec.DepsHistory[n-1].UntilGen
	}
	return g
}

func recordHashesEqual(a, b baselineRecord) bool {
	return a.OleanExportHash == b.OleanExportHash &&
		a.effectivePrivateExportHash() == b.effectivePrivateExportHash() &&
		a.AxiomDigest == b.AxiomDigest &&
		a.SourceHash == b.SourceHash
}

func recordDepsEqual(a, b baselineRecord) bool {
	return a.AllDepsPrivate == b.AllDepsPrivate &&
		slices.Equal(a.LocalDeps, b.LocalDeps) &&
		slices.Equal(a.ImportAllDeps, b.ImportAllDeps)
}

func depsHistoryEqual(a, b []baselineDepsSpan) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].UntilGen != b[i].UntilGen ||
			a[i].AllDepsPrivate != b[i].AllDepsPrivate ||
			!slices.Equal(a[i].LocalDeps, b[i].LocalDeps) ||
			!slices.Equal(a[i].ImportAllDeps, b[i].ImportAllDeps) {
			return false
		}
	}
	return true
}

func appendHashSpan(hist []baselineHashSpan, sp baselineHashSpan) []baselineHashSpan {
	if n := len(hist); n > 0 && hist[n-1].UntilGen == sp.UntilGen {
		hist[n-1] = sp
		return hist
	}
	return append(hist, sp)
}

func appendDepsSpan(hist []baselineDepsSpan, sp baselineDepsSpan) []baselineDepsSpan {
	if n := len(hist); n > 0 && hist[n-1].UntilGen == sp.UntilGen {
		hist[n-1] = sp
		return hist
	}
	return append(hist, sp)
}

func mergeRecordHistories(
	drec, lrec baselineRecord,
	donorHasEpoch bool,
	offset uint64,
	tailUntil uint64,
) ([]baselineHashSpan, []baselineDepsSpan) {
	var combinedHash []baselineHashSpan
	if donorHasEpoch {
		combinedHash = append(combinedHash, drec.HashHistory...)
		combinedHash = appendHashSpan(combinedHash, baselineHashSpan{
			UntilGen:          offset + 1,
			OleanExportHash:   drec.OleanExportHash,
			PrivateExportHash: drec.PrivateExportHash,
			AxiomDigest:       drec.AxiomDigest,
			SourceHash:        drec.SourceHash,
		})
	}
	for _, sp := range lrec.HashHistory {
		if donorHasEpoch && sp.UntilGen <= offset+1 {
			continue
		}
		combinedHash = appendHashSpan(combinedHash, sp)
	}
	if tailUntil > 0 {
		combinedHash = appendHashSpan(combinedHash, baselineHashSpan{
			UntilGen:          tailUntil,
			OleanExportHash:   lrec.OleanExportHash,
			PrivateExportHash: lrec.PrivateExportHash,
			AxiomDigest:       lrec.AxiomDigest,
			SourceHash:        lrec.SourceHash,
		})
	}

	var combinedDeps []baselineDepsSpan
	if donorHasEpoch {
		combinedDeps = append(combinedDeps, drec.DepsHistory...)
		combinedDeps = appendDepsSpan(combinedDeps, baselineDepsSpan{
			UntilGen:       offset + 1,
			LocalDeps:      slices.Clone(drec.LocalDeps),
			AllDepsPrivate: drec.AllDepsPrivate,
			ImportAllDeps:  slices.Clone(drec.ImportAllDeps),
		})
	}
	for _, sp := range lrec.DepsHistory {
		if donorHasEpoch && sp.UntilGen <= offset+1 {
			continue
		}
		sp.LocalDeps = slices.Clone(sp.LocalDeps)
		sp.ImportAllDeps = slices.Clone(sp.ImportAllDeps)
		combinedDeps = appendDepsSpan(combinedDeps, sp)
	}
	if tailUntil > 0 {
		combinedDeps = appendDepsSpan(combinedDeps, baselineDepsSpan{
			UntilGen:       tailUntil,
			LocalDeps:      slices.Clone(lrec.LocalDeps),
			AllDepsPrivate: lrec.AllDepsPrivate,
			ImportAllDeps:  slices.Clone(lrec.ImportAllDeps),
		})
	}
	return combinedHash, combinedDeps
}

func mergeBaselineFiles(
	donor, local *baselineFile,
	projectRoot, head string,
	materialize bool,
	materializedCleanHead string,
) *baselineFile {
	var filteredLocal map[string]baselineRecord
	if local != nil && len(local.Modules) > 0 {
		filteredLocal = make(map[string]baselineRecord, len(local.Modules))
		for mod, rec := range local.Modules {
			if !localRecordMatchesHead(rec, projectRoot, head) {
				continue
			}
			filteredLocal[mod] = cloneBaselineRecord(rec)
		}
	}

	if donor == nil || len(donor.Modules) == 0 {
		if len(filteredLocal) == 0 {
			return &baselineFile{Version: baselineSchemaVersion, Modules: map[string]baselineRecord{}}
		}
		return &baselineFile{
			Version: local.Version,
			Gen:     local.Gen,
			Modules: filteredLocal,
		}
	}

	out := cloneBaselineFile(donor)
	if materialize {
		for mod, rec := range out.Modules {
			rec.GitHead = head
			rec.CleanGitHead = materializedCleanHead
			out.Modules[mod] = rec
		}
	}
	if len(filteredLocal) == 0 {
		return out
	}

	donorHasEpoch := false
	offset := out.Gen
	for _, rec := range out.Modules {
		if !rec.DepOnly && rec.CheckedGen > 0 {
			donorHasEpoch = true
		}
		if g := maxRecordGen(rec); g > offset {
			offset = g
		}
	}
	if offset == 0 && donorHasEpoch {
		offset = 1
	}

	shiftedLocal := make(map[string]baselineRecord, len(filteredLocal))
	maxGen := offset
	if local.Gen+offset > maxGen {
		maxGen = local.Gen + offset
	}
	for mod, lrec := range filteredLocal {
		shifted := shiftRecordGens(lrec, offset)
		if g := maxRecordGen(shifted); g > maxGen {
			maxGen = g
		}
		shiftedLocal[mod] = shifted
	}

	tailUntil := maxGen + 1
	hasShadowedTail := false
	for mod, lrec := range shiftedLocal {
		drec, inDonor := out.Modules[mod]
		if !inDonor {
			rec := cloneBaselineRecord(lrec)
			if donorHasEpoch {
				rec.HashHistory = append([]baselineHashSpan{{UntilGen: offset + 1}}, rec.HashHistory...)
				rec.DepsHistory = append([]baselineDepsSpan{{UntilGen: offset + 1}}, rec.DepsHistory...)
			}
			out.Modules[mod] = rec
			continue
		}
		if lrec.DepOnly && !drec.DepOnly {
			if recordHashesEqual(lrec, drec) && recordDepsEqual(lrec, drec) &&
				len(lrec.HashHistory) == 0 && len(lrec.DepsHistory) == 0 {
				continue
			}
			rec := cloneBaselineRecord(drec)
			rec.HashHistory, rec.DepsHistory = mergeRecordHistories(drec, lrec, donorHasEpoch, offset, tailUntil)
			out.Modules[mod] = rec
			hasShadowedTail = true
			continue
		}
		rec := cloneBaselineRecord(lrec)
		if donorHasEpoch {
			rec.HashHistory, rec.DepsHistory = mergeRecordHistories(drec, rec, true, offset, 0)
		}
		out.Modules[mod] = rec
	}

	if hasShadowedTail && tailUntil > maxGen {
		maxGen = tailUntil
	}
	out.Version = baselineSchemaVersion
	out.Gen = maxGen
	gcBaselineFile(out)
	return out
}

func wordRangeMask(wordIdx, lo, hi int) uint64 {
	wStart := wordIdx * 64
	wEnd := wStart + 64
	if hi <= wStart || lo >= wEnd {
		return 0
	}
	startBit := 0
	if lo > wStart {
		startBit = lo - wStart
	}
	endBit := 64
	if hi < wEnd {
		endBit = hi - wStart
	}
	if endBit-startBit >= 64 {
		return ^uint64(0)
	}
	return ((uint64(1) << (endBit - startBit)) - 1) << startBit
}

func hasBitInRange(bits []uint64, lo, hi int) bool {
	if lo >= hi {
		return false
	}
	wLo := lo / 64
	wHi := (hi - 1) / 64
	for w := wLo; w <= wHi; w++ {
		if bits[w]&wordRangeMask(w, lo, hi) != 0 {
			return true
		}
	}
	return false
}

func hasAnyBit(bits []uint64) bool {
	for _, v := range bits {
		if v != 0 {
			return true
		}
	}
	return false
}

const (
	histMaskPub uint8 = 1 << iota
	histMaskPriv
	histMaskAx
	histMaskSrc
)

const (
	depsMaskLocal uint8 = 1 << iota
	depsMaskImpAll
)

type maskedHashSpan struct {
	until uint64
	mask  uint8
	pub   string
	priv  string
	ax    string
	src   string
}

type maskedDepsSpan struct {
	until         uint64
	mask          uint8
	localDeps     []string
	importAllDeps []string
}

func mergeMaskedHashSpans(a, b maskedHashSpan) (maskedHashSpan, bool) {
	overlap := a.mask & b.mask
	if overlap&histMaskPub != 0 && a.pub != b.pub {
		return maskedHashSpan{}, false
	}
	if overlap&histMaskPriv != 0 && a.priv != b.priv {
		return maskedHashSpan{}, false
	}
	if overlap&histMaskAx != 0 && a.ax != b.ax {
		return maskedHashSpan{}, false
	}
	if overlap&histMaskSrc != 0 && a.src != b.src {
		return maskedHashSpan{}, false
	}
	out := maskedHashSpan{
		until: b.until,
		mask:  a.mask | b.mask,
		pub:   a.pub,
		priv:  a.priv,
		ax:    a.ax,
		src:   a.src,
	}
	if a.mask&histMaskPub == 0 {
		out.pub = b.pub
	}
	if a.mask&histMaskPriv == 0 {
		out.priv = b.priv
	}
	if a.mask&histMaskAx == 0 {
		out.ax = b.ax
	}
	if a.mask&histMaskSrc == 0 {
		out.src = b.src
	}
	if out.mask&(histMaskPub|histMaskPriv) == (histMaskPub|histMaskPriv) && out.pub != "" && out.priv == "" {
		return maskedHashSpan{}, false
	}
	return out, true
}

func maskedHashSpanMatchesRecord(sp maskedHashSpan, rec baselineRecord, curPriv string) bool {
	if sp.mask&histMaskPub != 0 && sp.pub != rec.OleanExportHash {
		return false
	}
	if sp.mask&histMaskPriv != 0 && sp.priv != curPriv {
		return false
	}
	if sp.mask&histMaskAx != 0 && sp.ax != rec.AxiomDigest {
		return false
	}
	if sp.mask&histMaskSrc != 0 && sp.src != rec.SourceHash {
		return false
	}
	return true
}

func mergeMaskedDepsSpans(a, b maskedDepsSpan) (maskedDepsSpan, bool) {
	overlap := a.mask & b.mask
	if overlap&depsMaskLocal != 0 && !slices.Equal(a.localDeps, b.localDeps) {
		return maskedDepsSpan{}, false
	}
	if overlap&depsMaskImpAll != 0 && !slices.Equal(a.importAllDeps, b.importAllDeps) {
		return maskedDepsSpan{}, false
	}
	out := maskedDepsSpan{
		until:         b.until,
		mask:          a.mask | b.mask,
		localDeps:     a.localDeps,
		importAllDeps: a.importAllDeps,
	}
	if a.mask&depsMaskLocal == 0 {
		out.localDeps = b.localDeps
	}
	if a.mask&depsMaskImpAll == 0 {
		out.importAllDeps = b.importAllDeps
	}
	return out, true
}

func maskedDepsSpanMatchesRecord(sp maskedDepsSpan, rec baselineRecord) bool {
	if sp.mask&depsMaskLocal != 0 && !slices.Equal(sp.localDeps, rec.LocalDeps) {
		return false
	}
	if sp.mask&depsMaskImpAll != 0 && !slices.Equal(sp.importAllDeps, rec.ImportAllDeps) {
		return false
	}
	return true
}

func hasModBitInRange(slab []uint64, modID, words, lo, hi int) bool {
	if len(slab) == 0 || lo >= hi {
		return false
	}
	return hasBitInRange(slab[modID*words:(modID+1)*words], lo, hi)
}

func hasModAnyBit(slab []uint64, modID, words int) bool {
	if len(slab) == 0 {
		return false
	}
	return hasAnyBit(slab[modID*words:(modID+1)*words])
}

func propagateGenBits(
	f *baselineFile,
	idToMod []string,
	modToID map[string]int,
	gens []uint64,
	genIdx map[uint64]int,
	words int,
	useImportAll bool,
	seedFn func(rec baselineRecord) ([]string, bool),
) []uint64 {
	nMods := len(idToMod)
	var seenSlab, pendSlab []uint64
	var inQueue []bool
	var queue []int

	for _, rec := range f.Modules {
		if rec.DepOnly || rec.CheckedGen == 0 {
			continue
		}
		deps, ok := seedFn(rec)
		if !ok || len(deps) == 0 {
			continue
		}
		bit := genIdx[rec.CheckedGen]
		w := bit / 64
		m := uint64(1) << (bit % 64)
		for _, d := range deps {
			dID, ok := modToID[d]
			if !ok {
				continue
			}
			if seenSlab == nil {
				seenSlab = make([]uint64, nMods*words)
				pendSlab = make([]uint64, nMods*words)
				inQueue = make([]bool, nMods)
				queue = make([]int, 0, nMods)
			}
			idx := dID*words + w
			if seenSlab[idx]&m == 0 {
				seenSlab[idx] |= m
				pendSlab[idx] |= m
				if !inQueue[dID] {
					inQueue[dID] = true
					queue = append(queue, dID)
				}
			}
		}
	}
	if seenSlab == nil {
		return nil
	}

	delta := make([]uint64, words)
	propagateRange := func(deps []string, lo, hi int) {
		if lo >= hi || len(deps) == 0 {
			return
		}
		wLo := lo / 64
		wHi := (hi - 1) / 64
		any := false
		for w := wLo; w <= wHi; w++ {
			if delta[w]&wordRangeMask(w, lo, hi) != 0 {
				any = true
				break
			}
		}
		if !any {
			return
		}
		for _, d := range deps {
			dID, ok := modToID[d]
			if !ok {
				continue
			}
			added := false
			base := dID * words
			for w := wLo; w <= wHi; w++ {
				add := (delta[w] & wordRangeMask(w, lo, hi)) &^ seenSlab[base+w]
				if add != 0 {
					seenSlab[base+w] |= add
					pendSlab[base+w] |= add
					added = true
				}
			}
			if added && !inQueue[dID] {
				inQueue[dID] = true
				queue = append(queue, dID)
			}
		}
	}

	for head := 0; head < len(queue); head++ {
		u := queue[head]
		inQueue[u] = false
		base := u * words
		copy(delta, pendSlab[base:base+words])
		clear(pendSlab[base : base+words])
		rec := f.Modules[idToMod[u]]
		if len(rec.DepsHistory) == 0 {
			deps := rec.LocalDeps
			if useImportAll {
				deps = rec.ImportAllDeps
			}
			propagateRange(deps, 0, len(gens))
			continue
		}
		var prevUntil uint64
		for _, sp := range rec.DepsHistory {
			lo, _ := slices.BinarySearch(gens, prevUntil)
			hi, _ := slices.BinarySearch(gens, sp.UntilGen)
			deps := sp.LocalDeps
			if useImportAll {
				deps = sp.ImportAllDeps
			}
			propagateRange(deps, lo, hi)
			prevUntil = sp.UntilGen
		}
		lo, _ := slices.BinarySearch(gens, prevUntil)
		deps := rec.LocalDeps
		if useImportAll {
			deps = rec.ImportAllDeps
		}
		propagateRange(deps, lo, len(gens))
	}
	return seenSlab
}

func orBitSlabs(a, b []uint64) []uint64 {
	if len(a) == 0 {
		return b
	}
	if len(b) == 0 {
		return a
	}
	out := slices.Clone(a)
	for i, v := range b {
		out[i] |= v
	}
	return out
}

func propagateChannelObs(
	f *baselineFile,
	idToMod []string,
	modToID map[string]int,
	gens []uint64,
	genIdx map[uint64]int,
	words int,
	useImportAll bool,
	seedFn func(rec baselineRecord) ([]string, bool),
	overrideFn func(rec baselineRecord) map[string]string,
) (hashObs, depsObs []uint64) {
	noOvSlab := propagateGenBits(f, idToMod, modToID, gens, genIdx, words, useImportAll, func(rec baselineRecord) ([]string, bool) {
		deps, ok := seedFn(rec)
		if !ok || len(deps) == 0 || len(overrideFn(rec)) > 0 {
			return nil, false
		}
		return deps, true
	})

	var withOvByGen map[int][]baselineRecord
	for _, rec := range f.Modules {
		if rec.DepOnly || rec.CheckedGen == 0 {
			continue
		}
		deps, ok := seedFn(rec)
		if !ok || len(deps) == 0 || len(overrideFn(rec)) == 0 {
			continue
		}
		gIdx := genIdx[rec.CheckedGen]
		if withOvByGen == nil {
			withOvByGen = make(map[int][]baselineRecord)
		}
		withOvByGen[gIdx] = append(withOvByGen[gIdx], rec)
	}
	if len(withOvByGen) == 0 {
		return noOvSlab, noOvSlab
	}

	ovReach := propagateGenBits(f, idToMod, modToID, gens, genIdx, words, useImportAll, func(rec baselineRecord) ([]string, bool) {
		deps, ok := seedFn(rec)
		if !ok || len(deps) == 0 || len(overrideFn(rec)) == 0 {
			return nil, false
		}
		return deps, true
	})
	if len(ovReach) == 0 {
		return noOvSlab, noOvSlab
	}
	depsObs = orBitSlabs(noOvSlab, ovReach)
	ovHash := slices.Clone(ovReach)

	for gIdx, consumers := range withOvByGen {
		w := gIdx / 64
		m := uint64(1) << (gIdx % 64)
		if len(consumers) == 1 {
			for d, val := range overrideFn(consumers[0]) {
				if val == "" {
					continue
				}
				if dID, ok := modToID[d]; ok {
					ovHash[dID*words+w] &^= m
				}
			}
			continue
		}

		ovCount := make(map[string]int)
		for _, rec := range consumers {
			for d, val := range overrideFn(rec) {
				if val != "" {
					ovCount[d]++
				}
			}
		}
		var partial []string
		for d, cnt := range ovCount {
			dID, ok := modToID[d]
			if !ok {
				continue
			}
			if cnt == len(consumers) {
				ovHash[dID*words+w] &^= m
				continue
			}
			if ovHash[dID*words+w]&m == 0 {
				continue
			}
			if len(noOvSlab) > 0 && noOvSlab[dID*words+w]&m != 0 {
				continue
			}
			partial = append(partial, d)
		}
		if len(partial) == 0 {
			continue
		}

		g := gens[gIdx]
		modToLocal := make([]int, len(idToMod))
		var activeToMod []int
		for uID := range idToMod {
			if ovReach[uID*words+w]&m != 0 {
				modToLocal[uID] = len(activeToMod)
				activeToMod = append(activeToMod, uID)
			} else {
				modToLocal[uID] = -1
			}
		}
		nActive := len(activeToMod)
		adj := make([][]int, nActive)
		inDeg := make([]int, nActive)
		for uLocal, uID := range activeToMod {
			ld, _, impAll := depsAtGen(f.Modules[idToMod[uID]], g)
			nextDeps := ld
			if useImportAll {
				nextDeps = impAll
			}
			for _, d := range nextDeps {
				if dID, ok := modToID[d]; ok {
					if dLocal := modToLocal[dID]; dLocal >= 0 {
						adj[uLocal] = append(adj[uLocal], dLocal)
						inDeg[dLocal]++
					}
				}
			}
		}

		cWords := (len(consumers) + 63) / 64
		cReach := make([]uint64, nActive*cWords)
		partialIdx := make(map[string]int, len(partial))
		for pIdx, d := range partial {
			partialIdx[d] = pIdx
		}
		ovMasks := make([]uint64, len(partial)*cWords)
		for cIdx, rec := range consumers {
			cw := cIdx / 64
			cm := uint64(1) << (cIdx % 64)
			deps, _ := seedFn(rec)
			for _, d := range deps {
				if dID, ok := modToID[d]; ok {
					if dLocal := modToLocal[dID]; dLocal >= 0 {
						cReach[dLocal*cWords+cw] |= cm
					}
				}
			}
			for d, val := range overrideFn(rec) {
				if val == "" {
					continue
				}
				if pIdx, ok := partialIdx[d]; ok {
					ovMasks[pIdx*cWords+cw] |= cm
				}
			}
		}

		topoQueue := make([]int, 0, nActive)
		for a := 0; a < nActive; a++ {
			if inDeg[a] == 0 {
				topoQueue = append(topoQueue, a)
			}
		}
		for head := 0; head < len(topoQueue); head++ {
			u := topoQueue[head]
			uBase := u * cWords
			for _, v := range adj[u] {
				vBase := v * cWords
				for cw := 0; cw < cWords; cw++ {
					cReach[vBase+cw] |= cReach[uBase+cw]
				}
				inDeg[v]--
				if inDeg[v] == 0 {
					topoQueue = append(topoQueue, v)
				}
			}
		}
		if len(topoQueue) < nActive {
			inWork := make([]bool, nActive)
			var work []int
			for a := 0; a < nActive; a++ {
				if inDeg[a] > 0 {
					inWork[a] = true
					work = append(work, a)
				}
			}
			for head := 0; head < len(work); head++ {
				u := work[head]
				inWork[u] = false
				uBase := u * cWords
				for _, v := range adj[u] {
					vBase := v * cWords
					changed := false
					for cw := 0; cw < cWords; cw++ {
						if add := cReach[uBase+cw] &^ cReach[vBase+cw]; add != 0 {
							cReach[vBase+cw] |= add
							changed = true
						}
					}
					if changed && !inWork[v] {
						inWork[v] = true
						work = append(work, v)
					}
				}
			}
		}

		for pIdx, d := range partial {
			dID := modToID[d]
			dLocal := modToLocal[dID]
			observedByNonOverrider := false
			rBase := dLocal * cWords
			oBase := pIdx * cWords
			for cw := 0; cw < cWords; cw++ {
				if cReach[rBase+cw]&^ovMasks[oBase+cw] != 0 {
					observedByNonOverrider = true
					break
				}
			}
			if !observedByNonOverrider {
				ovHash[dID*words+w] &^= m
			}
		}
	}

	hashObs = orBitSlabs(noOvSlab, ovHash)
	return hashObs, depsObs
}

func gcBaselineFile(f *baselineFile) {
	if f == nil || len(f.Modules) == 0 {
		if f != nil {
			f.Gen = 0
		}
		return
	}
	hasHistory := false
	hasDepOnly := false
	genSet := make(map[uint64]struct{})
	for _, rec := range f.Modules {
		if len(rec.HashHistory) > 0 || len(rec.DepsHistory) > 0 {
			hasHistory = true
		}
		if rec.DepOnly {
			hasDepOnly = true
			continue
		}
		if rec.CheckedGen > 0 {
			genSet[rec.CheckedGen] = struct{}{}
		}
	}
	if !hasHistory && !hasDepOnly {
		return
	}

	if hasHistory {
		if len(genSet) == 0 {
			for mod, rec := range f.Modules {
				if len(rec.HashHistory) > 0 || len(rec.DepsHistory) > 0 {
					rec.HashHistory = nil
					rec.DepsHistory = nil
					f.Modules[mod] = rec
				}
			}
		} else {
			gens := make([]uint64, 0, len(genSet))
			for g := range genSet {
				gens = append(gens, g)
			}
			slices.Sort(gens)
			genIdx := make(map[uint64]int, len(gens))
			for i, g := range gens {
				genIdx[g] = i
			}

			nMods := len(f.Modules)
			idToMod := make([]string, 0, nMods)
			modToID := make(map[string]int, nMods)
			for mod := range f.Modules {
				modToID[mod] = len(idToMod)
				idToMod = append(idToMod, mod)
			}

			words := (len(gens) + 63) / 64
			var obsPub []uint64
			for _, rec := range f.Modules {
				if rec.DepOnly || rec.CheckedGen == 0 || rec.AllDepsPrivate || len(rec.LocalDeps) == 0 {
					continue
				}
				bit := genIdx[rec.CheckedGen]
				w := bit / 64
				m := uint64(1) << (bit % 64)
				var impAllSet map[string]struct{}
				if len(rec.ImportAllDeps) > 0 {
					impAllSet = make(map[string]struct{}, len(rec.ImportAllDeps))
					for _, d := range rec.ImportAllDeps {
						impAllSet[d] = struct{}{}
					}
				}
				for _, d := range rec.LocalDeps {
					if rec.UpstreamExportHashes[d] != "" {
						continue
					}
					if _, isImpAll := impAllSet[d]; isImpAll {
						continue
					}
					dID, ok := modToID[d]
					if !ok {
						continue
					}
					if obsPub == nil {
						obsPub = make([]uint64, nMods*words)
					}
					obsPub[dID*words+w] |= m
				}
			}

			obsLocalPrivHash, obsLocalPrivDeps := propagateChannelObs(f, idToMod, modToID, gens, genIdx, words, false,
				func(rec baselineRecord) ([]string, bool) { return rec.LocalDeps, rec.AllDepsPrivate },
				func(rec baselineRecord) map[string]string { return rec.UpstreamExportHashes },
			)
			obsImpAllHash, obsImpAllDeps := propagateChannelObs(f, idToMod, modToID, gens, genIdx, words, true,
				func(rec baselineRecord) ([]string, bool) {
					return rec.ImportAllDeps, !rec.AllDepsPrivate && len(rec.ImportAllDeps) > 0
				},
				func(rec baselineRecord) map[string]string { return rec.UpstreamExportHashes },
			)
			obsAxHash, obsAxDeps := propagateChannelObs(f, idToMod, modToID, gens, genIdx, words, false,
				func(rec baselineRecord) ([]string, bool) { return rec.LocalDeps, rec.InspectsAxioms },
				func(rec baselineRecord) map[string]string { return rec.UpstreamAxiomDigests },
			)
			obsSrcHash, obsSrcDeps := propagateChannelObs(f, idToMod, modToID, gens, genIdx, words, false,
				func(rec baselineRecord) ([]string, bool) { return rec.LocalDeps, rec.PrintsProofs },
				func(rec baselineRecord) map[string]string { return rec.UpstreamSourceHashes },
			)

			for id, mod := range idToMod {
				rec := f.Modules[mod]
				changed := false
				if len(rec.HashHistory) > 0 {
					kept := make([]maskedHashSpan, 0, len(rec.HashHistory))
					var prevUntil uint64
					for _, sp := range rec.HashHistory {
						lo, _ := slices.BinarySearch(gens, prevUntil)
						hi, _ := slices.BinarySearch(gens, sp.UntilGen)
						prevUntil = sp.UntilGen
						var mask uint8
						if hasModBitInRange(obsPub, id, words, lo, hi) {
							mask |= histMaskPub
						}
						if hasModBitInRange(obsLocalPrivHash, id, words, lo, hi) || hasModBitInRange(obsImpAllHash, id, words, lo, hi) {
							mask |= histMaskPriv
						}
						if hasModBitInRange(obsAxHash, id, words, lo, hi) {
							mask |= histMaskAx
						}
						if hasModBitInRange(obsSrcHash, id, words, lo, hi) {
							mask |= histMaskSrc
						}
						if mask == 0 {
							continue
						}
						cur := maskedHashSpan{until: sp.UntilGen, mask: mask}
						if mask&histMaskPub != 0 {
							cur.pub = sp.OleanExportHash
						}
						if mask&histMaskPriv != 0 {
							cur.priv = sp.effectivePrivateExportHash()
						}
						if mask&histMaskAx != 0 {
							cur.ax = sp.AxiomDigest
						}
						if mask&histMaskSrc != 0 {
							cur.src = sp.SourceHash
						}
						if n := len(kept); n > 0 {
							if merged, ok := mergeMaskedHashSpans(kept[n-1], cur); ok {
								kept[n-1] = merged
								continue
							}
						}
						kept = append(kept, cur)
					}
					curPriv := rec.effectivePrivateExportHash()
					for len(kept) > 0 && maskedHashSpanMatchesRecord(kept[len(kept)-1], rec, curPriv) {
						kept = kept[:len(kept)-1]
					}
					var nextHash []baselineHashSpan
					if len(kept) > 0 {
						nextHash = make([]baselineHashSpan, len(kept))
						for i, k := range kept {
							sp := baselineHashSpan{UntilGen: k.until}
							if k.mask&histMaskPub != 0 {
								sp.OleanExportHash = k.pub
							}
							if k.mask&histMaskPriv != 0 && (k.mask&histMaskPub == 0 || k.priv != k.pub) {
								sp.PrivateExportHash = k.priv
							}
							if k.mask&histMaskAx != 0 {
								sp.AxiomDigest = k.ax
							}
							if k.mask&histMaskSrc != 0 {
								sp.SourceHash = k.src
							}
							nextHash[i] = sp
						}
					}
					if !slices.Equal(rec.HashHistory, nextHash) {
						rec.HashHistory = nextHash
						changed = true
					}
				}
				if len(rec.DepsHistory) > 0 {
					kept := make([]maskedDepsSpan, 0, len(rec.DepsHistory))
					var prevUntil uint64
					for _, sp := range rec.DepsHistory {
						lo, _ := slices.BinarySearch(gens, prevUntil)
						hi, _ := slices.BinarySearch(gens, sp.UntilGen)
						prevUntil = sp.UntilGen
						var mask uint8
						if hasModBitInRange(obsLocalPrivDeps, id, words, lo, hi) ||
							hasModBitInRange(obsAxDeps, id, words, lo, hi) ||
							hasModBitInRange(obsSrcDeps, id, words, lo, hi) {
							mask |= depsMaskLocal
						}
						if hasModBitInRange(obsImpAllDeps, id, words, lo, hi) {
							mask |= depsMaskImpAll
						}
						if mask == 0 {
							continue
						}
						cur := maskedDepsSpan{until: sp.UntilGen, mask: mask}
						if mask&depsMaskLocal != 0 {
							cur.localDeps = sp.LocalDeps
						}
						if mask&depsMaskImpAll != 0 {
							cur.importAllDeps = sp.ImportAllDeps
						}
						if n := len(kept); n > 0 {
							if merged, ok := mergeMaskedDepsSpans(kept[n-1], cur); ok {
								kept[n-1] = merged
								continue
							}
						}
						kept = append(kept, cur)
					}
					for len(kept) > 0 && maskedDepsSpanMatchesRecord(kept[len(kept)-1], rec) {
						kept = kept[:len(kept)-1]
					}
					var nextDeps []baselineDepsSpan
					if len(kept) > 0 {
						nextDeps = make([]baselineDepsSpan, len(kept))
						for i, k := range kept {
							sp := baselineDepsSpan{UntilGen: k.until}
							if k.mask&depsMaskLocal != 0 {
								sp.LocalDeps = k.localDeps
							}
							if k.mask&depsMaskImpAll != 0 {
								sp.ImportAllDeps = k.importAllDeps
							}
							nextDeps[i] = sp
						}
					}
					if !depsHistoryEqual(rec.DepsHistory, nextDeps) {
						rec.DepsHistory = nextDeps
						changed = true
					}
				}
				if changed {
					f.Modules[mod] = rec
				}
			}

			if hasDepOnly {
				for id, mod := range idToMod {
					if !f.Modules[mod].DepOnly {
						continue
					}
					if !hasModAnyBit(obsPub, id, words) &&
						!hasModAnyBit(obsLocalPrivDeps, id, words) &&
						!hasModAnyBit(obsImpAllDeps, id, words) &&
						!hasModAnyBit(obsAxDeps, id, words) &&
						!hasModAnyBit(obsSrcDeps, id, words) {
						delete(f.Modules, mod)
					}
				}
				return
			}
		}
	}

	if !hasDepOnly {
		return
	}
	reachable := make(map[string]struct{}, len(f.Modules))
	var queue []string
	enqueue := func(m string) {
		if _, seen := reachable[m]; !seen {
			reachable[m] = struct{}{}
			queue = append(queue, m)
		}
	}
	for mod, rec := range f.Modules {
		if !rec.DepOnly && rec.CheckedGen > 0 {
			enqueue(mod)
		}
	}
	for head := 0; head < len(queue); head++ {
		rec, ok := f.Modules[queue[head]]
		if !ok {
			continue
		}
		for _, d := range rec.LocalDeps {
			enqueue(d)
		}
		for _, d := range rec.ImportAllDeps {
			enqueue(d)
		}
		for _, sp := range rec.DepsHistory {
			for _, d := range sp.LocalDeps {
				enqueue(d)
			}
			for _, d := range sp.ImportAllDeps {
				enqueue(d)
			}
		}
	}
	for mod, rec := range f.Modules {
		if rec.DepOnly {
			if _, ok := reachable[mod]; !ok {
				delete(f.Modules, mod)
			}
		}
	}
}
