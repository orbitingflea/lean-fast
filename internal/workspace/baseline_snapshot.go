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

func latestChangeGen(r baselineRecord) uint64 {
	var g uint64
	if n := len(r.HashHistory); n > 0 {
		g = r.HashHistory[n-1].UntilGen
	}
	if n := len(r.DepsHistory); n > 0 && r.DepsHistory[n-1].UntilGen > g {
		g = r.DepsHistory[n-1].UntilGen
	}
	return g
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
		seenAll := make(map[string]struct{}, len(rec.LocalDeps))
		seenPriv := make(map[string]struct{}, len(rec.ImportAllDeps))
		addEdges(s.revAll, seenAll, mod, rec.LocalDeps)
		addEdges(s.revImportAll, seenPriv, mod, rec.ImportAllDeps)
		for _, sp := range rec.DepsHistory {
			addEdges(s.revAll, seenAll, mod, sp.LocalDeps)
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
	for i := range rec.HashHistory {
		rec.HashHistory[i].UntilGen += offset
	}
	for i := range rec.DepsHistory {
		rec.DepsHistory[i].UntilGen += offset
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

	maxGen := offset
	var shadowedDepOnly map[string]baselineRecord
	for mod, lrec := range filteredLocal {
		lrec = shiftRecordGens(lrec, offset)
		if g := maxRecordGen(lrec); g > maxGen {
			maxGen = g
		}
		drec, inDonor := out.Modules[mod]
		if !inDonor {
			if donorHasEpoch {
				lrec.HashHistory = append([]baselineHashSpan{{UntilGen: offset + 1}}, lrec.HashHistory...)
				lrec.DepsHistory = append([]baselineDepsSpan{{UntilGen: offset + 1}}, lrec.DepsHistory...)
			}
			out.Modules[mod] = lrec
			continue
		}
		if lrec.DepOnly && !drec.DepOnly {
			if !recordHashesEqual(lrec, drec) || !recordDepsEqual(lrec, drec) {
				if shadowedDepOnly == nil {
					shadowedDepOnly = make(map[string]baselineRecord)
				}
				shadowedDepOnly[mod] = lrec
			}
			continue
		}
		if donorHasEpoch {
			var combinedHash []baselineHashSpan
			combinedHash = append(combinedHash, drec.HashHistory...)
			combinedHash = appendHashSpan(combinedHash, baselineHashSpan{
				UntilGen:          offset + 1,
				OleanExportHash:   drec.OleanExportHash,
				PrivateExportHash: drec.PrivateExportHash,
				AxiomDigest:       drec.AxiomDigest,
				SourceHash:        drec.SourceHash,
			})
			combinedHash = append(combinedHash, lrec.HashHistory...)
			lrec.HashHistory = combinedHash

			var combinedDeps []baselineDepsSpan
			combinedDeps = append(combinedDeps, drec.DepsHistory...)
			combinedDeps = appendDepsSpan(combinedDeps, baselineDepsSpan{
				UntilGen:       offset + 1,
				LocalDeps:      slices.Clone(drec.LocalDeps),
				AllDepsPrivate: drec.AllDepsPrivate,
				ImportAllDeps:  slices.Clone(drec.ImportAllDeps),
			})
			combinedDeps = append(combinedDeps, lrec.DepsHistory...)
			lrec.DepsHistory = combinedDeps
		}
		out.Modules[mod] = lrec
	}

	if len(shadowedDepOnly) > 0 {
		localOnly := &baselineFile{Version: baselineSchemaVersion, Gen: maxGen, Modules: make(map[string]baselineRecord, len(filteredLocal))}
		for mod, lrec := range filteredLocal {
			localOnly.Modules[mod] = shiftRecordGens(lrec, offset)
		}
		localSnap := newBaselineSnapshot(localOnly)
		depsChanged := false
		for mod, lrec := range shadowedDepOnly {
			if !recordDepsEqual(lrec, out.Modules[mod]) {
				depsChanged = true
				break
			}
		}
		for mod, rec := range out.Modules {
			if rec.DepOnly || rec.CheckedGen <= offset {
				continue
			}
			var depsToCheck []string
			if depsChanged {
				depsToCheck = make([]string, 0, len(localOnly.Modules))
				for d := range localOnly.Modules {
					if d != mod {
						depsToCheck = append(depsToCheck, d)
					}
				}
			} else {
				depsToCheck = make([]string, 0, len(shadowedDepOnly))
				for dep := range shadowedDepOnly {
					depsToCheck = append(depsToCheck, dep)
				}
			}
			changed := false
			for _, dep := range depsToCheck {
				if h, isPriv, ok := localSnap.ObservedExportHash(mod, dep); ok {
					if rec.UpstreamExportHashes == nil {
						rec.UpstreamExportHashes = make(map[string]string)
					}
					rec.UpstreamExportHashes[dep] = h
					if isPriv {
						if rec.PrivateExportDeps == nil {
							rec.PrivateExportDeps = make(map[string]bool)
						}
						rec.PrivateExportDeps[dep] = true
					}
					changed = true
				}
				if ax, ok := localSnap.ObservedAxiomDigest(mod, dep); ok {
					if rec.UpstreamAxiomDigests == nil {
						rec.UpstreamAxiomDigests = make(map[string]string)
					}
					rec.UpstreamAxiomDigests[dep] = ax
					changed = true
				}
				if src, ok := localSnap.ObservedSourceHash(mod, dep); ok {
					if rec.UpstreamSourceHashes == nil {
						rec.UpstreamSourceHashes = make(map[string]string)
					}
					rec.UpstreamSourceHashes[dep] = src
					changed = true
				}
			}
			if changed {
				out.Modules[mod] = rec
			}
		}
	}

	if local.Gen+offset > maxGen {
		maxGen = local.Gen + offset
	}
	out.Version = baselineSchemaVersion
	out.Gen = maxGen
	gcBaselineFile(out)
	return out
}

func gcBaselineFile(f *baselineFile) {
	if f == nil || len(f.Modules) == 0 {
		if f != nil {
			f.Gen = 0
		}
		return
	}
	var minGen uint64
	hasDepOnly := false
	for _, rec := range f.Modules {
		if rec.DepOnly {
			hasDepOnly = true
			continue
		}
		if rec.CheckedGen > 0 && (minGen == 0 || rec.CheckedGen < minGen) {
			minGen = rec.CheckedGen
		}
	}
	if minGen > 0 {
		for mod, rec := range f.Modules {
			changed := false
			if len(rec.HashHistory) > 0 {
				kept := rec.HashHistory[:0]
				for _, sp := range rec.HashHistory {
					if sp.UntilGen > minGen {
						kept = append(kept, sp)
					} else {
						changed = true
					}
				}
				if len(kept) == 0 {
					rec.HashHistory = nil
				} else if changed {
					rec.HashHistory = slices.Clone(kept)
				}
			}
			if len(rec.DepsHistory) > 0 {
				kept := rec.DepsHistory[:0]
				for _, sp := range rec.DepsHistory {
					if sp.UntilGen > minGen {
						kept = append(kept, sp)
					} else {
						changed = true
					}
				}
				if len(kept) == 0 {
					rec.DepsHistory = nil
				} else if changed {
					rec.DepsHistory = slices.Clone(kept)
				}
			}
			if changed {
				f.Modules[mod] = rec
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
		if !rec.DepOnly {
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
