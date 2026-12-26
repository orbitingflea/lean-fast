//go:build formal

package check

import (
	"context"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"strconv"
	"testing"

	"github.com/orbitingflea/lean-fast/abstract"
	"github.com/orbitingflea/lean-fast/internal/store"
	"github.com/orbitingflea/lean-fast/internal/toolchain"
	"github.com/orbitingflea/lean-fast/internal/workspace"
)

func oracleCeilRat(est abstract.MiB, mult float64) (*big.Int, bool) {
	r := new(big.Rat).SetFloat64(mult)
	if r == nil {
		return nil, false
	}
	prod := new(big.Rat).Mul(r, new(big.Rat).SetInt64(int64(est)))
	q, rem := new(big.Int).QuoRem(prod.Num(), prod.Denom(), new(big.Int))
	if rem.Sign() > 0 {
		q.Add(q, big.NewInt(1))
	}
	return q, true
}

// TestFormalDynamicRamLattice verifies I5 across dense/extreme grids for
// nextRamEstimate, computeDynamicClaimMiB, decodeRamHistoryJSON, and SQLite persistence.
func TestFormalDynamicRamLattice(t *testing.T) {
	prevs := []abstract.MiB{100, 128, 255, 256, 512, 1000, 2000, 4096, 65536, 1 << 20}
	for p := abstract.MiB(-2); p <= 64; p++ {
		prevs = append(prevs, p)
	}
	samples := []abstract.MiB{0, 1, 2, 5, 9, 10, 11, 50, 100, 256, 1000, 2000, 4096, 1 << 20}
	for _, prev := range prevs {
		var last abstract.MiB
		for si, sample := range samples {
			got := nextRamEstimate(prev, sample)
			if prev <= 0 {
				if got != sample {
					t.Fatalf("I5 nextRamEstimate(%d,%d)=%d, want %d", prev, sample, got, sample)
				}
				continue
			}
			dec := (9*prev + 9) / 10
			if dec >= prev && prev > 1 {
				dec = prev - 1
			}
			if want := max(sample, dec); got != want || got < sample || (prev > 1 && sample < prev && got >= prev) || (si > 0 && got < last) {
				t.Fatalf("I5 nextRamEstimate(%d,%d)=%d, want %d (last=%d)", prev, sample, got, want, last)
			}
			last = got
		}
	}

	maxCap := abstract.MiB(maxAllowedMiB)
	caps := []abstract.MiB{-1, 0, 1, 128, 255, 256, 257, 512, 2048, 4096, maxCap}
	ests := []abstract.MiB{-1, 0, 1, 50, 127, 128, 129, 200, 256, 512, 1024, 2048, maxCap}
	mults := []float64{-1, 0, 0.5, 1.0, 1.5, 2.0, 3.0, 100.0, math.NaN(), math.Inf(1), math.Inf(-1)}
	for _, sup := range []bool{false, true} {
		for _, m := range mults {
			for _, capMiB := range caps {
				var prevClaim abstract.MiB
				for ei, est := range ests {
					gotC, gotS := computeDynamicClaimMiB(capMiB, est, m, sup)
					wantC, wantS := capMiB, false
					if sup && m > 0 && capMiB > 0 && est > 0 && !math.IsNaN(m) && !math.IsInf(m, 0) {
						if cv, ok := oracleCeilRat(est, m); ok {
							if f := big.NewInt(256); cv.Cmp(f) < 0 {
								cv = f
							}
							if cv.Cmp(big.NewInt(int64(capMiB))) < 0 {
								wantC, wantS = abstract.MiB(cv.Int64()), true
							}
						}
					}
					if gotC != wantC || gotS != wantS || (capMiB > 0 && gotC > capMiB) || (gotS && (gotC < 256 || gotC >= capMiB)) || (ei > 0 && est > 0 && ests[ei-1] > 0 && gotC < prevClaim) {
						t.Fatalf("I5 computeDynamicClaimMiB(%d,%d,%v,%v)=(%d,%v), want (%d,%v)", capMiB, est, m, sup, gotC, gotS, wantC, wantS)
					}
					prevClaim = gotC
				}
			}
		}
	}

	for _, tc := range []struct {
		raw  string
		ok   bool
		want abstract.MiB
	}{
		{`{"v":3,"est_mib":1}`, true, 1}, {`{"v":3,"est_mib":` + strconv.FormatInt(maxAllowedMiB, 10) + `}`, true, maxCap},
		{`{"v":3,"est_mib":` + strconv.FormatInt(maxAllowedMiB+1, 10) + `}`, false, 0}, {`{"v":3,"est_mib":0}`, false, 0},
		{`{"v":3,"est_mib":-5}`, false, 0}, {`{"v":2,"est_mib":512}`, false, 0}, {`{"v":4,"est_mib":512}`, false, 0},
		{`[]`, false, 0}, {``, false, 0}, {`{"v":3,"est_mib":512} x`, false, 0},
	} {
		if got, ok := decodeRamHistoryJSON(tc.raw); ok != tc.ok || got != tc.want {
			t.Fatalf("I5 decodeRamHistoryJSON(%q)=(%d,%v), want (%d,%v)", tc.raw, got, ok, tc.want, tc.ok)
		}
	}

	st, err := store.Open(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	ctx, key := context.Background(), "ram_peak:formal/Mod.lean"
	for i, s := range []struct {
		peak       abstract.MiB
		decay, upd bool
		want       abstract.MiB
	}{
		{0, true, false, 0}, {-10, false, false, 0}, {500, false, true, 500},
		{300, false, false, 500}, {500, false, false, 500}, {900, false, true, 900},
		{100, true, true, 810}, {1200, true, true, 1200}, {200, false, false, 1200},
	} {
		if got := recordModuleRamEstimate(ctx, st, key, s.peak, s.decay); got != s.upd {
			t.Fatalf("I5 step %d record(%d,%v)=%v, want %v", i, s.peak, s.decay, got, s.upd)
		}
		if est, ok := loadModuleRamEstimate(ctx, st, key); (s.want > 0) != ok || est != s.want {
			t.Fatalf("I5 step %d load=(%d,%v), want (%d,%v)", i, est, ok, s.want, s.want > 0)
		}
	}
}

// TestFormalExportDirIsolation verifies I6 soundness (all protected zones and
// invalid path shapes rejected) and completeness (disjoint clean paths accepted).
func TestFormalExportDirIsolation(t *testing.T) {
	base, j := t.TempDir(), filepath.Join
	ok := func(err error) {
		if err != nil {
			t.Fatal(err)
		}
	}
	mk := func(p ...string) string { d := j(p...); ok(os.MkdirAll(d, 0o755)); return d }
	wr := func(p, s string) { mk(filepath.Dir(p)); ok(os.WriteFile(p, []byte(s), 0o644)) }
	sym := func(tgt, lnk string) { mk(filepath.Dir(lnk)); ok(os.Symlink(tgt, lnk)) }

	primary, wt := mk(base, "primary"), mk(base, "wt")
	mk(primary, ".git", "worktrees", "wt1")
	wr(j(primary, ".git", "worktrees", "wt1", "commondir"), "../..\n")
	mk(primary, ".lake", "build", "lib", "lean")
	wr(j(wt, ".git"), "gitdir: "+j(primary, ".git", "worktrees", "wt1")+"\n")
	wtLakeTgt, wtSrc := mk(base, "wt-lake-target"), mk(wt, "src")
	sym(wtLakeTgt, j(wt, ".lake"))
	wr(j(wtSrc, "A.lean"), "def a := 1\n")

	cacheDir, sharedDeps := mk(base, "cache"), mk(base, "shared-deps")
	mk(sharedDeps, ".lake", "build")
	mk(sharedDeps, ".git")
	donorRoot, donorBuild := mk(base, "donor"), mk(base, "donor-build")
	mk(donorRoot, ".lake")
	sysroot, pkgSearch, safeOut := mk(base, "sysroot"), mk(base, "pkg-search"), mk(base, "safe-out")
	safeAlias, regFile, dangling, symFile := j(base, "safe-alias"), j(base, "plain.txt"), j(base, "dangling"), j(base, "sym-file")
	wr(regFile, "x")
	sym(safeOut, safeAlias)
	sym(j(base, "missing"), dangling)
	sym(regFile, symFile)

	layout := &workspace.ProjectLayout{
		ProjectRoot: wt, DonorRoot: donorRoot, DonorLocalBuildDir: workspace.ReadOnlySearchDir(donorBuild),
		Toolchain:         workspace.Toolchain{Sysroot: toolchain.SysrootDir(sysroot)},
		PackageSearchDirs: []workspace.ReadOnlySearchDir{workspace.ReadOnlySearchDir(pkgSearch)}, SrcDirs: []string{wt, wtSrc},
	}
	for _, req := range []abstract.CheckRequest{
		{ExportOleanDir: "   ", CheckAll: true},
		{ExportOleanDir: abstract.DirPath(safeOut + "\x00x"), CheckAll: true},
		{ExportOleanDir: abstract.DirPath(safeOut), StdinFile: "src/A.lean"},
	} {
		if _, f := validateInputs(abstract.Config{ProjectDir: abstract.DirPath(wt), CacheDir: abstract.DirPath(cacheDir)}, req); f == nil || f.Kind != abstract.ErrInvalidInput || f.Retryable {
			t.Fatalf("I6 validateInputs(%+v)=%+v", req, f)
		}
	}
	canonWT, _ := filepath.EvalSymlinks(wt)
	canonCache, _ := filepath.EvalSymlinks(cacheDir)
	canonShared, _ := filepath.EvalSymlinks(sharedDeps)
	canonSafe, _ := filepath.EvalSymlinks(safeOut)
	runFull := func(raw string) (string, *abstract.Failure) {
		c, f := validateExportOleanDir(raw, canonWT, canonCache, canonShared)
		if f == nil {
			f = validateExportOleanDirWithLayout(c, canonWT, layout)
		}
		return c, f
	}
	// Pre-layout checks: validateExportOleanDir alone must reject project/cache/shared-deps/.lake/.git/commondir/invalid paths.
	for _, cand := range []string{
		wt, base, j(wt, ".lake"), wtLakeTgt, j(wtLakeTgt, "sub"), j(wt, ".git"),
		j(primary, ".git", "worktrees", "wt1"), j(primary, ".git"), j(primary, ".git", "objects"),
		cacheDir, j(cacheDir, "modules"), sharedDeps, j(sharedDeps, "sub"),
		j(sharedDeps, ".lake", "build"), j(sharedDeps, ".git", "HEAD"),
		safeAlias, regFile, j(regFile, "sub"), j(dangling, "sub"), j(symFile, "sub"),
	} {
		if got, f := validateExportOleanDir(cand, canonWT, canonCache, canonShared); f == nil || f.Kind != abstract.ErrInvalidInput || f.Retryable {
			t.Fatalf("I6 pre-layout soundness(%q): got (%q, %+v)", cand, got, f)
		}
	}
	// Layout-level checks: validateExportOleanDirWithLayout must reject primary checkout, donor, sysroot, package search, and non-root src dirs.
	for _, cand := range []string{
		primary, j(primary, "out"), j(primary, ".lake", "build", "lib", "lean"),
		donorRoot, j(donorRoot, "sub"), donorBuild, j(donorBuild, "lib"),
		sysroot, j(sysroot, "lib"), pkgSearch, j(pkgSearch, "Mathlib"),
		wtSrc, j(wtSrc, "nested"),
	} {
		if got, f := runFull(cand); f == nil || f.Kind != abstract.ErrInvalidInput || f.Retryable {
			t.Fatalf("I6 layout soundness(%q): got (%q, %+v)", cand, got, f)
		}
	}
	for _, tc := range []struct{ raw, want string }{
		{safeOut, canonSafe}, {j(safeOut, "nested", "oleans"), j(canonSafe, "nested", "oleans")},
		{j(safeAlias, "new-child"), j(canonSafe, "new-child")}, {j(wt, "dist-oleans"), j(canonWT, "dist-oleans")},
	} {
		if got, f := runFull(tc.raw); f != nil || got != tc.want {
			t.Fatalf("I6 completeness(%q): got (%q, %+v), want %q", tc.raw, got, f, tc.want)
		}
	}
}
