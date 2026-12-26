package check

import (
	"context"
	"crypto/sha256"
	"database/sql"
	"encoding/json"
	"fmt"
	"path/filepath"
	"slices"
	"sync"
	"testing"

	"github.com/orbitingflea/lean-fast/internal/fsutil"
	"github.com/orbitingflea/lean-fast/internal/store"
)

func TestParseSimpleDigestStampJSONHasOleanParity(t *testing.T) {
	stamp := fsutil.NewStrictFileStamp(66305, 12345, 4096, 1797979403, 123456, 1798213784, 957966146)

	canonicalCases := []struct {
		name  string
		entry cachedStampEntry
		raw   string
	}{
		{
			name:  "digest_only",
			entry: cachedStampEntry{stamp: stamp, hasStamp: true, hasDigest: true},
		},
		{
			name:  "has_olean_v2_imports",
			entry: cachedStampEntry{stamp: stamp, hasStamp: true, hasOlean: true, isV2: true, imports: []string{"Init", "Mathlib.Data.Nat.Prime.Basic", "Lean.Meta.Tactic.TryThis"}},
		},
		{
			name:  "has_olean_v2_empty_imports",
			entry: cachedStampEntry{stamp: stamp, hasStamp: true, hasOlean: true, isV2: true},
		},
		{
			name:  "has_olean_non_v2",
			entry: cachedStampEntry{stamp: stamp, hasStamp: true, hasOlean: true, isV2: false},
		},
		{
			name: "has_olean_explicit_empty_array",
			raw:  `{"v":2,"dev":66305,"mtime_s":1797979403,"mtime_ns":123456,"ctime_s":1798213784,"ctime_ns":957966146,"has_olean":true,"is_v2":true,"imports":[]}`,
		},
		{
			name: "has_olean_non_v2_with_imports_and_commas",
			raw:  `{"v":2,"dev":1,"mtime_s":-5,"mtime_ns":0,"ctime_s":-1,"ctime_ns":999999999,"has_olean":true,"imports":["","a,b","Init"]}`,
		},
	}

	for _, tc := range canonicalCases {
		t.Run(tc.name, func(t *testing.T) {
			raw := tc.raw
			if raw == "" {
				var ok bool
				raw, ok = encodeDigestStampJSON(tc.entry)
				if !ok {
					t.Fatalf("encodeDigestStampJSON failed")
				}
			}
			got, ok := parseSimpleDigestStampJSON(raw)
			if !ok {
				t.Fatalf("expected canonical fast-path hit for %s", raw)
			}
			var want rawDigestStampPayload
			if err := json.Unmarshal([]byte(raw), &want); err != nil {
				t.Fatalf("json.Unmarshal(%s): %v", raw, err)
			}
			if got.V != *want.V || got.Dev != *want.Dev ||
				got.MtimeSec != *want.MtimeSec || got.MtimeNS != *want.MtimeNS ||
				got.CtimeSec != *want.CtimeSec || got.CtimeNS != *want.CtimeNS ||
				got.HasOlean != want.HasOlean || got.IsV2 != want.IsV2 ||
				!slices.Equal(got.Imports, want.Imports) {
				t.Fatalf("fast-path mismatch for %s:\ngot:  %+v\nwant: %+v", raw, got, want)
			}
		})
	}

	fallbackValidCases := []struct {
		name        string
		raw         string
		wantHasOl   bool
		wantIsV2    bool
		wantImports []string
	}{
		{
			name:        "escaped_quote_and_backslash",
			raw:         `{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports":["Init","Foo\"Bar\\Baz"]}`,
			wantHasOl:   true,
			wantIsV2:    true,
			wantImports: []string{"Init", `Foo"Bar\Baz`},
		},
		{
			name:        "unicode_escape",
			raw:         `{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports":["Foo\u003cBar"]}`,
			wantHasOl:   true,
			wantIsV2:    true,
			wantImports: []string{"Foo<Bar"},
		},
		{
			name:        "non_ascii_utf8",
			raw:         `{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports":["Mathlib.α"]}`,
			wantHasOl:   true,
			wantIsV2:    true,
			wantImports: []string{"Mathlib.α"},
		},
		{
			name:        "explicit_false_fields",
			raw:         `{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":false,"is_v2":false}`,
			wantHasOl:   false,
			wantIsV2:    false,
			wantImports: nil,
		},
		{
			name:        "whitespace_in_imports",
			raw:         `{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports": ["Init", "Core"]}`,
			wantHasOl:   true,
			wantIsV2:    true,
			wantImports: []string{"Init", "Core"},
		},
		{
			name:        "null_imports",
			raw:         `{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports":null}`,
			wantHasOl:   true,
			wantIsV2:    true,
			wantImports: nil,
		},
	}

	for _, tc := range fallbackValidCases {
		t.Run("fallback_"+tc.name, func(t *testing.T) {
			if _, ok := parseSimpleDigestStampJSON(tc.raw); ok {
				t.Fatalf("expected non-canonical payload to bypass fast-path: %s", tc.raw)
			}
			got, ok := decodeDigestStampJSON(tc.raw)
			if !ok {
				t.Fatalf("decodeDigestStampJSON rejected valid fallback payload: %s", tc.raw)
			}
			if got.HasOlean != tc.wantHasOl || got.IsV2 != tc.wantIsV2 || !slices.Equal(got.Imports, tc.wantImports) {
				t.Fatalf("fallback decode mismatch: got=%+v", got)
			}
		})
	}

	malformedCases := []string{
		`{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports":["Init",]}`,
		`{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports":["a` + "\n" + `b"]}`,
		`{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports":[123]}`,
		`{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports":["Init"`,
		`{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"is_v2":true,"imports":["Init"]}trailing`,
		`{"v":2,"dev":1,"mtime_s":2,"mtime_ns":3,"ctime_s":4,"ctime_ns":5,"has_olean":true,"imports":[,,]}`,
	}
	for _, raw := range malformedCases {
		if _, ok := parseSimpleDigestStampJSON(raw); ok {
			t.Fatalf("fast-path accepted malformed payload: %q", raw)
		}
		if _, ok := decodeDigestStampJSON(raw); ok {
			t.Fatalf("decodeDigestStampJSON accepted malformed payload: %q", raw)
		}
	}
}

func TestPersistentStampCachePrefetchAtomicityDirtyProtectionAndOwnership(t *testing.T) {
	ctx := context.Background()
	cacheDir := t.TempDir()
	st, err := store.Open(cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = st.Close() }()

	root := t.TempDir()
	stamp := fsutil.NewStrictFileStamp(66305, 777, 128, 1700000100, 12345, 1700000200, 67890)
	baseEntry := cachedStampEntry{
		stamp:     stamp,
		hasStamp:  true,
		hasDigest: true,
		hasOlean:  true,
		isV2:      true,
		imports:   []string{"Init", "Dep.A"},
	}
	rawJSON, ok := encodeDigestStampJSON(baseEntry)
	if !ok {
		t.Fatal("encodeDigestStampJSON failed")
	}

	// Seed 600 rows (spans two 500-path SQLite chunks).
	const total = 600
	paths := make([]string, total)
	batch := make([]store.FileStamp, total)
	for i := 0; i < total; i++ {
		p := filepath.Join(root, fmt.Sprintf("Mod%04d.olean", i))
		sum := sha256.Sum256([]byte(fmt.Sprintf("mod-%d", i)))
		paths[i] = p
		batch[i] = store.FileStamp{
			Path:        p,
			SizeBytes:   stamp.Size(),
			MtimeNS:     stampMtimeUnixNano(stamp),
			Ino:         stamp.Ino(),
			SHA256:      sum[:],
			ImportsJSON: rawJSON,
		}
	}
	if err := st.UpsertFileStamps(ctx, batch); err != nil {
		t.Fatalf("UpsertFileStamps: %v", err)
	}

	// 1. Warm prefetch: hits do not bloat c.loaded; multi-wave growth preserves Wave 1;
	// decoded imports retain cache ownership across caller mutations.
	c := newPersistentStampCache(ctx, st)
	c.PrefetchPaths(paths[:5])
	c.PrefetchPaths(paths[5:120])
	if len(c.loaded) != 0 {
		t.Fatalf("expected 0 miss entries in c.loaded on all-hit prefetch, got %d", len(c.loaded))
	}
	imps, isV2, hit := c.LookupOleanImports(paths[0], stamp)
	if !hit || !isV2 || !slices.Equal(imps, []string{"Init", "Dep.A"}) {
		t.Fatalf("LookupOleanImports(paths[0]) = (%v, %v, %v)", imps, isV2, hit)
	}
	imps[0] = "MUTATED"
	imps2, _, hit2 := c.LookupOleanImports(paths[0], stamp)
	if !hit2 || !slices.Equal(imps2, []string{"Init", "Dep.A"}) {
		t.Fatalf("caller mutation leaked into cached imports: %v", imps2)
	}

	// 2. Dirty entries survive both PrefetchPaths and PrefetchDir.
	dirtyStamp := fsutil.NewStrictFileStamp(66305, 888, 256, 1700000300, 0, 1700000300, 0)
	dirtySum := fsutil.Hash256(sha256.Sum256([]byte("dirty-value")))
	cDirty := newPersistentStampCache(ctx, st)
	cDirty.StoreDigest(paths[10], dirtyStamp, dirtySum)
	cDirty.PrefetchPaths(paths[:30])
	if got, ok := cDirty.LookupDigest(paths[10], dirtyStamp); !ok || got != dirtySum {
		t.Fatalf("PrefetchPaths overwrote dirty entry: ok=%v", ok)
	}
	cDirty.PrefetchDir(root)
	if got, ok := cDirty.LookupDigest(paths[10], dirtyStamp); !ok || got != dirtySum {
		t.Fatalf("PrefetchDir overwrote dirty entry: ok=%v", ok)
	}

	// 3. Missing paths are recorded in c.loaded.
	missingPath := filepath.Join(root, "DoesNotExist.olean")
	cMiss := newPersistentStampCache(ctx, st)
	cMiss.PrefetchPaths([]string{paths[0], missingPath})
	if _, ok := cMiss.loaded[missingPath]; !ok {
		t.Fatalf("expected missing path recorded in c.loaded")
	}
	if _, ok := cMiss.loaded[paths[0]]; ok {
		t.Fatalf("expected hit path omitted from c.loaded")
	}

	// 4. Concurrent prefetch/lookup/store safety (race detector).
	cRace := newPersistentStampCache(ctx, st)
	var wg sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			start := id * 100
			cRace.PrefetchPaths(paths[start : start+120])
			for i := start; i < start+20; i++ {
				_, _ = cRace.LookupDigest(paths[i], stamp)
				_, _, _ = cRace.LookupOleanImports(paths[i], stamp)
			}
			cRace.StoreDigest(paths[start+1], dirtyStamp, dirtySum)
		}(g)
	}
	wg.Wait()

	// 5. Scan failure in chunk 2 must NOT publish chunk 1's rows or mark c.loaded.
	rawDB, err := sql.Open("sqlite", filepath.Join(cacheDir, store.DBFileName))
	if err != nil {
		t.Fatal(err)
	}
	defer func() { _ = rawDB.Close() }()
	// Inject a non-integer string into mtime_ns on a chunk-2 row to trigger rows.Scan error.
	if _, err := rawDB.ExecContext(ctx, `UPDATE file_stamps SET mtime_ns = 'corrupt-int' WHERE path = ?`, paths[550]); err != nil {
		t.Fatalf("inject corrupt chunk-2 row: %v", err)
	}

	cFail := newPersistentStampCache(ctx, st)
	cFail.PrefetchPaths(paths)
	if len(cFail.entries) != 0 || len(cFail.loaded) != 0 {
		t.Fatalf("chunk-2 scan failure published partial state: entries=%d loaded=%d", len(cFail.entries), len(cFail.loaded))
	}
	cFailDir := newPersistentStampCache(ctx, st)
	cFailDir.PrefetchDir(root)
	if len(cFailDir.entries) != 0 || len(cFailDir.prefetchedDirs) != 0 {
		t.Fatalf("PrefetchDir scan failure published partial state: entries=%d prefetchedDirs=%d", len(cFailDir.entries), len(cFailDir.prefetchedDirs))
	}
}
