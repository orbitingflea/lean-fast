package store

import (
	"context"
	"database/sql"
	"errors"
	"fmt"
	"math"
	"path/filepath"
	"strings"
)

// fileStampLoadChunkSize keeps SQLite IN (...) queries comfortably below the
// conservative 999 host-parameter limit on every SQLite build.
const fileStampLoadChunkSize = 500

// FileStamp caches the content SHA-256 digest and decoded .olean imports (as a
// JSON string) for a file keyed by path, verified by the caller against the
// current stat tuple (SizeBytes, MtimeNS, Ino).
type FileStamp struct {
	Path        string
	SizeBytes   int64
	MtimeNS     int64
	Ino         uint64
	SHA256      []byte
	ImportsJSON string
	UpdatedUnix int64
}

// LoadFileStamps returns cached file_stamps rows matching paths inside a single
// read-only SQLite snapshot transaction. Missing paths are omitted from the
// returned map. Safe on both read-write (Open) and read-only (OpenReadOnly)
// stores.
func (s *Store) LoadFileStamps(ctx context.Context, paths []string) (map[string]FileStamp, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	for _, p := range paths {
		if err := validateKey(p); err != nil {
			return nil, err
		}
	}
	if err := s.rlock(); err != nil {
		return nil, err
	}
	defer s.opMu.RUnlock()

	out := make(map[string]FileStamp, len(paths))
	if len(paths) == 0 {
		return out, nil
	}

	tx, err := s.readDB.BeginTx(ctx, &sql.TxOptions{ReadOnly: true})
	if err != nil {
		return nil, err
	}
	defer func() { _ = tx.Rollback() }()

	for start := 0; start < len(paths); start += fileStampLoadChunkSize {
		chunk := paths[start:min(start+fileStampLoadChunkSize, len(paths))]
		if err := loadFileStampsChunk(ctx, tx, chunk, out); err != nil {
			return nil, err
		}
	}
	return out, nil
}

func loadFileStampsChunk(ctx context.Context, tx *sql.Tx, chunk []string, out map[string]FileStamp) error {
	args := make([]any, len(chunk))
	for i, p := range chunk {
		args[i] = p
	}
	q := `SELECT path, size_bytes, mtime_ns, ino, sha256, imports_json, updated_unix FROM file_stamps WHERE path IN (?` +
		strings.Repeat(",?", len(chunk)-1) + `)`

	rows, err := tx.QueryContext(ctx, q, args...)
	if err != nil {
		return err
	}
	defer func() { _ = rows.Close() }()

	return scanFileStampRows(rows, out)
}

func scanFileStampRows(rows *sql.Rows, out map[string]FileStamp) error {
	for rows.Next() {
		var st FileStamp
		var rawIno int64
		if err := rows.Scan(
			&st.Path, &st.SizeBytes, &st.MtimeNS, &rawIno, &st.SHA256, &st.ImportsJSON, &st.UpdatedUnix,
		); err != nil {
			return err
		}
		st.Ino = uint64(rawIno)
		out[st.Path] = st
	}
	return rows.Err()
}

// dirPrefixBounds returns the inclusive lower bound and exclusive upper bound
// [lo, hi) matching paths strictly inside dirPrefix under SQLite BINARY
// collation. Trailing path separators are normalized so both "/" and "\"
// increment to an ASCII byte strictly greater than the separator.
func dirPrefixBounds(dirPrefix string) (lo, hi string) {
	sep := string(filepath.Separator)
	lo = filepath.Clean(dirPrefix)
	if !strings.HasSuffix(lo, sep) {
		lo += sep
	}
	hi = lo[:len(lo)-1] + string(byte(filepath.Separator)+1)
	return lo, hi
}

const loadFileStampsByPrefixQuery = `
SELECT path, size_bytes, mtime_ns, ino, sha256, imports_json, updated_unix
FROM file_stamps
WHERE path >= ? AND path < ?
`

// LoadFileStampsByPrefix returns all cached file_stamps rows strictly under
// dirPrefix using a primary-key range scan (path >= ? AND path < ?). Safe on
// both read-write (Open) and read-only (OpenReadOnly) stores.
func (s *Store) LoadFileStampsByPrefix(ctx context.Context, dirPrefix string) (map[string]FileStamp, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if err := validateKey(dirPrefix); err != nil {
		return nil, err
	}
	if err := s.rlock(); err != nil {
		return nil, err
	}
	defer s.opMu.RUnlock()

	lo, hi := dirPrefixBounds(dirPrefix)
	rows, err := s.readDB.QueryContext(ctx, loadFileStampsByPrefixQuery, lo, hi)
	if err != nil {
		return nil, err
	}
	defer func() { _ = rows.Close() }()

	out := make(map[string]FileStamp)
	if err := scanFileStampRows(rows, out); err != nil {
		return nil, err
	}
	return out, nil
}

const upsertFileStampQuery = `
INSERT INTO file_stamps (path, size_bytes, mtime_ns, ino, sha256, imports_json, updated_unix)
VALUES (?, ?, ?, ?, ?, ?, ?)
ON CONFLICT(path) DO UPDATE SET
	size_bytes   = excluded.size_bytes,
	mtime_ns     = excluded.mtime_ns,
	ino          = excluded.ino,
	sha256       = excluded.sha256,
	imports_json = excluded.imports_json,
	updated_unix = excluded.updated_unix
`

// UpsertFileStamps atomically inserts or replaces the provided file_stamps rows
// inside a single IMMEDIATE transaction, setting updated_unix from the store clock.
// Empty SHA256 slices are stored as empty BLOB values (NOT NULL).
func (s *Store) UpsertFileStamps(ctx context.Context, stamps []FileStamp) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	for _, st := range stamps {
		if err := validateKey(st.Path); err != nil {
			return err
		}
		if st.SizeBytes < 0 {
			return fmt.Errorf("%w: file stamp size %d must be non-negative", ErrInvalidPath, st.SizeBytes)
		}
	}
	if err := s.rlockWrite(); err != nil {
		return err
	}
	defer s.opMu.RUnlock()

	if len(stamps) == 0 {
		return nil
	}

	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return err
	}
	defer func() { _ = tx.Rollback() }()

	stmt, err := tx.PrepareContext(ctx, upsertFileStampQuery)
	if err != nil {
		return err
	}

	nowUnix := s.now().Unix()
	for _, st := range stamps {
		sha := st.SHA256
		if sha == nil {
			// SQLite distinguishes nil slice (NULL) from empty BLOB; keep NOT NULL satisfied.
			sha = []byte{}
		}
		// Preserve all 64 bits of uint64 inode via signed two's-complement cast.
		if _, err := stmt.ExecContext(
			ctx, st.Path, st.SizeBytes, st.MtimeNS, int64(st.Ino), sha, st.ImportsJSON, nowUnix,
		); err != nil {
			_ = stmt.Close()
			return err
		}
	}
	if err := stmt.Close(); err != nil {
		return err
	}
	return tx.Commit()
}

func (s *Store) UpdateFileStamp(ctx context.Context, path string, update func(cur FileStamp, exists bool) (FileStamp, bool, error)) (bool, error) {
	if err := ctx.Err(); err != nil {
		return false, err
	}
	if err := validateKey(path); err != nil {
		return false, err
	}
	if update == nil {
		return false, fmt.Errorf("%w: update function must not be nil", ErrInvalidKey)
	}
	if err := s.rlockWrite(); err != nil {
		return false, err
	}
	defer s.opMu.RUnlock()

	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return false, err
	}
	defer func() { _ = tx.Rollback() }()

	var cur FileStamp
	var rawIno int64
	exists := true
	err = tx.QueryRowContext(ctx,
		`SELECT path, size_bytes, mtime_ns, ino, sha256, imports_json, updated_unix FROM file_stamps WHERE path = ?`,
		path,
	).Scan(&cur.Path, &cur.SizeBytes, &cur.MtimeNS, &rawIno, &cur.SHA256, &cur.ImportsJSON, &cur.UpdatedUnix)
	if errors.Is(err, sql.ErrNoRows) {
		exists = false
	} else if err != nil {
		return false, err
	} else {
		cur.Ino = uint64(rawIno)
	}

	next, write, err := update(cur, exists)
	if err != nil || !write {
		return false, err
	}
	if next.Path == "" {
		next.Path = path
	} else if next.Path != path {
		return false, fmt.Errorf("%w: file stamp path %q does not match %q", ErrInvalidKey, next.Path, path)
	}
	if next.SizeBytes < 0 {
		return false, fmt.Errorf("%w: file stamp size %d must be non-negative", ErrInvalidPath, next.SizeBytes)
	}
	sha := next.SHA256
	if sha == nil {
		sha = []byte{}
	}
	if _, err := tx.ExecContext(
		ctx, upsertFileStampQuery,
		next.Path, next.SizeBytes, next.MtimeNS, int64(next.Ino), sha, next.ImportsJSON, s.now().Unix(),
	); err != nil {
		return false, err
	}
	if err := tx.Commit(); err != nil {
		return false, err
	}
	return true, nil
}

const oldestFileStampUnixQuery = `
SELECT updated_unix FROM file_stamps
ORDER BY updated_unix ASC, path ASC
LIMIT 1
`

const pruneFileStampsQuery = `
DELETE FROM file_stamps
WHERE path IN (
	SELECT path FROM file_stamps
	WHERE updated_unix <= ?
	ORDER BY updated_unix ASC, path ASC
	LIMIT ?
)
`

// PruneFileStamps removes the oldest file_stamps rows (ordered by updated_unix
// ASC, path ASC) until at most maxRows remain, returning the number of rows
// deleted. When maxRows <= 0, DefaultMaxFileStamps (262144) is used.
func (s *Store) PruneFileStamps(ctx context.Context, maxRows int) (int, error) {
	if err := ctx.Err(); err != nil {
		return 0, err
	}
	if maxRows <= 0 {
		maxRows = DefaultMaxFileStamps
	}
	if err := s.rlockWrite(); err != nil {
		return 0, err
	}
	defer s.opMu.RUnlock()

	tx, err := s.writeDB.BeginTx(ctx, nil)
	if err != nil {
		return 0, err
	}
	defer func() { _ = tx.Rollback() }()

	var total int
	if err := tx.QueryRowContext(ctx, `SELECT COUNT(*) FROM file_stamps`).Scan(&total); err != nil {
		return 0, err
	}
	excess := total - maxRows
	if excess <= 0 {
		return 0, nil
	}

	res, err := tx.ExecContext(ctx, pruneFileStampsQuery, int64(math.MaxInt64), excess)
	if err != nil {
		return 0, err
	}
	deleted := excess
	if n, rerr := res.RowsAffected(); rerr == nil {
		deleted = int(n)
	}
	if err := tx.Commit(); err != nil {
		return 0, err
	}
	return deleted, nil
}
