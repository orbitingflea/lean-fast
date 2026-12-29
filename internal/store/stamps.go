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

var fileStampFullChunkQuery = buildFileStampsChunkQuery(fileStampLoadChunkSize)

func buildFileStampsChunkQuery(n int) string {
	return `SELECT path, size_bytes, mtime_ns, ino, sha256, imports_json, updated_unix FROM file_stamps WHERE path IN (?` +
		strings.Repeat(",?", n-1) + `)`
}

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

// VisitFileStamps streams cached file_stamps rows matching paths inside a
// single read-only SQLite snapshot transaction, invoking visit once per matched
// row (duplicate paths spanning chunk boundaries may be visited more than once;
// each visited FileStamp owns its SHA256 slice). Missing paths are skipped.
// Safe on both read-write (Open) and read-only (OpenReadOnly) stores.
func (s *Store) VisitFileStamps(ctx context.Context, paths []string, visit func(FileStamp)) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if visit == nil {
		return fmt.Errorf("%w: visit function must not be nil", ErrInvalidKey)
	}
	for _, p := range paths {
		if err := validateKey(p); err != nil {
			return err
		}
	}
	if err := s.rlock(); err != nil {
		return err
	}
	defer s.opMu.RUnlock()

	if len(paths) == 0 {
		return nil
	}

	return s.withReadDB(ctx, func(db *sql.DB) error {
		return visitFileStampsWithDB(ctx, db, paths, visit)
	})
}

func visitFileStampsWithDB(ctx context.Context, db *sql.DB, paths []string, visit func(FileStamp)) error {
	tx, err := db.BeginTx(ctx, &sql.TxOptions{ReadOnly: true})
	if err != nil {
		return err
	}
	defer func() { _ = tx.Rollback() }()

	args := make([]any, min(len(paths), fileStampLoadChunkSize))
	var fullStmt *sql.Stmt
	if len(paths) >= 2*fileStampLoadChunkSize {
		fullStmt, err = tx.PrepareContext(ctx, fileStampFullChunkQuery)
		if err != nil {
			return err
		}
		defer func() { _ = fullStmt.Close() }()
	}

	for start := 0; start < len(paths); start += fileStampLoadChunkSize {
		chunk := paths[start:min(start+fileStampLoadChunkSize, len(paths))]
		for i, p := range chunk {
			args[i] = p
		}
		var rows *sql.Rows
		if fullStmt != nil && len(chunk) == fileStampLoadChunkSize {
			rows, err = fullStmt.QueryContext(ctx, args...)
		} else {
			q := fileStampFullChunkQuery
			if len(chunk) != fileStampLoadChunkSize {
				q = buildFileStampsChunkQuery(len(chunk))
			}
			rows, err = tx.QueryContext(ctx, q, args[:len(chunk)]...)
		}
		if err != nil {
			return err
		}
		err = visitFileStampRows(rows, visit)
		closeErr := rows.Close()
		if err != nil {
			return err
		}
		if closeErr != nil {
			return closeErr
		}
	}
	return nil
}

// LoadFileStamps returns cached file_stamps rows matching paths inside a single
// read-only SQLite snapshot transaction. Missing paths are omitted from the
// returned map. Safe on both read-write (Open) and read-only (OpenReadOnly)
// stores.
func (s *Store) LoadFileStamps(ctx context.Context, paths []string) (map[string]FileStamp, error) {
	out := make(map[string]FileStamp, len(paths))
	if err := s.VisitFileStamps(ctx, paths, func(st FileStamp) {
		out[st.Path] = st
	}); err != nil {
		return nil, err
	}
	return out, nil
}

func visitFileStampRows(rows *sql.Rows, visit func(FileStamp)) error {
	var st FileStamp
	var rawIno int64
	for rows.Next() {
		st.SHA256 = nil
		if err := rows.Scan(
			&st.Path, &st.SizeBytes, &st.MtimeNS, &rawIno, &st.SHA256, &st.ImportsJSON, &st.UpdatedUnix,
		); err != nil {
			return err
		}
		st.Ino = uint64(rawIno)
		visit(st)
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

// VisitFileStampsByPrefix streams all cached file_stamps rows strictly under
// dirPrefix using a primary-key range scan (path >= ? AND path < ?). Safe on
// both read-write (Open) and read-only (OpenReadOnly) stores.
func (s *Store) VisitFileStampsByPrefix(ctx context.Context, dirPrefix string, visit func(FileStamp)) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if visit == nil {
		return fmt.Errorf("%w: visit function must not be nil", ErrInvalidKey)
	}
	if err := validateKey(dirPrefix); err != nil {
		return err
	}
	if err := s.rlock(); err != nil {
		return err
	}
	defer s.opMu.RUnlock()

	lo, hi := dirPrefixBounds(dirPrefix)
	return s.withReadDB(ctx, func(db *sql.DB) error {
		return visitFileStampsByPrefixWithDB(ctx, db, lo, hi, visit)
	})
}

func visitFileStampsByPrefixWithDB(ctx context.Context, db *sql.DB, lo, hi string, visit func(FileStamp)) error {
	rows, err := db.QueryContext(ctx, loadFileStampsByPrefixQuery, lo, hi)
	if err != nil {
		return err
	}
	err = visitFileStampRows(rows, visit)
	closeErr := rows.Close()
	if err != nil {
		return err
	}
	return closeErr
}

// LoadFileStampsByPrefix returns all cached file_stamps rows strictly under
// dirPrefix using a primary-key range scan (path >= ? AND path < ?). Safe on
// both read-write (Open) and read-only (OpenReadOnly) stores.
func (s *Store) LoadFileStampsByPrefix(ctx context.Context, dirPrefix string) (map[string]FileStamp, error) {
	out := make(map[string]FileStamp)
	if err := s.VisitFileStampsByPrefix(ctx, dirPrefix, func(st FileStamp) {
		out[st.Path] = st
	}); err != nil {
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
