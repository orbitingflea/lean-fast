package store

import (
	"context"
	"database/sql"
	"fmt"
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
	unique := make([]string, 0, len(paths))
	seen := make(map[string]struct{}, len(paths))
	for _, p := range paths {
		if err := validateKey(p); err != nil {
			return nil, err
		}
		if _, dup := seen[p]; dup {
			continue
		}
		seen[p] = struct{}{}
		unique = append(unique, p)
	}
	if err := s.rlock(); err != nil {
		return nil, err
	}
	defer s.opMu.RUnlock()

	out := make(map[string]FileStamp, len(unique))
	if len(unique) == 0 {
		return out, nil
	}

	tx, err := s.readDB.BeginTx(ctx, &sql.TxOptions{ReadOnly: true})
	if err != nil {
		return nil, err
	}
	defer func() { _ = tx.Rollback() }()

	for start := 0; start < len(unique); start += fileStampLoadChunkSize {
		end := start + fileStampLoadChunkSize
		if end > len(unique) {
			end = len(unique)
		}
		chunk := unique[start:end]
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
	var q strings.Builder
	q.WriteString(`SELECT path, size_bytes, mtime_ns, ino, sha256, imports_json, updated_unix FROM file_stamps WHERE path IN (`)
	for i := range chunk {
		if i > 0 {
			q.WriteByte(',')
		}
		q.WriteByte('?')
	}
	q.WriteByte(')')

	rows, err := tx.QueryContext(ctx, q.String(), args...)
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
		var sha sql.RawBytes
		if err := rows.Scan(
			&st.Path, &st.SizeBytes, &st.MtimeNS, &rawIno, &sha, &st.ImportsJSON, &st.UpdatedUnix,
		); err != nil {
			return err
		}
		st.Ino = uint64(rawIno)
		if len(sha) == 0 {
			st.SHA256 = []byte{}
		} else {
			cp := make([]byte, len(sha))
			copy(cp, sha)
			st.SHA256 = cp
		}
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

// LoadFileStampsByPrefix returns all cached file_stamps rows strictly under
// dirPrefix inside a single read-only SQLite snapshot transaction using a
// primary-key range scan (path >= ? AND path < ?). Safe on both read-write
// (Open) and read-only (OpenReadOnly) stores.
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
	tx, err := s.readDB.BeginTx(ctx, &sql.TxOptions{ReadOnly: true})
	if err != nil {
		return nil, err
	}
	defer func() { _ = tx.Rollback() }()

	rows, err := tx.QueryContext(ctx,
		`SELECT path, size_bytes, mtime_ns, ino, sha256, imports_json, updated_unix
		 FROM file_stamps
		 WHERE path >= ? AND path < ?`,
		lo, hi,
	)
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

	stmt, err := tx.PrepareContext(ctx, `
		INSERT INTO file_stamps (path, size_bytes, mtime_ns, ino, sha256, imports_json, updated_unix)
		VALUES (?, ?, ?, ?, ?, ?, ?)
		ON CONFLICT(path) DO UPDATE SET
			size_bytes   = excluded.size_bytes,
			mtime_ns     = excluded.mtime_ns,
			ino          = excluded.ino,
			sha256       = excluded.sha256,
			imports_json = excluded.imports_json,
			updated_unix = excluded.updated_unix
	`)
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

const pruneFileStampsQuery = `
DELETE FROM file_stamps
WHERE path IN (
	SELECT path FROM file_stamps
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

	res, err := tx.ExecContext(ctx, pruneFileStampsQuery, excess)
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
