#include <lean/lean.h>

extern void *realloc(void *ptr, size_t size);
extern void *memcpy(void *dst, const void *src, size_t n);
#ifdef _WIN32
extern int _read(int fd, void *buf, unsigned int count);
extern int *_errno(void);
#define lfw_read(fd, buf, n) ((ptrdiff_t)_read((fd), (buf), (unsigned int)(n)))
#define lfw_errno (*_errno())
#else
extern ptrdiff_t read(int fd, void *buf, size_t count);
#define lfw_read read
#if defined(__APPLE__) || defined(__FreeBSD__)
extern int *__error(void);
#define lfw_errno (*__error())
#else
extern int *__errno_location(void);
#define lfw_errno (*__errno_location())
#endif
#endif
#define LFW_EINTR 4

static char lfw_stdin_buf[65536];
static size_t lfw_stdin_pos = 0;
static size_t lfw_stdin_len = 0;

// Reads fd 0 directly rather than via `FILE *stdin` so glibc does not hold `_IO_stdfile_0_lock`
// while blocking between JSON frames, which deadlocks `_IO_flush_all()` if a worker thread calls `exit()`.
LEAN_EXPORT lean_obj_res lean_fast_stdin_read_line(lean_obj_arg w) {
    (void)w;
    size_t cap = 4096;
    size_t out_len = 0;
    char *out = (char *)malloc(cap);
    if (!out) {
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("out of memory reading stdin")));
    }
    for (;;) {
        if (lfw_stdin_pos >= lfw_stdin_len) {
            ptrdiff_t n;
            do {
                n = lfw_read(0, lfw_stdin_buf, sizeof(lfw_stdin_buf));
            } while (n < 0 && lfw_errno == LFW_EINTR);
            if (n < 0) {
                free(out);
                return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("stdin read failed")));
            }
            if (n == 0) {
                break;
            }
            lfw_stdin_pos = 0;
            lfw_stdin_len = (size_t)n;
        }
        size_t start = lfw_stdin_pos;
        int found_nl = 0;
        while (lfw_stdin_pos < lfw_stdin_len) {
            if (lfw_stdin_buf[lfw_stdin_pos++] == '\n') {
                found_nl = 1;
                break;
            }
        }
        size_t chunk = lfw_stdin_pos - start;
        if (chunk > cap - out_len) {
            size_t need = out_len + chunk;
            if (need < out_len) {
                free(out);
                return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("stdin line too large")));
            }
            while (cap < need) {
                cap = (cap > ((size_t)-1) / 2) ? need : (cap * 2);
            }
            char *next = (char *)realloc(out, cap);
            if (!next) {
                free(out);
                return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("out of memory growing stdin line")));
            }
            out = next;
        }
        memcpy(out + out_len, lfw_stdin_buf + start, chunk);
        out_len += chunk;
        if (found_nl) {
            break;
        }
    }
    lean_object *s = lean_mk_string_from_bytes(out, out_len);
    free(out);
    return lean_io_result_mk_ok(s);
}
