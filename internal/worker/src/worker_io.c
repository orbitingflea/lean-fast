#include <lean/lean.h>

#ifdef _WIN32
#if defined(__has_include) && __has_include(<errno.h>) && __has_include(<stdlib.h>) && __has_include(<string.h>) && __has_include(<io.h>)
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <io.h>
#define lfw_read(fd, buf, n) ((ptrdiff_t)_read((fd), (buf), (unsigned int)(n)))
#define lfw_errno errno
#define LFW_EINTR EINTR
#else
extern void *realloc(void *ptr, size_t size);
extern void *memcpy(void *dst, const void *src, size_t n);
extern int _read(int fd, void *buf, unsigned int count);
extern int *_errno(void);
#define lfw_read(fd, buf, n) ((ptrdiff_t)_read((fd), (buf), (unsigned int)(n)))
#define lfw_errno (*_errno())
#define LFW_EINTR 4
#endif
#else
#if defined(__has_include) && __has_include(<errno.h>) && __has_include(<stdlib.h>) && __has_include(<string.h>) && __has_include(<unistd.h>)
#include <errno.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#define lfw_read read
#define lfw_errno errno
#define LFW_EINTR EINTR
#else
// Lean 4's bundled `leanc` invokes clang with `-nostdinc` and ships only
// freestanding clang headers plus `<lean/lean.h>`, omitting system libc headers.
extern void *realloc(void *ptr, size_t size);
extern void *memcpy(void *dst, const void *src, size_t n);
extern ptrdiff_t read(int fd, void *buf, size_t count);
#define lfw_read read
#if defined(__APPLE__) || defined(__FreeBSD__)
extern int *__error(void);
#define lfw_errno (*__error())
#else
extern int *__errno_location(void);
#define lfw_errno (*__errno_location())
#endif
#define LFW_EINTR 4
#endif
#endif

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

static const uint32_t lfw_sha256_k[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

static inline uint32_t lfw_rotr32(uint32_t x, unsigned n) {
    return (x >> n) | (x << (32u - n));
}

static inline uint32_t lfw_load_be32(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) |
           ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8) |
           ((uint32_t)p[3]);
}

static inline void lfw_store_be32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)v;
}

static void lfw_sha256_compress(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (size_t i = 0; i < 16; i++) {
        w[i] = lfw_load_be32(block + i * 4);
    }
    for (size_t i = 16; i < 64; i++) {
        uint32_t w15 = w[i - 15];
        uint32_t w2 = w[i - 2];
        uint32_t s0 = lfw_rotr32(w15, 7) ^ lfw_rotr32(w15, 18) ^ (w15 >> 3);
        uint32_t s1 = lfw_rotr32(w2, 17) ^ lfw_rotr32(w2, 19) ^ (w2 >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint32_t a = state[0];
    uint32_t b = state[1];
    uint32_t c = state[2];
    uint32_t d = state[3];
    uint32_t e = state[4];
    uint32_t f = state[5];
    uint32_t g = state[6];
    uint32_t h = state[7];

    for (size_t i = 0; i < 64; i++) {
        uint32_t s1 = lfw_rotr32(e, 6) ^ lfw_rotr32(e, 11) ^ lfw_rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + s1 + ch + lfw_sha256_k[i] + w[i];
        uint32_t s0 = lfw_rotr32(a, 2) ^ lfw_rotr32(a, 13) ^ lfw_rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = s0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

LEAN_EXPORT lean_obj_res lean_fast_sha256(b_lean_obj_arg msg) {
    const uint8_t *data = lean_sarray_cptr(msg);
    size_t len = lean_sarray_size(msg);
    uint32_t state[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };

    size_t off = 0;
    while (len - off >= 64) {
        lfw_sha256_compress(state, data + off);
        off += 64;
    }

    uint8_t tail[64];
    size_t rem = len - off;
    if (rem > 0) {
        memcpy(tail, data + off, rem);
    }
    tail[rem++] = 0x80u;
    if (rem > 56) {
        for (size_t i = rem; i < 64; i++) {
            tail[i] = 0;
        }
        lfw_sha256_compress(state, tail);
        rem = 0;
    }
    for (size_t i = rem; i < 56; i++) {
        tail[i] = 0;
    }
    uint64_t bit_len = (uint64_t)len << 3;
    lfw_store_be32(tail + 56, (uint32_t)(bit_len >> 32));
    lfw_store_be32(tail + 60, (uint32_t)bit_len);
    lfw_sha256_compress(state, tail);

    lean_obj_res out = lean_alloc_sarray(1, 32, 32);
    uint8_t *dst = lean_sarray_cptr(out);
    for (size_t i = 0; i < 8; i++) {
        lfw_store_be32(dst + i * 4, state[i]);
    }
    return out;
}
