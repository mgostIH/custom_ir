#include <stddef.h>
#include <stdint.h>

// The proof uses the SysV register ABI at each of these entry points.
void my_memcpy(uint8_t *dst, const uint8_t *src, size_t n) {
    for (size_t i = 0; i < n; ++i) {
#ifdef CORRUPT_COPY
        dst[i] = src[i] + 1;
#else
        dst[i] = src[i];
#endif
    }
}

#ifdef TRUNCATE_COUNT
#define MAX_RUN 256
#else
#define MAX_RUN 255
#endif

// A maximal run of identical bytes, split before the count would overflow.
static inline __attribute__((always_inline))
size_t encode(const uint8_t *in, size_t n, uint8_t *out) {
    size_t m = 0;
    for (size_t i = 0; i < n;) {
        uint8_t value = in[i];
        size_t r = 1;
        while (r < MAX_RUN && i + r < n && in[i + r] == value)
            ++r;
        out[m] = (uint8_t)r;
        out[m + 1] = value;
        m += 2;
        i += r;
    }
    return m;
}

// Input consists of complete (nonzero count, byte) pairs.
static inline __attribute__((always_inline))
size_t decode(const uint8_t *tmp, size_t m, uint8_t *out) {
    size_t n = 0;
    for (size_t i = 0; i < m; i += 2) {
        size_t r = tmp[i];
        uint8_t value = tmp[i + 1];
        for (size_t j = 0; j < r; ++j) {
#ifdef CORRUPT_VALUE
            out[n++] = value + 1;
#else
            out[n++] = value;
#endif
        }
    }
#ifdef WRONG_LENGTH
    return n + 1;
#else
    return n;
#endif
}

size_t rle_encode(const uint8_t *in, size_t n, uint8_t *out) {
    return encode(in, n, out);
}

size_t rle_decode(const uint8_t *tmp, size_t m, uint8_t *out) {
    return decode(tmp, m, out);
}

size_t rle_roundtrip(const uint8_t *in, size_t n, uint8_t *tmp, uint8_t *out) {
    // Force a real spill and reload between the two machine calls.
    volatile size_t m = rle_encode(in, n, tmp);
    return rle_decode(tmp, m, out);
}

// Same codec, but one machine CFG so loop ghosts span both phases.
size_t rle_roundtrip_inline(const uint8_t *in, size_t n, uint8_t *tmp, uint8_t *out) {
    size_t m = encode(in, n, tmp);
    return decode(tmp, m, out);
}

// Linked into the same image so the callee theorems bind the same mapping.
size_t rle_bad_base(const uint8_t *in, size_t n, uint8_t *tmp, uint8_t *out) {
    volatile size_t m = rle_encode(in, n, tmp);
    return rle_decode(tmp + 1, m, out);
}

size_t rle_bad_m(const uint8_t *in, size_t n, uint8_t *tmp, uint8_t *out) {
    volatile size_t m = rle_encode(in, n, tmp);
    return rle_decode(tmp, m + 1, out);
}

size_t rle_corrupt(const uint8_t *in, size_t n, uint8_t *tmp, uint8_t *out) {
    volatile size_t m = rle_encode(in, n, tmp);
    tmp[0] = 0;
    return rle_decode(tmp, m, out);
}

size_t rle_twice(const uint8_t *in, size_t n, uint8_t *tmp, uint8_t *out) {
    volatile size_t m = rle_encode(in, n, tmp);
    return rle_encode(in, n, out) + m;
}
