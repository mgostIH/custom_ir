/* Freestanding SysV leaf kernels. The driver fixes buffer and return-slot
 * addresses and checks bounded lengths, not arbitrary placements or lengths.
 * Empty asm constraints pin EAX/XMM0 and expose intermediate coordinates;
 * the only instruction spelled in asm is the bit scan, since GCC's rep-
 * prefixed BSF can otherwise decode as a BMI1 instruction. */
#include <emmintrin.h>
#include <stddef.h>
#include <stdint.h>

#define LABEL(name) ".globl " #name "\n" #name ":"

int cmp_scalar(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; ++i)
        if (a[i] != b[i]) return (int)a[i] - (int)b[i];
    return 0;
}

/* One legacy XMM block, then an exact scalar tail (no readable padding). */
#define COMPARE(name, scan, byte, skip)                                        \
int name(const uint8_t *a, const uint8_t *b, size_t n) {                       \
    if (n >= 16) {                                                             \
        __m128i x = _mm_loadu_si128((const __m128i_u *)a);                    \
        __m128i y = _mm_loadu_si128((const __m128i_u *)b);                    \
        unsigned mask = _mm_movemask_epi8(_mm_cmpeq_epi8(x, y)) ^ 0xffffu;    \
        __asm__ volatile (LABEL(name##_mask) : "+a"(mask) : : "cc", "memory");\
        if (mask) {                                                            \
            unsigned lane;                                                     \
            __asm__ (scan " %1,%0" : "=r"(lane) : "r"(mask) : "cc");         \
            __asm__ volatile (LABEL(name##_lane) : "+a"(lane) : : "memory");  \
            return (int)(byte)a[lane] - (int)(byte)b[lane];                   \
        }                                                                      \
        a += 16; b += 16; n -= 16;                                             \
    }                                                                          \
    for (size_t i = 0; i + skip < n; ++i)                                     \
        if (a[i] != b[i]) return (int)(byte)a[i] - (int)(byte)b[i];           \
    return 0;                                                                  \
}

COMPARE(cmp_xmm, "bsfl", uint8_t, 0)
COMPARE(cmp_high, "bsrl", uint8_t, 0)
COMPARE(cmp_signed, "bsfl", int8_t, 0)
COMPARE(cmp_short, "bsfl", uint8_t, 1)

uint32_t sum_scalar(const uint32_t *p) {
    uint32_t s = 0;
    for (unsigned i = 0; i < 8; ++i) s += p[i];
    return s;
}

uint32_t xor_scalar(const uint32_t *p) {
    uint32_t s = 0;
    for (unsigned i = 0; i < 8; ++i) s ^= p[i];
    return s;
}

#define REDUCE(name, op, finish, seed)                                         \
uint32_t name(const uint32_t *p) {                                             \
    __m128i a = _mm_loadu_si128((const __m128i_u *)p);                         \
    __m128i b = _mm_loadu_si128((const __m128i_u *)(p + 4));                   \
    unsigned initial = seed;                                                   \
    __asm__ volatile ("" : "+r"(initial));                                     \
    register __m128i v __asm__("xmm0") = op(_mm_cvtsi32_si128(initial), a);    \
    v = op(v, b);                                                              \
    __asm__ volatile (LABEL(name##_pairs) : "+x"(v));                         \
    v = op(v, _mm_srli_si128(v, 8));                                          \
    if (finish) v = op(v, _mm_srli_si128(v, 4));                              \
    return (uint32_t)_mm_cvtsi128_si32(v);                                    \
}

REDUCE(sum_xmm, _mm_add_epi32, 1, 0)
REDUCE(xor_xmm, _mm_xor_si128, 1, 0)
REDUCE(sum_missing, _mm_add_epi32, 0, 0)
REDUCE(xor_seed, _mm_xor_si128, 1, 1)

uint32_t sat_scalar(const uint8_t *p) {
    unsigned s = 0;
    for (unsigned i = 0; i < 4; ++i) {
        s += p[i];
        if (s > 255) s = 255;
    }
    return s;
}

/* Unsigned saturating addition IS associative. Only the mixed-mode tree
 * needs the additional no-wrap proof for the two low pair sums. */
#define SATURATE(name, pair)                                                   \
uint32_t name(const uint8_t *p) {                                              \
    __m128i x = _mm_loadu_si32(p);                                             \
    register __m128i v __asm__("xmm0") = pair(x, _mm_srli_si128(x, 2));       \
    __asm__ volatile (LABEL(name##_pairs) : "+x"(v));                         \
    v = _mm_adds_epu8(v, _mm_srli_si128(v, 1));                               \
    return (uint8_t)_mm_cvtsi128_si32(v);                                     \
}

SATURATE(sat_xmm, _mm_adds_epu8)
SATURATE(sat_mixed, _mm_add_epi8)

/* Each volatile store is externally observable. Keep the true running sum
 * live in EAX across the store, including in the bad-emission original. */
#define EMIT(index, delta) do {                                                \
    s += p[index];                                                             \
    __asm__ volatile ("" : "+a"(s) : : "memory");                            \
    q[index] = s + (delta);                                                    \
    __asm__ volatile ("" : "+a"(s) : : "memory");                            \
} while (0)

#define SCAN(name, bad, extra, overwrite)                                      \
uint32_t name(const volatile uint32_t *p, volatile uint32_t *q, size_t n) {     \
    uint32_t s = 0;                                                            \
    for (size_t i = 0; i < n; ++i) EMIT(i, bad && i == 1);                    \
    if (extra) q[n] = s;                                                       \
    if (overwrite && n) q[0] ^= 1u;                                           \
    return s;                                                                  \
}

SCAN(prefix_scalar, 0, 0, 0)
SCAN(prefix_wrong, 1, 0, 0)
SCAN(prefix_extra, 0, 1, 0)
SCAN(prefix_overwrite, 0, 0, 1)

uint32_t prefix_pair(const volatile uint32_t *p, volatile uint32_t *q, size_t n) {
    uint32_t s = 0;
    size_t i = 0;
    while (n - i >= 2) {
        EMIT(i, 0);
        EMIT(i + 1, 0);
        i += 2;
    }
    if (i < n) EMIT(i, 0);
    return s;
}
