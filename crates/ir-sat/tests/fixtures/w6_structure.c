/* Freestanding SysV leaf kernels. Volatile accesses expose each local
 * exchange and each K-panel boundary in the original machine trace. */
#include <stdint.h>
#include <tmmintrin.h>

#define SHUFFLE(name, first, second, third)                                  \
void name(const uint8_t *src, uint8_t *dst) {                                \
    __m128i x = _mm_loadu_si128((const __m128i_u *)src);                     \
    __m128i mask = _mm_setr_epi8(0, first, 8, 12, second, 5, 9, 13,           \
                                 third, 6, 10, 14, 3, 7, 11, 15);            \
    _mm_storeu_si128((__m128i_u *)dst, _mm_shuffle_epi8(x, mask));           \
}
SHUFFLE(permute, 4, 1, 2)
SHUFFLE(perm_duplicate, 0, 1, 2)
/* For tags 0..15, losing 1,2 and duplicating 0,3 preserves sum AND XOR. */
SHUFFLE(perm_checksum, 4, 0, 3)

/* 3x3 with a 2x2 block and both fringes. The last row starts at 256;
 * narrowing its offset to a byte silently selects row zero. */
#define MOVE(i, j) dst[(j)*pitch + (i)] = src[(index_t)((i)*stride + (j))]
#define TRANSPOSE(name, index_type, out_stride, tail_stride)                  \
void name(const volatile uint8_t *src, volatile uint8_t *dst) {              \
    typedef index_type index_t;                                              \
    unsigned pitch = out_stride, stride = 128;                               \
    MOVE(0,0); MOVE(1,0); MOVE(0,1); MOVE(1,1);                             \
    MOVE(0,2); MOVE(1,2);                                                    \
    stride = tail_stride;                                                    \
    MOVE(2,0); MOVE(2,1); MOVE(2,2);                                        \
}
TRANSPOSE(transpose, uint16_t, 4, 128)
TRANSPOSE(transpose_alias, uint16_t, 2, 128)
TRANSPOSE(transpose_wrap, uint8_t, 4, 128)
TRANSPOSE(transpose_tail, uint16_t, 4, 127)

#define CE(i, j) do {                                                        \
    __typeof__(+a[0]) x = a[i], y = a[j];                                    \
    a[i] = x < y ? x : y;                                                    \
    a[j] = x < y ? y : x;                                                    \
} while (0)
#define PREFIX4 CE(0,1); CE(2,3); CE(0,2); CE(1,3)
#define SORT4 PREFIX4; CE(1,2)
void sort4(volatile uint32_t *a)          { SORT4; }
void sort_missing(volatile uint32_t *a)   { PREFIX4; }
void sort_reversed(volatile uint32_t *a)  { PREFIX4; CE(2,1); }
void sort_signed(volatile int32_t *a)     { SORT4; }
void sort_duplicate(volatile uint32_t *a) {
    SORT4;
    uint32_t x = a[2], y = a[3];
    (void)y;
    a[2] = x; a[3] = x;
}
void sort_permutation(volatile uint32_t *a) {
    SORT4;
    uint32_t x = a[0], y = a[3];
    a[0] = y; a[3] = x;
}
void sort6(volatile int32_t *a) {
    CE(0,5); CE(1,3); CE(2,4);
    CE(1,2); CE(3,4);
    CE(0,3); CE(2,5);
    CE(0,1); CE(2,3); CE(4,5);
    CE(1,2); CE(3,4);
}

/* Packed A[2][4] (signed bytes), B[4][2] (unsigned bytes). Two K=2
 * contributions, then signed fixed-point scaling and unsigned clamping. */
struct result { int32_t acc[4]; uint8_t quantized[4]; };
enum variant { ORIGINAL, ZERO_EXT, MISSING, DUPLICATE, LANE, ZERO_POINT,
               FLOOR, EARLY_SAT, OVERREAD };

/* Zero instructions: keep the rounding and panel cut points visible. */
static inline int32_t cut(int32_t x) {
    __asm__ volatile ("" : "+r"(x));
    return x;
}
static inline int32_t saturate(int32_t x) {
    x = cut(x < 0 ? 0 : x);
    return x > 255 ? 255 : x;
}
static inline int32_t product(const volatile uint8_t *p, unsigned i, unsigned j,
                              unsigned k, enum variant mode) {
    uint8_t a = p[4*i+k];
    uint8_t b = p[8+2*k+j+(mode == OVERREAD && k == 3 && j == 1)];
    int32_t x = mode == ZERO_EXT ? (int32_t)a : (int32_t)(int8_t)a;
    return (x + 2) * ((int32_t)b - (mode == ZERO_POINT ? 4 : 3));
}
#define PANEL(i, j, k) do {                                                  \
    int32_t x = product(p, i, j, k, mode);                                    \
    int32_t y = product(p, i, j, (k)+1, mode);                                \
    int32_t sum = cut(x + (mode == MISSING ? 0 : y));                         \
    if (mode == DUPLICATE) sum += y;                                         \
    int32_t seed = (k) == 0 ? ((j) ? -13 : 11)                               \
                       : r->acc[2*(i)+(j)+(mode == LANE && !(i) && !(j))];   \
    r->acc[2*(i)+(j)] = sum + seed;                                          \
} while (0)
#define QUANTIZE(i) do {                                                     \
    int32_t x = r->acc[i];                                                   \
    if (mode == EARLY_SAT) x = cut(saturate(x));                             \
    x = cut(x * 3 + (mode == FLOOR ? 0 : 16));                               \
    r->quantized[i] = (uint8_t)saturate(cut(x >> 5));                         \
} while (0)
#define GEMM(name, mutation)                                                 \
void name(const volatile uint8_t *p, volatile struct result *r) {             \
    const enum variant mode = mutation;                                       \
    PANEL(0,0,0); PANEL(0,1,0); PANEL(1,0,0); PANEL(1,1,0);                  \
    PANEL(0,0,2); PANEL(0,1,2); PANEL(1,0,2); PANEL(1,1,2);                  \
    QUANTIZE(0); QUANTIZE(1); QUANTIZE(2); QUANTIZE(3);                      \
}
GEMM(gemm, ORIGINAL)
GEMM(gemm_extension, ZERO_EXT)
GEMM(gemm_missing, MISSING)
GEMM(gemm_duplicate, DUPLICATE)
GEMM(gemm_lane, LANE)
GEMM(gemm_zero, ZERO_POINT)
GEMM(gemm_round, FLOOR)
GEMM(gemm_saturate, EARLY_SAT)
GEMM(gemm_edge, OVERREAD)
