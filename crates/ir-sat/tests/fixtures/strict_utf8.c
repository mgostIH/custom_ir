/* Original SysV x86-64 fixtures. The empty asm statements emit labels, not
 * implementations. They keep the recurrent live coordinates inspectable
 * even when GCC rotates the loops or splits the return blocks. */
#include <stddef.h>
#include <stdint.h>
#include <tmmintrin.h>

int utf8_scalar(const uint8_t *p, size_t n) {
    unsigned need = 0, lo = 0x80, hi = 0xbf;
    for (;;) {
        __asm__ volatile (".globl scalar_cut\nscalar_cut:"
                          : "+D"(p), "+S"(n), "+d"(need), "+c"(lo), "+a"(hi)
                          : : "memory", "cc");
        if (!n) return need == 0;
        unsigned x = *p++;
        --n;
        if (need) {
            if (x < lo || x > hi) return 0;
            --need;
            lo = 0x80;
            hi = 0xbf;
        } else if (x >= 0x80) {
            if (x < 0xc2 || x > 0xf4) return 0;
            need = 1 + (x >= 0xe0) + (x >= 0xf0);
            lo = x == 0xe0 ? 0xa0 : x == 0xf0 ? 0x90 : 0x80;
            hi = x == 0xed ? 0x9f : x == 0xf4 ? 0x8f : 0xbf;
        }
    }
}

static inline __m128i splat(unsigned x) { return _mm_set1_epi8((char)x); }

/* Each lane is 0xff exactly for first <= x <= 0xf4 (unsigned). */
static inline __m128i lead(__m128i x, unsigned first) {
    __m128i zero = _mm_setzero_si128();
    __m128i below = _mm_cmpeq_epi8(_mm_subs_epu8(x, splat(first - 1)), zero);
    __m128i legal = _mm_cmpeq_epi8(_mm_subs_epu8(x, splat(0xf4)), zero);
    return _mm_andnot_si128(below, legal);
}

static inline __m128i high(__m128i x) {
    return _mm_and_si128(_mm_srli_epi16(x, 4), splat(15));
}

static inline __m128i errors(__m128i x, __m128i prev) {
    __m128i a = _mm_alignr_epi8(x, prev, 15);
    __m128i b = _mm_alignr_epi8(x, prev, 14);
    __m128i c = _mm_alignr_epi8(x, prev, 13);
    __m128i need = _mm_or_si128(lead(a, 0xc2),
                    _mm_or_si128(lead(b, 0xe0), lead(c, 0xf0)));
    /* In signed bytes the interval 80..bf is [-128,-65]. */
    __m128i cont = _mm_cmpgt_epi8(splat(0xc0), x);
    __m128i wrong = _mm_xor_si128(need, cont);
    __m128i illegal = _mm_or_si128(_mm_subs_epu8(x, splat(0xf4)),
        _mm_cmpeq_epi8(_mm_and_si128(x, splat(0xfe)), splat(0xc0)));

    /* Independent low-bit categories for E0, ED, F0 and F4. */
    __m128i h = _mm_setr_epi8(0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,12);
    __m128i l = _mm_setr_epi8(5,0,0,0,8,0,0,0,0,0,0,0,0,2,0,0);
    __m128i k = _mm_setr_epi8(0,0,0,0,0,0,0,0,5,9,10,10,0,0,0,0);
    __m128i pair = _mm_and_si128(_mm_shuffle_epi8(h, high(a)),
        _mm_and_si128(_mm_shuffle_epi8(l, _mm_and_si128(a, splat(15))),
                      _mm_shuffle_epi8(k, high(x))));
    return _mm_or_si128(wrong, _mm_or_si128(illegal, pair));
}

int utf8_ssse3(const uint8_t *p, size_t n) {
    register __m128i prev __asm__("xmm0") = _mm_setzero_si128();
    register __m128i bad __asm__("xmm1") = _mm_setzero_si128();
    for (;;) {
        __asm__ volatile (".globl vector_cut\nvector_cut:"
                          : "+D"(p), "+S"(n), "+x"(prev), "+x"(bad)
                          : : "memory", "cc", "xmm2", "xmm3", "xmm4", "xmm5",
                            "xmm6", "xmm7", "xmm8", "xmm9", "xmm10", "xmm11",
                            "xmm12", "xmm13", "xmm14", "xmm15");
        __m128i x;
        if (n >= 16) {
            x = _mm_loadu_si128((const __m128i_u *)p);
        } else {
#ifdef CALLER_PADDED
            /* Separate theorem domain for the padding tests. */
            x = n ? _mm_loadu_si128((const __m128i_u *)p) : _mm_setzero_si128();
#ifndef OMIT_TAIL_MASK
            __m128i positions = _mm_setr_epi8(0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15);
            x = _mm_and_si128(x, _mm_cmpgt_epi8(splat(n), positions));
#endif
#else
            _Alignas(16) uint8_t tail[16] = {0};
            for (size_t i = 0; i < n; ++i) tail[i] = p[i];
#ifdef TRANSFORM_TAIL
            /* Test-only alternative: materialize an encoded byte in the
             * private object before the machine reads the whole block. */
            tail[0] ^= 0x80;
            __asm__ volatile ("" : "+m"(tail));
#endif
            x = _mm_load_si128((const __m128i *)tail);
#endif
        }
        bad = _mm_or_si128(bad, errors(x, prev));
        /* n < 16 leaves at least one ASCII sentinel: any pending lead in
         * the last three bytes forces a missing continuation at that lane.
         * Include the all-zero final block when the input ends exactly. */
        if (n < 16) break;
        prev = x;
        p += 16;
        n -= 16;
    }
    return _mm_movemask_epi8(_mm_cmpeq_epi8(bad, _mm_setzero_si128())) == 0xffff;
}
