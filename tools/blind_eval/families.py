"""12 UB-free freestanding C semantic families partitioned per §4d.10.5 and §4d.10.8.

Every subject exports the uniform pure ABI:
    uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out);
writing at most 64 bytes into `out` and returning a 64-bit summary scalar.
Neither `subject_entry` nor any helper calls libc or invokes undefined behavior.
"""

from __future__ import annotations

from dataclasses import dataclass

from tools.blind_harness.schema import Partition


@dataclass(frozen=True)
class FamilySpec:
    family_id: str
    partition: Partition
    min_len: int
    max_len: int | None
    observation_name: str
    spec_name: str
    requires_total: bool
    ref_c: str
    pos_c: str
    neg_c: str
    mutation_desc: str
    disagreement_desc: str
    positive_inputs_hex: tuple[str, ...]
    negative_witness_hex: str

    def observed_out_len(self, input_len: int) -> int:
        if self.observation_name == "ret_and_out1":
            return 1
        if self.observation_name == "ret_and_out4":
            return 4
        if self.observation_name == "ret_and_out16":
            return 16
        if self.observation_name == "ret_and_out_len":
            cap = self.max_len if self.max_len is not None else 64
            return min(input_len, cap)
        if self.observation_name == "ret_and_out_plus3":
            cap = self.max_len if self.max_len is not None else 32
            return min(input_len, cap) + 3
        raise ValueError(f"unknown observation_name {self.observation_name!r}")


_COMMON_HEADER = """\
#include <stdint.h>
"""

_GF2_REF = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint32_t s = 0x13579bdfu;
    for (uint64_t i = 0; i < len; ++i) {
        s ^= (uint32_t)in[i];
        for (int b = 0; b < 8; ++b) {
            uint32_t mask = 0u - (s & 1u);
            s = (s >> 1) ^ (0x82f63b78u & mask);
        }
    }
    out[0] = (uint8_t)(s & 0xffu);
    out[1] = (uint8_t)((s >> 8) & 0xffu);
    out[2] = (uint8_t)((s >> 16) & 0xffu);
    out[3] = (uint8_t)((s >> 24) & 0xffu);
    return (uint64_t)s;
}
"""

_GF2_POS = _COMMON_HEADER + """\
static uint32_t step2(uint32_t s) {
    s = (s >> 1) ^ (0x82f63b78u & (0u - (s & 1u)));
    s = (s >> 1) ^ (0x82f63b78u & (0u - (s & 1u)));
    return s;
}
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint32_t s = 0x13579bdfu;
    for (uint64_t i = 0; i < len; ++i) {
        s ^= (uint32_t)in[i];
        s = step2(step2(step2(step2(s))));
    }
    for (int k = 0; k < 4; ++k) {
        out[k] = (uint8_t)((s >> (k * 8)) & 0xffu);
    }
    return (uint64_t)s;
}
"""

_GF2_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint32_t s = 0x13579bdfu;
    for (uint64_t i = 0; i < len; ++i) {
        s ^= (uint32_t)in[i];
        for (int b = 0; b < 8; ++b) {
            uint32_t mask = 0u - (s & 1u);
            s = (s >> 1) ^ (0x82f63b79u & mask); /* wrong polynomial LSB */
        }
    }
    out[0] = (uint8_t)(s & 0xffu);
    out[1] = (uint8_t)((s >> 8) & 0xffu);
    out[2] = (uint8_t)((s >> 16) & 0xffu);
    out[3] = (uint8_t)((s >> 24) & 0xffu);
    return (uint64_t)s;
}
"""

_MOD_REF = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint32_t acc = 7u;
    for (uint64_t i = 0; i < len; ++i) {
        acc = (acc * 33u) + (uint32_t)in[i] + 5u;
    }
    out[0] = (uint8_t)acc;
    out[1] = (uint8_t)(acc >> 8);
    out[2] = (uint8_t)(acc >> 16);
    out[3] = (uint8_t)(acc >> 24);
    return (uint64_t)acc;
}
"""

_MOD_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint32_t acc = 7u;
    uint64_t i = 0u;
    while (len - i >= 2u) {
        /* Composed 2-byte affine step: 33*(33*acc + x + 5) + y + 5 */
        acc = acc * 1089u + (uint32_t)in[i] * 33u + (uint32_t)in[i + 1u] + 170u;
        i += 2u;
    }
    if (i < len) {
        acc = (acc * 33u) + (uint32_t)in[i] + 5u;
    }
    out[0] = (uint8_t)(acc & 0xffu);
    out[1] = (uint8_t)((acc >> 8) & 0xffu);
    out[2] = (uint8_t)((acc >> 16) & 0xffu);
    out[3] = (uint8_t)((acc >> 24) & 0xffu);
    return (uint64_t)acc;
}
"""

_MOD_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint32_t acc = 7u;
    for (uint64_t i = 0; i < len; ++i) {
        acc = (acc * 31u) + (uint32_t)in[i] + 5u; /* wrong multiplier */
    }
    out[0] = (uint8_t)acc;
    out[1] = (uint8_t)(acc >> 8);
    out[2] = (uint8_t)(acc >> 16);
    out[3] = (uint8_t)(acc >> 24);
    return (uint64_t)acc;
}
"""

_MEMCPY_REF = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t n = len > 64u ? 64u : len;
    for (uint64_t i = 0; i < n; ++i) {
        out[i] = in[i];
    }
    return n;
}
"""

_MEMCPY_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t n = len > 64u ? 64u : len;
    uint64_t i = 0;
    while (i + 2u <= n) {
        uint8_t a = in[i];
        uint8_t b = in[i + 1u];
        out[i] = a;
        out[i + 1u] = b;
        i += 2u;
    }
    if (i < n) {
        out[i] = in[i];
    }
    return n;
}
"""

_MEMCPY_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t n = len > 64u ? 64u : len;
    if (n > 0u) {
        for (uint64_t i = 0; i + 1u < n; ++i) { /* off-by-one trailing byte */
            out[i] = in[i];
        }
    }
    return n;
}
"""

_VALIDATOR_REF = _COMMON_HEADER + """\
/* Protocol token validator: [A-F0-9]+ ending in ';' optional empty rejected */
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint32_t st = 0u; /* 0=start, 1=hex, 2=done, 3=err */
    for (uint64_t i = 0; i < len; ++i) {
        uint8_t c = in[i];
        int is_hex = (c >= '0' && c <= '9') || (c >= 'A' && c <= 'F');
        if (st == 0u) {
            st = is_hex ? 1u : 3u;
        } else if (st == 1u) {
            if (is_hex) { st = 1u; }
            else if (c == ';') { st = 2u; }
            else { st = 3u; }
        } else {
            st = 3u;
        }
    }
    uint64_t ok = (st == 2u) ? 1u : 0u;
    out[0] = (uint8_t)ok;
    return ok;
}
"""

_VALIDATOR_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 2u || in[len - 1u] != ';') {
        out[0] = 0u;
        return 0u;
    }
    for (uint64_t i = 0; i + 1u < len; ++i) {
        uint8_t c = in[i];
        uint8_t d = (uint8_t)(c - '0');
        uint8_t h = (uint8_t)(c - 'A');
        if (!(d <= 9u || h <= 5u)) {
            out[0] = 0u;
            return 0u;
        }
    }
    out[0] = 1u;
    return 1u;
}
"""

_VALIDATOR_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint32_t st = 0u;
    for (uint64_t i = 0; i < len; ++i) {
        uint8_t c = in[i];
        int is_hex = (c >= '0' && c <= '9') || (c >= 'A' && c <= 'F');
        if (st == 0u) {
            st = is_hex ? 1u : 3u;
        } else if (st == 1u) {
            if (is_hex) { st = 1u; }
            else if (c == ';') { st = 2u; }
            else { st = 3u; }
        } else {
            st = 3u;
        }
    }
    uint64_t ok = (st == 1u || st == 2u) ? 1u : 0u; /* invalid accepting state */
    out[0] = (uint8_t)ok;
    return ok;
}
"""

_OVERLAP_REF = _COMMON_HEADER + """\
/* Move first n<=32 bytes inside local buffer from offset 0 to offset shift=3 (dst>src). */
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint8_t buf[64];
    for (int i = 0; i < 64; ++i) buf[i] = 0u;
    uint64_t n = len > 32u ? 32u : len;
    for (uint64_t i = 0; i < n; ++i) buf[i] = in[i];
    uint64_t src = 0u, dst = 3u;
    if (dst > src && dst < src + n) {
        for (uint64_t i = n; i > 0u; --i) {
            buf[dst + i - 1u] = buf[src + i - 1u];
        }
    } else {
        for (uint64_t i = 0; i < n; ++i) {
            buf[dst + i] = buf[src + i];
        }
    }
    for (uint64_t i = 0; i < n + 3u; ++i) out[i] = buf[i];
    return n;
}
"""

_OVERLAP_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint8_t buf[64];
    for (int i = 0; i < 64; ++i) buf[i] = 0u;
    uint64_t n = len > 32u ? 32u : len;
    for (uint64_t i = 0; i < n; ++i) buf[i] = in[i];
    uint64_t i = n;
    while (i != 0u) {
        --i;
        buf[i + 3u] = buf[i];
    }
    for (uint64_t k = 0; k < n + 3u; ++k) out[k] = buf[k];
    return n;
}
"""

_OVERLAP_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint8_t buf[64];
    for (int i = 0; i < 64; ++i) buf[i] = 0u;
    uint64_t n = len > 32u ? 32u : len;
    for (uint64_t i = 0; i < n; ++i) buf[i] = in[i];
    /* wrong direction: forward copy clobbers overlapping unread source */
    for (uint64_t i = 0; i < n; ++i) {
        buf[3u + i] = buf[i];
    }
    for (uint64_t i = 0; i < n + 3u; ++i) out[i] = buf[i];
    return n;
}
"""

_MIXED_REF = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    static const uint8_t tbl[8] = {3, 7, 11, 2, 13, 5, 17, 19};
    uint32_t acc = 0u;
    for (uint64_t i = 0; i < len; ++i) {
        uint8_t b = in[i];
        if ((b & 0x80u) != 0u) {
            acc += (uint32_t)tbl[b & 7u] ^ (uint32_t)(b >> 1);
        } else {
            acc = (acc * 5u) + (uint32_t)b;
        }
    }
    out[0] = (uint8_t)acc;
    out[1] = (uint8_t)(acc >> 8);
    out[2] = (uint8_t)(acc >> 16);
    out[3] = (uint8_t)(acc >> 24);
    return (uint64_t)acc;
}
"""

_MIXED_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    static const uint8_t tbl[8] = {3, 7, 11, 2, 13, 5, 17, 19};
    uint32_t acc = 0u;
    for (uint64_t i = 0; i < len; ++i) {
        uint8_t b = in[i];
        uint32_t hi = acc + ((uint32_t)tbl[b & 7u] ^ (uint32_t)(b >> 1));
        uint32_t lo = ((acc << 2) + acc) + (uint32_t)b;
        uint32_t mask = 0u - (uint32_t)((b >> 7) & 1u);
        acc = (hi & mask) | (lo & ~mask);
    }
    out[0] = (uint8_t)acc;
    out[1] = (uint8_t)(acc >> 8);
    out[2] = (uint8_t)(acc >> 16);
    out[3] = (uint8_t)(acc >> 24);
    return (uint64_t)acc;
}
"""

_MIXED_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    static const uint8_t tbl[8] = {3, 7, 11, 2, 13, 5, 17, 23}; /* wrong table[7] */
    uint32_t acc = 0u;
    for (uint64_t i = 0; i < len; ++i) {
        uint8_t b = in[i];
        if ((b & 0x80u) != 0u) {
            acc += (uint32_t)tbl[b & 7u] ^ (uint32_t)(b >> 1);
        } else {
            acc = (acc * 5u) + (uint32_t)b;
        }
    }
    out[0] = (uint8_t)acc;
    out[1] = (uint8_t)(acc >> 8);
    out[2] = (uint8_t)(acc >> 16);
    out[3] = (uint8_t)(acc >> 24);
    return (uint64_t)acc;
}
"""

_UTF8_REF = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t i = 0u;
    while (i < len) {
        uint8_t b0 = in[i];
        if (b0 <= 0x7fu) { i += 1u; continue; }
        if (b0 >= 0xc2u && b0 <= 0xdfu) {
            if (len - i < 2u) { out[0] = 0u; return 0u; }
            uint8_t b1 = in[i + 1u];
            if ((b1 & 0xc0u) != 0x80u) { out[0] = 0u; return 0u; }
            i += 2u; continue;
        }
        if (b0 >= 0xe0u && b0 <= 0xefu) {
            if (len - i < 3u) { out[0] = 0u; return 0u; }
            uint8_t b1 = in[i + 1u], b2 = in[i + 2u];
            if ((b1 & 0xc0u) != 0x80u || (b2 & 0xc0u) != 0x80u) { out[0] = 0u; return 0u; }
            if (b0 == 0xe0u && b1 < 0xa0u) { out[0] = 0u; return 0u; }
            if (b0 == 0xedu && b1 >= 0xa0u) { out[0] = 0u; return 0u; }
            i += 3u; continue;
        }
        if (b0 >= 0xf0u && b0 <= 0xf4u) {
            if (len - i < 4u) { out[0] = 0u; return 0u; }
            uint8_t b1 = in[i + 1u], b2 = in[i + 2u], b3 = in[i + 3u];
            if ((b1 & 0xc0u) != 0x80u || (b2 & 0xc0u) != 0x80u || (b3 & 0xc0u) != 0x80u) {
                out[0] = 0u; return 0u;
            }
            if (b0 == 0xf0u && b1 < 0x90u) { out[0] = 0u; return 0u; }
            if (b0 == 0xf4u && b1 >= 0x90u) { out[0] = 0u; return 0u; }
            i += 4u; continue;
        }
        out[0] = 0u; return 0u;
    }
    out[0] = 1u;
    return 1u;
}
"""

_UTF8_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    /* Byte-by-byte strict DFA */
    uint8_t rem = 0u, lo = 0x80u, hi = 0xbfu;
    for (uint64_t i = 0; i < len; ++i) {
        uint8_t b = in[i];
        if (rem == 0u) {
            if (b < 0x80u) { continue; }
            if (b >= 0xc2u && b <= 0xdfu) { rem = 1u; lo = 0x80u; hi = 0xbfu; }
            else if (b == 0xe0u) { rem = 2u; lo = 0xa0u; hi = 0xbfu; }
            else if (b == 0xedu) { rem = 2u; lo = 0x80u; hi = 0x9fu; }
            else if (b >= 0xe1u && b <= 0xefu) { rem = 2u; lo = 0x80u; hi = 0xbfu; }
            else if (b == 0xf0u) { rem = 3u; lo = 0x90u; hi = 0xbfu; }
            else if (b == 0xf4u) { rem = 3u; lo = 0x80u; hi = 0x8fu; }
            else if (b >= 0xf1u && b <= 0xf3u) { rem = 3u; lo = 0x80u; hi = 0xbfu; }
            else { out[0] = 0u; return 0u; }
        } else {
            if (b < lo || b > hi) { out[0] = 0u; return 0u; }
            lo = 0x80u; hi = 0xbfu; --rem;
        }
    }
    uint64_t ok = (rem == 0u) ? 1u : 0u;
    out[0] = (uint8_t)ok;
    return ok;
}
"""

_UTF8_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint8_t rem = 0u, lo = 0x80u, hi = 0xbfu;
    for (uint64_t i = 0; i < len; ++i) {
        uint8_t b = in[i];
        if (rem == 0u) {
            if (b < 0x80u) { continue; }
            if (b >= 0xc2u && b <= 0xdfu) { rem = 1u; lo = 0x80u; hi = 0xbfu; }
            else if (b == 0xe0u) { rem = 2u; lo = 0x80u; hi = 0xbfu; } /* allows overlong E0 80..9F */
            else if (b == 0xedu) { rem = 2u; lo = 0x80u; hi = 0x9fu; }
            else if (b >= 0xe1u && b <= 0xefu) { rem = 2u; lo = 0x80u; hi = 0xbfu; }
            else if (b == 0xf0u) { rem = 3u; lo = 0x90u; hi = 0xbfu; }
            else if (b == 0xf4u) { rem = 3u; lo = 0x80u; hi = 0x8fu; }
            else if (b >= 0xf1u && b <= 0xf3u) { rem = 3u; lo = 0x80u; hi = 0xbfu; }
            else { out[0] = 0u; return 0u; }
        } else {
            if (b < lo || b > hi) { out[0] = 0u; return 0u; }
            lo = 0x80u; hi = 0xbfu; --rem;
        }
    }
    uint64_t ok = (rem == 0u) ? 1u : 0u;
    out[0] = (uint8_t)ok;
    return ok;
}
"""

_CMP_REF = _COMMON_HEADER + """\
/* Unsigned memcmp between first half and second half of `in`. */
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t half = len / 2u;
    int32_t res = 0;
    for (uint64_t i = 0; i < half; ++i) {
        uint8_t a = in[i], b = in[half + i];
        if (a != b) {
            res = (int32_t)a - (int32_t)b;
            break;
        }
    }
    uint32_t u = (uint32_t)res;
    out[0] = (uint8_t)u;
    out[1] = (uint8_t)(u >> 8);
    out[2] = (uint8_t)(u >> 16);
    out[3] = (uint8_t)(u >> 24);
    return (uint64_t)u;
}
"""

_CMP_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t half = len >> 1;
    uint64_t i = 0u;
    while (i < half && in[i] == in[half + i]) {
        ++i;
    }
    int32_t res = (i == half) ? 0 : ((int32_t)(uint32_t)in[i] - (int32_t)(uint32_t)in[half + i]);
    uint32_t u = (uint32_t)res;
    out[0] = (uint8_t)u;
    out[1] = (uint8_t)(u >> 8);
    out[2] = (uint8_t)(u >> 16);
    out[3] = (uint8_t)(u >> 24);
    return (uint64_t)u;
}
"""

_CMP_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t half = len / 2u;
    int32_t res = 0;
    for (uint64_t i = 0; i < half; ++i) {
        int8_t a = (int8_t)in[i], b = (int8_t)in[half + i]; /* signed char bug */
        if (a != b) {
            res = (int32_t)a - (int32_t)b;
            break;
        }
    }
    uint32_t u = (uint32_t)res;
    out[0] = (uint8_t)u;
    out[1] = (uint8_t)(u >> 8);
    out[2] = (uint8_t)(u >> 16);
    out[3] = (uint8_t)(u >> 24);
    return (uint64_t)u;
}
"""

_SCAN_REF = _COMMON_HEADER + """\
/* Prefix XOR scan emitting all intermediate bytes + returning final XOR reduction. */
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t n = len > 32u ? 32u : len;
    uint8_t acc = 0u;
    for (uint64_t i = 0; i < n; ++i) {
        acc ^= in[i];
        out[i] = acc;
    }
    return (uint64_t)acc;
}
"""

_SCAN_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t n = len > 32u ? 32u : len;
    uint8_t acc = 0u;
    uint64_t i = 0u;
    while (i + 2u <= n) {
        uint8_t a0 = (uint8_t)(acc ^ in[i]);
        uint8_t a1 = (uint8_t)(a0 ^ in[i + 1u]);
        out[i] = a0;
        out[i + 1u] = a1;
        acc = a1;
        i += 2u;
    }
    if (i < n) {
        acc ^= in[i];
        out[i] = acc;
    }
    return (uint64_t)acc;
}
"""

_SCAN_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    uint64_t n = len > 32u ? 32u : len;
    uint8_t acc = 0u;
    for (uint64_t i = 0; i < n; ++i) {
        acc ^= in[i];
        out[i] = acc;
    }
    if (n >= 2u) {
        out[0] ^= 1u; /* wrong intermediate emit, final reduction unchanged */
    }
    return (uint64_t)acc;
}
"""

_TRANSPOSE_REF = _COMMON_HEADER + """\
/* 4x4 byte matrix transpose (16 bytes). */
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 16u) return 0u;
    for (uint64_t r = 0; r < 4u; ++r) {
        for (uint64_t c = 0; c < 4u; ++c) {
            out[c * 4u + r] = in[r * 4u + c];
        }
    }
    uint64_t xor_sum = 0u;
    for (uint64_t i = 0; i < 16u; ++i) xor_sum ^= out[i];
    return xor_sum;
}
"""

_TRANSPOSE_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 16u) return 0u;
    for (uint64_t c = 0; c < 4u; ++c) {
        out[c * 4u + 0u] = in[0u + c];
        out[c * 4u + 1u] = in[4u + c];
        out[c * 4u + 2u] = in[8u + c];
        out[c * 4u + 3u] = in[12u + c];
    }
    uint64_t xor_sum = 0u;
    for (uint64_t i = 0; i < 16u; ++i) xor_sum ^= out[i];
    return xor_sum;
}
"""

_TRANSPOSE_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 16u) return 0u;
    for (uint64_t r = 0; r < 4u; ++r) {
        for (uint64_t c = 0; c < 4u; ++c) {
            out[c * 4u + r] = in[r * 4u + c];
        }
    }
    out[4] = out[1]; /* duplicate lane (0,1) and lose lane (1,0) */
    uint64_t xor_sum = 0u;
    for (uint64_t i = 0; i < 16u; ++i) xor_sum ^= out[i];
    return xor_sum;
}
"""

_SORT_REF = _COMMON_HEADER + """\
static void cex(uint8_t *a, uint8_t *b) {
    uint8_t x = *a, y = *b;
    *a = x < y ? x : y;
    *b = x < y ? y : x;
}
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 4u) return 0u;
    uint8_t v[4] = {in[0], in[1], in[2], in[3]};
    cex(&v[0], &v[2]); cex(&v[1], &v[3]);
    cex(&v[0], &v[1]); cex(&v[2], &v[3]);
    cex(&v[1], &v[2]);
    for (int i = 0; i < 4; ++i) out[i] = v[i];
    return ((uint64_t)v[0]) | ((uint64_t)v[1] << 8) | ((uint64_t)v[2] << 16) | ((uint64_t)v[3] << 24);
}
"""

_SORT_POS = _COMMON_HEADER + """\
static void cex2(uint8_t *a, uint8_t *b) {
    if (*a > *b) { uint8_t t = *a; *a = *b; *b = t; }
}
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 4u) return 0u;
    uint8_t v[4] = {in[0], in[1], in[2], in[3]};
    cex2(&v[0], &v[1]); cex2(&v[2], &v[3]);
    cex2(&v[0], &v[2]); cex2(&v[1], &v[3]);
    cex2(&v[1], &v[2]);
    for (int i = 0; i < 4; ++i) out[i] = v[i];
    return ((uint64_t)v[0]) | ((uint64_t)v[1] << 8) | ((uint64_t)v[2] << 16) | ((uint64_t)v[3] << 24);
}
"""

_SORT_NEG = _COMMON_HEADER + """\
static void cex(uint8_t *a, uint8_t *b) {
    uint8_t x = *a, y = *b;
    *a = x < y ? x : y;
    *b = x < y ? y : x;
}
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 4u) return 0u;
    uint8_t v[4] = {in[0], in[1], in[2], in[3]};
    cex(&v[0], &v[2]); cex(&v[1], &v[3]);
    cex(&v[0], &v[1]); cex(&v[2], &v[3]);
    /* missing final cex(&v[1], &v[2]) */
    for (int i = 0; i < 4; ++i) out[i] = v[i];
    return ((uint64_t)v[0]) | ((uint64_t)v[1] << 8) | ((uint64_t)v[2] << 16) | ((uint64_t)v[3] << 24);
}
"""

_QUANT_REF = _COMMON_HEADER + """\
/* 4-lane quantized i8 dot product with zp_a=-3, bias=5, round-half-away >>2, saturate to i8. */
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 8u) return 0u;
    int32_t acc = 5;
    for (int i = 0; i < 4; ++i) {
        int32_t a = (int32_t)(int8_t)in[i] - (-3);
        int32_t b = (int32_t)(int8_t)in[4 + i];
        acc += a * b;
    }
    int32_t q = acc >= 0 ? (acc + 2) / 4 : -(((-acc) + 2) / 4);
    if (q > 127) q = 127;
    if (q < -128) q = -128;
    out[0] = (uint8_t)(int8_t)q;
    return (uint64_t)(uint32_t)q;
}
"""

_QUANT_POS = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 8u) return 0u;
    int32_t dot = 0;
    int32_t sum_b = 0;
    for (int i = 0; i < 4; ++i) {
        int32_t a = (int32_t)(int8_t)in[i];
        int32_t b = (int32_t)(int8_t)in[4 + i];
        dot += a * b;
        sum_b += b;
    }
    int32_t acc = 5 + dot + 3 * sum_b;
    int32_t q = acc >= 0 ? (acc + 2) / 4 : -(((-acc) + 2) / 4);
    if (q > 127) q = 127;
    if (q < -128) q = -128;
    out[0] = (uint8_t)(int8_t)q;
    return (uint64_t)(uint32_t)q;
}
"""

_QUANT_NEG = _COMMON_HEADER + """\
uint64_t subject_entry(const uint8_t * restrict in, uint64_t len, uint8_t * restrict out) {
    if (len < 8u) return 0u;
    int32_t acc = 5;
    for (int i = 0; i < 4; ++i) {
        int32_t a = (int32_t)(int8_t)in[i] - (-3);
        int32_t b = (int32_t)(int8_t)in[4 + i];
        acc += a * b;
    }
    int32_t q = acc / 4; /* truncation toward zero instead of round-half-away */
    if (q > 127) q = 127;
    if (q < -128) q = -128;
    out[0] = (uint8_t)(int8_t)q;
    return (uint64_t)(uint32_t)q;
}
"""


FAMILIES: tuple[FamilySpec, ...] = (
    # Development partition (3 families)
    FamilySpec(
        family_id="gf2_affine",
        partition=Partition.DEVELOPMENT,
        min_len=0,
        max_len=None,
        observation_name="ret_and_out4",
        spec_name="gf2_crc32c_lfsr_v1",
        requires_total=True,
        ref_c=_GF2_REF,
        pos_c=_GF2_POS,
        neg_c=_GF2_NEG,
        mutation_desc="flipped_polynomial_lsb",
        disagreement_desc="gf2_state_and_out4_mismatch",
        positive_inputs_hex=("", "00", "313233343536373839", "ff010203a55a"),
        negative_witness_hex="31323334",
    ),
    FamilySpec(
        family_id="modular_affine",
        partition=Partition.DEVELOPMENT,
        min_len=0,
        max_len=None,
        observation_name="ret_and_out4",
        spec_name="mod32_affine_mul33_v1",
        requires_total=True,
        ref_c=_MOD_REF,
        pos_c=_MOD_POS,
        neg_c=_MOD_NEG,
        mutation_desc="wrong_multiplier_31_vs_33",
        disagreement_desc="mod32_accumulator_mismatch",
        positive_inputs_hex=("", "01", "0102030405", "fffe0080"),
        negative_witness_hex="01",
    ),
    FamilySpec(
        family_id="memory_copy",
        partition=Partition.DEVELOPMENT,
        min_len=0,
        max_len=64,
        observation_name="ret_and_out_len",
        spec_name="byte_copy_cap64_v1",
        requires_total=True,
        ref_c=_MEMCPY_REF,
        pos_c=_MEMCPY_POS,
        neg_c=_MEMCPY_NEG,
        mutation_desc="off_by_one_trailing_byte",
        disagreement_desc="trailing_byte_not_copied",
        positive_inputs_hex=("", "ab", "01020304050607", "00112233445566778899aabbccddeeff"),
        negative_witness_hex="010203",
    ),
    # Calibration partition (3 families)
    FamilySpec(
        family_id="other_validator",
        partition=Partition.CALIBRATION,
        min_len=0,
        max_len=None,
        observation_name="ret_and_out1",
        spec_name="hex_semicolon_fsm_v1",
        requires_total=True,
        ref_c=_VALIDATOR_REF,
        pos_c=_VALIDATOR_POS,
        neg_c=_VALIDATOR_NEG,
        mutation_desc="invalid_accepting_state_missing_terminator",
        disagreement_desc="missing_terminator_accepted",
        positive_inputs_hex=("", "3b", "413b", "303941463b", "4142", "473b", "413b41"),
        negative_witness_hex="4142",
    ),
    FamilySpec(
        family_id="overlapping_move",
        partition=Partition.CALIBRATION,
        min_len=0,
        max_len=32,
        observation_name="ret_and_out_plus3",
        spec_name="overlap_move_shift3_v1",
        requires_total=True,
        ref_c=_OVERLAP_REF,
        pos_c=_OVERLAP_POS,
        neg_c=_OVERLAP_NEG,
        mutation_desc="wrong_copy_direction_forward_overlap",
        disagreement_desc="clobbered_overlapping_bytes",
        positive_inputs_hex=("", "aa", "010203", "0102030405060708"),
        negative_witness_hex="01020304050607",
    ),
    FamilySpec(
        family_id="mixed_logic",
        partition=Partition.CALIBRATION,
        min_len=0,
        max_len=None,
        observation_name="ret_and_out4",
        spec_name="piecewise_table_mix_v1",
        requires_total=True,
        ref_c=_MIXED_REF,
        pos_c=_MIXED_POS,
        neg_c=_MIXED_NEG,
        mutation_desc="wrong_table_entry_7",
        disagreement_desc="piecewise_table_output_mismatch",
        positive_inputs_hex=("", "01", "8087ff", "128734f700"),
        negative_witness_hex="87",
    ),
    # Hidden evaluation partition (4 families)
    FamilySpec(
        family_id="utf8_validator",
        partition=Partition.HIDDEN_EVALUATION,
        min_len=0,
        max_len=None,
        observation_name="ret_and_out1",
        spec_name="strict_utf8_rfc3629_v1",
        requires_total=True,
        ref_c=_UTF8_REF,
        pos_c=_UTF8_POS,
        neg_c=_UTF8_NEG,
        mutation_desc="allows_overlong_e0_80",
        disagreement_desc="overlong_utf8_accepted",
        positive_inputs_hex=("", "414243", "c3a9", "e282ac", "f09f9880", "e08080", "eda080", "f4908080", "c2"),
        negative_witness_hex="e08080",
    ),
    FamilySpec(
        family_id="comparison",
        partition=Partition.HIDDEN_EVALUATION,
        min_len=0,
        max_len=None,
        observation_name="ret_and_out4",
        spec_name="unsigned_memcmp_halves_v1",
        requires_total=True,
        ref_c=_CMP_REF,
        pos_c=_CMP_POS,
        neg_c=_CMP_NEG,
        mutation_desc="signed_char_byte_comparison",
        disagreement_desc="signedness_diff_mismatch",
        positive_inputs_hex=("", "0101", "0102", "7f80", "00018080"),
        negative_witness_hex="01ff",
    ),
    FamilySpec(
        family_id="scans_reductions",
        partition=Partition.HIDDEN_EVALUATION,
        min_len=0,
        max_len=32,
        observation_name="ret_and_out_len",
        spec_name="prefix_xor_scan_v1",
        requires_total=True,
        ref_c=_SCAN_REF,
        pos_c=_SCAN_POS,
        neg_c=_SCAN_NEG,
        mutation_desc="wrong_intermediate_emit_same_final",
        disagreement_desc="intermediate_prefix_emit_mismatch",
        positive_inputs_hex=("", "5a", "010203", "ffaa5501020304"),
        negative_witness_hex="010203",
    ),
    FamilySpec(
        family_id="transpose",
        partition=Partition.HIDDEN_EVALUATION,
        min_len=16,
        max_len=64,
        observation_name="ret_and_out16",
        spec_name="transpose_4x4_bytes_v1",
        requires_total=True,
        ref_c=_TRANSPOSE_REF,
        pos_c=_TRANSPOSE_POS,
        neg_c=_TRANSPOSE_NEG,
        mutation_desc="duplicate_lane_01_drop_10",
        disagreement_desc="permuted_matrix_lane_mismatch",
        positive_inputs_hex=(
            "000102030405060708090a0b0c0d0e0f",
            "ff102030405060708090a0b0c0d0e0f0",
            "000102030405060708090a0b0c0d0e0fdeadbeef",
        ),
        negative_witness_hex="000102030405060708090a0b0c0d0e0f",
    ),
    # Distribution shift partition (2 families)
    FamilySpec(
        family_id="sorting_networks",
        partition=Partition.DISTRIBUTION_SHIFT,
        min_len=4,
        max_len=64,
        observation_name="ret_and_out4",
        spec_name="sort4_unsigned_network_v1",
        requires_total=True,
        ref_c=_SORT_REF,
        pos_c=_SORT_POS,
        neg_c=_SORT_NEG,
        mutation_desc="missing_final_comparator_1_2",
        disagreement_desc="unsorted_middle_pair",
        positive_inputs_hex=("01020304", "04030201", "03010402", "ff00807f"),
        negative_witness_hex="01030002",
    ),
    FamilySpec(
        family_id="quantized_arithmetic",
        partition=Partition.DISTRIBUTION_SHIFT,
        min_len=8,
        max_len=64,
        observation_name="ret_and_out1",
        spec_name="quant_dot4_zpa_m3_rha_i8_v1",
        requires_total=True,
        ref_c=_QUANT_REF,
        pos_c=_QUANT_POS,
        neg_c=_QUANT_NEG,
        mutation_desc="truncation_instead_of_round_half_away",
        disagreement_desc="rounding_direction_mismatch",
        positive_inputs_hex=(
            "0000000001010101",
            "0102030401010101",
            "fefe01027f7f7f7f",
            "00000000ff000000",
            "00000000fd000000",
            "808080807f7f7f7f",
            "0101010180808080",
            "04000000ff000000",
        ),
        negative_witness_hex="00000000ff000000",
    ),
)
