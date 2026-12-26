#![allow(
    clippy::wildcard_enum_match_arm,
    reason = "exact iced_x86::Code allowlist for packed integer and SSE3/SSSE3/SSE4.1/4.2 SIMD ops"
)]

use crate::{
    AF, CF, OF, PF, SF, ZF,
    build::{Builder, Val, lit, width_of},
    vector::{
        VectorDesc, XMM_WIDTH, capture_binary, chunk_slice, lane, lane_in_chunk, lanes,
        lift_pmaddubsw, per_128_lane, read_narrow_or_xmm, read_src, write_dst,
    },
};
use iced_x86::{Code, Instruction, OpKind};
use ir_core::ast::*;

pub(super) fn lift(b: &mut Builder, i: &Instruction) -> Result<bool, String> {
    use Code::*;
    let code = i.code();
    let (desc, result) = match code {
        Pmovmskb_r32_xmm | Pmovmskb_r64_xmm | Movmskps_r32_xmm | Movmskps_r64_xmm
        | Movmskpd_r32_xmm | Movmskpd_r64_xmm => {
            let w = match code {
                Pmovmskb_r32_xmm | Pmovmskb_r64_xmm => Width::B8,
                Movmskps_r32_xmm | Movmskps_r64_xmm => Width::B32,
                _ => Width::B64,
            };
            let src = read_src(b, i, 1, VectorDesc::legacy128(false))?;
            let mask = lanes(b, 128 / w.bits(), |b, n| {
                b.extract(src, (n + 1) * w.bits() - 1, Width::B1)
            });
            let out = b.extend(mask, width_of(i, 0)?, false);
            b.store(i, 0, out)?;
            return Ok(true);
        }
        Ptest_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let and_val = b.bin(Binary::And, dst, src);
            let not_dst = b.un(Unary::Not, dst);
            let andn_val = b.bin(Binary::And, not_dst, src);
            let zero = lit(XMM_WIDTH, 0);
            let zf = b.bin(Binary::Eq, and_val, zero);
            let cf = b.bin(Binary::Eq, andn_val, zero);
            b.write(ZF, zf);
            b.write(CF, cf);
            for flag in [AF, PF, SF, OF] {
                b.write(flag, lit(Width::B1, 0));
            }
            return Ok(true);
        }
        Pinsrb_xmm_r32m8_imm8
        | Pinsrb_xmm_r64m8_imm8
        | Pinsrw_xmm_r32m16_imm8
        | Pinsrw_xmm_r64m16_imm8
        | Pinsrd_xmm_rm32_imm8
        | Pinsrq_xmm_rm64_imm8 => {
            let (w, lane_count) = match code {
                Pinsrb_xmm_r32m8_imm8 | Pinsrb_xmm_r64m8_imm8 => (Width::B8, 16u16),
                Pinsrw_xmm_r32m16_imm8 | Pinsrw_xmm_r64m16_imm8 => (Width::B16, 8u16),
                Pinsrd_xmm_rm32_imm8 => (Width::B32, 4u16),
                _ => (Width::B64, 2u16),
            };
            let desc = VectorDesc::legacy128(false);
            let index = u16::from(i.immediate8()) & (lane_count - 1);
            let dst = read_src(b, i, 0, desc)?;
            let src_w = if i.op1_kind() == OpKind::Memory { w } else { width_of(i, 1)? };
            let src_raw = b.operand(i, 1, src_w)?;
            let src = b.extract(src_raw, 0, w);
            let mut result = src;
            if index != 0 {
                let width = Width::new(index * w.bits()).expect("lanes below index");
                let low = b.extract(dst, 0, width);
                result = b.concat(result, low);
            }
            if index != lane_count - 1 {
                let width = Width::new((lane_count - 1 - index) * w.bits()).expect("lanes above index");
                let high = b.extract(dst, (index + 1) * w.bits(), width);
                result = b.concat(high, result);
            }
            (desc, result)
        }
        Pextrb_r32m8_xmm_imm8
        | Pextrb_r64m8_xmm_imm8
        | Pextrw_r32_xmm_imm8
        | Pextrw_r64_xmm_imm8
        | Pextrw_r32m16_xmm_imm8
        | Pextrw_r64m16_xmm_imm8
        | Pextrd_rm32_xmm_imm8
        | Pextrq_rm64_xmm_imm8 => {
            let (w, lane_count) = match code {
                Pextrb_r32m8_xmm_imm8 | Pextrb_r64m8_xmm_imm8 => (Width::B8, 16u16),
                Pextrw_r32_xmm_imm8
                | Pextrw_r64_xmm_imm8
                | Pextrw_r32m16_xmm_imm8
                | Pextrw_r64m16_xmm_imm8 => (Width::B16, 8u16),
                Pextrd_rm32_xmm_imm8 => (Width::B32, 4u16),
                _ => (Width::B64, 2u16),
            };
            let src = read_src(b, i, 1, VectorDesc::legacy128(false))?;
            let value = lane(b, src, w, u16::from(i.immediate8()) & (lane_count - 1));
            let out = if i.op0_kind() == OpKind::Memory {
                value
            } else {
                b.extend(value, width_of(i, 0)?, false)
            };
            b.store(i, 0, out)?;
            return Ok(true);
        }
        Movddup_xmm_xmmm64 => {
            let desc = VectorDesc::legacy128(false);
            let src = read_narrow_or_xmm(b, i, desc.unary_src_index(), Width::B64)?;
            let lo = b.extract(src, 0, Width::B64);
            (desc, b.concat(lo, lo))
        }
        Movshdup_xmm_xmmm128 | Movsldup_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128_per_lane(true);
            let src = read_src(b, i, desc.unary_src_index(), desc)?;
            let odd = code == Movshdup_xmm_xmmm128;
            let val = per_128_lane(b, desc, |b, chunk_off| {
                let a = lane_in_chunk(b, src, chunk_off, Width::B32, u16::from(odd));
                let c = lane_in_chunk(b, src, chunk_off, Width::B32, 2 + u16::from(odd));
                let lo = b.concat(a, a);
                let hi = b.concat(c, c);
                b.concat(hi, lo)
            });
            (desc, val)
        }
        Pshufb_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128_per_lane(true);
            let (dst, ctrl) = capture_binary(b, i, desc)?;
            // Mask each control byte with 0x8f: bit 7 == 1 produces 0x80..0x8f (>= 16,
            // which `Op::ByteSelect` zeroes), bit 7 == 0 produces 0x00..0x0f.
            let mask = b.const_bits(Bits::from_le_bytes(XMM_WIDTH, &[0x8fu8; 16]));
            let val = per_128_lane(b, desc, |b, chunk_off| {
                let d_chunk = chunk_slice(b, dst, chunk_off);
                let c_chunk = chunk_slice(b, ctrl, chunk_off);
                let indices = b.bin(Binary::And, c_chunk, mask);
                b.emit(Op::ByteSelect, XMM_WIDTH, &[d_chunk, indices])
            });
            (desc, val)
        }
        Palignr_xmm_xmmm128_imm8 => {
            let desc = VectorDesc::legacy128_per_lane(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let imm = u16::from(i.immediate8());
            let val = per_128_lane(b, desc, |b, chunk_off| {
                if imm >= 32 {
                    lit(XMM_WIDTH, 0)
                } else {
                    let d_chunk = chunk_slice(b, dst, chunk_off);
                    let s_chunk = chunk_slice(b, src, chunk_off);
                    let wide = Width::new(256).expect("256-bit palignr concat");
                    let pair = b.concat(d_chunk, s_chunk);
                    let shifted = if imm == 0 {
                        pair
                    } else {
                        b.bin(Binary::LShr, pair, lit(wide, u64::from(imm) * 8))
                    };
                    b.extract(shifted, 0, XMM_WIDTH)
                }
            });
            (desc, val)
        }
        Pabsb_xmm_xmmm128 | Pabsw_xmm_xmmm128 | Pabsd_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128(true);
            let w = match code {
                Pabsb_xmm_xmmm128 => Width::B8,
                Pabsw_xmm_xmmm128 => Width::B16,
                _ => Width::B32,
            };
            let src = read_src(b, i, desc.unary_src_index(), desc)?;
            let val = lanes(b, desc.width().bits() / w.bits(), |b, n| {
                let x = lane(b, src, w, n);
                let neg = b.un(Unary::Neg, x);
                let is_neg = b.extract(x, w.bits() - 1, Width::B1);
                b.emit(Op::Select, w, &[is_neg, neg, x])
            });
            (desc, val)
        }
        Psignb_xmm_xmmm128 | Psignw_xmm_xmmm128 | Psignd_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128(true);
            let w = match code {
                Psignb_xmm_xmmm128 => Width::B8,
                Psignw_xmm_xmmm128 => Width::B16,
                _ => Width::B32,
            };
            let (dst, src) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / w.bits(), |b, n| {
                let lhs = lane(b, dst, w, n);
                let rhs = lane(b, src, w, n);
                let neg = b.un(Unary::Neg, lhs);
                let is_neg = b.extract(rhs, w.bits() - 1, Width::B1);
                let is_zero = b.bin(Binary::Eq, rhs, lit(w, 0));
                let nz = b.emit(Op::Select, w, &[is_neg, neg, lhs]);
                b.emit(Op::Select, w, &[is_zero, lit(w, 0), nz])
            });
            (desc, val)
        }
        Pmulhrsw_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 16, |b, n| {
                let lhs_raw = lane(b, dst, Width::B16, n);
                let rhs_raw = lane(b, src, Width::B16, n);
                let lhs = b.extend(lhs_raw, Width::B32, true);
                let rhs = b.extend(rhs_raw, Width::B32, true);
                let prod = b.bin(Binary::Mul, lhs, rhs);
                let shifted = b.bin(Binary::AShr, prod, lit(Width::B32, 14));
                let rounded = b.bin(Binary::Add, shifted, lit(Width::B32, 1));
                b.extract(rounded, 1, Width::B16)
            });
            (desc, val)
        }
        Phaddw_xmm_xmmm128 | Phaddd_xmm_xmmm128 | Phsubw_xmm_xmmm128 | Phsubd_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128_per_lane(true);
            let w = if matches!(code, Phaddw_xmm_xmmm128 | Phsubw_xmm_xmmm128) {
                Width::B16
            } else {
                Width::B32
            };
            let op = if matches!(code, Phaddw_xmm_xmmm128 | Phaddd_xmm_xmmm128) {
                Binary::Add
            } else {
                Binary::Sub
            };
            let (dst, src) = capture_binary(b, i, desc)?;
            let count = 128 / w.bits();
            let half = count / 2;
            let val = per_128_lane(b, desc, |b, chunk_off| {
                lanes(b, count, |b, n| {
                    let (vec, p) = if n < half { (dst, n) } else { (src, n - half) };
                    let a = lane_in_chunk(b, vec, chunk_off, w, 2 * p);
                    let c = lane_in_chunk(b, vec, chunk_off, w, 2 * p + 1);
                    b.bin(op, a, c)
                })
            });
            (desc, val)
        }
        Pmovzxbw_xmm_xmmm64
        | Pmovzxbd_xmm_xmmm32
        | Pmovzxbq_xmm_xmmm16
        | Pmovzxwd_xmm_xmmm64
        | Pmovzxwq_xmm_xmmm32
        | Pmovzxdq_xmm_xmmm64
        | Pmovsxbw_xmm_xmmm64
        | Pmovsxbd_xmm_xmmm32
        | Pmovsxbq_xmm_xmmm16
        | Pmovsxwd_xmm_xmmm64
        | Pmovsxwq_xmm_xmmm32
        | Pmovsxdq_xmm_xmmm64 => {
            let desc = VectorDesc::legacy128(false);
            let (src_w, dst_w, mem_w, signed) = match code {
                Pmovzxbw_xmm_xmmm64 => (Width::B8, Width::B16, Width::B64, false),
                Pmovzxbd_xmm_xmmm32 => (Width::B8, Width::B32, Width::B32, false),
                Pmovzxbq_xmm_xmmm16 => (Width::B8, Width::B64, Width::B16, false),
                Pmovzxwd_xmm_xmmm64 => (Width::B16, Width::B32, Width::B64, false),
                Pmovzxwq_xmm_xmmm32 => (Width::B16, Width::B64, Width::B32, false),
                Pmovzxdq_xmm_xmmm64 => (Width::B32, Width::B64, Width::B64, false),
                Pmovsxbw_xmm_xmmm64 => (Width::B8, Width::B16, Width::B64, true),
                Pmovsxbd_xmm_xmmm32 => (Width::B8, Width::B32, Width::B32, true),
                Pmovsxbq_xmm_xmmm16 => (Width::B8, Width::B64, Width::B16, true),
                Pmovsxwd_xmm_xmmm64 => (Width::B16, Width::B32, Width::B64, true),
                Pmovsxwq_xmm_xmmm32 => (Width::B16, Width::B64, Width::B32, true),
                _ => (Width::B32, Width::B64, Width::B64, true),
            };
            let src = read_narrow_or_xmm(b, i, desc.unary_src_index(), mem_w)?;
            let count = desc.width().bits() / dst_w.bits();
            let val = lanes(b, count, |b, n| {
                let elem = lane(b, src, src_w, n);
                b.extend(elem, dst_w, signed)
            });
            (desc, val)
        }
        Pblendvb_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128(true);
            let val = lift_pblendvb_desc(b, i, desc)?;
            (desc, val)
        }
        Pblendw_xmm_xmmm128_imm8 => {
            let desc = VectorDesc::legacy128_per_lane(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let imm = i.immediate8();
            let val = per_128_lane(b, desc, |b, chunk_off| {
                lanes(b, 8, |b, n| {
                    if ((imm >> n) & 1) != 0 {
                        lane_in_chunk(b, src, chunk_off, Width::B16, n)
                    } else {
                        lane_in_chunk(b, dst, chunk_off, Width::B16, n)
                    }
                })
            });
            (desc, val)
        }
        Pshufd_xmm_xmmm128_imm8
        | Pshuflw_xmm_xmmm128_imm8
        | Pshufhw_xmm_xmmm128_imm8
        | Shufps_xmm_xmmm128_imm8
        | Shufpd_xmm_xmmm128_imm8 => shuffle(b, i)?,
        Punpcklbw_xmm_xmmm128
        | Punpcklwd_xmm_xmmm128
        | Punpckldq_xmm_xmmm128
        | Punpcklqdq_xmm_xmmm128
        | Punpckhbw_xmm_xmmm128
        | Punpckhwd_xmm_xmmm128
        | Punpckhdq_xmm_xmmm128
        | Punpckhqdq_xmm_xmmm128
        | Unpcklps_xmm_xmmm128
        | Unpcklpd_xmm_xmmm128
        | Unpckhps_xmm_xmmm128
        | Unpckhpd_xmm_xmmm128 => interleave(b, i)?,
        Psrlw_xmm_xmmm128
        | Psrlw_xmm_imm8
        | Psrld_xmm_xmmm128
        | Psrld_xmm_imm8
        | Psrlq_xmm_xmmm128
        | Psrlq_xmm_imm8
        | Psllw_xmm_xmmm128
        | Psllw_xmm_imm8
        | Pslld_xmm_xmmm128
        | Pslld_xmm_imm8
        | Psllq_xmm_xmmm128
        | Psllq_xmm_imm8
        | Psraw_xmm_xmmm128
        | Psraw_xmm_imm8
        | Psrad_xmm_xmmm128
        | Psrad_xmm_imm8
        | Psrldq_xmm_imm8
        | Pslldq_xmm_imm8 => packed_shift(b, i)?,
        Pmuludq_xmm_xmmm128 | Pmuldq_xmm_xmmm128 => {
            let signed = code == Pmuldq_xmm_xmmm128;
            let desc = VectorDesc::legacy128(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 64, |b, n| {
                let lhs = lane(b, dst, Width::B32, 2 * n);
                let rhs = lane(b, src, Width::B32, 2 * n);
                let lhs = b.extend(lhs, Width::B64, signed);
                let rhs = b.extend(rhs, Width::B64, signed);
                b.bin(Binary::Mul, lhs, rhs)
            });
            (desc, val)
        }
        Pmullw_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let val = b.emit(Op::LaneMap { lane: Width::B16, op: Binary::Mul }, desc.width(), &[dst, src]);
            (desc, val)
        }
        Pmulld_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let val = b.emit(Op::LaneMap { lane: Width::B32, op: Binary::Mul }, desc.width(), &[dst, src]);
            (desc, val)
        }
        Pmulhw_xmm_xmmm128 | Pmulhuw_xmm_xmmm128 => {
            let signed = code == Pmulhw_xmm_xmmm128;
            let desc = VectorDesc::legacy128(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 16, |b, n| {
                let lhs_lane = lane(b, dst, Width::B16, n);
                let rhs_lane = lane(b, src, Width::B16, n);
                let lhs = b.extend(lhs_lane, Width::B32, signed);
                let rhs = b.extend(rhs_lane, Width::B32, signed);
                let prod = b.bin(Binary::Mul, lhs, rhs);
                b.extract(prod, 16, Width::B16)
            });
            (desc, val)
        }
        Pmaddubsw_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128_per_lane(true);
            let val = lift_pmaddubsw(b, i, desc)?;
            (desc, val)
        }
        Pclmulqdq_xmm_xmmm128_imm8 => {
            let desc = VectorDesc::legacy128(true);
            let val = pclmulqdq(b, i, desc)?;
            (desc, val)
        }
        Pmaddwd_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 32, |b, n| {
                let a0_raw = lane(b, dst, Width::B16, 2 * n);
                let b0_raw = lane(b, src, Width::B16, 2 * n);
                let a1_raw = lane(b, dst, Width::B16, 2 * n + 1);
                let b1_raw = lane(b, src, Width::B16, 2 * n + 1);
                let a0 = b.extend(a0_raw, Width::B32, true);
                let b0 = b.extend(b0_raw, Width::B32, true);
                let a1 = b.extend(a1_raw, Width::B32, true);
                let b1 = b.extend(b1_raw, Width::B32, true);
                let p0 = b.bin(Binary::Mul, a0, b0);
                let p1 = b.bin(Binary::Mul, a1, b1);
                b.bin(Binary::Add, p0, p1)
            });
            (desc, val)
        }
        Psadbw_xmm_xmmm128 => {
            let desc = VectorDesc::legacy128(true);
            let (dst, src) = capture_binary(b, i, desc)?;
            let val = lanes(b, desc.width().bits() / 64, |b, half| {
                let mut sum = lit(Width::B16, 0);
                for k in 0..8 {
                    let idx = half * 8 + k;
                    let a_raw = lane(b, dst, Width::B8, idx);
                    let c_raw = lane(b, src, Width::B8, idx);
                    let a = b.extend(a_raw, Width::B16, false);
                    let c = b.extend(c_raw, Width::B16, false);
                    let ge = b.bin(Binary::ULe, c, a);
                    let d1 = b.bin(Binary::Sub, a, c);
                    let d2 = b.bin(Binary::Sub, c, a);
                    let abs_diff = b.emit(Op::Select, Width::B16, &[ge, d1, d2]);
                    sum = b.bin(Binary::Add, sum, abs_diff);
                }
                b.extend(sum, Width::B64, false)
            });
            (desc, val)
        }
        Packuswb_xmm_xmmm128 | Packsswb_xmm_xmmm128 | Packssdw_xmm_xmmm128 | Packusdw_xmm_xmmm128 => {
            pack(b, i)?
        }
        Pcmpeqb_xmm_xmmm128
        | Pcmpeqw_xmm_xmmm128
        | Pcmpeqd_xmm_xmmm128
        | Pcmpeqq_xmm_xmmm128
        | Pcmpgtb_xmm_xmmm128
        | Pcmpgtw_xmm_xmmm128
        | Pcmpgtd_xmm_xmmm128
        | Pcmpgtq_xmm_xmmm128
        | Pminub_xmm_xmmm128
        | Pmaxub_xmm_xmmm128
        | Pminsb_xmm_xmmm128
        | Pmaxsb_xmm_xmmm128
        | Pminsw_xmm_xmmm128
        | Pmaxsw_xmm_xmmm128
        | Pminuw_xmm_xmmm128
        | Pmaxuw_xmm_xmmm128
        | Pminsd_xmm_xmmm128
        | Pmaxsd_xmm_xmmm128
        | Pminud_xmm_xmmm128
        | Pmaxud_xmm_xmmm128
        | Paddusb_xmm_xmmm128
        | Paddusw_xmm_xmmm128
        | Psubusb_xmm_xmmm128
        | Psubusw_xmm_xmmm128
        | Pavgb_xmm_xmmm128
        | Pavgw_xmm_xmmm128 => lane_arithmetic(b, i)?,
        _ => return Ok(false),
    };
    write_dst(b, i, desc, result)?;
    Ok(true)
}

fn pclmulqdq(b: &mut Builder, i: &Instruction, desc: VectorDesc) -> Result<Val, String> {
    let (dst, src) = capture_binary(b, i, desc)?;
    // Only imm8[0] (src1 qword) and imm8[4] (src2 qword) participate; all other bits are ignored.
    let imm = i.immediate8();
    let a = lane(b, dst, Width::B64, u16::from(imm & 1));
    let c = lane(b, src, Width::B64, u16::from((imm >> 4) & 1));
    let a_ext = b.extend(a, XMM_WIDTH, false);
    let zero = lit(XMM_WIDTH, 0);
    let mut acc = zero;
    for bit in 0..64u16 {
        let c_bit = b.extract(c, bit, Width::B1);
        let shifted = if bit == 0 {
            a_ext
        } else {
            b.bin(Binary::Shl, a_ext, lit(XMM_WIDTH, u64::from(bit)))
        };
        let term = b.emit(Op::Select, XMM_WIDTH, &[c_bit, shifted, zero]);
        acc = if bit == 0 { term } else { b.bin(Binary::Xor, acc, term) };
    }
    Ok(acc)
}

pub(super) fn lift_pblendvb_desc(
    b: &mut Builder,
    i: &Instruction,
    desc: VectorDesc,
) -> Result<Val, String> {
    let (dst, src) = capture_binary(b, i, desc)?;
    let mask_vec = if desc.is_vex() {
        read_src(b, i, 3, VectorDesc { aligned_mem: false, ..desc })?
    } else {
        b.read(RegId(32), XMM_WIDTH) // implicit XMM0
    };
    Ok(lanes(b, desc.width().bits() / 8, |b, n| {
        let d = lane(b, dst, Width::B8, n);
        let s = lane(b, src, Width::B8, n);
        let sel = b.extract(mask_vec, n * 8 + 7, Width::B1);
        b.emit(Op::Select, Width::B8, &[sel, s, d])
    }))
}

fn shuffle(b: &mut Builder, i: &Instruction) -> Result<(VectorDesc, Val), String> {
    use Code::*;
    let desc = VectorDesc::legacy128_per_lane(true);
    let imm = u16::from(i.immediate8());
    let val = match i.code() {
        Pshufd_xmm_xmmm128_imm8 => {
            let src = read_src(b, i, desc.unary_src_index(), desc)?;
            per_128_lane(b, desc, |b, chunk_off| {
                lanes(b, 4, |b, n| lane_in_chunk(b, src, chunk_off, Width::B32, (imm >> (2 * n)) & 3))
            })
        }
        Pshuflw_xmm_xmmm128_imm8 | Pshufhw_xmm_xmmm128_imm8 => {
            let src = read_src(b, i, desc.unary_src_index(), desc)?;
            let high = i.code() == Pshufhw_xmm_xmmm128_imm8;
            let base = if high { 4 } else { 0 };
            per_128_lane(b, desc, |b, chunk_off| {
                let shuffled = lanes(b, 4, |b, n| {
                    lane_in_chunk(b, src, chunk_off, Width::B16, base + ((imm >> (2 * n)) & 3))
                });
                let fixed = lane_in_chunk(b, src, chunk_off, Width::B64, u16::from(!high));
                if high { b.concat(shuffled, fixed) } else { b.concat(fixed, shuffled) }
            })
        }
        Shufps_xmm_xmmm128_imm8 => {
            let (dst, src) = capture_binary(b, i, desc)?;
            per_128_lane(b, desc, |b, chunk_off| {
                lanes(b, 4, |b, n| {
                    lane_in_chunk(
                        b,
                        if n < 2 { dst } else { src },
                        chunk_off,
                        Width::B32,
                        (imm >> (2 * n)) & 3,
                    )
                })
            })
        }
        Shufpd_xmm_xmmm128_imm8 => {
            let (dst, src) = capture_binary(b, i, desc)?;
            per_128_lane(b, desc, |b, chunk_off| {
                let low = lane_in_chunk(b, dst, chunk_off, Width::B64, imm & 1);
                let high = lane_in_chunk(b, src, chunk_off, Width::B64, (imm >> 1) & 1);
                b.concat(high, low)
            })
        }
        _ => unreachable!("shuffle code"),
    };
    Ok((desc, val))
}

fn interleave(b: &mut Builder, i: &Instruction) -> Result<(VectorDesc, Val), String> {
    use Code::*;
    let desc = VectorDesc::legacy128_per_lane(true);
    let (w, high) = match i.code() {
        Punpcklbw_xmm_xmmm128 => (Width::B8, false),
        Punpckhbw_xmm_xmmm128 => (Width::B8, true),
        Punpcklwd_xmm_xmmm128 => (Width::B16, false),
        Punpckhwd_xmm_xmmm128 => (Width::B16, true),
        Punpckldq_xmm_xmmm128 | Unpcklps_xmm_xmmm128 => (Width::B32, false),
        Punpckhdq_xmm_xmmm128 | Unpckhps_xmm_xmmm128 => (Width::B32, true),
        Punpcklqdq_xmm_xmmm128 | Unpcklpd_xmm_xmmm128 => (Width::B64, false),
        _ => (Width::B64, true),
    };
    let (dst, src) = capture_binary(b, i, desc)?;
    let base = if high { 64 / w.bits() } else { 0 };
    let val = per_128_lane(b, desc, |b, chunk_off| {
        lanes(b, 128 / w.bits(), |b, n| {
            lane_in_chunk(b, if n % 2 == 0 { dst } else { src }, chunk_off, w, base + n / 2)
        })
    });
    Ok((desc, val))
}

fn packed_shift(b: &mut Builder, i: &Instruction) -> Result<(VectorDesc, Val), String> {
    use Code::*;
    let code = i.code();
    let desc = VectorDesc::legacy128(true);
    let (lhs_idx, rhs_idx) = desc.binary_src_indices();
    let dst = read_src(b, i, lhs_idx, VectorDesc { aligned_mem: false, ..desc })?;
    if matches!(code, Pslldq_xmm_imm8 | Psrldq_xmm_imm8) {
        let shift_desc = VectorDesc::legacy128_per_lane(false);
        let op = if code == Pslldq_xmm_imm8 { Binary::Shl } else { Binary::LShr };
        let shift = u64::from(i.immediate8().min(16)) * 8;
        let val = per_128_lane(b, shift_desc, |b, chunk_off| {
            let chunk = chunk_slice(b, dst, chunk_off);
            b.bin(op, chunk, lit(XMM_WIDTH, shift))
        });
        return Ok((shift_desc, val));
    }
    let w = match code {
        Psllw_xmm_xmmm128 | Psllw_xmm_imm8 | Psrlw_xmm_xmmm128 | Psrlw_xmm_imm8
        | Psraw_xmm_xmmm128 | Psraw_xmm_imm8 => Width::B16,
        Pslld_xmm_xmmm128 | Pslld_xmm_imm8 | Psrld_xmm_xmmm128 | Psrld_xmm_imm8
        | Psrad_xmm_xmmm128 | Psrad_xmm_imm8 => Width::B32,
        _ => Width::B64,
    };
    let op = match code {
        Psllw_xmm_xmmm128 | Psllw_xmm_imm8 | Pslld_xmm_xmmm128 | Pslld_xmm_imm8
        | Psllq_xmm_xmmm128 | Psllq_xmm_imm8 => Binary::Shl,
        Psraw_xmm_xmmm128 | Psraw_xmm_imm8 | Psrad_xmm_xmmm128 | Psrad_xmm_imm8 => Binary::AShr,
        _ => Binary::LShr,
    };
    let count = if i.op_kind(rhs_idx) == OpKind::Immediate8 {
        lit(w, u64::from(i.immediate8()))
    } else {
        let src = if i.op_kind(lhs_idx) == OpKind::Register
            && i.op_kind(rhs_idx) == OpKind::Register
            && i.op_register(lhs_idx) == i.op_register(rhs_idx)
        {
            dst
        } else {
            read_src(b, i, rhs_idx, desc)?
        };
        let count = lane(b, src, Width::B64, 0);
        if w == Width::B64 {
            count
        } else {
            let limit = lit(Width::B64, w.bits().into());
            let small = b.bin(Binary::ULt, count, limit);
            let count = lane(b, count, w, 0);
            b.emit(Op::Select, w, &[small, count, lit(w, w.bits().into())])
        }
    };
    let val = lanes(b, desc.width().bits() / w.bits(), |b, n| {
        let elem = lane(b, dst, w, n);
        b.bin(op, elem, count)
    });
    Ok((desc, val))
}

fn pack(b: &mut Builder, i: &Instruction) -> Result<(VectorDesc, Val), String> {
    use Code::*;
    let desc = VectorDesc::legacy128_per_lane(true);
    let (src_w, dst_w) = if matches!(i.code(), Packssdw_xmm_xmmm128 | Packusdw_xmm_xmmm128) {
        (Width::B32, Width::B16)
    } else {
        (Width::B16, Width::B8)
    };
    let (dst, src) = capture_binary(b, i, desc)?;
    let unsigned = matches!(i.code(), Packuswb_xmm_xmmm128 | Packusdw_xmm_xmmm128);
    let sign_bit = 1u64 << (dst_w.bits() - 1);
    let min = if unsigned { 0 } else { sign_bit.wrapping_neg() };
    let max = if unsigned { 2 * sign_bit - 1 } else { sign_bit - 1 };
    let per_input = 128 / src_w.bits();
    let val = per_128_lane(b, desc, |b, chunk_off| {
        lanes(b, 2 * per_input, |b, n| {
            let val = lane_in_chunk(
                b,
                if n < per_input { dst } else { src },
                chunk_off,
                src_w,
                n % per_input,
            );
            let below = b.bin(Binary::SLt, val, lit(src_w, min));
            let above = b.bin(Binary::SLt, lit(src_w, max), val);
            let val = b.extract(val, 0, dst_w);
            let val = b.emit(Op::Select, dst_w, &[below, lit(dst_w, min), val]);
            b.emit(Op::Select, dst_w, &[above, lit(dst_w, max), val])
        })
    });
    Ok((desc, val))
}

fn lane_arithmetic(b: &mut Builder, i: &Instruction) -> Result<(VectorDesc, Val), String> {
    use Code::*;
    let code = i.code();
    let desc = VectorDesc::legacy128(true);
    let w = match code {
        Pcmpeqb_xmm_xmmm128
        | Pcmpgtb_xmm_xmmm128
        | Pminub_xmm_xmmm128
        | Pmaxub_xmm_xmmm128
        | Pminsb_xmm_xmmm128
        | Pmaxsb_xmm_xmmm128
        | Paddusb_xmm_xmmm128
        | Psubusb_xmm_xmmm128
        | Pavgb_xmm_xmmm128 => Width::B8,
        Pcmpeqd_xmm_xmmm128
        | Pcmpgtd_xmm_xmmm128
        | Pminsd_xmm_xmmm128
        | Pmaxsd_xmm_xmmm128
        | Pminud_xmm_xmmm128
        | Pmaxud_xmm_xmmm128 => Width::B32,
        Pcmpeqq_xmm_xmmm128 | Pcmpgtq_xmm_xmmm128 => Width::B64,
        _ => Width::B16,
    };
    let (dst, src) = capture_binary(b, i, desc)?;
    let zero = lit(w, 0);
    let ones = lit(w, u64::MAX);
    let val = lanes(b, desc.width().bits() / w.bits(), |b, n| {
        let lhs = lane(b, dst, w, n);
        let rhs = lane(b, src, w, n);
        match code {
            Pcmpeqb_xmm_xmmm128
            | Pcmpeqw_xmm_xmmm128
            | Pcmpeqd_xmm_xmmm128
            | Pcmpeqq_xmm_xmmm128
            | Pcmpgtb_xmm_xmmm128
            | Pcmpgtw_xmm_xmmm128
            | Pcmpgtd_xmm_xmmm128
            | Pcmpgtq_xmm_xmmm128 => {
                let op = if matches!(
                    code,
                    Pcmpgtb_xmm_xmmm128
                        | Pcmpgtw_xmm_xmmm128
                        | Pcmpgtd_xmm_xmmm128
                        | Pcmpgtq_xmm_xmmm128
                ) {
                    Binary::SLt
                } else {
                    Binary::Eq
                };
                let yes = b.bin(op, rhs, lhs);
                b.extend(yes, w, true)
            }
            Pminub_xmm_xmmm128
            | Pmaxub_xmm_xmmm128
            | Pminsb_xmm_xmmm128
            | Pmaxsb_xmm_xmmm128
            | Pminsw_xmm_xmmm128
            | Pmaxsw_xmm_xmmm128
            | Pminuw_xmm_xmmm128
            | Pmaxuw_xmm_xmmm128
            | Pminsd_xmm_xmmm128
            | Pmaxsd_xmm_xmmm128
            | Pminud_xmm_xmmm128
            | Pmaxud_xmm_xmmm128 => {
                let op = if matches!(
                    code,
                    Pminsb_xmm_xmmm128
                        | Pmaxsb_xmm_xmmm128
                        | Pminsw_xmm_xmmm128
                        | Pmaxsw_xmm_xmmm128
                        | Pminsd_xmm_xmmm128
                        | Pmaxsd_xmm_xmmm128
                ) {
                    Binary::SLt
                } else {
                    Binary::ULt
                };
                let less = b.bin(op, lhs, rhs);
                let (yes, no) = if matches!(
                    code,
                    Pminub_xmm_xmmm128
                        | Pminsb_xmm_xmmm128
                        | Pminsw_xmm_xmmm128
                        | Pminuw_xmm_xmmm128
                        | Pminsd_xmm_xmmm128
                        | Pminud_xmm_xmmm128
                ) {
                    (lhs, rhs)
                } else {
                    (rhs, lhs)
                };
                b.emit(Op::Select, w, &[less, yes, no])
            }
            Paddusb_xmm_xmmm128
            | Paddusw_xmm_xmmm128
            | Psubusb_xmm_xmmm128
            | Psubusw_xmm_xmmm128 => {
                let sub = matches!(code, Psubusb_xmm_xmmm128 | Psubusw_xmm_xmmm128);
                let [val, carry, _] = b.carry(sub, lhs, rhs, lit(Width::B1, 0));
                b.emit(Op::Select, w, &[carry, if sub { zero } else { ones }, val])
            }
            _ => {
                // Rounded average (a+b+1)>>1; one extra bit prevents overflow.
                let wide = Width::new(w.bits() + 1).expect("average width");
                let lhs = b.extend(lhs, wide, false);
                let rhs = b.extend(rhs, wide, false);
                let sum = b.bin(Binary::Add, lhs, rhs);
                let rounded = b.bin(Binary::Add, sum, lit(wide, 1));
                b.extract(rounded, 1, w)
            }
        }
    });
    Ok((desc, val))
}
