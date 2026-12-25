use cranelift_codegen::{
    ir::{
        InstBuilder, MemFlagsData, Type, Value,
        condcodes::IntCC,
        types::{I8, I8X16, I16, I16X8, I32, I32X4, I64, I64X2},
    },
    isa::TargetIsa,
};
use cranelift_frontend::FunctionBuilder;
use ir_core::ast::{Binary, Binding, Op, Unary, Width};

const MAX_WIDE_BITS: u16 = 256;

/// Target-ISA vector capabilities used to keep `LaneMap` and `ByteSelect` sound
/// and relocation-free across `x64` (SSE2 vs SSSE3), `aarch64`, and scalar/RV64 hosts.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SimdCaps {
    /// Emit 128-bit integer vector ops (`I8X16`/`I16X8`/`I32X4`/`I64X2`) directly.
    pub vec128: bool,
    /// Emit `i8x16.swizzle` inline with no libcall and zeroing for all index bytes `>= 16`.
    pub swizzle: bool,
}

impl SimdCaps {
    pub(crate) fn for_isa(isa: &dyn TargetIsa) -> Self {
        if !cfg!(target_endian = "little") {
            return Self {
                vec128: false,
                swizzle: false,
            };
        }
        match isa.name() {
            "x64" => {
                // SSE2 is baseline on x86-64; `pshufb` (inline `swizzle` without `X86Pshufb` libcall)
                // requires SSSE3.
                let has_ssse3 = isa
                    .isa_flags()
                    .into_iter()
                    .any(|flag| flag.name == "has_ssse3" && flag.as_bool() == Some(true));
                Self {
                    vec128: true,
                    swizzle: has_ssse3,
                }
            }
            // NEON `vec_tbl` is baseline on AArch64 and zeroes all indices >= 16.
            "aarch64" => Self {
                vec128: true,
                swizzle: true,
            },
            // On RV64, Cranelift lowers `swizzle` to unmasked `vrgather` (wrong for indices 16..VLMAX),
            // and scalar-only RV64 lacks vector types; keep `LaneMap` scalar and `ByteSelect` callback.
            _ => Self {
                vec128: false,
                swizzle: false,
            },
        }
    }
}

fn limbs(width: Width) -> usize {
    usize::from(width.bits().div_ceil(64))
}

/// Whether a verified operation can be lowered directly onto zero-normalized I64 limbs
/// (including arbitrary-width `<= 256`-bit dataflow, `LaneMap`, and 128-bit `ByteSelect`).
pub(crate) fn native(op: &Op, args: &[Width], results: &[Binding], caps: SimdCaps) -> bool {
    if args.iter().any(|w| w.bits() > MAX_WIDE_BITS)
        || results.iter().any(|r| r.width.bits() > MAX_WIDE_BITS)
    {
        return false;
    }
    let all_narrow =
        args.iter().all(|w| w.bits() <= 64) && results.iter().all(|r| r.width.bits() <= 64);
    match op {
        Op::Const(value) => value.width().bits() <= MAX_WIDE_BITS,
        Op::Extract { .. }
        | Op::Concat
        | Op::ZExt(_)
        | Op::SExt(_)
        | Op::Trunc(_)
        | Op::Select => true,
        Op::Unary(Unary::Not) => true,
        Op::Unary(Unary::Neg | Unary::Clz | Unary::Ctz | Unary::Popcnt) => all_narrow,
        Op::Binary(
            Binary::And
            | Binary::Or
            | Binary::Xor
            | Binary::Eq
            | Binary::Ne
            | Binary::Shl
            | Binary::LShr
            | Binary::AShr
            | Binary::Add
            | Binary::Sub,
        ) => true,
        Op::Binary(
            Binary::Mul
            | Binary::UDiv
            | Binary::URem
            | Binary::SDiv
            | Binary::SRem
            | Binary::Rol
            | Binary::Ror
            | Binary::ULt
            | Binary::ULe
            | Binary::SLt
            | Binary::SLe,
        ) => all_narrow,
        Op::Adc | Op::Sbb => all_narrow,
        Op::LaneMap { lane, op: bop } => {
            !bop.is_comparison()
                && matches!(lane.bits(), 8 | 16 | 32 | 64)
                && args.len() == 2
                && args[0] == args[1]
                && args[0].bits().is_multiple_of(lane.bits())
                && (args[0].bits() <= 64 || matches!(args[0].bits(), 128 | 256))
        }
        Op::ByteSelect => {
            caps.swizzle
                && args.len() == 2
                && args[0].bits() == 128
                && args[1].bits() == 128
                && results.len() == 1
                && results[0].width.bits() == 128
        }
        Op::Fp(_)
        | Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_)
        | Op::Observe(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => false,
    }
}

/// Lower a verified native operation on zero-normalized I64 limb inputs,
/// appending its zero-normalized I64 limb results.
pub(crate) fn emit(
    b: &mut FunctionBuilder<'_>,
    op: &Op,
    args: &[Value],
    widths: &[Width],
    caps: SimdCaps,
    out: &mut Vec<Value>,
) {
    let bits = |i: usize| i64::from(widths[i].bits());
    let slice_arg = |i: usize| -> &[Value] {
        let start: usize = widths[..i].iter().map(|w| limbs(*w)).sum();
        let count = limbs(widths[i]);
        &args[start..start + count]
    };
    let narrow = widths.iter().all(|w| w.bits() <= 64);
    match op {
        Op::Const(value) => {
            if let Some(big) = value.as_biguint() {
                let mut digits = big.iter_u64_digits();
                for _ in 0..limbs(value.width()) {
                    out.push(b.ins().iconst(I64, digits.next().unwrap_or(0) as i64));
                }
            } else {
                out.push(b.ins().iconst(I64, value.low_u64() as i64));
            }
        }
        Op::Unary(uop) => {
            if narrow {
                out.push(unary(b, *uop, args[0], bits(0)));
            } else {
                debug_assert_eq!(*uop, Unary::Not);
                wide_not(b, slice_arg(0), widths[0].bits(), out);
            }
        }
        Op::Binary(bop) => {
            if narrow {
                out.push(binary(b, *bop, args[0], args[1], bits(0)));
            } else {
                wide_binary(b, *bop, slice_arg(0), slice_arg(1), widths[0].bits(), widths[1].bits(), out);
            }
        }
        Op::Adc | Op::Sbb => {
            out.extend(carry_arithmetic(
                b,
                matches!(op, Op::Sbb),
                args[0],
                args[1],
                args[2],
                bits(0),
            ));
        }
        Op::Select => {
            let cond = slice_arg(0)[0];
            let yes = slice_arg(1);
            let no = slice_arg(2);
            for (&y, &n) in yes.iter().zip(no) {
                out.push(b.ins().select(cond, y, n));
            }
        }
        Op::Extract { lo, width } => {
            if narrow {
                let lo = i64::from(*lo);
                let value = if lo == 0 {
                    args[0]
                } else {
                    b.ins().ushr_imm_u(args[0], lo)
                };
                let size = i64::from(width.bits());
                let res = if lo + size == bits(0) {
                    value
                } else {
                    normalize(b, value, size)
                };
                out.push(res);
            } else {
                wide_extract(b, slice_arg(0), *lo, *width, out);
            }
        }
        Op::Concat => {
            let res_w = widths[0].bits() + widths[1].bits();
            if res_w <= 64 {
                let high = b.ins().ishl_imm_u(args[0], bits(1));
                out.push(b.ins().bor(high, args[1]));
            } else {
                wide_concat(b, slice_arg(0), widths[0].bits(), slice_arg(1), widths[1].bits(), out);
            }
        }
        Op::ZExt(width) => {
            let src = slice_arg(0);
            out.extend_from_slice(src);
            let dst_limbs = limbs(*width);
            for _ in src.len()..dst_limbs {
                out.push(b.ins().iconst(I64, 0));
            }
        }
        Op::SExt(width) => {
            let dst_limbs = limbs(*width);
            if narrow && dst_limbs == 1 {
                let size = i64::from(width.bits());
                let res = if bits(0) == size {
                    args[0]
                } else {
                    let value = sign_extend(b, args[0], bits(0));
                    normalize(b, value, size)
                };
                out.push(res);
            } else {
                wide_sext(b, slice_arg(0), widths[0].bits(), width.bits(), out);
            }
        }
        Op::Trunc(width) => {
            if narrow {
                let size = i64::from(width.bits());
                let res = if bits(0) == size {
                    args[0]
                } else {
                    normalize(b, args[0], size)
                };
                out.push(res);
            } else {
                wide_extract(b, slice_arg(0), 0, *width, out);
            }
        }
        Op::LaneMap { lane, op: bop } => {
            emit_lane_map(b, *bop, *lane, (slice_arg(0), slice_arg(1)), widths[0].bits(), caps, out);
        }
        Op::ByteSelect => {
            emit_byte_select_128(b, slice_arg(0), slice_arg(1), out);
        }
        Op::Fp(_)
        | Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_)
        | Op::Observe(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => unreachable!("non-native operation passed to scalar/vector emitter"),
    }
}

fn limb_bits(total_bits: u16, limb: usize) -> i64 {
    let rem = usize::from(total_bits) - limb * 64;
    rem.min(64) as i64
}

fn mask(bits: i64) -> i64 {
    if bits >= 64 {
        -1
    } else {
        (u64::MAX >> (64 - bits)) as i64
    }
}

fn normalize(b: &mut FunctionBuilder<'_>, value: Value, bits: i64) -> Value {
    if bits == 64 {
        value
    } else {
        b.ins().band_imm_s(value, mask(bits))
    }
}

fn align_sign(b: &mut FunctionBuilder<'_>, value: Value, bits: i64) -> Value {
    if bits == 64 {
        value
    } else {
        b.ins().ishl_imm_u(value, 64 - bits)
    }
}

fn sign_extend(b: &mut FunctionBuilder<'_>, value: Value, bits: i64) -> Value {
    if bits == 64 {
        value
    } else {
        let aligned = align_sign(b, value, bits);
        b.ins().sshr_imm_u(aligned, 64 - bits)
    }
}

fn wide_not(b: &mut FunctionBuilder<'_>, src: &[Value], total_bits: u16, out: &mut Vec<Value>) {
    for (i, &word) in src.iter().enumerate() {
        let m = mask(limb_bits(total_bits, i));
        out.push(b.ins().bxor_imm_s(word, m));
    }
}

fn wide_extract(
    b: &mut FunctionBuilder<'_>,
    src: &[Value],
    lo: u16,
    width: Width,
    out: &mut Vec<Value>,
) {
    let out_limbs = limbs(width);
    let out_bits = width.bits();
    for r in 0..out_limbs {
        let bit = usize::from(lo) + r * 64;
        let idx = bit / 64;
        let sh = (bit % 64) as i64;
        let combined = if sh == 0 {
            src[idx]
        } else {
            let low = b.ins().ushr_imm_u(src[idx], sh);
            if idx + 1 < src.len() {
                let high = b.ins().ishl_imm_u(src[idx + 1], 64 - sh);
                b.ins().bor(low, high)
            } else {
                low
            }
        };
        let valid = limb_bits(out_bits, r);
        out.push(normalize(b, combined, valid));
    }
}

fn wide_concat(
    b: &mut FunctionBuilder<'_>,
    high: &[Value],
    high_bits: u16,
    low: &[Value],
    low_bits: u16,
    out: &mut Vec<Value>,
) {
    let total_bits = high_bits + low_bits;
    let out_limbs = usize::from(total_bits.div_ceil(64));
    let base = usize::from(low_bits) / 64;
    let sh = (usize::from(low_bits) % 64) as i64;
    for r in 0..out_limbs {
        let mut acc: Option<Value> = low.get(r).copied();
        if r >= base {
            let hi_idx = r - base;
            if let Some(&h) = high.get(hi_idx) {
                let part = if sh == 0 {
                    h
                } else {
                    b.ins().ishl_imm_u(h, sh)
                };
                acc = Some(match acc {
                    Some(prev) => b.ins().bor(prev, part),
                    None => part,
                });
            }
        }
        if sh != 0 && r > base {
            let prev_idx = r - base - 1;
            if let Some(&h) = high.get(prev_idx) {
                let part = b.ins().ushr_imm_u(h, 64 - sh);
                acc = Some(match acc {
                    Some(prev) => b.ins().bor(prev, part),
                    None => part,
                });
            }
        }
        let val = acc.unwrap_or_else(|| b.ins().iconst(I64, 0));
        let valid = limb_bits(total_bits, r);
        out.push(normalize(b, val, valid));
    }
}

fn wide_sext(
    b: &mut FunctionBuilder<'_>,
    src: &[Value],
    src_bits: u16,
    dst_bits: u16,
    out: &mut Vec<Value>,
) {
    let src_limbs = src.len();
    let dst_limbs = usize::from(dst_bits.div_ceil(64));
    let top_bits = limb_bits(src_bits, src_limbs - 1);
    let sext_top = sign_extend(b, src[src_limbs - 1], top_bits);
    let fill = b.ins().sshr_imm_u(sext_top, 63);
    for (i, item) in (0..dst_limbs).map(|idx| (idx, src.get(idx).copied())) {
        let raw = if i + 1 < src_limbs {
            item.expect("within src_limbs")
        } else if i + 1 == src_limbs {
            sext_top
        } else {
            fill
        };
        let valid = limb_bits(dst_bits, i);
        out.push(normalize(b, raw, valid));
    }
}

fn wide_binary(
    b: &mut FunctionBuilder<'_>,
    op: Binary,
    a: &[Value],
    rhs: &[Value],
    a_bits: u16,
    _rhs_bits: u16,
    out: &mut Vec<Value>,
) {
    use Binary::*;
    let n = a.len();
    match op {
        And => {
            for (&x, &y) in a.iter().zip(rhs) {
                out.push(b.ins().band(x, y));
            }
        }
        Or => {
            for (&x, &y) in a.iter().zip(rhs) {
                out.push(b.ins().bor(x, y));
            }
        }
        Xor => {
            for (&x, &y) in a.iter().zip(rhs) {
                out.push(b.ins().bxor(x, y));
            }
        }
        Eq | Ne => {
            let mut acc = b.ins().bxor(a[0], rhs[0]);
            for (&x, &y) in a[1..].iter().zip(&rhs[1..]) {
                let d = b.ins().bxor(x, y);
                acc = b.ins().bor(acc, d);
            }
            let cc = if op == Eq {
                IntCC::Equal
            } else {
                IntCC::NotEqual
            };
            let truth = b.ins().icmp_imm_u(cc, acc, 0);
            out.push(b.ins().uextend(I64, truth));
        }
        Add | Sub => {
            let subtract = op == Sub;
            let mut carry = b.ins().iconst(I64, 0);
            for i in 0..n {
                let x = a[i];
                let y = rhs[i];
                let (res, next_carry) = if subtract {
                    let d1 = b.ins().isub(x, y);
                    let b1 = compare(b, IntCC::UnsignedLessThan, x, y);
                    let d2 = b.ins().isub(d1, carry);
                    let b2 = compare(b, IntCC::UnsignedLessThan, d1, carry);
                    (d2, b.ins().bor(b1, b2))
                } else {
                    let s1 = b.ins().iadd(x, y);
                    let c1 = compare(b, IntCC::UnsignedLessThan, s1, x);
                    let s2 = b.ins().iadd(s1, carry);
                    let c2 = compare(b, IntCC::UnsignedLessThan, s2, s1);
                    (s2, b.ins().bor(c1, c2))
                };
                let valid = limb_bits(a_bits, i);
                out.push(normalize(b, res, valid));
                carry = next_carry;
            }
        }
        Shl | LShr | AShr => {
            wide_shift(b, op, a, rhs, a_bits, out);
        }
        Mul | UDiv | URem | SDiv | SRem | Rol | Ror | ULt | ULe | SLt | SLe => {
            unreachable!("unsupported wide binary op passed to wide emitter")
        }
    }
}

fn wide_shift(
    b: &mut FunctionBuilder<'_>,
    op: Binary,
    a: &[Value],
    count: &[Value],
    a_bits: u16,
    out: &mut Vec<Value>,
) {
    let n = a.len();
    let is_ashr = op == Binary::AShr;
    let is_shl = op == Binary::Shl;
    let zero = b.ins().iconst(I64, 0);
    let mut hi_nonzero = zero;
    for &c in &count[1..] {
        hi_nonzero = b.ins().bor(hi_nonzero, c);
    }
    let hi_bad = b.ins().icmp_imm_u(IntCC::NotEqual, hi_nonzero, 0);
    let too_big = b
        .ins()
        .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, count[0], i64::from(a_bits));
    let oversized = b.ins().bor(hi_bad, too_big);
    let c = b.ins().select(oversized, zero, count[0]);
    let word_shift = b.ins().ushr_imm_u(c, 6);
    let bit_shift = b.ins().band_imm_s(c, 63);
    let bit_zero = b.ins().icmp_imm_u(IntCC::Equal, bit_shift, 0);
    let sixty_four = b.ins().iconst(I64, 64);
    let inv_shift = b.ins().isub(sixty_four, bit_shift);
    let inv_shift_safe = b.ins().select(bit_zero, zero, inv_shift);

    // Pre-sign-extend top limb for AShr so both carry-in bits and fill limbs carry the sign.
    let mut src = Vec::with_capacity(n);
    src.extend_from_slice(a);
    let fill = if is_ashr {
        let top_bits = limb_bits(a_bits, n - 1);
        let sext_top = sign_extend(b, src[n - 1], top_bits);
        src[n - 1] = sext_top;
        b.ins().sshr_imm_u(sext_top, 63)
    } else {
        zero
    };

    for r in 0..n {
        let mut limb_val = fill;
        for w in 0..n {
            let matches_w = b
                .ins()
                .icmp_imm_u(IntCC::Equal, word_shift, w as i64);
            let shifted = if is_shl {
                if r < w {
                    zero
                } else {
                    let lo = b.ins().ishl(src[r - w], bit_shift);
                    if r > w {
                        let raw_hi = b.ins().ushr(src[r - w - 1], inv_shift_safe);
                        let hi = b.ins().select(bit_zero, zero, raw_hi);
                        b.ins().bor(lo, hi)
                    } else {
                        lo
                    }
                }
            } else {
                let idx = r + w;
                if idx >= n {
                    fill
                } else {
                    let lo = if is_ashr && idx == n - 1 {
                        b.ins().sshr(src[idx], bit_shift)
                    } else {
                        b.ins().ushr(src[idx], bit_shift)
                    };
                    let hi = if idx + 1 < n {
                        let raw_hi = b.ins().ishl(src[idx + 1], inv_shift_safe);
                        b.ins().select(bit_zero, zero, raw_hi)
                    } else if is_ashr {
                        let raw_hi = b.ins().ishl(fill, inv_shift_safe);
                        b.ins().select(bit_zero, zero, raw_hi)
                    } else {
                        zero
                    };
                    b.ins().bor(lo, hi)
                }
            };
            limb_val = b.ins().select(matches_w, shifted, limb_val);
        }
        let final_val = b.ins().select(oversized, fill, limb_val);
        let valid = limb_bits(a_bits, r);
        out.push(normalize(b, final_val, valid));
    }
}

fn emit_lane_map(
    b: &mut FunctionBuilder<'_>,
    op: Binary,
    lane: Width,
    (a, rhs): (&[Value], &[Value]),
    total_bits: u16,
    caps: SimdCaps,
    out: &mut Vec<Value>,
) {
    use Binary::*;
    let lane_bits = lane.bits();
    let vec_ty = match lane_bits {
        8 => I8X16,
        16 => I16X8,
        32 => I32X4,
        64 => I64X2,
        _ => unreachable!("unsupported lane width"),
    };
    let use_simd = caps.vec128
        && matches!(total_bits, 128 | 256)
        && (matches!(op, Add | Sub | And | Or | Xor) || (op == Mul && lane_bits != 8));
    if use_simd {
        let chunks = total_bits / 128;
        for chunk in 0..usize::from(chunks) {
            let base = chunk * 2;
            let va = pack_i128(b, a[base], a[base + 1], vec_ty);
            let vb = pack_i128(b, rhs[base], rhs[base + 1], vec_ty);
            let vr = match op {
                Add => b.ins().iadd(va, vb),
                Sub => b.ins().isub(va, vb),
                Mul => b.ins().imul(va, vb),
                And => b.ins().band(va, vb),
                Or => b.ins().bor(va, vb),
                Xor => b.ins().bxor(va, vb),
                UDiv | SDiv | URem | SRem | Shl | LShr | AShr | Rol | Ror | Eq | Ne | ULt | ULe
                | SLt | SLe => unreachable!("guarded by use_simd"),
            };
            let (lo, hi) = unpack_i128(b, vr);
            out.push(lo);
            out.push(hi);
        }
        return;
    }

    // Per-lane scalar lowering (zero callbacks; exact oversized-shift, div0, and rotate semantics).
    let lane_i64 = i64::from(lane_bits);
    let lanes_per_word = 64 / lane_bits;
    for (w_idx, (&wa, &wb)) in a.iter().zip(rhs).enumerate() {
        let word_valid = limb_bits(total_bits, w_idx) as u16;
        let count = word_valid / lane_bits;
        let mut acc = b.ins().iconst(I64, 0);
        for l in 0..count.min(lanes_per_word) {
            let sh = i64::from(l * lane_bits);
            let la = if sh == 0 { wa } else { b.ins().ushr_imm_u(wa, sh) };
            let lb = if sh == 0 { wb } else { b.ins().ushr_imm_u(wb, sh) };
            let la = normalize(b, la, lane_i64);
            let lb = normalize(b, lb, lane_i64);
            let r = binary(b, op, la, lb, lane_i64);
            let shifted = if sh == 0 { r } else { b.ins().ishl_imm_u(r, sh) };
            acc = b.ins().bor(acc, shifted);
        }
        out.push(acc);
    }
}

fn pack_i128(b: &mut FunctionBuilder<'_>, lo: Value, hi: Value, vec_ty: Type) -> Value {
    let v0 = b.ins().scalar_to_vector(I64X2, lo);
    let v1 = b.ins().insertlane(v0, hi, 1);
    if vec_ty == I64X2 {
        v1
    } else {
        b.ins()
            .bitcast(vec_ty, MemFlagsData::new().with_endianness(cranelift_codegen::ir::Endianness::Little), v1)
    }
}

fn unpack_i128(b: &mut FunctionBuilder<'_>, v: Value) -> (Value, Value) {
    let v64 = b
        .ins()
        .bitcast(I64X2, MemFlagsData::new().with_endianness(cranelift_codegen::ir::Endianness::Little), v);
    (b.ins().extractlane(v64, 0), b.ins().extractlane(v64, 1))
}

fn emit_byte_select_128(
    b: &mut FunctionBuilder<'_>,
    table: &[Value],
    indices: &[Value],
    out: &mut Vec<Value>,
) {
    let vt = pack_i128(b, table[0], table[1], I8X16);
    let vi = pack_i128(b, indices[0], indices[1], I8X16);
    // Cranelift's swizzle follows Wasm i8x16.swizzle: every index byte >= 16 (0x10..=0xff) yields 0.
    let vr = b.ins().swizzle(vt, vi);
    let (lo, hi) = unpack_i128(b, vr);
    out.push(lo);
    out.push(hi);
}

fn unary(b: &mut FunctionBuilder<'_>, op: Unary, a: Value, bits: i64) -> Value {
    match op {
        Unary::Not => b.ins().bxor_imm_s(a, mask(bits)),
        Unary::Neg => {
            let value = b.ins().ineg(a);
            normalize(b, value, bits)
        }
        Unary::Clz => {
            let count = b.ins().clz(a);
            if bits == 64 {
                count
            } else {
                b.ins().iadd_imm_s(count, bits - 64)
            }
        }
        Unary::Ctz => {
            // A sentinel just beyond the input makes ctz(0) return its IR width.
            let a = if bits == 64 {
                a
            } else {
                b.ins().bor_imm_s(a, (1u64 << bits) as i64)
            };
            b.ins().ctz(a)
        }
        Unary::Popcnt => b.ins().popcnt(a),
    }
}

fn binary(b: &mut FunctionBuilder<'_>, op: Binary, a: Value, rhs: Value, bits: i64) -> Value {
    use Binary::*;

    let value = match op {
        Add => b.ins().iadd(a, rhs),
        Sub => b.ins().isub(a, rhs),
        Mul => b.ins().imul(a, rhs),
        UDiv | URem | SDiv | SRem => return division(b, op, a, rhs, bits),
        And => return b.ins().band(a, rhs),
        Or => return b.ins().bor(a, rhs),
        Xor => return b.ins().bxor(a, rhs),
        Shl => logical_shift(b, a, rhs, bits, true),
        LShr => return logical_shift(b, a, rhs, bits, false),
        AShr => {
            if bits == 1 {
                return a;
            }
            let limit = b.ins().iconst(I64, bits - 1);
            let shift = b.ins().umin(rhs, limit);
            let a = sign_extend(b, a, bits);
            b.ins().sshr(a, shift)
        }
        Rol | Ror => return rotate(b, a, rhs, bits, op == Rol),
        Eq => return compare(b, IntCC::Equal, a, rhs),
        Ne => return compare(b, IntCC::NotEqual, a, rhs),
        ULt => return compare(b, IntCC::UnsignedLessThan, a, rhs),
        ULe => return compare(b, IntCC::UnsignedLessThanOrEqual, a, rhs),
        SLt | SLe => {
            let cc = if op == SLt {
                IntCC::SignedLessThan
            } else {
                IntCC::SignedLessThanOrEqual
            };
            // Moving the IR sign to bit 63 preserves signed order without sign extension.
            let a = align_sign(b, a, bits);
            let rhs = align_sign(b, rhs, bits);
            return compare(b, cc, a, rhs);
        }
    };
    normalize(b, value, bits)
}

fn compare(b: &mut FunctionBuilder<'_>, cc: IntCC, a: Value, rhs: Value) -> Value {
    let truth = b.ins().icmp(cc, a, rhs);
    b.ins().uextend(I64, truth)
}

fn logical_shift(
    b: &mut FunctionBuilder<'_>,
    a: Value,
    count: Value,
    bits: i64,
    left: bool,
) -> Value {
    let shifted = if left {
        b.ins().ishl(a, count)
    } else {
        b.ins().ushr(a, count)
    };
    // Counts between the IR width and 63 already give zero in the low IR bits.
    // Only counts that wrap in CLIF need an explicit guard.
    if bits <= 6 {
        shifted
    } else {
        let wraps = b
            .ins()
            .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, count, 64);
        let zero = b.ins().iconst(I64, 0);
        b.ins().select(wraps, zero, shifted)
    }
}

fn rotate(b: &mut FunctionBuilder<'_>, a: Value, count: Value, bits: i64, left: bool) -> Value {
    if bits == 1 {
        return a;
    }
    if bits == 64 {
        return if left {
            b.ins().rotl(a, count)
        } else {
            b.ins().rotr(a, count)
        };
    }
    let ty = match bits {
        8 => Some(I8),
        16 => Some(I16),
        32 => Some(I32),
        _ => None,
    };
    if let Some(ty) = ty {
        let a = b.ins().ireduce(ty, a);
        let count = b.ins().ireduce(ty, count);
        let rotated = if left {
            b.ins().rotl(a, count)
        } else {
            b.ins().rotr(a, count)
        };
        return b.ins().uextend(I64, rotated);
    }

    let shift = if bits & (bits - 1) == 0 {
        b.ins().band_imm_s(count, bits - 1)
    } else {
        b.ins().urem_imm_u(count, bits)
    };
    let width = b.ins().iconst(I64, bits);
    let other = b.ins().isub(width, shift);
    let (left_shift, right_shift) = if left { (shift, other) } else { (other, shift) };
    let high = b.ins().ishl(a, left_shift);
    let low = b.ins().ushr(a, right_shift);
    let combined = b.ins().bor(high, low);
    normalize(b, combined, bits)
}

fn division(b: &mut FunctionBuilder<'_>, op: Binary, a: Value, rhs: Value, bits: i64) -> Value {
    let signed = matches!(op, Binary::SDiv | Binary::SRem);
    let remainder = matches!(op, Binary::URem | Binary::SRem);
    let (a, rhs) = if signed {
        (sign_extend(b, a, bits), sign_extend(b, rhs, bits))
    } else {
        (a, rhs)
    };
    let zero = b.ins().icmp_imm_u(IntCC::Equal, rhs, 0);
    let invalid = if signed && !remainder && bits == 64 {
        let min = b.ins().icmp_imm_s(IntCC::Equal, a, i64::MIN);
        let minus_one = b.ins().icmp_imm_s(IntCC::Equal, rhs, -1);
        let overflow = b.ins().band(min, minus_one);
        b.ins().bor(zero, overflow)
    } else {
        zero
    };
    let one = b.ins().iconst(I64, 1);
    let rhs = b.ins().select(invalid, one, rhs);
    let result = match (signed, remainder) {
        (false, false) => b.ins().udiv(a, rhs),
        (false, true) => b.ins().urem(a, rhs),
        (true, false) => b.ins().sdiv(a, rhs),
        (true, true) => b.ins().srem(a, rhs),
    };
    let on_zero = if remainder {
        a
    } else {
        let ones = b.ins().iconst(I64, mask(bits));
        if signed {
            let negative = b.ins().icmp_imm_s(IntCC::SignedLessThan, a, 0);
            b.ins().select(negative, one, ones)
        } else {
            ones
        }
    };
    let result = b.ins().select(zero, on_zero, result);
    if signed {
        normalize(b, result, bits)
    } else {
        result
    }
}

fn carry_arithmetic(
    b: &mut FunctionBuilder<'_>,
    subtract: bool,
    a: Value,
    rhs: Value,
    input: Value,
    bits: i64,
) -> [Value; 3] {
    let (value, carry) = if bits == 64 {
        let (partial, threshold, cc) = if subtract {
            (b.ins().isub(a, rhs), rhs, IntCC::UnsignedLessThan)
        } else {
            (
                b.ins().iadd(a, rhs),
                b.ins().bnot(rhs),
                IntCC::UnsignedGreaterThan,
            )
        };
        let value = if subtract {
            b.ins().isub(partial, input)
        } else {
            b.ins().iadd(partial, input)
        };
        let strict = compare(b, cc, a, threshold);
        let equal = compare(b, IntCC::Equal, a, threshold);
        let tie = b.ins().band(equal, input);
        (value, b.ins().bor(strict, tie))
    } else if subtract {
        let diff = b.ins().isub(a, rhs);
        let value = b.ins().isub(diff, input);
        (value, b.ins().ushr_imm_u(value, 63))
    } else {
        let sum = b.ins().iadd(a, rhs);
        let value = b.ins().iadd(sum, input);
        (value, b.ins().ushr_imm_u(value, bits))
    };
    let value = normalize(b, value, bits);
    let changed = b.ins().bxor(a, value);
    let unlike = b.ins().bxor(a, rhs);
    let overflow_bits = if subtract {
        b.ins().band(changed, unlike)
    } else {
        b.ins().band_not(changed, unlike)
    };
    let overflow = if bits == 1 {
        overflow_bits
    } else {
        b.ins().ushr_imm_u(overflow_bits, bits - 1)
    };
    [value, carry, overflow]
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::{Bits, FpFormat, FpInst, FpKind, FpPolicy, ValueId};

    #[test]
    fn classifier_accepts_wide_dataflow_up_to_256_and_rejects_above() {
        let caps = SimdCaps { vec128: true, swizzle: true };
        let width256 = Width::new(256).expect("positive width");
        let width257 = Width::new(257).expect("positive width");
        let narrow = [Binding {
            id: ValueId(0),
            width: Width::B64,
        }];
        let wide256 = [Binding {
            id: ValueId(0),
            width: width256,
        }];
        let wide257 = [Binding {
            id: ValueId(0),
            width: width257,
        }];
        assert!(native(&Op::Trunc(Width::B64), &[width256], &narrow, caps));
        assert!(native(&Op::ZExt(width256), &[Width::B64], &wide256, caps));
        assert!(native(&Op::Select, &[Width::B1, width256, width256], &wide256, caps));
        assert!(native(&Op::Const(Bits::from_u64(width256, 0)), &[], &wide256, caps));
        assert!(!native(&Op::Const(Bits::from_u64(width257, 0)), &[], &wide257, caps));
        assert!(!native(&Op::Trunc(Width::B64), &[width257], &narrow, caps));
        assert!(!native(&Op::ZExt(width257), &[Width::B64], &wide257, caps));
    }

    #[test]
    fn simd_ops_are_native_and_fp_stays_callback() {
        let full = SimdCaps { vec128: true, swizzle: true };
        let sse2_only = SimdCaps { vec128: true, swizzle: false };
        let scalar_only = SimdCaps { vec128: false, swizzle: false };
        let w128 = Width::new(128).expect("128");
        let res128 = [Binding {
            id: ValueId(0),
            width: w128,
        }];
        let res64 = [Binding {
            id: ValueId(0),
            width: Width::B64,
        }];
        let pair64 = [Width::B64; 2];
        let pair128 = [w128; 2];
        assert!(native(
            &Op::LaneMap {
                lane: Width::B8,
                op: Binary::Add,
            },
            &pair64,
            &res64,
            scalar_only,
        ));
        assert!(native(
            &Op::LaneMap {
                lane: Width::B32,
                op: Binary::Add,
            },
            &pair128,
            &res128,
            full,
        ));
        assert!(!native(&Op::ByteSelect, &pair64, &res64, full));
        assert!(native(&Op::ByteSelect, &pair128, &res128, full));
        assert!(!native(&Op::ByteSelect, &pair128, &res128, sse2_only));
        assert!(!native(&Op::ByteSelect, &pair128, &res128, scalar_only));
        assert!(!native(
            &Op::LaneMap {
                lane: Width::B32,
                op: Binary::Eq,
            },
            &pair128,
            &res128,
            full,
        ));
        let fp = Op::Fp(FpInst {
            kind: FpKind::Add,
            format: FpFormat::F64,
            policy: FpPolicy::default(),
        });
        assert!(!native(&fp, &[Width::B64, Width::B64, Width::B3], &res64, full));
    }
}
