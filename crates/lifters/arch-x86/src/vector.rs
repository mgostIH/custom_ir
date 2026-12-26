//! Normalized x86-64 SIMD / VEX lowering pipeline.
//!
//! Models `Legacy128` (`UpperWrite::Preserve`), `Vex128` (`UpperWrite::ZeroUpper`),
//! `Vex256` (`UpperWrite::Write256`), and `LaneScope::{Per128,WholeVector}` through
//! one exact-allowlist descriptor pipeline backed by split physical `ymm0h..15h`.

use crate::build::{Builder, Val, lit};
use iced_x86::{Instruction, OpKind, Register};
use ir_core::ast::*;

pub(crate) const XMM_WIDTH: Width = Width::new(128).expect("positive XMM width");
pub(crate) const YMM_WIDTH: Width = Width::new(256).expect("positive YMM width");

/// Architectural vector encoding form.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum VectorForm {
    Legacy128,
    Vex128,
    Vex256,
}

/// Architectural behavior for the upper 128 bits (`ymmNh`) of a destination vector.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum UpperWrite {
    Preserve,
    ZeroUpper,
    Write256,
}

/// Lane grouping scope for shuffles, packs, interleaves, and horizontal ops.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum LaneScope {
    Per128,
    WholeVector,
}

/// Normalized vector instruction descriptor constructed only from an exact
/// `iced_x86::Code` allowlist (never wildcard mnemonic dispatch).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct VectorDesc {
    pub(crate) form: VectorForm,
    pub(crate) upper_write: UpperWrite,
    pub(crate) lane_scope: LaneScope,
    pub(crate) aligned_mem: bool,
}

impl VectorDesc {
    pub(crate) const fn legacy128(aligned_mem: bool) -> Self {
        Self {
            form: VectorForm::Legacy128,
            upper_write: UpperWrite::Preserve,
            lane_scope: LaneScope::WholeVector,
            aligned_mem,
        }
    }

    pub(crate) const fn legacy128_per_lane(aligned_mem: bool) -> Self {
        Self {
            form: VectorForm::Legacy128,
            upper_write: UpperWrite::Preserve,
            lane_scope: LaneScope::Per128,
            aligned_mem,
        }
    }

    pub(crate) const fn vex128(aligned_mem: bool) -> Self {
        Self {
            form: VectorForm::Vex128,
            upper_write: UpperWrite::ZeroUpper,
            lane_scope: LaneScope::WholeVector,
            aligned_mem,
        }
    }

    pub(crate) const fn vex128_per_lane(aligned_mem: bool) -> Self {
        Self {
            form: VectorForm::Vex128,
            upper_write: UpperWrite::ZeroUpper,
            lane_scope: LaneScope::Per128,
            aligned_mem,
        }
    }

    pub(crate) const fn vex256(aligned_mem: bool) -> Self {
        Self {
            form: VectorForm::Vex256,
            upper_write: UpperWrite::Write256,
            lane_scope: LaneScope::WholeVector,
            aligned_mem,
        }
    }

    pub(crate) const fn vex256_per_lane(aligned_mem: bool) -> Self {
        Self {
            form: VectorForm::Vex256,
            upper_write: UpperWrite::Write256,
            lane_scope: LaneScope::Per128,
            aligned_mem,
        }
    }

    pub(crate) const fn is_vex(self) -> bool {
        !matches!(self.form, VectorForm::Legacy128)
    }

    pub(crate) const fn width(self) -> Width {
        match self.form {
            VectorForm::Legacy128 | VectorForm::Vex128 => XMM_WIDTH,
            VectorForm::Vex256 => YMM_WIDTH,
        }
    }

    /// Admit only architecturally consistent `(VectorForm, UpperWrite)` pairs.
    pub(crate) const fn admitted(self) -> bool {
        matches!(
            (self.form, self.upper_write),
            (VectorForm::Legacy128, UpperWrite::Preserve)
                | (VectorForm::Vex128, UpperWrite::ZeroUpper)
                | (VectorForm::Vex256, UpperWrite::Write256)
        )
    }

    /// Normalized `(lhs, rhs)` operand indices for binary vector ops:
    /// legacy 2-operand SSE reads `(op0, op1)`; 3-operand VEX reads `(op1, op2)`.
    pub(crate) const fn binary_src_indices(self) -> (u32, u32) {
        match self.form {
            VectorForm::Legacy128 => (0, 1),
            VectorForm::Vex128 | VectorForm::Vex256 => (1, 2),
        }
    }

    /// Normalized source operand index for unary vector ops (`op1` in both Legacy and VEX).
    pub(crate) const fn unary_src_index(self) -> u32 {
        1
    }
}

fn check_vec_reg(r: Register, desc: VectorDesc) -> Result<(), String> {
    if r.number() >= 16 {
        return Err("expected XMM0..XMM15 or YMM0..YMM15 register operand".into());
    }
    match desc.form {
        VectorForm::Legacy128 | VectorForm::Vex128 if r.is_xmm() => Ok(()),
        VectorForm::Vex256 if r.is_ymm() => Ok(()),
        VectorForm::Legacy128 | VectorForm::Vex128 | VectorForm::Vex256 => {
            Err("vector register width does not match instruction descriptor".into())
        }
    }
}

/// Read one architectural vector operand (register or a single memory load op).
/// Enforces 16-byte alignment for 128-bit and 32-byte alignment for 256-bit
/// memory operands when `desc.aligned_mem` is set.
pub(crate) fn read_src(b: &mut Builder, i: &Instruction, op_idx: u32, desc: VectorDesc) -> Result<Val, String> {
    if !desc.admitted() {
        return Err("invalid vector form/upper-write descriptor combination".into());
    }
    let width = desc.width();
    if i.op_kind(op_idx) == OpKind::Memory {
        if desc.aligned_mem {
            b.require_aligned_vector(i, width)?;
        }
        b.operand(i, op_idx, width)
    } else {
        check_vec_reg(i.op_register(op_idx), desc)?;
        b.operand(i, op_idx, width)
    }
}

/// Read a narrower memory operand (e.g. 16/32/64/128-bit) or full XMM register
/// in one architectural memory op without splitting into per-lane loads.
pub(crate) fn read_narrow_or_xmm(b: &mut Builder, i: &Instruction, op_idx: u32, mem_width: Width) -> Result<Val, String> {
    if i.op_kind(op_idx) == OpKind::Memory {
        b.operand(i, op_idx, mem_width)
    } else {
        let r = i.op_register(op_idx);
        if !r.is_xmm() || r.number() >= 16 {
            return Err("expected XMM0..XMM15 register operand".into());
        }
        b.operand(i, op_idx, XMM_WIDTH)
    }
}

/// Capture both source operands of a binary vector instruction before any write,
/// using `desc.binary_src_indices()` (`(0, 1)` for legacy SSE, `(1, 2)` for 3-op VEX)
/// and preserving exact aliasing semantics when `lhs == rhs` without double-reading.
pub(crate) fn capture_binary(b: &mut Builder, i: &Instruction, desc: VectorDesc) -> Result<(Val, Val), String> {
    if i.op0_kind() != OpKind::Register {
        return Err("capture_binary expects register destination operand 0".into());
    }
    let (lhs_idx, rhs_idx) = desc.binary_src_indices();
    let lhs = read_src(b, i, lhs_idx, VectorDesc { aligned_mem: false, ..desc })?;
    let rhs = if i.op_kind(lhs_idx) == OpKind::Register
        && i.op_kind(rhs_idx) == OpKind::Register
        && i.op_register(lhs_idx) == i.op_register(rhs_idx)
    {
        lhs
    } else {
        read_src(b, i, rhs_idx, desc)?
    };
    Ok((lhs, rhs))
}

/// Read only the requested 128-bit halves of a YMM register operand.
/// Memory operands are always loaded in full (preserving faults/side effects)
/// before selecting the requested halves.
pub(crate) fn read_ymm_halves(
    b: &mut Builder,
    i: &Instruction,
    op_idx: u32,
    need_lo: bool,
    need_hi: bool,
) -> Result<(Option<Val>, Option<Val>), String> {
    if i.op_kind(op_idx) == OpKind::Memory {
        let full = read_src(b, i, op_idx, VectorDesc::vex256(false))?;
        let lo = need_lo.then(|| b.extract(full, 0, XMM_WIDTH));
        let hi = need_hi.then(|| b.extract(full, 128, XMM_WIDTH));
        return Ok((lo, hi));
    }
    let r = i.op_register(op_idx);
    check_vec_reg(r, VectorDesc::vex256(false))?;
    let n = r.number() as u16;
    let lo = need_lo.then(|| b.read(RegId(32 + n), XMM_WIDTH));
    let hi = need_hi.then(|| b.read(RegId(48 + n), XMM_WIDTH));
    Ok((lo, hi))
}

/// Blend two 256-bit VEX operands under an immediate mask, reading only the
/// 128-bit register halves actually selected while preserving memory loads.
pub(crate) fn lift_vex256_imm_blend(
    b: &mut Builder,
    i: &Instruction,
    w: Width,
) -> Result<(), String> {
    let imm = i.immediate8();
    let count = 256 / w.bits();
    let half_count = count / 2;
    let half_mask = ((1u16 << half_count) - 1) as u8;
    let lo_mask = imm & half_mask;
    let hi_mask = (imm >> half_count) & half_mask;
    let lhs_lo_need = lo_mask != half_mask;
    let lhs_hi_need = hi_mask != half_mask;
    let rhs_is_mem = i.op_kind(2) == OpKind::Memory;
    let rhs_lo_need = rhs_is_mem || lo_mask != 0;
    let rhs_hi_need = rhs_is_mem || hi_mask != 0;
    let same_reg = i.op_kind(1) == OpKind::Register
        && i.op_kind(2) == OpKind::Register
        && i.op_register(1) == i.op_register(2);
    let (lhs_lo, lhs_hi) = if same_reg {
        read_ymm_halves(b, i, 1, lhs_lo_need || rhs_lo_need, lhs_hi_need || rhs_hi_need)?
    } else {
        read_ymm_halves(b, i, 1, lhs_lo_need, lhs_hi_need)?
    };
    let (rhs_lo, rhs_hi) = if same_reg {
        (lhs_lo, lhs_hi)
    } else {
        read_ymm_halves(b, i, 2, rhs_lo_need, rhs_hi_need)?
    };
    let pick_half = |b: &mut Builder, lhs_h: Option<Val>, rhs_h: Option<Val>, mask: u8| {
        if mask == 0 {
            return lhs_h.expect("lhs half required");
        }
        if mask == half_mask {
            return rhs_h.expect("rhs half required");
        }
        let l = lhs_h.expect("lhs half required");
        let r = rhs_h.expect("rhs half required");
        lanes(b, half_count, |b, n| {
            if ((mask >> n) & 1) != 0 { lane(b, r, w, n) } else { lane(b, l, w, n) }
        })
    };
    let lo = pick_half(b, lhs_lo, rhs_lo, lo_mask);
    let hi = pick_half(b, lhs_hi, rhs_hi, hi_mask);
    let merged = b.concat(hi, lo);
    write_dst(b, i, VectorDesc::vex256(false), merged)
}

/// Capture all three source operands `(op0, op1, op2)` of a destructive-dest
/// FMA3 instruction before any write, reusing values on register aliases.
pub(crate) fn capture_ternary(b: &mut Builder, i: &Instruction, desc: VectorDesc) -> Result<(Val, Val, Val), String> {
    if i.op0_kind() != OpKind::Register {
        return Err("capture_ternary expects register destination operand 0".into());
    }
    let unaligned = VectorDesc { aligned_mem: false, ..desc };
    let v0 = read_src(b, i, 0, unaligned)?;
    let same_01 = i.op_kind(1) == OpKind::Register && i.op_register(1) == i.op_register(0);
    let v1 = if same_01 { v0 } else { read_src(b, i, 1, unaligned)? };
    let same_02 = i.op_kind(2) == OpKind::Register && i.op_register(2) == i.op_register(0);
    let same_12 = i.op_kind(1) == OpKind::Register
        && i.op_kind(2) == OpKind::Register
        && i.op_register(2) == i.op_register(1);
    let v2 = if same_02 {
        v0
    } else if same_12 {
        v1
    } else {
        read_src(b, i, 2, desc)?
    };
    Ok((v0, v1, v2))
}

/// Write a single vector destination (register or single architectural store op).
/// Legacy SSE writes preserve `ymmNh`; VEX.128 register writes zero `ymmNh`;
/// VEX.256 writes both `xmmN` and `ymmNh`; memory stores touch zero upper registers.
pub(crate) fn write_dst(b: &mut Builder, i: &Instruction, desc: VectorDesc, value: Val) -> Result<(), String> {
    if !desc.admitted() {
        return Err("invalid vector form/upper-write descriptor combination".into());
    }
    if value.width() != desc.width() {
        return Err("vector result width does not match instruction descriptor".into());
    }
    if i.op0_kind() == OpKind::Memory {
        if desc.aligned_mem {
            b.require_aligned_vector(i, desc.width())?;
        }
        return b.store(i, 0, value);
    }
    if i.op0_kind() != OpKind::Register {
        return Err("not a vector destination operand".into());
    }
    let r = i.op0_register();
    check_vec_reg(r, desc)?;
    let idx = r.number() as u16;
    match desc.upper_write {
        UpperWrite::Preserve => b.write(RegId(32 + idx), value),
        UpperWrite::ZeroUpper => {
            b.write(RegId(32 + idx), value);
            b.write(RegId(48 + idx), lit(XMM_WIDTH, 0));
        }
        UpperWrite::Write256 => {
            let lo = b.extract(value, 0, XMM_WIDTH);
            let hi = b.extract(value, 128, XMM_WIDTH);
            b.write(RegId(32 + idx), lo);
            b.write(RegId(48 + idx), hi);
        }
    }
    Ok(())
}

pub(crate) fn lane(b: &mut Builder, v: Val, w: Width, n: u16) -> Val {
    b.extract(v, w.bits() * n, w)
}

/// Extract lane `n` of width `w` within the 128-bit chunk starting at `chunk_bit_offset`.
pub(crate) fn lane_in_chunk(b: &mut Builder, v: Val, chunk_bit_offset: u16, w: Width, n: u16) -> Val {
    b.extract(v, chunk_bit_offset + w.bits() * n, w)
}

/// Extract the full 128-bit chunk starting at `chunk_bit_offset`.
pub(crate) fn chunk_slice(b: &mut Builder, v: Val, chunk_bit_offset: u16) -> Val {
    if v.width() == XMM_WIDTH && chunk_bit_offset == 0 {
        v
    } else {
        b.extract(v, chunk_bit_offset, XMM_WIDTH)
    }
}

pub(crate) fn lanes(b: &mut Builder, count: u16, mut each: impl FnMut(&mut Builder, u16) -> Val) -> Val {
    let mut result = each(b, count - 1);
    for n in (0..count - 1).rev() {
        let next = each(b, n);
        result = b.concat(result, next);
    }
    result
}

/// Apply `each_128` independently to every 128-bit lane of `desc` (1 lane for Legacy128/Vex128,
/// 2 independent 128-bit lanes for Vex256 in Round 73).
pub(crate) fn per_128_lane(
    b: &mut Builder,
    desc: VectorDesc,
    mut each_128: impl FnMut(&mut Builder, u16) -> Val,
) -> Val {
    debug_assert_eq!(desc.lane_scope, LaneScope::Per128);
    let chunks = desc.width().bits() / 128;
    lanes(b, chunks, |b, chunk| each_128(b, chunk * 128))
}

/// Lower `(V)PMADDUBSW` (`u8 * i8` adjacent pair sums with one final signed 16-bit
/// saturation). Pairs are lane-local within each 128-bit lane; callers select legacy
/// alignment/upper-write preservation via `desc` (`LaneScope::Per128`).
pub(crate) fn lift_pmaddubsw(
    b: &mut Builder,
    i: &Instruction,
    desc: VectorDesc,
) -> Result<Val, String> {
    let (lhs, rhs) = capture_binary(b, i, desc)?;
    let min32 = lit(Width::B32, 0xffff_8000); // -32768i32
    let max32 = lit(Width::B32, 0x7fff); // 32767i32
    let min16 = lit(Width::B16, 0x8000); // -32768i16
    let max16 = lit(Width::B16, 0x7fff); // 32767i16
    Ok(per_128_lane(b, desc, |b, chunk_off| {
        lanes(b, 8, |b, n| {
            // Products lie in [-32640, 32385] and pair sums in [-65280, 64770],
            // so signed 32-bit intermediates never overflow before saturating.
            let a0_raw = lane_in_chunk(b, lhs, chunk_off, Width::B8, 2 * n);
            let c0_raw = lane_in_chunk(b, rhs, chunk_off, Width::B8, 2 * n);
            let a1_raw = lane_in_chunk(b, lhs, chunk_off, Width::B8, 2 * n + 1);
            let c1_raw = lane_in_chunk(b, rhs, chunk_off, Width::B8, 2 * n + 1);
            let a0 = b.extend(a0_raw, Width::B32, false);
            let c0 = b.extend(c0_raw, Width::B32, true);
            let a1 = b.extend(a1_raw, Width::B32, false);
            let c1 = b.extend(c1_raw, Width::B32, true);
            let p0 = b.bin(Binary::Mul, a0, c0);
            let p1 = b.bin(Binary::Mul, a1, c1);
            let sum = b.bin(Binary::Add, p0, p1);
            let below = b.bin(Binary::SLt, sum, min32);
            let above = b.bin(Binary::SLt, max32, sum);
            let trunc = b.extract(sum, 0, Width::B16);
            let clamped_lo = b.emit(Op::Select, Width::B16, &[below, min16, trunc]);
            b.emit(Op::Select, Width::B16, &[above, max16, clamped_lo])
        })
    }))
}

pub(crate) fn upper(b: &mut Builder, dst: Val, low_width: Width) -> Val {
    let upper_width = Width::new(XMM_WIDTH.bits() - low_width.bits()).expect("scalar leaves upper bits");
    b.extract(dst, low_width.bits(), upper_width)
}
