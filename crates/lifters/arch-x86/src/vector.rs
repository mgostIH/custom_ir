//! Normalized x86-64 SIMD / VEX lowering pipeline.
//!
//! Round 72 executes only `Legacy128` (`UpperWrite::Preserve`) through this
//! pipeline while modeling `Vex128`, `Vex256`, `UpperWrite::{ZeroUpper,Write256}`,
//! and `LaneScope::{Per128,WholeVector}` in the descriptor types so Round 73
//! (split physical `ymm0h..15h`, AVX/AVX2/FMA) plugs in without rewriting
//! instruction decoders or semantics tables.

use crate::build::{Builder, Val};
use iced_x86::{Instruction, OpKind};
use ir_core::ast::*;

pub(crate) const XMM_WIDTH: Width = Width::new(128).expect("positive XMM width");

/// Architectural vector encoding form.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(dead_code, reason = "Vex128/Vex256 forms are modeled for Round 73 YMM plug-in")]
pub(crate) enum VectorForm {
    Legacy128,
    Vex128,
    Vex256,
}

/// Architectural behavior for the upper 128 bits (`ymmNh`) of a destination vector.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(dead_code, reason = "ZeroUpper/Write256 are modeled for Round 73 YMM plug-in")]
pub(crate) enum UpperWrite {
    Preserve,
    ZeroUpper,
    Write256,
}

/// Lane grouping scope for shuffles, packs, interleaves, and horizontal ops.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(dead_code, reason = "Per128 vs WholeVector prevents AVX2 cross-lane bugs in Round 73")]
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

    pub(crate) const fn width(self) -> Width {
        match self.form {
            VectorForm::Legacy128 | VectorForm::Vex128 => XMM_WIDTH,
            VectorForm::Vex256 => Width::new(256).expect("positive YMM width"),
        }
    }

    /// Round 72 refuses vector VEX forms until split `ymm0h..15h` lands in Round 73.
    pub(crate) const fn admitted(self) -> bool {
        matches!(self.form, VectorForm::Legacy128) && matches!(self.upper_write, UpperWrite::Preserve)
    }
}

/// Read one architectural vector operand (register or a single memory load op).
/// Enforces 16-byte alignment on memory operands when `desc.aligned_mem` is set.
pub(crate) fn read_src(b: &mut Builder, i: &Instruction, op_idx: u32, desc: VectorDesc) -> Result<Val, String> {
    if !desc.admitted() {
        return Err("vector form not yet admitted without YMM upper-half bank".into());
    }
    let width = desc.width();
    if i.op_kind(op_idx) == OpKind::Memory {
        if desc.aligned_mem {
            b.require_aligned_xmm(i)?;
        }
        b.operand(i, op_idx, width)
    } else {
        let r = i.op_register(op_idx);
        if !r.is_xmm() || r.number() >= 16 {
            return Err("expected XMM0..XMM15 register operand".into());
        }
        b.operand(i, op_idx, width)
    }
}

/// Read a narrower memory operand (e.g. 16/32/64-bit) or full XMM register in one
/// architectural memory op without splitting into per-lane loads.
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

/// Capture both operands of a 2-operand legacy SSE instruction before any write,
/// preserving exact aliasing semantics when `op0 == op1` without double-reading.
pub(crate) fn capture_binary(b: &mut Builder, i: &Instruction, desc: VectorDesc) -> Result<(Val, Val), String> {
    if i.op0_kind() != OpKind::Register {
        return Err("capture_binary expects register destination operand 0".into());
    }
    let dst = read_src(b, i, 0, VectorDesc { aligned_mem: false, ..desc })?;
    let src = if i.op0_kind() == OpKind::Register
        && i.op1_kind() == OpKind::Register
        && i.op0_register() == i.op1_register()
    {
        dst
    } else {
        read_src(b, i, 1, desc)?
    };
    Ok((dst, src))
}

/// Write a single vector destination (register or single architectural store op).
/// This is the single commit choke point where Round 73 attaches `ZeroUpper` / `Write256`.
pub(crate) fn write_dst(b: &mut Builder, i: &Instruction, desc: VectorDesc, value: Val) -> Result<(), String> {
    if !desc.admitted() {
        return Err("vector form not yet admitted without YMM upper-half bank".into());
    }
    if i.op0_kind() == OpKind::Memory && desc.aligned_mem {
        b.require_aligned_xmm(i)?;
    }
    b.store(i, 0, value)
}

pub(crate) fn lane(b: &mut Builder, v: Val, w: Width, n: u16) -> Val {
    b.extract(v, w.bits() * n, w)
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

pub(crate) fn upper(b: &mut Builder, dst: Val, low_width: Width) -> Val {
    let upper_width = Width::new(XMM_WIDTH.bits() - low_width.bits()).expect("scalar leaves upper bits");
    b.extract(dst, low_width.bits(), upper_width)
}
