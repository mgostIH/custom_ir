use std::collections::BTreeSet;

use arch_common::Abi;
use ir_analysis::{Pc, effects::{Place, RegionBase}, stride::AddressArithmetic, value::{AbsVal, ValueAnalysis}};
use ir_core::{ast::{BlockId, Function, Op, Operand, RegId}, provenance::{Provenance, Site}};

use crate::{CallArgValue, CallSiteArg, DataRef, MAX_CALL_SITE_ARGS, MAX_DATA_REFS};

pub(in crate::whole) fn call_site_args(
    ranges: &ValueAnalysis, block: BlockId, places: &[(RegId, Place)], frame: &[(RegId, i64)],
    registers: &[RegId], abi: &Abi<'_>,
) -> Vec<CallSiteArg> {
    registers.iter().filter_map(|&reg| {
        let value = ranges.register(block, reg);
        let exact = value.and_then(exact_value).map(|v| CallArgValue::Const { v });
        let value = exact.or_else(|| {
            let place = places.iter().find(|(at, _)| *at == reg)?.1;
            if place.stride.is_some() || place.width != abi.pointer_width || !crate::valid_arithmetic(abi, place.arithmetic, place.offset) {
                return None;
            }
            let off = place.offset;
            if let RegionBase::Register(reg) = place.base && abi.is_arg_register(reg) {
                return Some(CallArgValue::Param { reg: reg.0, off, arithmetic: place.arithmetic });
            }
            if place.arithmetic != AddressArithmetic::Native { return None; }
            match place.base {
                RegionBase::Global(base) => {
                    let modulus = 1i128 << abi.pointer_width.bits();
                    let v = (i128::from(base) + i128::from(off)).rem_euclid(modulus) as u64;
                    value.is_none_or(|value| value.contains(v)).then_some(CallArgValue::Const { v })
                }
                RegionBase::Stack => Some(CallArgValue::Frame { off }),
                RegionBase::Loaded(cell) if cell.width == abi.pointer_width => Some(CallArgValue::GlobalWord { base: cell.address, off }),
                RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => None,
            }
        }).or_else(|| {
            frame.iter().find(|&&(at, _)| at == reg).map(|&(_, off)| CallArgValue::Frame { off })
        })?;
        Some(CallSiteArg { register: reg.0, value })
    }).take(MAX_CALL_SITE_ARGS).collect()
}

fn exact_value(value: AbsVal) -> Option<u64> {
    let (lo, hi) = value.unsigned()?;
    (value.width().bits() <= 64 && lo == hi).then_some(lo)
}

pub(in crate::whole) fn data_refs(
    f: &Function, source: Option<&Provenance>, ranges: &ValueAnalysis, in_data: &impl Fn(u64, Option<Pc>) -> bool,
) -> (Vec<DataRef>, bool) {
    let mut refs = BTreeSet::<DataRef>::new();
    let mut truncated = false;
    let mut keep = |addr, source: Option<Pc>| {
        if !in_data(addr, source) { return; }
        let unknown = DataRef { addr, source: None };
        if source.is_some() {
            refs.remove(&unknown);
        } else if refs.range(unknown..).next().is_some_and(|reference| reference.addr == addr) {
            return;
        }
        if refs.insert(DataRef { addr, source }) && refs.len() > MAX_DATA_REFS {
            refs.pop_last();
            truncated = true;
        }
    };
    let single_source = |site| match source.and_then(|source| source.get(&site)).map(AsRef::as_ref) {
        Some([inst]) => Some(inst.address.into()),
        _ => None,
    };
    let immediate = |arg: &Operand| match arg {
        Operand::Imm(bits) if bits.width().bits() <= 64 => Some(bits.low_u64()),
        Operand::Imm(_) | Operand::Value(_) => None,
    };
    for (n, body) in f.blocks.iter().enumerate() {
        let block = BlockId(n as u32);
        for (i, inst) in body.insts.iter().enumerate() {
            let source = single_source(Site::Inst(block, i));
            if let Op::Const(bits) = &inst.op && bits.width().bits() <= 64 {
                keep(bits.low_u64(), source);
            }
            // Effectful operations may consume a constant folded from several
            // lifted operations, not just an immediate in the canonical IR.
            let eval = matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_) | Op::WriteReg(..));
            for arg in &inst.args {
                if let Some(addr) = immediate(arg).or_else(|| {
                    if eval { ranges.operand(block, arg).and_then(exact_value) } else { None }
                }) {
                    keep(addr, source);
                }
            }
        }
        let source = single_source(Site::Term(block));
        body.term.visit_operands(|arg| {
            if let Some(addr) = immediate(arg) { keep(addr, source); }
        });
    }
    (refs.into_iter().collect(), truncated)
}
