//! Structural loop recurrence, unroll consumption-width, and peeling hints.
use std::collections::{BTreeMap, BTreeSet, HashSet};

use ir_core::ast::{Access, Binary, Bits, BlockId, Function, Op, Operand, ValueId};

use crate::{stride, value::ValueAnalysis};

use super::region::RecurrentRegion;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RecurrenceHint {
    pub header: BlockId,
    pub variable: ValueId,
    pub initial: Operand,
    pub offset: i64,
    pub step: i64,
    /// Estimated number of distinct sequential `(base, offset)` elements consumed per iteration.
    pub consumption_width: u32,
    pub peeled: bool,
}

const MAX_OFFSETS_PER_VAL: usize = 256;

#[derive(Default)]
struct OffsetState {
    sets: BTreeMap<ValueId, BTreeSet<u64>>,
    overflowed: BTreeSet<ValueId>,
}

fn mask_width(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else if bits == 0 {
        0
    } else {
        (1u64 << bits) - 1
    }
}

fn imm_mod(bits: &Bits, width: u32) -> Option<u64> {
    let w = bits.width().bits();
    if w == 0 || w > 64 {
        return None;
    }
    let raw = bits.low_u64();
    let signed = if w == 64 {
        raw as i64
    } else {
        let sign = 1u64 << (w - 1);
        ((raw ^ sign).wrapping_sub(sign)) as i64
    };
    Some((signed as u64) & mask_width(width))
}

fn value_width(function: &Function, target: ValueId) -> Option<u32> {
    for block in &function.blocks {
        for p in &block.params {
            if p.id == target {
                return Some(u32::from(p.width.bits()));
            }
        }
        for inst in &block.insts {
            for r in &inst.results {
                if r.id == target {
                    return Some(u32::from(r.width.bits()));
                }
            }
        }
    }
    None
}

fn derive_offsets(
    function: &Function,
    region: &RecurrentRegion,
    iv: ValueId,
    width: u32,
) -> OffsetState {
    let mask = mask_width(width);
    let body_set: BTreeSet<BlockId> = region.body.iter().copied().collect();
    let header_set: BTreeSet<BlockId> = region.headers.iter().copied().collect();
    let mut state = OffsetState::default();
    state.sets.insert(iv, BTreeSet::from([0]));
    loop {
        let mut added = false;
        for &bid in &region.body {
            let Some(block) = function.blocks.get(bid.0 as usize) else {
                continue;
            };
            for inst in &block.insts {
                let Some(res) = inst.results.first() else {
                    continue;
                };
                if inst.args.len() != 2 {
                    continue;
                }
                let is_sub = match inst.op {
                    Op::Binary(Binary::Add) => false,
                    Op::Binary(Binary::Sub) => true,
                    Op::Observe(_)
                    | Op::Const(_)
                    | Op::Unary(_)
                    | Op::Binary(_)
                    | Op::Adc
                    | Op::Sbb
                    | Op::Select
                    | Op::Extract { .. }
                    | Op::Concat
                    | Op::ZExt(_)
                    | Op::SExt(_)
                    | Op::Trunc(_)
                    | Op::LaneMap { .. }
                    | Op::ByteSelect
                    | Op::Fp(_)
                    | Op::ReadReg(..)
                    | Op::WriteReg(..)
                    | Op::ReadMem(_)
                    | Op::WriteMem(_)
                    | Op::ReadInput(..)
                    | Op::Havoc(_)
                    | Op::Trap(_)
                    | Op::Barrier(_)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..) => continue,
                };
                let (base, delta) = match (&inst.args[0], &inst.args[1]) {
                    (Operand::Value(v), Operand::Imm(k)) => {
                        let Some(d) = imm_mod(k, width) else { continue };
                        let eff = if is_sub {
                            0u64.wrapping_sub(d) & mask
                        } else {
                            d
                        };
                        (*v, eff)
                    }
                    (Operand::Imm(k), Operand::Value(v)) if !is_sub => {
                        let Some(d) = imm_mod(k, width) else { continue };
                        (*v, d)
                    }
                    _ => continue,
                };
                if state.overflowed.contains(&base) {
                    if state.overflowed.insert(res.id) {
                        added = true;
                    }
                    continue;
                }
                let Some(src_offs) = state.sets.get(&base).cloned() else {
                    continue;
                };
                let dst = state.sets.entry(res.id).or_default();
                for o in src_offs {
                    let next = o.wrapping_add(delta) & mask;
                    if dst.contains(&next) {
                        continue;
                    }
                    if dst.len() >= MAX_OFFSETS_PER_VAL {
                        if state.overflowed.insert(res.id) {
                            added = true;
                        }
                        break;
                    }
                    dst.insert(next);
                    added = true;
                }
            }
            // Merge all incoming intra-region block-parameter edges (order-independent).
            for edge in block.term.edges() {
                if !body_set.contains(&edge.block) || header_set.contains(&edge.block) {
                    continue;
                }
                let Some(target) = function.blocks.get(edge.block.0 as usize) else {
                    continue;
                };
                for (arg, param) in edge.args.iter().zip(&target.params) {
                    if let Operand::Value(v) = *arg {
                        if state.overflowed.contains(&v) {
                            if state.overflowed.insert(param.id) {
                                added = true;
                            }
                            continue;
                        }
                        if let Some(src_offs) = state.sets.get(&v).cloned() {
                            let dst = state.sets.entry(param.id).or_default();
                            for o in src_offs {
                                if dst.contains(&o) {
                                    continue;
                                }
                                if dst.len() >= MAX_OFFSETS_PER_VAL {
                                    if state.overflowed.insert(param.id) {
                                        added = true;
                                    }
                                    break;
                                }
                                dst.insert(o);
                                added = true;
                            }
                        }
                    }
                }
            }
        }
        if !added {
            break;
        }
    }
    state
}

/// Counts distinct `(offset)` memory accesses derived from `iv` modulo `2^width`
/// across intra-region block-parameter forwarding, independent of edge order.
fn estimate_consumption(state: &OffsetState, function: &Function, region: &RecurrentRegion) -> u32 {
    let mut read_offsets: BTreeSet<u64> = BTreeSet::new();
    let mut write_offsets: BTreeSet<u64> = BTreeSet::new();
    let mut read_overflow = false;
    let mut write_overflow = false;
    for &bid in &region.body {
        let Some(block) = function.blocks.get(bid.0 as usize) else {
            continue;
        };
        for inst in &block.insts {
            let is_write = match inst.op {
                Op::ReadMem(_) => false,
                Op::WriteMem(_) => true,
                Op::Observe(_)
                | Op::Const(_)
                | Op::Unary(_)
                | Op::Binary(_)
                | Op::Adc
                | Op::Sbb
                | Op::Select
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::LaneMap { .. }
                | Op::ByteSelect
                | Op::Fp(_)
                | Op::ReadReg(..)
                | Op::WriteReg(..)
                | Op::ReadInput(..)
                | Op::Havoc(_)
                | Op::Trap(_)
                | Op::Barrier(_)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..) => continue,
            };
            if let Some(Operand::Value(v)) = inst.args.first() {
                if state.overflowed.contains(v) {
                    if is_write {
                        write_overflow = true;
                    } else {
                        read_overflow = true;
                    }
                } else if let Some(offs) = state.sets.get(v) {
                    for &off in offs {
                        if is_write {
                            write_offsets.insert(off);
                        } else {
                            read_offsets.insert(off);
                        }
                    }
                }
            }
        }
    }
    let reads = (read_offsets.len() as u32).max(if read_overflow {
        (MAX_OFFSETS_PER_VAL + 1) as u32
    } else {
        0
    });
    let writes = (write_offsets.len() as u32).max(if write_overflow {
        (MAX_OFFSETS_PER_VAL + 1) as u32
    } else {
        0
    });
    reads.max(writes).max(1)
}

/// Detects whether an entry predecessor performs a memory access matching one
/// driven by `header_var` (including exact modular offset!) AND passes
/// `base + step (mod 2^width)` into `header_var` on ANY entry edge.
fn detect_peeled(
    function: &Function,
    region: &RecurrentRegion,
    header: BlockId,
    header_var: ValueId,
    width: u32,
    step: i64,
    state: &OffsetState,
) -> bool {
    let mask = mask_width(width);
    let step_mod = (step as u64) & mask;
    if step_mod == 0 {
        return false;
    }
    let body_set: BTreeSet<BlockId> = region.body.iter().copied().collect();
    let Some(header_block) = function.blocks.get(header.0 as usize) else {
        return false;
    };
    let Some(param_idx) = header_block.params.iter().position(|p| p.id == header_var) else {
        return false;
    };
    // Match `(is_write, access, exact_modular_offset)` driven by `header_var`.
    let mut iv_shapes: HashSet<(bool, Access, u64)> = HashSet::new();
    for &bid in &region.body {
        let Some(block) = function.blocks.get(bid.0 as usize) else {
            continue;
        };
        for inst in &block.insts {
            let shape = match inst.op {
                Op::ReadMem(a) => Some((false, a)),
                Op::WriteMem(a) => Some((true, a)),
                Op::Observe(_)
                | Op::Const(_)
                | Op::Unary(_)
                | Op::Binary(_)
                | Op::Adc
                | Op::Sbb
                | Op::Select
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::LaneMap { .. }
                | Op::ByteSelect
                | Op::Fp(_)
                | Op::ReadReg(..)
                | Op::WriteReg(..)
                | Op::ReadInput(..)
                | Op::Havoc(_)
                | Op::Trap(_)
                | Op::Barrier(_)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..) => None,
            };
            if let Some((is_write, access)) = shape
                && let Some(Operand::Value(addr)) = inst.args.first()
            {
                // Conservatively decline peeling if any loop access on `header_var`
                // overflowed the offset cap so the decision never depends on cap order.
                if state.overflowed.contains(addr) {
                    return false;
                }
                if let Some(offs) = state.sets.get(addr) {
                    for &off in offs {
                        iv_shapes.insert((is_write, access, off));
                    }
                }
            }
        }
    }
    if iv_shapes.is_empty() {
        return false;
    }
    for (bi, block) in function.blocks.iter().enumerate() {
        let pred = BlockId(bi as u32);
        if body_set.contains(&pred) {
            continue;
        }
        // Build local modular `(base, offset)` map for values defined in `block`.
        let mut local: BTreeMap<ValueId, (ValueId, u64)> = BTreeMap::new();
        for inst in &block.insts {
            let Some(res) = inst.results.first() else {
                continue;
            };
            if inst.args.len() != 2 {
                continue;
            }
            let delta = match (&inst.op, &inst.args[0], &inst.args[1]) {
                (Op::Binary(Binary::Add), Operand::Value(b), Operand::Imm(k))
                | (Op::Binary(Binary::Add), Operand::Imm(k), Operand::Value(b)) => {
                    imm_mod(k, width).map(|d| (*b, d))
                }
                (Op::Binary(Binary::Sub), Operand::Value(b), Operand::Imm(k)) => {
                    imm_mod(k, width).map(|d| (*b, 0u64.wrapping_sub(d) & mask))
                }
                _ => None,
            };
            if let Some((b, d)) = delta {
                let (root, base_off) = local.get(&b).copied().unwrap_or((b, 0));
                local.insert(res.id, (root, base_off.wrapping_add(d) & mask));
            }
        }
        for edge in block.term.edges().filter(|e| e.block == header) {
            let Some(Operand::Value(passed)) = edge.args.get(param_idx) else {
                continue;
            };
            let (root, passed_off) = local.get(passed).copied().unwrap_or((*passed, 0));
            let iter0_off = passed_off.wrapping_sub(step_mod) & mask;
            for inst in &block.insts {
                let shape = match inst.op {
                    Op::ReadMem(a) => Some((false, a)),
                    Op::WriteMem(a) => Some((true, a)),
                    Op::Observe(_)
                    | Op::Const(_)
                    | Op::Unary(_)
                    | Op::Binary(_)
                    | Op::Adc
                    | Op::Sbb
                    | Op::Select
                    | Op::Extract { .. }
                    | Op::Concat
                    | Op::ZExt(_)
                    | Op::SExt(_)
                    | Op::Trunc(_)
                    | Op::LaneMap { .. }
                    | Op::ByteSelect
                    | Op::Fp(_)
                    | Op::ReadReg(..)
                    | Op::WriteReg(..)
                    | Op::ReadInput(..)
                    | Op::Havoc(_)
                    | Op::Trap(_)
                    | Op::Barrier(_)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..) => None,
                };
                if let Some((is_write, access)) = shape
                    && let Some(Operand::Value(addr)) = inst.args.first()
                {
                    let (addr_root, addr_off) = local.get(addr).copied().unwrap_or((*addr, 0));
                    if addr_root == root {
                        let rel_off = addr_off.wrapping_sub(iter0_off) & mask;
                        if iv_shapes.contains(&(is_write, access, rel_off)) {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

/// Recovers recurrence hints for `region` reusing `stride::inductions`.
pub fn recover_recurrences(
    function: &Function,
    region: &RecurrentRegion,
    values: Option<&ValueAnalysis>,
) -> Vec<RecurrenceHint> {
    let Some(vals) = values else {
        return Vec::new();
    };
    let Ok(ivs) = stride::inductions_structural(function, vals) else {
        return Vec::new();
    };
    let header_set: BTreeSet<BlockId> = region.headers.iter().copied().collect();
    let mut by_var: BTreeMap<(BlockId, ValueId), RecurrenceHint> = BTreeMap::new();
    for iv in ivs {
        if !header_set.contains(&iv.header) {
            continue;
        }
        let width = value_width(function, iv.variable).unwrap_or(64);
        let state = derive_offsets(function, region, iv.variable, width);
        let consumption_width = estimate_consumption(&state, function, region);
        let peeled = detect_peeled(function, region, iv.header, iv.variable, width, iv.step, &state);
        by_var.insert(
            (iv.header, iv.variable),
            RecurrenceHint {
                header: iv.header,
                variable: iv.variable,
                initial: iv.initial,
                offset: iv.offset,
                step: iv.step,
                consumption_width,
                peeled,
            },
        );
    }
    by_var.into_values().collect()
}
