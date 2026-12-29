//! Role-classified loop coordinates allowing `Address` and `Progress` to coexist.
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use ir_core::ast::{BlockId, Function, Op, Operand, Term, ValueId, Width};

use super::{recurrence::RecurrenceHint, region::RecurrentRegion};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CoordinateRole {
    Address,
    Progress,
    Accumulator,
    Control,
    Payload,
    Opaque,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Coordinate {
    pub header: BlockId,
    pub value: ValueId,
    pub width: Width,
    pub roles: BTreeSet<CoordinateRole>,
    pub feeds_result: bool,
    pub feeds_memory_address: bool,
    pub feeds_branch: bool,
}

/// Forward def-use propagation inside the function to determine which roles each
/// header parameter plays. Multiple roles coexist honestly on one coordinate.
pub fn classify_coordinates(
    function: &Function,
    region: &RecurrentRegion,
    recurrences: &[RecurrenceHint],
) -> Vec<Coordinate> {
    let body_set: BTreeSet<BlockId> = region.body.iter().copied().collect();
    let header_set: BTreeSet<BlockId> = region.headers.iter().copied().collect();
    let rec_vars: BTreeSet<ValueId> = recurrences
        .iter()
        .filter(|r| header_set.contains(&r.header))
        .map(|r| r.variable)
        .collect();

    // Value -> immediate value users within the whole function (including exits).
    let mut users: BTreeMap<ValueId, Vec<ValueId>> = BTreeMap::new();
    let mut mem_addr_seeds: BTreeSet<ValueId> = BTreeSet::new();
    let mut mem_data_seeds: BTreeSet<ValueId> = BTreeSet::new();
    let mut branch_seeds: BTreeSet<ValueId> = BTreeSet::new();
    let mut result_seeds: BTreeSet<ValueId> = BTreeSet::new();
    let mut opaque_seeds: BTreeSet<ValueId> = BTreeSet::new();

    for (bi, block) in function.blocks.iter().enumerate() {
        let in_body = body_set.contains(&BlockId(bi as u32));
        for inst in &block.insts {
            let res_ids: Vec<ValueId> = inst.results.iter().map(|b| b.id).collect();
            for arg in &inst.args {
                if let Operand::Value(v) = *arg {
                    for &r in &res_ids {
                        users.entry(v).or_default().push(r);
                    }
                }
            }
            match inst.op {
                Op::ReadMem(_) => {
                    if let Some(Operand::Value(addr)) = inst.args.first() {
                        mem_addr_seeds.insert(*addr);
                    }
                }
                Op::WriteMem(_) => {
                    if let Some(Operand::Value(addr)) = inst.args.first() {
                        mem_addr_seeds.insert(*addr);
                    }
                    if let Some(Operand::Value(data)) = inst.args.get(1) {
                        mem_data_seeds.insert(*data);
                        result_seeds.insert(*data);
                    }
                }
                Op::WriteReg(..) => {
                    if let Some(Operand::Value(data)) = inst.args.first() {
                        result_seeds.insert(*data);
                    }
                }
                Op::ReadInput(..)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..)
                | Op::Havoc(_)
                | Op::Observe(_)
                | Op::Trap(_)
                | Op::Barrier(_)
                | Op::Fp(_) => {
                    for &r in &res_ids {
                        opaque_seeds.insert(r);
                    }
                    for arg in &inst.args {
                        if let Operand::Value(v) = *arg {
                            opaque_seeds.insert(v);
                        }
                    }
                }
                Op::Const(_)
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
                | Op::ReadReg(..) => {}
            }
        }
        match &block.term {
            Term::BranchIf { cond, .. } => {
                if in_body
                    && let Operand::Value(v) = *cond
                {
                    branch_seeds.insert(v);
                }
            }
            Term::Return(vals) => {
                for op in vals {
                    if let Operand::Value(v) = *op {
                        result_seeds.insert(v);
                    }
                }
            }
            Term::Call { target, context, .. } | Term::IndirectJump { target, context } => {
                for op in [target, context] {
                    if let Operand::Value(v) = *op {
                        opaque_seeds.insert(v);
                    }
                }
            }
            Term::Jump(_) | Term::TrapExit(_) => {}
        }
        // Propagate block-edge argument dependencies to target block params.
        for edge in block.term.edges() {
            let Some(target) = function.blocks.get(edge.block.0 as usize) else {
                continue;
            };
            for (arg, param) in edge.args.iter().zip(&target.params) {
                if let Operand::Value(v) = *arg {
                    // Do not tie header backedge directly back into itself unnecessarily;
                    // BFS visited set terminates cleanly either way.
                    users.entry(v).or_default().push(param.id);
                }
            }
        }
    }

    let mut coords = Vec::new();
    for &header_id in &region.headers {
        let Some(block) = function.blocks.get(header_id.0 as usize) else {
            continue;
        };
        for param in &block.params {
            let mut visited = BTreeSet::new();
            let mut queue = VecDeque::new();
            visited.insert(param.id);
            queue.push_back(param.id);
            let mut feeds_result = false;
            let mut feeds_memory_address = false;
            let mut feeds_branch = false;
            let mut feeds_mem_data = false;
            let mut feeds_opaque = false;
            while let Some(v) = queue.pop_front() {
                if result_seeds.contains(&v) {
                    feeds_result = true;
                }
                if mem_addr_seeds.contains(&v) {
                    feeds_memory_address = true;
                }
                if mem_data_seeds.contains(&v) {
                    feeds_mem_data = true;
                }
                if branch_seeds.contains(&v) {
                    feeds_branch = true;
                }
                if opaque_seeds.contains(&v) {
                    feeds_opaque = true;
                }
                if let Some(nexts) = users.get(&v) {
                    for &n in nexts {
                        if visited.insert(n) {
                            queue.push_back(n);
                        }
                    }
                }
            }
            let mut roles = BTreeSet::new();
            if feeds_memory_address {
                roles.insert(CoordinateRole::Address);
            }
            if rec_vars.contains(&param.id) {
                roles.insert(CoordinateRole::Progress);
            }
            if feeds_branch {
                roles.insert(CoordinateRole::Control);
            }
            if feeds_result {
                roles.insert(CoordinateRole::Accumulator);
            }
            if feeds_mem_data || feeds_result {
                roles.insert(CoordinateRole::Payload);
            }
            if feeds_opaque {
                roles.insert(CoordinateRole::Opaque);
            }
            if roles.is_empty() && body_set.contains(&header_id) {
                roles.insert(CoordinateRole::Payload);
            }
            coords.push(Coordinate {
                header: header_id,
                value: param.id,
                width: param.width,
                roles,
                feeds_result,
                feeds_memory_address,
                feeds_branch,
            });
        }
    }
    coords
}
