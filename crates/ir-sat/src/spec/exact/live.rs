//! Backwards may-read-before-write register demand on the original CFG at
//! invocation granularity. SSA operands (including addresses, flags, target
//! expressions and delay slots) are charged at their `ReadReg` definitions.
//! Values already captured in SSA survive a call unchanged.
//!
//! Because backward may-read-before-write is distributive over set union, each
//! callee has an exact context-independent `(gen, exit_pass, fault_pass)`
//! summary keyed only by `Address`:
//!   `T_f(after) = gen_f ∪ (after ∩ (exit_pass_f ∪ fault_pass_f))`
//! Separating normal-return pass-through (`exit_pass`) from fault-exit
//! pass-through (`fault_pass`) keeps continuation kills sound across nested
//! calls while staying linear in `|funcs| × |blocks|` on diamond DAGs and DAGs
//! containing guard-excluded unbound leaves.
use super::*;
use ast::Width;
use crate::spec::CutValue;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Live = BTreeSet<RegId>;

#[derive(Clone, Debug)]
struct CalleeSummary {
    /// Registers demanded by the callee with empty inherited post-return demand.
    reads: Live,
    /// Registers from `all` that survive from entry to a normal return without
    /// being full-width killed first.
    exit_pass: Live,
    /// Registers from `all` that survive from entry to a fault/unmodeled exit
    /// without being full-width killed first (bypassing caller continuation).
    fault_pass: Live,
}

struct BlockTransfer {
    /// Registers demanded internally before any preceding full-width kill.
    gen_reads: Live,
    /// Inherited registers demanded on normal return before any full-width kill.
    exit_pass_reads: Live,
    /// Inherited registers demanded on fault/unmodeled exit before any full-width kill.
    fault_pass_reads: Live,
    /// Full-width architectural writes guaranteed along this block's linear
    /// body. Partial-width writes are never placed here.
    kill: Live,
    /// For `Term::Call`, the continuation block index.
    call_continuation: Option<usize>,
}

fn is_full_width_write(widths: Option<&BTreeMap<RegId, Width>>, reg: RegId, width: Width) -> bool {
    widths.is_none_or(|m| m.get(&reg) == Some(&width))
}

fn collect_all(c: &Contract, plan: &crate::receipt::CallPlan, inherited: Option<&Live>) -> Live {
    let mut all: Live = plan.observed_registers().iter().copied().collect();
    if let Some(after) = inherited {
        all.extend(after.iter().copied());
    }
    all.extend(plan.all_guard_registers());
    for cut in &c.loops {
        let args = cut
            .invariant
            .args
            .iter()
            .chain(cut.extra.iter().flat_map(|p| &p.args))
            .chain(cut.variant.iter().flat_map(|m| &m.args))
            .chain(cut.split.iter().map(|s| &s.value));
        for arg in args {
            if let CutValue::Register(r) = arg {
                all.insert(*r);
            }
        }
    }
    for p in plan.bodies.programs().values() {
        if let Some(m) = p.machine_body() {
            all.insert(m.sp);
        }
        if let Some(arch_common::call::ReturnStorage::Link { reg }) = p.boundary().map(|b| b.storage()) {
            all.insert(reg);
        }
        for i in p.original().function().blocks.iter().flat_map(|b| &b.insts) {
            if let Op::ReadReg(r, _) | Op::WriteReg(r, _) = i.op {
                all.insert(r);
            }
        }
    }
    all
}

/// Analyze one function into `(gen_in, exit_pass_in, fault_pass_in, hit_cycle)`
/// independent of any caller's specific post-return live set.
///
/// Soundness invariants:
/// - Only full-width `WriteReg`s guaranteed on the path remove a register.
/// - Partial-width writes are treated conservatively (never kill).
/// - `Term::TrapExit(_)` (`exact.rs:1633`) and `Op::Trap(_)` (`exact.rs:1471-1479`)
///   discard the path in `spec::exact` without reading registers (and elimination
///   is disabled when `self.open`). Prior guards/reads/writes remain charged.
/// - Unresolved indirect jumps, missing `plan.site` bindings, cyclic call chains,
///   and unmodeled observations fall back conservatively to `(all, all, all)`.
/// - Missing `plan.site` bindings are context-independent and do NOT mark a
///   cycle, so DAG ancestors remain memoized.
#[allow(clippy::too_many_arguments)]
fn analyze(
    c: &Contract,
    plan: &crate::receipt::CallPlan,
    at: Address,
    is_root: bool,
    has_inherited: bool,
    all: &Live,
    visiting: &mut BTreeSet<Address>,
    cache: &mut BTreeMap<Address, CalleeSummary>,
) -> (Vec<Live>, Vec<Live>, Vec<Live>, bool) {
    let program = &plan.bodies.programs()[&at];
    let f = program.original().function();
    let mut gen_roots = if is_root {
        plan.observed_registers().iter().copied().collect()
    } else {
        Live::new()
    };
    if let Some(m) = program.machine_body() {
        gen_roots.insert(m.sp);
    }
    if let Some(arch_common::call::ReturnStorage::Link { reg }) = program.boundary().map(|b| b.storage()) {
        gen_roots.insert(reg);
    }
    let pass_roots = if has_inherited { all.clone() } else { Live::new() };
    let n = f.blocks.len();
    let mut preds = vec![Vec::new(); n];
    let mut transfers = Vec::with_capacity(n);
    for (index, b) in f.blocks.iter().enumerate() {
        let id = BlockId(index as u32);
        for edge in b.term.edges() {
            preds[edge.block.0 as usize].push(index);
        }
        let mut gen_reads = Live::new();
        let mut exit_pass_reads = Live::new();
        let mut fault_pass_reads = Live::new();
        let mut kill = Live::new();
        let mut call_continuation = None;
        match &b.term {
            ast::Term::Return(_) => {
                gen_reads.extend(&gen_roots);
                exit_pass_reads.extend(&pass_roots);
            }
            ast::Term::IndirectJump { .. }
                if crate::receipt::return_operand(program, id).is_some()
                    || (is_root && matches!(c.binary_exit, BinaryExit::Indirect(_))) =>
            {
                gen_reads.extend(&gen_roots);
                exit_pass_reads.extend(&pass_roots);
            }
            // `exact.rs:1633` discards `TrapExit(_)` paths without reading registers.
            ast::Term::TrapExit(_) => (),
            // Unresolved indirect transfers retain full-demand fallback.
            ast::Term::IndirectJump { .. } => {
                gen_reads.extend(all);
                exit_pass_reads.extend(&pass_roots);
                fault_pass_reads.extend(&pass_roots);
            }
            ast::Term::Call { continuation, .. } => {
                call_continuation = Some(continuation.block.0 as usize);
            }
            ast::Term::Jump(_) | ast::Term::BranchIf { .. } => (),
        }
        for i in b.insts.iter().rev() {
            match i.op {
                Op::ReadReg(r, _) => {
                    gen_reads.insert(r);
                }
                // The lifters express a partial register update as an explicit
                // read/merge/full write. Never kill a wider architectural cell.
                Op::WriteReg(r, w)
                    if is_full_width_write(program.machine_body().map(|m| &m.registers), r, w) =>
                {
                    gen_reads.remove(&r);
                    exit_pass_reads.remove(&r);
                    fault_pass_reads.remove(&r);
                    kill.insert(r);
                }
                Op::ReadMem(_) | Op::WriteMem(_) | Op::Fp(_) => {
                    // The fault successor leaves before any following write.
                    gen_reads.extend(&gen_roots);
                    fault_pass_reads.extend(&pass_roots);
                }
                Op::ReadInput(0, Width::B16)
                    if c.symbolic_undefined_flags && c.binary_bus == Bus::Flat => {}
                // `exact.rs:1471-1479` cuts and discards `Op::Trap(_)` paths without
                // reading registers (and elimination is disabled when `self.open`).
                // Any branch guards and prior reads/writes remain charged.
                Op::Trap(_) => (),
                Op::ReadInput(..)
                | Op::Havoc(_)
                | Op::Observe(_)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..)
                | Op::Barrier(_) => {
                    gen_reads.extend(all);
                    exit_pass_reads.extend(&pass_roots);
                    fault_pass_reads.extend(&pass_roots);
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
                | Op::WriteReg(..) => (),
            }
        }
        transfers.push(BlockTransfer {
            gen_reads,
            exit_pass_reads,
            fault_pass_reads,
            kill,
            call_continuation,
        });
    }
    if is_root {
        for cut in &c.loops {
            let args = cut
                .invariant
                .args
                .iter()
                .chain(cut.extra.iter().flat_map(|p| &p.args))
                .chain(cut.variant.iter().flat_map(|m| &m.args))
                .chain(cut.split.iter().map(|s| &s.value));
            for arg in args {
                if let CutValue::Register(r) = arg {
                    transfers[cut.header].gen_reads.insert(*r);
                }
            }
        }
    }
    // Precompute site summaries once per call block (O(1) per callee via cache).
    let mut call_summaries: Vec<Option<(Live, CalleeSummary)>> = vec![None; n];
    let mut hit_cycle = false;
    for (i, t) in transfers.iter().enumerate() {
        if t.call_continuation.is_some() {
            let id = BlockId(i as u32);
            let info = summarize_call_site(c, plan, at, id, all, visiting, cache, &mut hit_cycle);
            call_summaries[i] = Some(info);
        }
    }
    let mut gen_in = vec![Live::new(); n];
    let mut exit_pass_in = vec![Live::new(); n];
    let mut fault_pass_in = vec![Live::new(); n];
    let mut work: VecDeque<_> = (0..n).rev().collect();
    let mut queued = vec![true; n];
    while let Some(i) = work.pop_front() {
        queued[i] = false;
        let t = &transfers[i];
        let (gen_out, exit_out, fault_out) = if let Some(cont) = t.call_continuation {
            let (site_gen, summary) = call_summaries[i].as_ref().expect("precomputed call summary");
            let mut g = site_gen.clone();
            g.extend(&summary.reads);
            g.extend(gen_in[cont].iter().copied().filter(|r| summary.exit_pass.contains(r)));
            if is_root {
                g.extend(gen_roots.iter().copied().filter(|r| summary.fault_pass.contains(r)));
            }
            let ep: Live = exit_pass_in[cont]
                .iter()
                .copied()
                .filter(|r| summary.exit_pass.contains(r))
                .collect();
            let mut fp = summary.fault_pass.clone();
            fp.extend(fault_pass_in[cont].iter().copied().filter(|r| summary.exit_pass.contains(r)));
            (g, ep, fp)
        } else {
            let mut g = Live::new();
            let mut ep = Live::new();
            let mut fp = Live::new();
            for edge in f.blocks[i].term.edges() {
                let succ = edge.block.0 as usize;
                g.extend(&gen_in[succ]);
                ep.extend(&exit_pass_in[succ]);
                fp.extend(&fault_pass_in[succ]);
            }
            (g, ep, fp)
        };
        let mut next_gen = t.gen_reads.clone();
        next_gen.extend(gen_out.difference(&t.kill));
        let mut next_ep = t.exit_pass_reads.clone();
        next_ep.extend(exit_out.difference(&t.kill));
        let mut next_fp = t.fault_pass_reads.clone();
        next_fp.extend(fault_out.difference(&t.kill));
        let old_gen = gen_in[i].len();
        let old_ep = exit_pass_in[i].len();
        let old_fp = fault_pass_in[i].len();
        gen_in[i].append(&mut next_gen);
        exit_pass_in[i].append(&mut next_ep);
        fault_pass_in[i].append(&mut next_fp);
        if gen_in[i].len() != old_gen || exit_pass_in[i].len() != old_ep || fault_pass_in[i].len() != old_fp {
            for &pred in &preds[i] {
                if !std::mem::replace(&mut queued[pred], true) {
                    work.push_back(pred);
                }
            }
        }
    }
    (gen_in, exit_pass_in, fault_pass_in, hit_cycle)
}

#[allow(clippy::too_many_arguments)]
fn summarize_call_site(
    c: &Contract,
    plan: &crate::receipt::CallPlan,
    owner: Address,
    site: BlockId,
    all: &Live,
    visiting: &mut BTreeSet<Address>,
    cache: &mut BTreeMap<Address, CalleeSummary>,
    hit_cycle: &mut bool,
) -> (Live, CalleeSummary) {
    let Some(binding) = plan.site(owner, site) else {
        // Missing bindings are context-independent fallback: return (all, all, all)
        // without marking a cycle so DAG ancestors remain memoized.
        return (
            Live::new(),
            CalleeSummary {
                reads: all.clone(),
                exit_pass: all.clone(),
                fault_pass: all.clone(),
            },
        );
    };
    let callee = binding.program.entry();
    let mut site_gen = Live::new();
    // Always retain receipt guard inputs, callee stack pointer, and link
    // register even if the original callee body overwrites them later.
    site_gen.extend(plan.guard_registers(owner, site));
    if let Some(m) = binding.program.machine_body() {
        site_gen.insert(m.sp);
    }
    if let Some(arch_common::call::ReturnStorage::Link { reg }) = binding.program.boundary().map(|b| b.storage()) {
        site_gen.insert(reg);
    }
    if !visiting.insert(callee) {
        *hit_cycle = true;
        return (
            site_gen,
            CalleeSummary {
                reads: all.clone(),
                exit_pass: all.clone(),
                fault_pass: all.clone(),
            },
        );
    }
    let summary = if let Some(cached) = cache.get(&callee) {
        cached.clone()
    } else {
        let (gen_blocks, exit_blocks, fault_blocks, sub_cyclic) =
            analyze(c, plan, callee, false, true, all, visiting, cache);
        let computed = CalleeSummary {
            reads: gen_blocks.into_iter().next().unwrap_or_default(),
            exit_pass: exit_blocks.into_iter().next().unwrap_or_default(),
            fault_pass: fault_blocks.into_iter().next().unwrap_or_default(),
        };
        if sub_cyclic {
            *hit_cycle = true;
        } else {
            cache.insert(callee, computed.clone());
        }
        computed
    };
    visiting.remove(&callee);
    (site_gen, summary)
}

pub(super) fn continuation(
    c: &Contract,
    plan: &crate::receipt::CallPlan,
    at: Address,
    inherited: Option<&Live>,
) -> Vec<Live> {
    let all = collect_all(c, plan, inherited);
    let mut visiting = BTreeSet::from([at]);
    let mut cache = BTreeMap::new();
    let is_root = inherited.is_none();
    let (mut gen_blocks, exit_blocks, fault_blocks, _) =
        analyze(c, plan, at, is_root, inherited.is_some(), &all, &mut visiting, &mut cache);
    if let Some(after) = inherited {
        for ((g, ep), fp) in gen_blocks.iter_mut().zip(exit_blocks.iter()).zip(fault_blocks.iter()) {
            g.extend(after.iter().copied().filter(|r| ep.contains(r) || fp.contains(r)));
        }
    }
    gen_blocks
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partial_width_write_never_kills_wider_architectural_register() {
        let mut widths = BTreeMap::new();
        widths.insert(RegId(0), Width::B64);
        widths.insert(RegId(3), Width::B16);
        assert!(is_full_width_write(Some(&widths), RegId(0), Width::B64));
        assert!(!is_full_width_write(Some(&widths), RegId(0), Width::B32));
        assert!(!is_full_width_write(Some(&widths), RegId(0), Width::B8));
        assert!(is_full_width_write(Some(&widths), RegId(3), Width::B16));
        assert!(!is_full_width_write(Some(&widths), RegId(3), Width::B8));
        // Unknown register in a mapped machine body is never assumed killed.
        assert!(!is_full_width_write(Some(&widths), RegId(9), Width::B64));
        // Unmapped non-machine bodies have no width map.
        assert!(is_full_width_write(None, RegId(3), Width::B8));
    }
}
