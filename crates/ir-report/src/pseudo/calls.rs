use ir_index::IndirectReason;
use super::{
    PresentationOverlay,
    cfg::{Cfg, index},
    facts::{CallFlagReads, Demand, Observation, ObservationDecision, abi_elisions},
    mechanics::{call_preservation, call_preserves, Preservation},
    plan::PseudoPlan,
    facts::{FlagObservations, flag, fp_status_register, tail_target},
};
use crate::dossier::Input;
use arch_common::{Abi, ArgBankLayout};
use ir_analysis::extract::destination;
use ir_core::{
    ast::{BlockId, Function, Op, Operand, RegId, Term, TrapReason, Width},
    memory::RegisterEffect,
    provenance::{Address, Site},
};
use ir_index::{Completeness, PublishedSummary, SiteKind, SiteOrigin, display::Offset, symbol};
use std::{
    borrow::Cow,
    collections::{BTreeSet, VecDeque},
    io::{self, Write},
};

pub(super) fn name<'a>(
    input: &'a Input<'_>,
    overlay: Option<&'a dyn PresentationOverlay>,
    entry: Address,
) -> Cow<'a, str> {
    display_name(input, overlay, entry, false)
}

pub(super) fn display_name<'a>(
    input: &'a Input<'_>,
    overlay: Option<&'a dyn PresentationOverlay>,
    entry: Address,
    collapse_mips_placeholder: bool,
) -> Cow<'a, str> {
    if let Some(name) = overlay.and_then(|o| o.function_name(entry)).or_else(|| {
        input
            .supplements
            .project
            .and_then(|p| p.function_name(entry))
    }) {
        return super::render::identifier(name);
    }
    let symbol = input
        .supplements
        .names
        .and_then(|names| names.get(&entry).map(String::as_str))
        .or_else(|| {
            input
                .supplements
                .index
                .and_then(|index| index.function_name(entry))
        })
        .or_else(|| {
            input
                .functions
                .get(&entry)
                .map(|body| body.name.as_str())
                .filter(|&n| !(collapse_mips_placeholder && input.isa == "mips" && n == "vr4300"))
        });
    match symbol {
        Some(name) => symbol::qualified(name).map_or_else(
            || super::render::identifier(name.split_once('!').map_or(name, |(_, symbol)| symbol)),
            |parts| Cow::Owned(super::render::identifier(&parts.join("::")).into_owned()),
        ),
        None => Cow::Owned(format!("sub_{:x}", entry.pc)),
    }
}

#[derive(Default)]
pub(super) struct CallArgs {
    pub target: Option<Address>,
    pub known: bool,
    pub regs: Vec<CallArg>,
    pub observation: Observation,
    pub direct_host: bool,
    pub extra_reads: BTreeSet<RegId>,
    direct_reads: BTreeSet<RegId>,
    has_direct_witnesses: bool,
    candidate_reads: BTreeSet<RegId>,
    pub outputs: Vec<RegId>,
    assumed_preserved: Vec<RegId>,
    snapshot_args: Option<SnapshotArgs>,
}

#[derive(Default)]
struct SnapshotArgs {
    declared: bool,
    receipt: bool,
    linked: bool,
}

impl SnapshotArgs {
    fn add(&mut self, row: &PublishedSummary) {
        self.declared |= row.machine().declared || row.joined().declared_here;
        self.receipt |= row.local().proved_receipt || row.joined().proved_receipt_here;
        self.linked |= row.local().linked_library;
    }
}

pub(super) fn locally_replaced(input: &Input<'_>, entry: Address) -> bool {
    input.discovery.is_declared(entry)
        || input.supplements.project.is_some_and(|project| project.contracts.contains_key(&entry))
}

fn displayed_input(abi: &Abi<'_>, reg: RegId) -> bool {
    use arch_common::ReturnAddress::{Interwork, Link, None as NoReturnAddress, Stack};
    let link = match abi.return_address {
        Interwork { reg } | Link { reg, .. } => Some(reg),
        NoReturnAddress | Stack { .. } => None,
    };
    reg != abi.stack_pointer && Some(reg) != abi.program_counter && Some(reg) != link
}

pub(super) fn indexed_speculative_input(input: &Input<'_>, reg: RegId) -> bool {
    displayed_input(input.abi, reg)
}

pub(super) fn indexed_callee<'a>(input: &'a Input<'_>, callee: Address) -> Option<&'a PublishedSummary> {
    if locally_replaced(input, callee) { return None; }
    input.supplements.index?.summary(callee).filter(|r| r.failure().is_none() && !r.authority().is_restricted())
}

pub(super) fn indexed_inputs<'a>(input: &'a Input<'_>, callee: Address) -> Option<&'a PublishedSummary> {
    indexed_callee(input, callee).filter(|row| index_registers_known(row))
}

/// Only matched ABI-private reports may distinguish V20 register witnesses
/// from the wider input inventory of an open call graph.
fn indexed_register_facts(input: &Input<'_>, row: &PublishedSummary) -> bool {
    abi_elisions(input) && ObservationDecision::indexed(input, row, None).indexed_register_facts
}

/// Positive direct reads can witness outputs even under a matched strict
/// frame. An incomplete collection may contain the widened input inventory.
pub(super) fn indexed_witnesses<'a>(input: &'a Input<'_>, target: Address) -> &'a [u16] {
    if input.functions.contains_key(&target) { return &[]; }
    indexed_callee(input, target).filter(|row| !row.local().direct_inputs_incomplete
        && ObservationDecision::indexed(input, row, None).indexed_register_facts)
        .map_or(&[], |row| row.local().direct_inputs.as_slice())
}

pub(super) fn indexed_direct_inputs<'a>(input: &Input<'_>, row: &'a PublishedSummary) -> Option<&'a [u16]> {
    (indexed_register_facts(input, row) && !row.local().direct_inputs_incomplete).then_some(&row.local().direct_inputs)
}

/// A wider snapshot input inventory can include save/restore plumbing.
/// A positive entry-read witness or a possible modification always wins over
/// the snapshot's local restore set.
pub(super) fn indexed_candidate_save(input: &Input<'_>, row: &PublishedSummary, reg: RegId) -> bool {
    input.abi.callee_saved.contains(&reg)
        && row.transfers().preserved.binary_search(&reg.0).is_ok()
        && indexed_direct_inputs(input, row).is_some_and(|reads| reads.binary_search(&reg.0).is_err())
        && super::mechanics::snapshot_preserves(input, row, reg)
}

pub(super) fn live_candidate_save(input: &Input<'_>, e: &ir_analysis::effects::Effects, reg: RegId) -> bool {
    abi_elisions(input) && input.abi.callee_saved.contains(&reg)
        && e.preserved_registers.contains(&reg) && e.preserves(reg)
        && !e.register_inputs_open && !e.direct_inputs_incomplete && !e.direct_inputs.contains(&reg)
        && !e.register_inputs.contains(&reg) && !e.register_outputs.contains(&reg)
}

/// The link mode must come from the caller's link write, not the callee's PC.
/// A candidate or a tail does not itself establish a link mode.
pub(super) fn indexed_link_mode(input: &Input<'_>, block: &ir_core::ast::Block, target: Address) -> Option<bool> {
    let arch_common::ReturnAddress::Interwork { reg: lr } = input.abi.return_address else { return None; };
    if destination(&block.term) != Some(target) { return None; }
    let write = block.insts.iter().rev().find(|inst| {
        matches!(inst.op, Op::WriteReg(reg, _) if reg == lr)
            || input.memory.register_effect(&inst.op) == RegisterEffect::Clobber
    })?;
    let (Op::WriteReg(_, width), [Operand::Imm(value)]) = (&write.op, write.args.as_slice()) else { return None; };
    if *width != input.abi.pointer_width { return None; }
    input.abi.code_pointer.decode(value.low_u64()).map(|_| value.low_u64() & 1 != 0)
}

fn indexed_host_observer(row: &PublishedSummary, link_mode: Option<bool>, matching_policy: bool) -> bool {
    ir_index::AdmissionCapabilities::observer(row, link_mode, false, matching_policy).is_ok()
}

pub(super) fn indexed_closed_transfer(input: &Input<'_>, row: &PublishedSummary) -> bool {
    indexed_register_facts(input, row) && index_registers_known(row) && !row.machine().local_unresolved
        && row.local().effects_mode.is_none() && row.transfers().returns_mode.is_none()
        && !row.machine().effects.guarded && !row.machine().effects.range_specialized
        && !row.machine().effects.trap && !row.machine().effects.host_observer && !indexed_host_observer(row, None, true)
        // A caller's row need not identify the premises of a transitive
        // must-write inherited from a replacement. Certify live bodies or
        // image leaves with a complete transfer inventory.
        && row.joined().calls.is_empty() && row.joined().indirect_sites.as_ref().is_some_and(Vec::is_empty)
}

fn records_at<'a>(input: &'a Input<'_>, entry: Address, block: BlockId) -> impl Iterator<Item = &'a ir_index::IndirectRecord> {
    let source = input.provenance.get(&entry).and_then(|p| p.get(&Site::Term(block)))
        .and_then(|b| b.first()).map(|s| s.address.into());
    let row = (!locally_replaced(input, entry))
        .then(|| input.supplements.index?.summary(entry)).flatten();
    row.and_then(|r| r.joined().indirect_sites.as_deref()).unwrap_or_default().iter()
        .filter(move |r| source.is_some() && r.source == source)
}

pub(super) fn indirect_records<'a>(input: &'a Input<'_>, entry: Address, block: BlockId, tail: bool) -> impl Iterator<Item = &'a ir_index::IndirectRecord> {
    let mut computed = None;
    let mut trampoline = None;
    records_at(input, entry, block).filter(move |r| {
        let matches = match r.kind {
            SiteKind::ComputedCall => *computed.get_or_insert_with(|| indexed_call_matches(input, entry, block, false)),
            SiteKind::TrampolineCall => *trampoline.get_or_insert_with(|| indexed_call_matches(input, entry, block, true)),
            SiteKind::IndirectJump => tail,
        };
        // A unique source survives pruning/renumbering. A shared one
        // requires a matching, unchanged canonical block.
        matches && (!records_at(input, entry, block).any(|s| s.kind == r.kind && !std::ptr::eq(s, *r))
            || r.block == Some(block.0) && input.view == ir_analysis::view::IrView::Canonical
                && input.discovery.function(&entry)
                    .is_none_or(|f| f.blocks.len() == input.functions[&entry].blocks.len()))
    })
}

fn indexed_call_matches(input: &Input<'_>, entry: Address, block: BlockId, trampoline: bool) -> bool {
    let Some(live) = input.functions.get(&entry) else { return false; };
    let term = &live.blocks[index(block)].term;
    if !matches!(term, Term::Call { .. }) { return false; }
    let provenance = &input.provenance[&entry];
    let bundle = &provenance[&Site::Term(block)];
    let source = bundle[0].address;
    let unique = |body: &Function, provenance: &ir_core::provenance::Provenance, pc, include: &dyn Fn(BlockId, &Term) -> bool| {
        let mut blocks = body.blocks.iter().enumerate().filter_map(|(n, b)| {
            let id = BlockId(n as u32);
            (matches!(b.term, Term::Call { .. })
                && include(id, &b.term)
                && provenance.get(&Site::Term(id)).is_some_and(|bundle| bundle.iter().any(|inst| inst.address == pc)))
                .then_some(id)
        });
        blocks.next().filter(|_| blocks.next().is_none())
    };
    let direct = destination(term);
    if !trampoline && direct.is_none() {
        // Pruning can renumber blocks without changing the canonical view.
        // The live computed transfer and its source identify the record.
        return unique(live, provenance, source, &|_, term| destination(term).is_none()) == Some(block);
    }

    let discovery = input.discovery;
    let canonical_view = input.view == ir_analysis::view::IrView::Canonical;
    let (canonical, sources) = match discovery.function(&entry).zip(discovery.source(&entry)) {
        Some(pair) => pair,
        None if canonical_view => (live, provenance),
        None => return false,
    };
    let folded = |id| {
        let sites = discovery.folded_computed_calls(entry);
        sites.binary_search_by_key(&id, |&(site, _)| site).ok().map(|n| sites[n].1)
    };
    let all_calls = |_, _: &Term| true;
    let Some(origin) = unique(canonical, sources, source, &|id, term| {
        trampoline || destination(term).is_none() || folded(id).is_some()
    }) else { return false; };
    let unchanged = canonical_view && canonical.blocks.len() == live.blocks.len() && origin == block;
    let uniquely_matched = || unique(live, provenance, source, &all_calls) == Some(block)
        && unique(canonical, sources, source, &all_calls) == Some(origin)
        && sources.transfer(origin).is_some_and(|original| provenance.transfer(block) == Some(original));
    if !trampoline {
        return (unchanged && folded(origin) == direct) || uniquely_matched();
    }
    if !unchanged && !uniquely_matched() { return false; }
    if !bundle.iter().all(|inst| unique(canonical, sources, inst.address, &all_calls) == Some(origin)
        && unique(live, provenance, inst.address, &all_calls) == Some(block))
    {
        return false;
    }
    let Some(target) = direct else { return false; };
    let Some(index) = input.supplements.index else { return false; };
    let mut destinations = bundle.iter().flat_map(|inst| index.call_candidates_at(entry, inst.address))
        .filter(|edge| matches!(edge.kind, ir_index::EdgeKind::Direct | ir_index::EdgeKind::DirectExternal))
        .map(|edge| edge.target);
    let target = target.into();
    destinations.next() == Some(target) && destinations.all(|at| at == target)
}

/// Architectural input demand is independent of which argument preparations
/// can be spelled at the call site.
impl CallArgs {
    pub(super) fn witnesses_input(&self, reg: RegId) -> bool {
        self.has_direct_witnesses && self.direct_reads.contains(&reg)
    }

    pub fn assume_preserved(&mut self, reg: RegId) {
        if let Err(i) = self.assumed_preserved.binary_search(&reg) { self.assumed_preserved.insert(i, reg); }
    }
    pub fn reads(&self, input: &Input<'_>, reg: RegId) -> bool {
        let abi = input.abi;
        self.observation.retains_state() || self.extra_reads.contains(&reg) || self.regs.iter().any(|arg| arg.reg == reg)
            || !self.known && (abi.is_arg_register(reg)
                || abi.is_arg_companion(reg)
                // SysV AMD64 passes the variadic vector-register count in AL.
                || input.isa == "x86" && abi.name == "sysv" && abi.pointer_width == Width::B64
                    && abi.results.first() == Some(&reg))
    }
    /// Full overwrite before any register read, not merely a may-write.
    fn kills(&self, input: &Input<'_>, effects: &std::collections::BTreeMap<Address, ir_analysis::effects::Effects>, reg: RegId) -> bool {
        self.target.is_some_and(|target| {
            effects.get(&target).is_some_and(|e| e.must_write_regs.contains(&reg))
                || !input.functions.contains_key(&target)
                    && indexed_callee(input, target).is_some_and(|row| {
                        indexed_closed_transfer(input, row) && row.transfers().must_write_regs.contains(&reg.0)
                    })
        })
    }
}

// register_transfer_safe also rejects termination on an FP control guard.
// Such a guard changes where execution stops, not what the modeled leaf
// reads before it stops. Do not apply this exception to a callback,
// indirect transfer, unsupported instruction, or transitive callee.
fn modeled_fp_guard_leaf(input: &Input<'_>, entry: Address, body: &Function) -> bool {
    let values = super::facts::Values::new(body);
    let cfg = Cfg::new(body);
    let matcher = super::predicate::Match { input, entry, body, cfg: &cfg, values: &values, adrift: None };
    body.blocks.iter().enumerate().all(|(n, b)| {
        match b.term {
            Term::Call { .. } => return false,
            Term::TrapExit(TrapReason::FpControlState) => {
                return matches!(cfg.pred[n].as_slice(), [p] if matches!(matcher.guard(*p),
                    Some((super::predicate::Guard::ControlState { .. }, trap, _, None)) if index(trap.block) == n));
            }
            Term::TrapExit(_) => return false,
            Term::Return(_) | Term::IndirectJump { .. } | Term::Jump(_) | Term::BranchIf { .. } => {}
        }
        b.insts.iter().all(|inst| !super::facts::observes_snapshot(input, &values, inst))
    })
}

/// A stack read used solely in frame addressing is not an explicit input.
/// Semantic roots include returned values, stored data, and control predicates.
pub(super) struct SemanticPorts {
    frame_sites: BTreeSet<Site>,
    lanes: Vec<(RegId, bool)>,
}

impl SemanticPorts {
    fn new(frame: Option<&ir_analysis::frame::Frame>) -> Self {
        Self {
            frame_sites: frame.into_iter().flat_map(|f| f.slots.values().chain(f.realigned_slots.values()))
                .flat_map(|slot| slot.reads.iter().chain(&slot.writes).copied()).collect(),
            lanes: Vec::new(),
        }
    }
}

fn semantic_plumbing(input: &Input<'_>, callee: Address, body: &Function, reg: RegId, return_flags: u8,
    frame_sites: &BTreeSet<Site>) -> bool {
    let values = super::facts::Values::new(body);
    let frame = input.analysis.frames.get(&callee);
    let mut work = Vec::new();
    for (n, b) in body.blocks.iter().enumerate() {
        let block = BlockId(n as u32);
        let machine_return = frame.is_some_and(|f| f.machine_returns.contains_key(&block));
        for (i, inst) in b.insts.iter().enumerate() {
            let frame_access = || frame_sites.contains(&Site::Inst(block, i));
            if let Op::WriteReg(r, width) = inst.op {
                if r == reg || Some(r) == input.abi.program_counter { continue; }
                let bit = flag(input, r, width);
                if machine_return && bit != 0 && bit & return_flags == 0
                    && b.insts[i + 1..].iter().all(|other| !matches!(other.op, Op::ReadReg(read, _) if read == r)
                        && input.memory.register_effect(&other.op) == RegisterEffect::Preserve)
                { continue; }
                if frame.is_some_and(|f| f.preserved_registers.contains(&r))
                    && values.def(&inst.args[0]).is_some_and(|def| matches!(def.inst.op, Op::ReadMem(_)))
                { continue; }
            }
            if matches!(inst.op, Op::ReadMem(_)) && frame_access() { continue; }
            if matches!(inst.op, Op::WriteMem(_)) && frame_access() {
                work.push(&inst.args[1]);
            } else if !inst.op.is_pure() {
                work.extend(&inst.args);
            }
        }
        if !machine_return {
            work.extend(super::facts::term_operands(&b.term));
        }
    }
    let mut seen = std::collections::HashSet::new();
    while let Some(arg) = work.pop() {
        if !super::facts::value(arg).is_some_and(|id| seen.insert(id)) { continue; }
        if let Some(def) = values.def(arg) {
            if matches!(def.inst.op, Op::ReadReg(r, _) if r == reg) { return true; }
            work.extend(&def.inst.args);
        }
    }
    false
}

pub(super) fn call_evidence(
    input: &Input<'_>, entry: Address, body: &Function, effects: &std::collections::BTreeMap<Address, ir_analysis::effects::Effects>,
    observers: &CallFlagReads, tails: &[bool],
) -> Vec<CallArgs> {
    let mut plumbing = observers.semantic_ports.borrow_mut();
    body.blocks.iter().enumerate().map(|(n, b)| {
        let block = BlockId(n as u32);
        let callee = match &b.term {
            Term::Call { .. } => destination(&b.term).or_else(|| input.analysis.calls.get(&(entry, block))?.target),
            Term::IndirectJump { context, target } if tails[n] => tail_target(input, entry, block, context, target)
                .filter(|&addr| addr != entry && (input.functions.contains_key(&addr) || indexed_callee(input, addr).is_some())),
            Term::IndirectJump { .. } | Term::Jump(_) | Term::BranchIf { .. }
            | Term::Return(_) | Term::TrapExit(_) => return CallArgs::default(),
        };
        let live = callee.and_then(|c| effects.get(&c));
        let resident = callee.and_then(|c| input.functions.get(&c));
        let indexed = callee.filter(|_| resident.is_none()).and_then(|c| indexed_callee(input, c));
        let compatible = indexed.is_some_and(|row| ObservationDecision::indexed(input, row, None).indexed_register_facts);
        let observation = observers.observation(entry, block, callee);
        let direct_host = observers.direct_host(entry, block, callee);
        let known = !observation.retains_state() && callee.is_none_or(|c| !input.analysis.unmodeled.contains(&c))
            && (live.is_some_and(|e| e.register_transfer_safe()
                || abi_elisions(input) && e.trap && !e.unknown_call
                    && !e.unresolved_indirect && e.fixed_return.is_none()
                    && callee.zip(resident).is_some_and(|(addr, body)| modeled_fp_guard_leaf(input, addr, body)))
                || compatible && indexed.is_some_and(|row| {
                    if abi_elisions(input) {
                        let mode = row.local().effects_mode.filter(|mode| {
                            callee.and_then(|target| indexed_link_mode(input, b, target)) == Some(mode.bit)
                        });
                        !row.local().unmodeled && !row.local().unmodeled_here && !row.machine().effects.unknown_call
                            && !row.local().direct_inputs_incomplete && (!row.machine().local_unresolved || mode.is_some())
                            && !mode.map_or(row.machine().effects.unresolved_indirect, |mode| mode.unresolved_indirect)
                    } else {
                        !row.machine().effects.trap && index_registers_known(row)
                    }
                }));
        let mut displayed = BTreeSet::new();
        let mut extra_reads = BTreeSet::new();
        let mut direct_reads = BTreeSet::new();
        let mut candidate_reads = BTreeSet::new();
        let mut snapshot_args = None::<SnapshotArgs>;
        let mut add = |addr, summary: Option<&PublishedSummary>, direct, corroborated| {
            // Mixed wrapper paths can expose an argument even when the
            // immediate summary has no direct witness for it.
            extra_reads.extend(observers.forwarded_inputs(addr));
            if let Some(e) = effects.get(&addr) {
                extra_reads.extend(e.raw_register_inputs.iter().copied().filter(|&reg| {
                    reg != input.abi.stack_pointer && Some(reg) != input.abi.program_counter
                        && !(corroborated && live_candidate_save(input, e, reg))
                }));
                for reg in e.register_inputs.iter().copied().filter(|&reg| {
                    !abi_elisions(input) || reg != input.abi.stack_pointer && Some(reg) != input.abi.program_counter
                        || std::iter::once(addr).chain(e.transitive_callees.iter().copied()).any(|target| {
                            effects.get(&target).is_some_and(|summary| summary.register_inputs.contains(&reg))
                                && input.functions.get(&target).is_none_or(|body| {
                                    let ports = plumbing.entry(target).or_insert_with(|| SemanticPorts::new(input.analysis.frames.get(&target)));
                                    if let Some(&(_, semantic)) = ports.lanes.iter().find(|&&(lane, _)| lane == reg) {
                                        semantic
                                    } else {
                                        let semantic = semantic_plumbing(input, target, body, reg, observers.flags_at_return(target).possible, &ports.frame_sites);
                                        ports.lanes.push((reg, semantic));
                                        semantic
                                    }
                                })
                        })
                }) {
                    if direct && !e.direct_inputs_incomplete && e.direct_inputs.contains(&reg) {
                        direct_reads.insert(reg);
                    } else {
                        candidate_reads.insert(reg);
                    }
                    displayed.insert(reg);
                }
            } else if let Some(row) = summary {
                if let Some(inputs) = indexed_direct_inputs(input, row) {
                    let reads = if direct { &mut direct_reads } else { &mut candidate_reads };
                    reads.extend(inputs.iter().copied().map(RegId));
                    displayed.extend(inputs.iter().copied().map(RegId).filter(|&reg| displayed_input(input.abi, reg)));
                    // The wider inventory can keep preparations live, but
                    // cannot witness a concrete continuation read.
                    candidate_reads.extend(row.local().inputs.iter().copied().map(RegId).filter(|&reg| {
                        inputs.binary_search(&reg.0).is_err() && indexed_speculative_input(input, reg)
                            && !(corroborated && indexed_candidate_save(input, row, reg))
                    }));
                } else {
                    if direct && !row.local().direct_inputs_incomplete {
                        direct_reads.extend(row.local().direct_inputs.iter().copied().map(RegId));
                    }
                    candidate_reads.extend(row.local().inputs.iter().copied().map(RegId));
                    if index_registers_known(row) {
                        displayed.extend(row.local().inputs.iter().copied().map(RegId).filter(|&reg| displayed_input(input.abi, reg)));
                    }
                }
                snapshot_args.get_or_insert_with(Default::default).add(row);
            }
        };
        if let Some(callee) = callee {
            add(callee, indexed, indexed.is_none() || compatible, false);
        }
        if !known {
            for record in indirect_records(input, entry, block, tails[n])
                .filter(|r| r.completeness != Completeness::Open)
            {
                for addr in record.targets.iter().copied().map(Address::from) {
                    add(addr, indexed_callee(input, addr), false, true);
                }
            }
        }
        extra_reads.extend(direct_reads.iter().chain(&candidate_reads).copied());
        extra_reads.extend(observers.implicit_inputs(input, effects, entry, block, callee));
        CallArgs {
            target: callee, known, observation, direct_host, extra_reads, direct_reads, candidate_reads, snapshot_args,
            has_direct_witnesses: live.is_some_and(|e| !e.direct_inputs_incomplete)
                || indexed.is_some_and(|row| indexed_direct_inputs(input, row).is_some()),
            regs: displayed.into_iter().map(|reg| CallArg { reg, assignment: None, entry: None, live_after: false }).collect(),
            ..CallArgs::default()
        }
    }).collect()
}

pub(super) struct CallArg {
    pub reg: RegId,
    pub assignment: Option<usize>,
    pub(super) entry: Option<RegId>,
    live_after: bool,
}

pub(super) fn ordered_args(abi: &Abi<'_>, mut included: impl FnMut(RegId) -> bool) -> Vec<RegId> {
    if abi.arg_banks == ArgBankLayout::LeadingFpPrefix {
        return abi.fp_args.iter().chain(abi.args).copied().filter(|&r| included(r)).collect();
    }
    let mut regs = Vec::new();
    // Independent banks carry no relative source-parameter order. Interleave
    // equal bank ordinals for display, keeping the ordering within each bank.
    for i in 0..abi.args.len().max(abi.fp_args.len()) {
        let integer = abi.args.get(i).copied().filter(|&r| included(r));
        let fp = abi.fp_args.get(i).copied().filter(|&r| included(r));
        if let Some(reg) = integer {
            regs.push(reg);
        }
        // A prepared integer lane can be scratch. It cannot disprove FP
        // preparations in this slot or a later slot of the O32 leading bank.
        regs.extend(fp);
    }
    regs
}

fn grouped_slot(abi: &Abi<'_>, args: &[CallArg], reg: RegId) -> Option<usize> {
    if abi.arg_banks != ArgBankLayout::PositionalPaired { return None; }
    let slot = abi.fp_args.iter().position(|&r| r == reg)
        .or_else(|| abi.args.iter().position(|&r| r == reg))?;
    let fp = *abi.fp_args.get(slot)?;
    args.iter().any(|arg| arg.reg == fp).then_some(slot)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Preparation { Local, Entry, Unproved }

/// A port can reach the transfer through local writes, entry, or a clobber.
/// Only claim an entry binding if every feasible path carries that value.
fn preparations(
    input: &Input<'_>, entry: Address, body: &Function, cfg: &Cfg, n: usize,
    dead: &[Vec<bool>],
) -> Vec<(RegId, Preparation)> {
    let ranges = input.analysis.ranges.get(&entry);
    if ranges.is_some_and(|r| !r.reachable(BlockId(n as u32))) { return Vec::new(); }
    let mut seen = vec![false; body.blocks.len()];
    let mut work = Vec::new();
    let mut ports = Vec::new();
    for reg in input.abi.all_arg_registers() {
        let mut local = false;
        let mut incoming = false;
        let mut clobber = false;
        seen.fill(false);
        work.clear();
        work.push(n);
        seen[n] = true;
        while let Some(k) = work.pop() {
            let block = &body.blocks[k];
            let last = block.insts.iter().zip(&dead[k]).rev().find(|&(inst, dead)| {
                !*dead && matches!(inst.op, Op::WriteReg(r, _) if r == reg)
                    || input.memory.register_effect(&inst.op) == RegisterEffect::Clobber
            }).map(|(inst, _)| inst);
            if let Some(inst) = last {
                if !matches!(inst.op, Op::WriteReg(r, _) if r == reg) {
                    clobber = true;
                    break;
                }
                local = true;
                continue;
            }
            if k == 0 { incoming = true; }
            let mut has_pred = false;
            for &p in &cfg.pred[k] {
                let term = &body.blocks[p].term;
                let from = BlockId(p as u32);
                if ranges.is_none_or(|r| r.reachable(from)
                    && term.edges().enumerate().any(|(i, e)| index(e.block) == k && r.reachable_edge(from, i)))
                {
                    has_pred = true;
                    if matches!(term, Term::Call { .. }) && !call_preserves(input, entry, from, term, reg) {
                        clobber = true;
                        break;
                    }
                    if seen[p] { continue; }
                    seen[p] = true;
                    work.push(p);
                }
            }
            if clobber || k != 0 && !has_pred {
                clobber = true;
                break;
            }
        }
        let preparation = match (clobber, local, incoming) {
            (false, true, false) => Preparation::Local,
            (false, false, true) => Preparation::Entry,
            _ => Preparation::Unproved,
        };
        ports.push((reg, preparation));
    }
    ports
}

impl<'a> PseudoPlan<'a> {

    fn indirect_records(&self, n: usize) -> impl Iterator<Item = &ir_index::IndirectRecord> {
        let block = BlockId(n as u32);
        let strict = self.opts.strict;
        let tail = !strict && self.mechanics.tails[n];
        records_at(self.input, self.entry, block)
            .filter(move |r| strict && matches!(r.kind, SiteKind::ComputedCall | SiteKind::TrampolineCall))
            .chain((!strict).then(|| indirect_records(self.input, self.entry, block, tail)).into_iter().flatten())
    }

    pub(super) fn call_dispatch(&self, n: usize, term: &Term) -> Option<super::plan::Dispatch<'a, 'a>> {
        let target = match term {
            Term::Call { target, .. } if destination(term).is_none() => target,
            Term::IndirectJump { target, .. } if self.mechanics.tails.get(n) == Some(&true) => target,
            Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } | Term::IndirectJump { .. }
            | Term::Return(_) | Term::TrapExit(_) => return None,
        };
        let slot = self.indirect_records(n).find_map(|r| r.evidence.slot);
        self.dispatch(target, slot)
    }

    fn plumbing(&self, reg: RegId) -> bool {
        abi_elisions(self.input)
            && (reg == self.input.abi.stack_pointer || Some(reg) == self.input.abi.program_counter)
    }

    pub(super) fn plan_calls(&mut self) {
        for (n, b) in self.body.blocks.iter().enumerate() {
            let target = match &b.term {
                Term::Call { target, .. } => target,
                Term::IndirectJump { target, .. } if self.mechanics.tails[n] => target,
                Term::IndirectJump { .. } | Term::Jump(_) | Term::BranchIf { .. }
                | Term::Return(_) | Term::TrapExit(_) => continue,
            };
            let call = &self.call_args[n];
            let known = call.known;
            let witnessed = &call.regs;
            let preparations = preparations(self.input, self.entry, self.body, &self.cfg, n, &self.dead);
            let prep = |reg| preparations.iter().find(|&&(r, _)| r == reg).map(|&(_, p)| p);
            let abi = self.input.abi;
            let later = |bank: &[RegId], slot| bank.iter().skip(slot + 1).any(|&r| prep(r) == Some(Preparation::Local));
            let before_preparation = |reg| {
                let integer = abi.args.iter().position(|&r| r == reg);
                let fp = abi.fp_args.iter().position(|&r| r == reg);
                // In paired banks, an untouched FP lane is not evidence that
                // the earlier slot carries FP. Prefer the earlier integer lane
                // unless that slot already has a locally prepared FP lane.
                match abi.arg_banks {
                    ArgBankLayout::PositionalPaired => integer.is_some_and(|slot| {
                        abi.fp_args.get(slot).is_none_or(|&r| prep(r) != Some(Preparation::Local))
                            && (later(abi.args, slot) || later(abi.fp_args, slot))
                    }),
                    ArgBankLayout::Independent | ArgBankLayout::LeadingFpPrefix =>
                        integer.is_some_and(|slot| later(abi.args, slot)) || fp.is_some_and(|slot| later(abi.fp_args, slot)),
                }
            };
            let receiver = call.target.is_none().then(|| self.dispatch(target, None))
                .flatten().and_then(|dispatch| self.entry_param(dispatch.base));
            let mut regs = ordered_args(abi, |r| {
                witnessed.iter().any(|arg| arg.reg == r) || !known && match prep(r) {
                    Some(Preparation::Local) => true,
                    Some(Preparation::Entry) => receiver == Some(r) || before_preparation(r),
                    Some(Preparation::Unproved) | None => false,
                }
            });
            regs.extend(witnessed.iter().map(|arg| arg.reg).filter(|&r| !abi.is_arg_register(r)));
            self.call_args[n].regs = regs.into_iter().map(|reg| CallArg {
                reg, assignment: None, entry: (prep(reg) == Some(Preparation::Entry)).then_some(reg),
                live_after: false,
            }).collect();
        }
    }

    pub(super) fn call_kills(&self, n: usize, reg: RegId) -> bool {
        self.call_args[n].kills(self.input, self.effects, reg)
    }

    pub(super) fn plan_call_outputs(&mut self, observations: FlagObservations<'_>, hidden: &[bool], callbacks: &[bool]) {
        if !self.body.blocks.iter().any(|b| matches!(b.term, Term::Call { .. })) { return; }
        // Candidate ports and suspected ABI lanes keep preparations live,
        // but do not claim that a preceding call produced those values.
        const DIRECT_WITNESSED: u8 = 1;
        const POSSIBLE: u8 = 2;
        const IMPLICIT: u8 = 4;
        let snapshots = self.call_args.iter().any(|call| call.observation.retains_state()) || self.body.blocks.iter().enumerate().any(|(n, b)| {
            !hidden[n] && matches!(b.term, Term::TrapExit(_))
                || b.insts.iter().any(|inst| super::facts::observes_snapshot(self.input, &self.values, inst))
        });
        let regs: BTreeSet<_> = self.body.blocks.iter().enumerate().flat_map(|(n, b)| {
            b.insts.iter().zip(&self.dead[n]).filter_map(|(inst, &dead)| {
                if !dead && let Op::ReadReg(r, _) = inst.op { Some(r) } else { None }
            }).chain(self.call_args[n].regs.iter().map(|a| a.reg))
                // Open exact callees can have positive input witnesses even
                // when their rendered argument list is incomplete.
                .chain(self.call_args[n].direct_reads.iter().copied())
                // Raw demand includes candidate-only and hidden input lanes.
                .chain(self.call_args[n].extra_reads.iter().copied())
                .chain(self.mechanics.returns[n].iter().flatten().filter_map(|r| match r {
                    super::mechanics::ReturnValue::Reg(r, _) => Some(*r),
                    _ => None,
                }))
        }).chain(observations.registers.into_iter().flat_map(|regs| regs.keys().copied()))
            .chain(self.call_args.iter().enumerate().filter(|_| snapshots).flat_map(|(n, call)| {
                call.target.into_iter().chain(observations.reads.candidates_at(self.entry, BlockId(n as u32)))
            }).flat_map(|target| {
                self.effects.get(&target).into_iter().flat_map(|e| e.register_outputs.iter().copied())
                    .chain(observations.reads.indexed_writes(target))
            })).filter(|&r| !self.plumbing(r)).collect();
        let len = self.body.blocks.len();
        let mut live = vec![0; len];
        let mut queued = vec![false; len];
        let mut work = VecDeque::new();
        let ranges = self.input.analysis.ranges.get(&self.entry);
        let feasible = |n, edge| ranges.is_none_or(|r| r.reachable_edge(BlockId(n as u32), edge));
        for reg in regs {
            let observed = observations.registers.and_then(|regs| regs.get(&reg)).copied().unwrap_or_default();
            live.fill(0);
            queued.fill(true);
            work.extend((0..len).rev());
            let transfer: Vec<_> = self.body.blocks.iter().enumerate().map(|(n, b)| {
                let call = &self.call_args[n];
                let transfer = matches!(b.term, Term::Call { .. }) || self.mechanics.tails[n];
                let target = call.target;
                let kill = matches!(b.term, Term::Call { .. }) && call.kills(self.input, self.effects, reg);
                let returns = matches!(b.term, Term::Return(_)) || self.mechanics.returns[n].is_some();
                let tail_passes = self.mechanics.tails[n] && !call.kills(self.input, self.effects, reg);
                let read = callbacks[n] || !hidden[n] && ((returns || tail_passes) && observed == Demand::Witnessed
                    || self.mechanics.returns[n].iter().flatten().any(|r| matches!(r, super::mechanics::ReturnValue::Reg(r, _) if *r == reg))
                    || transfer && (call.direct_reads.contains(&reg) || call.direct_host
                        || fp_status_register(self.input, reg) && target.is_some_and(|addr| observations.reads.witnesses_fp_status(addr)))
                    || matches!(b.term, Term::TrapExit(_))
                    || matches!(b.term, Term::IndirectJump { .. }) && !returns && !self.mechanics.tails[n]);
                let read = if read { DIRECT_WITNESSED }
                    else if transfer && (call.candidate_reads.contains(&reg) || call.observation.retains_state())
                        || !hidden[n] && (returns || tail_passes) && observed == Demand::Possible
                    { POSSIBLE }
                    else if transfer && call.reads(self.input, reg) { IMPLICIT }
                    else { 0 };
                let mut state = (read, kill);
                for (inst, &dead) in b.insts.iter().zip(&self.dead[n]).rev() {
                    if dead { continue; }
                    if matches!(inst.op, Op::ReadReg(r, _) if r == reg) {
                        state.0 = DIRECT_WITNESSED;
                    } else if matches!(inst.op, Op::WriteReg(r, _) if r == reg) {
                        state = (0, true);
                    } else if super::facts::observes_snapshot(self.input, &self.values, inst) {
                        state.0 |= DIRECT_WITNESSED;
                    }
                }
                state
            }).collect();
            while let Some(n) = work.pop_front() {
                queued[n] = false;
                let (read, kill) = transfer[n];
                let before = if kill { read } else {
                    self.body.blocks[n].term.edges().enumerate().filter(|(i, _)| feasible(n, *i))
                        .fold(read, |mask, (_, edge)| mask | live[index(edge.block)])
                };
                if std::mem::replace(&mut live[n], before) == before { continue; }
                for &p in &self.cfg.pred[n] {
                    if !std::mem::replace(&mut queued[p], true) { work.push_back(p); }
                }
            }
            for (n, b) in self.body.blocks.iter().enumerate() {
                let Term::Call { continuation, .. } = &b.term else { continue; };
                let demand = live[index(continuation.block)];
                if !feasible(n, 0) || demand == 0 { continue; }
                let target = self.call_args[n].target;
                let preservation = call_preservation(self.input, self.entry, BlockId(n as u32), &b.term, reg);
                let proved = preservation == Preservation::Proved
                    || target.is_some_and(|target| self.effects.get(&target).is_some_and(|e| e.preserves(reg)));
                // A folded assignment still writes the register at the call.
                // A definite overwrite makes the prior assignment irrelevant to
                // later users; otherwise protect explicit continuation demand.
                if (demand & (DIRECT_WITNESSED | POSSIBLE) != 0
                       || proved || preservation == Preservation::Assumed)
                    && !self.call_args[n].kills(self.input, self.effects, reg)
                    && let Some(arg) = self.call_args[n].regs.iter_mut().find(|arg| arg.reg == reg)
                {
                    arg.live_after = true;
                }
                if proved { continue; }
                if demand & DIRECT_WITNESSED == 0 { continue; }
                if preservation == Preservation::Assumed {
                    self.call_args[n].assume_preserved(reg);
                } else {
                    self.call_args[n].outputs.push(reg);
                }
            }
        }
        for call in &mut self.call_args {
            // Architectural data registers precede one-bit status lanes.
            call.outputs.sort_by_key(|&r| (super::facts::flag(self.input, r, Width::B1) != 0, r));
        }
    }

    pub(super) fn fold_call_assignments(&mut self) {
        if !abi_elisions(self.input) { return; }
        for n in 0..self.call_args.len() {
            if self.call_args[n].observation.retains_state() { continue; }
            let b = &self.body.blocks[n];
            if !matches!(b.term, Term::Call { .. }) && !self.mechanics.tails[n] { continue; }
            for lane in 0..self.call_args[n].regs.len() {
                let reg = self.call_args[n].regs[lane].reg;
                if self.call_args[n].regs[lane].live_after { continue; }
                for (i, inst) in b.insts.iter().enumerate().rev() {
                    if self.dead[n][i] { continue; }
                    if self.input.memory.register_effect(&inst.op) != RegisterEffect::Preserve
                        || matches!(inst.op, Op::ReadReg(r, _) if r == reg)
                    { break; }
                    if matches!(inst.op, Op::WriteReg(r, _) if r == reg) {
                        let entry = self.entry_param(&inst.args[0]);
                        let arg = &mut self.call_args[n].regs[lane];
                        arg.entry = entry;
                        if entry.is_none() {
                            arg.assignment = Some(i);
                            self.rendered[n].push(&inst.args[0]);
                        }
                        self.dead[n][i] = true;
                        self.folded_assignments.insert(Site::Inst(BlockId(n as u32), i));
                        break;
                    }
                }
            }
        }
    }
}

// Spell each premise once, even when sites require overlapping subsets.
fn tags(record: &ir_index::IndirectRecord, strict: bool) -> impl Iterator<Item = (&'static str, ir_index::CodePtrConditions)> {
    use ir_index::CodePtrConditions as C;
    let c = record.evidence.conditions;
    let reason = record.reason;
    [
        (c.open_call_preservation, "preserve", C { open_call_preservation: true, ..C::default() }),
        (c.stack_frame, "frame", C { stack_frame: true, ..C::default() }),
        (c.declared_body, "declared-contract", C { declared_body: true, ..C::default() }),
        (c.proved_receipt, "proved-receipt", C { proved_receipt: true, ..C::default() }),
        (c.linked_library, "linked-library", C { linked_library: true, ..C::default() }),
        (c.initial_data_section, "initial-data", C { initial_data_section: true, ..C::default() }),
        (c.fresh_unaliased, "fresh", C { fresh_unaliased: true, ..C::default() }),
        (c.observed_vptr_stability, "observed-vptr-stability", C { observed_vptr_stability: true, ..C::default() }),
        (record.evidence.boot_memory.is_some() || reason == Some(IndirectReason::ImmutableBootRodataContract), "boot", C::default()),
        (!strict && reason == Some(IndirectReason::StaticOnlyElfReads), "static-elf", C::default()),
        (reason == Some(IndirectReason::SingletonGlobalAssumingNoExternalRuntimeRegistrationOverride), "registration", C::default()),
        (matches!(reason, Some(
            IndirectReason::CallerStampAssumingFieldsUnchanged
            | IndirectReason::ChildStampAssumingFieldsUnchanged
            | IndirectReason::InitializedFlowAssumingFieldsUnchanged
            | IndirectReason::InstalledReturnAssumingFieldsUnchanged
            | IndirectReason::LinkedExportStampAssumingFieldsUnchanged
            | IndirectReason::LocalStampAssumingFieldsUnchanged
            | IndirectReason::RegistrationFlowAssumingFieldsUnchanged
            | IndirectReason::ReturnedStampAssumingFieldsUnchanged
            | IndirectReason::ValueFlowAssumingFieldsUnchanged)), "fields", C::default()),
        (reason == Some(IndirectReason::InstalledTargetCaptured), "captured-target", C::default()),
        (reason == Some(IndirectReason::ContainerFlowAssumingElementsUnchanged), "elements", C::default()),
        (matches!(reason, Some(
            IndirectReason::MemberStampAssumingVptrUnchanged
            | IndirectReason::ReceiverCorroboratedLeafVtableAssumingVptrUnchanged)), "stable-vptr", C::default()),
        (record.evidence.fresh.as_ref().is_some_and(|p| p.fresh_except_escaped_to.is_some()), "confined", C::default()),
        (reason == Some(IndirectReason::ImmutableTableFromKnownCallersOnly), "known-callers", C::default()),
        (reason == Some(IndirectReason::ObservedMutableCallbackWriters), "mutable", C::default()),
    ].into_iter().filter_map(|(active, tag, condition)| active.then_some((tag, condition)))
}

struct CallNotes {
    strict: bool,
    started: bool,
}

impl CallNotes {
    fn field(&mut self, out: &mut impl Write) -> io::Result<()> {
        let continued = std::mem::replace(&mut self.started, true);
        out.write_all(if continued && !self.strict { b"; " } else { b" /* " })
    }

    fn end_field(&self, out: &mut impl Write) -> io::Result<()> {
        if self.strict { out.write_all(b" */")?; }
        Ok(())
    }

    fn finish(self, out: &mut impl Write) -> io::Result<()> {
        if self.started && !self.strict { out.write_all(b" */")?; }
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct CallInterns {
    pub(super) post_defs: Vec<(String, String)>,
    pub(super) post: std::collections::BTreeMap<usize, usize>,
    pub(super) in_defs: Vec<(String, String)>,
    pub(super) inputs: std::collections::BTreeMap<usize, (usize, usize)>,
    pub(super) compact_tags: bool,
    pub(super) used_o: bool,
    pub(super) used_a: bool,
    pub(super) used_s: bool,
    pub(super) used_u: bool,
    pub(super) used_us: bool,
}

impl CallInterns {
    pub(super) fn build(plan: &PseudoPlan<'_>) -> Self {
        let mut interns = Self::default();
        if plan.opts.strict || plan.opts.verbose {
            return interns;
        }
        let mut post_counts: Vec<(Vec<RegId>, String, usize, Vec<usize>)> = Vec::new();
        type InCount = (Vec<RegId>, String, usize, Vec<(usize, usize)>);
        let mut in_counts: Vec<InCount> = Vec::new();
        let index = plan.input.supplements.index;
        for (n, b) in plan.body.blocks.iter().enumerate() {
            let term = &b.term;
            if !matches!(term, Term::Call { .. }) && !plan.mechanics.tails[n] {
                continue;
            }
            let args = &plan.call_args[n];
            if plan.short_call_notes {
                interns.compact_tags = true;
                let (unknown, snapshot_unknown) = plan.call_unknown_flags(n, term, index);
                interns.used_o |= !args.known;
                interns.used_a |= !args.assumed_preserved.is_empty();
                interns.used_s |= args.snapshot_args.is_some();
                interns.used_u |= unknown;
                interns.used_us |= snapshot_unknown && (!unknown || args.snapshot_args.is_some());
            }
            if args.outputs.len() >= 2 {
                if let Some(entry) = post_counts.iter_mut().find(|(regs, _, _, _)| regs == &args.outputs) {
                    entry.2 += 1;
                    entry.3.push(n);
                } else {
                    let text = args.outputs.iter().map(|&r| plan.reg(r).into_owned()).collect::<Vec<_>>().join(", ");
                    post_counts.push((args.outputs.clone(), text, 1, vec![n]));
                }
            }
            let prefix_len = plan.supplemental_in_prefix(n);
            if args.regs.len() >= prefix_len + 2 {
                let tail: Vec<RegId> = args.regs[prefix_len..].iter().map(|a| a.reg).collect();
                if let Some(entry) = in_counts.iter_mut().find(|(regs, _, _, _)| regs == &tail) {
                    entry.2 += 1;
                    entry.3.push((n, prefix_len));
                } else {
                    let text = tail.iter().map(|&r| plan.reg(r).into_owned()).collect::<Vec<_>>().join(", ");
                    in_counts.push((tail, text, 1, vec![(n, prefix_len)]));
                }
            }
        }
        // Sort most frequent first for shorter tags; stable tie-break by first occurrence.
        const POST_LEGEND_BYTES: usize = "  // post = demanded post-call register values; not guaranteed writes or ABI returns.\n".len();
        post_counts.sort_by_key(|a| std::cmp::Reverse(a.2));
        let mut total_post_saved = 0usize;
        for (_, text, count, sites) in post_counts {
            let k = interns.post_defs.len();
            let tag = format!("P{k}");
            let orig_cost = count * (text.len() + 5);
            // " -> post {tag}" is 9 + tag.len() bytes per site; legend line is "  // post {tag} = {{{text}}}\n".
            let new_cost = (16 + tag.len() + text.len()) + count * (9 + tag.len());
            if count >= 2 && orig_cost > new_cost {
                total_post_saved += orig_cost - new_cost;
                for n in sites {
                    interns.post.insert(n, k);
                }
                interns.post_defs.push((tag, text));
            }
        }
        if total_post_saved <= POST_LEGEND_BYTES {
            interns.post.clear();
            interns.post_defs.clear();
        }
        in_counts.sort_by_key(|a| std::cmp::Reverse(a.2));
        for (_, text, count, sites) in in_counts {
            let k = interns.in_defs.len();
            let tag = format!("I{k}");
            let orig_cost = count * text.len();
            let new_cost = (14 + tag.len() + text.len()) + count * (3 + tag.len());
            if count >= 2 && orig_cost > new_cost {
                for (n, prefix_len) in sites {
                    interns.inputs.insert(n, (prefix_len, k));
                }
                interns.in_defs.push((tag, text));
            }
        }
        interns
    }
}

impl PseudoPlan<'_> {
    fn call_unknown_flags(&self, n: usize, term: &Term, index: Option<&crate::brief::indexed::CalleeIndex>) -> (bool, bool) {
        let block = BlockId(n as u32);
        let direct = destination(term);
        let call = self.input.analysis.calls.get(&(self.entry, block));
        let callee = direct.or_else(|| call.and_then(|c| c.target))
            .or_else(|| (!self.opts.strict).then(|| self.call_args[n].target).flatten());
        let indexed = callee
            .and_then(|c| index?.summary(c))
            .filter(|r| r.failure().is_none() && !r.authority().is_restricted());
        let live = callee.and_then(|c| self.effects.get(&c));
        let unknown = live.is_none_or(|e| {
            e.unknown_call
                || e.unresolved_indirect
                || e.unknown_memory_read
                || e.unknown_memory_write
        });
        let snapshot_unknown = indexed.is_some_and(index_unknown);
        (unknown, snapshot_unknown)
    }

    fn supplemental_in_prefix(&self, n: usize) -> usize {
        let args = &self.call_args[n];
        let block = BlockId(n as u32);
        let ranges = self.input.analysis.ranges.get(&self.entry).filter(|r| r.reachable(block));
        let mut prefix = args.regs.len();
        while prefix > 0 {
            let arg = &args.regs[prefix - 1];
            let has_label = ranges.and_then(|r| r.register(block, arg.reg)).and_then(|v| v.unsigned())
                .is_some_and(|(lo, hi)| lo == hi && self.has_address_label(lo));
            let grouped = grouped_slot(self.input.abi, &args.regs, arg.reg).is_some();
            if self.input.abi.is_arg_register(arg.reg)
                || arg.assignment.is_some()
                || arg.entry.is_some()
                || has_label
                || grouped
            {
                break;
            }
            prefix -= 1;
        }
        prefix
    }

    pub(super) fn plan_call_legend(&mut self) {
        self.short_call_notes = self.call_args.iter().enumerate().filter(|(n, args)| {
            (matches!(self.body.blocks[*n].term, Term::Call { .. }) || self.mechanics.tails[*n])
                && (!args.known || !args.assumed_preserved.is_empty() || args.snapshot_args.is_some())
        }).nth(1).is_some();
    }

    pub(super) fn call_legend_in(&self, out: &mut impl Write, state: &super::render::RenderState) -> io::Result<()> {
        let mut seen = BTreeSet::new();
        for (n, b) in self.body.blocks.iter().enumerate() {
            if !matches!(b.term, Term::Call { .. }) && !self.mechanics.tails[n] { continue; }
            let Some(index) = self.input.supplements.index else { continue; };
            for record in self.indirect_records(n) {
                if !self.opts.strict && !record.targets.is_empty()
                    && !record.targets.iter().any(|&p| index.static_target(self.entry, record, p)) { continue; }
                for (tag, condition) in tags(record, self.opts.strict) {
                    if !seen.insert(tag) { continue; }
                    let text = match tag {
                        "boot" => "immutable_boot_rodata_contract: assumes the specified boot memory remains immutable",
                        "static-elf" => "static ELF candidates only; runtime symbol aliases or relocations can change the target",
                        "registration" => "no_external_runtime_registration_override: assumes no external runtime registration override",
                        "fields" => "assumes published fields remain unchanged",
                        "captured-target" => "captured target: assumes the loaded vtable pointer reached dispatch unchanged; does not assume the object's vptr stayed unchanged after capture",
                        "elements" => "assumes container elements remain unchanged",
                        "stable-vptr" => "assumes the receiver vptr remains unchanged",
                        "confined" => "assumes only derived pointers or publication reloads access the allocation through dispatch",
                        "known-callers" => "immutable table from known callers only",
                        "mutable" => "observed mutable callback writers only; opaque or external writers may add targets",
                        _ => { writeln!(out, "  // [{tag}] {condition}")?; continue; }
                    };
                    writeln!(out, "  // [{tag}] {text}")?;
                }
            }
        }
        let interns = &state.calls;
        if interns.compact_tags {
            let mut defs = Vec::new();
            let open_label;
            if interns.used_o {
                open_label = format!("O=open arity ({})", self.input.abi_name);
                defs.push(open_label.as_str());
            }
            if interns.used_a { defs.push("A=ABI preservation assumed"); }
            if interns.used_s { defs.push("S=snapshot args (index ABI/memory)"); }
            if interns.used_u { defs.push("U=unknown effects"); }
            if interns.used_us { defs.push("Us=snapshot unknown effects"); }
            if !defs.is_empty() {
                writeln!(out, "  // tags: {}", defs.join("; "))?;
            }
        } else if self.short_call_notes {
            let (mut open, mut preserved, mut snapshot) = (false, false, false);
            for (n, b) in self.body.blocks.iter().enumerate() {
                if !matches!(b.term, Term::Call { .. }) && !self.mechanics.tails[n] { continue; }
                let args = &self.call_args[n];
                open |= !args.known;
                preserved |= !args.assumed_preserved.is_empty();
                snapshot |= args.snapshot_args.is_some();
            }
            write!(out, "  //")?;
            if open { write!(out, " [open-call] arity unproved; suspected {}.", self.input.abi_name)?; }
            if preserved { write!(out, " [ABI] preservation assumed.")?; }
            if snapshot { write!(out, " [args] snapshot arguments under index ABI/memory.")?; }
            writeln!(out)?;
        }
        if !interns.post_defs.is_empty() {
            writeln!(out, "  // post = demanded post-call register values; not guaranteed writes or ABI returns.")?;
            for (tag, list) in &interns.post_defs {
                writeln!(out, "  // post {tag} = {{{list}}}")?;
            }
        }
        for (tag, list) in &interns.in_defs {
            writeln!(out, "  // in {tag} = {{{list}}}")?;
        }
        Ok(())
    }

    fn linked_target(&self, target: Address) -> Option<impl std::fmt::Display + '_> {
        let index = self.input.supplements.index?;
        let link = ir_index::display::linked_address(index.contract(), target.pc)?;
        let name = super::render::note_text(link.name);
        Some(std::fmt::from_fn(move |out| {
            let link = ir_index::display::LinkedAddress { name: &name, ..link };
            write!(out, "{}", link.pc(target.context.0))
        }))
    }

    fn singleton(&self, out: &mut impl Write, target: Address, linked: bool) -> io::Result<()> {
        let display = self.input.supplements.display_entry(target);
        if linked && let Some(link) = self.linked_target(display) {
            return write!(out, "{link}");
        }
        let label = display_name(self.input, self.overlay, target, !self.opts.strict);
        let pc = display.pc;
        let numeric = label.trim_matches('"');
        let generated = numeric.strip_prefix("sub_").and_then(|s| match s.split_once('_') {
            Some((ctx, hex)) => (ctx.parse() == Ok(display.context.0)).then_some(hex),
            None => Some(s),
        });
        if numeric.is_empty() || generated.or_else(|| numeric.strip_prefix("0x")).is_some_and(|s| u64::from_str_radix(s, 16) == Ok(pc)) {
            write!(out, "{pc:#x}")?;
        } else {
            write!(out, "{} ({pc:#x})", super::render::note_text(&label))?;
        }
        if display.context.0 != 0 { write!(out, " ctx{}", display.context.0)?; }
        Ok(())
    }

    pub(super) fn call(&self, out: &mut impl Write, state: &super::render::RenderState, n: usize, term: &Term) -> io::Result<()> {
        let (context, target) = match term {
            Term::Call { context, target, .. } | Term::IndirectJump { context, target } => (context, target),
            Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) => unreachable!(),
        };
        let block = BlockId(n as u32);
        let site = Site::Term(block);
        self.call_stack_in(out, state, n)?;
        let source = self
            .annotations.provenance
            .and_then(|p| p.get(&site))
            .and_then(|b| b.first())
            .map(|s| s.address);
        let index = self.input.supplements.index;
        let row = (!self.input.discovery.is_declared(self.entry))
        .then(|| index?.summary(self.entry))
        .flatten();
        let records = || self.indirect_records(n);
        let legacy = || {
            source
                .filter(|_| row.is_some())
                .into_iter()
                .flat_map(|source| {
                    index
                        .into_iter()
                        .flat_map(move |idx| idx.indirect_at(self.entry, source))
                })
        };
        let direct = destination(term);
        let call = self.input.analysis.calls.get(&(self.entry, block));
        let callee = direct.or_else(|| call.and_then(|c| c.target))
            .or_else(|| (!self.opts.strict).then(|| self.call_args[n].target).flatten());
        let indexed = callee
            .and_then(|c| index?.summary(c))
            .filter(|r| r.failure().is_none() && !r.authority().is_restricted());
        let signature = call.map(|c| &c.signature);
        let live = callee.and_then(|c| self.effects.get(&c));
        let dispatch = self.dispatches.get(&n);
        let detailed = self.opts.strict || self.opts.verbose;
        let mut notes = CallNotes { strict: self.opts.strict, started: false };
        let post_intern = state.calls.post.get(&n).copied();
        if !self.opts.strict {
            let args = &self.call_args[n];
            if self.mechanics.tails[n] { write!(out, "return tail_call ")?; }
            if post_intern.is_none() {
                if args.outputs.len() > 1 { write!(out, "(")?; }
                for (i, &reg) in args.outputs.iter().enumerate() {
                    if i != 0 { write!(out, ", ")?; }
                    write!(out, "{}", self.reg(reg))?;
                }
                if args.outputs.len() > 1 { write!(out, ")")?; }
                if !args.outputs.is_empty() { write!(out, " = ")?; }
            }
        }
        if let Some(direct) = direct {
            write!(out, "{}", display_name(self.input, self.overlay, direct, !self.opts.strict))?;
        } else if let Some(dispatch) = dispatch {
            if dispatch.inline {
                self.dispatch_name(out, dispatch, true)?;
                if self.opts.strict {
                    write!(out, " /* ")?;
                    self.dispatch_details(out, dispatch)?;
                    write!(out, " */")?;
                }
            } else {
                self.operand_in(out, state, target, false)?;
            }
        } else {
            write!(out, "indirect(")?;
            self.operand_in(out, state, context, false)?;
            write!(out, ", ")?;
            self.operand_in(out, state, target, false)?;
            write!(out, ")")?;
        }
        write!(out, "(")?;
        let ranges = self
            .input
            .analysis
            .ranges
            .get(&self.entry)
            .filter(|r| r.reachable(block));
        let live_arg = |reg: RegId| {
            live.is_some_and(|e| e.register_inputs.contains(&reg))
                || signature.is_some_and(|s| s.inputs.contains_key(&reg))
                || indexed.is_some_and(|r| r.local().inputs.contains(&reg.0))
        };
        let resident = callee.and_then(|c| self.input.functions.get(&c));
        let indexed_unmodeled = indexed.is_some_and(|row| row.local().unmodeled || row.local().unmodeled_here);
        let resident_unmodeled = resident.is_some_and(|body| {
            indexed_unmodeled
                || callee.is_some_and(|c| self.input.analysis.unmodeled.contains(&c))
                || body.blocks.iter().any(|block| {
                    matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
                        || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
                })
        });
        let arguments_known = !resident_unmodeled && (live.is_some_and(|e| e.register_transfer_safe())
            || direct.is_some()
                && (signature.is_some() && resident.is_some()
                    || indexed.is_some_and(|row| ObservationDecision::indexed(self.input, row, None).indexed_register_facts
                        && index_registers_known(row))));
        if self.opts.strict {
            let mut regs = self.input.abi.all_arg_registers().filter(|&r| live_arg(r)).peekable();
            if !arguments_known {
                write!(out, "?{}", if regs.peek().is_some() { "; " } else { "" })?;
            }
            for (i, reg) in regs.enumerate() {
                if i != 0 { write!(out, ", ")?; }
                write!(out, "{}", self.reg(reg))?;
                if let Some((lo, hi)) = ranges.and_then(|r| r.register(block, reg)).and_then(|v| v.unsigned())
                    && lo == hi && self.has_address_label(lo)
                {
                    write!(out, " = ")?;
                    self.address(out, lo)?;
                }
            }
            write!(out, ");")?;
        } else {
            let args = &self.call_args[n];
            let in_intern = state.calls.inputs.get(&n).copied();
            let show_len = in_intern.map_or(args.regs.len(), |(prefix_len, _)| prefix_len);
            for (i, &CallArg { reg, assignment, entry, .. }) in args.regs[..show_len].iter().enumerate() {
                if i != 0 { write!(out, ", ")?; }
                // Win64 may prepare both lanes of one slot (e.g. varargs).
                // Keep both pieces of evidence without inventing a second slot.
                let slot = |reg| grouped_slot(self.input.abi, &args.regs, reg);
                let group = slot(reg);
                let grouped = |other: usize| group.is_some() && args.regs.get(other).is_some_and(|arg| slot(arg.reg) == group);
                let before = i != 0 && grouped(i - 1);
                let after = grouped(i + 1);
                if !before && after { write!(out, "{{")?; }
                write!(out, "{}", self.reg(reg))?;
                if let Some(i) = assignment {
                    write!(out, " = ")?;
                    self.operand_in(out, state, &self.body.blocks[n].insts[i].args[0], false)?;
                } else if let Some(origin) = entry {
                    write!(out, " = {}", self.entry_name(origin))?;
                } else if let Some((lo, hi)) = ranges.and_then(|r| r.register(block, reg)).and_then(|v| v.unsigned())
                    && lo == hi && self.has_address_label(lo)
                {
                    write!(out, " = ")?;
                    self.address(out, lo)?;
                }
                if before && !after { write!(out, "}}")?; }
            }
            if let Some((prefix_len, idx)) = in_intern {
                if prefix_len > 0 { write!(out, "; ")?; }
                write!(out, "in+{}", state.calls.in_defs[idx].0)?;
            }
            write!(out, ")")?;
            if let Some(idx) = post_intern {
                write!(out, " -> post {}", state.calls.post_defs[idx].0)?;
            }
            write!(out, ";")?;
            let (unknown, snapshot_unknown) = self.call_unknown_flags(n, term, index);
            let show_snapshot_unknown = snapshot_unknown && (!unknown || detailed || args.snapshot_args.is_some());
            if state.calls.compact_tags {
                let mut compact = Vec::new();
                if !args.known { compact.push("O"); }
                if !args.assumed_preserved.is_empty() { compact.push("A"); }
                if args.snapshot_args.is_some() { compact.push("S"); }
                if unknown { compact.push("U"); }
                if show_snapshot_unknown { compact.push("Us"); }
                if !compact.is_empty() {
                    notes.field(out)?;
                    write!(out, "[{}]", compact.join(","))?;
                    if let Some(premises) = &args.snapshot_args {
                        for (applies, premise) in [
                            (premises.declared, "declared-contract"),
                            (premises.receipt, "proved-receipt"),
                            (premises.linked, "linked-library"),
                        ] {
                            if applies { write!(out, "; {premise}")?; }
                        }
                    }
                    notes.end_field(out)?;
                }
            }
            if self.mechanics.tails[n] {
                notes.field(out)?;
                let proven = args.target.is_some() || records().any(|r| r.kind == SiteKind::IndirectJump && r.completeness == Completeness::Exhaustive
                    && !r.targets.is_empty() && r.targets.iter().copied().map(Address::from).all(|target| {
                        target != self.entry && (self.input.functions.contains_key(&target) || indexed_callee(self.input, target).is_some())
                    }));
                if proven { write!(out, "frame-verified")?; }
                else { write!(out, "frame-ready; open dispatch target (tail transfer assumed under ABI)")?; }
            }
            if !state.calls.compact_tags && !args.known {
                notes.field(out)?;
                if self.short_call_notes { write!(out, "[open-call]")?; }
                else { write!(out, "open call: arity unproved; suspected {}", self.input.abi_name)?; }
            }
            if args.observation == Observation::Host {
                notes.field(out)?;
                write!(out, "host observes state")?;
                if self.opts.verbose && let Some(target) = args.target {
                    write!(out, " (witness: {:#x}/ctx{} host observer)", target.pc, target.context.0)?;
                }
            } else if args.observation == Observation::Conservative {
                notes.field(out)?;
                if !abi_elisions(self.input) {
                    write!(out, "state-retained: contract")?;
                    if self.opts.verbose {
                        write!(out, " (witness: frame={:?}, memory={:?})", self.input.frame, self.input.memory)?;
                    }
                } else if let Some(target) = args.target {
                    let failed = (!self.input.functions.contains_key(&target))
                        .then_some(self.input.supplements.index)
                        .flatten()
                        .filter(|idx| idx.matches_canonical_register_contract(self.input) && !locally_replaced(self.input, target))
                        .and_then(|idx| idx.summary(target))
                        .and_then(|row| row.failure());
                    if let Some(reason) = failed {
                        write!(out, "state-retained: failed-analysis")?;
                        if self.opts.verbose {
                            let bounded = if reason.chars().count() > 80 {
                                let prefix: String = reason.chars().take(80).collect();
                                format!("{prefix}...")
                            } else {
                                reason.to_owned()
                            };
                            write!(out, " (witness: {:#x}/ctx{} failed snapshot row: {})",
                                target.pc, target.context.0, super::render::note_text(&bounded))?;
                        }
                    } else if self.input.functions.contains_key(&target) && !self.effects.contains_key(&target) {
                        write!(out, "state-retained: missing-summary")?;
                        if self.opts.verbose {
                            write!(out, " (witness: {:#x}/ctx{} missing resident summary)", target.pc, target.context.0)?;
                        }
                    } else {
                        write!(out, "state-retained: conservative")?;
                        if self.opts.verbose {
                            write!(out, " (witness: {:#x}/ctx{} conservative observer)", target.pc, target.context.0)?;
                        }
                    }
                } else {
                    write!(out, "state-retained: conservative")?;
                    if self.opts.verbose {
                        write!(out, " (witness: indirect/conservative observer)")?;
                    }
                }
            }
            if !state.calls.compact_tags && !args.assumed_preserved.is_empty() {
                notes.field(out)?;
                if self.opts.verbose {
                    write!(out, "assumed preserved:")?;
                    for &reg in &args.assumed_preserved { write!(out, " {}", self.reg(reg))?; }
                } else if self.short_call_notes {
                    write!(out, "[ABI]")?;
                } else {
                    write!(out, "ABI preservation assumed")?;
                }
            }
        }
        if self.opts.strict {
            write!(out, " /* L1: {term} */")?;
        }
        if let Some(dispatch) = dispatch {
            if !dispatch.inline {
                notes.field(out)?;
                write!(out, "captured dispatch: ")?;
                self.dispatch_name(out, dispatch, self.opts.strict)?;
                if detailed {
                    write!(out, "; ")?;
                    self.dispatch_details(out, dispatch)?;
                }
                notes.end_field(out)?;
            } else if self.opts.verbose && !self.opts.strict {
                notes.field(out)?;
                self.dispatch_details(out, dispatch)?;
            }
            if self.opts.verbose || self.opts.strict
                || !matches!(context, Operand::Imm(bits) if bits.low_u64() == u64::from(self.entry.context.0))
            {
                notes.field(out)?;
                write!(out, "captured context=")?;
                if self.opts.strict { self.operand(out, context, false)?; }
                else { self.note_operand(out, context)?; }
                write!(out, ", target=")?;
                if self.opts.strict { self.operand(out, target, false)?; }
                else { self.note_operand(out, target)?; }
                notes.end_field(out)?;
            }
        }
        if let Some(callee) = callee && (detailed || direct.is_none()) {
            notes.field(out)?;
            write!(out, "{}callee:", if direct.is_some() { "" } else { "proved " })?;
            if detailed { write!(out, " {:#x} (ctx {})", callee.pc, callee.context.0)?; }
            if direct.is_none() { write!(out, " {}", display_name(self.input, self.overlay, callee, !self.opts.strict))?; }
            notes.end_field(out)?;
        }
        if !self.opts.strict && !state.calls.compact_tags && let Some(premises) = &self.call_args[n].snapshot_args {
            notes.field(out)?;
            if self.short_call_notes { write!(out, "[args]")?; }
            else { write!(out, "snapshot arguments: index ABI/memory")?; }
            for (applies, premise) in [
                (premises.declared, "declared-contract"),
                (premises.receipt, "proved-receipt"),
                (premises.linked, "linked-library"),
            ] {
                if applies { write!(out, "; {premise}")?; }
            }
        }
        let mut evidence = false;
        for record in records() {
            evidence = true;
            let confidence = match record.completeness {
                Completeness::Exhaustive => "exhaustive",
                Completeness::Corroborated => "corroborated",
                Completeness::Open => "open indirect",
            };
            let scope = match record.origin {
                SiteOrigin::Field
                    if record.reason == Some(IndirectReason::ShapeScopedCallbackField) =>
                {
                    " receiver-scoped"
                }
                SiteOrigin::Field => " field",
                SiteOrigin::Table | SiteOrigin::TableRun => " table",
                SiteOrigin::Constant | SiteOrigin::Param | SiteOrigin::Unclassified => "",
            };
            notes.field(out)?;
            let supported = |p| index.is_some_and(|idx| idx.static_target(self.entry, record, p));
            let count = if self.opts.strict { record.targets.len() } else { record.targets.iter().filter(|&&p| supported(p)).count() };
            let observed = record.targets.len() - count;
            let linked = |pc| !self.opts.strict && index.is_some_and(|idx| idx.linked_target(self.entry, record, pc));
            let candidate = |pc| (Address::from(pc), linked(pc));
            let singleton = !self.opts.strict && count == 1 && observed == 0 && match record.completeness {
                Completeness::Corroborated => true,
                Completeness::Exhaustive => !self.opts.verbose,
                Completeness::Open => false,
            };
            if singleton {
                write!(out, "{confidence} -> ")?;
                self.singleton(out, record.targets[0].into(), linked(record.targets[0]))?;
                write!(out, "{scope}")?;
            } else if count != 0 || observed == 0 {
                let confidence = if observed == 0 { confidence } else { "corroborated" };
                write!(out, "{confidence}: {count}{scope} targets")?;
            }
            if !self.opts.strict && (count != 0 || observed == 0) {
                for (tag, _) in tags(record, false) { write!(out, " [{tag}]")?; }
            }
            if observed != 0 {
                if count != 0 {
                    self.targets(out, count, record.targets.iter().copied().filter(|&p| supported(p)).map(candidate))?;
                    write!(out, "; ")?;
                }
                write!(out, "observed: {observed}{scope} targets; no independent static derivation")?;
                self.targets(out, observed, record.targets.iter().copied().filter(|&p| !supported(p)).map(|p| (p.into(), false)))?;
            }
            if !detailed {
                if let Some(slot) = record.evidence.slot {
                    write!(out, " ({slot})")?;
                }
                continue;
            }
            if let Some(slot) = record.evidence.slot {
                write!(out, " {slot}")?;
            }
            if let Some(location) = record.location {
                write!(out, " from ")?;
                write!(out, "{location:#x}")?;
            }
            if !singleton && observed == 0 { self.targets(out, count, record.targets.iter().copied().map(candidate))?; }
            if self.opts.strict && !record.evidence.conditions.is_empty() {
                write!(out, " {}", record.evidence.conditions)?;
            }
            if let Some(reason) = &record.reason {
                write!(out, "; {}", super::render::note_text(reason.as_str()))?;
            }
            if let Some(table) = &record.evidence.parameter_table {
                write!(
                    out,
                    "; table({}{}; stride={})",
                    self.reg(RegId(table.register)),
                    Offset(table.offset.into()),
                    Offset(table.stride.into())
                )?;
            }
            notes.end_field(out)?;
        }
        if !evidence {
            for edge in legacy() {
                if let Some(confidence) = edge.kind.indirect_confidence() {
                    evidence = true;
                    notes.field(out)?;
                    write!(out, "{confidence}: {}", edge.kind)?;
                    if detailed {
                        if let Some(location) = edge.location {
                            write!(out, " from {location:#x}")?;
                        }
                        self.targets(out, 1, std::iter::once((edge.target.into(), edge.kind == ir_index::EdgeKind::IndirectLinked)))?;
                    }
                    notes.end_field(out)?;
                }
            }
        }
        if !evidence && direct.is_none() {
            notes.field(out)?;
            write!(out, "open indirect")?;
            notes.end_field(out)?;
        }
        if let Some(ranges) = ranges {
            for reg in self.input.abi.all_arg_registers().filter(|&r| {
                if self.opts.strict { live_arg(r) } else { self.call_args[n].regs.iter().any(|arg| arg.reg == r) }
            }) {
                if let Some((lo, hi)) = ranges.register(block, reg).and_then(|v| v.unsigned())
                    && lo != hi
                    && ranges
                        .register(block, reg)
                        .is_some_and(|v| v != ir_analysis::value::AbsVal::top(v.width()))
                {
                    notes.field(out)?;
                    write!(out, "proved: {} in [{lo}, {hi}]", self.reg(reg))?;
                    notes.end_field(out)?;
                }
            }
        }
        let (unknown, snapshot_unknown) = self.call_unknown_flags(n, term, index);
        if !state.calls.compact_tags && unknown {
            notes.field(out)?;
            write!(out, "unknown effects")?;
            notes.end_field(out)?;
        }
        if !state.calls.compact_tags && snapshot_unknown && (!unknown || detailed || self.call_args[n].snapshot_args.is_some()) {
            notes.field(out)?;
            write!(out, "snapshot: unknown effects")?;
            notes.end_field(out)?;
        }
        notes.finish(out)
    }

    fn targets(
        &self,
        out: &mut impl Write,
        n: usize,
        targets: impl Iterator<Item = (Address, bool)>,
    ) -> io::Result<()> {
        let limit = if self.opts.verbose {
            n
        } else {
            self.opts.max_inline_callees
        };
        for (i, (target, linked)) in targets.take(limit).enumerate() {
            write!(out, "{}", if i == 0 { ": " } else { ", " })?;
            if !self.opts.strict && linked && let Some(link) = self.linked_target(target) {
                write!(out, "{link}")?;
                continue;
            }
            write!(
                out,
                "{} ({:#x}:c{})",
                display_name(self.input, self.overlay, target, !self.opts.strict),
                target.pc,
                target.context.0
            )?;
        }
        if n > limit {
            write!(out, " … ({} more)", n - limit)?;
        }
        Ok(())
    }
}

fn index_registers_known(row: &PublishedSummary) -> bool {
    !row.local().unmodeled && !row.local().unmodeled_here && !row.machine().effects.unknown_call && !row.machine().effects.unresolved_indirect
}

fn index_unknown(row: &PublishedSummary) -> bool {
    row.local().unmodeled
        || row.machine().effects.unknown_call
        || row.machine().effects.unresolved_indirect
        || row.machine().effects.unknown_read
        || row.machine().effects.unknown_write
}
#[cfg(test)]
mod tests {
    use super::*;

    fn check(layout: ArgBankLayout, ints: &[&str], fps: &[&str], prepared: &[&str], expected: &str) {
        let args: Vec<_> = (0..ints.len() as u16).map(RegId).collect();
        let fp_args: Vec<_> = (args.len() as u16..(args.len() + fps.len()) as u16).map(RegId).collect();
        let abi = Abi {
            name: "test",
            stack_pointer: RegId(40),
            program_counter: None,
            stack_alignment: 8,
            entry_stack: None, open_call_flags: &[],
            call_return_stack_adjust: 0,
            call_stack_home: 0,
            pointer_width: ir_core::ast::Width::B64,
            pointer_displacement: arch_common::PointerDisplacement::Native,
            return_address: arch_common::ReturnAddress::None,
            literal_pool_address: None,
            code_pointer: arch_common::CodePointerKind::None,
            args: &args,
            results: &[],
            fp_args: &fp_args,
            fp_results: &[],
            arg_banks: layout,
            callee_saved: &[],
        };
        let names: Vec<_> = ints.iter().chain(fps).copied().collect();
        let args: Vec<_> = ordered_args(&abi, |r| prepared.contains(&names[usize::from(r.0)]))
            .into_iter().map(|r| names[usize::from(r.0)]).collect();
        assert_eq!(format!("({})", args.join(", ")), expected);
    }

    #[test]
    fn indexed_host_observation_depends_on_established_link_mode() {
        let mut row = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_machine().effects = ir_index::EffectFlags { trap: true, ..Default::default() };
            fixture
        };
        assert!(!indexed_host_observer(&row, None, true));
        row.edit_machine().effects.host_observer = true;
        row.edit_machine().effects.unknown_call = true;
        assert!(!indexed_host_observer(&row, None, true));
        row.edit_machine().effects.unknown_call = false;
        row.edit_machine().effects.arch_host_observer = true;
        row.edit_local().effects_mode = Some(ir_index::LinkModeEffects { bit: true, ..Default::default() });
        assert!(indexed_host_observer(&row, None, true));
        assert!(indexed_host_observer(&row, Some(false), true));
        assert!(!indexed_host_observer(&row, Some(true), true));
        row.edit_local().effects_mode = Some(ir_index::LinkModeEffects { bit: true, host_observer: true, arch_host_observer: true, ..Default::default() });
        assert!(indexed_host_observer(&row, Some(true), true));
        assert!(!indexed_host_observer(&row, Some(true), false));
    }

    #[test]
    fn win64_uses_only_prepared_integer_or_fp_slots() {
        let ints = ["rcx", "rdx", "r8", "r9"];
        let fps = ["xmm0", "xmm1", "xmm2", "xmm3"];
        for (prepared, expected) in [
            (&["r9", "xmm2", "rcx", "rdx"][..], "(rcx, rdx, xmm2, r9)"),
            (&["xmm1", "rcx"][..], "(rcx, xmm1)"),
            (&[][..], "()"),
        ] {
            check(ArgBankLayout::PositionalPaired, &ints, &fps, prepared, expected);
        }
    }

    #[test]
    fn sysv_banks_advance_independently() {
        check(ArgBankLayout::Independent, &["rdi", "rsi"], &["xmm0", "xmm1"],
            &["rsi", "rdi", "xmm0"], "(rdi, xmm0, rsi)");
    }

    #[test]
    fn o32_fp_bank_is_a_leading_prefix() {
        let ints = ["$a0", "$a1", "$a2", "$a3"];
        let fps = ["$f12", "$f14"];
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &fps, "($f12, $f14)");
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &["$a0", "$f12", "$f14"], "($f12, $f14, $a0)");
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &["$f14"], "($f14)");
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &["$f12", "$a1"], "($f12, $a1)");
        check(ArgBankLayout::LeadingFpPrefix, &ints, &fps, &["$f12", "$f14", "$a2"], "($f12, $f14, $a2)");
        let abi = Abi { args: &[RegId(0), RegId(1), RegId(2), RegId(3)],
            fp_args: &[RegId(4), RegId(5)], ..arch_common::abi::O32 };
        let args = [RegId(4), RegId(5), RegId(2)].map(|reg| CallArg {
            reg, assignment: None, entry: None, live_after: false,
        });
        assert!(args.iter().all(|arg| grouped_slot(&abi, &args, arg.reg).is_none()));
    }
}

