use super::cfg::{Cfg, index};
use crate::dossier::Input;
use super::predicate::{Guard, Match};
use ir_analysis::{discover::EdgeEvidence, effects::Effects, extract::destination};
use ir_core::{
    ast::*,
    memory::RegisterEffect,
    provenance::{Address, Provenance, Site, SourceInst},
};
use ir_index::SiteKind;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

#[derive(Clone, Copy)]
pub(super) struct Def<'a> {
    pub inst: &'a Inst,
    pub site: Site,
    pub lane: usize,
}

pub(super) struct Values<'a> {
    defs: HashMap<ValueId, Def<'a>>,
    widths: HashMap<ValueId, Width>,
}

impl<'a> Values<'a> {
    pub fn new(body: &'a Function) -> Self {
        let mut widths: HashMap<_, _> = body.params.iter().map(|b| (b.id, b.width)).collect();
        let mut defs = HashMap::new();
        for (n, block) in body.blocks.iter().enumerate() {
            widths.extend(block.params.iter().map(|b| (b.id, b.width)));
            for (i, inst) in block.insts.iter().enumerate() {
                for (lane, binding) in inst.results.iter().enumerate() {
                    widths.insert(binding.id, binding.width);
                    defs.insert(
                        binding.id,
                        Def {
                            inst,
                            site: Site::Inst(BlockId(n as u32), i),
                            lane,
                        },
                    );
                }
            }
        }
        Self { defs, widths }
    }

    pub fn def(&self, arg: &Operand) -> Option<Def<'a>> {
        self.defs.get(&value(arg)?).copied()
    }

    pub fn width(&self, arg: &Operand) -> Width {
        match arg {
            Operand::Imm(bits) => bits.width(),
            Operand::Value(id) => self.widths[id],
        }
    }

    pub fn bits<'b>(&self, arg: &'b Operand) -> Option<&'b Bits>
    where
        'a: 'b,
    {
        match arg {
            Operand::Imm(bits) => Some(bits),
            Operand::Value(_) => {
                let Op::Const(bits) = &self.def(arg)?.inst.op else {
                    return None;
                };
                Some(bits)
            }
        }
    }

    pub fn small(&self, arg: &Operand) -> Option<u64> {
        self.bits(arg)
            .filter(|b| b.width().bits() <= 64)
            .map(Bits::low_u64)
    }

    pub fn zero_side<'b>(&self, a: &'b Operand, b: &'b Operand) -> Option<&'b Operand> {
        if self.small(b) == Some(0) {
            Some(a)
        } else if self.small(a) == Some(0) {
            Some(b)
        } else {
            None
        }
    }

    pub fn base_offset<'b>(&self, arg: &'b Operand) -> Option<(&'b Operand, i64)>
    where
        'a: 'b,
    {
        let Def { inst, lane: 0, .. } = self.def(arg)? else {
            return None;
        };
        let (a, b) = match inst.args.as_slice() {
            [a, b] => (a, b),
            [a, b, carry] if matches!(inst.op, Op::Adc | Op::Sbb) && self.small(carry) == Some(0) => (a, b),
            _ => return None,
        };
        let signed = |o: &Operand| {
            let bits = self.width(o).bits();
            let shift = 64u16.checked_sub(bits)?;
            Some(((self.small(o)? << shift) as i64) >> shift)
        };
        if matches!(inst.op, Op::Binary(Binary::Add) | Op::Adc) {
            signed(b)
                .map(|k| (a, k))
                .or_else(|| signed(a).map(|k| (b, k)))
        } else if matches!(inst.op, Op::Binary(Binary::Sub) | Op::Sbb) {
            signed(b).map(|k| (a, k.wrapping_neg()))
        } else {
            None
        }
    }
}

pub(super) fn value(arg: &Operand) -> Option<ValueId> {
    match arg {
        Operand::Value(id) => Some(*id),
        Operand::Imm(_) => None,
    }
}

pub(super) fn term_operands(term: &Term) -> impl Iterator<Item = &Operand> {
    let (a, b, results) = match term {
        Term::BranchIf { cond, .. } => (Some(cond), None, [].as_slice()),
        Term::IndirectJump { context, target } | Term::Call { context, target, .. } =>
            (Some(context), Some(target), [].as_slice()),
        Term::Return(args) => (None, None, args.as_slice()),
        Term::Jump(_) | Term::TrapExit(_) => (None, None, [].as_slice()),
    };
    a.into_iter().chain(b).chain(results).chain(term.edges().flat_map(|edge| &edge.args))
}

pub(super) fn flag(input: &Input<'_>, reg: RegId, width: Width) -> u8 {
    if width != Width::B1 {
        return 0;
    }
    let name = input.supplements.reg_names.and_then(|lookup| lookup(reg));
    // Use the lifter's architectural register names, never positional IDs.
    match (input.isa, name) {
        ("x86", Some("cf")) | ("gba" | "arm" | "thumb", Some("c")) => 1,
        ("x86", Some("zf")) | ("gba" | "arm" | "thumb", Some("z")) => 2,
        ("x86", Some("sf")) | ("gba" | "arm" | "thumb", Some("n")) => 4,
        ("x86", Some("of")) | ("gba" | "arm" | "thumb", Some("v")) => 8,
        ("x86", Some("pf")) => 16,
        ("x86", Some("af")) => 32,
        _ => 0,
    }
}

const ALL_FLAGS: u8 = 63;

#[derive(Clone, Copy, Default)]
struct Transfer {
    reads: u8,
    kills: u8,
}

impl Transfer {
    const OPAQUE: Self = Self { reads: ALL_FLAGS, kills: 0 };

    fn before(self, after: u8) -> u8 {
        self.reads | (after & !self.kills)
    }

    fn then(self, next: Self) -> Self {
        Self { reads: self.before(next.reads), kills: self.kills | next.kills }
    }
}

fn inst_transfer(input: &Input<'_>, inst: &Inst) -> Transfer {
    if let Op::ReadReg(r, w) = inst.op {
        Transfer { reads: flag(input, r, w), kills: 0 }
    } else if let Op::WriteReg(r, w) = inst.op {
        Transfer { reads: 0, kills: flag(input, r, w) }
    } else if input.memory.register_effect(&inst.op) != RegisterEffect::Preserve {
        Transfer::OPAQUE
    } else {
        Transfer::default()
    }
}

fn flag_mask(input: &Input<'_>, regs: &std::collections::BTreeSet<RegId>) -> u8 {
    regs.iter().fold(0, |m, &r| m | flag(input, r, Width::B1))
}


#[derive(Default)]
pub(super) struct CallFlagReads {
    host_observers: BTreeSet<Address>,
    local_observers: BTreeSet<Address>,
    host_call_sites: BTreeSet<(Address, BlockId)>,
}

impl CallFlagReads {
    pub fn new(input: &Input<'_>) -> Self {
        let candidates = candidate_call_targets(input);
        let (local_observers, host_observers) = host_observers(input, &candidates);
        let host_call_sites = candidates.into_iter().filter_map(|(site, targets)| {
            targets.into_iter().any(|target| host_observers.contains(&target)).then_some(site)
        }).collect();
        Self { local_observers, host_observers, host_call_sites }
    }

    pub fn observes_host(&self, entry: Address) -> bool {
        self.local_observers.contains(&entry) || self.host_observers.contains(&entry)
    }

    pub fn observes_call(&self, entry: Address, block: BlockId, target: Option<Address>) -> bool {
        self.host_call_sites.contains(&(entry, block))
            || target.is_some_and(|target| self.host_observers.contains(&target))
    }
}

type CallTargets = BTreeMap<(Address, BlockId), Vec<Address>>;

fn call_target(input: &Input<'_>, entry: Address, block: BlockId, term: &Term) -> Option<Address> {
    destination(term).or_else(|| input.analysis.calls.get(&(entry, block)).and_then(|call| call.target))
}

fn term_bundle(provenance: Option<&Provenance>, site: Site) -> &[SourceInst] {
    provenance.and_then(|p| p.get(&site)).map_or(&[], |bundle| bundle.as_ref())
}

fn candidate_call_targets(input: &Input<'_>) -> CallTargets {
    let mut discovery = BTreeMap::<_, Vec<_>>::new();
    let mut unsourced_discovery = BTreeMap::<_, Vec<_>>::new();
    for edge in input.discovery.edges() {
        let Some(site @ Site::Term(block)) = edge.analysis_site else { continue; };
        if edge.evidence == EdgeEvidence::ObservedReturn
            || !input.discovery.functions.get(&edge.function)
                .and_then(|body| body.blocks.get(index(block)))
                .is_some_and(|b| matches!(b.term, Term::Call { .. }) && destination(&b.term).is_none())
        {
            continue;
        }
        let bundle = term_bundle(input.discovery.provenance.get(&edge.function), site);
        if bundle.is_empty() {
            unsourced_discovery.entry(edge.function).or_default().push(edge.target);
        } else {
            for inst in bundle {
                discovery.entry((edge.function, inst.address)).or_default().push(edge.target);
            }
        }
    }
    let mut candidates = BTreeMap::new();
    for (&entry, body) in input.functions {
        let provenance = input.provenance.get(&entry);
        // Snapshot machine sites do not describe replacement bodies.
        let snapshot = input.supplements.index.filter(|_| {
            !input.discovery.is_declared(entry) && !input.discovery.is_proved_receipt(entry)
        });
        let row = snapshot.and_then(|idx| idx.summary(entry));
        let sites = row.and_then(|row| row.indirect_sites.as_deref()).unwrap_or_default();
        let unsourced = unsourced_discovery.get(&entry).map_or(&[][..], Vec::as_slice);
        for (n, b) in body.blocks.iter().enumerate() {
            if !matches!(b.term, Term::Call { .. }) { continue; }
            let immediate = destination(&b.term).is_some();
            let block = BlockId(n as u32);
            let bundle = term_bundle(provenance, Site::Term(block));
            let recovered = bundle.iter().filter(|_| !immediate)
                .filter_map(|inst| discovery.get(&(entry, inst.address)))
                .flatten().copied();
            // Block-only evidence cannot identify a live call after CFG rewriting.
            // Keep the owner's possible targets on every compatible unsourced call.
            let unsourced = if !immediate && bundle.is_empty() { unsourced } else { &[] };
            let recorded = sites.iter().filter(|row| {
                (row.kind == SiteKind::TrampolineCall || !immediate && row.kind == SiteKind::ComputedCall)
                    && match row.source {
                        Some(pc) => bundle.iter().any(|inst| inst.address == pc.into()),
                        None => bundle.is_empty(),
                    }
            }).flat_map(|row| row.targets.iter().copied().map(Address::from));
            let indexed_edges = bundle.iter().flat_map(|inst| {
                let legacy = snapshot.filter(|_| immediate).into_iter()
                    .flat_map(move |idx| idx.indirect_at(entry, inst.address));
                let computed = snapshot.filter(|_| !immediate).into_iter()
                    .flat_map(move |idx| idx.call_candidates_at(entry, inst.address));
                legacy.chain(computed)
            }).chain(row.filter(|_| !immediate && bundle.is_empty()).into_iter().flat_map(|row| &row.calls))
                .map(|edge| edge.target.into());
            let mut targets: Vec<_> = recovered.chain(unsourced.iter().copied()).chain(recorded).chain(indexed_edges).collect();
            if !targets.is_empty() {
                targets.sort_unstable();
                targets.dedup();
                candidates.insert((entry, block), targets);
            }
        }
    }
    candidates
}

// Host callbacks can read registers and stack bytes that are not in the ABI inputs.
fn host_observers(input: &Input<'_>, candidates: &CallTargets) -> (BTreeSet<Address>, BTreeSet<Address>) {
    let mut callers = BTreeMap::<Address, Vec<Address>>::new();
    let mut observers = BTreeSet::new();
    let mut local = BTreeSet::new();
    let indexed = input.supplements.index;
    let mut snapshot_targets = BTreeSet::new();
    for (&entry, body) in input.functions {
        let frame = input.analysis.frames.get(&entry);
        let ranges = input.analysis.ranges.get(&entry);
        let cfg = std::cell::OnceCell::new();
        let values = std::cell::OnceCell::new();
        let provenance = input.provenance.get(&entry);
        let mut local_observer = false;
        let mut cross_call = false;
        for (n, block) in body.blocks.iter().enumerate() {
            let reachable = ranges.map_or_else(|| cfg.get_or_init(|| Cfg::new(body)).dominates(0, n),
                |ranges| ranges.reachable(BlockId(n as u32)));
            let id = BlockId(n as u32);
            if reachable && !(local_observer && cross_call) {
                let proved_alignment = matches!(block.term, Term::TrapExit(_)) && {
                    let cfg = cfg.get_or_init(|| Cfg::new(body));
                    let matcher = Match { values: values.get_or_init(|| Values::new(body)), body, cfg, input, entry };
                    matches!(cfg.pred[n].as_slice(), [p] if matches!(matcher.guard(*p),
                        Some((Guard::Alignment { proved: true, .. }, trap, _, _)) if trap.block == id))
                };
                if !proved_alignment {
                    // A lifted machine fault can observe its own frame, but is
                    // not evidence the callee can inspect its caller's private frame.
                    let explicit_trap = |site| !abi_elisions(input) || term_bundle(provenance, site).is_empty();
                    if matches!(block.term, Term::TrapExit(_)) {
                        local_observer = true;
                        cross_call |= explicit_trap(Site::Term(id));
                    }
                    for (i, inst) in block.insts.iter().enumerate() {
                        if let Op::Fp(fp) = inst.op {
                            let values = values.get_or_init(|| Values::new(body));
                            let invalid_mode = inst.args.last().filter(|mode| values.width(mode).bits() > 2)
                                .map(|mode| values.small(mode));
                            let observes = fp.policy.trap_subnormal
                                || invalid_mode.is_some_and(|mode| mode.is_none_or(|m| m > 3));
                            local_observer |= observes;
                            cross_call |= invalid_mode.flatten().is_some_and(|m| m > 3)
                                || !abi_elisions(input) && observes;
                        } else if input.memory.register_effect(&inst.op) != RegisterEffect::Preserve {
                            local_observer = true;
                            cross_call |= !matches!(inst.op, Op::Trap(_)) || explicit_trap(Site::Inst(id, i));
                        }
                    }
                }
            }
            let target = match &block.term {
                Term::Call { .. } => call_target(input, entry, id, &block.term),
                Term::IndirectJump { .. } if frame.is_some_and(|f| f.machine_returns.contains_key(&id)) => continue,
                Term::IndirectJump { context, target } => tail_target(input, entry, id, context, target),
                Term::TrapExit(_) => None,
                Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) => continue,
            };
            for target in target.into_iter().chain(candidates.get(&(entry, id)).into_iter().flatten().copied()) {
                let resident = input.functions.contains_key(&target);
                if !resident && indexed.is_some() {
                    snapshot_targets.insert(target);
                }
                if reachable && (resident || indexed.is_some()) {
                    callers.entry(target).or_default().push(entry);
                }
            }
        }
        if local_observer { local.insert(entry); }
        if cross_call { observers.insert(entry); }
    }
    // Visit each referenced snapshot-only body once, then propagate observations
    // through the combined graph, including cycles between live and indexed bodies.
    if let Some(index) = indexed {
        let mut work: Vec<_> = snapshot_targets.iter().copied().collect();
        while let Some(entry) = work.pop() {
            let Some(row) = index.summary(entry) else { continue; };
            let e = &row.effects;
            // Under the ABI premise, a callee's machine fault does not observe
            // the caller's private frame or volatile flags. Barriers and device
            // accesses remain observers; outside that premise traps do too.
            if e.barrier || e.device_read || e.device_write || (!abi_elisions(input) && e.trap) {
                observers.insert(entry);
                continue;
            }
            let sites = row.indirect_sites.iter().flatten().filter(|site| {
                matches!(site.kind, SiteKind::ComputedCall | SiteKind::TrampolineCall)
            });
            let targets = row.calls.iter().map(|edge| edge.target).chain(sites.flat_map(|site| site.targets.iter().copied()));
            for target in targets.map(Address::from) {
                callers.entry(target).or_default().push(entry);
                if !input.functions.contains_key(&target) && snapshot_targets.insert(target) {
                    work.push(target);
                }
            }
        }
    }
    let mut work: Vec<_> = observers.iter().copied().collect();
    while let Some(callee) = work.pop() {
        for &caller in callers.get(&callee).into_iter().flatten() {
            if observers.insert(caller) { work.push(caller); }
        }
    }
    (local, observers)
}

fn tail_target(input: &Input<'_>, entry: Address, id: BlockId, context: &Operand, target: &Operand) -> Option<Address> {
    let ranges = input.analysis.ranges.get(&entry);
    let constant = |arg: &Operand| match arg {
        Operand::Imm(bits) if bits.width().bits() <= 64 => Some(bits.low_u64()),
        Operand::Imm(_) => None,
        Operand::Value(_) => {
            let (lo, hi) = ranges?.operand(id, arg)?.unsigned()?;
            (lo == hi).then_some(lo)
        }
    };
    Some(Address { context: ContextId(u32::try_from(constant(context)?).ok()?), pc: constant(target)? })
}

fn call_transfer(
    input: &Input<'_>, effects: &BTreeMap<Address, Effects>, target: Option<Address>,
    reads: &CallFlagReads, site: Option<(Address, BlockId)>,
) -> Transfer {
    if site.map_or_else(|| target.is_some_and(|target| reads.host_observers.contains(&target)),
        |(entry, block)| reads.observes_call(entry, block, target))
    {
        return Transfer::OPAQUE;
    }
    if abi_elisions(input) {
        let reads = target.and_then(|target| effects.get(&target))
            .filter(|e| e.register_transfer_safe())
            .map_or(0, |e| flag_mask(input, &e.raw_register_inputs) | flag_mask(input, &e.register_inputs));
        return Transfer { reads, kills: ALL_FLAGS };
    }
    let mask = |regs| flag_mask(input, regs);
    let Some(e) = target.and_then(|target| effects.get(&target)) else {
        return Transfer::OPAQUE;
    };
    Transfer {
        reads: mask(&e.raw_register_inputs) | mask(&e.register_inputs),
        kills: if e.register_transfer_safe() { mask(&e.must_write_regs) } else { 0 },
    }
}

pub(super) fn abi_elisions(input: &Input<'_>) -> bool {
    input.frame == ir_analysis::frame::FrameContract::AbiPrivateLocals
        && input.memory == ir_core::memory::MemoryContract::Normal
}

/// Conservative return-observation masks for the supplied module. Each edge
/// carries only the output flags that can survive to the owner's caller.
pub(super) fn caller_flags(input: &Input<'_>, effects: &BTreeMap<Address, Effects>, reads: &CallFlagReads) -> BTreeMap<Address, u8> {
    if abi_elisions(input) {
        return BTreeMap::new();
    }
    let mut masks = BTreeMap::<Address, u8>::new();
    let mut all = 0;
    let mut edges = BTreeMap::<Address, Vec<(Option<Address>, u8)>>::new();
    for (&owner, body) in input.functions {
        if let Some(index) = input.supplements.index {
            let outputs = index.summary(owner).into_iter().flat_map(|row| row.outputs.iter().copied());
            let bits = outputs.chain(index.continuation_reads(owner))
                .fold(0, |m, r| m | flag(input, RegId(r), Width::B1));
            if bits != 0 { *masks.entry(owner).or_default() |= bits; }
        }
        let frame = input.analysis.frames.get(&owner);
        let provenance = input.provenance.get(&owner);
        let has_calls = body.blocks.iter().any(|b| matches!(b.term, Term::Call { .. }));
        let mut calls = Vec::new();
        let (mut transfers, mut exits) = (Vec::new(), Vec::new());
        let mut pred = if has_calls { vec![Vec::new(); body.blocks.len()] } else { Vec::new() };
        for (n, b) in body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            let (mut transfer, mut exit) = (Transfer::default(), 0);
            match &b.term {
                Term::Return(_) => exit = ALL_FLAGS,
                Term::IndirectJump { .. } if frame.is_some_and(|f| f.machine_returns.contains_key(&id)) => exit = ALL_FLAGS,
                Term::IndirectJump { context, target } => {
                    let target = tail_target(input, owner, id, context, target);
                    edges.entry(owner).or_default().push((target, ALL_FLAGS));
                    transfer = call_transfer(input, effects, target, reads, None);
                    exit = ALL_FLAGS;
                }
                Term::Call { continuation, .. } => {
                    let target = call_target(input, owner, id, &b.term);
                    transfer = call_transfer(input, effects, target, reads, Some((owner, id)));
                    let continuation_id = continuation.block;
                    let resume = &body.blocks[index(continuation_id)];
                    let linked_tail = resume.insts.is_empty()
                        && matches!(&resume.term, Term::Return(values) if values.is_empty())
                        && provenance.and_then(|p| p.get(&Site::Term(id)))
                            .is_some_and(|bundle| provenance.and_then(|p| p.get(&Site::Term(continuation_id))) == Some(bundle));
                    calls.push((target, index(continuation_id), linked_tail));
                }
                Term::TrapExit(_) => transfer = Transfer::OPAQUE,
                Term::Jump(_) | Term::BranchIf { .. } => {}
            }
            if has_calls {
                for edge in b.term.edges() { pred[index(edge.block)].push(n); }
                transfers.push(b.insts.iter().rev().fold(transfer, |acc, inst| {
                    inst_transfer(input, inst).then(acc)
                }));
                exits.push(exit);
            }
        }
        if calls.is_empty() { continue; }

        // Track local reads and values that can reach a return separately.
        // A subsequent call can read a flag and can also definitely kill it.
        let mut live = vec![(0, 0); body.blocks.len()];
        let mut queued = vec![true; live.len()];
        let mut work: VecDeque<_> = (0..live.len()).rev().collect();
        while let Some(n) = work.pop_front() {
            queued[n] = false;
            let (reads, passes) = body.blocks[n].term.edges().fold((0, exits[n]), |(r, p), edge| {
                let (next_reads, next_passes) = live[index(edge.block)];
                (r | next_reads, p | next_passes)
            });
            let transfer = transfers[n];
            let before = (transfer.before(reads), passes & !transfer.kills);
            if before == live[n] { continue; }
            live[n] = before;
            for &p in &pred[n] {
                if !std::mem::replace(&mut queued[p], true) { work.push_back(p); }
            }
        }
        for (target, continuation, linked_tail) in calls {
            let (observed, passes) = if linked_tail { (0, ALL_FLAGS) } else { live[continuation] };
            // Inferred call outputs are possible writes, not evidence that
            // the caller actually observes them.
            if passes != 0 { edges.entry(owner).or_default().push((target, passes)); }
            if observed != 0 {
                if let Some(target) = target { *masks.entry(target).or_default() |= observed; }
                else { all |= observed; }
            }
        }
    }
    let mut work: VecDeque<_> = masks.keys().copied().collect();
    while let Some(owner) = work.pop_front() {
        let bits = masks[&owner] & !all;
        if bits == 0 { continue; }
        for &(target, passes) in edges.get(&owner).into_iter().flatten() {
            let carried = bits & passes;
            if carried == 0 { continue; }
            if let Some(target) = target {
                let mask = masks.entry(target).or_default();
                if carried & !*mask != 0 {
                    *mask |= carried;
                    work.push_back(target);
                }
            } else {
                all |= carried;
            }
        }
    }
    if all != 0 {
        for &entry in input.functions.keys() { *masks.entry(entry).or_default() |= all; }
    }
    masks
}

#[derive(Clone, Copy)]
pub(super) struct FlagObservations<'a> {
    pub callers: u8,
    pub reads: &'a CallFlagReads,
}

pub(super) fn flag_writes(
    body: &Function,
    input: &Input<'_>,
    cfg: &Cfg,
    effects: &BTreeMap<Address, Effects>,
    entry: Address,
    observations: FlagObservations<'_>,
    hidden: &[bool],
) -> Vec<Vec<bool>> {
    let pass = Transfer::default();
    let abi_return = Transfer {
        reads: input
            .abi
            .all_result_registers()
            .chain(input.abi.callee_saved.iter().copied())
            .fold(observations.callers, |m, r| m | flag(input, r, Width::B1)),
        kills: 0,
    };
    let abi_return = if abi_elisions(input) { pass } else { abi_return };
    let inst_transfer = |inst: &Inst| inst_transfer(input, inst);
    let terms: Vec<_> = body
        .blocks
        .iter()
        .enumerate()
        .map(|(n, b)| if hidden[n] { pass } else { match b.term {
            Term::Jump(_) | Term::BranchIf { .. } => pass,
            Term::Return(_) => abi_return,
            Term::IndirectJump { .. }
                if input.analysis.frames.get(&entry).is_some_and(|frame| {
                    frame.machine_returns.contains_key(&BlockId(n as u32))
                }) =>
            {
                abi_return
            }
            Term::Call { .. } => {
                let id = BlockId(n as u32);
                call_transfer(input, effects, call_target(input, entry, id, &b.term), observations.reads, Some((entry, id)))
            }
            Term::IndirectJump { .. } | Term::TrapExit(_) => Transfer::OPAQUE,
        }})
        .collect();
    let transfers: Vec<_> = body
        .blocks
        .iter()
        .zip(&terms).zip(hidden)
        .map(|((b, &term), &hidden)| {
            if hidden { term } else {
                b.insts.iter().rev().fold(term, |acc, inst| inst_transfer(inst).then(acc))
            }
        })
        .collect();
    let successors = |n: usize, live: &[u8]| {
        body.blocks[n]
            .term
            .edges()
            .fold(0, |m, e| m | live[index(e.block)])
    };
    // Keep an incoming flag when an infinite path can leave it unoverwritten.
    // Only a must-overwrite or a closed ABI exit discharges that obligation.
    let mut live = vec![ALL_FLAGS; body.blocks.len()];
    let mut queued = vec![true; live.len()];
    let mut work: VecDeque<_> = (0..live.len()).rev().collect();
    while let Some(n) = work.pop_front() {
        queued[n] = false;
        let before = transfers[n].before(successors(n, &live));
        if before == live[n] {
            continue;
        }
        live[n] = before;
        for &p in &cfg.pred[n] {
            if !std::mem::replace(&mut queued[p], true) {
                work.push_back(p);
            }
        }
    }
    body.blocks
        .iter()
        .enumerate()
        .map(|(n, b)| {
            if hidden[n] { return vec![true; b.insts.len()]; }
            let mut after = terms[n].before(successors(n, &live));
            let mut dead = vec![false; b.insts.len()];
            for (i, inst) in b.insts.iter().enumerate().rev() {
                let transfer = inst_transfer(inst);
                dead[i] = transfer.kills != 0 && after & transfer.kills == 0;
                after = transfer.before(after);
            }
            dead
        })
        .collect()
}

/// Mark block parameters that feed an emitted operation, including uses
/// through chains and cycles of parallel edge bindings.
pub(super) fn live_params(
    body: &Function, dead: &[Vec<bool>], rendered: &[Vec<&Operand>],
) -> HashSet<ValueId> {
    let mut incoming = vec![Vec::new(); body.blocks.len()];
    let mut params = HashMap::new();
    for (n, b) in body.blocks.iter().enumerate() {
        for (i, p) in b.params.iter().enumerate() { params.insert(p.id, (n, i)); }
        for edge in b.term.edges() { incoming[index(edge.block)].push(edge); }
    }
    if params.is_empty() { return HashSet::new(); }
    let mut work = Vec::new();
    for (n, b) in body.blocks.iter().enumerate() {
        for (inst, &dead) in b.insts.iter().zip(&dead[n]) {
            if !dead { work.extend(inst.args.iter().filter_map(value)); }
        }
        work.extend(rendered[n].iter().copied().filter_map(value));
    }
    let mut live = HashSet::new();
    while let Some(id) = work.pop() {
        if let Some(&(n, i)) = params.get(&id) && live.insert(id) {
            work.extend(incoming[n].iter().filter_map(|edge| value(&edge.args[i])));
        }
    }
    live
}

pub(super) fn x86_flag_input_elisions(input: &Input<'_>) -> bool {
    abi_elisions(input) && input.isa == "x86"
}

/// The x86 lifter reserves input channel 0, bv16, for undefined flags
/// (distinct from its undefined data-result channel). Do not apply that
/// namespace to substituted contract bodies.
pub(super) fn undefined_flags(input: &Input<'_>, entry: Address, op: &Op) -> bool {
    x86_flag_input_elisions(input)
        && !input.discovery.is_declared(entry) && !input.discovery.is_proved_receipt(entry)
        && matches!(op, Op::ReadInput(0, Width::B16))
}

/// Peel the original def-use graph backwards from dead flag writes. A
/// projection joins the proof only after every use has joined it; uses in
/// original edge bindings or terminators never do.
fn flag_only_inputs(
    body: &Function, values: &Values<'_>, dead: &[Vec<bool>],
    flag_input: impl Fn(Def<'_>) -> bool, flag_write: impl Fn(RegId, Width) -> bool,
) -> HashSet<Site> {
    let projection = |op: &Op| matches!(op, Op::Extract { .. } | Op::Trunc(_));
    let mut pending = HashMap::<ValueId, usize>::new();
    let mut work = Vec::new();
    for (n, b) in body.blocks.iter().enumerate() {
        for (i, inst) in b.insts.iter().enumerate() {
            for id in inst.args.iter().filter_map(value) {
                *pending.entry(id).or_default() += 1;
            }
            if dead[n][i] && matches!(inst.op, Op::WriteReg(r, Width::B1) if flag_write(r, Width::B1)) {
                work.extend(&inst.args);
            }
        }
        for id in term_operands(&b.term).filter_map(value) {
            *pending.entry(id).or_default() += 1;
        }
    }
    let mut inputs = HashSet::new();
    while let Some(arg) = work.pop() {
        let Some(id) = value(arg) else { continue; };
        let Some(remaining) = pending.get_mut(&id) else { continue; };
        *remaining -= 1;
        if *remaining != 0 { continue; }
        let Some(def) = values.def(arg) else { continue; };
        if projection(&def.inst.op) {
            work.extend(&def.inst.args);
        } else if flag_input(def) {
            inputs.insert(def.site);
        }
    }
    inputs
}

/// Remove total producers that feed only omitted statements or replaced operands.
/// Memory and input reads stay unless separately discharged by a specific proof.
pub(super) fn elide_producers<'a>(
    body: &'a Function,
    values: &Values<'a>,
    dead: &mut [Vec<bool>],
    rendered: &[Vec<&'a Operand>],
    removable_read: impl Fn(Def<'_>) -> bool,
    flag_input: impl Fn(Def<'_>) -> bool,
    flag_write: impl Fn(RegId, Width) -> bool,
) {
    let mut uses = HashMap::<_, usize>::new();
    let flag_inputs = flag_only_inputs(body, values, dead, flag_input, flag_write);
    let mut add = |arg: &Operand| {
        if let Some(id) = value(arg) {
            *uses.entry(id).or_default() += 1;
        }
    };
    let mut work = Vec::new();
    for (n, block) in body.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            if dead[n][i] {
                work.extend(&inst.args);
            } else {
                inst.args.iter().for_each(&mut add);
            }
        }
        work.extend(term_operands(&block.term));
        rendered[n].iter().copied().for_each(&mut add);
    }
    while let Some(arg) = work.pop() {
        let Some(def) = values.def(arg) else { continue };
        let Site::Inst(block, i) = def.site else {
            unreachable!()
        };
        if dead[index(block)][i]
            || !(def.inst.op.is_total_pure() || removable_read(def) || flag_inputs.contains(&def.site))
            || def
                .inst
                .results
                .iter()
                .any(|b| uses.get(&b.id).is_some_and(|&n| n != 0))
        {
            continue;
        }
        dead[index(block)][i] = true;
        for arg in &def.inst.args {
            if let Some(count) = value(arg).and_then(|id| uses.get_mut(&id)) {
                *count -= 1;
            }
        }
        work.extend(&def.inst.args);
    }
    for (n, b) in body.blocks.iter().enumerate() {
        for (i, inst) in b.insts.iter().enumerate() {
            if matches!(inst.op, Op::ReadReg(..))
                && inst.results.iter().all(|binding| uses.get(&binding.id).copied().unwrap_or(0) == 0)
            {
                dead[n][i] = true;
            }
        }
    }
}

/// A read's exact reaching register value through a single-predecessor chain.
/// Do not cross a call, host clobber, or join without a register equality proof.
pub(super) fn reaching<'a>(
    input: &Input<'_>,
    body: &'a Function,
    cfg: &Cfg,
    site: Site,
    reg: RegId,
    width: Width,
) -> Option<&'a Operand> {
    let Site::Inst(block, mut end) = site else {
        return None;
    };
    let mut n = index(block);
    for _ in 0..body.blocks.len() {
        for inst in body.blocks[n].insts[..end].iter().rev() {
            if let Op::WriteReg(r, w) = inst.op
                && r == reg
            {
                return (w == width).then(|| &inst.args[0]);
            }
            if input.memory.register_effect(&inst.op) == RegisterEffect::Clobber {
                return None;
            }
        }
        if n == 0 {
            return None;
        }
        let &[p] = cfg.pred[n].as_slice() else {
            return None;
        };
        if matches!(body.blocks[p].term, Term::Call { .. }) {
            return None;
        }
        n = p;
        end = body.blocks[n].insts.len();
    }
    None
}

/// Whether a snapshot read captures the function's entry register value.
pub(super) fn entry_read(
    input: &Input<'_>,
    body: &Function,
    cfg: &Cfg,
    site: Site,
    reg: RegId,
) -> bool {
    entry_read_through(input, body, cfg, site, reg, |_, _| false)
}

pub(super) fn entry_read_through(
    input: &Input<'_>, body: &Function, cfg: &Cfg, site: Site, reg: RegId,
    preserves: impl Fn(BlockId, &Term) -> bool,
) -> bool {
    let Site::Inst(block, mut end) = site else {
        return false;
    };
    let mut n = index(block);
    for _ in 0..body.blocks.len() {
        if body.blocks[n].insts[..end].iter().any(|inst| {
            matches!(inst.op, Op::WriteReg(r, _) if r == reg)
                || input.memory.register_effect(&inst.op) == RegisterEffect::Clobber
        }) {
            return false;
        }
        if n == 0 {
            return cfg.pred[0].is_empty();
        }
        let &[p] = cfg.pred[n].as_slice() else {
            return false;
        };
        let term = &body.blocks[p].term;
        if matches!(term, Term::Call { .. }) && !preserves(BlockId(p as u32), term) {
            return false;
        }
        n = p;
        end = body.blocks[n].insts.len();
    }
    false
}

/// Prove a capture remains current at a use along a single-predecessor
/// corridor. Joins and unknown clobbers deliberately fail closed.
pub(super) fn unchanged_between(
    body: &Function,
    cfg: &Cfg,
    from: Site,
    to: Site,
    clobbers: impl Fn(&Op) -> bool,
    call_clobbers: impl Fn(&Term) -> bool,
) -> bool {
    let Site::Inst(start, i) = from else {
        return false;
    };
    let (b, mut end) = match to {
        Site::Inst(b, i) => (b, i),
        Site::Term(b) => (b, body.blocks[index(b)].insts.len()),
    };
    let mut n = index(b);
    for _ in 0..body.blocks.len() {
        let first = if n == index(start) { i + 1 } else { 0 };
        if first > end
            || body.blocks[n].insts[first..end]
                .iter()
                .any(|inst| clobbers(&inst.op))
        {
            return false;
        }
        if n == index(start) {
            return true;
        }
        if n == 0 {
            return false;
        }
        let &[p] = cfg.pred[n].as_slice() else {
            return false;
        };
        if matches!(body.blocks[p].term, Term::Call { .. }) && call_clobbers(&body.blocks[p].term) {
            return false;
        }
        n = p;
        end = body.blocks[n].insts.len();
    }
    false
}

pub(super) fn register_unchanged(
    input: &Input<'_>,
    body: &Function,
    cfg: &Cfg,
    from: Site,
    to: Site,
    reg: RegId,
) -> bool {
    unchanged_between(
        body,
        cfg,
        from,
        to,
        |op| {
            matches!(*op, Op::WriteReg(r, _) if r == reg)
                || input.memory.register_effect(op) == RegisterEffect::Clobber
        },
        |term| {
            !destination(term).is_some_and(|callee| input.analysis.preserves_at_call(callee, reg))
        },
    )
}
