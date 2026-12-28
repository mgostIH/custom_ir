use super::status::StatusRegisterModel;
use super::cfg::{Cfg, index};
use crate::dossier::Input;
use super::predicate::{Guard, Match};
use ir_analysis::{discover::EdgeEvidence, effects::Effects, extract::destination};
use super::{calls::{self, CallArgs}, mechanics::verified_tails};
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

    /// Strip neutral or absorbing one-bit gates. Do not equate an
    /// arbitrary nonzero mask with all ones on wider words.
    pub fn boolean(&self, mut arg: &'a Operand) -> &'a Operand {
        for _ in 0..16 {
            let Some(Def { inst, lane: 0, .. }) = self.def(arg) else { break };
            let (Op::Binary(op @ (Binary::And | Binary::Or)), [a, b]) = (&inst.op, inst.args.as_slice()) else { break };
            if self.width(a) != Width::B1 { break; }
            let Some(next) = [(a, b), (b, a)].into_iter().find_map(|(k, x)| {
                let one = self.small(k)? == 1;
                Some(if one == (*op == Binary::And) { x } else { k })
            }) else { break };
            arg = next;
        }
        arg
    }

    pub fn zero_side<'b>(&self, a: &'b Operand, b: &'b Operand) -> Option<&'b Operand> {
        let zero = |arg: &Operand| self.bits(arg).is_some_and(|bits| {
            bits.as_biguint().map_or_else(|| bits.low_u64() == 0, |wide| wide.bits() == 0)
        });
        if zero(b) { Some(a) } else if zero(a) { Some(b) } else { None }
    }

    pub fn base_offset(&self, arg: &Operand) -> Option<(&'a Operand, i64)> {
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

    /// Walk SSA demands to status captures, transferring bit masks through
    /// exact projections and SSA block parameters (bounded monotone union).
    /// Returns `true` if the work budget was exhausted (caller must widen).
    fn fp_demands(
        &self,
        model: StatusRegisterModel,
        joins: &SsaJoins<'a>,
        work: &mut Vec<(&'a Operand, u64)>,
        demanded: &mut HashMap<ValueId, u64>,
        mut capture: impl FnMut(Def<'a>),
    ) -> bool {
        const MAX_STEPS: usize = 8192;
        let mut steps = 0usize;
        while let Some((arg, mask)) = work.pop() {
            steps += 1;
            if steps > MAX_STEPS {
                return true;
            }
            let Some(id) = value(arg) else { continue; };
            let width = self.width(arg).bits();
            let mask = if width < 64 { mask & ((1u64 << width) - 1) } else { mask };
            let old = demanded.entry(id).or_default();
            let new = mask & !*old;
            if new == 0 { continue; }
            *old |= new;
            if let Some(&(block, param_idx)) = joins.params.get(&id) {
                for edge in &joins.incoming[block] {
                    if let Some(incoming_arg) = edge.args.get(param_idx) {
                        work.push((incoming_arg, new));
                    }
                }
                continue;
            }
            let Some(def) = self.def(arg) else { continue; };
            let reads = match (&def.inst.op, def.inst.args.as_slice()) {
                (Op::ReadReg(r, _), []) if *r == model.reg => {
                    if new & model.status() != 0 { capture(def); }
                    true
                }
                (Op::Extract { lo, .. }, [a]) if self.width(a).bits() <= 64 => {
                    work.push((a, new << lo));
                    true
                }
                (Op::Trunc(_) | Op::ZExt(_), [a]) if self.width(a).bits() <= 64 && width <= 64 => {
                    work.push((a, new));
                    true
                }
                (Op::Concat, [high, low]) if width <= 64 => {
                    let shift = self.width(low).bits();
                    work.extend([(high, new >> shift), (low, new)]);
                    true
                }
                (Op::Binary(Binary::And | Binary::Or), [a, b]) if width <= 64 => {
                    let allowed = |constant: u64| {
                        if def.inst.op == Op::Binary(Binary::And) { constant } else { !constant }
                    };
                    work.extend([(a, new & self.small(b).map_or(u64::MAX, allowed)),
                        (b, new & self.small(a).map_or(u64::MAX, allowed))]);
                    true
                }
                _ => false,
            };
            if !reads { work.extend(def.inst.args.iter().map(|arg| (arg, u64::MAX))); }
        }
        false
    }
}

struct SsaJoins<'a> {
    params: HashMap<ValueId, (usize, usize)>,
    incoming: Vec<Vec<&'a Edge>>,
}

impl<'a> SsaJoins<'a> {
    fn build(body: &'a Function) -> Self {
        let mut params = HashMap::new();
        let mut incoming = vec![Vec::new(); body.blocks.len()];
        for (n, block) in body.blocks.iter().enumerate() {
            for (i, param) in block.params.iter().enumerate() {
                params.insert(param.id, (n, i));
            }
            for edge in block.term.edges() {
                incoming[index(edge.block)].push(edge);
            }
        }
        Self { params, incoming }
    }
}

pub(super) fn value(arg: &Operand) -> Option<ValueId> {
    match arg {
        Operand::Value(id) => Some(*id),
        Operand::Imm(_) => None,
    }
}

pub(super) fn term_non_edge_operands(term: &Term) -> impl Iterator<Item = &Operand> {
    let (a, b, results) = match term {
        Term::BranchIf { cond, .. } => (Some(cond), None, [].as_slice()),
        Term::IndirectJump { context, target } | Term::Call { context, target, .. } =>
            (Some(context), Some(target), [].as_slice()),
        Term::Return(args) => (None, None, args.as_slice()),
        Term::Jump(_) | Term::TrapExit(_) => (None, None, [].as_slice()),
    };
    a.into_iter().chain(b).chain(results)
}

pub(super) fn term_operands(term: &Term) -> impl Iterator<Item = &Operand> {
    term_non_edge_operands(term).chain(term.edges().flat_map(|edge| &edge.args))
}

pub(super) fn flag(input: &Input<'_>, reg: RegId, width: Width) -> u8 {
    StatusRegisterModel::for_register(input, reg, width).map_or(0, |model| model.flag_lane)
}

pub(super) fn fp_status_register(input: &Input<'_>, reg: RegId) -> bool {
    StatusRegisterModel::fp(input).is_some_and(|model| model.reg == reg)
}

const ALL_FLAGS: u8 = u8::MAX;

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

fn inst_transfer(input: &Input<'_>, values: &Values<'_>, inst: &Inst) -> Transfer {
    if let Op::ReadReg(r, w) = inst.op {
        Transfer { reads: flag(input, r, w), kills: 0 }
    } else if let Op::WriteReg(r, w) = inst.op {
        Transfer { reads: 0, kills: flag(input, r, w) }
    } else if observes_snapshot(input, values, inst) {
        Transfer::OPAQUE
    } else {
        Transfer::default()
    }
}

fn flag_mask(input: &Input<'_>, regs: &std::collections::BTreeSet<RegId>) -> u8 {
    regs.iter().fold(0, |m, &r| m | flag(input, r, Width::B1))
}


/// An explicit allowlist, not the complement of callee-saved. In
/// particular, O32 PIC calls can consume $t9 and $gp implicitly.
pub(super) fn scratch(input: &Input<'_>, reg: RegId) -> bool {
    let name = input.supplements.reg_names.and_then(|name| name(reg));
    matches!((input.isa, input.abi.name, name),
        // SysV r10 may carry a static chain, even at a direct call
        // whose nested callee was omitted from discovery.
        ("x86", "win64", Some("r10" | "r11"))
        | ("x86", "sysv", Some("r11"))
        | ("mips", "o32", Some("$t0" | "$t1" | "$t2" | "$t3" | "$t4" | "$t5" | "$t6" | "$t7" | "$t8"))
        | ("gba", "aapcs", Some("r12")))
}

pub(super) fn interwork_mode(input: &Input<'_>, reg: RegId) -> bool {
    matches!(input.abi.return_address, arch_common::ReturnAddress::Interwork { .. })
        && input.supplements.reg_names.and_then(|name| name(reg)) == Some("t")
}

#[derive(Default)]
pub(super) struct CallFlagReads {
    observations: Observations,
    candidates: CallTargets,
    adrift: BTreeMap<Address, Vec<bool>>,
    status_readers: BTreeMap<Address, Demand>,
    status_returns: BTreeMap<Address, Demand>,
    flag_returns: BTreeMap<Address, FlagReturns>,
    tails: BTreeMap<Address, Vec<bool>>,
    snapshots: BTreeMap<Address, HashSet<Site>>,
    indexed_writes: BTreeMap<Address, BTreeSet<RegId>>,
    pub semantic_ports: std::cell::RefCell<BTreeMap<Address, super::calls::SemanticPorts>>,
}

/// Blocks reachable after any call whose stack adjustment, register transfer,
/// or callee-saved base preservation is not established against `input.abi`.
fn adrift_frame_blocks(
    input: &Input<'_>,
    entry: Address,
    body: &Function,
    effects: &BTreeMap<Address, Effects>,
    candidates: &CallTargets,
) -> Option<Vec<bool>> {
    input.analysis.frames.get(&entry)?;
    let abi = input.abi;
    let mut work: Vec<_> = input.analysis.unmodeled_calls
        .range((entry, BlockId(0))..=(entry, BlockId(u32::MAX)))
        .flat_map(|&(_, block)| body.blocks[index(block)].term.edges().map(|edge| index(edge.block)))
        .collect();
    let expected = i64::from(abi.call_return_stack_adjust);
    // Frame recovery also carries stack addresses in callee-saved
    // registers. A correct SP delta alone cannot protect those facts.
    let clobbers_base = |target| abi.callee_saved.iter().copied().any(|reg| {
        reg != abi.stack_pointer && !input.analysis.preserves_at_call(target, reg)
    });
    for (n, block) in body.blocks.iter().enumerate() {
        if !matches!(block.term, Term::Call { .. }) { continue; }
        let id = BlockId(n as u32);
        let delta = input.analysis.calls.get(&(entry, id)).and_then(ir_analysis::CallInfo::return_stack_delta);
        let resident = call_target(input, entry, id, &block.term)
            .filter(|target| input.functions.contains_key(target));
        let candidate_adrift = candidates.get(&(entry, id)).into_iter().flatten().copied()
            .filter(|target| input.functions.contains_key(target))
            .any(|target| {
                !effects.get(&target).is_some_and(Effects::register_transfer_safe)
                    || input.analysis.return_stack_delta(target) != Some(expected)
                    || clobbers_base(target)
            });
        if candidate_adrift || delta.map_or(resident.is_some(), |delta| delta != expected)
            || resident.is_some_and(clobbers_base)
        {
            work.extend(block.term.edges().map(|edge| index(edge.block)));
        }
    }
    if work.is_empty() { return None; }
    let mut adrift = vec![false; body.blocks.len()];
    while let Some(n) = work.pop() {
        if !std::mem::replace(&mut adrift[n], true) {
            work.extend(body.blocks[n].term.edges().map(|edge| index(edge.block)));
        }
    }
    Some(adrift)
}

impl CallFlagReads {
    pub fn new(input: &Input<'_>, effects: &BTreeMap<Address, Effects>) -> Self {
        let candidates = candidate_call_targets(input);
        let adrift: BTreeMap<Address, Vec<bool>> = input.functions.iter().filter_map(|(&entry, body)| {
            Some((entry, adrift_frame_blocks(input, entry, body, effects, &candidates)?))
        }).collect();
        let observations = call_observations(input, &candidates, effects, &adrift);
        let status_readers = fp_status_readers(input, &candidates, &adrift);
        let snapshots = input.functions.iter().map(|(&entry, body)| {
            let values = Values::new(body);
            let cfg = std::cell::OnceCell::new();
            let block_adrift = adrift.get(&entry).map(Vec::as_slice);
            let mut sites = HashSet::new();
            for (n, b) in body.blocks.iter().enumerate() {
                let id = BlockId(n as u32);
                let trap_exit = matches!(b.term, Term::TrapExit(_));
                let explicit_exit = trap_exit && terminal_snapshot(&Match {
                    input, entry, body, values: &values, cfg: cfg.get_or_init(|| Cfg::new(body)), adrift: block_adrift,
                }, n);
                if explicit_exit { sites.insert(Site::Term(id)); }
                // A guard spelling does not remove its callback.
                if trap_exit && !explicit_exit && cfg.get().is_some_and(|cfg| {
                    let matcher = Match { input, entry, body, values: &values, cfg, adrift: block_adrift };
                    omitted_trap_arm(&matcher, n)
                }) { continue; }
                sites.extend(b.insts.iter().enumerate().filter_map(|(i, inst)| {
                    observes_snapshot(input, &values, inst).then_some(Site::Inst(id, i))
                }));
            }
            (entry, sites)
        }).collect();
        let tails = input.functions.iter().filter(|(_, body)| body.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })))
            .filter_map(|(&entry, body)| {
                let tails = verified_tails(input, entry, body, &Cfg::new(body), &Values::new(body));
                tails.iter().any(|&tail| tail).then_some((entry, tails))
            }).collect();
        let indexed_writes = transitive_indexed_writes(input, &candidates, &tails);
        let mut reads = Self {
            observations, candidates, adrift, status_readers, status_returns: BTreeMap::new(), tails,
            flag_returns: BTreeMap::new(), snapshots, indexed_writes, semantic_ports: Default::default(),
        };
        reads.status_returns = fp_register(input).map_or_else(BTreeMap::new, |reg| {
            observed_register_returns(input, effects, &reads, reg, Some(&reads.status_readers))
        });
        reads.flag_returns = caller_flags(input, effects, &reads);
        reads
    }

    pub fn adrift(&self, owner: Address) -> Option<&[bool]> {
        self.adrift.get(&owner).map(Vec::as_slice)
    }

    pub fn tails(&self, owner: Address) -> &[bool] {
        self.tails.get(&owner).map_or(&[], Vec::as_slice)
    }

    fn tail_candidates(&self, owner: Address, block: BlockId) -> &[Address] {
        if self.tails(owner).get(index(block)) == Some(&true) {
            self.candidates.get(&(owner, block)).map_or(&[], Vec::as_slice)
        } else { &[] }
    }

    pub fn indexed_writes(&self, callee: Address) -> impl Iterator<Item = RegId> + '_ {
        self.indexed_writes.get(&callee).into_iter().flatten().copied()
    }

    pub fn candidates_at(&self, owner: Address, block: BlockId) -> impl Iterator<Item = Address> + '_ {
        self.candidates.get(&(owner, block)).into_iter().flatten().copied()
    }

    pub fn forwarded_inputs(&self, callee: Address) -> impl Iterator<Item = RegId> + '_ {
        self.observations.forwarded_inputs.get(&callee).into_iter().flatten().copied()
    }

    fn inputs<'a>(&'a self, input: &'a Input<'_>, effects: &'a BTreeMap<Address, Effects>,
        owner: Address, block: BlockId, target: Option<Address>) -> impl Iterator<Item = RegId> + 'a
    {
        target.into_iter().map(|addr| (addr, false))
            .chain(self.candidates.get(&(owner, block)).into_iter().flatten().copied().map(|addr| (addr, true)))
            .flat_map(move |(callee, candidate)| {
                effects.get(&callee).into_iter().flat_map(move |e| {
                    e.register_inputs.union(&e.raw_register_inputs).copied()
                        .filter(move |&reg| !(candidate && calls::live_candidate_save(input, e, reg)))
                }).chain(super::calls::indexed_callee(input, callee).filter(|_| !input.functions.contains_key(&callee))
                    .into_iter().flat_map(move |row| indexed_observed_inputs(input, row)
                        .filter(move |&reg| !(candidate && calls::indexed_candidate_save(input, row, reg)))))
                    .chain(self.forwarded_inputs(callee))
            })
    }

    // All candidate sources can demand a fetch or scratch commit, even
    // when the evidence is not strong enough to print an argument port.
    pub fn implicit_inputs<'a>(&'a self, input: &'a Input<'_>, effects: &'a BTreeMap<Address, Effects>,
        owner: Address, block: BlockId, target: Option<Address>,
    ) -> impl Iterator<Item = RegId> + 'a {
        self.inputs(input, effects, owner, block, target)
            .filter(move |&reg| Some(reg) == input.abi.program_counter || scratch(input, reg))
    }

    pub fn retains_state(&self, entry: Address) -> bool {
        self.observations.local.contains(&entry) || self.observations.functions.contains_key(&entry)
    }

    pub fn observation(&self, entry: Address, block: BlockId, target: Option<Address>) -> Observation {
        let direct = target.and_then(|addr| self.observations.functions.get(&addr)).copied().unwrap_or_default();
        direct.max(self.observations.sites.get(&(entry, block)).copied().unwrap_or_default())
    }

    pub fn direct_host(&self, entry: Address, block: BlockId, target: Option<Address>) -> bool {
        self.observations.direct_host_sites.contains(&(entry, block))
            || target.is_some_and(|addr| self.observations.witnessed_host_functions.contains(&addr))
    }

    fn observes_call(&self, entry: Address, block: BlockId, target: Option<Address>) -> bool {
        self.observation(entry, block, target).retains_state()
    }

    pub fn observes_at(&self, owner: Address, site: Site) -> bool {
        self.snapshots.get(&owner).is_some_and(|sites| sites.contains(&site))
    }

    pub fn hidden_callback(&self, owner: Address, block: BlockId, insts: &[Inst]) -> bool {
        insts.iter().enumerate().any(|(i, inst)| matches!(inst.op, Op::Trap(_))
            && self.observes_at(owner, Site::Inst(block, i)))
    }

    pub fn observes_fp_status(&self, owner: Address, block: BlockId, callee: Option<Address>) -> bool {
        callee.is_some_and(|callee| self.status_readers.contains_key(&callee))
            || self.candidates_at(owner, block).any(|target| self.status_readers.contains_key(&target))
    }

    pub fn witnesses_fp_status(&self, callee: Address) -> bool {
        self.status_readers.get(&callee) == Some(&Demand::Witnessed)
    }

    pub fn observes_fp_return(&self, owner: Address) -> bool {
        self.status_returns.contains_key(&owner)
    }

    pub fn flags_at_return(&self, owner: Address) -> FlagReturns {
        self.flag_returns.get(&owner).copied().unwrap_or_default()
    }

    pub fn register_returns(&self, input: &Input<'_>, effects: &BTreeMap<Address, Effects>) -> BTreeMap<Address, RegisterReturns> {
        // A PC commit need not be the destination of the transfer. Likewise
        // a link/interwork return can expose the restored SP to its caller.
        let tracked = |reg| reg != input.abi.stack_pointer || matches!(input.abi.return_address,
            arch_common::ReturnAddress::Link { .. } | arch_common::ReturnAddress::Interwork { .. });
        let mut regs: BTreeMap<_, _> = input.functions.values().flat_map(|f| &f.blocks).flat_map(|b| &b.insts)
            .filter_map(|inst| {
                if let Op::ReadReg(reg, width) = inst.op {
                    return tracked(reg).then_some((reg, width));
                }
                // An opaque continuation jump observes the reaching PC even
                // if the module has no explicit PC reads or host callbacks.
                let Op::WriteReg(reg, width) = inst.op else { return None };
                (Some(reg) == input.abi.program_counter || scratch(input, reg)).then_some((reg, width))
            }).collect();
        let mut host_snapshot = false;
        for (&entry, body) in input.functions {
            for (n, b) in body.blocks.iter().enumerate() {
                if !matches!(b.term, Term::Call { .. }) && self.tails(entry).get(n) != Some(&true) { continue; }
                let id = BlockId(n as u32);
                let target = call_target(input, entry, id, &b.term);
                host_snapshot |= self.observes_call(entry, id, target);
                for reg in self.inputs(input, effects, entry, id, target) {
                    if tracked(reg) { regs.entry(reg).or_insert(Width::B1); }
                }
            }
        }
        if host_snapshot || self.snapshots.values().any(|sites| !sites.is_empty()) {
            for reg in effects.values().flat_map(|e| e.register_outputs.iter().copied())
                .chain(self.indexed_writes.values().flatten().copied())
            {
                if tracked(reg) { regs.entry(reg).or_insert(Width::B1); }
            }
        }
        let mut returns = BTreeMap::<_, RegisterReturns>::new();
        // Snapshot reads can include implicit ABI outputs. A PC or mode
        // demand can retain a commit, never establish a result witness.
        if let Some(snapshot) = input.supplements.index {
            for &entry in input.functions.keys() {
                for reg in snapshot.continuation_reads(entry).map(RegId) {
                    if Some(reg) == input.abi.program_counter || interwork_mode(input, reg) || scratch(input, reg) {
                        regs.entry(reg).or_insert(Width::B1);
                    } else if !abi_elisions(input) && flag(input, reg, Width::B1) == 0 && !fp_status_register(input, reg)
                        && reg != input.abi.stack_pointer
                    {
                        returns.entry(entry).or_default().insert(reg, Demand::Possible);
                    }
                }
            }
        }
        for (reg, width) in regs {
            let mask = flag(input, reg, width);
            if mask != 0 {
                for (&entry, &live) in &self.flag_returns {
                    if live.possible & mask != 0 {
                        let demand = if live.witnessed & mask != 0 { Demand::Witnessed } else { Demand::Possible };
                        returns.entry(entry).or_default().insert(reg, demand);
                    }
                }
            } else {
                let lanes;
                let observed = if fp_status_register(input, reg) { &self.status_returns } else {
                    lanes = observed_register_returns(input, effects, self, reg, None);
                    &lanes
                };
                for (&entry, &demand) in observed {
                    if input.functions.contains_key(&entry) { returns.entry(entry).or_default().insert(reg, demand); }
                }
            }
        }
        returns
    }
}

// Only closed snapshot rows supply may-writes. Propagate those lanes through
// resident call edges without treating the union as a closed write proof.
fn transitive_indexed_writes(input: &Input<'_>, candidates: &CallTargets, tails: &BTreeMap<Address, Vec<bool>>)
    -> BTreeMap<Address, BTreeSet<RegId>>
{
    if input.supplements.index.is_none() { return BTreeMap::new(); }
    let mut callers = BTreeMap::<Address, BTreeSet<Address>>::new();
    let mut writes = BTreeMap::<Address, BTreeSet<RegId>>::new();
    for (&owner, body) in input.functions {
        for (n, b) in body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            let direct = match &b.term {
                Term::Call { .. } => call_target(input, owner, id, &b.term),
                Term::IndirectJump { context, target } if tails.get(&owner).is_some_and(|tail| tail[n]) =>
                    tail_target(input, owner, id, context, target),
                Term::Jump(_) | Term::BranchIf { .. } | Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => continue,
            };
            for target in direct.into_iter().chain(candidates.get(&(owner, id)).into_iter().flatten().copied()) {
                callers.entry(target).or_default().insert(owner);
                if !input.functions.contains_key(&target)
                    && let Some(row) = super::calls::indexed_inputs(input, target)
                    && !row.local().outputs.is_empty()
                {
                    writes.entry(target).or_insert_with(|| row.local().outputs.iter().copied().map(RegId).collect());
                }
            }
        }
    }
    let mut work: Vec<_> = writes.iter().flat_map(|(&entry, regs)| regs.iter().map(move |&reg| (entry, reg))).collect();
    while let Some((entry, reg)) = work.pop() {
        for &caller in callers.get(&entry).into_iter().flatten() {
            if writes.entry(caller).or_default().insert(reg) { work.push((caller, reg)); }
        }
    }
    writes
}

type CallTargets = BTreeMap<(Address, BlockId), Vec<Address>>;


fn fp_register(input: &Input<'_>) -> Option<RegId> {
    if !abi_elisions(input) || StatusRegisterModel::fp(input).is_none() { return None; }
    input.functions.values().flat_map(|f| &f.blocks).flat_map(|b| &b.insts).find_map(|inst| {
        if let Op::ReadReg(reg, _) | Op::WriteReg(reg, _) = inst.op && fp_status_register(input, reg) { Some(reg) } else { None }
    })
}

#[derive(Default)]
struct StatusCaptures {
    status: HashSet<ValueId>,
    sticky_writes: HashSet<Site>,
    exhausted: bool,
}

fn fp_status_captures<'a>(
    input: &Input<'_>, values: &Values<'a>, body: &'a Function, reg: RegId, cfg: &std::cell::OnceCell<Cfg>,
) -> StatusCaptures {
    let model = StatusRegisterModel::fp(input).expect("identified FP register");
    let mut work = Vec::new();
    let mut captures = StatusCaptures::default();
    for (n, b) in body.blocks.iter().enumerate() {
        work.extend(term_non_edge_operands(&b.term).map(|arg| (arg, u64::MAX)));
        for (i, inst) in b.insts.iter().enumerate() {
            if inst.op.is_total_pure() { continue; }
            if inst.op == Op::WriteReg(reg, Width::B32) && model.sticky_parts(values, &inst.args[0]).is_some()
                && current_status_base(input, body, cfg.get_or_init(|| Cfg::new(body)), values, model, (n, i))
            {
                captures.sticky_writes.insert(Site::Inst(BlockId(n as u32), i));
                // Only the current architectural base is passed through. A
                // newly ORed bit can come from an older capture across a reset.
                let mut arg = &inst.args[0];
                while let Some((base, status)) = model.sticky_parts(values, arg) {
                    work.push((status, model.status()));
                    arg = base;
                }
            } else {
                work.extend(inst.args.iter().map(|arg| (arg, u64::MAX)));
            }
        }
    }
    let joins = SsaJoins::build(body);
    captures.exhausted = values.fp_demands(model, &joins, &mut work, &mut HashMap::new(), |def| {
        captures.status.insert(def.inst.results[0].id);
    });
    captures
}

fn omitted_trap_arm(matcher: &Match<'_, '_>, n: usize) -> bool {
    matcher.cfg.pred[n].iter().any(|&p| {
        matcher.guard(p).is_some_and(|(guard, trap, _, _)| index(trap.block) == n
            && matches!(guard, Guard::Alignment { proved: true, .. }))
    })
}

// Inline terminating guards disclose that their trap snapshots are omitted.
// A resuming trap still runs a callback on a path that rejoins the listing.
fn terminal_snapshot(matcher: &Match<'_, '_>, n: usize) -> bool {
    matches!(matcher.body.blocks[n].term, Term::TrapExit(_))
        && !matcher.cfg.pred[n].iter().any(|&p| {
            matcher.guard(p).is_some_and(|(_, trap, _, _)| index(trap.block) == n)
        })
}

/// Paths join by maximum demand. Following a candidate or snapshot edge
/// caps the demand at Possible: it can retain a write but cannot bind a result.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Demand {
    #[default]
    Absent,
    Possible,
    Witnessed,
}

pub(super) type RegisterReturns = BTreeMap<RegId, Demand>;

impl Demand {
    fn record(self, map: &mut BTreeMap<Address, Self>, entry: Address) -> bool {
        if self == Self::Absent { return false; }
        let current = map.entry(entry).or_default();
        if self <= *current { return false; }
        *current = self;
        true
    }
}

/// Seed a modeled callee from actual continuation reads, and forward an
/// observed return through a wrapper only along paths with no definite kill.
fn observed_register_returns(input: &Input<'_>, effects: &BTreeMap<Address, Effects>, reads: &CallFlagReads, reg: RegId,
    status_readers: Option<&BTreeMap<Address, Demand>>,
) -> BTreeMap<Address, Demand> {
    let mut observed = BTreeMap::new();
    let mut forwarding = BTreeMap::<Address, Vec<(Address, Demand)>>::new();
    let volatile = scratch(input, reg);
    let snapshot = input.supplements.index.filter(|_| Some(reg) == input.abi.program_counter || interwork_mode(input, reg) || volatile);
    for (&entry, body) in input.functions {
        if snapshot.is_some_and(|s| s.continuation_reads(entry).any(|r| r == reg.0)) {
            Demand::Possible.record(&mut observed, entry);
        }
        let tails = reads.tails(entry);
        for (n, b) in body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            if tails.get(n) == Some(&true) && let Term::IndirectJump { context, target } = &b.term {
                forwarding.entry(entry).or_default().extend(
                    tail_target(input, entry, id, context, target).into_iter().map(|t| (t, Demand::Witnessed))
                        .chain(reads.tail_candidates(entry, id).iter().map(|&t| (t, Demand::Possible)))
                );
            }
        }
        if !body.blocks.iter().any(|b| matches!(b.term, Term::Call { .. })) { continue; }
        let captures = status_readers.map(|_| fp_status_captures(
            input, &Values::new(body), body, reg, &std::cell::OnceCell::new(),
        ));
        let frame = input.analysis.frames.get(&entry);
        let ranges = input.analysis.ranges.get(&entry);
        let targets = |n: usize| {
            let id = BlockId(n as u32);
            call_target(input, entry, id, &body.blocks[n].term).into_iter().map(|t| (t, Demand::Witnessed))
                .chain(reads.candidates_at(entry, id).map(|t| (t, Demand::Possible)))
        };
        let mut pred = vec![Vec::new(); body.blocks.len()];
        let mut transfers = Vec::with_capacity(body.blocks.len());
        for (n, b) in body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            let machine_return = frame.is_some_and(|f| f.machine_returns.contains_key(&id));
            let tail = tails.get(n) == Some(&true);
            let returns = matches!(b.term, Term::Return(_)) || machine_return || tail;
            let mut read = if reads.snapshots[&entry].contains(&Site::Term(id))
                || (status_readers.is_some() || Some(reg) == input.abi.program_counter || volatile)
                    && matches!(b.term, Term::IndirectJump { .. }) && !tail && !machine_return
            {
                Demand::Witnessed
            } else if matches!(b.term, Term::Call { .. }) || tail {
                let target = call_target(input, entry, id, &b.term);
                let observation = reads.observation(entry, id, target);
                let direct = target.is_some_and(|addr| {
                    if let Some(e) = effects.get(&addr) {
                        status_readers.map_or_else(|| !e.direct_inputs_incomplete && e.direct_inputs.contains(&reg),
                            |_| reads.witnesses_fp_status(addr))
                    } else {
                        calls::indexed_witnesses(input, addr).contains(&reg.0)
                    }
                });
                if direct || reads.direct_host(entry, id, target) { Demand::Witnessed }
                else if observation.retains_state() || status_readers.map_or_else(
                    || reads.inputs(input, effects, entry, id, target).any(|input| input == reg),
                    |readers| targets(n).any(|(target, _)| readers.contains_key(&target)
                        || !input.functions.contains_key(&target) && calls::indexed_callee(input, target)
                            .is_some_and(|row| row.local().inputs.contains(&reg.0))),
                ) { Demand::Possible } else { Demand::Absent }
            } else { Demand::Absent };
            let mut kills = false;
            for (i, inst) in b.insts.iter().enumerate().rev() {
                if reads.snapshots[&entry].contains(&Site::Inst(id, i)) { read = Demand::Witnessed; }
                if matches!(inst.op, Op::WriteReg(r, _) if r == reg) {
                    let sticky = captures.as_ref().is_some_and(|captures| captures.sticky_writes.contains(&Site::Inst(id, i)));
                    if !sticky { read = Demand::Absent; kills = true; }
                }
                if matches!(inst.op, Op::ReadReg(r, _) if r == reg) {
                    if captures.as_ref().is_none_or(|captures| captures.status.contains(&inst.results[0].id)) {
                        read = Demand::Witnessed;
                    } else if captures.as_ref().is_some_and(|captures| captures.exhausted) {
                        read = read.max(Demand::Possible);
                    }
                }
            }
            transfers.push((read, kills, returns));
            for (i, edge) in b.term.edges().enumerate() {
                if ranges.is_none_or(|r| r.reachable_edge(id, i)) { pred[index(edge.block)].push(n); }
            }
        }
        let mut live: Vec<_> = transfers.iter().map(|&(read, kills, returns)| (read, returns && !kills)).collect();
        let mut work: VecDeque<_> = live.iter().enumerate().filter_map(|(n, &(read, forward))|
            (read != Demand::Absent || forward).then_some(n)).collect();
        while let Some(n) = work.pop_front() {
            for &p in &pred[n] {
                let (_, kills, _) = transfers[p];
                if kills { continue; }
                let next = (live[p].0.max(live[n].0), live[p].1 || live[n].1);
                if std::mem::replace(&mut live[p], next) != next { work.push_back(p); }
            }
        }
        for (n, b) in body.blocks.iter().enumerate() {
            let Term::Call { continuation, .. } = &b.term else { continue; };
            if ranges.is_some_and(|r| !r.reachable_edge(BlockId(n as u32), 0)) { continue; }
            let (read, forward) = live[index(continuation.block)];
            for (target, edge) in targets(n) {
                if !input.functions.contains_key(&target) && !reads.observations.snapshot_returns.contains_key(&target) { continue; }
                read.min(edge).record(&mut observed, target);
                if forward { forwarding.entry(entry).or_default().push((target, edge)); }
            }
        }
    }
    let mut work: Vec<_> = observed.keys().copied().collect();
    while let Some(entry) = work.pop() {
        let demand = observed[&entry];
        for &(target, edge) in forwarding.get(&entry).into_iter().flatten() {
            if demand.min(edge).record(&mut observed, target) { work.push(target); }
        }
        for &target in reads.observations.snapshot_returns.get(&entry).into_iter().flatten() {
            if Demand::Possible.record(&mut observed, target) { work.push(target); }
        }
    }
    observed
}

/// A whole-register input summary cannot distinguish a status read from a
/// control check. Classify uses of the captured word before following calls.
fn fp_status_readers(input: &Input<'_>, candidates: &CallTargets, adrift: &BTreeMap<Address, Vec<bool>>) -> BTreeMap<Address, Demand> {
    let mut readers = BTreeMap::new();
    let Some(reg) = fp_register(input) else { return readers; };
    let mut callers = BTreeMap::<Address, Vec<(Address, Demand)>>::new();
    for (&entry, body) in input.functions {
        let values = Values::new(body);
        let cfg = std::cell::OnceCell::new();
        let block_adrift = adrift.get(&entry).map(Vec::as_slice);
        let body_observes_snapshot = body.blocks.iter().enumerate().any(|(n, b)| {
            b.insts.iter().any(|inst| observes_snapshot(input, &values, inst))
                || matches!(b.term, Term::TrapExit(_)) && terminal_snapshot(&Match {
                    input, entry, body, cfg: cfg.get_or_init(|| Cfg::new(body)), values: &values, adrift: block_adrift,
                }, n)
        });
        let captures = fp_status_captures(input, &values, body, reg, &cfg);
        if body_observes_snapshot || !captures.status.is_empty() {
            readers.insert(entry, Demand::Witnessed);
        } else if captures.exhausted {
            Demand::Possible.record(&mut readers, entry);
        }
        for (n, b) in body.blocks.iter().enumerate() {
            let block = BlockId(n as u32);
            let target = call_target(input, entry, block, &b.term);
            for callee in target.into_iter().chain(candidates.get(&(entry, block)).into_iter().flatten().copied()) {
                let edge = if Some(callee) == target { Demand::Witnessed } else { Demand::Possible };
                if input.functions.contains_key(&callee) {
                    callers.entry(callee).or_default().push((entry, edge));
                } else if calls::indexed_callee(input, callee).is_some_and(|row| row.local().inputs.contains(&reg.0)) {
                    let demand = if calls::indexed_witnesses(input, callee).contains(&reg.0) { edge } else { Demand::Possible };
                    demand.record(&mut readers, entry);
                    demand.record(&mut readers, callee);
                }
            }
        }
    }
    let mut work: Vec<_> = readers.keys().copied().collect();
    while let Some(callee) = work.pop() {
        let demand = readers[&callee];
        for &(caller, edge) in callers.get(&callee).into_iter().flatten() {
            if demand.min(edge).record(&mut readers, caller) { work.push(caller); }
        }
    }
    readers
}

fn call_target(input: &Input<'_>, entry: Address, block: BlockId, term: &Term) -> Option<Address> {
    match term {
        Term::Call { .. } => destination(term).or_else(|| input.analysis.calls.get(&(entry, block))?.target),
        Term::IndirectJump { context, target } => tail_target(input, entry, block, context, target),
        Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) => None,
    }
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
            || !input.discovery.function(&edge.function)
                .and_then(|body| body.blocks.get(index(block)))
                .is_some_and(|b| matches!(b.term, Term::Call { .. }) && destination(&b.term).is_none())
        {
            continue;
        }
        let bundle = term_bundle(input.discovery.source(&edge.function), site);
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
            !input.discovery.is_declared(entry)
        });
        let row = snapshot.and_then(|idx| idx.summary(entry));
        let sites = row.and_then(|row| row.joined().indirect_sites.as_deref()).unwrap_or_default();
        let unsourced = unsourced_discovery.get(&entry).map_or(&[][..], Vec::as_slice);
        for (n, b) in body.blocks.iter().enumerate() {
            let tail_candidate = matches!(b.term, Term::IndirectJump { .. });
            if !tail_candidate && !matches!(b.term, Term::Call { .. }) { continue; }
            let immediate = destination(&b.term).is_some();
            let block = BlockId(n as u32);
            let bundle = term_bundle(provenance, Site::Term(block));
            if tail_candidate {
                let targets: Vec<_> = sites.iter().filter(|row| row.kind == SiteKind::IndirectJump
                    && row.completeness != ir_index::Completeness::Open
                    && row.source.is_some_and(|pc| bundle.iter().any(|inst| inst.address == pc.into())))
                    .flat_map(|row| row.targets.iter().copied().map(Address::from)).collect();
                if !targets.is_empty() { candidates.insert((entry, block), targets); }
                continue;
            }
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
            }).chain(row.filter(|_| !immediate && bundle.is_empty()).into_iter().flat_map(|row| &row.joined().calls))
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

fn indexed_observed_inputs<'a>(input: &'a Input<'_>, row: &'a ir_index::PublishedSummary) -> impl Iterator<Item = RegId> + 'a {
    let direct = calls::indexed_direct_inputs(input, row);
    // Wider data ports keep a resident producer's writes live even when
    // the call printer cannot claim they are witnessed result lanes.
    row.local().inputs.iter().copied().map(RegId).filter(move |&reg| {
        Some(reg) == input.abi.program_counter
            || direct.is_none_or(|inputs| inputs.binary_search(&reg.0).is_ok() || calls::indexed_speculative_input(input, reg))
    })
}

/// Join alternative paths by strength. Both conservative and witnessed
/// observations retain state, but only a witness justifies a host annotation.
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Observation {
    #[default]
    Abi,
    Conservative,
    Host,
}

impl Observation {
    pub fn retains_state(self) -> bool { self != Self::Abi }

    fn record<K: Ord>(self, map: &mut BTreeMap<K, Self>, key: K) -> bool {
        if !self.retains_state() { return false; }
        let current = map.entry(key).or_default();
        if *current >= self { return false; }
        *current = self;
        true
    }
}

pub(super) struct ObservationDecision {
    pub observation: Observation,
    pub indexed_register_facts: bool,
}

impl ObservationDecision {
    pub fn indexed(input: &Input<'_>, row: &ir_index::PublishedSummary, link_mode: Option<bool>) -> Self {
        // An incompatible snapshot cannot prove a kill or preservation.
        // Its positive callback evidence is distinct from failure to analyze
        // a matching body. Ordinary open calls keep the ABI premise.
        let matched = input.supplements.index.is_some_and(|index| index.matches_canonical_register_contract(input));
        let replaced = calls::locally_replaced(input, row.entry.into());
        let matching_policy = matched || input.supplements.index.is_some_and(|index| index.matches_observer_contract(input));
        let observation = if ir_index::AdmissionCapabilities::observer(row, link_mode, replaced, matching_policy).is_ok() {
            Observation::Host
        } else if !abi_elisions(input) || matched && row.failure().is_some() {
            Observation::Conservative
        } else {
            Observation::Abi
        };
        let indexed_register_facts = matched && !replaced && row.failure().is_none() && !row.authority().is_restricted()
            && !row.machine().declared && !row.joined().declared_here && !row.local().proved_receipt && !row.joined().proved_receipt_here && !row.local().linked_library;
        Self { observation, indexed_register_facts }
    }
}

#[derive(Default)]
struct Observations {
    local: BTreeSet<Address>,
    functions: BTreeMap<Address, Observation>,
    witnessed_host_functions: BTreeSet<Address>,
    sites: BTreeMap<(Address, BlockId), Observation>,
    direct_host_sites: BTreeSet<(Address, BlockId)>,
    forwarded_inputs: BTreeMap<Address, BTreeSet<RegId>>,
    snapshot_returns: BTreeMap<Address, Vec<Address>>,
}

impl Observations {
    fn seed_inputs(&mut self, input: &Input<'_>, target: Address, regs: impl Iterator<Item = RegId>) {
        for reg in regs {
            if input.abi.open_call_flags.contains(&reg) || input.abi.is_arg_register(reg)
                || Some(reg) == input.abi.program_counter || interwork_mode(input, reg) || scratch(input, reg)
            {
                self.forwarded_inputs.entry(target).or_default().insert(reg);
            }
        }
    }

    fn resident(&mut self, input: &Input<'_>, effects: &BTreeMap<Address, Effects>, target: Address, seed_inputs: bool) {
        let Some(e) = effects.get(&target) else {
            // A missing summary (e.g. exhausted analysis budget) is not an
            // external ABI call. Its body can read any register.
            Observation::Conservative.record(&mut self.functions, target);
            return;
        };
        // Only direct resident calls participate in the effects fixed
        // point. Even a constant jump is an opaque exit in that graph.
        if seed_inputs {
            self.seed_inputs(input, target, e.register_inputs.union(&e.raw_register_inputs).copied());
        }
    }
}

// Host callbacks can read registers and stack bytes that are not in the ABI inputs.
fn call_observations(input: &Input<'_>, candidates: &CallTargets, effects: &BTreeMap<Address, Effects>, adrift: &BTreeMap<Address, Vec<bool>>) -> Observations {
    let mut callers = BTreeMap::<Address, Vec<Address>>::new();
    let mut direct_callers = BTreeMap::<Address, Vec<Address>>::new();
    let mut observations = Observations::default();
    let indexed = input.supplements.index;
    let mut snapshot_calls = Vec::new();
    let abi = abi_elisions(input);
    for (&entry, body) in input.functions {
        let frame = input.analysis.frames.get(&entry);
        let ranges = input.analysis.ranges.get(&entry);
        let cfg = std::cell::OnceCell::new();
        let values = std::cell::OnceCell::new();
        let block_adrift = adrift.get(&entry).map(Vec::as_slice);
        let mut local_observer = input.analysis.unmodeled.contains(&entry);
        let mut cross_call = if !abi && local_observer { Observation::Conservative } else { Observation::Abi };
        let mut local_witnessed_host = false;
        for (n, block) in body.blocks.iter().enumerate() {
            let reachable = ranges.map_or_else(|| cfg.get_or_init(|| Cfg::new(body)).dominates(0, n),
                |ranges| ranges.reachable(BlockId(n as u32)));
            let id = BlockId(n as u32);
            if !abi && matches!(block.term, Term::Call { .. }) {
                Observation::Conservative.record(&mut observations.sites, (entry, id));
                if reachable { cross_call = cross_call.max(Observation::Conservative); }
            }
            if reachable && !(local_observer && cross_call == Observation::Host && local_witnessed_host) {
                let omitted = matches!(block.term, Term::TrapExit(_)) && {
                    let cfg = cfg.get_or_init(|| Cfg::new(body));
                    let matcher = Match { values: values.get_or_init(|| Values::new(body)), body, cfg, input, entry, adrift: block_adrift };
                    omitted_trap_arm(&matcher, n)
                };
                if !omitted {
                    // A lifted machine fault can observe its own frame, but is
                    // not evidence the callee can inspect its caller's private frame.
                    if matches!(block.term, Term::TrapExit(_)) {
                        local_observer = true;
                        if !abi { cross_call = cross_call.max(Observation::Conservative); }
                    }
                    for (i, inst) in block.insts.iter().enumerate() {
                        if matches!(inst.op, Op::Fp(_)) {
                            let values = values.get_or_init(|| Values::new(body));
                            let observes = observes_snapshot(input, values, inst);
                            local_observer |= observes;
                            if !abi && observes { cross_call = cross_call.max(Observation::Conservative); }
                        } else if input.memory.register_effect(&inst.op) != RegisterEffect::Preserve {
                            local_observer = true;
                            let terminating = matches!(inst.op, Op::Trap(reason)
                                if i + 1 == block.insts.len() && matches!(block.term, Term::TrapExit(exit) if exit == reason));
                            if !terminating && input.memory.register_effect(&inst.op) == RegisterEffect::Clobber {
                                cross_call = Observation::Host;
                                local_witnessed_host = true;
                            } else if !abi {
                                cross_call = cross_call.max(Observation::Conservative);
                            }
                        }
                    }
                }
            }
            if !matches!(block.term, Term::Call { .. } | Term::IndirectJump { .. })
                || frame.is_some_and(|f| f.machine_returns.contains_key(&id))
            { continue; }
            let direct = call_target(input, entry, id, &block.term);
            for target in direct.into_iter().chain(candidates.get(&(entry, id)).into_iter().flatten().copied()) {
                let is_direct = Some(target) == direct;
                if !input.functions.contains_key(&target) {
                    if let Some(row) = indexed.and_then(|index| index.summary(target)) {
                        snapshot_calls.push((entry, id, target, reachable, is_direct));
                        let mode = calls::indexed_link_mode(input, block, target);
                        let decision = ObservationDecision::indexed(input, row, mode);
                        decision.observation.record(&mut observations.sites, (entry, id));
                        if is_direct && decision.observation == Observation::Host {
                            observations.direct_host_sites.insert((entry, id));
                            if reachable { local_witnessed_host = true; }
                        }
                        if reachable { cross_call = cross_call.max(decision.observation); }
                    }
                } else {
                    observations.resident(input, effects, target, !is_direct || matches!(block.term, Term::IndirectJump { .. }));
                    if reachable {
                        callers.entry(target).or_default().push(entry);
                        if is_direct { direct_callers.entry(target).or_default().push(entry); }
                    }
                }
            }
        }
        if local_observer { observations.local.insert(entry); }
        if local_witnessed_host { observations.witnessed_host_functions.insert(entry); }
        cross_call.record(&mut observations.functions, entry);
    }
    let mut pending: Vec<_> = snapshot_calls.iter().map(|&(_, _, target, _, _)| target).collect();
    let mut visited = BTreeSet::new();
    while let Some(parent) = pending.pop() {
        if !visited.insert(parent) { continue; }
        let Some(row) = indexed.and_then(|index| index.summary(parent)) else { continue; };
        if calls::locally_replaced(input, parent) { continue; }
        // Even a failed or static-only row can contain edges to observers.
        // Its register inventory, however, cannot describe the live body.
        if row.failure().is_none() && !row.authority().is_restricted() {
            observations.seed_inputs(input, parent, row.local().inputs.iter().copied().map(RegId));
        }
        let targets = row.joined().calls.iter().map(|edge| {
                (edge.target, matches!(edge.kind, ir_index::EdgeKind::Direct | ir_index::EdgeKind::DirectExternal))
            })
            .chain(row.joined().indirect_sites.iter().flatten()
                .filter(|site| matches!(site.kind, SiteKind::ComputedCall | SiteKind::TrampolineCall | SiteKind::IndirectJump))
                .flat_map(|site| site.targets.iter().copied().map(|target| (target, false))));
        for (target, edge_direct) in targets.map(|(target, direct)| (Address::from(target), direct)) {
            if input.functions.contains_key(&target) {
                observations.resident(input, effects, target, true);
            } else if let Some(child) = indexed.and_then(|index| index.summary(target)) {
                // This edge has no established link mode. Attribute its
                // demand to the parent, not other mode-specific calls.
                let demand = ObservationDecision::indexed(input, child, None).observation;
                demand.record(&mut observations.functions, parent);
                if edge_direct && demand == Observation::Host {
                    observations.witnessed_host_functions.insert(parent);
                }
                pending.push(target);
            } else {
                continue;
            }
            callers.entry(target).or_default().push(parent);
            if edge_direct { direct_callers.entry(target).or_default().push(parent); }
            // No resident continuation for this wrapper: its callee may
            // supply any demanded lane, but this is not a result witness.
            observations.snapshot_returns.entry(parent).or_default().push(target);
        }
    }
    for &(entry, _, target, reachable, is_direct) in &snapshot_calls {
        if reachable {
            callers.entry(target).or_default().push(entry);
            if is_direct { direct_callers.entry(target).or_default().push(entry); }
        }
    }
    // Resident summaries stop at the snapshot boundary. Carry positive
    // reads back through mixed wrapper chains as possible inputs only;
    // neither proof of preservation nor a direct result witness follows.
    let mut work: Vec<_> = observations.forwarded_inputs.iter()
        .flat_map(|(&addr, regs)| regs.iter().map(move |&reg| (addr, reg))).collect();
    while let Some((callee, reg)) = work.pop() {
        for &caller in callers.get(&callee).into_iter().flatten() {
            if effects.get(&caller).is_some_and(|e| e.opaque_overwritten_regs.contains(&reg)) { continue; }
            if observations.forwarded_inputs.entry(caller).or_default().insert(reg) {
                work.push((caller, reg));
            }
        }
    }
    let mut work: Vec<_> = observations.functions.keys().copied().collect();
    while let Some(callee) = work.pop() {
        let demand = observations.functions[&callee];
        for &caller in callers.get(&callee).into_iter().flatten() {
            if demand.record(&mut observations.functions, caller) { work.push(caller); }
        }
    }
    let mut host_work: Vec<_> = observations.witnessed_host_functions.iter().copied().collect();
    while let Some(callee) = host_work.pop() {
        for &caller in direct_callers.get(&callee).into_iter().flatten() {
            if observations.witnessed_host_functions.insert(caller) { host_work.push(caller); }
        }
    }
    for (&site, targets) in candidates {
        for target in targets {
            if let Some(&demand) = observations.functions.get(target) {
                demand.record(&mut observations.sites, site);
            }
        }
    }
    for (entry, id, target, _, is_direct) in snapshot_calls {
        if let Some(&demand) = observations.functions.get(&target) {
            demand.record(&mut observations.sites, (entry, id));
        }
        if is_direct && observations.witnessed_host_functions.contains(&target) {
            observations.direct_host_sites.insert((entry, id));
        }
    }
    observations
}

pub(super) fn tail_target(input: &Input<'_>, entry: Address, id: BlockId, context: &Operand, target: &Operand) -> Option<Address> {
    let ranges = input.analysis.ranges.get(&entry);
    let constant = |arg: &Operand| match arg {
        Operand::Imm(bits) if bits.width().bits() <= 64 => Some(bits.low_u64()),
        Operand::Imm(_) => None,
        Operand::Value(_) => {
            let (lo, hi) = ranges?.operand(id, arg)?.unsigned()?;
            (lo == hi).then_some(lo)
        }
    };
    let address = Address { context: ContextId(u32::try_from(constant(context)?).ok()?), pc: constant(target)? };
    input.supplements.residual_entry.is_none_or(|(detached, _)| address != detached).then_some(address)
}

fn call_transfer(
    input: &Input<'_>, effects: &BTreeMap<Address, Effects>, target: Option<Address>,
    reads: &CallFlagReads, (entry, block): (Address, BlockId),
) -> Transfer {
    if reads.observes_call(entry, block, target) {
        return Transfer::OPAQUE;
    }
    let open_abi = open_call_flag_elisions(input);
    let Some(e) = target.and_then(|target| effects.get(&target)) else {
        return if open_abi { Transfer::default() } else { Transfer::OPAQUE };
    };
    let closed = e.register_transfer_safe();
    if !closed && !open_abi { return Transfer::OPAQUE; }
    Transfer {
        // The ABI premise excludes implicit flag arguments, never a concrete
        // read by a known target or a candidate modeled at this transfer.
        reads: flag_mask(input, &e.raw_register_inputs) | flag_mask(input, &e.register_inputs),
        kills: if closed { flag_mask(input, &e.must_write_regs) } else { 0 },
    }
}

#[test]
fn missing_resident_summary_is_not_an_external_abi_call() -> Result<(), String> {
    use crate::dossier::Image;
    use arch_common::abi::AAPCS;
    use ir_core::text::parse;
    let entry = Address { context: ContextId(0), pc: 0x1000 };
    let callee = Address { pc: 0x2000, ..entry };
    let mut discovery = ir_analysis::discover::Discovery::default();
    discovery.insert_standalone(entry, parse("fn @caller() -> () {
        entry: write_reg[16, bv1] 1:bv1
        call 0:bv32, 0x2000:bv32, done
        done: ret
    }")?, Default::default()).expect("verified fixture");
    discovery.insert_standalone(callee, parse("fn @reader() -> bv1 {
        entry: %f: bv1 = read_reg[16, bv1]\nret %f
    }")?, Default::default()).expect("verified fixture");
    let analysis = ir_analysis::analyze(&discovery, &AAPCS)?;
    let input = Input {
        module: "test", isa: "gba", abi_name: AAPCS.name, abi: &AAPCS,
        image: Image { placement: ir_index::ImagePlacement::Unmapped, origin: "test", digest: None,
            mappings: &[], readonly: &[], readonly_contract: Default::default() },
        discovery: &discovery, view: ir_analysis::view::IrView::Canonical, functions: &discovery,
        provenance: &discovery, analysis: &analysis, memory: ir_core::memory::MemoryContract::Normal,
        frame: ir_analysis::frame::FrameContract::AbiPrivateLocals, limits: Default::default(), supplements: Default::default(),
    };
    let effects = BTreeMap::new();
    let reads = CallFlagReads::new(&input, &effects);
    let id = BlockId(0);
    let transfer = call_transfer(&input, &effects, Some(callee), &reads, (entry, id));
    assert_ne!(transfer.before(0) & flag(&input, RegId(16), Width::B1), 0);
    assert!(reads.observation(entry, id, Some(callee)) == Observation::Conservative);
    Ok(())
}

pub(super) fn abi_elisions(input: &Input<'_>) -> bool {
    input.frame == ir_analysis::frame::FrameContract::AbiPrivateLocals
        && input.memory == ir_core::memory::MemoryContract::Normal
}

/// Private frame storage does not make an intermediate register commit
/// invisible. Detached text listings use the canonical exit-only contract
/// constructed in `lower::listing_owner`.
pub(super) fn frame_elisions(input: &Input<'_>, entry: Address) -> bool {
    abi_elisions(input) && input.functions.owner(&entry).is_none_or(|owner| {
        let policy = owner.observation();
        policy.commits() == ir_core::observation::CommitPoint::Exit && policy.layout().is_none()
    })
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct FlagReturns {
    pub possible: u8,
    pub witnessed: u8,
}

impl FlagReturns {
    fn observed(bits: u8) -> Self { Self { possible: bits, witnessed: bits } }
    fn possible(bits: u8) -> Self { Self { possible: bits, witnessed: 0 } }

    fn union(&mut self, other: Self) -> bool {
        let next = Self { possible: self.possible | other.possible, witnessed: self.witnessed | other.witnessed };
        let changed = next != *self;
        *self = next;
        changed
    }

    fn masked(self, mask: Self) -> Self {
        Self { possible: self.possible & mask.possible, witnessed: self.witnessed & mask.witnessed }
    }
}

fn witnessed_flag_reads(input: &Input<'_>, effects: &BTreeMap<Address, Effects>,
    target: Option<Address>, direct_host: bool) -> u8
{
    if direct_host { return ALL_FLAGS; }
    let Some(target) = target else { return 0; };
    if let Some(e) = effects.get(&target) {
        return if e.direct_inputs_incomplete { 0 } else { flag_mask(input, &e.direct_inputs) };
    }
    calls::indexed_witnesses(input, target).iter()
        .fold(0, |mask, &reg| mask | flag(input, RegId(reg), Width::B1))
}

/// Conservative return-observation masks for the supplied module. Each edge
/// carries only the output flags that can survive to the owner's caller.
fn caller_flags(input: &Input<'_>, effects: &BTreeMap<Address, Effects>, reads: &CallFlagReads) -> BTreeMap<Address, FlagReturns> {
    let mut edges = BTreeMap::<Address, Vec<(Option<Address>, FlagReturns)>>::new();
    let abi = abi_elisions(input);
    let mut masks = BTreeMap::<Address, FlagReturns>::new();
    let mut all = FlagReturns::default();
    for (&owner, body) in input.functions {
        if !abi && let Some(index) = input.supplements.index {
            let outputs = index.summary(owner).into_iter().flat_map(|row| row.local().outputs.iter().copied());
            let bits = outputs.chain(index.continuation_reads(owner))
                .fold(0, |m, r| m | flag(input, RegId(r), Width::B1));
            if bits != 0 { masks.entry(owner).or_default().union(FlagReturns::possible(bits)); }
        }
        let frame = input.analysis.frames.get(&owner);
        let provenance = input.provenance.get(&owner);
        let has_calls = body.blocks.iter().any(|b| matches!(b.term, Term::Call { .. }));
        let values = has_calls.then(|| Values::new(body));
        let mut calls = Vec::new();
        let (mut transfers, mut exits) = (Vec::new(), Vec::new());
        let mut pred = if has_calls { vec![Vec::new(); body.blocks.len()] } else { Vec::new() };
        for (n, b) in body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            let (mut transfer, mut exit) = (Transfer::default(), 0);
            let mut witnessed = 0;
            match &b.term {
                Term::Return(_) => exit = ALL_FLAGS,
                Term::IndirectJump { .. } if frame.is_some_and(|f| f.machine_returns.contains_key(&id)) =>
                    exit = ALL_FLAGS,
                Term::IndirectJump { context, target } => {
                    let target = tail_target(input, owner, id, context, target);
                    edges.entry(owner).or_default().push((target, FlagReturns::observed(ALL_FLAGS)));
                    edges.entry(owner).or_default().extend(reads.tail_candidates(owner, id).iter()
                        .map(|&target| (Some(target), FlagReturns::possible(ALL_FLAGS))));
                    transfer = call_transfer(input, effects, target, reads, (owner, id));
                    transfer.reads |= reads.inputs(input, effects, owner, id, target)
                        .fold(0, |mask, reg| mask | flag(input, reg, Width::B1));
                    witnessed = witnessed_flag_reads(input, effects, target, reads.direct_host(owner, id, target));
                    exit = ALL_FLAGS;
                }
                Term::Call { continuation, .. } => {
                    let target = call_target(input, owner, id, &b.term);
                    transfer = call_transfer(input, effects, target, reads, (owner, id));
                    transfer.reads |= reads.inputs(input, effects, owner, id, target)
                        .fold(0, |mask, reg| mask | flag(input, reg, Width::B1));
                    witnessed = witnessed_flag_reads(input, effects, target, reads.direct_host(owner, id, target));
                    let continuation_id = continuation.block;
                    let resume = &body.blocks[index(continuation_id)];
                    let linked_tail = resume.insts.is_empty()
                        && matches!(&resume.term, Term::Return(values) if values.is_empty())
                        && provenance.and_then(|p| p.get(&Site::Term(id)))
                            .is_some_and(|bundle| provenance.and_then(|p| p.get(&Site::Term(continuation_id))) == Some(bundle));
                    calls.push((id, target, index(continuation_id), linked_tail));
                }
                Term::TrapExit(_) if !abi || reads.snapshots[&owner].contains(&Site::Term(id)) => transfer = Transfer::OPAQUE,
                Term::TrapExit(_) => {}
                Term::Jump(_) | Term::BranchIf { .. } => {}
            }
            if has_calls {
                for edge in b.term.edges() { pred[index(edge.block)].push(n); }
                let mut witnessed_transfer = Transfer {
                    reads: if matches!(b.term, Term::Call { .. } | Term::IndirectJump { .. }) { witnessed } else { transfer.reads },
                    ..transfer
                };
                let transfer = b.insts.iter().enumerate().rev().fold(transfer, |acc, (i, inst)| {
                    let mut value = inst_transfer(input, values.as_ref().expect("call body"), inst);
                    if value.reads == ALL_FLAGS && !reads.snapshots[&owner].contains(&Site::Inst(id, i)) {
                        value.reads = 0;
                    }
                    witnessed_transfer = value.then(witnessed_transfer);
                    value.then(acc)
                });
                transfers.push((transfer, witnessed_transfer));
                exits.push(exit);
            }
        }
        if calls.is_empty() { continue; }

        // Track local reads and values that can reach a return separately.
        // A subsequent call can read a flag and can also definitely kill it.
        let mut live = vec![(FlagReturns::default(), 0); body.blocks.len()];
        let mut queued = vec![true; live.len()];
        let mut work: VecDeque<_> = (0..live.len()).rev().collect();
        while let Some(n) = work.pop_front() {
            queued[n] = false;
            let (reads, passes) = body.blocks[n].term.edges().fold((FlagReturns::default(), exits[n]), |(mut r, p), edge| {
                let (next_reads, next_passes) = live[index(edge.block)];
                r.union(next_reads);
                (r, p | next_passes)
            });
            let (possible, witnessed) = transfers[n];
            let before = (FlagReturns { possible: possible.before(reads.possible), witnessed: witnessed.before(reads.witnessed) },
                passes & !possible.kills);
            if before == live[n] { continue; }
            live[n] = before;
            for &p in &pred[n] {
                if !std::mem::replace(&mut queued[p], true) { work.push_back(p); }
            }
        }
        for (block, target, continuation, linked_tail) in calls {
            let (observed, passes) = if linked_tail { (FlagReturns::default(), ALL_FLAGS) } else { live[continuation] };
            if target.is_some() || !abi {
                if passes != 0 { edges.entry(owner).or_default().push((target, FlagReturns::observed(passes))); }
                if observed.possible != 0 {
                    if let Some(target) = target { masks.entry(target).or_default().union(observed); }
                    else { all.union(FlagReturns::possible(observed.possible)); }
                }
            }
            // An immediate call can itself be a trampoline. Its candidate
            // targets are possible producers, never witnessed outputs.
            for candidate in reads.candidates_at(owner, block) {
                if passes != 0 { edges.entry(owner).or_default().push((Some(candidate), FlagReturns::possible(passes))); }
                if observed.possible != 0 {
                    masks.entry(candidate).or_default().union(FlagReturns::possible(observed.possible));
                }
            }
        }
    }
    let mut work: VecDeque<_> = masks.keys().copied().collect();
    while let Some(owner) = work.pop_front() {
        let bits = masks[&owner];
        let snapshot = reads.observations.snapshot_returns.get(&owner).into_iter().flatten()
            .map(|&target| (Some(target), FlagReturns::possible(ALL_FLAGS)));
        for (target, passes) in edges.get(&owner).into_iter().flatten().copied().chain(snapshot) {
            let carried = bits.masked(passes);
            if carried.possible == 0 { continue; }
            if let Some(target) = target {
                let mask = masks.entry(target).or_default();
                if mask.union(carried) {
                    work.push_back(target);
                }
            } else if !abi {
                all.union(FlagReturns::possible(carried.possible));
            }
        }
    }
    if all.possible != 0 {
        for &entry in input.functions.keys() { masks.entry(entry).or_default().union(all); }
    }
    masks
}

#[derive(Clone, Copy)]
pub(super) struct FlagObservations<'a> {
    pub callers: FlagReturns,
    pub registers: Option<&'a RegisterReturns>,
    pub reads: &'a CallFlagReads,
}

#[allow(clippy::too_many_arguments, reason = "borrowed CFG, frame and observation facts")]
pub(super) fn flag_writes(
    body: &Function,
    input: &Input<'_>,
    cfg: &Cfg,
    values: &Values<'_>,
    effects: &BTreeMap<Address, Effects>,
    entry: Address,
    observations: FlagObservations<'_>,
    omitted: &[bool], tails: &[bool], calls: &[CallArgs],
) -> Vec<Vec<bool>> {
    let pass = Transfer::default();
    let abi_return = Transfer {
        reads: input
            .abi
            .all_result_registers()
            .chain(input.abi.callee_saved.iter().copied())
            .fold(observations.callers.possible, |m, r| m | flag(input, r, Width::B1)),
        kills: 0,
    };
    let abi_return = if abi_elisions(input) { Transfer { reads: observations.callers.possible, kills: 0 } } else { abi_return };
    let inst_transfer = |inst: &Inst| inst_transfer(input, values, inst);
    let terms: Vec<_> = body
        .blocks
        .iter()
        .enumerate()
        .map(|(n, b)| if omitted[n] { pass } else { match b.term {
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
                let mut transfer = call_transfer(input, effects, call_target(input, entry, id, &b.term), observations.reads, (entry, id));
                if transfer.reads != ALL_FLAGS {
                    transfer.reads |= flag_mask(input, &calls[n].extra_reads)
                        | observations.reads.inputs(input, effects, entry, id, calls[n].target)
                            .fold(0, |mask, reg| mask | flag(input, reg, Width::B1));
                }
                transfer
            }
            Term::IndirectJump { .. } if tails[n] => {
                let read = if calls[n].observation.retains_state() || !open_call_flag_elisions(input) { ALL_FLAGS }
                    else {
                        let id = BlockId(n as u32);
                        observations.reads.inputs(input, effects, entry, id, calls[n].target)
                            .fold(flag_mask(input, &calls[n].extra_reads) | observations.callers.possible,
                                |mask, reg| mask | flag(input, reg, Width::B1))
                    };
                Transfer { reads: read, kills: 0 }
            }
            Term::IndirectJump { .. } | Term::TrapExit(_) => Transfer::OPAQUE,
        }})
        .collect();
    let transfers: Vec<_> = body
        .blocks
        .iter()
        .zip(&terms).zip(omitted)
        .map(|((b, &term), &omitted)| {
            if omitted { term }
            else { b.insts.iter().rev().fold(term, |acc, inst| inst_transfer(inst).then(acc)) }
        })
        .collect();
    let successors = |n: usize, live: &[u8]| {
        body.blocks[n]
            .term
            .edges()
            .fold(0, |m, e| m | live[index(e.block)])
    };
    // Under the ABI premise only actual observations seed demand, including
    // in cycles. Non-ABI views retain flags on unbounded unobserved paths.
    let mut live = vec![if abi_elisions(input) { 0 } else { ALL_FLAGS }; body.blocks.len()];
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
            if omitted[n] { return vec![true; b.insts.len()]; }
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


pub(super) fn open_call_flag_elisions(input: &Input<'_>) -> bool {
    abi_elisions(input) && !input.abi.open_call_flags.is_empty()
}

pub(super) fn x86_flag_input_elisions(input: &Input<'_>) -> bool {
    abi_elisions(input) && input.isa == "x86"
}

/// The x86 lifter reserves input channel 0, bv16, for undefined flags
/// (distinct from its undefined data-result channel). Do not apply that
/// namespace to substituted contract bodies.
pub(super) fn undefined_flags(input: &Input<'_>, entry: Address, op: &Op) -> bool {
    x86_flag_input_elisions(input)
        && !input.discovery.is_declared(entry)
        && matches!(op, Op::ReadInput(0, Width::B16))
}

/// Peel the original def-use graph backwards from dead flag writes. A
/// projection or parameter can discharge its sources only when every use
/// has joined the proof. Unused lanes never enter the worklist, and a
/// forwarding cycle always has at least one outstanding use.
fn flag_only_inputs(
    body: &Function, values: &Values<'_>, dead: &[Vec<bool>],
    params: &HashMap<ValueId, (usize, usize)>, incoming: &[Vec<&Edge>],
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
    // Canonical L1 can already have discarded every projection of this
    // machine-origin input; the ordered input itself remains in the body.
    for (n, b) in body.blocks.iter().enumerate() {
        for (i, inst) in b.insts.iter().enumerate() {
            let [result] = inst.results.as_slice() else { continue; };
            let def = Def { inst, site: Site::Inst(BlockId(n as u32), i), lane: 0 };
            if !dead[n][i] && !pending.contains_key(&result.id) && flag_input(def) { inputs.insert(def.site); }
        }
    }
    while let Some(arg) = work.pop() {
        let Some(id) = value(arg) else { continue; };
        let Some(remaining) = pending.get_mut(&id) else { continue; };
        *remaining -= 1;
        if *remaining != 0 { continue; }
        if let Some(&(n, lane)) = params.get(&id) {
            work.extend(incoming[n].iter().map(|edge| &edge.args[lane]));
            continue;
        }
        let Some(def) = values.def(arg) else { continue; };
        if projection(&def.inst.op) {
            work.extend(&def.inst.args);
        } else if let Site::Inst(block, i) = def.site && !dead[index(block)][i] && flag_input(def) {
            inputs.insert(def.site);
        }
    }
    inputs
}

/// Sweep unused producers and block parameters together. A cycle of
/// parallel edge bindings is live only when an emitted operation needs it.
/// Memory and input reads are roots unless separately discharged.
#[allow(clippy::too_many_arguments, reason = "borrowed rendering and def-use facts")]
pub(super) fn elide_producers<'a, A: Iterator<Item = &'a Operand>>(
    body: &'a Function,
    values: &Values<'a>,
    dead: &mut [Vec<bool>],
    rendered: &[Vec<&'a Operand>],
    aliases: &HashMap<ValueId, &'a Operand>,
    args: impl Fn(Site, &'a Inst) -> A,
    removable_read: impl Fn(Def<'_>) -> bool,
    flag_input: impl Fn(Def<'_>) -> bool,
    flag_write: impl Fn(RegId, Width) -> bool,
) -> HashSet<ValueId> {
    let mut incoming = vec![Vec::new(); body.blocks.len()];
    let mut params = HashMap::new();
    for (n, b) in body.blocks.iter().enumerate() {
        for (i, p) in b.params.iter().enumerate() { params.insert(p.id, (n, i)); }
        for edge in b.term.edges() { incoming[index(edge.block)].push(edge); }
    }
    let flag_inputs = flag_only_inputs(body, values, dead, &params, &incoming, flag_input, flag_write);
    let removable = |site, inst| inst_is_removable(site, inst, &removable_read, &flag_inputs);
    let mut work = Vec::new();
    for (n, b) in body.blocks.iter().enumerate() {
        let block = BlockId(n as u32);
        for (i, inst) in b.insts.iter().enumerate() {
            let site = Site::Inst(block, i);
            if !dead[n][i] && !removable(site, inst) { work.extend(args(site, inst)); }
        }
        work.extend(rendered[n].iter().copied());
    }
    let mut live = HashSet::new();
    let mut live_params = HashSet::new();
    while let Some(arg) = work.pop() {
        let arg = resolve_alias(aliases, arg);
        let Some(id) = value(arg).filter(|&id| live.insert(id)) else { continue; };
        if let Some(&(n, i)) = params.get(&id) {
            live_params.insert(id);
            work.extend(incoming[n].iter().map(|edge| &edge.args[i]));
        } else if let Some(def) = values.def(arg) {
            work.extend(args(def.site, def.inst));
        }
    }
    for (n, b) in body.blocks.iter().enumerate() {
        for (i, inst) in b.insts.iter().enumerate() {
            // A later recovery can look through an earlier slice and name
            // its original base again. Recompute producer demand, rather than
            // accumulating stale deaths. Independent effect elisions (stores,
            // commits and forwarded reads) stand unless a result is needed.
            if inst.results.iter().any(|b| live.contains(&b.id)) {
                dead[n][i] = false;
            } else if removable(Site::Inst(BlockId(n as u32), i), inst) {
                dead[n][i] = true;
            }
        }
    }
    live_params
}

fn inst_is_removable(
    site: Site, inst: &Inst, removable_read: &impl Fn(Def<'_>) -> bool, flag_inputs: &HashSet<Site>,
) -> bool {
    inst.op.is_total_pure() || removable_read(Def { inst, site, lane: 0 }) || flag_inputs.contains(&site)
}

pub(super) fn resolve_alias<'a>(aliases: &HashMap<ValueId, &'a Operand>, mut arg: &'a Operand) -> &'a Operand {
    while let Some(base) = value(arg).and_then(|id| aliases.get(&id)) { arg = base; }
    arg
}

pub(super) fn observes_snapshot(input: &Input<'_>, values: &Values<'_>, inst: &Inst) -> bool {
    if let Op::Fp(fp) = inst.op {
        let mode = inst.args.last().expect("FP rounding operand");
        let valid_mode = values.small(mode).is_some_and(|bits| bits <= 3)
            || values.width(mode).bits() <= 2
            || values.def(mode).is_some_and(|def| {
                matches!(def.inst.op, Op::Concat)
                    && values.small(&def.inst.args[0]) == Some(0)
                    && values.width(&def.inst.args[1]).bits() <= 2
                || matches!(def.inst.op, Op::ZExt(Width::B3))
                    && values.width(&def.inst.args[0]).bits() <= 2
            });
        return fp.policy.trap_subnormal || !valid_mode;
    }
    input.memory.register_effect(&inst.op) != RegisterEffect::Preserve
}

/// A later capture (or a pending write) still has the same control bits
/// on *every* incoming path. Joins are allowed, calls and clobbers are not.
/// The visited set also bounds the proof on cyclic control flow.
#[allow(clippy::too_many_arguments, reason = "borrowed CFG, model and exact capture/use coordinates")]
pub(super) fn current_control(
    input: &Input<'_>, body: &Function, cfg: &Cfg, values: &Values<'_>, model: StatusRegisterModel,
    root: &Operand, (block, end): (usize, usize), mask: u64,
) -> bool {
    let Some(Def { site: Site::Inst(origin, capture), .. }) = values.def(root) else { return false; };
    if !cfg.dominates(index(origin), block) { return false; }
    let mut seen = HashSet::new();
    let mut work = vec![(block, end)];
    while let Some((n, end)) = work.pop() {
        let start = if n == index(origin) { capture + 1 } else { 0 };
        if start > end || body.blocks[n].insts[start..end].iter().any(|other| {
            if matches!(other.op, Op::WriteReg(r, _) if r == model.reg) {
                if mask & !model.control != 0 {
                    model.sticky_base(values, &other.args[0]) != Some(root)
                } else {
                    model.control_origin(values, &other.args[0], mask) != Some(root)
                }
            } else {
                input.memory.register_effect(&other.op) == RegisterEffect::Clobber
            }
        }) { return false; }
        if n == index(origin) { continue; }
        for &pred in &cfg.pred[n] {
            if !seen.insert(pred) { continue; }
            if !cfg.dominates(index(origin), pred) || matches!(body.blocks[pred].term, Term::Call { .. }) { return false; }
            work.push((pred, body.blocks[pred].insts.len()));
        }
    }
    true
}

fn current_status_base(input: &Input<'_>, body: &Function, cfg: &Cfg, values: &Values<'_>, model: StatusRegisterModel,
    (n, i): (usize, usize),
) -> bool {
    let Some(root) = model.sticky_base(values, &body.blocks[n].insts[i].args[0]) else { return false; };
    current_control(input, body, cfg, values, model, root, (n, i), u64::from(u32::MAX) & !model.sticky)
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct ElidedStatus {
    pub elided: usize,
    pub retained: usize,
}

/// Elide only sticky updates that leave the current control word intact.
/// A full-word save, status projection, or observed host call keeps the chain.
#[allow(clippy::too_many_arguments, reason = "borrowed CFG, ABI and rendering facts")]
pub(super) fn elide_status<'a>(
    input: &Input<'_>, entry: Address, body: &'a Function, cfg: &Cfg, values: &Values<'a>,
    dead: &mut [Vec<bool>], rendered: &[Vec<&'a Operand>], edge_starts: Option<&[usize]>,
    guard_controls: &[Option<&'a Operand>],
    observes: impl Fn(usize, RegId) -> bool,
    tails: &[bool], omitted: &[bool], observes_return: bool,
) -> (HashMap<ValueId, &'a Operand>, ElidedStatus) {
    let mut aliases = HashMap::new();
    if !abi_elisions(input) || input.discovery.is_declared(entry) {
        return (aliases, ElidedStatus::default());
    }
    let Some(model) = StatusRegisterModel::fp(input) else { return (aliases, ElidedStatus::default()); };
    let reg = model.reg;
    let mut updates = HashMap::new();
    let mut unelidable_retained = 0usize;
    let observes_status = |inst: &Inst| observes_snapshot(input, values, inst);
    let mut candidates = HashMap::new();
    for (n, b) in body.blocks.iter().enumerate() {
        for (i, inst) in b.insts.iter().enumerate() {
            if dead[n][i] || inst.op != Op::WriteReg(reg, Width::B32) { continue; }
            let mut arg = &inst.args[0];
            if model.sticky_parts(values, arg).is_none() { continue; }
            if !current_status_base(input, body, cfg, values, model, (n, i)) {
                unelidable_retained += 1;
                continue;
            }
            updates.insert((n, i), arg);
            while let Some((base, _)) = model.sticky_parts(values, arg) {
                let def = values.def(arg).expect("sticky update has a definition");
                candidates.insert(def.inst.results[0].id, (base, def.site));
                arg = base;
            }
        }
    }
    if updates.is_empty() { return (aliases, ElidedStatus { elided: 0, retained: unelidable_retained }); }

    let joins = SsaJoins::build(body);
    let mut work = Vec::new();
    for (n, b) in body.blocks.iter().enumerate() {
        let non_edge_len = edge_starts.map_or(rendered[n].len(), |starts| starts[n]);
        work.extend(rendered[n][..non_edge_len].iter().copied().map(|arg| {
            let mask = if guard_controls[n].is_some_and(|control| std::ptr::eq(arg, control)) {
                !model.status()
            } else { u64::MAX };
            (arg, mask)
        }));
        for (i, inst) in b.insts.iter().enumerate() {
            if !dead[n][i] && !inst.op.is_total_pure() && !updates.contains_key(&(n, i)) {
                work.extend(inst.args.iter().map(|arg| (arg, u64::MAX)));
            }
        }
    }
    let mut demanded = HashMap::new();
    let mut reads = HashSet::new();
    let mut live = vec![false; body.blocks.len()];
    let mut kept = HashSet::new();
    loop {
        if values.fp_demands(model, &joins, &mut work, &mut demanded, |def| { reads.insert(def.site); }) {
            // Budget exhausted: widen conservatively and skip elision/aliasing.
            return (HashMap::new(), ElidedStatus { elided: 0, retained: unelidable_retained + updates.len() });
        }
        let before = |n: usize, live: &[bool], kept: &mut HashSet<_>, work: &mut Vec<_>| {
            let b = &body.blocks[n];
            let machine_return = input.analysis.frames.get(&entry)
                .is_some_and(|f| f.machine_returns.contains_key(&BlockId(n as u32)));
            let mut status = b.term.edges().any(|edge| live[index(edge.block)])
                || observes(n, reg) || !omitted[n] && matches!(b.term, Term::TrapExit(_))
                || observes_return && (matches!(b.term, Term::Return(_)) || machine_return || tails[n])
                || matches!(b.term, Term::IndirectJump { .. }) && !tails[n] && !machine_return;
            for (i, inst) in b.insts.iter().enumerate().rev() {
                if dead[n][i] {
                    // A rendered resuming guard still executes its callback.
                    status |= matches!(b.term, Term::Jump(_)) && matches!(inst.op, Op::Trap(_)) && observes_status(inst);
                    continue;
                }
                if matches!(inst.op, Op::WriteReg(r, _) if r == reg) {
                    if let Some(&arg) = updates.get(&(n, i)) && status && kept.insert((n, i)) {
                        work.push((arg, model.status()));
                    }
                    status = false;
                } else {
                    status |= reads.contains(&Site::Inst(BlockId(n as u32), i))
                        || observes_status(inst);
                }
            }
            status
        };
        let mut queued = vec![true; live.len()];
        let mut blocks: VecDeque<_> = (0..live.len()).rev().collect();
        while let Some(n) = blocks.pop_front() {
            queued[n] = false;
            if before(n, &live, &mut kept, &mut work) == live[n] { continue; }
            live[n] = !live[n];
            for &p in &cfg.pred[n] {
                if !std::mem::replace(&mut queued[p], true) { blocks.push_back(p); }
            }
        }
        if work.is_empty() { break; }
    }
    let mut stats = ElidedStatus { elided: 0, retained: unelidable_retained };
    for (n, i) in updates.into_keys() {
        if !kept.contains(&(n, i)) {
            dead[n][i] = true;
            stats.elided += 1;
        } else {
            stats.retained += 1;
        }
    }
    for (id, (base, site)) in candidates {
        if demanded.get(&id).is_none_or(|mask| mask & model.status() == 0) && let Site::Inst(block, i) = site {
            // Record the exact replacement used by control-only operands.
            aliases.insert(id, base);
            // Peel the unused status operand in the regular producer sweep.
            dead[index(block)][i] = true;
        }
    }
    (aliases, stats)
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
