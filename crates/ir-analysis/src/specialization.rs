//! Bounded demand planning and proof-only slicing of canonical analysis CFGs.
use crate::{
    extract::destination,
    frame::Frame,
    model::{AccessKind, Field},
    module::{self, AnalysisTimes, Scheme},
    timing::Timer,
    value::{self, AbsVal, ValueAnalysis},
};
use arch_common::Abi;
use ir_core::{ast::*, provenance::{Address, Provenance, Site}, verify::verify};
use ir_passes::ReadOnlyImage;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    sync::{Arc, atomic::{AtomicU64, Ordering}},
    time::Duration,
};

/// Total admitted keys per callee. Switch-dispatched accessors can use one
/// exact selector per field; ranges share this budget without displacing them.
const MAX_KEYS: usize = 96;
const MAX_CANDIDATES: usize = 4 * MAX_KEYS;
const MAX_RANGE_KEYS: usize = 4;
const MAX_RANGE_CANDIDATES: usize = 4 * MAX_RANGE_KEYS;
const MAX_BLOCKS: usize = 768;
const MAX_OPS: usize = 12_000;
/// Guarded-variant nodes one function's variants may hold: [`build`] stays
/// within it. Callers keep every built variant as long as the generic scheme.
pub const MAX_HELD_NODES: usize = 128_000;
const MAX_SOLVE_NODES: usize = 12_000;
const MAX_WITNESSES: usize = 128;
/// Requester entries the planner records across all callees. Past it a callee's
/// requesters are no longer tracked; variants live as long as their generic
/// scheme either way, so the bound costs no precision.
const MAX_REQUESTERS: usize = 1 << 22;

#[derive(Clone, Copy)]
pub struct RegisterContext<'a, 'image> {
    pub abi: &'a Abi<'a>,
    pub image: Option<&'a ReadOnlyImage<'image>>,
}

impl RegisterContext<'_, '_> {
    /// Reachability conditional on one complete tuple, not the union of
    /// independent single-argument specializations.
    pub fn invocation(self, f: &Function, arguments: &[Key]) -> Result<ValueAnalysis, String> {
        let entry: Vec<_> = arguments.iter().copied().map(Key::entry).collect();
        value::analyze_invocation(f, self.image, &entry, value::CallFacts::default())
    }
    pub fn analyze(self, f: &Function, key: Option<Key>, frame: Option<&Frame>) -> Result<ValueAnalysis, String> {
        self.analyze_proven(f, key, frame, None, None)
    }

    /// `returns` are the callees' generic return summaries, where they are
    /// known: planning precedes them, and has none.
    fn analyze_proven(
        self, f: &Function, key: Option<Key>, frame: Option<&Frame>, preserves: Option<&value::Preserves<'_>>,
        returns: Option<&dyn value::Returns>,
    ) -> Result<ValueAnalysis, String> {
        let entry = key.map(Key::entry);
        let calls = value::CallFacts { preserves, returns };
        if let Some(frame) = frame {
            value::analyze_frame_registers(f, self.image, self.abi, entry, frame, calls,
                value::SpillFacts::GuardValues)
        } else {
            value::analyze_registers(f, self.image, entry, calls)
        }
    }
}

/// The generic return summaries of retained callee schemes, each where the
/// link bit its call establishes lets it hold.
struct SchemeReturns<'a> {
    imports: &'a BTreeMap<Address, Scheme>,
    tokens: &'a crate::extract::CallTokens,
}

impl value::Returns for SchemeReturns<'_> {
    fn at(&self, term: &Term) -> Option<&value::ReturnValues> {
        let values = self.imports.get(&destination(term)?)?.return_values();
        values.applies(self.tokens.bit(term)).then_some(values)
    }
}

/// An inclusive unsigned interval of one register at a callee's external
/// entry. A constant is a singleton interval.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Key {
    pub reg: RegId,
    pub width: Width,
    low: u64,
    high: u64,
}

impl Key {
    pub fn constant(reg: RegId, width: Width, bits: u64) -> Self {
        Self { reg, width, low: bits, high: bits }
    }

    pub fn bounds(self) -> (u64, u64) { (self.low, self.high) }

    pub fn is_range(self) -> bool { self.low != self.high }

    pub(crate) fn entry(self) -> (RegId, AbsVal) {
        let value = if self.is_range() {
            AbsVal::top(self.width).restrict_unsigned(self.low, self.high).expect("valid key interval")
        } else {
            AbsVal::constant(self.width, self.low)
        };
        (self.reg, value)
    }

    fn at(ranges: &ValueAnalysis, block: BlockId, reg: RegId) -> Option<Self> {
        let value = ranges.register(block, reg)?;
        let (low, high) = value.unsigned()?;
        // Demand only tight intervals (at most half the word domain). This is
        // a build filter, not an assumption about the values between endpoints.
        let width = value.width();
        (low == high || high - low < (1 << (width.bits() - 1))).then_some(Self { reg, width, low, high })
    }

    pub(crate) fn select<T>(keys: &BTreeMap<Self, T>, ranges: &ValueAnalysis, block: BlockId) -> Option<Self> {
        let mut last = None;
        let mut proved = None;
        let mut range = None;
        for &key in keys.keys() {
            if last.replace(key.reg) != Some(key.reg) {
                proved = Self::at(ranges, block, key.reg);
                if let Some(actual) = proved && !actual.is_range() && keys.contains_key(&actual) {
                    return Some(actual);
                }
            }
            if let Some(actual) = proved
                && key.is_range() && actual.width == key.width
                && key.low <= actual.low && actual.high <= key.high
                && range.is_none_or(|best: Self| best.reg == key.reg && key.high - key.low < best.high - best.low)
            {
                range = Some(key);
            }
        }
        range
    }
}

#[derive(Default)]
pub struct Counts {
    pub built: usize,
    pub used: usize,
    pub fallback: usize,
    pub solver_nodes: usize,
    pub peak_held_nodes: usize,
    pub kernel_solve: Duration,
    pub witnesses: Vec<Applied>,
    /// Variants selected at call sites since the caller last drained this list.
    pub uses: Vec<(Address, Key)>,
}

pub struct Applied {
    pub caller: Address,
    pub callee: Address,
    pub source: Address,
    pub key: Key,
}

impl Counts {
    pub fn witness(&mut self, caller: Address, callee: Address, source: Option<Address>, key: Key) {
        if self.witnesses.len() < MAX_WITNESSES && let Some(source) = source {
            self.witnesses.push(Applied { caller, callee, source, key });
        }
    }

    /// Add another run's counts (in its order: witnesses stay a bounded prefix).
    pub fn absorb(&mut self, other: Counts) {
        self.built += other.built;
        self.used += other.used;
        self.fallback += other.fallback;
        self.solver_nodes += other.solver_nodes;
        self.peak_held_nodes = self.peak_held_nodes.max(other.peak_held_nodes);
        self.kernel_solve += other.kernel_solve;
        let room = MAX_WITNESSES.saturating_sub(self.witnesses.len());
        self.witnesses.extend(other.witnesses.into_iter().take(room));
    }
}

// Schedule at most the first 16 ABI argument lanes. Dependency information
// here is deliberately only a scheduling hint: no variant is ever selected by
// these masks. In particular a forwarded key may be transformed or clobbered.
type Mask = u16;
fn lane(abi: &Abi<'_>, reg: RegId) -> Mask {
    abi.args.iter().take(Mask::BITS as usize).position(|&r| r == reg).map_or(0, |i| 1 << i)
}

fn lanes(mut mask: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 { return None; }
        let bit = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(bit)
    })
}

fn clobbers_registers(op: &Op) -> bool {
    ir_core::MemoryContract::Normal.register_effect(op) == ir_core::memory::RegisterEffect::Clobber
}

struct Call {
    block: BlockId,
    target: Address,
    possible_constants: Mask,
    forwarded: [Mask; Mask::BITS as usize],
}

#[derive(Default)]
struct RegisterFlow {
    carried: Mask,
    reads: Mask,
    writes: Mask,
    incoming: Mask,
    after_call: bool,
    seen: bool,
    queued: bool,
}

// Overapproximate which registers could be bound at a direct site, not their
// values. A fresh read can only produce Top; keep its alias for a subsequent
// block, where a branch test might refine it. Writes can bind values even
// after a call or host register clobber.
fn mark_possible_constants(f: &Function, abi: &Abi<'_>, calls: &mut [Call]) -> bool {
    if calls.is_empty() { return false; }
    let mut flows: Vec<_> = f.blocks.iter().map(|block| {
        let mut flow = RegisterFlow { carried: Mask::MAX, ..RegisterFlow::default() };
        for inst in &block.insts {
            match inst.op {
                Op::ReadReg(reg, _) => flow.reads |= lane(abi, reg),
                Op::WriteReg(reg, _) => flow.writes |= lane(abi, reg),
                _ if clobbers_registers(&inst.op) => {
                    flow.carried = 0;
                    flow.reads = 0;
                    flow.writes = 0;
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadMem(_) | Op::WriteMem(_)
                | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {}
            }
        }
        flow
    }).collect();
    let mut queue = VecDeque::from([0]);
    flows[0].seen = true;
    flows[0].queued = true;
    // At most one initial visit, one per newly incoming lane and one from a call.
    while let Some(i) = queue.pop_front() {
        let flow = &mut flows[i];
        flow.queued = false;
        // The pre-scan has no callee proofs. Keep its known-key candidates
        // separate from sites that may discover a new key in the region pass.
        let is_call = matches!(f.blocks[i].term, Term::Call { .. });
        let after_call = flow.after_call || is_call;
        let outgoing = if is_call { 0 } else { (flow.incoming & flow.carried) | flow.writes | flow.reads };
        for edge in f.blocks[i].term.edges() {
            let next = &mut flows[edge.block.0 as usize];
            let changed = !next.seen || outgoing & !next.incoming != 0 || after_call && !next.after_call;
            next.incoming |= outgoing;
            next.after_call |= after_call;
            next.seen = true;
            if changed && !next.queued {
                next.queued = true;
                queue.push_back(edge.block.0 as usize);
            }
        }
    }
    let mut may_prove_later = false;
    for call in calls {
        let flow = &flows[call.block.0 as usize];
        if flow.seen {
            call.possible_constants = (flow.incoming & flow.carried) | flow.writes;
            may_prove_later |= flow.after_call;
        }
    }
    may_prove_later
}

/// A scheduling slice from effective addresses and computed call operands.
/// Register reads may depend on any local write; the guarded analysis, not
/// this backward walk, establishes which values actually reach a Select.
#[derive(Default)]
struct SelectUses<'a> {
    defs: HashMap<ValueId, (Site, &'a Inst)>,
    incoming: HashMap<ValueId, Vec<&'a Operand>>,
    sites: BTreeSet<Site>,
}

impl<'a> SelectUses<'a> {
    fn new(f: &'a Function) -> Self {
        let mut out = Self::default();
        if !f.blocks.iter().flat_map(|b| &b.insts).any(|i| i.op == Op::Select) {
            return out;
        }
        let mut pending = Vec::new();
        let mut writes = HashMap::<RegId, Vec<&Operand>>::new();
        for (i, block) in f.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            for (at, inst) in block.insts.iter().enumerate() {
                for result in &inst.results {
                    out.defs.insert(result.id, (Site::Inst(id, at), inst));
                }
                if matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_)) {
                    pending.push(&inst.args[0]);
                } else if let Op::WriteReg(reg, _) = inst.op {
                    writes.entry(reg).or_default().push(&inst.args[0]);
                }
            }
            if let Term::Call { context, target, .. } = &block.term {
                pending.extend([context, target]);
            }
            for edge in block.term.edges() {
                for (param, arg) in f.blocks[edge.block.0 as usize].params.iter().zip(&edge.args) {
                    out.incoming.entry(param.id).or_default().push(arg);
                }
            }
        }
        let mut seen = BTreeSet::new();
        while let Some(operand) = pending.pop() {
            let Operand::Value(id) = *operand else { continue };
            if !seen.insert(id) { continue; }
            if let Some(&(site, inst)) = out.defs.get(&id) {
                if inst.op == Op::Select {
                    out.sites.insert(site);
                }
                if let Op::ReadReg(reg, _) = inst.op && let Some(writes) = writes.remove(&reg) {
                    pending.extend(writes);
                }
                // A load's address is already a root. Its payload can also
                // feed the condition or an arm through the SSA use chain.
                pending.extend(&inst.args);
            } else if let Some(args) = out.incoming.get(&id) {
                pending.extend(args);
            }
        }
        out
    }

    fn resolved(&self, f: &Function, base: &ValueAnalysis, guarded: &ValueAnalysis) -> BTreeMap<Site, usize> {
        self.sites.iter().filter_map(|&site| {
            let Site::Inst(block, at) = site else { unreachable!() };
            let inst = &f.blocks[block.0 as usize].insts[at];
            let [cond, yes, no] = inst.args.as_slice() else { unreachable!("verified select") };
            if yes == no || !base.reachable(block) || singleton(base, block, cond).is_some() {
                return None;
            }
            Some((site, if singleton(guarded, block, cond)? == 0 { 2 } else { 1 }))
        }).collect()
    }

    /// Peel native-width additions/subtractions of known constants. Keeping
    /// an SSA root rather than guessing register or memory aliases lets us
    /// prove unequal displacements without assuming any concrete base.
    fn affine<'b>(&'b self, mut operand: &'b Operand, block: BlockId, base: &ValueAnalysis) -> (Option<ValueId>, u64) {
        let mut offset = 0u64;
        // Bound this per-use test even when many accesses share a long chain.
        for _ in 0..16 {
            if let Some(value) = singleton(base, block, operand) {
                return (None, offset.wrapping_add(value));
            }
            let Operand::Value(id) = *operand else { return (None, offset) };
            let Some(&(_, inst)) = self.defs.get(&id) else { return (Some(id), offset) };
            let step = match (&inst.op, inst.args.as_slice()) {
                (Op::Binary(Binary::Add | Binary::Sub), [lhs, rhs]) => {
                    if let Some(delta) = singleton(base, block, rhs) {
                        Some((lhs, if inst.op == Op::Binary(Binary::Sub) { delta.wrapping_neg() } else { delta }))
                    } else if inst.op == Op::Binary(Binary::Add) {
                        singleton(base, block, lhs).map(|delta| (rhs, delta))
                    } else {
                        None
                    }
                }
                _ => None,
            };
            let Some((next, delta)) = step else { return (Some(id), offset) };
            offset = offset.wrapping_add(delta);
            operand = next;
        }
        match operand {
            Operand::Value(id) => (Some(*id), offset),
            Operand::Imm(bits) => (None, offset.wrapping_add(bits.low_u64())),
        }
    }

    /// Proof candidates for a changed projected argument field. Recognize
    /// entry-relative addresses, not arbitrary SSA roots or local frame slots.
    fn argument_fields(
        &self, f: &Function, abi: &Abi<'_>, base: &ValueAnalysis, choices: &BTreeMap<Site, usize>,
    ) -> BTreeSet<((RegId, Field), (RegId, Field))> {
        let mut fields = BTreeSet::new();
        if choices.is_empty() || f.blocks.iter().any(|b| b.term.edges().any(|e| e.block == BlockId(0))) {
            return fields;
        }
        let mut written = BTreeSet::new();
        let mut roots = HashMap::new();
        for inst in &f.blocks[0].insts {
            if let Op::ReadReg(reg, width) = inst.op
                && width == abi.pointer_width && abi.args.contains(&reg)
                && reg != abi.stack_pointer && !written.contains(&reg)
            {
                roots.insert(inst.results[0].id, reg);
            } else if let Op::WriteReg(reg, _) = inst.op {
                written.insert(reg);
            } else if clobbers_registers(&inst.op) {
                break;
            }
        }
        let arms = |root| {
            let &(site, select) = self.defs.get(&root)?;
            let Site::Inst(at, _) = site else { unreachable!() };
            let &arm = choices.get(&site)?;
            Some([self.affine(&select.args[arm], at, base), self.affine(&select.args[3 - arm], at, base)])
        };
        for (i, block) in f.blocks.iter().enumerate() {
            let id = BlockId(i as u32);
            for inst in &block.insts {
                let (access, kind) = if let Op::ReadMem(access) = inst.op {
                    (access, AccessKind::Load)
                } else if let Op::WriteMem(access) = inst.op {
                    (access, AccessKind::Store)
                } else {
                    continue;
                };
                let address = &inst.args[0];
                let width = abi.pointer_width;
                if width.bits() > 64 || base.operand(id, address).is_none_or(|value| value.width() != width) { continue; }
                let (Some(root), bias) = self.affine(address, id, base) else { continue; };
                let candidate = arms(root).or_else(|| {
                    let &(_, offset) = self.defs.get(&root)?;
                    let Op::Binary(Binary::Add | Binary::Sub) = offset.op else { return None };
                    for side in 0..=usize::from(offset.op == Op::Binary(Binary::Add)) {
                        let (Some(base_root), base_bias) = self.affine(&offset.args[side], id, base) else { continue; };
                        let (Some(index), index_bias) = self.affine(&offset.args[1 - side], id, base) else { continue; };
                        if let Some([(None, chosen), (None, excluded)]) = arms(index) {
                            let at = |delta: u64| {
                                let delta = delta.wrapping_add(index_bias);
                                let delta = if offset.op == Op::Binary(Binary::Sub) { delta.wrapping_neg() } else { delta };
                                (Some(base_root), base_bias.wrapping_add(delta))
                            };
                            return Some([at(chosen), at(excluded)]);
                        }
                    }
                    None
                });
                let Some([chosen, excluded]) = candidate else { continue; };
                let field = |(root, offset): (Option<ValueId>, u64)| {
                    let &reg = roots.get(&root?)?;
                    let shift = 64 - width.bits();
                    let offset = ((offset.wrapping_add(bias) << shift) as i64) >> shift;
                    Some((reg, Field { offset, ..Field::observed(access.width, access.endian, kind) }))
                };
                if let Some((chosen, excluded)) = field(chosen).zip(field(excluded)) && chosen != excluded {
                    fields.insert((chosen, excluded));
                }
            }
        }
        fields
    }

    fn direct_calls(
        &self, f: &Function, base: &ValueAnalysis, guarded: &ValueAnalysis, choices: &BTreeMap<Site, usize>,
        imported: impl Fn(Address) -> bool,
    ) -> BTreeMap<BlockId, (Bits, Bits)> {
        if choices.is_empty() { return BTreeMap::new(); }
        let constant = |values: &ValueAnalysis, id, arg| {
            let value = values.operand(id, arg)?;
            Some(Bits::from_u64(value.width(), singleton(values, id, arg)?))
        };
        let depends = |arg, id| {
            if singleton(base, id, arg).is_some() { return false; }
            let mut pending = vec![arg];
            let mut seen = HashSet::new();
            while let Some(operand) = pending.pop() {
                let Operand::Value(value) = operand else { continue };
                if !seen.insert(*value) { continue; }
                let Some(&(site, inst)) = self.defs.get(value) else {
                    if let Some(args) = self.incoming.get(value) { pending.extend(args); }
                    continue;
                };
                if choices.contains_key(&site) { return true; }
                if inst.op.is_total_pure() {
                    pending.extend(&inst.args);
                }
            }
            false
        };
        f.blocks.iter().enumerate().filter_map(|(i, block)| {
            let id = BlockId(i as u32);
            let Term::Call { context, target, .. } = &block.term else { return None };
            if singleton(base, id, context).is_some() && singleton(base, id, target).is_some() {
                return None;
            }
            let c = constant(guarded, id, context)?;
            let t = constant(guarded, id, target)?;
            let address = Address { context: ContextId(c.low_u64() as u32), pc: t.low_u64() };
            (imported(address) && (depends(context, id) || depends(target, id))).then_some((id, (c, t)))
        }).collect()
    }
}

fn singleton(values: &ValueAnalysis, block: BlockId, operand: &Operand) -> Option<u64> {
    let (low, high) = values.operand(block, operand)?.unsigned()?;
    (low == high).then_some(low)
}

/// Runtime ownership only; never used to order or identify planning output.
#[derive(Clone, Copy, Eq, PartialEq)]
struct CatalogId(u64);

impl Default for CatalogId {
    fn default() -> Self {
        static LAST_ID: AtomicU64 = AtomicU64::new(0);
        let last = LAST_ID.try_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
            .expect("catalog IDs exhausted");
        Self(last + 1)
    }
}

/// What a body's calls pass in the lanes they may pass constants in (see
/// [`Catalog::prescan`]), read before planning knows which lanes it wants.
pub struct Prescan {
    owner: CatalogId,
    analyzed: bool,
    keys: Vec<(usize, usize, Key)>,
}

/// Requested argument lanes in the issuing catalog's call order, produced by [`plan`].
pub struct CallMasks {
    owner: CatalogId,
    masks: Vec<Mask>,
}

/// A planning ticket cannot be applied to this catalog.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PrescanError {
    CatalogMismatch,
    UncoveredLane,
}

struct ArgumentLayout {
    args: Box<[RegId]>,
    pointer_width: Width,
}

impl ArgumentLayout {
    fn matches(&self, abi: &Abi<'_>) -> bool {
        self.args.as_ref() == abi.args && self.pointer_width == abi.pointer_width
    }
}

#[derive(Default)]
pub struct Catalog {
    id: CatalogId,
    abi: Option<ArgumentLayout>,
    body: Option<Arc<Function>>,
    branches: Mask,
    calls: Vec<Call>,
    seeds: Vec<(usize, Key)>,
    captured: bool,
    /// See [`Catalog::planned`].
    planned: bool,
    may_prove_later: bool,
}

impl Catalog {
    pub fn inspect(f: &Function, abi: &Abi<'_>) -> Self {
        let mut out = Self::inspect_hints(f, abi);
        if out.may_resolve() { out.body = Some(Arc::new(f.clone())); }
        out
    }

    /// Retain the inspected body without cloning its IR. Cache reloads can
    /// supply an independently allocated but structurally equal body.
    pub fn inspect_shared(f: &Arc<Function>, abi: &Abi<'_>) -> Self {
        let mut out = Self::inspect_hints(f, abi);
        if out.may_resolve() { out.body = Some(Arc::clone(f)); }
        out
    }

    fn inspect_hints(f: &Function, abi: &Abi<'_>) -> Self {
        let mut out = Self { abi: Some(ArgumentLayout { args: abi.args.into(), pointer_width: abi.pointer_width }),
            ..Self::default() };
        if abi.args.is_empty() || f.blocks.len() > MAX_BLOCKS
            || f.blocks.iter().map(|b| b.insts.len()).sum::<usize>() > MAX_OPS
            || !f.blocks.iter().any(|b| matches!(b.term, Term::BranchIf { .. } | Term::Call { .. })
                || b.insts.iter().any(|i| i.op == Op::Select))
            || verify(f).is_err()
        {
            return out;
        }
        let selects = SelectUses::new(f);
        let mut defs = HashMap::<ValueId, Mask>::new();
        let mut regs = HashMap::<RegId, Mask>::new();
        let deps = |defs: &HashMap<ValueId, Mask>, arg: &Operand| match arg {
            Operand::Imm(_) => 0,
            Operand::Value(id) => defs.get(id).copied().unwrap_or_default(),
        };
        let add = |value: &mut Mask, bits: Mask| {
            let appended = bits & !*value != 0;
            *value |= bits;
            appended
        };
        // A bounded may-depend sweep recognizes selectors through copies,
        // arithmetic, table addressing and callee-saved spills across calls.
        // It intentionally does not try to prove identity forwarding here.
        for _ in 0..4 {
            let mut changed = false;
            for block in &f.blocks {
                for inst in &block.insts {
                    let mut bits = inst.args.iter().fold(0, |bits, arg| bits | deps(&defs, arg));
                    if let Op::ReadReg(reg, _) = inst.op {
                        bits |= lane(abi, reg) | regs.get(&reg).copied().unwrap_or_default();
                    }
                    if bits == 0 { continue; }
                    if let Op::WriteReg(reg, _) = inst.op {
                        changed |= add(regs.entry(reg).or_default(), bits);
                    }
                    for result in &inst.results {
                        changed |= add(defs.entry(result.id).or_default(), bits);
                    }
                }
                for edge in block.term.edges() {
                    for (param, arg) in f.blocks[edge.block.0 as usize].params.iter().zip(&edge.args) {
                        let bits = deps(&defs, arg);
                        if bits != 0 { changed |= add(defs.entry(param.id).or_default(), bits); }
                    }
                }
            }
            if !changed { break; }
        }
        let arguments = abi.args.iter().take(Mask::BITS as usize).fold(0, |mask, &reg| mask | lane(abi, reg));
        for (i, block) in f.blocks.iter().enumerate() {
            if let Term::BranchIf { cond, .. } = &block.term {
                out.branches |= deps(&defs, cond);
            }
            for (at, inst) in block.insts.iter().enumerate() {
                if selects.sites.contains(&Site::Inst(BlockId(i as u32), at)) {
                    out.branches |= deps(&defs, &inst.args[0]);
                }
            }
            if let Some(target) = destination(&block.term) {
                let mut forwarded = [0; Mask::BITS as usize];
                let mut remaining = arguments;
                for inst in block.insts.iter().rev() {
                    if let Op::WriteReg(reg, _) = inst.op {
                        let bit = lane(abi, reg);
                        if remaining & bit != 0 {
                            forwarded[bit.trailing_zeros() as usize] = deps(&defs, &inst.args[0]);
                            remaining &= !bit;
                        }
                    } else if clobbers_registers(&inst.op) {
                        remaining = 0;
                    }
                    if remaining == 0 { break; }
                }
                for n in lanes(remaining) {
                    forwarded[n] = (1 << n) | regs.get(&abi.args[n]).copied().unwrap_or_default();
                }
                out.calls.push(Call { block: BlockId(i as u32), target, possible_constants: 0, forwarded });
            }
        }
        out.may_prove_later = mark_possible_constants(f, abi, &mut out.calls);
        out.planned = true;
        out
    }

    fn matches_body(&self, f: &Function, abi: &Abi<'_>) -> bool {
        self.abi.as_ref().is_some_and(|layout| layout.matches(abi))
            && self.body.as_deref() == Some(f)
    }

    /// Whether the register analysis ran: only then are the sites' keys known.
    fn scan<'a>(
        f: &Function,
        context: RegisterContext<'_, '_>,
        sites: impl Iterator<Item = (usize, &'a mut Call, Mask)>,
        seeds: &mut Vec<(usize, Key)>,
    ) -> bool {
        let Ok(ranges) = context.analyze(f, None, None) else { return false; };
        for (i, call, mask) in sites {
            for n in lanes(mask) {
                if let Some(&reg) = context.abi.args.get(n) && let Some(key) = Key::at(&ranges, call.block, reg) {
                    if !key.is_range() {
                        call.forwarded[n] = 0;
                    }
                    seeds.push((i, key));
                }
            }
        }
        true
    }

    pub fn resolve(&mut self, f: &Function, context: RegisterContext<'_, '_>, masks: &CallMasks) -> Result<(), PrescanError> {
        if masks.owner != self.id || !self.matches_body(f, context.abi) {
            return Err(PrescanError::CatalogMismatch);
        }
        let sites = self.calls.iter_mut().zip(masks.masks.iter().copied()).enumerate().map(|(i, (call, mask))| (i, call, mask));
        self.planned = Self::scan(f, context, sites, &mut self.seeds);
        Ok(())
    }

    /// Whether planning may scan this body: some call may pass a constant the
    /// pre-scan has not already captured.
    pub fn may_resolve(&self) -> bool {
        !self.captured && self.calls.iter().any(|call| call.possible_constants != 0)
    }

    /// What [`Self::resolve`] reads from `f` for a request within each call's
    /// possible constants (all `plan` asks for): the key each call passes in
    /// every such lane. Reads only `self`.
    pub fn prescan(&self, f: &Function, context: RegisterContext<'_, '_>) -> Result<Prescan, PrescanError> {
        if !self.matches_body(f, context.abi) {
            return Err(PrescanError::CatalogMismatch);
        }
        let Ok(ranges) = context.analyze(f, None, None) else {
            return Ok(Prescan { owner: self.id, analyzed: false, keys: Vec::new() });
        };
        let keys = self.calls.iter().enumerate().flat_map(|(i, call)| {
            let ranges = &ranges;
            lanes(call.possible_constants).filter_map(move |n| {
                let &reg = context.abi.args.get(n)?;
                Key::at(ranges, call.block, reg).map(|key| (i, n, key))
            })
        }).collect();
        Ok(Prescan { owner: self.id, analyzed: true, keys })
    }

    /// [`Self::resolve`] from this catalog's prescan: the requested lanes'
    /// keys, in site and lane order. Errors leave the catalog unchanged.
    pub fn resolve_prescanned(&mut self, prescan: &Prescan, masks: &CallMasks) -> Result<(), PrescanError> {
        if prescan.owner != self.id || masks.owner != self.id {
            return Err(PrescanError::CatalogMismatch);
        }
        if self.calls.iter().zip(&masks.masks).any(|(call, &mask)| mask & !call.possible_constants != 0) {
            return Err(PrescanError::UncoveredLane);
        }
        self.planned = prescan.analyzed;
        for &(i, n, key) in &prescan.keys {
            if masks.masks.get(i).is_some_and(|&mask| mask & (1 << n) != 0) {
                if !key.is_range() {
                    self.calls[i].forwarded[n] = 0;
                }
                self.seeds.push((i, key));
            }
        }
        Ok(())
    }

    /// False if the caller may still discover a key in the region pass, either
    /// because it wasn't scanned or distinct call sites may be linked by a
    /// callee preservation proof. Don't release its variants based on pre-scan keys.
    pub fn planned(&self) -> bool { self.planned && !self.may_prove_later }

    /// There is no body to borrow later when the canonical cache is disabled
    /// or rejects this artifact. Capture seeds while the verified body is live.
    pub fn capture_uncached(&mut self, f: &Function, context: RegisterContext<'_, '_>) -> usize {
        let lanes = self.calls.iter().map(|call| call.possible_constants.count_ones() as usize).sum();
        if lanes != 0 {
            if !self.matches_body(f, context.abi) { return 0; }
            let sites = self.calls.iter_mut().enumerate().map(|(i, call)| {
                let mask = call.possible_constants;
                (i, call, mask)
            });
            self.planned = Self::scan(f, context, sites, &mut self.seeds);
            self.body = None;
        }
        self.captured = true;
        lanes
    }

    fn interested(&self, target_mask: impl Fn(Address) -> Mask) -> Mask {
        let mut interested = self.branches;
        for call in &self.calls {
            for n in lanes(target_mask(call.target)) {
                interested |= call.forwarded[n];
            }
        }
        interested
    }
}

#[derive(Default)]
pub struct Demand {
    interested: Mask,
    counts: BTreeMap<Key, usize>,
    ranges: usize,
    /// Catalog indices of the callers whose sites or forwarded keys requested each key.
    requesters: BTreeMap<Key, BTreeSet<usize>>,
    /// The planner-wide requester budget ran out while recording this callee.
    untracked: bool,
}

impl Demand {
    pub fn candidate(&self) -> bool { self.interested != 0 }

    pub fn requested(&self) -> bool { !self.counts.is_empty() }

    pub fn keys(&self) -> impl Iterator<Item = Key> {
        self.requests().take(MAX_KEYS)
    }

    /// Exact requests first, then at most MAX_RANGE_KEYS tight intervals. Each
    /// kind is sorted by decreasing demand.
    pub fn requests(&self) -> impl Iterator<Item = Key> {
        let mut keys: Vec<_> = self.counts.iter().map(|(&key, &n)| (key.is_range(), std::cmp::Reverse(n), key)).collect();
        keys.sort_unstable();
        let mut ranges = 0;
        keys.into_iter().filter_map(move |(range, _, key)| {
            ranges += usize::from(range);
            (ranges <= MAX_RANGE_KEYS).then_some(key)
        })
    }

    /// The callers that requested an admitted key: the planner's register analysis
    /// found it at their call sites, or they forward one of their own keys (assumed
    /// unchanged: forwarding is a may-depend relation, so a caller that transforms
    /// its key may select a different one). Empty when [`Demand::untracked`].
    pub fn requesters(&self, key: Key) -> impl Iterator<Item = usize> + '_ {
        self.requesters.get(&key).into_iter().flatten().copied()
    }

    /// The requesters of this callee are not tracked (see [`MAX_REQUESTERS`]).
    pub fn untracked(&self) -> bool { self.untracked }

    fn record(&mut self, abi: &Abi<'_>, key: Key, weight: usize, requester: usize, budget: &mut usize) {
        if self.interested & lane(abi, key.reg) != 0 {
            if !self.counts.contains_key(&key) {
                if key.is_range() {
                    if self.ranges == MAX_RANGE_CANDIDATES { return; }
                    self.ranges += 1;
                } else if self.counts.len() - self.ranges == MAX_CANDIDATES {
                    return;
                }
            }
            let count = self.counts.entry(key).or_default();
            *count = count.saturating_add(weight);
            // Subsets may select a range nobody explicitly requested at
            // their site. Keep it until generic release or LRU eviction.
            if self.untracked || key.is_range() {
                return;
            }
            if *budget == 0 {
                self.untracked = true;
                self.requesters.clear();
            } else if self.requesters.entry(key).or_default().insert(requester) {
                *budget -= 1;
            }
        }
    }
}

/// An inspected catalog's argument layout differs from the planner's ABI.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlanAbiMismatch {
    pub catalog: usize,
}

pub fn plan(
    catalog: &mut [Catalog],
    addresses: &BTreeMap<Address, usize>,
    components: &[Vec<usize>],
    component: &[usize],
    abi: &Abi<'_>,
    mut resolve: impl FnMut(usize, &mut Catalog, &CallMasks, usize),
) -> Result<Vec<Demand>, PlanAbiMismatch> {
    if let Some(catalog) = catalog.iter().position(|item| item.abi.as_ref().is_some_and(|layout| !layout.matches(abi))) {
        return Err(PlanAbiMismatch { catalog });
    }
    let mut demands: Vec<_> = (0..catalog.len()).map(|_| Demand::default()).collect();
    let mut budget = MAX_REQUESTERS;
    let order = || components.iter().enumerate().flat_map(|(id, m)| m.iter().map(move |&i| (id, i)));
    let target_mask = |demands: &[Demand], id, target| {
        addresses.get(&target).filter(|&&j| component[j] != id).map_or(0, |&j| demands[j].interested)
    };
    for (id, i) in order() {
        demands[i].interested = catalog[i].interested(|target| target_mask(&demands, id, target));
    }
    let mut masks = Vec::new();
    for (id, i) in order() {
        let item = &mut catalog[i];
        if item.calls.is_empty() { continue; }
        masks.clear();
        let mut interested = item.branches;
        let mut count = 0;
        for call in &item.calls {
            let requested = target_mask(&demands, id, call.target);
            let exact = if item.captured { 0 } else { requested & call.possible_constants };
            masks.push(exact);
            count += exact.count_ones() as usize;
            for n in lanes(requested & !exact) { interested |= call.forwarded[n]; }
        }
        if count != 0 {
            // Unplanned until `resolve` scans the body (it may be unreadable).
            item.planned = false;
            let request = CallMasks { owner: item.id, masks };
            resolve(i, item, &request, count);
            if item.abi.as_ref().is_some_and(|layout| !layout.matches(abi)) {
                return Err(PlanAbiMismatch { catalog: i });
            }
            masks = request.masks;
            // Only exact constants stop forwarding entry arguments; a
            // caller's own guard can still tighten a pre-scanned interval.
            for (call, &mask) in item.calls.iter().zip(&masks) {
                for n in lanes(mask) { interested |= call.forwarded[n]; }
            }
        }
        demands[i].interested = interested;
    }
    // Keep seeds in catalog/site/lane order before applying the
    // first-seen candidate bound, regardless of the order of the body reads.
    for (i, item) in catalog.iter_mut().enumerate() {
        for (site, key) in std::mem::take(&mut item.seeds) {
            let Some(&j) = addresses.get(&item.calls[site].target) else { continue };
            if component[i] != component[j] {
                demands[j].record(abi, key, 1, i, &mut budget);
            }
        }
    }
    // Request keys for forwarded arguments before the child SCC is solved.
    // At most a caller's own admitted keys can seed this bounded search.
    for (id, &i) in components.iter().enumerate().rev().flat_map(|(id, m)| m.iter().map(move |i| (id, i))) {
        let item = &catalog[i];
        let keys: Vec<_> = demands[i].keys().map(|key| (key, demands[i].counts[&key])).collect();
        if keys.is_empty() { continue; }
        for call in &item.calls {
            let Some(&j) = addresses.get(&call.target) else { continue };
            if component[j] == id || !demands[j].candidate() { continue; }
            for &(key, weight) in &keys {
                for n in lanes(demands[j].interested) {
                    let source = call.forwarded[n];
                    if source & lane(abi, key.reg) != 0 {
                        demands[j].record(abi, Key { reg: abi.args[n], ..key }, weight, i, &mut budget);
                    }
                }
            }
        }
    }
    Ok(demands)
}

pub struct Slice {
    pub function: Function,
    pub provenance: Provenance,
    pub canonical_blocks: Vec<BlockId>,
    canonical_insts: Option<Vec<Vec<usize>>>,
}

/// Same operations/SSA names as canonical L1, with only proven-impossible CFG
/// edges removed. No branch targets are decoded or inferred by this operation.
pub fn slice(f: &Function, values: &ValueAnalysis, source: &Provenance) -> Option<Slice> {
    slice_impl(f, values, source, &BTreeMap::new(), &BTreeMap::new())
}

fn slice_impl(
    f: &Function, values: &ValueAnalysis, source: &Provenance,
    choices: &BTreeMap<Site, usize>, direct: &BTreeMap<BlockId, (Bits, Bits)>,
) -> Option<Slice> {
    let mut mapped = vec![None; f.blocks.len()];
    let mut reachable = vec![[false; 2]; f.blocks.len()];
    let mut pending = vec![0];
    mapped[0] = Some(BlockId(0));
    for n in 0..f.blocks.len() {
        let Some(&i) = pending.get(n) else { break; };
        let id = BlockId(i as u32);
        if !values.reachable(id) { return None; }
        for (k, edge) in f.blocks[i].term.edges().enumerate() {
            if !values.reachable_edge(f, id, k) { continue; }
            reachable[i][k] = true;
            let to = edge.block.0 as usize;
            if mapped[to].is_none() {
                mapped[to] = Some(BlockId(pending.len() as u32));
                pending.push(to);
            }
        }
    }
    let mut blocks = Vec::with_capacity(pending.len());
    let mut aliases = HashMap::<ValueId, Operand>::new();
    let mut canonical_insts = (!choices.is_empty()).then(|| Vec::with_capacity(pending.len()));
    let substitute = |operand: &mut Operand, aliases: &HashMap<ValueId, Operand>| {
        if let Operand::Value(id) = operand && let Some(alias) = aliases.get(id) {
            *operand = alias.clone();
        }
    };
    for &i in &pending {
        let mut b = f.blocks[i].clone();
        let id = BlockId(i as u32);
        if let Some(sites) = &mut canonical_insts {
            let mut indices = Vec::with_capacity(b.insts.len());
            let mut at = 0;
            // Breadth-first block order visits dominators before uses, so
            // each alias can be flattened as soon as its definition is seen.
            b.insts.retain_mut(|inst| {
                let old = at;
                at += 1;
                if let Some(&arm) = choices.get(&Site::Inst(id, old)) {
                    let mut selected = inst.args[arm].clone();
                    substitute(&mut selected, &aliases);
                    aliases.insert(inst.results[0].id, selected);
                    false
                } else {
                    for arg in &mut inst.args { substitute(arg, &aliases); }
                    indices.push(old);
                    true
                }
            });
            sites.push(indices);
        }
        if let Term::BranchIf { yes, no, .. } = &b.term {
            b.term = match reachable[i] {
                [true, false] => Term::Jump(yes.clone()),
                [false, true] => Term::Jump(no.clone()),
                [false, false] => return None,
                [true, true] => b.term,
            };
        }
        if let Some((c, t)) = direct.get(&id) {
            let Term::Call { context, target, .. } = &mut b.term else { unreachable!() };
            *context = Operand::Imm(c.clone());
            *target = Operand::Imm(t.clone());
        }
        b.term.visit_operands_mut(|arg| substitute(arg, &aliases));
        for edge in b.term.edges_mut() { edge.block = mapped[edge.block.0 as usize]?; }
        blocks.push(b);
    }
    if let Some(sites) = &mut canonical_insts {
        // A Select evaluates operands already computed by the eager IR.
        // Neither the normal memory contract nor a known load value permits
        // dropping that load: its access, ordering and faults still matter.
        // Only unused, total pure operations can go away.
        let mut defs = HashMap::new();
        let mut pending = Vec::new();
        let mut mark = |arg: &Operand| { if let Operand::Value(id) = *arg { pending.push(id); } };
        for block in &blocks {
            block.term.visit_operands(&mut mark);
            for inst in &block.insts {
                if inst.op.is_total_pure() {
                    for result in &inst.results { defs.insert(result.id, inst); }
                } else {
                    inst.args.iter().for_each(&mut mark);
                }
            }
        }
        let mut live = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if live.insert(id) && let Some(inst) = defs.get(&id) {
                pending.extend(inst.args.iter().filter_map(|arg| match arg { Operand::Value(id) => Some(*id), _ => None }));
            }
        }
        for (block, sites) in blocks.iter_mut().zip(sites) {
            let mut keep = Vec::with_capacity(block.insts.len());
            let mut old = sites.iter().copied();
            block.insts.retain(|inst| {
                let at = old.next().expect("instruction site");
                let used = !inst.op.is_total_pure() || inst.results.iter().any(|result| live.contains(&result.id));
                if used { keep.push(at); }
                used
            });
            *sites = keep;
        }
    }
    let mut provenance = Provenance::new();
    for (new, &old) in pending.iter().enumerate() {
        let new_id = BlockId(new as u32);
        let old_id = BlockId(old as u32);
        if let Some(bundle) = source.get(&Site::Term(old_id)) {
            provenance.insert(Site::Term(new_id), bundle.clone());
        }
        for at in 0..blocks[new].insts.len() {
            let canonical = canonical_insts.as_ref().map_or(at, |insts| insts[new][at]);
            if let Some(bundle) = source.get(&Site::Inst(old_id, canonical)) {
                provenance.insert(Site::Inst(new_id, at), bundle.clone());
            }
        }
    }
    let function = Function { name: f.name.clone(), params: f.params.clone(), returns: f.returns.clone(), blocks };
    let canonical_blocks = pending.into_iter().map(|i| BlockId(i as u32)).collect();
    Some(Slice { function, provenance, canonical_blocks, canonical_insts })
}

/// What the entry values of the argument registers can decide in `f`.
#[derive(Clone, Copy)]
struct Deciding {
    /// Lanes a branch or relevant Select condition, or a register selecting
    /// a callee's summary, may be computed from.
    lanes: Mask,
    /// Of those, the lanes whose decision also takes a value read from memory.
    with_loads: Mask,
}

/// A may-depend flow from the entry value of each argument lane to the
/// branch conditions of `f` and to the `selectors` of its direct calls, with
/// the register versions the value analysis keeps: a write replaces a
/// register, a call keeps only what `keeps` proves, and each of `reloads`,
/// the loads an analysis following private spills gives a value, may return
/// anything stored. A remainder a callee of `returns` leaves depends on the
/// divisor it was passed. An entry constant in a lane outside `lanes` leaves
/// every value those decisions read as it was, so it rules out no edge and
/// selects no other summary. Only a filter: it never admits a variant.
fn deciding<I: Iterator<Item = RegId>>(
    f: &Function, abi: &Abi<'_>, keeps: &value::Preserves<'_>, reloads: &BTreeSet<Site>, selectors: impl Fn(Address) -> I,
    select_uses: &SelectUses<'_>,
    returns: Option<&dyn value::Returns>,
) -> Deciding {
    type Taint = u32;
    const LOADED: Taint = 1 << Mask::BITS;
    let add = |value: &mut Taint, bits: Taint| {
        let appended = bits & !*value != 0;
        *value |= bits;
        appended
    };
    let deps = |defs: &HashMap<ValueId, Taint>, arg: &Operand| match arg {
        Operand::Imm(_) => 0,
        Operand::Value(id) => defs.get(id).copied().unwrap_or_default(),
    };
    let mut entries: Vec<Option<HashMap<RegId, Taint>>> = vec![None; f.blocks.len()];
    entries[0] = Some(abi.args.iter().take(Mask::BITS as usize).enumerate().map(|(n, &reg)| (reg, 1 << n)).collect());
    let mut defs = HashMap::<ValueId, Taint>::new();
    let (mut stored, mut decided, mut loaded): (Taint, Taint, Taint) = (0, 0, 0);
    let mut decide = |bits: Taint| {
        decided |= bits;
        if bits & LOADED != 0 { loaded |= bits; }
    };
    // Every set only grows, each within the lanes: the sweeps end.
    loop {
        let mut changed = false;
        for (i, block) in f.blocks.iter().enumerate() {
            let Some(mut regs) = entries[i].clone() else { continue };
            for (at, inst) in block.insts.iter().enumerate() {
                let mut bits = inst.args.iter().fold(0, |bits, arg| bits | deps(&defs, arg));
                if select_uses.sites.contains(&Site::Inst(BlockId(i as u32), at)) {
                    decide(deps(&defs, &inst.args[0]));
                }
                match inst.op {
                    Op::ReadReg(reg, _) => bits |= regs.get(&reg).copied().unwrap_or_default(),
                    Op::WriteReg(reg, _) => { regs.insert(reg, bits); }
                    Op::ReadMem(_) if reloads.contains(&Site::Inst(BlockId(i as u32), at)) => bits |= stored | LOADED,
                    Op::ReadMem(_) => {}
                    Op::WriteMem(_) => changed |= add(&mut stored, bits),
                    _ if clobbers_registers(&inst.op) => regs.clear(),
                    Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                    | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                    | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_)
                    | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {}
                }
                for result in &inst.results {
                    changed |= add(defs.entry(result.id).or_default(), bits);
                }
            }
            if let Term::BranchIf { cond, .. } = &block.term {
                decide(deps(&defs, cond));
            }
            if let Some(target) = destination(&block.term) {
                for reg in selectors(target) {
                    decide(regs.get(&reg).copied().unwrap_or_default());
                }
            }
            if matches!(block.term, Term::Call { .. }) {
                let remainders: Vec<_> = returns.and_then(|returns| returns.at(&block.term)).into_iter()
                    .flat_map(value::ReturnValues::remainder_claims)
                    .map(|claim| (RegId(claim.register), regs.get(&RegId(claim.divisor)).copied().unwrap_or_default()))
                    .collect();
                regs.retain(|&reg, _| keeps(&block.term, reg));
                for (result, bits) in remainders {
                    if bits != 0 { regs.insert(result, bits); }
                }
            }
            for edge in block.term.edges() {
                let to = edge.block.0 as usize;
                for (param, arg) in f.blocks[to].params.iter().zip(&edge.args) {
                    let bits = deps(&defs, arg);
                    changed |= add(defs.entry(param.id).or_default(), bits);
                }
                if let Some(next) = &mut entries[to] {
                    for (&reg, &bits) in &regs {
                        changed |= add(next.entry(reg).or_default(), bits);
                    }
                } else {
                    entries[to] = Some(regs.clone());
                    changed = true;
                }
            }
        }
        if !changed { break; }
    }
    Deciding { lanes: decided as Mask, with_loads: loaded as Mask }
}

pub fn discriminates(f: &Function, base: &ValueAnalysis, guarded: &ValueAnalysis) -> bool {
    f.blocks.iter().enumerate().any(|(i, block)| {
        let id = BlockId(i as u32);
        matches!(block.term, Term::BranchIf { .. }) && guarded.reachable(id)
            && (0..2).any(|k| base.reachable_edge(f, id, k) && !guarded.reachable_edge(f, id, k))
    })
}

/// Check the operands that survive into an effect summary, not arbitrary SSA
/// temporaries: narrowing one can make an address or a return origin affine
/// even if both arms of every branch remain feasible.
fn tightens_operands(f: &Function, abi: &Abi<'_>, frame: &Frame, base: &ValueAnalysis, guarded: &ValueAnalysis) -> bool {
    let tighter = |before: Option<AbsVal>, after: Option<AbsVal>| {
        let Some(after) = after else { return false; };
        let before = before.unwrap_or_else(|| AbsVal::top(after.width()));
        before.width() == after.width() && before.unsigned().zip(after.unsigned())
            .is_some_and(|((lo, hi), (a, b))| lo <= a && b <= hi && (lo, hi) != (a, b))
    };
    f.blocks.iter().enumerate().any(|(i, block)| {
        let id = BlockId(i as u32);
        base.reachable(id) && guarded.reachable(id) &&
            (block.insts.iter().any(|inst| matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_))
                && tighter(base.operand(id, &inst.args[0]), guarded.operand(id, &inst.args[0])))
            || (matches!(block.term, Term::Return(_)) || frame.machine_returns.contains_key(&id))
                && abi.results.iter().any(|&reg| tighter(base.register(id, reg), guarded.register(id, reg))))
    })
}

#[derive(Clone, Copy)]
pub struct Build<'a, 'image> {
    pub addr: Address,
    pub function: &'a Function,
    pub source: &'a Provenance,
    pub context: RegisterContext<'a, 'image>,
    pub frame: &'a Frame,
    pub private_stack_values: bool,
    pub demand: &'a Demand,
    pub imports: &'a BTreeMap<Address, Scheme>,
    /// The same code-pointer predicate the generic region used.
    pub code: Option<&'a crate::extract::CodeFacts<'a>>,
}

/// Build only against already retained child schemes. Variants are attached to
/// their generic scheme so the regular cross-region use count releases both.
/// Returns the installed keys and their node counts, at most
/// [`MAX_HELD_NODES`] nodes in total; the caller accounts for them as resident.
pub fn build(
    Build { addr, function: f, source, context, frame, private_stack_values, demand, imports, code }: Build<'_, '_>,
    export: &mut Scheme,
    times: &mut AnalysisTimes,
    counts: &mut Counts,
) -> Vec<(Key, usize)> {
    let mut installed = Vec::new();
    export.mark_candidate(demand.candidate());
    // A withheld summary has no generic constraints for variants to refine.
    if !demand.requested() || export.withheld() {
        return installed;
    }
    let stack = private_stack_values.then_some(frame);
    let tokens = crate::extract::CallTokens::collect(f, context.abi);
    let keeps = |term: &Term, reg| destination(term)
        .and_then(|callee| imports.get(&callee)).is_some_and(|callee| callee.preserves(tokens.bit(term), reg));
    let wanted = BTreeSet::from([addr]);
    let reloads = stack.map(|frame| value::private_reloads(f, context.abi, frame, Some(&keeps))).unwrap_or_default();
    let select_uses = SelectUses::new(f);
    let deciding = deciding(f, context.abi, &keeps, &reloads,
        |target| imports.get(&target).into_iter().flat_map(|scheme| scheme.variant_keys().map(|key| key.reg)), &select_uses, None);
    if !demand.keys().any(|key| deciding.lanes & lane(context.abi, key.reg) != 0) {
        return installed;
    }
    let base = {
        let _timer = Timer::new(Some(&mut times.functions.entry(addr).or_default().abstract_analysis));
        context.analyze_proven(f, None, stack, Some(&keeps), None)
    };
    let Ok(base) = base else { return installed };
    let mut built = 0;
    for key in demand.keys() {
        let limit = MAX_SOLVE_NODES.min(MAX_HELD_NODES - built);
        if limit == 0 { break; }
        if deciding.lanes & lane(context.abi, key.reg) == 0 { continue; }
        let (slice, fields) = {
            let _timer = Timer::new(Some(&mut times.functions.entry(addr).or_default().abstract_analysis));
            if f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op,
                Op::ReadReg(reg, width) | Op::WriteReg(reg, width) if reg == key.reg && width != key.width))
            {
                continue;
            }
            let Ok(values) = context.analyze_proven(f, Some(key), stack, Some(&keeps), None) else { continue };
            let choices = select_uses.resolved(f, &base, &values);
            let direct = select_uses.direct_calls(f, &base, &values, &choices,
                |target| imports.get(&target).is_some_and(|scheme| !scheme.withheld()));
            let decision = discriminates(f, &base, &values) || !direct.is_empty()
                || f.blocks.iter().enumerate().any(|(i, b)| {
                    let id = BlockId(i as u32);
                    destination(&b.term).and_then(|a| imports.get(&a))
                        .is_some_and(|s| s.applies(&values, id) && !s.applies(&base, id))
                });
            let mut fields = if decision { BTreeSet::new() } else { select_uses.argument_fields(f, context.abi, &base, &choices) };
            fields.retain(|&(chosen, excluded)| !export.has_input_field(chosen) || export.has_input_field(excluded));
            if !decision && fields.is_empty() {
                continue;
            }
            let Some(slice) = slice_impl(f, &values, source, &choices, &direct) else { continue };
            // Intra-SCC calls have no independently solved scheme. A guard may
            // specialize a generic SCC member only by ruling out all such calls.
            if slice.function.blocks.iter().any(|block|
                destination(&block.term).is_some_and(|target| !imports.contains_key(&target)))
            {
                continue;
            }
            (slice, fields)
        };
        let fs = BTreeMap::from([(addr, slice.function)]);
        let provenance = BTreeMap::from([(addr, slice.provenance)]);
        let mut variants = BTreeMap::new();
        let (used, fallback, uses) = (counts.used, counts.fallback, counts.uses.len());
        let kernel_before = times.kernel_solve;
        let result = module::analyze_region(&fs, context.abi, limit, &provenance, context.image,
            module::Region {
                imports, wanted: &wanted, exports: &mut variants, times, frame_contract: frame.contract(),
                guard: Some(export.guard(key, &slice.canonical_blocks, private_stack_values)
                    .with_canonical_insts(slice.canonical_insts.as_deref())), counts,
                code, footprint_only: false,
            });
        counts.kernel_solve += times.kernel_solve - kernel_before;
        let improves = |analysis: &crate::Analysis| {
            let field = |(reg, label)| analysis.signatures[&addr].inputs.get(&reg)
                .is_some_and(|node| analysis.types.get(node.0).is_some_and(|ty| ty.field(&label).is_some()));
            fields.is_empty() || fields.iter().any(|&(chosen, excluded)| field(chosen) && !field(excluded))
        };
        if result.as_ref().is_ok_and(improves) && let Some(scheme) = variants.remove(&addr).filter(|scheme| !scheme.withheld()) {
            let nodes = export.install(key, scheme);
            built += nodes;
            installed.push((key, nodes));
            counts.built += 1;
        } else {
            // Failed variants didn't publish any call decisions. Actual solver
            // work, including failed attempts, stays in the timing/node totals.
            counts.used = used;
            counts.fallback = fallback;
            counts.uses.truncate(uses);
        }
    }
    installed
}

/// Extraction nodes one footprint-only variant may use: its own body, with no
/// callee constraints.
const MAX_FOOTPRINT_NODES: usize = 100_000;
/// Effect summaries kept per function. They are small, so every requested
/// constant that prunes the body may have one; the type variants' key bound
/// mostly admits the constants of registers that select nothing.
const MAX_FOOTPRINTS: usize = 128;
/// Requests of one register tried without finding a refinement before the
/// rest are skipped.
const MAX_IDLE_CONSTANTS: usize = 8;

/// What a footprint variant is summarized against.
#[derive(Clone, Copy)]
pub struct Footprints<'a> {
    /// Generic effect summaries of the callees in earlier regions.
    pub imports: &'a crate::effects::ImportedEffects,
    /// Their summaries under proved entry intervals.
    pub variants: &'a crate::effects::Variants,
    pub limits: crate::effects::DelegationLimits,
}

/// Effect summaries for requested entry intervals. A branch is dropped only
/// where the interval proves it cannot be taken. Even without pruning an edge,
/// a range can resolve an otherwise unbounded address or returned pointer.
/// A caller uses a summary only where its own register proof implies the key.
///
/// The body is sliced under the canonical register analysis, the contracts the
/// generic effects rest on, and the entry interval. With
/// `private_stack_values`, a selector that only reaches its branch through a
/// private frame spill is followed there too, under that opt-in contract;
/// a summary sliced that way says so ([`crate::effects::Effects::guarded`]),
/// and so does every summary that uses it.
///
/// In the absence of a branch or callee decision, a newly resolved Select
/// must improve the reported memory footprint. Ranges can also sharpen
/// address or return operands without a change in branch or Select decisions.
pub fn footprints(
    Build { addr, function: f, source, context, frame, private_stack_values, demand, imports, code }: Build<'_, '_>,
    export: &Scheme,
    Footprints { imports: effects, variants, limits }: Footprints<'_>,
    times: &mut AnalysisTimes,
) -> BTreeMap<Key, crate::effects::Effects> {
    let mut built = BTreeMap::new();
    if !demand.requested() {
        return built;
    }
    let tokens = crate::extract::CallTokens::collect(f, context.abi);
    let keeps = |term: &Term, reg| destination(term)
        .and_then(|callee| imports.get(&callee)).is_some_and(|callee| callee.preserves(tokens.bit(term), reg));
    let selects = |ranges: &ValueAnalysis| f.blocks.iter().enumerate().filter_map(|(i, block)| {
        let id = BlockId(i as u32);
        Some((id, crate::effects::proved_variant(variants, destination(&block.term)?, ranges, id)?))
    }).collect::<Vec<_>>();
    let wanted = BTreeSet::new();
    let reloads = if private_stack_values { value::private_reloads(f, context.abi, frame, Some(&keeps)) } else { BTreeSet::new() };
    // Callee summaries are finished here: a branch on what one returns is decided as the region analysis decides it.
    let returns = SchemeReturns { imports, tokens: &tokens };
    let returns = Some(&returns as &dyn value::Returns);
    let select_uses = SelectUses::new(f);
    let deciding = deciding(f, context.abi, &keeps, &reloads,
        |target| variants.get(&target).into_iter().flat_map(|keys| keys.keys().map(|key| key.reg)), &select_uses, returns);
    if !demand.requests().any(|key| deciding.lanes & lane(context.abi, key.reg) != 0) {
        return built;
    }
    let (base, spilled) = {
        let _timer = Timer::new(Some(&mut times.functions.entry(addr).or_default().abstract_analysis));
        // Without a spill to follow, that analysis is the canonical one.
        let spilled = (!reloads.is_empty())
            .then(|| context.analyze_proven(f, None, Some(frame), Some(&keeps), returns).ok()).flatten();
        (context.analyze_proven(f, None, None, Some(&keeps), returns), spilled)
    };
    let Ok(base) = base else { return built };
    // Following spills rules something out whatever the constant is.
    let spills_decide = spilled.as_ref().is_some_and(|spilled| discriminates(f, &base, spilled) || selects(spilled) != selects(&base));
    // Per register and kind: keys that refined the analysis, and those that didn't.
    let mut tried = BTreeMap::<(RegId, bool), (usize, usize)>::new();
    let base_selected = selects(&base);
    let spilled_selected = spilled.as_ref().map(&selects);
    for (n, key) in demand.requests().enumerate() {
        if built.len() >= MAX_FOOTPRINTS {
            break;
        }
        if key.is_range() && n >= MAX_KEYS { break; }
        let bit = lane(context.abi, key.reg);
        if deciding.lanes & bit == 0 {
            continue;
        }
        let lane = tried.entry((key.reg, key.is_range())).or_default();
        if *lane == (0, MAX_IDLE_CONSTANTS) {
            continue;
        }
        let (slice, guarded, decision, select_candidate, range_candidate) = {
            let _timer = Timer::new(Some(&mut times.functions.entry(addr).or_default().abstract_analysis));
            if f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op,
                Op::ReadReg(reg, width) | Op::WriteReg(reg, width) if reg == key.reg && width != key.width))
            {
                continue;
            }
            let Ok(plain) = context.analyze_proven(f, Some(key), None, Some(&keeps), returns) else { continue };
            // The private-stack contract is used only where it prunes more than
            // the constant alone. It can where spills decide something by
            // themselves, or where a decision this lane reaches takes a load.
            let follow = spills_decide || deciding.with_loads & bit != 0;
            let through_spills = spilled.as_ref().filter(|_| follow).and_then(|spilled| {
                let values = context.analyze_proven(f, Some(key), Some(frame), Some(&keeps), returns).ok()?;
                (discriminates(f, &plain, &values) || !select_uses.resolved(f, &plain, &values).is_empty())
                    .then_some((values, spilled))
            });
            let guarded = through_spills.is_some();
            let (values, reference) = through_spills.unwrap_or((plain, &base));
            let selected = if guarded { spilled_selected.as_ref().expect("spilled analysis") } else { &base_selected };
            let choices = select_uses.resolved(f, reference, &values);
            let direct = select_uses.direct_calls(f, reference, &values, &choices,
                |target| imports.contains_key(&target) && effects.contains_key(&target));
            let decision = discriminates(f, reference, &values) || selects(&values) != *selected || !direct.is_empty();
            let select_candidate = !decision && !choices.is_empty();
            let range_candidate = !decision && key.is_range() && tightens_operands(f, context.abi, frame, reference, &values);
            if !decision && !select_candidate && !range_candidate {
                if lane.0 == 0 {
                    lane.1 += 1;
                }
                continue;
            }
            if decision || range_candidate {
                lane.0 += 1;
            } else if lane.0 == 0 {
                lane.1 += 1;
            }
            let Some(slice) = slice_impl(f, &values, source, &choices, &direct) else { continue };
            // A call inside the recursive region has no finished summary to import.
            if slice.function.blocks.iter().any(|block| destination(&block.term)
                .is_some_and(|target| !imports.contains_key(&target) || !effects.contains_key(&target)))
            {
                continue;
            }
            (slice, guarded, decision, select_candidate, range_candidate)
        };
        let fs = BTreeMap::from([(addr, slice.function)]);
        let provenance = BTreeMap::from([(addr, slice.provenance)]);
        let analysis = module::analyze_region(&fs, context.abi, MAX_FOOTPRINT_NODES, &provenance, context.image,
            module::Region {
                imports, wanted: &wanted, exports: &mut BTreeMap::new(), times, frame_contract: frame.contract(),
                guard: Some(export.guard(key, &slice.canonical_blocks, guarded)
                    .with_canonical_insts(slice.canonical_insts.as_deref())), counts: &mut Counts::default(),
                code, footprint_only: true,
            });
        let Ok(analysis) = analysis else { continue };
        let _timer = Timer::new(Some(&mut times.functions.entry(addr).or_default().abstract_analysis));
        if let Ok(mut summary) = crate::effects::summarize_variant(&fs, &analysis, context.abi, effects, Some(variants), &provenance, limits) {
            let Some(generic) = effects.get(&addr) else { continue };
            summary.relabel_leaf_sites(addr, &slice.canonical_blocks, slice.canonical_insts.as_deref(), Some(generic),
                |b| destination(&f.blocks[b.0 as usize].term).is_some());
            let range_improves = range_candidate && (summary.return_origins != generic.return_origins
                || summary.memory_reads != generic.memory_reads || summary.memory_writes != generic.memory_writes
                || summary.unknown_memory_read != generic.unknown_memory_read
                || summary.unknown_memory_write != generic.unknown_memory_write);
            let select_improves = select_candidate && improves_memory(&summary, generic);
            if !(decision || range_improves || select_improves) {
                continue;
            }
            if select_improves && !range_candidate {
                let lane = tried.get_mut(&(key.reg, key.is_range())).expect("attempted lane");
                lane.0 += 1;
            }
            if guarded {
                summary = summary.memory_over(generic);
            } else if summary.return_origins.is_empty() {
                // Every activation returns one of the generic places; keep
                // that proof if specializing the body didn't establish one.
                summary.return_origins.clone_from(&generic.return_origins);
            }
            // A caller selecting this summary still takes the callee's
            // interface and return values from the generic one: whatever
            // that rests on, so does the caller.
            summary.declared |= generic.declared;
            summary.proved_receipt |= generic.proved_receipt;
            summary.range_specialized |= key.is_range();
            built.insert(key, summary);
        }
    }
    built
}

fn improves_memory(specialized: &crate::effects::Effects, generic: &crate::effects::Effects) -> bool {
    let narrows = |specialized: &BTreeSet<crate::effects::MemoryRegion>, specialized_open: bool,
                   generic: &BTreeSet<crate::effects::MemoryRegion>, generic_open: bool| {
        !specialized_open && (generic_open || (specialized.len() < generic.len() && specialized.is_subset(generic)))
    };
    narrows(&specialized.memory_reads, specialized.unknown_memory_read, &generic.memory_reads, generic.unknown_memory_read)
        || narrows(&specialized.memory_writes, specialized.unknown_memory_write, &generic.memory_writes, generic.unknown_memory_write)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod prescan_tests {
    use super::*;

    #[test]
    fn only_the_issuing_catalog_can_resolve_a_prescan() -> Result<(), String> {
        let f = ir_core::text::parse("fn @caller() -> () {
          entry:
            write_reg[0, bv32] 7:bv32
            call 0:bv32, 4096:bv32, next
          next:
            ret
        }")?;
        let context = RegisterContext { abi: &arch_common::abi::AAPCS, image: None };
        let mut issuer = Catalog::inspect(&f, context.abi);
        let mut other = Catalog::inspect(&f, context.abi);
        let ticket = issuer.prescan(&f, context).expect("issuing body and ABI");
        let request = |catalog: &Catalog, mask| CallMasks { owner: catalog.id, masks: vec![mask] };
        let other_masks = request(&other, 1);

        assert_eq!(other.resolve_prescanned(&ticket, &other_masks), Err(PrescanError::CatalogMismatch));
        assert!(other.seeds.is_empty(), "a foreign ticket must not apply its key");
        assert_eq!(issuer.resolve_prescanned(&ticket, &request(&issuer, 2)), Err(PrescanError::UncoveredLane));

        issuer.resolve_prescanned(&ticket, &request(&issuer, 1)).expect("issuing catalog accepts its own ticket");
        other.resolve(&f, context, &other_masks).expect("same-catalog direct scan");
        assert_eq!(issuer.seeds, other.seeds);
        assert_eq!(issuer.seeds, [(0, Key::constant(RegId(0), Width::B32, 7))]);
        Ok(())
    }

    #[test]
    fn scans_reject_mismatched_caller_bodies_and_abi_lanes() -> Result<(), String> {
        let caller = |scratch, value| ir_core::text::parse(&format!("fn @caller() -> () {{
            entry:
                write_reg[8, bv64] {scratch}:bv64
                write_reg[9, bv64] {value}:bv64
                call 0:bv32, 4096:bv64, next
            next:
                ret
        }}"));
        let body = Arc::new(caller(17, 7)?);
        let different = caller(17, 8)?;
        let different_other_lane = caller(18, 7)?;
        let sysv = RegisterContext { abi: &arch_common::abi::SYSV, image: None };
        let win64 = RegisterContext { abi: &arch_common::abi::WIN64, image: None };
        let mut catalog = Catalog::inspect_shared(&body, sysv.abi);
        let masks = CallMasks { owner: catalog.id, masks: vec![1 << 5] };
        let decoded = ir_core::text::parse(&body.to_string())?;
        let ticket = catalog.prescan(&decoded, sysv).expect("structurally identical decoded body");
        for (caller, context) in [(body.as_ref(), win64), (&different, sysv), (&different_other_lane, sysv)] {
            assert!(matches!(catalog.prescan(caller, context), Err(PrescanError::CatalogMismatch)));
            assert_eq!(catalog.resolve(caller, context, &masks), Err(PrescanError::CatalogMismatch));
            assert_eq!(catalog.capture_uncached(caller, context), 0);
            assert!(catalog.seeds.is_empty());
        }
        catalog.resolve_prescanned(&ticket, &masks).expect("original prescan is still valid");
        assert_eq!(catalog.seeds, [(0, Key::constant(RegId(9), Width::B64, 7))]);
        Ok(())
    }

    #[test]
    fn planner_rejects_a_narrower_abi_before_forwarding_to_r9() -> Result<(), String> {
        let leaf = ir_core::text::parse("fn @leaf() -> () {
            entry:
                %r9:bv64 = read_reg[9, bv64]
                %match:bv1 = eq %r9, 7:bv64
                br_if %match, yes, no
            yes: ret
            no: ret
        }")?;
        let wrapper = ir_core::text::parse("fn @wrapper() -> () {
            entry:
                %rdi:bv64 = read_reg[7, bv64]
                write_reg[9, bv64] %rdi
                call 0:bv32, 4096:bv64, next
            next: ret
        }")?;
        let root = ir_core::text::parse("fn @root() -> () {
            entry:
                write_reg[7, bv64] 7:bv64
                call 0:bv32, 8192:bv64, next
            next: ret
        }")?;
        let sysv = &arch_common::abi::SYSV;
        let narrow = Abi { args: &sysv.args[..1], ..*sysv };
        let bodies = [leaf, wrapper, root];
        let mut catalogs = bodies.each_ref().map(|f| Catalog::inspect(f, sysv));
        let addresses = [4096, 8192, 12288].into_iter().enumerate()
            .map(|(i, pc)| (Address { context: arch_common::registers::x86::LONG, pc }, i)).collect();
        let components = [vec![0], vec![1], vec![2]];
        let component = [0, 1, 2];
        let context = RegisterContext { abi: sysv, image: None };
        assert_eq!(catalogs[2].capture_uncached(&bodies[2], context), 1);
        let mut scanned = false;
        assert!(matches!(plan(&mut catalogs, &addresses, &components, &component, &narrow,
            |i, item, masks, _| {
                scanned = true;
                item.resolve(&bodies[i], context, masks).expect("scan uses the original ABI");
            }), Err(PlanAbiMismatch { catalog: 0 })));
        assert!(!scanned);
        let demand = plan(&mut catalogs, &addresses, &components, &component, sysv,
            |i, item, masks, _| item.resolve(&bodies[i], RegisterContext { abi: sysv, image: None }, masks)
                .expect("matching ABI")).expect("matching layouts");
        assert_eq!(demand[0].keys().collect::<Vec<_>>(), [Key::constant(RegId(9), Width::B64, 7)]);
        Ok(())
    }

    #[test]
    fn foreign_call_masks_cannot_select_another_catalogs_call_sites() -> Result<(), String> {
        let caller = |first, second| ir_core::text::parse(&format!("fn @caller() -> () {{
          entry:
            write_reg[0, bv32] 7:bv32
            call 0:bv32, {first}:bv32, next
          next:
            write_reg[0, bv32] 9:bv32
            call 0:bv32, {second}:bv32, done
          done:
            ret
        }}"));
        let context = RegisterContext { abi: &arch_common::abi::AAPCS, image: None };
        let a_body = caller(4096, 8192)?;
        let b_body = caller(8192, 4096)?;
        let mut a = [Catalog { branches: 1, ..Catalog::default() }, Catalog::inspect(&a_body, context.abi)];
        let mut b = Catalog::inspect(&b_body, context.abi);
        let b_prescan = b.prescan(&b_body, context).expect("issuing body and ABI");
        let addresses = BTreeMap::from([(Address { context: arch_common::registers::gba::ARM, pc: 4096 }, 0)]);

        let demands = plan(&mut a, &addresses, &[vec![0], vec![1]], &[0, 1], context.abi,
            |_, a, a_masks, _| {
                assert_eq!(a_masks.masks, [1, 0]);
                assert_eq!(b.resolve_prescanned(&b_prescan, a_masks), Err(PrescanError::CatalogMismatch));
                assert_eq!(b.resolve(&b_body, context, a_masks), Err(PrescanError::CatalogMismatch));
                assert!(b.seeds.is_empty(), "foreign masks must not seed B's first call");
                a.resolve(&a_body, context, a_masks).expect("same-catalog direct scan");
            }).expect("matching layouts");
        assert_eq!(demands[0].keys().collect::<Vec<_>>(), [Key::constant(RegId(0), Width::B32, 7)]);
        Ok(())
    }
}
