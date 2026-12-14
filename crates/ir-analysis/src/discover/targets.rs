use std::{collections::{BTreeSet, HashMap}, rc::Rc};

use ir_core::{ast::*, provenance::Address};
use ir_passes::ReadOnlyImage;

use crate::value::{AbsVal, ValueAnalysis};

mod covers;
mod evaluation;
mod partition;

const MAX_CELLS: usize = 1024;
const MAX_CONTEXTS: usize = 8;
const MAX_WORK: usize = 8 * MAX_CELLS;
const MAX_DEPTH: usize = 96;

#[derive(Default)]
pub(super) struct TargetSet {
    /// Backed targets first, then speculative targets, each in address order.
    pub(super) targets: Vec<Address>,
    pub(super) exhaustive: bool,
    pub(super) missing_memory: bool,
    pub(super) immutable_read: bool,
    pub(super) truncated: bool,
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Evidence {
    Backed,
    Speculative,
}

use Evidence::{Backed, Speculative};
type Candidate = (Evidence, u64);

enum Retention {
    Kept,
    Replaced,
    Rejected,
}

fn insert_ranked<T: Copy + Ord>(values: &mut BTreeSet<(Evidence, T)>, entry: (Evidence, T)) -> Retention {
    let (evidence, value) = entry;
    if evidence == Speculative {
        if values.contains(&(Backed, value)) { return Retention::Kept; }
    } else if values.remove(&(Speculative, value)) {
        values.insert(entry);
        return Retention::Kept;
    }
    if values.len() < MAX_CELLS {
        values.insert(entry);
        return Retention::Kept;
    }
    if values.contains(&entry) { return Retention::Kept; }
    if values.last().is_some_and(|&last| entry < last) {
        values.pop_last();
        values.insert(entry);
        Retention::Replaced
    } else {
        Retention::Rejected
    }
}

#[derive(Clone, Default)]
struct Values {
    // Unique by value and ordered by evidence, then value.
    values: Vec<Candidate>,
    exhaustive: bool,
    approximated: bool,
    depends_on_memory: bool,
    missing_memory: bool,
    truncated: bool,
    depth_limited: bool,
}

impl Values {
    fn singleton(value: u64) -> Self {
        Self { values: vec![(Backed, value)], exhaustive: true, ..Self::default() }
    }

    fn limited() -> Self {
        Self { truncated: true, ..Self::default() }
    }

    fn merge_status(&mut self, rhs: &Self) {
        self.exhaustive &= rhs.exhaustive;
        self.approximated |= rhs.approximated;
        self.depends_on_memory |= rhs.depends_on_memory;
        self.missing_memory |= rhs.missing_memory;
        self.truncated |= rhs.truncated;
        self.depth_limited |= rhs.depth_limited;
    }

    fn can_fallback_to_slice(&self, product_over_budget: bool) -> bool {
        (!self.exhaustive || self.approximated || product_over_budget) && !self.depends_on_memory && !self.depth_limited
    }

    fn cases(&self, boolean: bool) -> impl Iterator<Item = Candidate> + '_ {
        let unseen: &[Candidate] = if !boolean || self.exhaustive {
            &[]
        } else {
            match self.values.as_slice() {
                [] => &[(Speculative, 0), (Speculative, 1)],
                [(_, 0)] => &[(Speculative, 1)],
                [(_, 1)] => &[(Speculative, 0)],
                _ => &[],
            }
        };
        self.values.iter().chain(unseen).copied()
    }
}

#[derive(Clone, Copy)]
struct Definition<'a> {
    width: Width,
    producer: Option<(&'a Inst, usize)>,
    location: (BlockId, u32),
    param: Option<(BlockId, usize)>,
}

#[derive(Clone, Copy)]
struct Incoming<'a> {
    from: BlockId,
    index: usize,
    edge: &'a Edge,
    condition: Option<(ValueId, u64)>,
}

/// Word admission is independent of whether the load also admits a dense
/// prefix scan. Projection knows the load ID; image-only consumers do not,
/// so they may use only the intersection of the contributing sections.
#[derive(Default)]
pub(super) struct Sections {
    loads: HashMap<ValueId, (u64, u64)>,
    incomplete: bool,
}

impl Sections {
    pub(super) fn common(&self) -> Option<(u64, u64)> {
        if self.incomplete { return Some((0, 0)); }
        self.loads.values().copied().reduce(|(a, b), (c, d)| (a.max(c), b.min(d)))
    }

    fn allows(&self, id: ValueId, addr: u64, bytes: u64) -> bool {
        !self.incomplete && self.loads.get(&id).is_none_or(|&(lo, hi)| {
            addr >= lo && addr.checked_add(bytes).is_some_and(|past| past <= hi)
        })
    }
}

pub(super) struct Definitions<'a> {
    function: &'a Function,
    values: HashMap<ValueId, Definition<'a>>,
    incoming: Vec<Vec<Incoming<'a>>>,
}

impl<'a> Definitions<'a> {
    pub(super) fn new(f: &'a Function) -> Self {
        let mut values = HashMap::new();
        let mut incoming = vec![Vec::new(); f.blocks.len()];
        for p in &f.params {
            values.insert(p.id, Definition { width: p.width, producer: None, location: (BlockId(0), 0), param: None });
        }
        for (index, block) in f.blocks.iter().enumerate() {
            let from = BlockId(index as u32);
            for (index, p) in block.params.iter().enumerate() {
                values.insert(p.id, Definition { width: p.width, producer: None, location: (from, 0), param: Some((from, index)) });
            }
            for (at, inst) in block.insts.iter().enumerate() {
                for (index, p) in inst.results.iter().enumerate() {
                    values.insert(p.id, Definition { width: p.width, producer: Some((inst, index)), location: (from, at as u32), param: None });
                }
            }
            for (index, edge) in block.term.edges().enumerate() {
                if f.blocks[edge.block.0 as usize].params.is_empty() { continue; }
                let condition = if let Term::BranchIf { cond: Operand::Value(id), .. } = &block.term {
                    Some((*id, u64::from(index == 0)))
                } else {
                    None
                };
                incoming[edge.block.0 as usize].push(Incoming { from, index, edge, condition });
            }
        }
        Self { function: f, values, incoming }
    }

    pub(super) fn width(&self, operand: &Operand) -> Width {
        match operand {
            Operand::Imm(bits) => bits.width(),
            Operand::Value(id) => self.values[id].width,
        }
    }

    pub(super) fn targets(
        &self,
        facts: &ValueAnalysis,
        block: BlockId,
        image: &ReadOnlyImage<'_>,
        context: &Operand,
        target: &Operand,
        sections: &Sections,
    ) -> TargetSet {
        Query {
            facts, image, defs: self, memo: HashMap::new(), budget: MAX_WORK,
            loads: HashMap::new(),
            next_case: 0, results: Vec::new(), sections,
        }.targets(block, context, target)
    }

    /// A unique direct pointer load, allowing only word extensions. Never
    /// identify a load by table base, nor substitute a nearby instruction.
    pub(super) fn transfer_load(&self, target: &Operand, sources: &ir_core::provenance::Provenance) -> Option<crate::Pc> {
        use ir_core::provenance::Site;
        let mut inst = self.producer(target)?;
        while matches!(inst.op, Op::SExt(_) | Op::ZExt(_)) { inst = self.producer(&inst.args[0])?; }
        if !matches!(inst.op, Op::ReadMem(_)) { return None; }
        let (block, i) = self.values.get(&inst.results.first()?.id)?.location;
        let [source] = sources.get(&Site::Inst(block, i as usize))?.as_ref() else { return None };
        Some(source.address.into())
    }

    fn producer(&self, operand: &Operand) -> Option<&'a Inst> {
        let Operand::Value(id) = operand else { return None };
        let (inst, result) = self.values.get(id)?.producer?;
        (result == 0).then_some(inst)
    }

    /// Follow the entire target slice, including converging arms and scalar
    /// conversions. Neither a particular stride nor a recognizable index is
    /// required for the loader's section boundary to apply.
    pub(super) fn sections(&self, policy: Option<super::LocalTables<'_>>, context: &Operand, target: &Operand,
        dense: Option<&LocalTable>) -> Sections {
        let mut sections = Sections::default();
        let Some(policy) = policy else { return sections };
        let mut pending = vec![context, target];
        let mut seen = std::collections::HashSet::new();
        let mut budget = MAX_WORK;
        while let Some(operand) = pending.pop() {
            let Operand::Value(id) = operand else { continue };
            if !seen.insert(*id) { continue; }
            let def = self.values[id];
            if let Some((inst, _)) = def.producer {
                if matches!(inst.op, Op::ReadMem(_)) {
                    let addr = &inst.args[0];
                    let base = dense.filter(|t| t.load == *id).map(|t| t.base)
                        .or_else(|| immediate(addr))
                        .or_else(|| self.producer(addr).and_then(|op| {
                            if op.op == Op::Binary(Binary::Sub) { immediate(&op.args[0]) }
                            else { add_literal(op).map(|(_, base)| base) }
                        }));
                    if let Some(base) = base {
                        sections.loads.insert(*id, (policy.data_range)(base, false).unwrap_or_default());
                    }
                }
                let Some(left) = budget.checked_sub(inst.args.len()) else { sections.incomplete = true; break };
                budget = left;
                pending.extend(&inst.args);
            } else if let Some((block, index)) = def.param {
                let incoming = &self.incoming[block.0 as usize];
                let Some(left) = budget.checked_sub(incoming.len()) else { sections.incomplete = true; break };
                budget = left;
                pending.extend(incoming.iter().map(|edge| &edge.edge.args[index]));
            }
        }
        sections
    }

    /// A native-width target from a densely indexed absolute or signed relative table.
    pub(super) fn local_table(&self, context: &Operand, target: &Operand, width: Width) -> Option<LocalTable> {
        let context = ContextId(immediate(context)? as u32);
        if self.width(target) != width || width.bits() > 64 { return None; }
        let target = self.producer(target)?;
        // O32 uses a sign-extended word both for the target and for
        // (lui + scaled word), followed by the load's signed displacement.
        let word_target = target.op == Op::SExt(width);
        let (load, relative) = if word_target {
            (self.producer(&target.args[0])?, None)
        } else if let Some((offset, base)) = add_literal(target) {
            let ext = self.producer(offset)?;
            if ext.op != Op::SExt(width) { return None; }
            (self.producer(&ext.args[0])?, Some(base))
        } else {
            (target, None)
        };
        let Op::ReadMem(access) = load.op else { return None };
        if relative.is_none() && !word_target && access.width != width { return None; }
        if self.width(&load.args[0]) != width { return None; }
        let address = self.producer(&load.args[0])?;
        let (scaled, base) = if word_target {
            if width.bits() != 64 || access.width.bits() != 32 { return None; }
            let (inner, displacement) = match add_literal(address) {
                Some((word, displacement)) => (self.producer(word)?, displacement),
                None => (address, 0),
            };
            if inner.op != Op::SExt(width) || self.width(&inner.args[0]).bits() != 32 { return None; }
            let (scaled, high) = add_literal(self.producer(&inner.args[0])?)?;
            (scaled, (high as i32 as i64 as u64).wrapping_add(displacement))
        } else {
            add_literal(address)?
        };
        if relative.is_some_and(|origin| origin != base) { return None; }
        if !matches!(access.width.bits(), 8 | 16 | 32 | 64) { return None; }
        let bytes = u64::from(access.width.bits() / 8);
        let scale = self.producer(scaled)?;
        let step = if scale.op == Op::Binary(Binary::Shl) && matches!(scale.args[0], Operand::Value(_)) {
            1u64.checked_shl(u32::try_from(immediate(&scale.args[1])?).ok()?)?
        } else if scale.op == Op::Binary(Binary::Mul) {
            literal_pair(&scale.args)?.1
        } else {
            return None;
        };
        (step == bytes).then_some(LocalTable { context, base, access, bytes, relative, width, word_target, load: load.results[0].id })
    }
}

fn immediate(operand: &Operand) -> Option<u64> {
    let Operand::Imm(bits) = operand else { return None };
    (bits.width().bits() <= 64).then(|| bits.low_u64())
}

fn literal_pair(args: &[Operand]) -> Option<(&Operand, u64)> {
    match args {
        [v @ Operand::Value(_), imm] | [imm, v @ Operand::Value(_)] => Some((v, immediate(imm)?)),
        _ => None,
    }
}

fn add_literal(inst: &Inst) -> Option<(&Operand, u64)> {
    if inst.op == Op::Binary(Binary::Add) {
        literal_pair(&inst.args)
    } else if inst.op == Op::Adc && immediate(&inst.args[2]) == Some(0) {
        literal_pair(&inst.args[..2])
    } else {
        None
    }
}

pub(super) struct LocalTable {
    context: ContextId,
    pub(super) base: u64,
    pub(super) load: ValueId,
    access: Access,
    bytes: u64,
    relative: Option<u64>,
    width: Width,
    word_target: bool,
}

impl LocalTable {
    /// A physical prefix, not a proof of which indices the machine may select.
    pub(super) fn slots(&self, image: &ReadOnlyImage<'_>, end: u64) -> impl Iterator<Item = u64> + use<> {
        let ranges = image.ranges();
        let span_end = ranges.partition_point(|&(base, _)| base <= self.base).checked_sub(1)
            .and_then(|i| ranges[i].0.checked_add(ranges[i].1.len() as u64)).unwrap_or(self.base);
        let count = ((end.min(span_end).saturating_sub(self.base)) / self.bytes)
            .min(crate::codeptr::MAX_TABLE_WORDS);
        let (base, bytes) = (self.base, self.bytes);
        (0..count).map(move |i| base + i * bytes)
    }

    pub(super) fn target(&self, image: &ReadOnlyImage<'_>, slot: u64) -> Option<Address> {
        let bits = image.read(slot, self.access)?.low_u64();
        let pc = if let Some(origin) = self.relative {
            let shift = 64 - self.access.width.bits();
            origin.wrapping_add_signed(((bits << shift) as i64) >> shift)
                & (u64::MAX >> (64 - self.width.bits()))
        } else if self.word_target { bits as i32 as i64 as u64 } else { bits };
        Some(Address { context: self.context, pc })
    }
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Projection {
    Target,
    LoadAddress,
}

#[derive(Clone, Copy, Default)]
struct Constraint<'f> {
    bound: Option<AbsVal>,
    distinct: Option<Slice<'f>>,
}

#[derive(Clone, Copy)]
struct Slice<'f> {
    inst: &'f Inst,
    lo: u16,
    bound: AbsVal,
}

#[derive(Clone, Copy)]
enum Choice<'f> {
    Value(ValueId, u64),
    Incoming(BlockId, Incoming<'f>),
}

#[derive(Clone, Copy)]
struct Assumption<'s, 'f> {
    choice: Choice<'f>,
    prior: Option<&'s Self>,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum ScopeKey {
    Plain(BlockId),
    Edge(BlockId, usize),
    Case(usize),
}

#[derive(Clone, Copy)]
struct Scope<'s, 'f> {
    block: BlockId,
    key: ScopeKey,
    assumptions: Option<&'s Assumption<'s, 'f>>,
    evidence: Evidence,
}

impl<'s, 'f> Scope<'s, 'f> {
    fn binding(self, id: ValueId, param: Option<(BlockId, usize)>) -> Option<Choice<'f>> {
        std::iter::successors(self.assumptions, |frame| frame.prior).map(|frame| frame.choice)
            .find(|choice| match *choice {
                Choice::Value(source, _) => source == id,
                Choice::Incoming(at, _) => param.is_some_and(|(block, _)| block == at),
            })
    }
}

struct Query<'a, 'f, 'i> {
    facts: &'a ValueAnalysis,
    image: &'a ReadOnlyImage<'i>,
    defs: &'a Definitions<'f>,
    memo: HashMap<(ScopeKey, ValueId, Projection), Rc<Values>>,
    loads: HashMap<(ScopeKey, ValueId), Rc<Values>>,
    next_case: usize,
    budget: usize,
    results: Vec<AbsVal>,
    sections: &'a Sections,
}

impl<'f> Query<'_, 'f, '_> {
    fn spend(&mut self) -> bool {
        let Some(left) = self.budget.checked_sub(1) else { return false };
        self.budget = left;
        true
    }
}

#[cfg(test)]
mod tests;
