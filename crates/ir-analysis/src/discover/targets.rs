use std::{collections::{BTreeSet, HashMap, HashSet}, rc::Rc};

use ir_core::{ast::*, provenance::Address};
use ir_passes::ReadOnlyImage;

use crate::value::{AbsVal, ValueAnalysis, transfer_into};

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
    speculative: bool,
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
        self.speculative |= rhs.speculative;
        self.depends_on_memory |= rhs.depends_on_memory;
        self.missing_memory |= rhs.missing_memory;
        self.truncated |= rhs.truncated;
        self.depth_limited |= rhs.depth_limited;
    }

    fn rank_cover(&mut self, witnesses: &Self) {
        self.speculative |= witnesses.speculative;
        for (rank, value) in &mut self.values {
            if witnesses.values.binary_search(&(Backed, *value)).is_err() {
                *rank = Speculative;
            }
        }
        self.values.sort_unstable();
    }

    fn has_speculative(&self) -> bool {
        self.values.last().is_some_and(|&(rank, _)| rank == Speculative)
    }

    fn rank_slice_cover(&mut self, witnesses: &Self, slice: Slice<'_>) {
        self.speculative |= witnesses.speculative;
        let project = |word| (word >> slice.lo) & (u64::MAX >> (64 - slice.bound.width().bits()));
        let backed: BTreeSet<_> = witnesses.values.iter().take_while(|&&(rank, _)| rank == Backed)
            .map(|&(_, word)| project(word)).collect();
        for (rank, word) in &mut self.values {
            if !backed.contains(&project(*word)) { *rank = Speculative; }
        }
        self.values.sort_unstable();
    }

    fn speculative_status(&self) -> bool {
        self.has_speculative() || (!self.exhaustive && self.speculative)
    }

    fn finish(mut self) -> Self {
        self.speculative = self.speculative_status();
        self
    }

    fn can_fallback_to_slice(&self, product_over_budget: bool) -> bool {
        (!self.exhaustive || product_over_budget) && !self.depends_on_memory && !self.depth_limited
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

struct Product<'a> {
    inst: &'a Inst,
    result: usize,
    bound: Option<AbsVal>,
    range: Option<(u64, u64)>,
    tuple: [AbsVal; 3],
}

#[derive(Clone, Copy)]
struct Definition<'a> {
    width: Width,
    producer: Option<(&'a Inst, usize)>,
    param: Option<(BlockId, usize)>,
}

#[derive(Clone, Copy)]
struct Incoming<'a> {
    from: BlockId,
    index: usize,
    edge: &'a Edge,
    condition: Option<(ValueId, u64)>,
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
            values.insert(p.id, Definition { width: p.width, producer: None, param: None });
        }
        for (index, block) in f.blocks.iter().enumerate() {
            let from = BlockId(index as u32);
            for (index, p) in block.params.iter().enumerate() {
                values.insert(p.id, Definition { width: p.width, producer: None, param: Some((from, index)) });
            }
            for inst in &block.insts {
                for (index, p) in inst.results.iter().enumerate() {
                    values.insert(p.id, Definition { width: p.width, producer: Some((inst, index)), param: None });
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
        table_extent: Option<(ValueId, u64, u64)>,
    ) -> TargetSet {
        Query {
            facts, image, defs: self, memo: HashMap::new(), budget: MAX_WORK,
            loads: HashMap::new(),
            next_case: 0, results: Vec::new(), table_extent,
        }.targets(block, context, target)
    }

    fn producer(&self, operand: &Operand) -> Option<&'a Inst> {
        let Operand::Value(id) = operand else { return None };
        let (inst, result) = self.values.get(id)?.producer?;
        (result == 0).then_some(inst)
    }

    /// A native-width target from a densely indexed absolute or signed relative table.
    pub(super) fn local_table(&self, context: &Operand, target: &Operand, width: Width) -> Option<LocalTable> {
        let context = ContextId(immediate(context)? as u32);
        if self.width(target) != width || width.bits() > 64 { return None; }
        let target = self.producer(target)?;
        let (load, relative) = if let Some((offset, base)) = add_literal(target) {
            let ext = self.producer(offset)?;
            if ext.op != Op::SExt(width) { return None; }
            (self.producer(&ext.args[0])?, Some(base))
        } else {
            (target, None)
        };
        let Op::ReadMem(access) = load.op else { return None };
        if relative.is_none() && access.width != width { return None; }
        if self.width(&load.args[0]) != width { return None; }
        let (scaled, base) = add_literal(self.producer(&load.args[0])?)?;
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
        (step == bytes).then_some(LocalTable { context, base, access, bytes, relative, width, load: load.results[0].id })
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
        } else { bits };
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

enum Split {
    Incoming(BlockId),
    Value(ValueId, Rc<Values>),
}

struct Pairs {
    out: TargetSet,
    ranked: BTreeSet<(Evidence, Address)>,
    contexts: BTreeSet<(Evidence, ContextId)>,
}

impl Pairs {
    fn new() -> Self {
        Self {
            out: TargetSet { exhaustive: true, ..TargetSet::default() },
            ranked: BTreeSet::new(),
            contexts: BTreeSet::new(),
        }
    }

    fn merge_status(&mut self, values: &Values) {
        self.out.exhaustive &= values.exhaustive;
        self.out.missing_memory |= values.missing_memory;
        self.out.truncated |= values.truncated;
    }

    fn truncate(&mut self) {
        self.out.exhaustive = false;
        self.out.truncated = true;
    }

    fn admit_context(&mut self, evidence: Evidence, context: ContextId) {
        if self.contexts.contains(&(Backed, context)) { return; }
        if self.contexts.contains(&(Speculative, context)) {
            if evidence == Backed {
                self.contexts.remove(&(Speculative, context));
                self.contexts.insert((Backed, context));
            }
            return;
        }
        let entry = (evidence, context);
        if self.contexts.len() == MAX_CONTEXTS {
            self.truncate();
            let Some(&last) = self.contexts.last().filter(|&&last| entry < last) else { return };
            self.contexts.pop_last();
            self.ranked.retain(|&(_, addr)| addr.context != last.1);
        }
        self.contexts.insert(entry);
    }

    fn has_context(&self, context: ContextId) -> bool {
        self.contexts.contains(&(Backed, context)) || self.contexts.contains(&(Speculative, context))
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
    table_extent: Option<(ValueId, u64, u64)>,
}

impl<'f> Query<'_, 'f, '_> {
    fn targets(&mut self, block: BlockId, context: &Operand, target: &Operand) -> TargetSet {
        let scope = Scope { block, key: ScopeKey::Plain(block), assumptions: None, evidence: Backed };
        let mut pairs = Pairs::new();
        self.partition(scope, context, target, 0, &mut pairs);
        pairs.out.targets = pairs.ranked.into_iter().map(|(_, address)| address).collect();
        pairs.out
    }

    fn partition(&mut self, scope: Scope<'_, 'f>, context: &Operand, target: &Operand, level: usize, pairs: &mut Pairs) -> bool {
        let split = (level < MAX_DEPTH).then(|| self.split(scope, context, target)).flatten();
        match split {
            Some(Split::Value(id, values)) => {
                pairs.merge_status(&values);
                for (evidence, value) in values.cases(self.defs.values[&id].width == Width::B1) {
                    let scope = Scope { evidence: scope.evidence.max(evidence), ..scope };
                    if !self.branch(scope, Choice::Value(id, value), context, target, level, pairs) {
                        return false;
                    }
                }
                true
            }
            Some(Split::Incoming(at)) => {
                for &edge in &self.defs.incoming[at.0 as usize] {
                    if !self.spend() {
                        pairs.truncate();
                        return false;
                    }
                    match self.facts.reachable_edge_metered(self.defs.function, edge.from, edge.index, &mut self.budget) {
                        Some(false) => continue,
                        Some(true) => {}
                        None => {
                            pairs.truncate();
                            return false;
                        }
                    }
                    if !self.branch(scope, Choice::Incoming(at, edge), context, target, level, pairs) {
                        return false;
                    }
                }
                true
            }
            None => self.pair(scope, context, target, pairs),
        }
    }

    fn branch(&mut self, scope: Scope<'_, 'f>, choice: Choice<'f>, context: &Operand, target: &Operand, level: usize, pairs: &mut Pairs) -> bool {
        if !self.spend() {
            pairs.truncate();
            return false;
        }
        let frame = Assumption { choice, prior: scope.assumptions };
        let key = ScopeKey::Case(self.next_case);
        self.next_case += 1;
        let scope = Scope { key, assumptions: Some(&frame), ..scope };
        self.partition(scope, context, target, level + 1, pairs)
    }

    fn pair(&mut self, scope: Scope<'_, 'f>, context: &Operand, target: &Operand, pairs: &mut Pairs) -> bool {
        let contexts = self.eval(context, 0, Projection::Target, scope);
        pairs.merge_status(&contexts);
        for &(evidence, ctx) in &contexts.values {
            // The verifier checks context width independently of pointer width.
            pairs.admit_context(scope.evidence.max(evidence), ContextId(ctx as u32));
        }
        if contexts.exhaustive && contexts.values.is_empty() { return true; }
        let targets = self.eval(target, 0, Projection::Target, scope);
        pairs.merge_status(&targets);
        let (backed_pcs, speculative_pcs) = targets.values.split_at(
            targets.values.partition_point(|&(evidence, _)| evidence == Backed),
        );
        // Separate the two PC runs so each inner loop is ordered by address,
        // even when a speculative context makes every pair speculative.
        for evidence in [Backed, Speculative] {
            for &(ctx_evidence, ctx) in &contexts.values {
                let context = ContextId(ctx as u32);
                if !pairs.has_context(context) { continue; }
                for pcs in [backed_pcs, speculative_pcs] {
                    let Some(&(pc_evidence, _)) = pcs.first() else { continue };
                    if scope.evidence.max(ctx_evidence).max(pc_evidence) != evidence { continue; }
                    for &(_, pc) in pcs {
                        // Charge emission to the shared budget, but finish this bounded
                        // batch even if evaluation used the last of it.
                        self.budget = self.budget.saturating_sub(1);
                        let address = Address { context, pc };
                        match insert_ranked(&mut pairs.ranked, (evidence, address)) {
                            Retention::Kept => {}
                            Retention::Replaced => pairs.truncate(),
                            Retention::Rejected => {
                                pairs.truncate();
                                break;
                            }
                        }
                    }
                }
            }
        }
        true
    }

    fn spend(&mut self) -> bool {
        let Some(left) = self.budget.checked_sub(1) else { return false };
        self.budget = left;
        true
    }

    fn split(&mut self, scope: Scope<'_, 'f>, context: &Operand, target: &Operand) -> Option<Split> {
        let (Operand::Value(ctx), Operand::Value(pc)) = (context, target) else { return None };
        if self.constant(scope, context).is_some() || self.constant(scope, target).is_some() {
            return None;
        }
        let (left, left_arms) = self.sources(scope, *ctx, false);
        let (right, right_arms) = self.sources(scope, *pc, false);
        self.common_source(scope, &left, &right, true).or_else(|| {
            if !left_arms && !right_arms { return None; }
            let left = if left_arms { self.sources(scope, *ctx, true).0 } else { left };
            let right = if right_arms { self.sources(scope, *pc, true).0 } else { right };
            // An unchosen arm need not supply bytes. Speculative sources
            // behind a Select are usable only if their domain is complete.
            self.common_source(scope, &left, &right, false)
        })
    }

    fn common_source(
        &mut self,
        scope: Scope<'_, 'f>,
        context: &[(ValueId, usize)],
        target: &[(ValueId, usize)],
        allow_partial: bool,
    ) -> Option<Split> {
        let joins: HashSet<_> = context.iter().filter_map(|(id, _)| self.defs.values[id].param.map(|(at, _)| at)).collect();
        if let Some(at) = target.iter().find_map(|(id, _)| {
            let (at, _) = self.defs.values[id].param?;
            joins.contains(&at).then_some(at)
        }) {
            return Some(Split::Incoming(at));
        }
        let depths: HashMap<_, _> = context.iter().copied().collect();
        let mut common: Vec<_> = target.iter().copied().filter_map(|(id, depth)| {
            Some((depth.max(*depths.get(&id)?), id))
        }).collect();
        common.sort_unstable();
        let mut partial = None;
        for (depth, id) in common {
            let values = self.eval(&Operand::Value(id), depth, Projection::Target, scope);
            if values.exhaustive {
                return Some(Split::Value(id, values));
            }
            if allow_partial && partial.is_none()
                && (!values.values.is_empty() || (self.defs.values[&id].width == Width::B1 && values.missing_memory))
            {
                partial = Some(Split::Value(id, values));
            }
        }
        partial
    }

    fn sources(&mut self, scope: Scope<'_, 'f>, root: ValueId, include_arms: bool) -> (Vec<(ValueId, usize)>, bool) {
        if scope.binding(root, self.defs.values[&root].param).is_some() {
            return (Vec::new(), false);
        }
        let mut queue = vec![(root, 0)];
        let mut seen = HashSet::from([root]);
        let mut next = 0;
        let mut has_arms = false;
        while let Some(&(id, depth)) = queue.get(next) {
            if depth >= MAX_DEPTH || !self.spend() { break; }
            next += 1;
            if self.constant(scope, &Operand::Value(id)).is_some() { continue; }
            let Some((inst, _)) = self.defs.values[&id].producer else { continue };
            if !matches!(inst.op, Op::ReadMem(access) if access.width.bits() <= 64) && !projectable(&inst.op) {
                continue;
            }
            // Until the condition is known, neither arm is a required source.
            let args = if inst.op == Op::Select {
                let condition = self.eval(&inst.args[0], depth + 1, Projection::Target, scope);
                match condition.values.as_slice() {
                    [(_, bit)] if condition.exhaustive => &inst.args[if *bit == 0 { 2..3 } else { 1..2 }],
                    _ if include_arms => &inst.args,
                    _ => {
                        has_arms |= inst.args[1..].iter().any(|arg| matches!(arg, Operand::Value(_)));
                        &inst.args[..1]
                    }
                }
            } else {
                &inst.args
            };
            for arg in args {
                if let Operand::Value(id) = arg && seen.insert(*id) && scope.binding(*id, self.defs.values[id].param).is_none() {
                    queue.push((*id, depth + 1));
                }
            }
        }
        queue.truncate(next);
        (queue, has_arms)
    }

    fn constant(&self, scope: Scope<'_, 'f>, operand: &Operand) -> Option<u64> {
        let (lo, hi) = self.facts.operand(scope.block, operand)?.unsigned()?;
        (lo == hi).then_some(lo)
    }

    fn eval(&mut self, operand: &Operand, depth: usize, projection: Projection, scope: Scope<'_, 'f>) -> Rc<Values> {
        self.eval_bounded(operand, depth, projection, scope, Constraint::default())
    }

    fn eval_bounded(
        &mut self, operand: &Operand, depth: usize, projection: Projection, scope: Scope<'_, 'f>, constraint: Constraint<'f>,
    ) -> Rc<Values> {
        let Constraint { bound, distinct } = constraint;
        match operand {
            Operand::Imm(bits) if bits.width().bits() <= 64 => {
                let value = bits.low_u64();
                Rc::new(if bound.is_none_or(|bound| bound.contains(value)) {
                    Values::singleton(value)
                } else {
                    Values { exhaustive: true, ..Values::default() }
                })
            }
            Operand::Imm(_) => Rc::new(Values::default()),
            Operand::Value(id) => {
                if depth >= MAX_DEPTH {
                    return Rc::new(Values { depth_limited: true, ..Values::limited() });
                }
                let key = (scope.key, *id, projection);
                let cacheable = bound.is_none() && distinct.is_none();
                if cacheable && let Some(value) = self.memo.get(&key) { return Rc::clone(value); }
                if !self.spend() { return Rc::new(Values::limited()); }
                let mut values = self.project(operand, *id, depth, projection, scope, constraint);
                let speculative = values.speculative_status();
                if speculative != values.speculative { Rc::make_mut(&mut values).speculative = speculative; }
                if cacheable && !values.truncated {
                    self.memo.insert(key, Rc::clone(&values));
                }
                values
            }
        }
    }

    fn project(
        &mut self, operand: &Operand, id: ValueId, depth: usize, projection: Projection, scope: Scope<'_, 'f>,
        constraint: Constraint<'f>,
    ) -> Rc<Values> {
        let Constraint { bound, distinct } = constraint;
        let prior = self.facts.operand(scope.block, operand);
        let fact = match (prior, bound) {
            (Some(prior), Some(bound)) => match prior.intersect(bound) {
                Some(fact) => Some(fact),
                None => return Rc::new(Values { exhaustive: true, ..Values::default() }),
            },
            (prior, bound) => prior.or(bound),
        };
        let definition = self.defs.values[&id];
        let selected = match scope.binding(id, definition.param) {
            Some(Choice::Value(_, value)) => Some(Rc::new(Values::singleton(value))),
            Some(Choice::Incoming(_, incoming)) => {
                let (_, index) = definition.param.expect("incoming binding is for a block parameter");
                // A backedge evaluates its arguments in the previous execution.
                // No destination assumptions may follow it to the predecessor.
                let frame = incoming.condition.map(|(id, bit)| Assumption { choice: Choice::Value(id, bit), prior: None });
                let pred = Scope {
                    block: incoming.from, key: ScopeKey::Edge(incoming.from, incoming.index),
                    assumptions: frame.as_ref(), evidence: Backed,
                };
                // Only the argument's result is constrained; its inputs use
                // predecessor facts and constraints implied by the producer.
                let constraint = Constraint { bound: nontrivial(fact), distinct };
                return self.eval_bounded(&incoming.edge.args[index], depth + 1, projection, pred, constraint);
            }
            _ => None,
        };
        if let Some(selected) = selected {
            return if let Some(fact) = fact && selected.values.iter().any(|&(_, value)| !fact.contains(value)) {
                let mut filtered = Values { exhaustive: true, ..Values::default() };
                filtered.merge_status(&selected);
                filtered.values.extend(selected.values.iter().copied().filter(|&(_, value)| fact.contains(value)));
                Rc::new(filtered)
            } else {
                selected
            };
        }
        if let Some((lo, hi)) = prior.and_then(AbsVal::unsigned) && lo == hi {
            return Rc::new(Values::singleton(lo));
        }
        let mut computed = match definition.producer {
            Some((inst, result)) => {
                if let Op::ReadMem(access) = inst.op && access.width.bits() <= 64 {
                    self.load(inst, access, depth + 1, scope)
                } else {
                    Rc::new(self.produce(inst, result, depth + 1, projection, scope, Constraint { bound: fact, distinct }).finish())
                }
            }
            None => Rc::new(Values::default()),
        };
        // A cap on whole words need not limit a pure slice. Use the
        // result fact in this scope, but keep unresolved loads and hard limits.
        let sliced = if computed.can_fallback_to_slice(false)
            && self.budget != 0 && let (Some(fact), Some(slice)) = (fact, distinct)
        {
            let mut sliced = self.enumerate_slice(fact, slice);
            if computed.speculative { sliced.rank_slice_cover(&computed, slice); }
            if sliced.exhaustive { return Rc::new(sliced); }
            Some(sliced)
        } else {
            None
        };
        if computed.exhaustive || computed.depends_on_memory || computed.truncated {
            // A narrow interval alone is not evidence that every value occurs in
            // a table. Prefer the actual checked projection, intersected with the
            // use-site constraint. A missing table cell never supplies a value.
            // A guarded selector can come from mutable memory. A finite address
            // superset is still sufficient: every possible cell must then be
            // supplied by the immutable image. Do not invent missing target words.
            if projection == Projection::LoadAddress
                && !computed.exhaustive
                && let Some(fact) = fact
            {
                // This enumeration is used only if it completes. Don't walk
                // a dense interval already known to exceed the cell cap.
                let mut bounded = if dense_cover_exceeds_cap(fact) {
                    Values::limited()
                } else {
                    enumerate(fact, &mut self.budget)
                };
                if bounded.exhaustive {
                    bounded.rank_cover(&computed);
                    return Rc::new(bounded);
                }
                if bounded.truncated { Rc::make_mut(&mut computed).truncated = true; }
            }
            if let Some(fact) = fact && computed.values.iter().any(|&(_, v)| !fact.contains(v)) {
                Rc::make_mut(&mut computed).values.retain(|&(_, v)| fact.contains(v));
            }
            return computed;
        }
        if let Some(fact) = fact {
            let bounded = sliced.unwrap_or_else(|| {
                let mut bounded = enumerate(fact, &mut self.budget);
                if computed.speculative { bounded.rank_cover(&computed); }
                bounded
            });
            if bounded.exhaustive || computed.values.is_empty() {
                return Rc::new(bounded);
            }
            let partial = Rc::make_mut(&mut computed);
            partial.merge_status(&bounded);
            partial.values.retain(|&(_, v)| fact.contains(v));
        }
        computed
    }

    fn produce(
        &mut self, inst: &'f Inst, result: usize, depth: usize, projection: Projection, scope: Scope<'_, 'f>,
        constraint: Constraint<'f>,
    ) -> Values {
        let bound = nontrivial(constraint.bound);
        match inst.op {
            Op::Select => self.select(&inst.args, depth, projection, scope, bound),
            Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
            | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) => {
                let distinct = if let Op::Extract { lo, .. } = inst.op {
                    Some(lo)
                } else {
                    matches!(inst.op, Op::Trunc(_)).then_some(0)
                }.filter(|_| self.defs.width(&inst.args[0]).bits() <= 64).map(|lo| Slice {
                    inst, lo, bound: bound.unwrap_or_else(|| AbsVal::top(inst.results[result].width)),
                });
                let mut inputs = [None, None, None];
                let mut out = Values { exhaustive: true, ..Values::default() };
                for (index, (slot, arg)) in inputs.iter_mut().zip(&inst.args).enumerate() {
                    let input_bound = if let Some(bound) = bound {
                        let Some(input) = self.input_bound(inst, result, index, bound, scope) else {
                            return out;
                        };
                        nontrivial(Some(input))
                    } else {
                        None
                    };
                    let constraint = Constraint { bound: input_bound, distinct };
                    let candidates = self.eval_bounded(arg, depth, projection, scope, constraint);
                    out.merge_status(&candidates);
                    *slot = Some(candidates);
                }
                if let Some(slice) = distinct {
                    let mask = u64::MAX >> (64 - slice.bound.width().bits());
                    let mut values = BTreeSet::new();
                    if let Some(input) = &inputs[0] {
                        for &(evidence, word) in &input.values {
                            let value = (word >> slice.lo) & mask;
                            if slice.bound.contains(value) {
                                let _ = insert_ranked(&mut values, (evidence, value));
                            }
                        }
                    }
                    // This is a bounded pass over words already recovered, not
                    // a transfer for each tuple. Charge the distinct results.
                    self.budget = self.budget.saturating_sub(values.len());
                    out.values.extend(values);
                    return out;
                }
                let inputs = &inputs[..inst.args.len()];
                if inputs.iter().all(|arg| arg.as_ref().is_some_and(|v| !v.values.is_empty())) {
                    let over_budget = || {
                        // Each recursive entry costs one unit, including the root.
                        let (_, work) = inputs.iter().flatten().fold((1_usize, 1_usize), |(prefix, work), arg| {
                            let prefix = prefix.saturating_mul(arg.values.len());
                            (prefix, work.saturating_add(prefix))
                        });
                        work > self.budget
                    };
                    let inputs_speculative = out.speculative;
                    let mixed_evidence = inputs_speculative
                        && inputs.iter().flatten().all(|arg| arg.values[0].0 == Backed);
                    // Try a bounded slice before spending the budget on an incomplete product.
                    if let Some((fact, slice)) = constraint.bound.zip(constraint.distinct)
                        && (!mixed_evidence || over_budget())
                        && out.can_fallback_to_slice(over_budget())
                        && let Some((lo, hi)) = slice.bound.unsigned()
                        && hi - lo < MAX_CELLS.min(self.budget) as u64
                    {
                        let mut sliced = self.enumerate_slice(fact, slice);
                        if inputs_speculative {
                            sliced.speculative = true;
                            let mask = u64::MAX >> (64 - slice.bound.width().bits());
                            let mut tuple = [AbsVal::top(Width::B1); 3];
                            let witness = inputs.iter().flatten().zip(&inst.args).zip(&mut tuple)
                                .all(|((input, arg), value)| {
                                    let (rank, word) = input.values[0];
                                    *value = AbsVal::constant(self.defs.width(arg), word);
                                    rank == Backed
                                }).then(|| {
                                    transfer_into(&inst.op, &tuple[..inputs.len()], &inst.results, &mut self.results);
                                    self.results[result].unsigned().and_then(|(lo, hi)| {
                                        let value = (lo >> slice.lo) & mask;
                                        (lo == hi && fact.contains(lo) && slice.bound.contains(value)).then_some(value)
                                    })
                                }).flatten();
                            for (rank, word) in &mut sliced.values {
                                if witness != Some((*word >> slice.lo) & mask) { *rank = Speculative; }
                            }
                            sliced.values.sort_unstable();
                        }
                        return sliced;
                    }
                    // This product cannot reach the cell cap. If its tuple
                    // walk cannot finish, leave work for the finite address fact.
                    if projection == Projection::LoadAddress
                        && over_budget()
                        && (bound.and_then(AbsVal::unsigned).is_some_and(|(lo, hi)| {
                            hi - lo < (MAX_CELLS - 1).min(self.budget) as u64
                        }) || constraint.distinct.is_some() && {
                            // Even when the global fact is wide, the retained
                            // inputs can bound this partial product below the cap.
                            let mut envelopes = [AbsVal::top(Width::B1); 3];
                            for ((envelope, values), arg) in envelopes.iter_mut().zip(inputs.iter().flatten()).zip(&inst.args) {
                                let (lo, hi) = values.values.iter().fold((u64::MAX, 0), |(lo, hi), &(_, v)| {
                                    (lo.min(v), hi.max(v))
                                });
                                let top = AbsVal::top(self.defs.width(arg));
                                *envelope = top.restrict_unsigned(lo, hi).unwrap_or(top);
                            }
                            transfer_into(&inst.op, &envelopes[..inputs.len()], &inst.results, &mut self.results);
                            self.results[result].unsigned().is_some_and(|(lo, hi)| hi - lo < (MAX_CELLS - 1) as u64)
                        })
                    {
                        return Values { exhaustive: false, truncated: true, ..out };
                    }
                    let range = bound.unwrap_or_else(|| AbsVal::top(inst.results[result].width)).unsigned();
                    let mut product = Product { inst, result, bound, range, tuple: [AbsVal::top(Width::B1); 3] };
                    let mut values = BTreeSet::new();
                    self.product(inputs, &mut product, Backed, &mut out, &mut values);
                    out.values.extend(values);
                }
                out
            }
            Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..)
            | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_)
            | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => Values::default(),
        }
    }

    fn load(
        &mut self, inst: &Inst, access: Access, depth: usize, scope: Scope<'_, 'f>,
    ) -> Rc<Values> {
        let key = (scope.key, inst.results[0].id);
        if let Some(raw) = self.loads.get(&key) { return Rc::clone(raw); }

        let addresses = self.eval(&inst.args[0], depth, Projection::LoadAddress, scope);
        let mut out = Values {
            exhaustive: true,
            depends_on_memory: true,
            ..Values::default()
        };
        out.merge_status(&addresses);
        let mut loaded = BTreeSet::new();
        for &(evidence, addr) in &addresses.values {
            if !self.spend() {
                out.exhaustive = false;
                out.truncated = true;
                break;
            }
            if self.table_extent.is_some_and(|(load, _, end)| load == key.1
                && addr.checked_add(u64::from(access.width.bits() / 8)).is_none_or(|past| past > end))
            {
                out.exhaustive = false;
                out.missing_memory = true;
                continue;
            }
            if let Some(bits) = self.image.read(addr, access) {
                let value = bits.low_u64();
                let _ = insert_ranked(&mut loaded, (evidence, value));
            } else {
                out.exhaustive = false;
                out.missing_memory = true;
            }
        }
        out.values.extend(loaded);
        let raw = Rc::new(out.finish());
        // Keep only complete words, before any use-site filtering.
        if raw.exhaustive { self.loads.insert(key, Rc::clone(&raw)); }
        raw
    }

    fn enumerate_slice(&mut self, input: AbsVal, slice: Slice<'f>) -> Values {
        transfer_into(&slice.inst.op, &[input], &slice.inst.results, &mut self.results);
        let Some(projected) = self.results[0].intersect(slice.bound) else {
            return Values { exhaustive: true, ..Values::default() };
        };
        let mask = (u64::MAX >> (64 - projected.width().bits())) << slice.lo;
        // Keep one input witness per distinct projected value. The projected
        // interval may span a wrap, so confirm membership against the input.
        let mut values = enumerate_matching(projected, &mut self.budget, |value| {
            let one = value << slice.lo;
            input.restrict_known_bits(mask ^ one, one).and_then(AbsVal::unsigned).map(|(lo, _)| lo)
        });
        values.values.sort_unstable();
        values
    }

    /// A sound preimage for producers whose result bounds can prune their inputs.
    #[expect(clippy::wildcard_enum_match_arm, reason = "only producers with a supported preimage constrain operands")]
    fn input_bound(&mut self, inst: &Inst, result: usize, index: usize, bound: AbsVal, scope: Scope<'_, 'f>) -> Option<AbsVal> {
        let arg = &inst.args[index];
        let width = self.defs.width(arg);
        let top = AbsVal::top(width);
        let Some((lo, hi)) = bound.unsigned() else { return Some(top) };
        if result != 0 || width.bits() > 64 || matches!(arg, Operand::Imm(_)) { return Some(top); }
        let (zero, one) = bound.known_bits()?;
        let mask = u64::MAX >> (64 - width.bits());
        match inst.op {
            Op::ZExt(_) => top.restrict_unsigned(lo, hi)?.restrict_known_bits(zero, one),
            Op::SExt(_) => {
                let (lo, hi) = bound.signed()?;
                top.restrict_signed(lo, hi)?.restrict_known_bits(zero & mask, one & mask)
            }
            Op::Trunc(_) | Op::Extract { .. } => {
                let shift = if let Op::Extract { lo, .. } = inst.op { lo } else { 0 };
                let input = top.restrict_known_bits(zero << shift, one << shift)?;
                let (first, last) = self.facts.operand(scope.block, arg).unwrap_or(top).unsigned()?;
                let field_mask = u64::MAX >> (64 - bound.width().bits());
                let tail_mask = (1u64 << shift) - 1;
                let prefix_mask = !((field_mask << shift) | tail_mask);
                let prefix = first & prefix_mask;
                if last & prefix_mask == prefix {
                    input.restrict_unsigned(prefix | (lo << shift), prefix | (hi << shift) | tail_mask)
                } else {
                    Some(input)
                }
            }
            Op::Binary(Binary::Add | Binary::Sub) | Op::Adc | Op::Sbb if index < 2 => {
                if inst.args.len() == 3 && immediate(&inst.args[2]) != Some(0) { return Some(top); }
                let Some(literal) = immediate(&inst.args[1 - index]) else { return Some(top) };
                let literal = AbsVal::constant(width, literal);
                let (op, args) = if matches!(inst.op, Op::Binary(Binary::Add) | Op::Adc) {
                    (Binary::Sub, [bound, literal])
                } else if index == 0 {
                    (Binary::Add, [bound, literal])
                } else {
                    (Binary::Sub, [literal, bound])
                };
                transfer_into(&Op::Binary(op), &args, &inst.results[..1], &mut self.results);
                Some(self.results[0])
            }
            _ => Some(top),
        }
    }

    fn select(
        &mut self, args: &[Operand], depth: usize, projection: Projection, scope: Scope<'_, 'f>,
        bound: Option<AbsVal>,
    ) -> Values {
        let condition = self.eval(&args[0], depth, Projection::Target, scope);
        let mut out = Values { exhaustive: true, ..Values::default() };
        // A complete boolean cover can prove the address set without
        // reading the predicate; each possible arm still needs a cover.
        let address_cover = projection == Projection::LoadAddress && self.defs.width(&args[0]) == Width::B1;
        if !address_cover { out.merge_status(&condition); }
        out.speculative |= condition.speculative;
        let mut values = BTreeSet::new();
        for (predicate, bit) in condition.cases(true) {
            out.speculative |= predicate == Speculative;
            let arm = self.eval_bounded(&args[if bit == 0 { 2 } else { 1 }], depth, projection, scope,
                Constraint { bound, distinct: None });
            out.merge_status(&arm);
            for &(evidence, value) in &arm.values {
                if !self.spend() {
                    out.truncated = true;
                    out.exhaustive = false;
                    break;
                }
                if !matches!(insert_ranked(&mut values, (predicate.max(evidence), value)), Retention::Kept) {
                    out.truncated = true;
                    out.exhaustive = false;
                }
            }
        }
        out.values.extend(values);
        out
    }

    fn product(
        &mut self,
        inputs: &[Option<Rc<Values>>],
        product: &mut Product<'_>,
        evidence: Evidence,
        out: &mut Values,
        values: &mut BTreeSet<Candidate>,
    ) {
        if !self.spend() {
            out.exhaustive = false;
            out.truncated = true;
            return;
        }
        let index = product.inst.args.len() - inputs.len();
        if let Some((slot, rest)) = inputs.split_first() {
            let width = self.defs.width(&product.inst.args[index]);
            let Some(slot) = slot else { return };
            let lower = product.range.map_or(0, |(lo, _)| lo);
            for &(support, v) in &slot.values {
                let evidence = evidence.max(support);
                // A full backed run can only improve by admitting a smaller
                // backed value. A contiguous prefix from the lower bound has none.
                if values.len() == MAX_CELLS && values.last().is_some_and(|&(rank, last)| {
                    rank == Backed && (evidence == Speculative
                        || last.checked_sub(lower) == Some((MAX_CELLS - 1) as u64))
                }) {
                    // With complete inputs, a full output domain leaves
                    // nothing for the skipped tuples to add.
                    if !out.exhaustive || product.range.is_none_or(|(lo, hi)| hi - lo != (MAX_CELLS - 1) as u64) {
                        out.exhaustive = false;
                        out.truncated = true;
                    }
                    break;
                }
                product.tuple[index] = AbsVal::constant(width, v);
                self.product(rest, product, evidence, out, values);
                if out.truncated && self.budget == 0 { break; }
            }
        } else {
            transfer_into(&product.inst.op, &product.tuple[..index], &product.inst.results, &mut self.results);
            if let Some((lo, hi)) = self.results[product.result].unsigned() && lo == hi {
                if product.bound.is_none_or(|bound| bound.contains(lo))
                    && !matches!(insert_ranked(values, (evidence, lo)), Retention::Kept)
                {
                    out.exhaustive = false;
                    out.truncated = true;
                }
            } else {
                out.exhaustive = false;
            }
        }
    }
}

fn projectable(op: &Op) -> bool {
    matches!(op, Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
        | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_))
}

fn nontrivial(fact: Option<AbsVal>) -> Option<AbsVal> {
    fact.filter(|&fact| fact != AbsVal::top(fact.width()))
}

fn dense_cover_exceeds_cap(fact: AbsVal) -> bool {
    let Some((lo, hi)) = fact.unsigned() else { return false };
    if !(MAX_CELLS as u64..=MAX_CELLS as u64 * 16).contains(&(hi - lo)) {
        return false;
    }
    let Some((zero, one)) = fact.known_bits() else { return false };
    let varying = u64::MAX >> (lo ^ hi).leading_zeros();
    let sign = 1u64 << (fact.width().bits() - 1);
    // Inside one signed half, the unsigned endpoints and the fixed bits
    // suffice to prove that every value in this interval belongs to the fact.
    (lo ^ hi) & sign == 0 && varying & (zero | one) == 0
}

fn enumerate(value: AbsVal, budget: &mut usize) -> Values {
    enumerate_matching(value, budget, Some)
}

fn enumerate_matching(value: AbsVal, budget: &mut usize, mut witness: impl FnMut(u64) -> Option<u64>) -> Values {
    let Some((mut next, hi)) = value.unsigned() else { return Values::default() };
    // Avoid reading table bytes or trying code addresses just because an otherwise
    // unconstrained word has a few fixed bits (for example target alignment).
    if u128::from(hi) - u128::from(next) > MAX_CELLS as u128 * 16 {
        let Some((zero, one)) = value.known_bits() else { return Values::default() };
        let free = (zero | one).count_zeros() - u32::from(64 - value.width().bits());
        if 1u128 << free > MAX_CELLS as u128 {
            return Values::default();
        }
    }
    let mut values = Vec::new();
    loop {
        if *budget == 0 {
            return Values { values, truncated: true, ..Values::default() };
        }
        *budget -= 1;
        if let Some(witness) = witness(next) {
            if values.len() == MAX_CELLS {
                return Values { values, truncated: true, ..Values::default() };
            }
            values.push((Backed, witness));
        }
        let Some(after) = next.checked_add(1) else { break };
        let Some((lo, _)) = value.restrict_unsigned(after, hi).and_then(AbsVal::unsigned) else { break };
        next = lo;
    }
    Values { values, exhaustive: true, ..Values::default() }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn query(text: &str, ranges: &[(u64, &[u8])]) -> TargetSet {
        let f = ir_core::text::parse(text).expect("parse target fixture");
        let facts = crate::value::analyze(&f).expect("analyze target fixture");
        let image = ReadOnlyImage::new(ranges).expect("valid image ranges");
        let (index, context, target) = f.blocks.iter().enumerate().find_map(|(i, b)| {
            let Term::IndirectJump { context, target } = &b.term else { return None };
            Some((i, context, target))
        }).expect("indirect jump in fixture");
        Definitions::new(&f).targets(&facts, BlockId(index as u32), &image, context, target, None)
    }

    fn addresses(pairs: &[(u32, u64)]) -> BTreeSet<Address> {
        pairs.iter().map(|&(context, pc)| Address { context: ContextId(context), pc }).collect()
    }

    fn assert_targets(found: &TargetSet, pairs: &[(u32, u64)]) {
        assert_eq!(found.targets.iter().copied().collect::<BTreeSet<_>>(), addresses(pairs));
    }

    fn complete(found: TargetSet, pairs: &[(u32, u64)]) {
        assert_targets(&found, pairs);
        assert!(found.exhaustive && !found.missing_memory && !found.truncated);
    }

    #[test]
    fn same_negated_and_unrelated_conditions() {
        for (selector, arms, expected) in [
            ("%c", "100:bv32, 200:bv32", &[(1, 100), (2, 200)][..]),
            ("%not", "200:bv32, 100:bv32", &[(1, 100), (2, 200)][..]),
            ("%d", "100:bv32, 200:bv32", &[(1, 100), (1, 200), (2, 100), (2, 200)][..]),
        ] {
            let text = format!("fn @f(%c: bv1, %d: bv1) -> () {{
            entry:
                %not: bv1 = not %c
                %ctx: bv32 = select %c, 1:bv32, 2:bv32
                %pc: bv32 = select {selector}, {arms}
                indirect_jump %ctx, %pc
            }}");
            complete(query(&text, &[]), expected);
        }
    }

    #[test]
    fn reachable_incoming_edge_tuples_and_expressions() {
        for expr in ["", "%addr: bv32 = add %pc, 100:bv32"] {
            let (pc, expected) = if expr.is_empty() { ("%pc", [(1, 10), (2, 20)]) }
                else { ("%addr", [(1, 110), (2, 120)]) };
            let text = format!("fn @f(%c: bv1) -> () {{
            entry:
                br_if 1:bv1, split, impossible
            split:
                br_if %c, join(1:bv32, 10:bv32), join(2:bv32, 20:bv32)
            impossible:
                jump join(3:bv32, 30:bv32)
            join(%ctx: bv32, %pc: bv32):
                {expr}
                indirect_jump %ctx, {pc}
            }}");
            complete(query(&text, &[]), &expected);
        }
    }

    #[test]
    fn dispatch_guards_bound_wide_incoming_operands() {
        let text = "fn @f(%x: bv32, %y: bv32) -> () {
        entry:
            jump join(%x, %y)
        join(%ctx: bv32, %pc: bv32):
            %valid_context: bv1 = ule %ctx, 1:bv32
            br_if %valid_context, check_pc, stop
        check_pc:
            %valid_pc: bv1 = ule %pc, 1:bv32
            br_if %valid_pc, dispatch, stop
        dispatch:
            indirect_jump %ctx, %pc
        stop:
            ret
        }";
        complete(query(text, &[]), &[(0, 0), (0, 1), (1, 0), (1, 1)]);
    }

    #[test]
    fn dispatch_bounds_intersect_incoming_bounds_before_enumeration() {
        let text = "fn @f(%x: bv11) -> () {
        entry:
            %low: bv1 = ule %x, 2046:bv11
            br_if %low, lower, upper
        lower:
            jump join(1:bv32, %x)
        upper:
            jump join(2:bv32, %x)
        join(%ctx: bv32, %pc: bv11):
            %valid: bv1 = ule 2046:bv11, %pc
            br_if %valid, dispatch, stop
        dispatch:
            %target: bv32 = zext[bv32] %pc
            indirect_jump %ctx, %target
        stop:
            ret
        }";
        complete(query(text, &[]), &[(1, 2046), (2, 2047)]);
    }

    #[test]
    fn dispatch_bounds_reach_pure_inputs_on_incoming_edges() {
        for producer in [
            "%arg: bv32 = zext[bv32] %x",
            "%offset: bv11 = add %x, 17:bv11
             %restored: bv11 = sub %offset, 17:bv11
             %arg: bv32 = zext[bv32] %restored",
            "%wide: bv12 = zext[bv12] %x
             %narrow: bv11 = trunc[bv11] %wide
             %arg: bv32 = zext[bv32] %narrow",
        ] {
            let text = format!("fn @f(%x: bv11) -> () {{
            entry:
                {producer}
                %low: bv1 = ule %x, 2046:bv11
                br_if %low, lower, upper
            lower:
                jump join(1:bv32, %arg)
            upper:
                jump join(2:bv32, %arg)
            join(%ctx: bv32, %pc: bv32):
                %valid: bv1 = ule 2046:bv32, %pc
                br_if %valid, dispatch, stop
            dispatch:
                indirect_jump %ctx, %pc
            stop:
                ret
            }}");
            complete(query(&text, &[]), &[(1, 2046), (2, 2047)]);
        }
    }

    #[test]
    fn dispatch_bounds_count_distinct_extracted_values_on_each_predecessor() {
        for (producer, slice) in [
            ("", "extract[10, bv2] %x"),
            ("%sum: bv12 = add %x, 1:bv12", "extract[10, bv2] %sum"),
            ("%sum: bv12 = add %x, 1:bv12", "trunc[bv2] %sum"),
        ] {
            let text = format!("fn @f(%x: bv12, %side: bv1) -> () {{
        entry:
            br_if %side, left, right
        left:
            {producer}
            %part: bv2 = {slice}
            jump join(1:bv32, %part)
        right:
            %high: bv1 = ule 3072:bv12, %x
            br_if %high, upper, stop
        upper:
            %top: bv2 = extract[10, bv2] %x
            jump join(2:bv32, %top)
        join(%ctx: bv32, %pc: bv2):
            %valid: bv1 = ule 2:bv2, %pc
            br_if %valid, dispatch, stop
        dispatch:
            %target: bv32 = zext[bv32] %pc
            indirect_jump %ctx, %target
        stop:
            ret
        }}");
            complete(query(&text, &[]), &[(1, 2), (1, 3), (2, 3)]);
        }
    }

    #[test]
    fn dispatch_bounds_a_slice_of_a_two_input_sum() {
        let text = "fn @f(%x: bv11, %y: bv11) -> () {
        entry:
            %a: bv12 = zext[bv12] %x
            %b: bv12 = zext[bv12] %y
            %sum: bv12 = add %a, %b
            %part: bv2 = extract[10, bv2] %sum
            %valid: bv1 = ule 2:bv2, %part
            br_if %valid, dispatch, stop
        dispatch:
            %target: bv32 = zext[bv32] %part
            indirect_jump 0:bv32, %target
        stop:
            ret
        }";
        complete(query(text, &[]), &[(0, 2), (0, 3)]);
    }

    #[test]
    fn dispatch_bounds_a_slice_when_the_product_exceeds_budget() {
        let text = "fn @f(%x: bv10, %y: bv10) -> () {
        entry:
            %a: bv12 = zext[bv12] %x
            %b: bv12 = zext[bv12] %y
            %sum: bv12 = add %a, %b
            %part: bv2 = extract[9, bv2] %sum
            %valid: bv1 = ule 2:bv2, %part
            br_if %valid, dispatch, stop
        dispatch:
            %target: bv32 = zext[bv32] %part
            indirect_jump 0:bv32, %target
        stop:
            ret
        }";
        complete(query(text, &[]), &[(0, 2), (0, 3)]);
    }

    #[test]
    fn dispatch_bounds_a_slice_when_recursive_entries_exceed_budget() {
        let text = "fn @f(%x: bv10, %y: bv3) -> () {
        entry:
            %valid: bv1 = ult %x, 768:bv10
            br_if %valid, dispatch, stop
        dispatch:
            %a: bv12 = zext[bv12] %x
            %b: bv12 = zext[bv12] %y
            %sum: bv12 = add %a, %b
            %part: bv10 = trunc[bv10] %sum
            %target: bv32 = zext[bv32] %part
            indirect_jump 0:bv32, %target
        stop:
            ret
        }";
        complete(query(text, &[]), &(0..=774).map(|pc| (0, pc)).collect::<Vec<_>>());
    }

    #[test]
    fn predecessor_edge_arguments_exhaust_the_query_budget() {
        use std::fmt::Write as _;

        let mut args = String::new();
        let mut params = String::new();
        for i in 0..MAX_WORK {
            args.push_str(", 0:bv1");
            write!(params, ", %p{i}: bv1").expect("write fixture parameter");
        }
        let text = format!("fn @f(%c: bv1) -> () {{
        entry:
            br_if %c, join(1:bv32, 10:bv32{args}), join(2:bv32, 20:bv32{args})
        join(%ctx: bv32, %pc: bv32{params}):
            indirect_jump %ctx, %pc
        }}");
        let found = query(&text, &[]);
        assert!(found.targets.is_empty());
        assert!(found.truncated && !found.exhaustive && !found.missing_memory);
    }

    #[test]
    fn predecessor_use_list_visits_exhaust_the_query_budget() {
        use std::fmt::Write as _;

        let mut text = "fn @f(%c: bv1) -> () {
        entry:
            br_if %c, join(1:bv32, 10:bv32), other
        other:
        ".to_owned();
        for i in 0..MAX_WORK {
            writeln!(text, "%u{i}: bv1 = not %c").expect("write fixture instruction");
        }
        text.push_str("
            jump join(2:bv32, 20:bv32)
        join(%ctx: bv32, %pc: bv32):
            indirect_jump %ctx, %pc
        }");
        let found = query(&text, &[]);
        assert!(found.targets.is_empty());
        assert!(found.truncated && !found.exhaustive && !found.missing_memory);
    }

    #[test]
    fn loop_predecessor_uses_its_own_parameter_values() {
        let text = "fn @f() -> () {
        entry:
            jump head(0:bv32, 100:bv32)
        head(%ctx: bv32, %pc: bv32):
            %again: bv1 = havoc[bv1]
            br_if %again, next, exit
        next:
            %pred: bv32 = add %ctx, 200:bv32
            jump head(1:bv32, %pred)
        exit:
            indirect_jump %ctx, %pc
        }";
        // The backedge's address uses the prior context (0 or 1), not the
        // context it is about to pass to the header (always 1).
        complete(query(text, &[]), &[(0, 100), (1, 200), (1, 201)]);
    }

    #[test]
    fn table_word_bits_compose_with_a_shared_select() {
        let text = "fn @f(%c: bv1, %i: bv1) -> () {
        entry:
            %index: bv32 = zext[bv32] %i
            %off: bv32 = shl %index, 2:bv32
            %addr: bv32 = add %off, 4096:bv32
            %word: bv32 = read_mem[bv32, le, align=4] %addr
            %ctx0: bv32 = and %word, 1:bv32
            %pc0: bv32 = and %word, 4294967294:bv32
            %ctx: bv32 = select %c, %ctx0, 3:bv32
            %pc: bv32 = select %c, %pc0, 300:bv32
            indirect_jump %ctx, %pc
        }";
        let words = [100u32, 201].map(u32::to_le_bytes).concat();
        complete(query(text, &[(4096, &words)]), &[(0, 100), (1, 200), (3, 300)]);
        let optional = text.replace("%pc: bv32 = select %c, %pc0, 300:bv32", "%pc: bv32 = add %pc0, 0:bv32");
        complete(query(&optional, &[(4096, &words)]), &[(0, 100), (1, 200), (3, 100), (3, 200)]);
        let found = query(text, &[(4096, &words[..4])]);
        assert_targets(&found, &[(0, 100), (3, 300)]);
        assert!(!found.exhaustive && found.missing_memory && !found.truncated);
    }

    #[test]
    fn slices_reuse_complete_table_words() {
        use std::fmt::Write as _;

        let mut text = "fn @f(%i: bv9) -> () {
        entry:
            %index: bv32 = zext[bv32] %i
            %off: bv32 = shl %index, 2:bv32
            %addr: bv32 = add 4096:bv32, %off
            %word: bv32 = read_mem[bv32, le, align=4] %addr
            %fold0: bv1 = extract[0, bv1] %word
        ".to_owned();
        for bit in 1..16 {
            writeln!(text, "%bit{bit}: bv1 = extract[{bit}, bv1] %word
                %fold{bit}: bv1 = or %fold{}, %bit{bit}", bit - 1).expect("write fixture instruction");
        }
        text.push_str("
            %target: bv32 = zext[bv32] %fold15
            indirect_jump 0:bv32, %target
        }");
        // Only the last slice varies; representatives of any earlier slice
        // cannot stand in for all the original words.
        let words: Vec<_> = (0..512u32).flat_map(|i| ((i << 16) | ((i & 1) << 15)).to_le_bytes()).collect();
        complete(query(&text, &[(4096, &words)]), &[(0, 0), (0, 1)]);
    }

    #[test]
    fn incomplete_load_address_predicate_requires_both_immutable_slots() {
        for other in [4100, 1 << 20] {
            let text = format!("fn @f() -> () {{
            entry:
                %byte: bv8 = read_mem[bv8, le, align=1] 256:bv32
                %bit: bv1 = extract[0, bv1] %byte
                %addr: bv32 = select %bit, 4096:bv32, {other}:bv32
                %pc: bv32 = read_mem[bv32, le, align=4] %addr
                indirect_jump 0:bv32, %pc
            }}");
            let first = 100u32.to_le_bytes();
            let second = 200u32.to_le_bytes();
            complete(query(&text, &[(4096, &first), (other, &second)]), &[(0, 100), (0, 200)]);
            for (slot, word, target) in [(4096, &first, 100), (other, &second, 200)] {
                let found = query(&text, &[(slot, word)]);
                assert_targets(&found, &[(0, target)]);
                assert!(!found.exhaustive && found.missing_memory && !found.truncated);
            }
        }
    }

    #[test]
    fn guarded_mutable_selector_requires_all_immutable_table_slots() {
        let text = "fn @f() -> () {
        entry:
            %idx: bv32 = read_mem[bv32, le, align=4] 256:bv32
            %valid: bv1 = ult %idx, 3:bv32
            br_if %valid, dispatch, stop
        dispatch:
            %off: bv32 = shl %idx, 2:bv32
            %addr: bv32 = add 4096:bv32, %off
            %pc: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %pc
        stop:
            ret
        }";
        let words = [100u32, 200, 300].map(u32::to_le_bytes).concat();
        complete(query(text, &[(4096, &words)]), &[(0, 100), (0, 200), (0, 300)]);
        let found = query(text, &[(4096, &words[..4]), (4104, &words[8..])]);
        assert_targets(&found, &[(0, 100), (0, 300)]);
        assert!(!found.exhaustive && found.missing_memory && !found.truncated);
    }

    #[test]
    fn guarded_load_address_cover_survives_expensive_selector_product() {
        let text = "fn @f(%x: bv10, %y: bv10) -> () {
        entry:
            %lhs: bv32 = zext[bv32] %x
            %rhs: bv32 = zext[bv32] %y
            %idx: bv32 = mul %lhs, %rhs
            %valid: bv1 = ult %idx, 12:bv32
            br_if %valid, dispatch, stop
        dispatch:
            %off: bv32 = shl %idx, 2:bv32
            %addr: bv32 = add 4096:bv32, %off
            %pc: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %pc
        stop:
            ret
        }";
        let words: Vec<_> = (100..112u32).flat_map(u32::to_le_bytes).collect();
        let expected: Vec<_> = (100..112).map(|pc| (0, pc)).collect();
        complete(query(text, &[(4096, &words)]), &expected);
    }

    #[test]
    fn complete_load_address_covers_keep_backed_targets_first() {
        for address in [
            "%addr: bv32 = select %bit, 4100:bv32, 4096:bv32",
            "%index: bv32 = zext[bv32] %bit
             %off: bv32 = shl %index, 2:bv32
             %addr: bv32 = add 4096:bv32, %off",
        ] {
            let text = format!("fn @f(%i: bv1) -> () {{
            entry:
                %input: bv32 = zext[bv32] %i
                %slot: bv32 = add 256:bv32, %input
                %selector: bv8 = read_mem[bv8, le, align=1] %slot
                %bit: bv1 = extract[0, bv1] %selector
                {address}
                %pc: bv32 = read_mem[bv32, le, align=4] %addr
                indirect_jump 0:bv32, %pc
            }}");
            let words = [100u32, 200].map(u32::to_le_bytes).concat();
            let found = query(&text, &[(256, &[1]), (4096, &words)]);
            assert_eq!(found.targets.first(), Some(&Address { context: ContextId(0), pc: 200 }));
            complete(found, &[(0, 100), (0, 200)]);
        }
    }

    fn memory_ranked_address_slice(input_bits: u16, lo: usize, bits: u16, words: &[u32]) -> TargetSet {
        let text = format!("fn @f(%i: bv1, %x: bv{input_bits}) -> () {{
        entry:
            %input: bv32 = zext[bv32] %i
            %slot: bv32 = add 256:bv32, %input
            %selector: bv8 = read_mem[bv8, le, align=1] %slot
            %p: bv1 = extract[0, bv1] %selector
            %base: bv12 = select %p, 2048:bv12, 0:bv12
            %offset: bv12 = zext[bv12] %x
            %sum: bv12 = add %base, %offset
            %slice: bv{bits} = extract[{lo}, bv{bits}] %sum
            %index: bv32 = zext[bv32] %slice
            %off: bv32 = shl %index, 2:bv32
            %addr: bv32 = add 4096:bv32, %off
            %pc: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %pc
        }}");
        let image: Vec<_> = words.iter().flat_map(|word| word.to_le_bytes()).collect();
        query(&text, &[(256, &[1]), (4096, &image)])
    }

    #[test]
    fn affordable_mixed_product_witnesses_multiple_slice_values() {
        let words = [100, 110, 120, 130, 200, 210, 220, 230];
        let found = memory_ranked_address_slice(11, 9, 3, &words);
        assert_eq!(&found.targets[..2], &[Address { context: ContextId(0), pc: 200 }, Address { context: ContextId(0), pc: 210 }]);
        complete(found, &words.map(|word| (0, u64::from(word))));
    }

    #[test]
    fn product_cap_preserves_provenance_of_discarded_speculative_words() {
        let found = memory_ranked_address_slice(10, 11, 1, &[100, 200]);
        assert_eq!(found.targets, [Address { context: ContextId(0), pc: 200 }, Address { context: ContextId(0), pc: 100 }]);
        complete(found, &[(0, 100), (0, 200)]);
    }

    #[test]
    fn address_slice_keeps_memory_backed_target_first() {
        let text = "fn @f(%i: bv1, %x: bv11) -> () {
        entry:
            %input: bv32 = zext[bv32] %i
            %slot: bv32 = add 256:bv32, %input
            %selector: bv8 = read_mem[bv8, le, align=1] %slot
            %p: bv1 = extract[0, bv1] %selector
            %base: bv12 = select %p, 2050:bv12, 0:bv12
            %offset: bv12 = zext[bv12] %x
            %sum: bv12 = add %base, %offset
            %bit: bv1 = extract[11, bv1] %sum
            %index: bv32 = zext[bv32] %bit
            %off: bv32 = shl %index, 2:bv32
            %addr: bv32 = add 4096:bv32, %off
            %pc: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %pc
        }";
        let words = [100u32, 200].map(u32::to_le_bytes).concat();
        let found = query(text, &[(256, &[1]), (4096, &words)]);
        assert_eq!(found.targets.first(), Some(&Address { context: ContextId(0), pc: 200 }));
        complete(found, &[(0, 100), (0, 200)]);
    }

    #[test]
    fn address_slice_ranks_different_representative_of_backed_bit() {
        let text = "fn @f(%i: bv1, %x: bv11) -> () {
        entry:
            %input: bv32 = zext[bv32] %i
            %slot: bv32 = add 256:bv32, %input
            %selector: bv8 = read_mem[bv8, le, align=1] %slot
            %p: bv1 = extract[0, bv1] %selector
            %base: bv12 = select %p, 2050:bv12, 2048:bv12
            %offset: bv12 = zext[bv12] %x
            %sum: bv12 = add %base, %offset
            %bit: bv1 = extract[11, bv1] %sum
            %index: bv32 = zext[bv32] %bit
            %off: bv32 = shl %index, 2:bv32
            %addr: bv32 = add 4096:bv32, %off
            %pc: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %pc
        }";
        let words = [100u32, 200].map(u32::to_le_bytes).concat();
        let found = query(text, &[(256, &[1]), (4096, &words)]);
        assert_eq!(found.targets, [Address { context: ContextId(0), pc: 200 }, Address { context: ContextId(0), pc: 100 }]);
        complete(found, &[(0, 100), (0, 200)]);
    }

    #[test]
    fn mixed_carry_does_not_exhaust_work_on_load_address_slice() {
        let text = "fn @f(%x: bv9, %y: bv9, %i: bv11) -> () {
        entry:
            %p: bv1 = ult %i, 1024:bv11
            %carry: bv1 = select %p, 1:bv1, 0:bv1
            %lhs: bv11 = zext[bv11] %x
            %rhs: bv11 = zext[bv11] %y
            %sum: bv11, %flag: bv1, %overflow: bv1 = adc %lhs, %rhs, %carry
            %bit: bv1 = extract[9, bv1] %sum
            %index: bv32 = zext[bv32] %bit
            %off: bv32 = shl %index, 2:bv32
            %addr: bv32 = add 4096:bv32, %off
            %pc: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %pc
        }";
        let words = [100u32, 200].map(u32::to_le_bytes).concat();
        complete(query(text, &[(4096, &words)]), &[(0, 100), (0, 200)]);
    }

    #[test]
    fn speculative_carry_allows_a_complete_load_address_slice() {
        let text = "fn @f(%x: bv10, %y: bv10) -> () {
        entry:
            %selector: bv8 = read_mem[bv8, le, align=1] 256:bv32
            %p: bv1 = extract[0, bv1] %selector
            %carry: bv1 = select %p, 1:bv1, 0:bv1
            %lhs: bv12 = zext[bv12] %x
            %rhs: bv12 = zext[bv12] %y
            %sum: bv12, %flag: bv1, %overflow: bv1 = adc %lhs, %rhs, %carry
            %bit: bv1 = extract[10, bv1] %sum
            %index: bv32 = zext[bv32] %bit
            %off: bv32 = shl %index, 2:bv32
            %addr: bv32 = add 4096:bv32, %off
            %pc: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %pc
        }";
        let words = [100u32, 200].map(u32::to_le_bytes).concat();
        complete(query(text, &[(4096, &words)]), &[(0, 100), (0, 200)]);
    }

    #[test]
    fn depth_limited_load_address_slice_keeps_backed_target_first() {
        use std::fmt::Write as _;

        let mut text = "fn @f(%c: bv1, %x: bv11, %v0: bv1".to_owned();
        for i in 1..=MAX_DEPTH {
            write!(text, ", %v{i}: bv1").expect("write fixture parameter");
        }
        text.push_str(") -> () {\nentry:\n");
        let mut prior = "%v0".to_owned();
        for i in 1..=MAX_DEPTH {
            writeln!(text, "%deep{i}: bv1 = xor {prior}, %v{i}").expect("write fixture instruction");
            prior = format!("%deep{i}");
        }
        writeln!(text, "%p: bv1 = select %c, 1:bv1, {prior}").expect("write fixture instruction");
        text.push_str("
            %base: bv12 = select %p, 2050:bv12, 0:bv12
            %offset: bv12 = zext[bv12] %x
            %sum: bv12 = add %base, %offset
            %bit: bv1 = extract[11, bv1] %sum
            %index: bv32 = zext[bv32] %bit
            %off: bv32 = shl %index, 2:bv32
            %addr: bv32 = add 4096:bv32, %off
            %pc: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %pc
        }");
        let words = [100u32, 200].map(u32::to_le_bytes).concat();
        let found = query(&text, &[(4096, &words)]);
        assert_eq!(found.targets, [Address { context: ContextId(0), pc: 200 }, Address { context: ContextId(0), pc: 100 }]);
        complete(found, &[(0, 100), (0, 200)]);
    }

    #[test]
    fn partial_shared_predicate_keeps_the_unobserved_pair() {
        let text = "fn @f() -> () {
        entry:
            %unread: bv8 = read_mem[bv8, le, align=1] 256:bv32
            %index: bv1 = extract[0, bv1] %unread
            %slot: bv32 = select %index, 4096:bv32, 4097:bv32
            %byte: bv8 = read_mem[bv8, le, align=1] %slot
            %bit: bv1 = extract[0, bv1] %byte
            %ctx: bv32 = select %bit, 1:bv32, 2:bv32
            %pc: bv32 = select %bit, 100:bv32, 200:bv32
            indirect_jump %ctx, %pc
        }";
        for bytes in [&[][..], &[(4096, &[0][..])][..]] {
            let found = query(text, bytes);
            assert_targets(&found, &[(1, 100), (2, 200)]);
            assert!(!found.exhaustive && found.missing_memory && !found.truncated);
        }
    }

    #[test]
    fn observed_arm_survives_the_value_and_pair_caps() {
        let text = "fn @f(%i: bv1, %c: bv1, %p: bv10) -> () {
        entry:
            %index: bv32 = zext[bv32] %i
            %slot: bv32 = add 4096:bv32, %index
            %byte: bv8 = read_mem[bv8, le, align=1] %slot
            %bit: bv1 = extract[0, bv1] %byte
            %speculative: bv32 = zext[bv32] %p
            %pc: bv32 = select %bit, 8192:bv32, %speculative
            %target: bv32 = add %pc, 2:bv32
            %ctx: bv32 = zext[bv32] %c
            indirect_jump %ctx, %target
        }";
        let found = query(text, &[(4096, &[1])]);
        for context in [ContextId(0), ContextId(1)] {
            assert!(found.targets.contains(&Address { context, pc: 8194 }));
        }
        assert_eq!(found.targets.len(), MAX_CELLS);
        assert!(!found.exhaustive && found.missing_memory && found.truncated);
    }

    #[test]
    fn speculative_context_does_not_displace_backed_pairs() {
        let text = "fn @f(%i: bv1, %p: bv10) -> () {
        entry:
            %index: bv32 = zext[bv32] %i
            %slot: bv32 = add 4096:bv32, %index
            %byte: bv8 = read_mem[bv8, le, align=1] %slot
            %bit: bv1 = extract[0, bv1] %byte
            %ctx: bv32 = select %bit, 1:bv32, 2:bv32
            %pc: bv32 = zext[bv32] %p
            indirect_jump %ctx, %pc
        }";
        let found = query(text, &[(4096, &[1])]);
        let expected = (0..1024).map(|pc| Address { context: ContextId(1), pc }).collect::<Vec<_>>();
        assert_eq!(found.targets, expected);
        assert!(!found.exhaustive && found.missing_memory && found.truncated);
    }

    #[test]
    fn context_cap_keeps_backed_pair_before_eight_speculative_contexts() {
        let text = "fn @f(%i: bv1, %c: bv3) -> () {
        entry:
            %index: bv32 = zext[bv32] %i
            %slot: bv32 = add 4096:bv32, %index
            %byte: bv8 = read_mem[bv8, le, align=1] %slot
            %bit: bv1 = extract[0, bv1] %byte
            %speculative: bv32 = zext[bv32] %c
            %ctx: bv32 = select %bit, 9:bv32, %speculative
            indirect_jump %ctx, 100:bv32
        }";
        let found = query(text, &[(4096, &[1])]);
        let expected = [9, 0, 1, 2, 3, 4, 5, 6].map(|ctx| Address { context: ContextId(ctx), pc: 100 });
        assert_eq!(found.targets, expected);
        assert!(!found.exhaustive && found.missing_memory && found.truncated);
    }

    #[test]
    fn saturated_product_emits_retained_targets() {
        let text = "fn @f(%x: bv10, %y: bv10) -> () {
        entry:
            %a: bv32 = zext[bv32] %x
            %b: bv32 = zext[bv32] %y
            %sum: bv32 = add %a, %b
            indirect_jump 0:bv32, %sum
        }";
        let found = query(text, &[]);
        let expected = (0..MAX_CELLS as u64).map(|pc| Address { context: ContextId(0), pc }).collect::<Vec<_>>();
        assert_eq!(found.targets, expected);
        assert!(!found.exhaustive && !found.missing_memory && found.truncated);

        // The wrapping product can still improve its retained set when
        // evaluation exhausts the budget. Its recovered targets still emit.
        let wrapping = text.replace("add %a", "sub %a");
        let found = query(&wrapping, &[]);
        assert_eq!(found.targets.len(), MAX_CELLS);
        assert_eq!(found.targets[0], Address { context: ContextId(0), pc: 0 });
        assert!(!found.exhaustive && !found.missing_memory && found.truncated);
    }

    #[test]
    fn full_product_domain_closes_masked_targets() {
        let text = "fn @f(%x: bv10, %bit: bv1) -> () {
        entry:
            %y: bv10 = zext[bv10] %bit
            %sum: bv10 = add %x, %y
            %masked: bv10 = and %sum, 512:bv10
            %target: bv32 = zext[bv32] %masked
            indirect_jump 0:bv32, %target
        }";
        complete(query(text, &[]), &[(0, 0), (0, 512)]);
    }

    #[test]
    fn separate_tables_use_the_same_index() {
        let text = "fn @f(%i: bv1) -> () {
        entry:
            %index: bv32 = zext[bv32] %i
            %off: bv32 = shl %index, 2:bv32
            %ctx_addr: bv32 = add %off, 4096:bv32
            %ctx: bv32 = read_mem[bv32, le, align=4] %ctx_addr
            %pc_addr: bv32 = add %off, 8192:bv32
            %pc: bv32 = read_mem[bv32, le, align=4] %pc_addr
            indirect_jump %ctx, %pc
        }";
        let contexts = [1u32, 2].map(u32::to_le_bytes).concat();
        let targets = [100u32, 200].map(u32::to_le_bytes).concat();
        complete(query(text, &[(4096, &contexts), (8192, &targets)]), &[(1, 100), (2, 200)]);
    }

    #[test]
    fn unresolved_arms_keep_the_other_pairs_and_status() {
        for (insts, unknown, missing, truncated) in [
            (String::new(), "%x".to_owned(), false, false),
            ("%missing: bv32 = read_mem[bv32, le, align=4] 4096:bv32\n".to_owned(),
                "%missing".to_owned(), true, false),
            ((0..MAX_DEPTH).fold(String::new(), |mut insts, i| {
                use std::fmt::Write as _;
                let prev = if i == 0 { "%x".to_owned() } else { format!("%v{}", i - 1) };
                writeln!(insts, "%v{i}: bv32 = add {prev}, 1:bv32").expect("write fixture instruction");
                insts
            }), format!("%v{}", MAX_DEPTH - 1), false, true),
        ] {
            let text = format!("fn @f(%c: bv1, %x: bv32) -> () {{
            entry:
                {insts}
                %ctx: bv32 = select %c, 1:bv32, 2:bv32
                %pc: bv32 = select %c, {unknown}, 200:bv32
                indirect_jump %ctx, %pc
            }}");
            let found = query(&text, &[]);
            assert_targets(&found, &[(2, 200)]);
            assert!(!found.exhaustive);
            assert_eq!(found.missing_memory, missing);
            assert_eq!(found.truncated, truncated);
        }
    }

    #[test]
    fn pair_and_context_caps_are_global() {
        for bits in [3, 4] {
            let text = format!("fn @f(%c: bv{bits}, %p: bv11) -> () {{
            entry:
                %ctx: bv32 = zext[bv32] %c
                %pc: bv32 = zext[bv32] %p
                indirect_jump %ctx, %pc
            }}");
            let found = query(&text, &[]);
            assert_eq!(found.targets.len(), MAX_CELLS);
            assert!(!found.exhaustive && found.truncated && !found.missing_memory);
        }
    }
}
