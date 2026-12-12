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
    pub(super) targets: BTreeSet<Address>,
    pub(super) exhaustive: bool,
    pub(super) missing_memory: bool,
    pub(super) truncated: bool,
}

#[derive(Default)]
struct Values {
    values: Vec<u64>,
    exhaustive: bool,
    depends_on_memory: bool,
    missing_memory: bool,
    truncated: bool,
}

impl Values {
    fn singleton(value: u64) -> Self {
        Self { values: vec![value], exhaustive: true, ..Self::default() }
    }

    fn limited() -> Self {
        Self { truncated: true, ..Self::default() }
    }

    fn merge_status(&mut self, rhs: &Self) {
        self.exhaustive &= rhs.exhaustive;
        self.depends_on_memory |= rhs.depends_on_memory;
        self.missing_memory |= rhs.missing_memory;
        self.truncated |= rhs.truncated;
    }

    fn cases(&self, boolean: bool) -> impl Iterator<Item = u64> + '_ {
        let unseen: &[u64] = if !boolean || self.exhaustive {
            &[]
        } else {
            match self.values.as_slice() {
                [] => &[0, 1],
                [0] => &[1],
                [1] => &[0],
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
    contexts: BTreeSet<ContextId>,
}

impl Pairs {
    fn new() -> Self {
        Self { out: TargetSet { exhaustive: true, ..TargetSet::default() }, contexts: BTreeSet::new() }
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
}

struct Query<'a, 'f, 'i> {
    facts: &'a ValueAnalysis,
    image: &'a ReadOnlyImage<'i>,
    defs: &'a Definitions<'f>,
    memo: HashMap<(ScopeKey, ValueId, Projection), Rc<Values>>,
    next_case: usize,
    budget: usize,
    results: Vec<AbsVal>,
    table_extent: Option<(ValueId, u64, u64)>,
}

impl<'f> Query<'_, 'f, '_> {
    fn targets(&mut self, block: BlockId, context: &Operand, target: &Operand) -> TargetSet {
        let scope = Scope { block, key: ScopeKey::Plain(block), assumptions: None };
        let mut pairs = Pairs::new();
        self.partition(scope, context, target, 0, &mut pairs);
        pairs.out
    }

    fn partition(&mut self, scope: Scope<'_, 'f>, context: &Operand, target: &Operand, level: usize, pairs: &mut Pairs) -> bool {
        let split = (level < MAX_DEPTH).then(|| self.split(scope, context, target)).flatten();
        match split {
            Some(Split::Value(id, values)) => {
                pairs.merge_status(&values);
                for value in values.cases(self.defs.values[&id].width == Width::B1) {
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
        for &ctx in &contexts.values {
            // The verifier checks context width independently of pointer width.
            let context = ContextId(ctx as u32);
            if pairs.contexts.len() == MAX_CONTEXTS && !pairs.contexts.contains(&context) {
                pairs.out.targets.clear();
                pairs.truncate();
                return false;
            }
            pairs.contexts.insert(context);
        }
        if contexts.exhaustive && contexts.values.is_empty() { return true; }
        let targets = self.eval(target, 0, Projection::Target, scope);
        pairs.merge_status(&targets);
        // Keep the preferred PCs ahead of speculative ones for every context.
        for &pc in &targets.values {
            for &ctx in &contexts.values {
                let address = Address { context: ContextId(ctx as u32), pc };
                if !self.spend() || (pairs.out.targets.len() == MAX_CELLS && !pairs.out.targets.contains(&address)) {
                    pairs.truncate();
                    return false;
                }
                pairs.out.targets.insert(address);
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
                    [bit] if condition.exhaustive => &inst.args[if *bit == 0 { 2..3 } else { 1..2 }],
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
        self.eval_bounded(operand, depth, projection, scope, None)
    }

    fn eval_bounded(
        &mut self, operand: &Operand, depth: usize, projection: Projection, scope: Scope<'_, 'f>, bound: Option<AbsVal>,
    ) -> Rc<Values> {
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
                if depth >= MAX_DEPTH { return Rc::new(Values::limited()); }
                let key = (scope.key, *id, projection);
                if bound.is_none() && let Some(value) = self.memo.get(&key) { return Rc::clone(value); }
                if !self.spend() { return Rc::new(Values::limited()); }
                let values = self.project(operand, *id, depth, projection, scope, bound);
                if bound.is_none() && !values.truncated {
                    self.memo.insert(key, Rc::clone(&values));
                }
                values
            }
        }
    }

    fn project(
        &mut self, operand: &Operand, id: ValueId, depth: usize, projection: Projection, scope: Scope<'_, 'f>,
        bound: Option<AbsVal>,
    ) -> Rc<Values> {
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
                let pred = Scope { block: incoming.from, key: ScopeKey::Edge(incoming.from, incoming.index), assumptions: frame.as_ref() };
                // Constrain the argument's result before enumerating its domain,
                // without applying the destination fact to its inputs.
                let bound = fact.filter(|&fact| fact != AbsVal::top(definition.width));
                return self.eval_bounded(&incoming.edge.args[index], depth + 1, projection, pred, bound);
            }
            _ => None,
        };
        if let Some(selected) = selected {
            return if let Some(fact) = fact && selected.values.iter().any(|&value| !fact.contains(value)) {
                let mut filtered = Values { exhaustive: true, ..Values::default() };
                filtered.merge_status(&selected);
                filtered.values.extend(selected.values.iter().copied().filter(|&value| fact.contains(value)));
                Rc::new(filtered)
            } else {
                selected
            };
        }
        if let Some((lo, hi)) = prior.and_then(AbsVal::unsigned) && lo == hi {
            return Rc::new(Values::singleton(lo));
        }
        let mut computed = definition.producer
            .map_or_else(Values::default, |(inst, result)| self.produce(inst, result, depth + 1, projection, scope));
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
                let mut bounded = enumerate(fact, &mut self.budget);
                if bounded.exhaustive {
                    bounded.merge_status(&computed);
                    return Rc::new(bounded);
                }
                computed.truncated |= bounded.truncated;
            }
            if let Some(fact) = fact {
                computed.values.retain(|&v| fact.contains(v));
            }
            return Rc::new(computed);
        }
        if let Some(fact) = fact {
            let bounded = enumerate(fact, &mut self.budget);
            if bounded.exhaustive || computed.values.is_empty() {
                return Rc::new(bounded);
            }
            computed.merge_status(&bounded);
            computed.values.retain(|&v| fact.contains(v));
        }
        Rc::new(computed)
    }

    fn produce(&mut self, inst: &Inst, result: usize, depth: usize, projection: Projection, scope: Scope<'_, 'f>) -> Values {
        match inst.op {
            Op::ReadMem(access) if access.width.bits() <= 64 => {
                let addresses = self.eval(&inst.args[0], depth, Projection::LoadAddress, scope);
                let mut out = Values {
                    exhaustive: true,
                    depends_on_memory: true,
                    ..Values::default()
                };
                out.merge_status(&addresses);
                let mut loaded = HashSet::new();
                for &addr in &addresses.values {
                    if !self.spend() {
                        out.exhaustive = false;
                        out.truncated = true;
                        break;
                    }
                    if self.table_extent.is_some_and(|(load, _, end)| load == inst.results[0].id
                        && addr.checked_add(u64::from(access.width.bits() / 8)).is_none_or(|past| past > end))
                    {
                        out.exhaustive = false;
                        out.missing_memory = true;
                        continue;
                    }
                    if let Some(bits) = self.image.read(addr, access) {
                        let value = bits.low_u64();
                        if loaded.insert(value) { out.values.push(value); }
                    } else {
                        out.exhaustive = false;
                        out.missing_memory = true;
                    }
                }
                out
            }
            Op::Select => self.select(&inst.args, depth, projection, scope),
            Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
            | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) => {
                let mut inputs = [None, None, None];
                let mut out = Values { exhaustive: true, ..Values::default() };
                for (slot, arg) in inputs.iter_mut().zip(&inst.args) {
                    let candidates = self.eval(arg, depth, projection, scope);
                    out.merge_status(&candidates);
                    *slot = Some(candidates);
                }
                let inputs = &inputs[..inst.args.len()];
                if inputs.iter().all(|arg| arg.as_ref().is_some_and(|v| !v.values.is_empty())) {
                    let mut tuple = [AbsVal::top(Width::B1); 3];
                    let mut values = HashSet::new();
                    self.product(inputs, &mut tuple, inst, result, &mut out, &mut values);
                }
                out
            }
            Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..)
            | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_)
            | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => Values::default(),
        }
    }

    fn select(&mut self, args: &[Operand], depth: usize, projection: Projection, scope: Scope<'_, 'f>) -> Values {
        let condition = self.eval(&args[0], depth, Projection::Target, scope);
        let mut out = Values { exhaustive: true, ..Values::default() };
        out.merge_status(&condition);
        let mut values = HashSet::new();
        for bit in condition.cases(true) {
            let arm = self.eval(&args[if bit == 0 { 2 } else { 1 }], depth, projection, scope);
            out.merge_status(&arm);
            for &value in &arm.values {
                if !self.spend() || (values.len() == MAX_CELLS && !values.contains(&value)) {
                    out.truncated = true;
                    out.exhaustive = false;
                    break;
                }
                if values.insert(value) { out.values.push(value); }
            }
        }
        out
    }

    fn product(
        &mut self,
        inputs: &[Option<Rc<Values>>],
        tuple: &mut [AbsVal; 3],
        inst: &Inst,
        result: usize,
        out: &mut Values,
        values: &mut HashSet<u64>,
    ) {
        if !self.spend() {
            out.exhaustive = false;
            out.truncated = true;
            return;
        }
        let index = inst.args.len() - inputs.len();
        if let Some((slot, rest)) = inputs.split_first() {
            let width = self.defs.width(&inst.args[index]);
            let Some(slot) = slot else { return };
            for &v in &slot.values {
                tuple[index] = AbsVal::constant(width, v);
                self.product(rest, tuple, inst, result, out, values);
                if out.truncated && (self.budget == 0 || values.len() == MAX_CELLS) { break; }
            }
        } else {
            transfer_into(&inst.op, &tuple[..index], &inst.results, &mut self.results);
            if let Some((lo, hi)) = self.results[result].unsigned() && lo == hi {
                if values.len() == MAX_CELLS && !values.contains(&lo) {
                    out.exhaustive = false;
                    out.truncated = true;
                    return;
                }
                if values.insert(lo) { out.values.push(lo); }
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

fn enumerate(value: AbsVal, budget: &mut usize) -> Values {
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
        if values.len() == MAX_CELLS || *budget == 0 {
            return Values { values, truncated: true, ..Values::default() };
        }
        *budget -= 1;
        values.push(next);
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

    fn complete(found: TargetSet, pairs: &[(u32, u64)]) {
        assert_eq!(found.targets, addresses(pairs));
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
        assert_eq!(found.targets, addresses(&[(0, 100), (3, 300)]));
        assert!(!found.exhaustive && found.missing_memory && !found.truncated);
    }

    #[test]
    fn incomplete_load_address_predicate_keeps_both_slots_and_status() {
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
            let found = query(&text, &[(4096, &first), (other, &second)]);
            assert_eq!(found.targets, addresses(&[(0, 100), (0, 200)]));
            assert!(!found.exhaustive && found.missing_memory && !found.truncated);
        }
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
            assert_eq!(found.targets, addresses(&[(1, 100), (2, 200)]));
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
        assert!(addresses(&[(0, 8194), (1, 8194)]).is_subset(&found.targets));
        assert_eq!(found.targets.len(), MAX_CELLS);
        assert!(!found.exhaustive && found.missing_memory && found.truncated);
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
            assert_eq!(found.targets, addresses(&[(2, 200)]));
            assert!(!found.exhaustive);
            assert_eq!(found.missing_memory, missing);
            assert_eq!(found.truncated, truncated);
        }
    }

    #[test]
    fn pair_and_context_caps_are_global() {
        for (bits, expected) in [(3, MAX_CELLS), (4, 0)] {
            let text = format!("fn @f(%c: bv{bits}, %p: bv11) -> () {{
            entry:
                %ctx: bv32 = zext[bv32] %c
                %pc: bv32 = zext[bv32] %p
                indirect_jump %ctx, %pc
            }}");
            let found = query(&text, &[]);
            assert_eq!(found.targets.len(), expected);
            assert!(!found.exhaustive && found.truncated && !found.missing_memory);
        }
    }
}
