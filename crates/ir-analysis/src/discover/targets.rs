use std::{collections::{BTreeSet, HashMap}, rc::Rc};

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
}

#[derive(Clone, Copy)]
struct Definition<'a> {
    width: Width,
    producer: Option<(&'a Inst, usize)>,
}

pub(super) struct Definitions<'a>(HashMap<ValueId, Definition<'a>>);

impl<'a> Definitions<'a> {
    pub(super) fn new(f: &'a Function) -> Self {
        let mut defs = HashMap::new();
        for p in f.params.iter().chain(f.blocks.iter().flat_map(|b| &b.params)) {
            defs.insert(p.id, Definition { width: p.width, producer: None });
        }
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            for (index, p) in i.results.iter().enumerate() {
                defs.insert(p.id, Definition { width: p.width, producer: Some((i, index)) });
            }
        }
        Self(defs)
    }

    pub(super) fn width(&self, operand: &Operand) -> Width {
        match operand {
            Operand::Imm(bits) => bits.width(),
            Operand::Value(id) => self.0[id].width,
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
        let mut query = Query {
            facts, block, image, defs: self, memo: HashMap::new(), budget: MAX_WORK,
            results: Vec::new(), table_extent,
        };
        let context = query.eval(context, 0, Projection::Target);
        if context.values.is_empty() || context.values.len() > MAX_CONTEXTS {
            return TargetSet {
                missing_memory: context.missing_memory,
                truncated: context.truncated || context.values.len() > MAX_CONTEXTS,
                ..TargetSet::default()
            };
        }
        let target = query.eval(target, 0, Projection::Target);
        let mut out = TargetSet {
            exhaustive: context.exhaustive && target.exhaustive,
            missing_memory: context.missing_memory || target.missing_memory,
            truncated: context.truncated || target.truncated,
            ..TargetSet::default()
        };
        for &ctx in &context.values {
            // The IR verifier checks context width independently of pointer width.
            let context = ContextId(ctx as u32);
            for &pc in &target.values {
                if out.targets.len() == MAX_CELLS {
                    out.exhaustive = false;
                    out.truncated = true;
                    return out;
                }
                out.targets.insert(Address { context, pc });
            }
        }
        out
    }

    fn producer(&self, operand: &Operand) -> Option<&'a Inst> {
        let Operand::Value(id) = operand else { return None };
        let (inst, result) = self.0.get(id)?.producer?;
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

struct Query<'a, 'f, 'i> {
    facts: &'a ValueAnalysis,
    block: BlockId,
    image: &'a ReadOnlyImage<'i>,
    defs: &'a Definitions<'f>,
    memo: HashMap<(ValueId, Projection), Rc<Values>>,
    budget: usize,
    results: Vec<AbsVal>,
    table_extent: Option<(ValueId, u64, u64)>,
}

impl Query<'_, '_, '_> {
    fn eval(&mut self, operand: &Operand, depth: usize, projection: Projection) -> Rc<Values> {
        match operand {
            Operand::Imm(bits) if bits.width().bits() <= 64 => {
                Rc::new(Values::singleton(bits.low_u64()))
            }
            Operand::Imm(_) => Rc::new(Values::default()),
            Operand::Value(id) => {
                if let Some(value) = self.memo.get(&(*id, projection)) {
                    return Rc::clone(value);
                }
                if depth == MAX_DEPTH || self.budget == 0 {
                    return Rc::new(Values::limited());
                }
                self.budget -= 1;
                let values = self.project(operand, *id, depth, projection);
                let values = Rc::new(values);
                self.memo.insert((*id, projection), Rc::clone(&values));
                values
            }
        }
    }

    fn project(&mut self, operand: &Operand, id: ValueId, depth: usize, projection: Projection) -> Values {
        let fact = self.facts.operand(self.block, operand);
        if let Some((lo, hi)) = fact.and_then(AbsVal::unsigned) && lo == hi {
            return Values::singleton(lo);
        }
        let mut computed = self.defs.0[&id].producer
            .map_or_else(Values::default, |(inst, result)| self.produce(inst, result, depth + 1, projection));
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
                let bounded = enumerate(fact, &mut self.budget);
                if bounded.exhaustive {
                    return bounded;
                }
            }
            if let Some(fact) = fact {
                computed.values.retain(|&v| fact.contains(v));
            }
            return computed;
        }
        fact.map_or_else(Values::default, |fact| enumerate(fact, &mut self.budget))
    }

    fn produce(&mut self, inst: &Inst, result: usize, depth: usize, projection: Projection) -> Values {
        match inst.op {
            Op::ReadMem(access) if access.width.bits() <= 64 => {
                let addresses = self.eval(&inst.args[0], depth, Projection::LoadAddress);
                let mut out = Values {
                    exhaustive: true,
                    depends_on_memory: true,
                    ..Values::default()
                };
                out.merge_status(&addresses);
                let mut loaded = BTreeSet::new();
                for &addr in &addresses.values {
                    if self.table_extent.is_some_and(|(load, start, end)| load == inst.results[0].id
                        && (addr < start || addr.checked_add(u64::from(access.width.bits() / 8)).is_none_or(|past| past > end)))
                    {
                        out.exhaustive = false;
                        out.missing_memory = true;
                        continue;
                    }
                    if self.budget == 0 {
                        out.exhaustive = false;
                        out.truncated = true;
                        break;
                    }
                    self.budget -= 1;
                    if let Some(bits) = self.image.read(addr, access) {
                        loaded.insert(bits.low_u64());
                    } else {
                        out.exhaustive = false;
                        out.missing_memory = true;
                    }
                }
                out.values.extend(loaded);
                out
            }
            Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
            | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) => {
                let mut inputs = [None, None, None];
                let mut out = Values { exhaustive: true, ..Values::default() };
                for (slot, arg) in inputs.iter_mut().zip(&inst.args) {
                    let candidates = self.eval(arg, depth, projection);
                    out.merge_status(&candidates);
                    *slot = Some(candidates);
                }
                let inputs = &inputs[..inst.args.len()];
                if inputs.iter().all(|arg| arg.as_ref().is_some_and(|v| !v.values.is_empty())) {
                    let mut tuple = [AbsVal::top(Width::B1); 3];
                    let mut values = BTreeSet::new();
                    self.product(inputs, &mut tuple, inst, result, &mut out, &mut values);
                    out.values.extend(values);
                }
                out
            }
            Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..)
            | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_)
            | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => Values::default(),
        }
    }

    fn product(
        &mut self,
        inputs: &[Option<Rc<Values>>],
        tuple: &mut [AbsVal; 3],
        inst: &Inst,
        result: usize,
        out: &mut Values,
        values: &mut BTreeSet<u64>,
    ) {
        if self.budget == 0 || values.len() == MAX_CELLS {
            out.exhaustive = false;
            out.truncated = true;
            return;
        }
        self.budget -= 1;
        let index = inst.args.len() - inputs.len();
        if let Some((slot, rest)) = inputs.split_first() {
            let width = self.defs.width(&inst.args[index]);
            let Some(slot) = slot else { return };
            for &v in &slot.values {
                tuple[index] = AbsVal::constant(width, v);
                self.product(rest, tuple, inst, result, out, values);
                if self.budget == 0 || values.len() == MAX_CELLS {
                    // A subsequent tuple may not repeat any previous result.
                    out.exhaustive = false;
                    out.truncated = true;
                    break;
                }
            }
        } else {
            transfer_into(&inst.op, &tuple[..index], &inst.results, &mut self.results);
            if let Some((lo, hi)) = self.results[result].unsigned() && lo == hi {
                values.insert(lo);
            } else {
                out.exhaustive = false;
            }
        }
    }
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
