//! Exact bitvector address decompositions and simple SSA loop recurrences.
use crate::value::ValueAnalysis;
use arch_common::{Abi, PointerDisplacement};
use ir_core::{MemoryContract, ast::*, memory::RegisterEffect, provenance::Site, verify::verify};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum IndexKind {
    /// The index is the indicated SSA value.
    Value,
    /// The index is a zero-based iteration ordinal; the SSA value is the pointer phi
    /// that witnesses the recurrence, not the ordinal itself.
    Iteration,
}

/// Exact arithmetic for an observed indexed effective address.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum AddressArithmetic {
    /// `base + offset + stride * index` modulo the address width.
    #[default]
    Native,
    /// `sext_word(low_word(base) + offset + stride * index) + outer_offset`,
    /// where the inner sum wraps at `word`, and the outer sum at the address
    /// width. No claim is made about the original high bits of `base`.
    SignExtended { word: Width, outer_offset: i64 },
}

impl AddressArithmetic {
    /// The single logical displacement from the base this form adds to it, if
    /// neither the inner nor the outer part can cross the word's sign boundary
    /// on its own account.
    pub fn object_offset(self, offset: i64) -> Option<i64> {
        match self {
            Self::Native => Some(offset),
            Self::SignExtended { word, outer_offset } => {
                if signed(word, outer_offset as u64) != outer_offset {
                    return None;
                }
                let sum = offset.checked_add(outer_offset)?;
                (signed(word, sum as u64) == sum).then_some(sum)
            }
        }
    }

    pub(crate) fn canonical_base(self, base: u64, pointer_width: Width) -> u64 {
        match self {
            Self::Native => base,
            Self::SignExtended { word, .. } => signed(word, base) as u64 & mask(pointer_width),
        }
    }
}

/// An ordering proved for the SSA index at this memory site, not a length.
/// Other (simultaneously valid) inequalities remain available on `ValueAnalysis`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SymbolicBound {
    pub relation: crate::value::Relation,
    pub rhs: ValueId,
}

impl std::fmt::Display for SymbolicBound {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use crate::value::Relation::*;
        let op = match self.relation {
            Ult => "<u", Ule => "<=u", Slt => "<s", Sle => "<=s", Eq => "=", Ne => "!=",
        };
        write!(out, "index {op} %{}", self.rhs.0)
    }
}

/// Indexed memory address evidence with its explicit arithmetic form.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IndexedAccess {
    pub site: Site,
    pub base: Operand,
    /// Offset added inside the selected arithmetic form's modular sum.
    pub offset: i64,
    pub arithmetic: AddressArithmetic,
    pub stride: i64,
    pub index: ValueId,
    pub index_kind: IndexKind,
    /// Inclusive unsigned bounds on a value index, not a length or trip-count claim.
    pub count_bound: Option<(u64, u64)>,
    pub symbolic_bound: Option<SymbolicBound>,
}

pub(crate) struct IndexedObservation {
    pub access: IndexedAccess,
    /// Exact base bits at the access site, before canonical address encoding.
    pub constant_base: Option<u64>,
    /// Result whose additive preimage uses the scaled index, not an object pointer.
    pub projection_barrier: Option<ValueId>,
}

/// The value an argument register holds at a call, when it is exactly
/// `base + offset + stride * index` in the stated arithmetic: one element
/// address of a strided sequence, not an access or an array extent.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IndexedArgument {
    pub register: RegId,
    pub base: Operand,
    /// Exact base bits at the call, before canonical address encoding.
    pub constant_base: Option<u64>,
    /// Offset added inside the selected arithmetic form's modular sum.
    pub offset: i64,
    pub arithmetic: AddressArithmetic,
    pub stride: i64,
    /// Inclusive unsigned bounds on a value index, not a length claim.
    pub count_bound: Option<(u64, u64)>,
}

/// A header parameter equal to `initial + offset + step * k` modulo its width,
/// where `k` counts backedges taken since entering the loop. The step is nonzero.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Induction {
    pub header: BlockId,
    pub variable: ValueId,
    pub initial: Operand,
    pub offset: i64,
    pub step: i64,
}

#[derive(Clone, Copy)]
struct TermValue {
    id: ValueId,
    coeff: u64,
}

// A two-term affine normal form over a single width. Unsupported operations are opaque
// SSA atoms: e.g. an extension is not distributed over narrow, wrapping arithmetic.
#[derive(Clone, Copy)]
struct Affine {
    width: Width,
    terms: [Option<TermValue>; 2],
    constant: u64,
    // Retain a literal encountered at an additive split as a possible constant base.
    // Later literal additions stay as field offsets rather than re-keying the base.
    anchor: Option<u64>,
    // Literal split where an index contribution first acquires its constant base,
    // provided the ordinary pointer-projection chain still reaches that split.
    projection_barrier: Option<ValueId>,
    literal: bool,
}

use crate::memory::{mask, signed};

impl Affine {
    fn literal(bits: &Bits) -> Option<Self> {
        (bits.width().bits() <= 64).then(|| Self {
            width: bits.width(),
            terms: [None, None],
            constant: bits.low_u64(),
            anchor: None,
            projection_barrier: None,
            literal: true,
        })
    }

    fn atom(width: Width, id: ValueId) -> Self {
        Self {
            width,
            terms: [Some(TermValue { id, coeff: 1 }), None],
            constant: 0,
            anchor: None,
            projection_barrier: None,
            literal: false,
        }
    }

    fn as_constant(self) -> Option<u64> {
        self.terms[0].is_none().then_some(self.constant)
    }

    fn scale(mut self, factor: u64) -> Self {
        let mask = mask(self.width);
        let scale = |x: u64| x.wrapping_mul(factor) & mask;
        self.constant = scale(self.constant);
        self.anchor = self.anchor.map(scale);
        self.projection_barrier = None;
        self.literal = false;
        for term in &mut self.terms {
            *term = term.and_then(|mut t| {
                t.coeff = scale(t.coeff);
                (t.coeff != 0).then_some(t)
            });
        }
        if self.terms[0].is_none() {
            self.terms.swap(0, 1);
        }
        self
    }

    fn add(mut self, mut other: Self, projection_barrier: Option<ValueId>) -> Option<Self> {
        let mask = mask(self.width);
        let anchor = match (self.as_constant(), other.as_constant()) {
            (Some(_), Some(_)) => None,
            (Some(c), None) => other.anchor.or(Some(c)),
            (None, Some(c)) => self.anchor.or(Some(c)),
            (None, None) => self.anchor.or(other.anchor),
        };
        self.constant = self.constant.wrapping_add(other.constant) & mask;
        // An additive identity is not a separate table origin. Prefer the
        // first positive displacement from zero, in this arithmetic width.
        self.anchor = match anchor {
            Some(0) if signed(self.width, self.constant) > 0 => Some(self.constant),
            anchor => anchor,
        };
        self.projection_barrier = projection_barrier;
        self.literal = false;
        // Cancel/combine common terms before claiming space for new ones.
        for left in &mut self.terms {
            if let Some(l) = left
                && let Some(right) = other
                    .terms
                    .iter_mut()
                    .find(|r| r.is_some_and(|r| r.id == l.id))
            {
                l.coeff = l.coeff.wrapping_add(right.take()?.coeff) & mask;
                if l.coeff == 0 {
                    *left = None;
                }
            }
        }
        if self.terms[0].is_none() {
            self.terms.swap(0, 1);
        }
        for term in other.terms.into_iter().flatten() {
            *self.terms.iter_mut().find(|t| t.is_none())? = Some(term);
        }
        Some(self)
    }
}

struct Incoming<'a> {
    source: usize,
    edge: &'a Edge,
    next: Option<usize>,
}

struct Predecessors<'a> {
    first: Vec<Option<usize>>,
    incoming: Vec<Incoming<'a>>,
}

impl<'a> Predecessors<'a> {
    fn new(f: &'a Function) -> Self {
        if f.blocks.iter().all(|block| block.params.is_empty()) {
            return Self {
                first: Vec::new(),
                incoming: Vec::new(),
            };
        }
        let mut preds = Self {
            first: vec![None; f.blocks.len()],
            incoming: Vec::new(),
        };
        for (source, block) in f.blocks.iter().enumerate() {
            for edge in block.term.edges().filter(|edge| !edge.args.is_empty()) {
                let next = preds.first[edge.block.0 as usize].replace(preds.incoming.len());
                preds.incoming.push(Incoming { source, edge, next });
            }
        }
        preds
    }

    fn incoming(&self, block: usize) -> impl Iterator<Item = &Incoming<'a>> {
        std::iter::successors(self.first[block], |&edge| self.incoming[edge].next)
            .map(|edge| &self.incoming[edge])
    }
}

struct Definition<'a> {
    block: Option<usize>,
    affine: Affine,
    inst: Option<(usize, &'a Inst)>,
}

#[derive(Default)]
struct Values<'a>(HashMap<ValueId, Definition<'a>>);

impl Values<'_> {
    fn affine(&self, operand: &Operand) -> Option<Affine> {
        match operand {
            Operand::Imm(bits) => Affine::literal(bits),
            Operand::Value(id) => self.0.get(id).map(|d| d.affine),
        }
    }

    /// The SSA value an exact identity alias (`1 * root`, no constant, same
    /// width) copies. A scaled operand is retained as its own atom for site
    /// bounds; its root lets later sums combine both spellings of one index.
    fn root(&self, mut id: ValueId) -> ValueId {
        for _ in 0..64 {
            let Some(def) = self.0.get(&id) else { break };
            match def.affine.terms {
                [Some(TermValue { id: next, coeff: 1 }), None]
                    if def.affine.constant == 0 && next != id =>
                {
                    id = next;
                }
                _ => break,
            }
        }
        id
    }

    /// Spell each right term like an aliased left term, so `4 * %copy + %x`
    /// with `%copy = %x + 0` becomes `5 * %copy`. Prefer the retained scaled
    /// operand over its root so site-local bounds stay on the actual index.
    fn unify(&self, left: &mut Affine, right: &mut Affine) {
        for r in right.terms.iter_mut().flatten() {
            if left.terms.iter().flatten().any(|l| l.id == r.id) {
                continue;
            }
            let root = self.root(r.id);
            if let Some(l) = left.terms.iter_mut().flatten().find(|l| self.root(l.id) == root) {
                if l.id == root {
                    l.id = r.id;
                } else {
                    r.id = l.id;
                }
            }
        }
    }

    fn definition(&self, operand: &Operand) -> Option<&Definition<'_>> {
        let Operand::Value(id) = operand else {
            return None;
        };
        self.0.get(id)
    }

    /// Peel an exact low-bit projection only when scalar facts say it discards
    /// nothing. Keep this local to recurrence recognition: the address expression
    /// of an ordinary scaled access should retain its actual SSA index.
    fn redundant_projection(&self, ranges: &ValueAnalysis, affine: Affine) -> Option<Affine> {
        let [Some(TermValue { id, coeff: 1 }), None] = affine.terms else {
            return None;
        };
        if affine.constant != 0 {
            return None;
        }
        let def = self.0.get(&id)?;
        let (_, inst) = def.inst?;
        let constant = |arg: &Operand| self.affine(arg)?.as_constant();
        let (source, kept) = match inst.op {
            Op::Binary(Binary::And) => {
                let [lhs, rhs] = inst.args.as_slice() else { return None };
                if let Some(kept) = constant(rhs) {
                    (lhs, kept)
                } else {
                    (rhs, constant(lhs)?)
                }
            }
            Op::Binary(Binary::LShr) => {
                let [shifted, count] = inst.args.as_slice() else { return None };
                let count = constant(count)?;
                let (_, left) = self.definition(shifted)?.inst?;
                let [source, other_count] = left.args.as_slice() else { return None };
                if left.op != Op::Binary(Binary::Shl)
                    || constant(other_count)? != count
                    || count >= u64::from(affine.width.bits())
                {
                    return None;
                }
                (source, mask(affine.width) >> count)
            }
            Op::ZExt(_) => {
                let narrow = self.definition(&inst.args[0])?;
                let (_, low) = narrow.inst?;
                if !matches!(low.op, Op::Trunc(_) | Op::Extract { lo: 0, .. }) {
                    return None;
                }
                (&low.args[0], mask(narrow.affine.width))
            }
            Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
            | Op::Extract { .. } | Op::Concat | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. }
            | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_)
            | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) | Op::Barrier(_)
            | Op::DeviceRead(..) | Op::DeviceWrite(..) => return None,
        };
        let source_affine = self.affine(source)?;
        let (zero, _) = ranges
            .operand(BlockId(def.block? as u32), source)?
            .known_bits()?;
        let discarded = mask(affine.width) & !kept;
        (source_affine.width == affine.width && discarded & !zero == 0).then_some(source_affine)
    }

    fn invariant(&self, ranges: &ValueAnalysis, header: usize, operand: &Operand) -> bool {
        match operand {
            Operand::Imm(_) => true,
            Operand::Value(id) => self.0.get(id).is_some_and(|d| {
                d.block
                    .is_none_or(|b| b != header && ranges.dominates(b, header))
            }),
        }
    }

    fn param(
        &self,
        preds: &Predecessors<'_>,
        ranges: &ValueAnalysis,
        block: usize,
        index: usize,
        binding: Binding,
    ) -> Option<Affine> {
        let this = Operand::Value(binding.id);
        let mut args = preds
            .incoming(block)
            .map(|p| &p.edge.args[index])
            .filter(|a| **a != this);
        let arg = args.next()?;
        // An identical dominating value may be forwarded on some edges and carried
        // unchanged on others. Do not look through general phis or cyclic aliases.
        if self.invariant(ranges, block, arg) && args.all(|a| a == arg) {
            let mut forwarded = self.affine(arg)?;
            forwarded.literal = false;
            Some(forwarded)
        } else {
            None
        }
    }

    fn inst(&self, inst: &Inst, result: usize) -> Option<Affine> {
        if result != 0 {
            return None;
        }
        let pair = || Some((self.affine(&inst.args[0])?, self.affine(&inst.args[1])?));
        let scale = |a: Affine, operand: &Operand, factor| {
            // An explicitly scaled sum is one index: its bias belongs to the
            // selector, not to the address base. Also retain a forwarded
            // identity's actual SSA operand for site-local branch bounds.
            let single = matches!(a.terms, [Some(TermValue { coeff: 1, .. }), None]);
            let biased = a.constant != 0 && a.terms[0].is_some();
            let a = if factor != 1 && (single || biased || a.terms[1].is_some()) {
                let Operand::Value(id) = operand else {
                    return None;
                };
                Affine::atom(a.width, *id)
            } else {
                a
            };
            Some(a.scale(factor))
        };
        let sum = |sub: bool| {
            let (mut lhs, rhs) = pair()?;
            // Match the exact literal preimages that extraction can emit. A
            // scale or a sum of two non-literals cuts that projection chain.
            let source = match (lhs.literal, rhs.literal) {
                (false, true) => Some((lhs, rhs.constant)),
                (true, false) if !sub => Some((rhs, lhs.constant)),
                (true, false) | (true, true) | (false, false) => None,
            };
            let barrier = source.and_then(|(a, displacement)| {
                a.projection_barrier.or_else(|| {
                    // A zero addition is an identity, not a pointer boundary.
                    (displacement != 0 && a.anchor.is_none_or(|anchor| anchor == 0))
                        .then_some(inst.results[0].id)
                })
            });
            let mut rhs = if sub { rhs.scale(u64::MAX) } else { rhs };
            self.unify(&mut lhs, &mut rhs);
            lhs.add(rhs, barrier)
        };
        match &inst.op {
            Op::Const(bits) => Affine::literal(bits),
            Op::Unary(Unary::Neg) => Some(self.affine(&inst.args[0])?.scale(u64::MAX)),
            Op::Binary(Binary::Add) => sum(false),
            Op::Binary(Binary::Sub) => sum(true),
            // Flag-setting add/sub has the same modular first result when
            // the incoming carry/borrow is exactly zero.
            Op::Adc | Op::Sbb if self.affine(&inst.args[2])?.as_constant()? == 0 => {
                sum(inst.op == Op::Sbb)
            }
            Op::Binary(Binary::Mul) => {
                let (lhs, rhs) = pair()?;
                if let Some(factor) = rhs.as_constant() {
                    scale(lhs, &inst.args[0], factor)
                } else {
                    scale(rhs, &inst.args[1], lhs.as_constant()?)
                }
            }
            Op::Binary(Binary::Shl) => {
                let (lhs, rhs) = pair()?;
                // L1 shifts yield zero at counts >= the width, not a masked count.
                let count = rhs.as_constant()?;
                let factor = if count < u64::from(lhs.width.bits()) {
                    1 << count
                } else {
                    0
                };
                scale(lhs, &inst.args[0], factor)
            }
            Op::Unary(Unary::Not | Unary::Clz | Unary::Ctz | Unary::Popcnt)
            | Op::Binary(
                Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem | Binary::And
                | Binary::Or | Binary::Xor | Binary::LShr | Binary::AShr | Binary::Rol
                | Binary::Ror | Binary::Eq | Binary::Ne | Binary::ULt | Binary::ULe
                | Binary::SLt | Binary::SLe,
            )
            | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. } | Op::Concat
            | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect
            | Op::Fp(_) | Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_)
            | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..)
            | Op::DeviceWrite(..) => None,
        }
    }
}

#[derive(PartialEq, Eq)]
struct Initial {
    base: Operand,
    offset: u64,
}

struct Recurrence {
    header: usize,
    width: Width,
    initial: Initial,
    step: u64,
    nonwrapping_ordinal: bool,
}

impl Recurrence {
    fn recognize(
        preds: &Predecessors<'_>,
        ranges: &ValueAnalysis,
        values: &Values<'_>,
        header: usize,
        index: usize,
        param: Binding,
    ) -> Option<Self> {
        let (mut initial, mut step) = (None, None);
        let mut no_wrap = true;
        for pred in preds.incoming(header) {
            let arg = &pred.edge.args[index];
            let mut affine = values.affine(arg)?;
            if ranges.dominates(header, pred.source) {
                while let Some(unprojected) = values.redundant_projection(ranges, affine) {
                    affine = unprojected;
                }
                let [Some(term), None] = affine.terms else {
                    return None;
                };
                let delta = affine.constant;
                if term.id != param.id || term.coeff != 1 || step.is_some_and(|s| s != delta) {
                    return None;
                }
                step = Some(delta);
                if delta == 1 && no_wrap {
                    // Modulo `i + 1` is not an ordinal increment if this edge
                    // can execute after the largest representable value.
                    no_wrap = ranges
                        .operand(BlockId(pred.source as u32), &Operand::Value(param.id))
                        .and_then(|v| v.unsigned())
                        .is_some_and(|(_, hi)| hi < mask(param.width));
                }
            } else {
                let init = if let Some(word) = affine.as_constant() {
                    Initial {
                        base: Operand::Imm(Bits::from_u64(param.width, word)),
                        offset: 0,
                    }
                } else if let [Some(TermValue { id, coeff: 1 }), None] = affine.terms {
                    Initial {
                        base: Operand::Value(id),
                        offset: affine.constant,
                    }
                } else {
                    Initial {
                        base: arg.clone(),
                        offset: 0,
                    }
                };
                // Every entry must supply the same expression in terms of values
                // already available at the header (or a folded literal).
                if !values.invariant(ranges, header, &init.base)
                    || initial.as_ref().is_some_and(|other| other != &init)
                {
                    return None;
                }
                initial = Some(init);
            }
        }
        let (initial, step) = (initial?, step?);
        let nonwrapping_ordinal = step == 1
            && no_wrap
            && initial.offset == 0
            && matches!(&initial.base, Operand::Imm(bits) if bits.low_u64() == 0);
        Some(Self {
            header,
            width: param.width,
            initial,
            step,
            nonwrapping_ordinal,
        })
    }
}

/// Decides whether the call ending a block is proved to return with this
/// register unchanged. Without one, no call preserves any register.
pub(crate) type PreservedCall<'a> = &'a dyn Fn(&Term, RegId) -> bool;

// Blocks one backward register search may visit before failing closed.
const REGISTER_TRACE_BLOCKS: usize = 64;

#[derive(Clone)]
enum Visit {
    Open,
    Done(Option<Operand>),
}

struct Trace {
    visits: HashMap<usize, Visit>,
    // Instruction ranges `[from, to)` executed between the write and the read.
    scanned: Vec<(usize, usize, usize)>,
}

/// Exact forwarding of a `read_reg` to the operand last written to that
/// register on every path: across ordinary edges, and across calls only where
/// `preserved` proves the callee returns with the register unchanged.
struct Registers<'r> {
    function: &'r Function,
    predecessors: Vec<Vec<usize>>,
    preserved: Option<PreservedCall<'r>>,
    /// Per block, ascending positions of each register's reads and writes, so a
    /// lookup never rescans a block prefix.
    accesses: Vec<HashMap<RegId, Vec<usize>>>,
    /// Per block, ascending positions of opaque register effects.
    clobbers: Vec<Vec<usize>>,
}

impl<'r> Registers<'r> {
    fn new(f: &'r Function, preserved: Option<PreservedCall<'r>>) -> Self {
        let mut predecessors = vec![Vec::new(); f.blocks.len()];
        let mut accesses = vec![HashMap::<RegId, Vec<usize>>::new(); f.blocks.len()];
        let mut clobbers = vec![Vec::new(); f.blocks.len()];
        for (source, block) in f.blocks.iter().enumerate() {
            for edge in block.term.edges() {
                let preds: &mut Vec<usize> = &mut predecessors[edge.block.0 as usize];
                if preds.last() != Some(&source) {
                    preds.push(source);
                }
            }
            for (position, inst) in block.insts.iter().enumerate() {
                if let Op::WriteReg(reg, _) | Op::ReadReg(reg, _) = inst.op {
                    accesses[source].entry(reg).or_default().push(position);
                } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                    clobbers[source].push(position);
                }
            }
        }
        Self { function: f, predecessors, preserved, accesses, clobbers }
    }

    /// The last access to `reg` in `block[..end]`: a write's operand or an
    /// earlier read's result. `Err` if an access of another width or an opaque
    /// register effect intervenes.
    fn last_in_block(&self, block: usize, end: usize, reg: RegId, width: Width) -> Result<Option<(usize, Operand)>, ()> {
        let last = |positions: &[usize]| positions[..positions.partition_point(|&p| p < end)].last().copied();
        let access = self.accesses[block].get(&reg).and_then(|positions| last(positions));
        if last(&self.clobbers[block]).is_some_and(|clobber| access.is_none_or(|access| clobber > access)) {
            return Err(());
        }
        let Some(position) = access else { return Ok(None) };
        let inst = &self.function.blocks[block].insts[position];
        let (Op::WriteReg(_, w) | Op::ReadReg(_, w)) = inst.op else { return Err(()) };
        if w != width {
            return Err(());
        }
        let source = if matches!(inst.op, Op::WriteReg(..)) {
            inst.args[0].clone()
        } else {
            Operand::Value(inst.results[0].id)
        };
        Ok(Some((position, source)))
    }

    fn before(&self, trace: &mut Trace, block: usize, end: usize, reg: RegId, width: Width) -> Option<Operand> {
        if let Some((position, source)) = self.last_in_block(block, end, reg, width).ok()? {
            trace.scanned.push((block, position + 1, end));
            return Some(source);
        }
        trace.scanned.push((block, 0, end));
        // The entry value is not an SSA definition; an orphan block has no paths.
        if block == 0 || self.predecessors[block].is_empty() {
            return None;
        }
        let mut found: Option<Operand> = None;
        for &pred in &self.predecessors[block] {
            let term = &self.function.blocks[pred].term;
            if matches!(term, Term::Call { .. }) && !self.preserved.is_some_and(|proved| proved(term, reg)) {
                return None;
            }
            let source = match trace.visits.get(&pred) {
                // A cycle can re-execute the write or its operand's definition.
                Some(Visit::Open) => return None,
                Some(Visit::Done(source)) => source.clone()?,
                None => {
                    if trace.visits.len() >= REGISTER_TRACE_BLOCKS {
                        return None;
                    }
                    trace.visits.insert(pred, Visit::Open);
                    let end = self.function.blocks[pred].insts.len();
                    let source = self.before(trace, pred, end, reg, width);
                    trace.visits.insert(pred, Visit::Done(source.clone()));
                    source?
                }
            };
            if found.as_ref().is_some_and(|other| *other != source) {
                return None;
            }
            found = Some(source);
        }
        found
    }

    /// The affine form of the read at `(block, position)`, if one dominating
    /// SSA instance (or literal) reaches it on every path. Its definition must
    /// not execute again between the write and the read.
    fn affine(
        &self,
        values: &Values<'_>,
        ranges: &ValueAnalysis,
        (block, position): (usize, usize),
        reg: RegId,
        width: Width,
    ) -> Option<Affine> {
        let mut trace = Trace { visits: HashMap::from([(block, Visit::Open)]), scanned: Vec::new() };
        let mut affine = match self.before(&mut trace, block, position, reg, width)? {
            Operand::Imm(bits) => Affine::literal(&bits)?,
            Operand::Value(id) => {
                let def = values.0.get(&id)?;
                if let Some(home) = def.block {
                    // A block parameter is bound on entry, before any instruction.
                    let redefined = |&(b, from, to): &(usize, usize, usize)| {
                        b == home && def.inst.map_or(from == 0, |(at, _)| from <= at && at < to)
                    };
                    if !ranges.dominates(home, block) || trace.scanned.iter().any(redefined) {
                        return None;
                    }
                }
                def.affine
            }
        };
        affine.literal = false;
        Some(affine)
    }
}

struct Recovery<'a> {
    function: &'a Function,
    values: Values<'a>,
    ranges: &'a ValueAnalysis,
    recurrences: HashMap<ValueId, Recurrence>,
    sign_extensions: HashMap<ValueId, Affine>,
    narrow_bases: HashMap<ValueId, ValueId>,
    /// Values some memory access uses as its address at a constant
    /// displacement: evidence that the value is a pointer, not a selector.
    dereferenced: HashSet<ValueId>,
}

impl<'a> Recovery<'a> {
    fn new(
        f: &'a Function,
        ranges: &'a ValueAnalysis,
        abi: Option<&Abi<'_>>,
        preserved: Option<PreservedCall<'_>>,
    ) -> Self {
        let preds = Predecessors::new(f);
        let registers = Registers::new(f, preserved);
        let mut values = Values::default();
        let word_pointer = abi.and_then(|abi| match abi.pointer_displacement {
            PointerDisplacement::SignExtended(word) => Some((word, abi.pointer_width)),
            PointerDisplacement::Native => None,
        });
        let mut sign_extensions = HashMap::new();
        let mut narrow_bases = HashMap::new();
        for &p in &f.params {
            if p.width.bits() <= 64 {
                values.0.insert(
                    p.id,
                    Definition {
                        block: None,
                        affine: Affine::atom(p.width, p.id),
                        inst: None,
                    },
                );
            }
        }
        // The SSA verifier ensures every instruction operand is already defined in
        // reverse postorder. Phi values are opaque, except simple forwarding aliases.
        for &block in ranges.rpo() {
            let body = &f.blocks[block];
            for (index, &p) in body.params.iter().enumerate() {
                if p.width.bits() <= 64 {
                    let affine = values
                        .param(&preds, ranges, block, index, p)
                        .unwrap_or_else(|| Affine::atom(p.width, p.id));
                    values.0.insert(
                        p.id,
                        Definition {
                            block: Some(block),
                            affine,
                            inst: None,
                        },
                    );
                }
            }
            for (position, inst) in body.insts.iter().enumerate() {
                for (result, &r) in inst.results.iter().enumerate() {
                    if r.width.bits() <= 64 {
                        let mut affine = values.inst(inst, result).or_else(|| {
                            let Op::ReadReg(reg, width) = inst.op else { return None };
                            registers.affine(&values, ranges, (block, position), reg, width)
                        });
                        if let Some((word, pointer)) = word_pointer {
                            if inst.op == Op::SExt(pointer) && r.width == pointer
                                && let Some(src) = values.affine(&inst.args[0])
                                && src.width == word
                            {
                                sign_extensions.insert(r.id, src);
                            } else if r.width == word
                                && matches!(inst.op, Op::Trunc(_) | Op::Extract { lo: 0, .. })
                                && let Operand::Value(id) = inst.args[0]
                                && let Some(src) = values.affine(&inst.args[0])
                                && src.width == pointer
                            {
                                // Only an explicit sign extension round trips through
                                // truncation. For other values keep the narrow SSA atom.
                                affine = sign_extensions.get(&id).map(|&src| Affine {
                                    literal: false,
                                    ..src
                                });
                                if affine.is_none() {
                                    narrow_bases.insert(r.id, id);
                                }
                            }
                        }
                        let affine = affine.unwrap_or_else(|| Affine::atom(r.width, r.id));
                        values.0.insert(
                            r.id,
                            Definition {
                                block: Some(block),
                                affine,
                                inst: Some((position, inst)),
                            },
                        );
                    }
                }
            }
        }
        let mut recurrences = HashMap::new();
        for &header in ranges.rpo() {
            let params = &f.blocks[header].params;
            if !params.is_empty()
                && preds
                    .incoming(header)
                    .any(|p| ranges.dominates(header, p.source))
            {
                for (i, &p) in params.iter().enumerate() {
                    if let Some(recurrence) =
                        Recurrence::recognize(&preds, ranges, &values, header, i, p)
                    {
                        recurrences.insert(p.id, recurrence);
                    }
                }
            }
        }
        let mut dereferenced = HashSet::new();
        for (_, _, address) in memory_operands(f) {
            if let Some(Affine { terms: [Some(TermValue { id, coeff: 1 }), None], .. }) = values.affine(address) {
                dereferenced.insert(values.root(id));
            }
        }
        Self {
            function: f,
            values,
            sign_extensions,
            narrow_bases,
            dereferenced,
            ranges,
            recurrences,
        }
    }

    fn carried_base(&self, id: ValueId) -> Option<&Recurrence> {
        self.recurrences.get(&id).filter(|r| r.step == 0)
    }

    fn unit_index(&self, base: ValueId, index: ValueId) -> bool {
        self.recurrences.get(&index).is_some_and(|iv| {
            iv.step != 0
                && (self
                    .values
                    .invariant(self.ranges, iv.header, &Operand::Value(base))
                    || self
                        .carried_base(base)
                        .is_some_and(|r| r.header == iv.header))
        })
    }

    fn numeric_bound(&self, block: BlockId, index: ValueId, width: Width) -> Option<(u64, u64)> {
        self.ranges
            .operand(block, &Operand::Value(index))?
            .unsigned()
            .filter(|&bound| bound != (0, mask(width)))
    }

    fn constant_at(&self, block: BlockId, operand: &Operand) -> Option<u64> {
        let (lo, hi) = self.ranges.operand(block, operand)?.unsigned()?;
        (lo == hi).then_some(lo)
    }

    fn absolute_unit_bound(
        &self,
        block: BlockId,
        index: ValueId,
        width: Width,
        base: u64,
        offset: u64,
    ) -> Option<(u64, u64)> {
        let (lo, hi) = self.numeric_bound(block, index, width)?;
        let start = base.checked_add_signed(signed(width, offset))?;
        let bound = if base == 0 { start } else { base.min(start) };
        // Distinguish a known address plus a bounded scalar from an arbitrary
        // pointer plus a displacement. This also covers zero-extended byte loads
        // without requiring a loop or claiming any number of table elements.
        (lo < hi && hi < bound && start.checked_add(hi)? <= mask(width)).then_some((lo, hi))
    }

    /// A word loaded from a fixed cell plus a bounded nonnegative selector
    /// has an exact byte-stride decomposition even when the cell value is
    /// not constant. This does not establish an array extent or exclude wrap.
    fn loaded_unit_bound(&self, block: BlockId, base: ValueId, index: ValueId, width: Width) -> Option<(u64, u64)> {
        let range = self.numeric_bound(block, index, width)?;
        if range.0 == range.1 || range.1 > mask(width) >> 1 { return None; }
        let def = self.values.0.get(&self.values.root(base))?;
        let (_, load) = def.inst?;
        if !matches!(load.op, Op::ReadMem(m) if m.width == width) { return None; }
        self.constant_at(BlockId(def.block? as u32), &load.args[0])?;
        Some(range)
    }

    /// A pointer plus a selector confined to the low half of the address
    /// width is an exact byte-stride decomposition. The base must be a value
    /// the function did not compute in a register (its entry value or what a
    /// call left there) or one an access dereferences at a constant
    /// displacement, and must not itself be confined to that half: when both
    /// operands fit, neither is singled out. Not an array extent.
    fn narrow_unit_bound(&self, block: BlockId, base: ValueId, index: ValueId, width: Width) -> Option<(u64, u64)> {
        let narrow = mask(width) >> (width.bits() / 2);
        let (lo, hi) = self.numeric_bound(block, index, width)?;
        if lo == hi || hi > narrow { return None; }
        let (_, reach) = self.ranges.operand(block, &Operand::Value(base))?.unsigned()?;
        if reach <= narrow { return None; }
        let root = self.values.root(base);
        let register = || self.values.0.get(&root).and_then(|def| def.inst)
            .is_some_and(|(_, inst)| matches!(inst.op, Op::ReadReg(_, w) if w == width));
        (self.dereferenced.contains(&root) || register()).then_some((lo, hi))
    }

    fn invariant_limit(&self, header: usize, rhs: ValueId) -> bool {
        let outside_loop = |id| {
            self.values
                .invariant(self.ranges, header, &Operand::Value(id))
        };
        outside_loop(rhs)
            || self.carried_base(rhs).is_some_and(|r| r.header == header)
            || self.values.0.get(&rhs).is_some_and(|def| {
                // A header phi may already have been normalized to its
                // dominating input instead of recognized as a zero-step IV.
                def.block == Some(header)
                    && def.inst.is_none()
                    && def.affine.terms.iter().flatten().all(|t| outside_loop(t.id))
            })
    }

    fn symbolic_bound(
        &self,
        block: BlockId,
        inst: usize,
        index: ValueId,
        inferred_ordinal: bool,
    ) -> Option<SymbolicBound> {
        let mut bounds = self.ranges.upper_bounds(block, index).filter(|&(_, rhs)| {
            self.values.0.get(&rhs).is_some_and(|def| {
                def.block != Some(block.0 as usize)
                    || def.inst.is_none_or(|(position, _)| position < inst)
            })
        });
        let first = bounds.next()?;
        let phi_block = self.values.0.get(&index)
            .filter(|def| def.inst.is_none())
            .and_then(|def| def.block);
        let invariant = phi_block.and_then(|header| {
            let mut limits = std::iter::once(first).chain(bounds)
                .filter(|&(_, rhs)| self.invariant_limit(header, rhs));
            let best = limits.next()?;
            let header_param = |rhs| self.values.0.get(&rhs).is_some_and(|def| {
                def.block == Some(header) && def.inst.is_none()
            });
            if header_param(best.1) {
                return Some(best);
            }
            // Preserve the loop-carried operand used by the guard when it
            // and its dominating input both have the same ordering evidence.
            limits.take_while(|&(relation, _)| relation == best.0)
                .find(|&(_, rhs)| header_param(rhs))
                .or(Some(best))
        });
        // For a strength-reduced pointer we want evidence of a loop limit,
        // not an incidental arithmetic ordering such as `i < i + 1`.
        invariant.or((!inferred_ordinal).then_some(first))
            .map(|(relation, rhs)| SymbolicBound { relation, rhs })
    }

    fn ordinal(&self, iv: &Recurrence, pointer: ValueId) -> Option<ValueId> {
        // Every incoming edge initializes or advances both recurrences together.
        // Prefer a sibling with a bound at the header; the choice must not vary
        // with the access site, since the index also identifies the region.
        let mut candidates = self.function.blocks[iv.header].params.iter().filter_map(|p| {
            (p.id != pointer
                && p.width == iv.width
                && self.recurrences.get(&p.id).is_some_and(|sibling| sibling.nonwrapping_ordinal))
                .then_some(p.id)
        });
        let first = candidates.next()?;
        let header = BlockId(iv.header as u32);
        std::iter::once(first)
            .chain(candidates)
            .find(|&id| {
                self.ranges.upper_bounds(header, id)
                    .any(|(_, rhs)| self.invariant_limit(iv.header, rhs))
            })
            .or(Some(first))
    }

    fn access(&self, address: &Operand, block: BlockId, inst: usize) -> Option<IndexedObservation> {
        let affine = self.values.affine(address)?;
        if let [Some(TermValue { id, coeff: 1 }), None] = affine.terms
            && let Some(&word_affine) = self.sign_extensions.get(&id)
        {
            let arithmetic = AddressArithmetic::SignExtended {
                word: word_affine.width,
                outer_offset: signed(affine.width, affine.constant),
            };
            let mut access = self.decompose(word_affine, block, inst, arithmetic)?;
            arithmetic.object_offset(access.access.offset)?;
            if let Operand::Value(id) = access.access.base
                && let Some(&base) = self.narrow_bases.get(&id)
            {
                let base = Operand::Value(base);
                if self
                    .ranges
                    .operand(block, &base)
                    .is_none_or(|fact| fact.may_be_sign_extended(word_affine.width))
                {
                    access.constant_base = self.constant_at(block, &base);
                    access.access.base = base;
                }
            }
            return Some(access);
        }
        self.decompose(affine, block, inst, AddressArithmetic::Native)
    }

    fn decompose(
        &self,
        affine: Affine,
        block: BlockId,
        inst: usize,
        arithmetic: AddressArithmetic,
    ) -> Option<IndexedObservation> {
        let width = affine.width;
        let mut inferred_ordinal = false;
        let mut unit_bound = None;
        let (mut base, offset, stride, index, index_kind, mut projection_barrier) = match affine.terms {
            [Some(a), Some(b)] => {
                // In a unit sum, require independent base and selector
                // evidence. If either orientation fits equally well, abstain.
                let bounded = |base: TermValue, index: TermValue| {
                    if let Some(address) = self.constant_at(block, &Operand::Value(base.id)) {
                        self.absolute_unit_bound(block, index.id, width, address, affine.constant)
                    } else {
                        self.loaded_unit_bound(block, base.id, index.id, width)
                            .or_else(|| self.narrow_unit_bound(block, base.id, index.id, width))
                    }
                };
                let (bound_a, bound_b) = if a.coeff == 1 && b.coeff == 1 {
                    (bounded(a, b), bounded(b, a))
                } else {
                    (None, None)
                };
                let a_base = a.coeff == 1
                    && (b.coeff != 1 || bound_a.is_some() || self.unit_index(a.id, b.id));
                let b_base = b.coeff == 1
                    && (a.coeff != 1 || bound_b.is_some() || self.unit_index(b.id, a.id));
                let (base, index) = match (a_base, b_base) {
                    (true, false) => (a, b),
                    (false, true) => (b, a),
                    (false, false) | (true, true) => return None,
                };
                unit_bound = if base.id == a.id { bound_a } else { bound_b };
                let (base, offset) = if unit_bound.is_none()
                    && let Some(carried) = self.carried_base(base.id)
                {
                    (
                        carried.initial.base.clone(),
                        affine.constant.wrapping_add(carried.initial.offset),
                    )
                } else {
                    (Operand::Value(base.id), affine.constant)
                };
                (base, offset, index.coeff, index.id, IndexKind::Value, None)
            }
            [Some(term), None] => {
                if term.coeff == 1
                    && let Some(iv) = self.recurrences.get(&term.id).filter(|iv| iv.step != 0)
                {
                    let (index, kind) = self.ordinal(iv, term.id)
                        .map_or((term.id, IndexKind::Iteration), |id| (id, IndexKind::Value));
                    inferred_ordinal = kind == IndexKind::Value;
                    (
                        iv.initial.base.clone(),
                        affine.constant.wrapping_add(iv.initial.offset),
                        iv.step,
                        index,
                        kind,
                        None,
                    )
                } else {
                    let base = affine.anchor?;
                    if term.coeff == 1 {
                        // A negative literal is a subtraction, not an absolute
                        // address witness (notably for container-of projections).
                        if signed(width, base) <= 0 {
                            return None;
                        }
                        unit_bound = Some(self.absolute_unit_bound(
                            block, term.id, width, base, affine.constant.wrapping_sub(base),
                        )?);
                    }
                    (
                        Operand::Imm(Bits::from_u64(width, base)),
                        affine.constant.wrapping_sub(base),
                        term.coeff,
                        term.id,
                        IndexKind::Value,
                        affine.projection_barrier,
                    )
                }
            }
            [None, Some(_)] | [None, None] => return None,
        };
        let mut offset = signed(width, offset);
        let mut constant_base = self.constant_at(block, &base);
        if constant_base == Some(0) && offset > 0 {
            // Fold a known-zero base in the inner sum. In particular do not
            // cross the sign-extension boundary by absorbing its outer offset.
            let constant = offset as u64;
            base = Operand::Imm(Bits::from_u64(width, constant));
            constant_base = Some(constant);
            offset = 0;
            if affine.terms[1].is_some() {
                projection_barrier = affine.projection_barrier;
            }
        }
        let (count_bound, symbolic_bound) = if index_kind == IndexKind::Value {
            let numeric = unit_bound.or_else(|| self.numeric_bound(block, index, width));
            let symbolic = self.symbolic_bound(block, inst, index, inferred_ordinal);
            (numeric, symbolic)
        } else {
            // The SSA witness here is a pointer, not the ordinal.
            (None, None)
        };
        Some(IndexedObservation {
            access: IndexedAccess {
                site: Site::Inst(block, inst),
                base,
                offset,
                arithmetic,
                stride: signed(width, stride),
                index,
                index_kind,
                count_bound,
                symbolic_bound,
            },
            constant_base,
            projection_barrier,
        })
    }

    fn into_inductions(self) -> Vec<Induction> {
        let mut inductions: Vec<_> = self
            .recurrences
            .into_iter()
            .filter(|(_, r)| r.step != 0)
            .map(|(variable, r)| Induction {
                header: BlockId(r.header as u32),
                variable,
                initial: r.initial.base,
                offset: signed(r.width, r.initial.offset),
                step: signed(r.width, r.step),
            })
            .collect();
        inductions.sort_unstable_by_key(|iv| (iv.header, iv.variable));
        inductions
    }

    fn accesses<'b>(
        &self,
        sites: impl Iterator<Item = (BlockId, usize, &'b Operand)>,
    ) -> impl Iterator<Item = IndexedObservation> {
        sites.filter_map(move |(block, index, address)| self.access(address, block, index))
    }

    /// Pointer-width values the ABI argument registers last receive in each
    /// reachable call block, where that value is a strided address. Only a
    /// write in the call block itself is used: it is the register's value at
    /// the transfer whatever path reached the block.
    fn arguments(&self, abi: &Abi<'_>) -> Vec<(BlockId, IndexedArgument)> {
        let mut found = Vec::new();
        for (n, body) in self.function.blocks.iter().enumerate() {
            let block = BlockId(n as u32);
            if !matches!(body.term, Term::Call { .. }) || !self.ranges.reachable(block) {
                continue;
            }
            let mut pending: Vec<RegId> = abi.args.to_vec();
            for inst in body.insts.iter().rev() {
                if pending.is_empty() || MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                    break;
                }
                let Op::WriteReg(register, width) = inst.op else { continue };
                let Some(at) = pending.iter().position(|&reg| reg == register) else { continue };
                pending.swap_remove(at);
                if width != abi.pointer_width {
                    continue;
                }
                if let Some(observation) = self.access(&inst.args[0], block, body.insts.len())
                    && observation.access.stride != 0
                {
                    let IndexedAccess { base, offset, arithmetic, stride, count_bound, .. } = observation.access;
                    found.push((block, IndexedArgument {
                        register, base, constant_base: observation.constant_base, offset, arithmetic, stride, count_bound,
                    }));
                }
            }
        }
        found
    }
}

fn memory_operands(f: &Function) -> impl Iterator<Item = (BlockId, usize, &Operand)> {
    f.blocks.iter().enumerate().flat_map(|(n, block)| {
        block.insts.iter().enumerate().filter_map(move |(i, inst)| {
            if matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_))
                && matches!(inst.args[0], Operand::Value(_))
            {
                Some((BlockId(n as u32), i, &inst.args[0]))
            } else {
                None
            }
        })
    })
}

/// Recover native-width indexed address evidence. `values` must describe the same function.
pub fn recover(f: &Function, values: &ValueAnalysis) -> Result<Vec<IndexedAccess>, String> {
    verify(f)?;
    let mut operands = memory_operands(f).peekable();
    if operands.peek().is_none() {
        return Ok(Vec::new());
    }
    Ok(Recovery::new(f, values, None, None)
        .accesses(operands)
        .map(|observation| observation.access)
        .collect())
}

/// Recover loop inductions even if their values never feed a memory access.
/// `values` must describe the same function.
pub fn inductions(f: &Function, values: &ValueAnalysis) -> Result<Vec<Induction>, String> {
    verify(f)?;
    if f.blocks.iter().all(|block| block.params.is_empty()) {
        return Ok(Vec::new());
    }
    Ok(Recovery::new(f, values, None, None).into_inductions())
}

/// Recover loop inductions on an intermediate structurally verified CFG
/// (including layout-bound `RequireConcrete` observers).
pub(crate) fn inductions_structural(f: &Function, values: &ValueAnalysis) -> Result<Vec<Induction>, String> {
    ir_core::verify::check_structure(f)?;
    if f.blocks.iter().all(|block| block.params.is_empty()) {
        return Ok(Vec::new());
    }
    Ok(Recovery::new(f, values, None, None).into_inductions())
}

/// `preserved` decides which calls a register read may be traced across.
pub(crate) fn recover_verified(
    f: &Function,
    values: &ValueAnalysis,
    abi: &Abi<'_>,
    preserved: Option<PreservedCall<'_>>,
) -> (Vec<Induction>, Vec<IndexedObservation>, Vec<(BlockId, IndexedArgument)>) {
    let mut operands = memory_operands(f).peekable();
    let calls = f.blocks.iter().any(|block| matches!(block.term, Term::Call { .. }));
    if operands.peek().is_none() && !calls && f.blocks.iter().all(|block| block.params.is_empty()) {
        return (Vec::new(), Vec::new(), Vec::new());
    }
    let recovery = Recovery::new(f, values, Some(abi), preserved);
    let accesses = recovery.accesses(operands).collect();
    let arguments = if calls { recovery.arguments(abi) } else { Vec::new() };
    (recovery.into_inductions(), accesses, arguments)
}
