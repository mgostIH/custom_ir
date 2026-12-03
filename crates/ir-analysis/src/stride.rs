//! Exact bitvector address decompositions and simple SSA loop recurrences.
use crate::value::ValueAnalysis;
use arch_common::{Abi, PointerDisplacement};
use ir_core::{ast::*, provenance::Site, verify::verify};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum IndexKind {
    /// The index is the indicated SSA value.
    Value,
    /// The index is a zero-based iteration ordinal; the SSA value is the pointer phi
    /// that witnesses the recurrence, not the ordinal itself.
    Iteration,
}

/// Exact arithmetic for an observed indexed effective address.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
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
    pub(crate) fn object_offset(self, offset: i64) -> Option<i64> {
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
    /// Result whose additive preimage uses the scaled index, not an object pointer.
    pub projection_barrier: Option<ValueId>,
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

fn mask(width: Width) -> u64 {
    u64::MAX >> (64 - width.bits())
}

fn signed(width: Width, bits: u64) -> i64 {
    let shift = 64 - width.bits();
    ((bits << shift) as i64) >> shift
}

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
        self.anchor = anchor;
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

struct Definition {
    block: Option<usize>,
    affine: Affine,
}

#[derive(Default)]
struct Values(HashMap<ValueId, Definition>);

impl Values {
    fn affine(&self, operand: &Operand) -> Option<Affine> {
        match operand {
            Operand::Imm(bits) => Affine::literal(bits),
            Operand::Value(id) => self.0.get(id).map(|d| d.affine),
        }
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

    fn inst(&self, inst: &Inst) -> Option<Affine> {
        let pair = || Some((self.affine(&inst.args[0])?, self.affine(&inst.args[1])?));
        let scale = |a: Affine, operand: &Operand, factor| {
            // An explicitly scaled sum is one index. Also keep the actual SSA
            // operand for a forwarded identity: it can carry a branch bound
            // that is not present on its equivalent, dominating source.
            let identity = a.constant == 0
                && matches!(a.terms, [Some(TermValue { coeff: 1, .. }), None]);
            let a = if factor != 1 && (a.terms[1].is_some() || identity) {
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
            let (lhs, rhs) = pair()?;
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
            let rhs = if sub { rhs.scale(u64::MAX) } else { rhs };
            lhs.add(rhs, barrier)
        };
        match &inst.op {
            Op::Const(bits) => Affine::literal(bits),
            Op::Unary(Unary::Neg) => Some(self.affine(&inst.args[0])?.scale(u64::MAX)),
            Op::Binary(Binary::Add) => sum(false),
            Op::Binary(Binary::Sub) => sum(true),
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
            | Op::ReadInput(..) | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..)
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
}

impl Recurrence {
    fn recognize(
        preds: &Predecessors<'_>,
        ranges: &ValueAnalysis,
        values: &Values,
        header: usize,
        index: usize,
        param: Binding,
    ) -> Option<Self> {
        let (mut initial, mut step) = (None, None);
        for pred in preds.incoming(header) {
            let arg = &pred.edge.args[index];
            let affine = values.affine(arg)?;
            if ranges.dominates(header, pred.source) {
                let [Some(term), None] = affine.terms else {
                    return None;
                };
                let delta = affine.constant;
                if term.id != param.id || term.coeff != 1 || step.is_some_and(|s| s != delta) {
                    return None;
                }
                step = Some(delta);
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
        Some(Self {
            header,
            width: param.width,
            initial: initial?,
            step: step?,
        })
    }
}

struct Recovery<'a> {
    values: Values,
    ranges: &'a ValueAnalysis,
    recurrences: HashMap<ValueId, Recurrence>,
    sign_extensions: HashMap<ValueId, Affine>,
    narrow_bases: HashMap<ValueId, ValueId>,
}

impl<'a> Recovery<'a> {
    fn new(f: &Function, ranges: &'a ValueAnalysis, abi: Option<&Abi<'_>>) -> Self {
        let preds = Predecessors::new(f);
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
                        },
                    );
                }
            }
            for inst in &body.insts {
                for &r in &inst.results {
                    if r.width.bits() <= 64 {
                        let mut affine = values.inst(inst);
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
        Self {
            values,
            sign_extensions,
            narrow_bases,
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

    fn access(&self, address: &Operand, block: BlockId, inst: usize) -> Option<IndexedObservation> {
        let site = Site::Inst(block, inst);
        let affine = self.values.affine(address)?;
        if let [Some(TermValue { id, coeff: 1 }), None] = affine.terms
            && let Some(&word_affine) = self.sign_extensions.get(&id)
        {
            let arithmetic = AddressArithmetic::SignExtended {
                word: word_affine.width,
                outer_offset: signed(affine.width, affine.constant),
            };
            let mut access = self.decompose(word_affine, site, block, arithmetic)?;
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
                    access.access.base = base;
                }
            }
            return Some(access);
        }
        self.decompose(affine, site, block, AddressArithmetic::Native)
    }

    fn decompose(
        &self,
        affine: Affine,
        site: Site,
        block: BlockId,
        arithmetic: AddressArithmetic,
    ) -> Option<IndexedObservation> {
        let width = affine.width;
        let (base, offset, stride, index, projection_barrier) = match affine.terms {
            [Some(a), Some(b)] => {
                let a_base = a.coeff == 1 && (b.coeff != 1 || self.unit_index(a.id, b.id));
                let b_base = b.coeff == 1 && (a.coeff != 1 || self.unit_index(b.id, a.id));
                let (base, index) = match (a_base, b_base) {
                    (true, false) => (a, b),
                    (false, true) => (b, a),
                    (false, false) | (true, true) => return None,
                };
                let (base, offset) = if let Some(carried) = self.carried_base(base.id) {
                    (
                        carried.initial.base.clone(),
                        affine.constant.wrapping_add(carried.initial.offset),
                    )
                } else {
                    (Operand::Value(base.id), affine.constant)
                };
                (base, offset, index.coeff, index.id, None)
            }
            [Some(term), None] => {
                if term.coeff == 1 {
                    let iv = self.recurrences.get(&term.id).filter(|iv| iv.step != 0)?;
                    return Some(IndexedObservation {
                        access: IndexedAccess {
                            site,
                            base: iv.initial.base.clone(),
                            offset: signed(width, affine.constant.wrapping_add(iv.initial.offset)),
                            arithmetic,
                            stride: signed(width, iv.step),
                            index: term.id,
                            index_kind: IndexKind::Iteration,
                            count_bound: None,
                            // The induction variable here is a pointer, not the iteration counter.
                            symbolic_bound: None,
                        },
                        projection_barrier: None,
                    });
                }
                let base = affine.anchor?;
                (
                    Operand::Imm(Bits::from_u64(width, base)),
                    affine.constant.wrapping_sub(base),
                    term.coeff,
                    term.id,
                    affine.projection_barrier,
                )
            }
            [None, Some(_)] | [None, None] => return None,
        };
        let count_bound = self
            .ranges
            .operand(block, &Operand::Value(index))
            .and_then(|v| v.unsigned())
            .filter(|&bound| bound != (0, mask(width)));
        Some(IndexedObservation {
            access: IndexedAccess {
                site,
                base,
                offset: signed(width, offset),
                arithmetic,
                stride: signed(width, stride),
                index,
                index_kind: IndexKind::Value,
                count_bound,
                symbolic_bound: self.ranges.upper_bounds(block, index).next()
                    .map(|(relation, rhs)| SymbolicBound { relation, rhs }),
            },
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
    Ok(Recovery::new(f, values, None)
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
    Ok(Recovery::new(f, values, None).into_inductions())
}

pub(crate) fn recover_verified(
    f: &Function,
    values: &ValueAnalysis,
    abi: &Abi<'_>,
) -> (Vec<Induction>, Vec<IndexedObservation>) {
    let mut operands = memory_operands(f).peekable();
    if operands.peek().is_none() && f.blocks.iter().all(|block| block.params.is_empty()) {
        return (Vec::new(), Vec::new());
    }
    let recovery = Recovery::new(f, values, Some(abi));
    let accesses = recovery.accesses(operands).collect();
    (recovery.into_inductions(), accesses)
}
