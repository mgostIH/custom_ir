//! Finite structural checks. The trusted adapter supplies the byte mapping;
//! these checks neither import solver assertions nor issue machine receipts.
//! All terms in one check must come from the same solver.

use super::{AttemptBudget, Error, Peaks, Solver, Sort, Term, Terms, Work, lemma, memory::expect};
use crate::{
    footprint::ByteRange,
    receipt::{MachineKind, Program},
    word,
};
use arch_common::{MachineTarget, abi::SYSV, registers::x86};
use ir_core::{
    ast::{self, Access, Bits, BlockId, Op, Operand, ValueId, Width},
    provenance::Site,
};
use sat_smt::{BvVal, Model, SolveResult};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Range,
};

// Only preparation failures belong here. Once budget.query starts, its
// observer owns the record, including refusals inside the query boundary.
fn refused(error: &Error) {
    super::telemetry::refused(error, || super::QuerySite {
        kind: super::QueryKind::W6Structure,
        ..super::QuerySite::default()
    });
}

// Interned nodes survive a failed transfer or query. Charge the batch before
// propagating its result, including any overshoot of the attempt limit.
fn charge_nodes(s: &Solver, budget: &mut AttemptBudget, before: usize) -> Result<(), Error> {
    budget
        .charge_batch(Work {
            expression_nodes: s.len().saturating_sub(before) as u64,
            ..Work::default()
        })
        .map_err(Error::from)
        .and_then(|()| lemma::reserve(s, budget, 0))
        .inspect_err(refused)
}

/// None means UNSAT of the negated assertion. SAT provides a model for
/// replay, not an assertion that the machine has been run on that model.
pub fn counterexample(
    s: &mut Solver,
    budget: &mut AttemptBudget,
    assertion: Term,
) -> Result<Option<Model>, Error> {
    lemma::clean(s).inspect_err(refused)?;
    expect(s, assertion, Sort::Bool)?;
    let before = s.len();
    let bad = s.not(assertion);
    charge_nodes(s, budget, before)?;
    super::telemetry::kind(super::QueryKind::W6Structure);
    let result = budget.with_node_batch(s, |s, budget| budget.query(s, &[bad]))?;
    lemma::reserve(s, budget, 0)?;
    match result? {
        SolveResult::Unsat(_) => Ok(None),
        SolveResult::Sat(model) => Ok(Some(model)),
        SolveResult::Unknown(reason) => Err(reason.into()),
    }
}

/// Fixed SysV pointer arguments and a private return slot. All other
/// registers and each undefined-flags request are independent live inputs.
#[derive(Clone, Copy, Debug)]
pub struct FixedCall {
    pub arguments: [u64; 2],
    pub stack: u64,
    pub return_pc: u64,
}

fn operand(s: &mut Terms, values: &BTreeMap<ValueId, Term>, arg: &Operand) -> Result<Term, Error> {
    match arg {
        Operand::Imm(bits) => Ok(word::constant(s, bits)),
        Operand::Value(id) => values.get(id).copied().ok_or(Error::InvalidTerm),
    }
}

impl FixedCall {
    /// Project a linked, unspecialized, straight-line L0 leaf. Only constant
    /// addresses and constant control decisions are admitted. The transfer
    /// callback owns permissions, immutable data and any abstraction of RAM
    /// (e.g. fresh reads for proving the individual gates of a network).
    pub fn project(
        self,
        program: &Program,
        s: &mut Solver,
        budget: &mut AttemptBudget,
        mut transfer: impl FnMut(&mut Solver, u64, Access, Option<Term>) -> Result<Option<Term>, Error>,
    ) -> Result<(), Error> {
        lemma::clean(s).inspect_err(refused)?;
        let body = program.machine_body().ok_or(Error::AbiMismatch)?;
        if program.machine() != MachineKind::X86SysVElf64
            || program.specialized()
            || self.stack % 16 != 8
        {
            return Err(Error::AbiMismatch);
        }
        let after = self.stack.checked_add(8).ok_or(Error::AbiMismatch)?;
        ByteRange::on_target(MachineTarget::X86_SYSV, after, 1).map_err(Error::Footprint)?;
        let before = s.len();
        let mut regs = BTreeMap::from([
            (SYSV.args[0], s.bv_u64(self.arguments[0], 64)),
            (SYSV.args[1], s.bv_u64(self.arguments[1], 64)),
            (x86::RSP, s.bv_u64(self.stack, 64)),
        ]);
        charge_nodes(s, budget, before)?;
        let mut values = BTreeMap::new();
        let blocks = &program.original().function().blocks;
        let mut visited = vec![false; blocks.len()];
        let mut id = BlockId(0);
        let mut step = |s: &mut Solver,
                        budget: &mut AttemptBudget|
         -> Result<Option<Term>, Error> {
            if std::mem::replace(&mut visited[id.0 as usize], true) {
                return Err(Error::InvalidTransition);
            }
            let block = &blocks[id.0 as usize];
            budget.reserve(
                Work {
                    ir_steps: block.insts.len() as u64 + 1,
                    ..Work::default()
                },
                Peaks::default(),
            )?;
            for inst in &block.insts {
                let mut buf = [s.ff(); 3];
                let args = buf.get_mut(..inst.args.len()).ok_or(Error::InvalidTerm)?;
                for (out, arg) in args.iter_mut().zip(&inst.args) {
                    *out = operand(s, &values, arg)?;
                }
                let result = match &inst.op {
                    Op::ReadReg(reg, width) => *regs
                        .entry(*reg)
                        .or_insert_with(|| s.declare_bv("live", width.bits().into())),
                    Op::WriteReg(reg, _) => {
                        regs.insert(*reg, args[0]);
                        continue;
                    }
                    Op::ReadInput(0, Width::B16) => s.declare_bv("undefined_flags", 16),
                    Op::ReadMem(access) | Op::WriteMem(access) => {
                        let at = s
                            .bv_value(args[0])
                            .and_then(BvVal::to_u64)
                            .ok_or(Error::InvalidTransition)?;
                        let len = u64::from(access.width.bits() / 8);
                        ByteRange::on_target(MachineTarget::X86_SYSV, at, len)
                            .map_err(Error::Footprint)?;
                        if !access.width.bits().is_multiple_of(8)
                            || !at.is_multiple_of(access.align.into())
                        {
                            return Err(Error::Footprint("unaligned or sub-byte access".into()));
                        }
                        match (args.get(1), transfer(s, at, *access, args.get(1).copied())?) {
                            (Some(_), None) => continue,
                            (None, Some(value)) => {
                                expect(s, value, Sort::BitVec(access.width.bits().into()))?;
                                value
                            }
                            _ => return Err(Error::InvalidTransition),
                        }
                    }
                    Op::Trap(_)
                    | Op::Observe(_)
                    | Op::ReadInput(..)
                    | Op::Havoc(_)
                    | Op::Fp(_)
                    | Op::Barrier(_)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..) => return Err(Error::InvalidTransition),
                    pure @ (Op::Const(_)
                    | Op::Unary(_)
                    | Op::Binary(_)
                    | Op::Adc
                    | Op::Sbb
                    | Op::Select
                    | Op::Extract { .. }
                    | Op::Concat
                    | Op::ZExt(_)
                    | Op::SExt(_)
                    | Op::Trunc(_)
                    | Op::LaneMap { .. }
                    | Op::ByteSelect) => {
                        let results = word::lower(s, pure, args).map_err(Error::Unsupported)?;
                        values.extend(inst.results.iter().map(|p| p.id).zip(results));
                        continue;
                    }
                };
                values.insert(inst.results[0].id, result);
            }
            let edge = match &block.term {
                ast::Term::Jump(edge) => edge,
                ast::Term::BranchIf { cond, yes, no } => {
                    let flag = operand(s, &values, cond)?;
                    let set = word::is_set(s, flag);
                    if s.bool_value(set).ok_or(Error::InvalidTransition)? {
                        yes
                    } else {
                        no
                    }
                }
                ast::Term::IndirectJump { context, target } => {
                    if !body.ordinary_ret(Site::Term(id)) {
                        return Err(Error::InvalidTransition);
                    }
                    let context = operand(s, &values, context)?;
                    let target = operand(s, &values, target)?;
                    let mode = s.bv_u64(x86::LONG.0.into(), 32);
                    let pc = s.bv_u64(self.return_pc, 64);
                    let sp = s.bv_u64(after, 64);
                    let returned = [
                        s.eq(context, mode),
                        s.eq(target, pc),
                        s.eq(regs[&x86::RSP], sp),
                    ];
                    return Ok(Some(s.and(&returned)));
                }
                ast::Term::Call { .. } | ast::Term::Return(_) | ast::Term::TrapExit(_) => {
                    return Err(Error::InvalidTransition);
                }
            };
            id = edge.block;
            if !edge.args.is_empty() {
                let incoming = edge
                    .args
                    .iter()
                    .map(|arg| operand(s, &values, arg))
                    .collect::<Result<Vec<_>, _>>()?;
                values.extend(
                    blocks[id.0 as usize]
                        .params
                        .iter()
                        .map(|p| p.id)
                        .zip(incoming),
                );
            }
            Ok(None)
        };
        loop {
            let before = s.len();
            let result = step(s, budget);
            // Report the step's reservation or transfer error only if the
            // node charge didn't already refuse this same attempt.
            charge_nodes(s, budget, before)?;
            if let Some(valid) = result.inspect_err(refused)? {
                return if counterexample(s, budget, valid)?.is_none() {
                    Ok(())
                } else {
                    Err(Error::AbiMismatch)
                };
            }
        }
    }
}

/// Destination lane -> source lane. Bijectivity is checked on identities,
/// never on values or on a checksum of one particular vector.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Permutation(Box<[usize]>);

impl Permutation {
    pub fn new(lanes: Box<[usize]>) -> Result<Self, Error> {
        let mut used = vec![false; lanes.len()];
        for &src in &lanes {
            let slot = used.get_mut(src).ok_or(Error::InvalidTerm)?;
            if std::mem::replace(slot, true) {
                return Err(Error::InvalidTransition);
            }
        }
        Ok(Self(lanes))
    }

    pub fn apply<T: Copy>(&self, input: &[T]) -> Result<Vec<T>, Error> {
        if input.len() != self.0.len() {
            return Err(Error::InvalidTerm);
        }
        Ok(self.0.iter().map(|&i| input[i]).collect())
    }
}

/// A nonempty rectangle of bytes. Disjoint increasing row intervals imply
/// injectivity. Their largest occupied index bounds *both* the product and
/// the sum, evaluated here with twice the maximum machine index width.
#[derive(Clone, Copy, Debug)]
pub struct RowMajor {
    rows: u64,
    columns: u64,
    pitch: u64,
    object: ByteRange,
}

impl RowMajor {
    pub fn new(
        rows: u64,
        columns: u64,
        pitch: u64,
        index_width: Width,
        base: u64,
        bytes: u64,
    ) -> Result<Self, Error> {
        if rows == 0 || columns == 0 || index_width.bits() > 64 || (rows > 1 && pitch < columns) {
            return Err(Error::InvalidTerm);
        }
        let last = u128::from(rows - 1) * u128::from(pitch) + u128::from(columns - 1);
        if last >= 1u128 << index_width.bits() || last >= u128::from(bytes) {
            return Err(Error::OutOfBounds("flattened matrix index".into()));
        }
        let object =
            ByteRange::on_target(MachineTarget::X86_SYSV, base, bytes).map_err(Error::Footprint)?;
        Ok(Self {
            rows,
            columns,
            pitch,
            object,
        })
    }

    pub fn address(self, row: u64, column: u64) -> Result<u64, Error> {
        if row >= self.rows || column >= self.columns {
            return Err(Error::OutOfBounds("matrix coordinate".into()));
        }
        let offset = u128::from(row) * u128::from(self.pitch) + u128::from(column);
        self.object.address(offset as u64).ok_or(Error::InvalidTerm)
    }

    /// Return the complete destination snapshot, including untouched padding.
    pub fn transpose<T: Copy>(
        self,
        dst: Self,
        source: &[T],
        initial: &[T],
    ) -> Result<Vec<T>, Error> {
        if (self.rows, self.columns) != (dst.columns, dst.rows)
            || self.object.overlaps(dst.object)
            || self.object.size() != source.len() as u64
            || dst.object.size() != initial.len() as u64
        {
            return Err(Error::InvalidTerm);
        }
        let mut result = initial.to_vec();
        for i in 0..self.rows {
            for j in 0..self.columns {
                let from = self.address(i, j)? - self.object.start();
                let to = dst.address(j, i)? - dst.object.start();
                result[to as usize] = source[from as usize];
            }
        }
        Ok(result)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Order {
    Unsigned,
    Signed,
}

impl Order {
    fn less(self, s: &mut Terms, a: Term, b: Term) -> Term {
        match self {
            Self::Unsigned => s.bvult(a, b),
            Self::Signed => s.bvslt(a, b),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Gate {
    Compare(Order),
    Swap,
    CopyFirst,
}

impl Gate {
    fn apply(self, s: &mut Terms, [x, y]: [Term; 2]) -> [Term; 2] {
        match self {
            Self::Compare(order) => {
                let swap = order.less(s, y, x);
                [s.ite(swap, y, x), s.ite(swap, x, y)]
            }
            Self::Swap => [y, x],
            Self::CopyFirst => [x, x],
        }
    }
}

/// A gate proposed for two consecutive loads and their corresponding
/// stores. The adapter checks the addresses and frame; the checker proves
/// the pair transformation on fresh, mutually independent machine reads.
#[derive(Clone, Copy, Debug)]
pub struct Exchange {
    pub wires: [usize; 2],
    pub gate: Gate,
    pub reads: [Term; 2],
    pub writes: [Term; 2],
}

#[derive(Debug)]
pub struct NetworkCheck {
    pub multiset_violation: Option<Vec<u32>>,
    pub ordering_violation: Option<Vec<u32>>,
}

fn pair_eq(s: &mut Terms, [a, b]: [Term; 2], [x, y]: [Term; 2]) -> Term {
    let first = s.eq(a, x);
    let second = s.eq(b, y);
    s.and2(first, second)
}

fn multiplicity(s: &mut Terms, lanes: &[Term], tag: Term) -> Term {
    let width = usize::BITS - lanes.len().leading_zeros();
    let zero = s.bv_zero(width);
    let one = s.bv_u64(1, width);
    lanes.iter().fold(zero, |sum, &value| {
        let equal = s.eq(value, tag);
        let bit = s.ite(equal, one, zero);
        s.bvadd(sum, bit)
    })
}

/// Composition uses *two* arguments. Conditional swaps preserve the bag
/// regardless of comparisons. For ordering, retain the sign bit and one
/// threshold predicate on the low 31 bits. This monotone quotient commutes
/// with both signed and unsigned min/max, even in a mixed network. Any
/// inversion survives for some threshold (choose the larger low part if
/// signs agree). Every 2-bit countermodel embeds back with threshold one.
pub fn check_network(
    s: &mut Solver,
    budget: &mut AttemptBudget,
    lanes: usize,
    order: Order,
    trace: &[Exchange],
) -> Result<NetworkCheck, Error> {
    if !(2..=64).contains(&lanes) || s.config().exhaustive_limit != 0 {
        return Err(Error::InvalidTerm);
    }
    lemma::clean(s).inspect_err(refused)?;
    let before = s.len();
    let input: Vec<_> = (0..lanes)
        .map(|_| s.declare_bv("sign_threshold", 2))
        .collect();
    charge_nodes(s, budget, before)?;
    let mut output = input.clone();
    let mut fresh = BTreeSet::new();
    let mut conserved = true;
    for &Exchange {
        wires: [i, j],
        gate,
        reads,
        writes,
    } in trace
    {
        if i >= lanes || j >= lanes || i == j {
            return Err(Error::InvalidTransition);
        }
        for value in reads.into_iter().chain(writes) {
            expect(s, value, Sort::BitVec(32))?;
        }
        if reads
            .iter()
            .any(|&v| s.var_name(v).is_none() || !fresh.insert(v))
        {
            return Err(Error::InvalidTerm);
        }
        let before = s.len();
        let expected = gate.apply(s, reads);
        let matches = pair_eq(s, writes, expected);
        charge_nodes(s, budget, before)?;
        if counterexample(s, budget, matches)?.is_some() {
            return Err(Error::InvalidTransition);
        }
        let before = s.len();
        let same = pair_eq(s, writes, reads);
        let swapped = pair_eq(s, writes, [reads[1], reads[0]]);
        let preserves = s.or2(same, swapped);
        [output[i], output[j]] = gate.apply(s, [output[i], output[j]]);
        charge_nodes(s, budget, before)?;
        conserved &= counterexample(s, budget, preserves)?.is_none();
    }
    let witness = |s: &mut Solver, budget: &mut AttemptBudget, claim| -> Result<_, Error> {
        counterexample(s, budget, claim)?
            .map(|model| {
                input
                    .iter()
                    .map(|&bit| {
                        let v = model
                            .eval_bv(s, bit)
                            .and_then(|v| v.to_u64())
                            .ok_or(Error::InvalidTerm)? as u32;
                        Ok(((v & 2) << 30) | (v & 1))
                    })
                    .collect::<Result<Vec<u32>, Error>>()
            })
            .transpose()
    };
    let multiset_violation = if conserved {
        None
    } else {
        // A failed local fact isn't a reachable counterexample. Demand an
        // actual multiplicity change before reporting a broken network.
        let before = s.len();
        let tag = s.declare_bv("tag", 2);
        let count_in = multiplicity(s, &input, tag);
        let count_out = multiplicity(s, &output, tag);
        let equal = s.eq(count_in, count_out);
        charge_nodes(s, budget, before)?;
        Some(witness(s, budget, equal)?.ok_or(Error::InvalidTransition)?)
    };
    let before = s.len();
    let sorted = output.windows(2).fold(s.tt(), |ok, pair| {
        let inversion = order.less(s, pair[1], pair[0]);
        let ordered = s.not(inversion);
        s.and2(ok, ordered)
    });
    charge_nodes(s, budget, before)?;
    Ok(NetworkCheck {
        multiset_violation,
        ordering_violation: witness(s, budget, sorted)?,
    })
}

/// Hard pre-expansion bound, including products later cancelled by merging.
pub const MAX_TILE_PRODUCTS: usize = 4096;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ExtensionKind {
    ZeroExtend,
    SignExtend,
}

/// A coordinate in the immutable scalar snapshot. Centering is performed
/// *after* extension, in the product ring, not on the stored byte.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ScalarSource {
    pub slot: usize,
    pub width: Width,
    pub zero_point: i64,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ProductAtom {
    pub left: ScalarSource,
    pub right: ScalarSource,
    pub left_extension: ExtensionKind,
    pub right_extension: ExtensionKind,
    pub product_width: Width,
}

impl ProductAtom {
    fn validate(self) -> Result<(), Error> {
        if self.product_width > Width::B64 {
            return Err(Error::InvalidTerm);
        }
        for (src, ext) in [
            (self.left, self.left_extension),
            (self.right, self.right_extension),
        ] {
            if src.width > self.product_width {
                return Err(Error::InvalidTerm);
            }
            let span = 1i128 << src.width.bits();
            let low = match ext {
                ExtensionKind::ZeroExtend => 0,
                ExtensionKind::SignExtend => -span / 2,
            };
            if !(low..low + span).contains(&i128::from(src.zero_point)) {
                return Err(Error::InvalidTerm);
            }
        }
        Ok(())
    }

    fn lower(self, s: &mut Terms, slots: &[Term], output: Width) -> Result<Term, Error> {
        let width = u32::from(self.product_width.bits());
        let mut factor = |src: ScalarSource, ext| {
            let term = *slots.get(src.slot).ok_or(Error::InvalidTerm)?;
            expect(s, term, Sort::BitVec(src.width.bits().into()))?;
            let extra = width - u32::from(src.width.bits());
            let wide = match ext {
                ExtensionKind::ZeroExtend => s.zext(term, extra),
                ExtensionKind::SignExtend => s.sext(term, extra),
            };
            let zero = s.bv_u64(src.zero_point as u64, width);
            Ok::<_, Error>(s.bvsub(wide, zero))
        };
        let x = factor(self.left, self.left_extension)?;
        let y = factor(self.right, self.right_extension)?;
        let product = s.bvmul(x, y);
        let acc = u32::from(output.bits());
        // Narrow products wrap first, then enter the signed accumulator.
        Ok(if width < acc {
            s.sext(product, acc - width)
        } else {
            s.extract(product, acc - 1, 0)
        })
    }
}

/// Canonical sum in Z/(2^output_width). Centered, width-tagged products
/// are opaque atoms: neither truncation nor saturation distributes through
/// them. Coefficients and the bias have the accumulator width.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BilinearForm {
    output_width: Width,
    constant: Bits,
    products: Box<[(ProductAtom, Bits)]>,
}

impl BilinearForm {
    pub fn normalize(
        constant: Bits,
        mut products: Vec<(ProductAtom, Bits)>,
    ) -> Result<Self, Error> {
        let output_width = constant.width();
        if output_width > Width::B64 || products.len() > MAX_TILE_PRODUCTS {
            return Err(Error::InvalidTerm);
        }
        for (atom, coefficient) in &mut products {
            atom.validate()?;
            if coefficient.width() != output_width {
                return Err(Error::InvalidTerm);
            }
            if (atom.left, atom.left_extension) > (atom.right, atom.right_extension) {
                std::mem::swap(&mut atom.left, &mut atom.right);
                std::mem::swap(&mut atom.left_extension, &mut atom.right_extension);
            }
        }
        // Row-major panels arrive in increasing slot order: no sort on the
        // O(m*n*k) expansion path. General unordered sums are also bounded.
        if !products.is_sorted_by_key(|p| p.0) {
            products.sort_unstable_by_key(|p| p.0);
        }
        products.dedup_by(|next, prior| {
            if next.0 != prior.0 {
                return false;
            }
            prior.1 = Bits::from_u64(
                output_width,
                prior.1.low_u64().wrapping_add(next.1.low_u64()),
            );
            true
        });
        products.retain(|p| p.1.low_u64() != 0);
        Ok(Self {
            output_width,
            constant,
            products: products.into_boxed_slice(),
        })
    }

    pub fn products(&self) -> &[(ProductAtom, Bits)] {
        &self.products
    }
    pub fn constant(&self) -> &Bits {
        &self.constant
    }
    pub fn output_width(&self) -> Width {
        self.output_width
    }

    /// Compose contributions before the single final requantization.
    pub fn add(&self, rhs: &Self) -> Result<Self, Error> {
        if self.output_width != rhs.output_width
            || self.products.len() + rhs.products.len() > MAX_TILE_PRODUCTS
        {
            return Err(Error::InvalidTerm);
        }
        let bias = Bits::from_u64(
            self.output_width,
            self.constant.low_u64().wrapping_add(rhs.constant.low_u64()),
        );
        Self::normalize(
            bias,
            self.products.iter().chain(&rhs.products).cloned().collect(),
        )
    }

    pub fn lower(&self, s: &mut Terms, slots: &[Term]) -> Result<Term, Error> {
        let width = u32::from(self.output_width.bits());
        let mut acc = s.bv_zero(width);
        for (atom, coefficient) in &self.products {
            let product = atom.lower(s, slots, self.output_width)?;
            let scale = s.bv_u64(coefficient.low_u64(), width);
            let scaled = s.bvmul(product, scale);
            acc = s.bvadd(acc, scaled);
        }
        let bias = s.bv_u64(self.constant.low_u64(), width);
        Ok(s.bvadd(acc, bias))
    }
}

/// Packed row-major A and B. The column bias is contributed exactly by
/// the panel starting at zero. No allocation proportional to a symbolic K.
pub struct GemmTile<'a> {
    rows: usize,
    inner: usize,
    bases: ProductAtom,
    bias: &'a [Bits],
}

impl<'a> GemmTile<'a> {
    pub fn new(
        rows: usize,
        inner: Option<usize>,
        bases: ProductAtom,
        bias: &'a [Bits],
    ) -> Result<Self, Error> {
        let inner =
            inner.ok_or_else(|| Error::Unsupported("symbolic GEMM inner dimension".into()))?;
        let columns = bias.len();
        let size = rows
            .checked_mul(columns)
            .and_then(|n| n.checked_mul(inner))
            .ok_or(Error::InvalidTerm)?;
        if !(1..=MAX_TILE_PRODUCTS).contains(&size)
            || bias[0].width() > Width::B64
            || bias.iter().any(|v| v.width() != bias[0].width())
            || bases.left.slot.checked_add(rows * inner - 1).is_none()
            || bases.right.slot.checked_add(inner * columns - 1).is_none()
        {
            return Err(Error::InvalidTerm);
        }
        bases.validate()?;
        Ok(Self {
            rows,
            inner,
            bases,
            bias,
        })
    }

    pub fn panel(&self, range: Range<usize>) -> Result<Vec<BilinearForm>, Error> {
        if range.is_empty() || range.end > self.inner {
            return Err(Error::OutOfBounds("GEMM panel".into()));
        }
        let columns = self.bias.len();
        let width = self.bias[0].width();
        let mut forms = Vec::with_capacity(self.rows * columns);
        for i in 0..self.rows {
            for (j, bias) in self.bias.iter().enumerate() {
                let constant = if range.start == 0 {
                    bias.clone()
                } else {
                    Bits::from_u64(width, 0)
                };
                let products = range
                    .clone()
                    .map(|k| {
                        let mut atom = self.bases;
                        atom.left.slot += i * self.inner + k;
                        atom.right.slot += k * columns + j;
                        (atom, Bits::from_u64(width, 1))
                    })
                    .collect();
                forms.push(BilinearForm::normalize(constant, products)?);
            }
        }
        Ok(forms)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Rounding {
    Floor,
    NearestTiesUp,
}

/// Fixed-point signed multiplication and rounding addition both wrap at
/// the accumulator width. Arithmetic shift precedes unsigned saturation.
#[derive(Clone, Debug)]
pub struct Requantize {
    pub multiplier: Bits,
    pub shift: u16,
    pub rounding: Rounding,
    pub saturation_width: Width,
}

impl Requantize {
    pub fn lower(&self, s: &mut Terms, acc: Term) -> Result<Term, Error> {
        let width = self.multiplier.width();
        if width > Width::B64 || self.shift >= width.bits() || self.saturation_width >= width {
            return Err(Error::InvalidTerm);
        }
        let w = u32::from(width.bits());
        expect(s, acc, Sort::BitVec(w))?;
        let scale = s.bv_u64(self.multiplier.low_u64(), w);
        let mut scaled = s.bvmul(acc, scale);
        if self.rounding == Rounding::NearestTiesUp && self.shift != 0 {
            let half = s.bv_u64(1 << (self.shift - 1), w);
            scaled = s.bvadd(scaled, half);
        }
        let shift = s.bv_u64(self.shift.into(), w);
        let rounded = s.bvashr(scaled, shift);
        let zero = s.bv_zero(w);
        let bits = u32::from(self.saturation_width.bits());
        let max = s.bv_u64((1 << bits) - 1, w);
        let below = s.bvslt(rounded, zero);
        let above = s.bvslt(max, rounded);
        let capped = s.ite(above, max, rounded);
        let clamped = s.ite(below, zero, capped);
        Ok(s.extract(clamped, bits - 1, 0))
    }
}
