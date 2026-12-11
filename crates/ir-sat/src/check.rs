//! Reachability and assertion checks at a block terminator, over the bounded path
//! projection (see [`crate::path`]). UNSAT over the projection is a proof for every
//! normal execution from entry within the block bound; a SAT model is reported as a
//! witness only where the projection is exact. Limits never imply either answer.
use std::collections::BTreeMap;

use ir_analysis::{frame::Frame, value::ValueAnalysis, view::PreparedFunction};
use ir_core::ast::{BlockId, Bits, Function, Op, Operand, RegId, Width};
use ir_core::provenance::Site;
use ir_passes::ReadOnlyImage;
use ir_eval::Executable;
pub use num_bigint::BigInt;
use sat_smt::{Model, Term};

pub use crate::path::{Budget, Cause, Loss, Unknown};
use crate::path::{
    self, Encode, Limits, Projection,
    query::{Answer, Queries},
};

pub(crate) mod replay;
pub(crate) mod induction;
pub use induction::LoopProof;

/// A comparison of two words of one width: equality, unsigned, or signed (two's
/// complement at that width).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Cmp {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl Cmp {
    /// The operator as `custom-ir check --assert` writes it.
    pub fn symbol(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Ult => "<",
            Self::Ule => "<=",
            Self::Ugt => ">",
            Self::Uge => ">=",
            Self::Slt => "s<",
            Self::Sle => "s<=",
            Self::Sgt => "s>",
            Self::Sge => "s>=",
        }
    }

    /// The least and greatest integer a constant compared at `width` bits may be:
    /// `0..2^width` for an unsigned comparison, `-2^(width-1)..2^(width-1)` for a signed
    /// one, and their union for equality (a negative constant is its two's complement).
    fn constants(self, width: u16) -> (BigInt, BigInt) {
        let one = BigInt::from(1u8);
        let unsigned = (&one << width) - &one;
        let half = &one << (width - 1);
        match self {
            Self::Ult | Self::Ule | Self::Ugt | Self::Uge => (BigInt::from(0u8), unsigned),
            Self::Slt | Self::Sle | Self::Sgt | Self::Sge => (-&half, half - one),
            Self::Eq | Self::Ne => (-half, unsigned),
        }
    }

    /// `a cmp b` over terms of one width.
    fn holds(self, t: &mut sat_smt::Terms, a: Term, b: Term) -> Term {
        match self {
            Self::Eq => t.eq(a, b),
            Self::Ne => {
                let eq = t.eq(a, b);
                t.not(eq)
            }
            Self::Ult => t.bvult(a, b),
            Self::Ule => t.bvule(a, b),
            Self::Ugt => t.bvugt(a, b),
            Self::Uge => t.bvuge(a, b),
            Self::Slt => t.bvslt(a, b),
            Self::Sle => t.bvsle(a, b),
            Self::Sgt => t.bvsgt(a, b),
            Self::Sge => t.bvsge(a, b),
        }
    }
}

/// The right-hand side of an assertion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rhs<'a> {
    /// An integer, which must be a value of the comparison at the operand's width.
    Constant(BigInt),
    /// Another value in scope at the block's terminator, of the operand's width.
    Value(&'a Operand),
}

impl Rhs<'_> {
    pub fn constant(value: impl Into<BigInt>) -> Self {
        Self::Constant(value.into())
    }
}

/// Concrete entry values of a witness execution prefix.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Witness {
    pub params: Vec<Bits>,
    pub registers: BTreeMap<RegId, Bits>,
    /// The checked operands' values, for assertions (the operand, then a compared value).
    pub values: Vec<Bits>,
    /// The replies of the input reads the projection models, by instruction site (a
    /// site runs at most once on the witness path; unlisted reads may reply anything).
    pub inputs: Vec<InputReply>,
    /// Initial mutable RAM bytes explicitly selected by the projection.
    pub memory: BTreeMap<u64, u8>,
}

/// The reply an input read (`read_input[source, width]` at `site`) gets in a witness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InputReply {
    pub site: (BlockId, usize),
    pub source: u32,
    pub value: Bits,
}

/// An admitted normal-return relation with its divisor read before the call.
pub struct GuardedCall {
    pub divisor: Operand,
    pub result: RegId,
    pub width: Width,
    pub minimum: u64,
}

/// A prepared function and a separate per-query budget. No independently
/// supplied analysis or memory contract can certify another function.
///
/// ```compile_fail
/// # fn mismatch(live: &ir_core::ast::Function, dead: &ir_analysis::value::ValueAnalysis,
/// #             image: &ir_passes::ReadOnlyImage<'_>) {
/// # use ir_sat::{check::Scope, path::Limits};
/// let _ = Scope { function: live, facts: dead, readonly: image, frame: None,
///                 ordinary_ram: false, limits: Limits::default() };
/// # }
/// ```
#[derive(Clone, Copy)]
pub struct Scope<'a, 'i> {
    prepared: &'a PreparedFunction<'a, 'i>,
    limits: Limits,
    pub(crate) budget: Option<&'a path::SolverBudget>,
    pub(crate) model_ram_values: bool,
    pub(crate) guarded_calls: Option<&'a BTreeMap<BlockId, GuardedCall>>,
    pub(crate) receipt_projection: bool,
    pub(crate) replay_steps: Option<usize>,
}

impl<'a, 'i> Scope<'a, 'i> {
    pub fn new(prepared: &'a PreparedFunction<'a, 'i>, limits: Limits) -> Self {
        Self { prepared, limits, budget: None, model_ram_values: prepared.ordinary_ram(), guarded_calls: None,
            receipt_projection: false, replay_steps: None }
    }

    /// Use validated, image-bound call relations for proofs only. A relation
    /// must describe this exact terminator and use its actual entry operand.
    pub fn with_guarded_calls(mut self, calls: &'a BTreeMap<BlockId, GuardedCall>) -> Self {
        self.guarded_calls = (!calls.is_empty()).then_some(calls);
        self
    }

    /// The subject contains receipt clobbers. Only clobbers outside the
    /// observation's slice may be ignored and replayed with arbitrary values.
    pub fn with_receipt_projection(mut self) -> Self {
        self.receipt_projection = true;
        self
    }

    /// Keep a private frame but decline ordinary-RAM value modeling outside it.
    /// The two-run dependence contract is independent of single-run projection.
    pub fn without_ram_values(mut self) -> Self {
        self.model_ram_values = false;
        self
    }

    /// Also cap the concrete execution steps in each replay or witness sample.
    pub fn with_replay_steps(mut self, steps: usize) -> Self {
        self.replay_steps = Some(steps);
        self
    }

    /// Share a request allowance with discovery and other observations.
    pub fn with_solver_budget(mut self, budget: &'a path::SolverBudget) -> Self {
        self.budget = Some(budget);
        self
    }

    pub fn function(&self) -> &'a Function { self.prepared.function() }
    pub fn facts(&self) -> &'a ValueAnalysis { self.prepared.facts() }
    pub fn readonly(&self) -> &'a ReadOnlyImage<'i> { self.prepared.readonly() }
    pub fn frame(&self) -> Option<&'a Frame> { self.prepared.frame() }
    pub fn limits(&self) -> Limits { self.limits }
    /// Only dependence queries couple ordinary initial RAM between two runs.
    pub(crate) fn ordinary_ram(&self) -> bool { self.prepared.ordinary_ram() }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// Some normal execution from entry reaches the terminator (or violates the assertion).
    Witnessed(Witness),
    /// No execution within the projection bound reaches the terminator (or violates it).
    Proved,
    /// The slice, the solver or a budget prevented an answer.
    Unknown(Unknown),
}

/// Whether the terminator of `at` is reachable from entry.
pub fn reach(scope: &Scope<'_, '_>, at: BlockId) -> Result<Verdict, String> {
    Ok(reach_report(scope, at)?.0)
}

/// Includes the cutpoint certificate when unreachable was proved by induction.
pub fn reach_report(scope: &Scope<'_, '_>, at: BlockId) -> Result<(Verdict, Option<LoopProof>), String> {
    reach_site(scope, Site::Term(at))
}

/// Whether execution reaches a retained instruction or a block terminator.
pub fn reach_site(scope: &Scope<'_, '_>, site: Site) -> Result<(Verdict, Option<LoopProof>), String> {
    let at = match site { Site::Inst(at, _) | Site::Term(at) => at };
    let Some(block) = scope.function().blocks.get(at.0 as usize) else {
        return Err(format!("block {} does not exist", at.0));
    };
    if matches!(site, Site::Inst(_, i) if i >= block.insts.len()) {
        return Err(format!("instruction site {site:?} does not exist"));
    }
    if matches!(site, Site::Term(_)) && !scope.facts().reachable(at) {
        return Ok((Verdict::Proved, None));
    }
    let params: Vec<Operand> = scope.function().params.iter().map(|p| Operand::Value(p.id)).collect();
    let outputs: Vec<&Operand> = params.iter().collect();
    let mut proof = None;
    let verdict = search(scope, site, &outputs, 0, &mut proof, |_, _| None)?;
    Ok((verdict, proof))
}

/// Whether `operand cmp rhs` holds at the terminator of `at` on every execution
/// reaching it. `Witnessed` is a counterexample with both compared values. The
/// comparison is checked against the declared widths even where `at` is unreachable.
pub fn assert(scope: &Scope<'_, '_>, at: BlockId, operand: &Operand, cmp: Cmp, rhs: Rhs<'_>) -> Result<Verdict, String> {
    Ok(assert_formula(scope, at, &[vec![(operand, cmp, rhs)]])?.0)
}

/// Disjunction of conjunctions. Operand observations in a counterexample
/// follow source order, excluding literal right-hand sides.
pub type Atom<'a> = (&'a Operand, Cmp, Rhs<'a>);
pub fn assert_formula(scope: &Scope<'_, '_>, at: BlockId, clauses: &[Vec<Atom<'_>>]) -> Result<(Verdict, Option<LoopProof>), String> {
    let f = scope.function();
    if f.blocks.get(at.0 as usize).is_none() {
        return Err(format!("block {} does not exist", at.0));
    }
    if clauses.is_empty() || clauses.iter().any(Vec::is_empty) { return Err("empty assertion clause".into()); }
    let params: Vec<_> = f.params.iter().map(|p| Operand::Value(p.id)).collect();
    let mut outputs: Vec<_> = params.iter().collect();
    let mut formula = Vec::new();
    for clause in clauses {
      let mut atoms = Vec::new();
      for (operand, cmp, rhs) in clause {
        let left = outputs.len() - params.len();
        outputs.push(*operand);
    let width = width_at(f, operand, at)?;
    match rhs {
        Rhs::Constant(value) => {
            let (lo, hi) = cmp.constants(width.bits());
            if *value < lo || *value > hi {
                return Err(format!("constant {value} does not fit the {}-bit operand of {}: {lo}..={hi}", width.bits(), cmp.symbol()));
            }
        }
        Rhs::Value(other) => {
            let other_width = width_at(f, other, at)?;
            if other_width != width {
                return Err(format!("compared values have different widths: {} and {} bits", width.bits(), other_width.bits()));
            }
            outputs.push(*other);
        }
    }
        atoms.push((left, *cmp, rhs, width));
      }
      formula.push(atoms);
    }
    if !scope.facts().reachable(at) { return Ok((Verdict::Proved, None)); }
    let mut proof = None;
    let verdict = search(scope, Site::Term(at), &outputs, outputs.len() - params.len(), &mut proof, |t, words| {
        let mut holds = t.ff();
        for clause in &formula {
            let mut arm = t.tt();
            for &(left, cmp, rhs, width) in clause {
                let right = match rhs { Rhs::Constant(n) => constant(t, n, width), Rhs::Value(_) => words[left + 1] };
                let test = cmp.holds(t, words[left], right);
                arm = t.and2(arm, test);
            }
            holds = t.or2(holds, arm);
        }
        Some(t.not(holds))
    })?;
    Ok((verdict, proof))
}

/// The width of `operand` at the terminator of `at`, where it must be in scope (whether
/// or not `at` is reachable).
fn width_at(f: &Function, operand: &Operand, at: BlockId) -> Result<Width, String> {
    ir_core::verify::width_at_terminator(f, operand, at)?.ok_or_else(|| match operand {
        Operand::Value(id) => format!("%{} is not in scope at the terminator of bb{}", id.0, at.0),
        Operand::Imm(_) => "an immediate has no scope".into(),
    })
}

/// The value register `reg` holds at the terminator of `at`, as an operand of `f`: the
/// value of the last write of `reg`, else the result of a read of `reg` not overwritten
/// later, searching `at` and then, while the current block has a single predecessor
/// that is not a call (so it dominates `at` and its exit state reaches it unchanged),
/// that predecessor. Fails closed when no such access is found (the value at the
/// terminator is no operand of `f`) or when an explicit event after the access (a
/// device access, barrier or trap) may replace registers.
pub fn register_at_terminator(f: &Function, at: BlockId, reg: RegId) -> Result<Operand, String> {
    register_at_terminator_named(f, at, reg, None)
}

/// Resolve the same operand but use the active architecture's register name in errors.
pub fn register_at_terminator_named(f: &Function, at: BlockId, reg: RegId, name: Option<&str>) -> Result<Operand, String> {
    let name = || name.map_or_else(|| std::borrow::Cow::Owned(reg.0.to_string()), std::borrow::Cow::Borrowed);
    if f.blocks.get(at.0 as usize).is_none() {
        return Err(format!("block {} does not exist", at.0));
    }
    let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); f.blocks.len()];
    for (n, block) in f.blocks.iter().enumerate() {
        for edge in block.term.edges() {
            let from = &mut predecessors[edge.block.0 as usize];
            if !from.contains(&n) {
                from.push(n);
            }
        }
    }
    let mut current = at.0 as usize;
    let mut visited = vec![false; f.blocks.len()];
    while !std::mem::replace(&mut visited[current], true) {
        for inst in f.blocks[current].insts.iter().rev() {
            match &inst.op {
                Op::WriteReg(id, _) if *id == reg => return Ok(inst.args[0].clone()),
                Op::ReadReg(id, _) if *id == reg => return Ok(Operand::Value(inst.results[0].id)),
                Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_) => {
                    return Err(format!("an event in bb{current} after the last access of register {} may replace it", name()));
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. } | Op::Concat
                | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..)
                | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) => {}
            }
        }
        match predecessors[current].as_slice() {
            &[only] if current != 0 && !matches!(f.blocks[only].term, ir_core::ast::Term::Call { .. }) => current = only,
            _ => break,
        }
    }
    Err(format!(
        "register {} is not read or written on the single-predecessor path ending at bb{}, so its value at the terminator is \
         no value of the function", name(), at.0
    ))
}

/// `value` as a `width`-bit two's-complement word.
fn constant(t: &mut sat_smt::Terms, value: &BigInt, width: Width) -> Term {
    let modulus = BigInt::from(1u8) << width.bits();
    let bits = ((value % &modulus) + &modulus) % &modulus;
    let bits = bits.to_biguint().expect("a residue modulo 2^width is non-negative");
    t.bv(crate::word::bv_of(&Bits::from_biguint(width, bits)))
}

/// Searches for an execution reaching `at` that satisfies `bad` (applied to the last
/// `checked` outputs), or for any execution if `bad` is `None`.
fn search(
    scope: &Scope<'_, '_>,
    site: Site,
    outputs: &[&Operand],
    checked: usize,
    proof: &mut Option<LoopProof>,
    bad: impl Fn(&mut sat_smt::Terms, &[Term]) -> Option<Term>,
) -> Result<Verdict, String> {
    let encoded = path::encode_site(scope, site, outputs, false, None)?;
    let point = match site { Site::Inst(..) => replay::Point::Before(site), Site::Term(_) => replay::Point::Observe(site) };
    let selected = &outputs[outputs.len() - checked..];
    let sample = |looping| {
        const ZERO_RAM: &[(u64, u8)] = &[(0, 0), (1, 0), (u64::MAX, 0)];
        const NONZERO_RAM: &[(u64, u8)] = &[(1, 1), (u64::MAX, u8::MAX)];
        let extra = if looping { NONZERO_RAM } else { &[] };
        let executable = Executable::new(scope.function()).ok()?;
        let mut t = sat_smt::Terms::new();
        ZERO_RAM.iter().chain(extra).find_map(|&(seed, fill)| {
            let w = replay::sample(scope, &executable, point, selected, seed, fill)?;
            let values: Vec<_> = w.values.iter().map(|b| crate::word::constant(&mut t, b)).collect();
            let goal = bad(&mut t, &values);
            let violates = goal.is_none_or(|x| t.bool_value(x) == Some(true));
            // Validate discovered RAM bytes with the standard host (no sampling fill).
            (violates && (fill == 0 || replay::at_point(scope, &executable, point, selected, &w).is_ok())).then_some(w)
        })
    };
    if matches!(encoded, Encode::Loop) {
        if let Some(w) = sample(true) {
            return Ok(Verdict::Witnessed(w));
        }
        let Site::Term(at) = site else { return Ok(Verdict::Unknown(Unknown::Loop)); };
        return match induction::prove(scope, at, selected, &bad)? {
            Ok(report) => { *proof = Some(report); Ok(Verdict::Proved) }
            Err(why) => Ok(Verdict::Unknown(why)),
        };
    }
    if let Some(why) = encoded.unknown() {
        return Ok(Verdict::Unknown(why));
    }
    let Encode::Projected(projection) = encoded else { unreachable!("an encoding without a reason is a projection") };
    let Projection { solver, query_budget, guard, outputs: words, exact, imprecise, capped, uncapped, entry, inputs, entry_memory, ram_reads, losses } = *projection;
    let mut q = Queries::from_budget(solver, query_budget);
    let mut goal = vec![guard];
    if let Some(bad) = bad(q.terms(), &words[words.len() - checked..]) {
        goal.push(bad);
    }
    // Outside the imprecise part, models describe real executions.
    let precise = if exact { None } else { Some(q.terms().not(imprecise)) };
    let (params, values) = words.split_at(words.len() - checked);
    let mut tried = goal.clone();
    tried.extend(precise);
    match q.solve(&tried)? {
        Answer::Sat(model) => {
            let executable = Executable::new(scope.function())?;
            let observation = replay::Observation { scope, executable: &executable, site, operands: &outputs[params.len()..],
                entry: &entry, inputs: &inputs, memory: &entry_memory, ram_reads: &ram_reads, params, words: values };
            return Ok(match observation.validate_point(&q, &model, point) {
                Ok(witness) => Verdict::Witnessed(witness),
                Err(why) => Verdict::Unknown(why),
            });
        }
        Answer::Unknown(why) => return Ok(Verdict::Unknown(why)),
        Answer::Unsat if precise.is_none() => return Ok(Verdict::Proved),
        Answer::Unsat => {}
    }
    // Every remaining model uses an unmodeled operation, address or byte.
    let model = match q.solve(&goal)? {
        Answer::Unsat => return Ok(Verdict::Proved),
        Answer::Sat(model) => model,
        Answer::Unknown(why) => return Ok(Verdict::Unknown(why)),
    };
    if scope.model_ram_values && let Some(w) = sample(false) { return Ok(Verdict::Witnessed(w)); }
    Ok(Verdict::Unknown(match imprecision(&mut q, &model, &goal, capped, uncapped, &losses)? {
        Imprecision::Independent(loss) => Unknown::Imprecise(loss),
        Imprecision::Capped => Unknown::Budget(Budget::TableBytes),
        Imprecision::Unknown(why) => why,
    }))
}

pub(crate) fn entry_witness(
    q: &Queries,
    model: &Model,
    entry: &[(RegId, Term)],
    inputs: &[((BlockId, usize), u32, Term)],
    memory: &BTreeMap<u64, Term>,
    params: &[Term],
    values: &[Term],
) -> Result<Witness, String> {
    Ok(Witness {
        params: params.iter().map(|&word| q.bits(model, word)).collect::<Result<_, _>>()?,
        registers: entry.iter().map(|&(reg, word)| Ok((reg, q.bits(model, word)?))).collect::<Result<_, String>>()?,
        values: values.iter().map(|&word| q.bits(model, word)).collect::<Result<_, _>>()?,
        inputs: inputs
            .iter()
            .map(|&(site, source, word)| Ok(InputReply { site, source, value: q.bits(model, word)? }))
            .collect::<Result<_, String>>()?,
        memory: memory.iter().map(|(&address, &word)| (address, q.value(model, word) as u8)).collect(),
    })
}

/// Why the imprecise part satisfies `goal` (`model` satisfies it there).
pub(crate) enum Imprecision {
    /// Some such model leaves something unmodeled without any table read over the byte
    /// budget: a larger budget cannot remove it. The first loss on such a model's
    /// path, when one of `losses` is identified.
    Independent(Option<Loss>),
    /// Every such model reads a table over the byte budget: a larger budget may decide.
    Capped,
    Unknown(Unknown),
}

pub(crate) fn imprecision(
    q: &mut Queries, model: &Model, goal: &[Term], capped: Term, uncapped: Term, losses: &[(Term, Loss)],
) -> Result<Imprecision, String> {
    let t = q.terms();
    let (no_cap, no_other, all_capped) =
        (t.bool_value(capped) == Some(false), t.bool_value(uncapped) == Some(false), t.bool_value(capped) == Some(true));
    if no_cap || (q.holds(model, uncapped) && !q.holds(model, capped)) {
        return Ok(Imprecision::Independent(first_loss(q, model, losses)));
    }
    if no_other || all_capped {
        return Ok(Imprecision::Capped);
    }
    let mut independent = goal.to_vec();
    independent.push(uncapped);
    independent.push(q.terms().not(capped));
    Ok(match q.solve(&independent)? {
        Answer::Sat(model) => Imprecision::Independent(first_loss(q, &model, losses)),
        Answer::Unsat => Imprecision::Capped,
        Answer::Unknown(why) => Imprecision::Unknown(why),
    })
}

/// The first of `losses` (in encoding order) on `model`'s path.
fn first_loss(q: &Queries, model: &Model, losses: &[(Term, Loss)]) -> Option<Loss> {
    losses.iter().find(|&&(reach, _)| q.holds(model, reach)).map(|(_, loss)| loss.clone())
}
