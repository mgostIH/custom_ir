//! Relational bitvector theorems under explicitly declared abstractions.
//! Variables are universally quantified. Entropy sites are rigid: use distinct
//! site IDs for distinct independent draws, and the same step for coupled draws.

use std::{borrow::Cow, collections::{BTreeMap, BTreeSet, HashMap}};

use ir_core::ast::{Bits, RegId, Width};
use sat_smt::{FunId, Model, Reason, SolveResult, Solver, Sort, Term, UnsatCert};

use crate::{AccessPoint, Certificate, CheckedAnswer, InconclusiveReason, word};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ChannelId(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum EntropyCoupling {
    Independent,
    Coupled(ChannelId),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Abstraction {
    PureFunction { name: String, domain: Vec<Width>, codomain: Width, injective: bool },
    Entropy { source: String, width: Width, coupling: EntropyCoupling },
    /// A frame premise carried by the proof; transitions are not expression nodes.
    OpaqueTransition { name: String, read_footprint: Vec<AccessPoint>, write_footprint: Vec<AccessPoint> },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TheoremExpr {
    /// The pair (name, width) identifies a universally quantified variable.
    Var(String, Width),
    Const(Bits),
    ApplyPure { function: String, args: Vec<TheoremExpr> },
    /// An independent event `(source, call_site)` or a coupled step `(channel, call_site)`.
    SampleEntropy { source: String, call_site: u32 },
    /// Equality of equal-width operands, producing a one-bit word.
    Eq(Box<TheoremExpr>, Box<TheoremExpr>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TheoremSubject {
    pub name: String,
    pub lhs: TheoremExpr,
    pub rhs: TheoremExpr,
    pub assumptions: BTreeSet<Abstraction>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Lemma {
    pub name: String,
    pub statement: TheoremSubject,
    pub dependencies: Vec<ProvedLemma>,
}

/// A checked universal equality and the full set of premises under which it holds.
///
/// ```compile_fail
/// use ir_sat::{Certificate, theorem::{ProvedLemma, TheoremSubject}};
/// fn forge(statement: TheoremSubject) -> ProvedLemma {
///     ProvedLemma { name: String::new(), statement, certificate: Certificate::SmtUnsat,
///         assumptions: Default::default() }
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProvedLemma {
    name: String,
    statement: TheoremSubject,
    certificate: Certificate,
    assumptions: BTreeSet<Abstraction>,
}

impl ProvedLemma {
    pub fn name(&self) -> &str { &self.name }
    pub fn statement(&self) -> &TheoremSubject { &self.statement }
    pub fn certificate(&self) -> &Certificate { &self.certificate }
    pub fn assumptions(&self) -> &BTreeSet<Abstraction> { &self.assumptions }
}

/// Check a lemma and instantiate its dependencies at matching goal subterms.
/// Witness register IDs are local to the query: in lowering order, shared inputs
/// and application results occupy their expression slots; constants and equality
/// nodes do not appear in the witness inputs.
pub fn prove_lemma(lemma: &Lemma) -> Result<ProvedLemma, CheckedAnswer> {
    let mut assumptions = lemma.statement.assumptions.clone();
    for dependency in &lemma.dependencies {
        assumptions.extend(dependency.assumptions.iter().cloned());
    }
    let mut proof = Encoding::new(&assumptions)?;
    let goal = proof.lower_subject(&lemma.statement, &Bindings::new())?;
    let goal_nodes = proof.nodes.len();
    for dependency in &lemma.dependencies {
        proof.instantiate(&dependency.statement, goal_nodes)?;
    }
    let equal = proof.equal(goal)?;
    let mismatch = proof.solver.not(equal);
    proof.solver.assert(mismatch);
    let certificate = match proof.solver.check_sat() {
        SolveResult::Unsat(UnsatCert::SmtUnsat) => Certificate::SmtUnsat,
        SolveResult::Unsat(UnsatCert::Exhaustive { domain_size }) => match u64::try_from(domain_size) {
            Ok(cases) => Certificate::Exhaustive { cases },
            Err(_) => return Err(unsupported("exhaustive certificate case count is out of range")),
        },
        SolveResult::Sat(model) => return Err(proof.counterexample(goal, &model)),
        SolveResult::Unknown(Reason::TickLimit | Reason::RefinementLimit | Reason::GateLimit | Reason::TermLimit) => {
            return Err(CheckedAnswer::Inconclusive(InconclusiveReason::SolverBudget));
        }
        SolveResult::Unknown(Reason::Incomplete(reason) | Reason::Internal(reason)) => return Err(unsupported(reason)),
    };
    Ok(ProvedLemma { name: lemma.name.clone(), statement: lemma.statement.clone(), certificate, assumptions })
}

fn unsupported(reason: impl Into<String>) -> CheckedAnswer {
    CheckedAnswer::Inconclusive(InconclusiveReason::UnsupportedOp(reason.into()))
}

fn sort(width: Width) -> Sort { Sort::BitVec(u32::from(width.bits())) }

// A node index also names its candidate value in the replay witness.
type Id = u16;
type Bindings<'a> = BTreeMap<(&'a str, Width), Id>;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Input<'a> {
    Var(&'a str, Width),
    Independent(&'a str, u32),
    Coupled(ChannelId, u32),
    Nullary(&'a str),
}

struct Function<'a> {
    domain: &'a [Width],
    codomain: Width,
    symbol: Option<FunId>,
    inverses: Vec<FunId>,
}

enum Eval<'a> {
    Input,
    Const(&'a Bits),
    Apply { function: &'a str, args: Vec<Id> },
    Eq([Id; 2]),
}

struct Node<'a> { term: Term, eval: Eval<'a> }

struct Encoding<'a> {
    solver: Solver,
    functions: BTreeMap<&'a str, Function<'a>>,
    entropy: BTreeMap<&'a str, (Width, EntropyCoupling)>,
    inputs: BTreeMap<Input<'a>, Id>,
    applications: BTreeMap<Term, Id>,
    nodes: Vec<Node<'a>>,
    premises: BTreeMap<Term, [Id; 2]>,
}

impl<'a> Encoding<'a> {
    fn new(assumptions: &'a BTreeSet<Abstraction>) -> Result<Self, CheckedAnswer> {
        let mut solver = Solver::new();
        let mut functions = BTreeMap::new();
        let mut entropy = BTreeMap::new();
        let mut channels = BTreeMap::new();
        let mut transitions = BTreeSet::new();
        for abstraction in assumptions {
            match abstraction {
                Abstraction::PureFunction { name, domain, codomain, injective } => {
                    if *injective && domain.iter().try_fold(codomain.bits(), |bits, w| bits.checked_sub(w.bits())).is_none() {
                        return Err(unsupported(format!("injective function {name} has a larger domain than codomain")));
                    }
                    let symbol = (!domain.is_empty()).then(|| {
                        let sorts: Vec<_> = domain.iter().copied().map(sort).collect();
                        solver.declare_fun(name, &sorts, sort(*codomain))
                    });
                    // Each left inverse recovers one argument from the result.
                    let inverses = if *injective {
                        domain.iter().enumerate().map(|(i, &w)| {
                            solver.declare_fun(&format!("inverse {name}:{i}"), &[sort(*codomain)], sort(w))
                        }).collect()
                    } else { Vec::new() };
                    if functions.insert(name.as_str(), Function { domain, codomain: *codomain, symbol, inverses }).is_some() {
                        return Err(unsupported(format!("conflicting pure function declarations for {name}")));
                    }
                }
                Abstraction::Entropy { source, width, coupling } => {
                    if entropy.insert(source.as_str(), (*width, *coupling)).is_some() {
                        return Err(unsupported(format!("conflicting entropy declarations for {source}")));
                    }
                    if let EntropyCoupling::Coupled(channel) = coupling
                        && channels.insert(*channel, *width).is_some_and(|prior| prior != *width)
                    {
                        return Err(unsupported(format!("inconsistent widths for entropy channel {}", channel.0)));
                    }
                }
                Abstraction::OpaqueTransition { name, .. } => {
                    if !transitions.insert(name) {
                        return Err(unsupported(format!("conflicting opaque transition declarations for {name}")));
                    }
                }
            }
        }
        Ok(Self { solver, functions, entropy, inputs: BTreeMap::new(), applications: BTreeMap::new(),
            nodes: Vec::new(), premises: BTreeMap::new() })
    }

    fn node(&self, id: Id) -> &Node<'a> { &self.nodes[usize::from(id)] }

    fn push(&mut self, term: Term, eval: Eval<'a>) -> Result<Id, CheckedAnswer> {
        let id = Id::try_from(self.nodes.len()).map_err(|_| CheckedAnswer::Inconclusive(InconclusiveReason::SolverBudget))?;
        self.nodes.push(Node { term, eval });
        Ok(id)
    }

    fn input(&mut self, key: Input<'a>, width: Width) -> Result<Id, CheckedAnswer> {
        if let Some(&known) = self.inputs.get(&key) { return Ok(known); }
        let term = self.fresh(width);
        let node = self.push(term, Eval::Input)?;
        self.inputs.insert(key, node);
        Ok(node)
    }

    fn fresh(&mut self, width: Width) -> Term {
        self.solver.declare_bv(&self.nodes.len().to_string(), width.bits().into())
    }

    fn entropy_key(&self, source: &'a str, step: u32) -> Result<(Input<'a>, Width), CheckedAnswer> {
        let &(width, coupling) = self.entropy.get(source).ok_or_else(|| unsupported(format!("undeclared entropy source {source}")))?;
        let key = match coupling {
            EntropyCoupling::Independent => Input::Independent(source, step),
            EntropyCoupling::Coupled(channel) => Input::Coupled(channel, step),
        };
        Ok((key, width))
    }

    fn lower_subject(&mut self, subject: &'a TheoremSubject, bindings: &Bindings<'a>) -> Result<[Id; 2], CheckedAnswer> {
        Ok([self.lower(&subject.lhs, bindings)?, self.lower(&subject.rhs, bindings)?])
    }

    fn lower(&mut self, expr: &'a TheoremExpr, bindings: &Bindings<'a>) -> Result<Id, CheckedAnswer> {
        match expr {
            TheoremExpr::Var(name, width) => match bindings.get(&(name, *width)) {
                Some(&id) => Ok(id),
                None => self.input(Input::Var(name, *width), *width),
            },
            TheoremExpr::Const(bits) => {
                let term = word::constant(&mut self.solver, bits);
                self.push(term, Eval::Const(bits))
            }
            TheoremExpr::ApplyPure { function, args } => {
                let args = args.iter().map(|arg| self.lower(arg, bindings)).collect::<Result<_, _>>()?;
                self.apply(function, args)
            }
            TheoremExpr::SampleEntropy { source, call_site } => {
                let (key, width) = self.entropy_key(source, *call_site)?;
                self.input(key, width)
            }
            TheoremExpr::Eq(a, b) => {
                let operands = [self.lower(a, bindings)?, self.lower(b, bindings)?];
                let equal = self.equal(operands)?;
                let one = self.solver.bv_u64(1, 1);
                let zero = self.solver.bv_zero(1);
                let term = self.solver.ite(equal, one, zero);
                self.push(term, Eval::Eq(operands))
            }
        }
    }

    fn equal(&mut self, [a, b]: [Id; 2]) -> Result<Term, CheckedAnswer> {
        let (a, b) = (self.node(a).term, self.node(b).term);
        if self.solver.sort(a) != self.solver.sort(b) { return Err(unsupported("equality operands have different widths")); }
        Ok(self.solver.eq(a, b))
    }

    fn apply(&mut self, name: &'a str, args: Vec<Id>) -> Result<Id, CheckedAnswer> {
        let f = self.functions.get(name).ok_or_else(|| unsupported(format!("undeclared pure function {name}")))?;
        if args.len() != f.domain.len() || args.iter().zip(f.domain).any(|(&id, &w)| self.solver.sort(self.node(id).term) != sort(w)) {
            return Err(unsupported(format!("incorrect argument sorts for {name}")));
        }
        let Some(symbol) = f.symbol else {
            return self.input(Input::Nullary(name), f.codomain);
        };
        let terms: Vec<_> = args.iter().map(|&id| self.node(id).term).collect();
        let term = self.solver.apply(symbol, &terms);
        if let Some(&id) = self.applications.get(&term) { return Ok(id); }
        for (&inverse, arg) in f.inverses.iter().zip(terms) {
            let recovered = self.solver.apply(inverse, &[term]);
            let equal = self.solver.eq(recovered, arg);
            self.solver.assert(equal);
        }
        let id = self.push(term, Eval::Apply { function: name, args })?;
        self.applications.insert(term, id);
        Ok(id)
    }

    fn instantiate(&mut self, subject: &'a TheoremSubject, goal_nodes: usize) -> Result<(), CheckedAnswer> {
        // Match only the original goal (not generated instances), so recursive
        // equalities cannot trigger unbounded expansion. Entropy is never bound.
        let mut instances = BTreeSet::new();
        for pattern in [&subject.lhs, &subject.rhs] {
            for id in (0..goal_nodes).map(|id| id as Id) {
                let mut bindings = Bindings::new();
                if self.matches(pattern, id, &mut bindings) {
                    instances.insert(bindings);
                }
            }
        }
        for bindings in instances {
            let pair = self.lower_subject(subject, &bindings)?;
            let equal = self.equal(pair)?;
            if self.premises.insert(equal, pair).is_none() {
                self.solver.assert(equal);
            }
        }
        Ok(())
    }

    fn matches(&self, pattern: &'a TheoremExpr, id: Id, bindings: &mut Bindings<'a>) -> bool {
        let node = self.node(id);
        match (pattern, &node.eval) {
            (TheoremExpr::Var(name, width), _) => self.solver.sort(node.term) == sort(*width)
                && self.node(*bindings.entry((name, *width)).or_insert(id)).term == node.term,
            (TheoremExpr::Const(a), Eval::Const(b)) => a == *b,
            (TheoremExpr::ApplyPure { function, args }, Eval::Apply { function: name, args: ids }) => {
                function == name && args.len() == ids.len()
                    && args.iter().zip(ids).all(|(arg, &id)| self.matches(arg, id, bindings))
            }
            (TheoremExpr::ApplyPure { function, args }, Eval::Input) if args.is_empty() => {
                self.inputs.get(&Input::Nullary(function)) == Some(&id)
            }
            (TheoremExpr::SampleEntropy { source, call_site }, Eval::Input) => self.entropy_key(source, *call_site)
                .is_ok_and(|(key, _)| self.inputs.get(&key) == Some(&id)),
            (TheoremExpr::Eq(a, b), Eval::Eq([x, y])) => self.matches(a, *x, bindings) && self.matches(b, *y, bindings),
            _ => false,
        }
    }

    fn counterexample(&self, [lhs, rhs]: [Id; 2], model: &Model) -> CheckedAnswer {
        let decode = |term| {
            let value = model.eval_bv(&self.solver, term).ok_or("non-bitvector model value")?;
            word::bits_of(&value)
        };
        let candidate = || -> Result<_, String> {
            let mut inputs = BTreeMap::new();
            for (id, node) in self.nodes.iter().enumerate() {
                if matches!(node.eval, Eval::Input | Eval::Apply { .. }) {
                    inputs.insert(RegId(id as Id), decode(node.term)?);
                }
            }
            Ok((inputs, decode(self.node(lhs).term)?, decode(self.node(rhs).term)?))
        };
        let (inputs, expected, observed) = match candidate() {
            Ok(values) => values,
            Err(reason) => return CheckedAnswer::Inconclusive(InconclusiveReason::WitnessReplayFailed(reason)),
        };
        CheckedAnswer::from_candidate_witness(inputs, vec![expected.clone()], vec![observed], |inputs| {
            let values = self.replay(inputs)?;
            if values[usize::from(lhs)].as_ref() != &expected { return Err("replay disagrees with the solver's left observation".into()); }
            Ok(vec![values.into_iter().nth(usize::from(rhs)).expect("lowered right observation").into_owned()])
        })
    }

    fn replay<'b>(&'b self, inputs: &'b BTreeMap<RegId, Bits>) -> Result<Vec<Cow<'b, Bits>>, String> {
        let mut values = Vec::with_capacity(self.nodes.len());
        for (id, node) in self.nodes.iter().enumerate() {
            values.push(match node.eval {
                Eval::Input | Eval::Apply { .. } => Cow::Borrowed(inputs.get(&RegId(id as Id)).ok_or("missing theorem input")?),
                Eval::Const(bits) => Cow::Borrowed(bits),
                Eval::Eq([a, b]) => Cow::Owned(Bits::from_u64(Width::B1, u64::from(values[usize::from(a)] == values[usize::from(b)]))),
            });
        }
        // Check the concrete finite tables independently of SMT. Every partial
        // injection extends to a total one because the declaration fits.
        let mut forward = HashMap::new();
        let mut reverse = HashMap::new();
        for (id, node) in self.nodes.iter().enumerate() {
            if let Eval::Apply { function, args } = &node.eval {
                let args: Vec<_> = args.iter().map(|&arg| values[usize::from(arg)].as_ref()).collect();
                let output = values[id].as_ref();
                if !self.functions[function].inverses.is_empty()
                    && reverse.insert((function, output), id).is_some_and(|prior| {
                        let Eval::Apply { args: prior, .. } = &self.nodes[prior].eval else { unreachable!("application table") };
                        prior.iter().zip(&args).any(|(&arg, &value)| values[usize::from(arg)].as_ref() != value)
                    })
                {
                    return Err(format!("noninjective replay table for {function}"));
                }
                if forward.insert((function, args), output).is_some_and(|prior| prior != output) {
                    return Err(format!("nondeterministic replay table for {function}"));
                }
            }
        }
        if self.premises.values().any(|&[a, b]| values[usize::from(a)] != values[usize::from(b)]) {
            return Err("replay violates a dependency instance".into());
        }
        Ok(values)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ReplayedWitness;

    fn lemma(name: &str, lhs: TheoremExpr, rhs: TheoremExpr, assumptions: impl IntoIterator<Item = Abstraction>) -> Lemma {
        Lemma {
            name: name.into(),
            statement: TheoremSubject { name: name.into(), lhs, rhs, assumptions: assumptions.into_iter().collect() },
            dependencies: Vec::new(),
        }
    }

    fn hash(injective: bool) -> Abstraction {
        Abstraction::PureFunction { name: "H".into(), domain: vec![Width::B1], codomain: Width::B1, injective }
    }

    fn h(arg: TheoremExpr) -> TheoremExpr {
        TheoremExpr::ApplyPure { function: "H".into(), args: vec![arg] }
    }

    fn var(name: &str) -> TheoremExpr { TheoremExpr::Var(name.into(), Width::B1) }

    fn bit(value: u64) -> TheoremExpr { TheoremExpr::Const(Bits::from_u64(Width::B1, value)) }

    fn eq(a: TheoremExpr, b: TheoremExpr) -> TheoremExpr { TheoremExpr::Eq(Box::new(a), Box::new(b)) }

    fn refuted(lemma: &Lemma) -> ReplayedWitness {
        let answer = prove_lemma(lemma).expect_err("not equivalent");
        let CheckedAnswer::Counterexample(witness) = answer else { panic!("expected a replayed counterexample: {answer:?}") };
        assert_ne!(witness.expected(), witness.observed());
        witness
    }

    #[test]
    fn composes_a_hash_lemma_under_substitution() {
        let hash = hash(false);
        let first = prove_lemma(&lemma("reflexivity", h(var("x")), h(var("x")), [hash.clone()])).expect("pure reflexivity");
        let y = h(var("y"));
        let mut second = lemma("nested", h(eq(y.clone(), y)), h(bit(1)), []);
        second.dependencies.push(first);
        let second = prove_lemma(&second).expect("instantiate the dependency at H(y)");
        assert_eq!(second.name(), "nested");
        assert!(second.statement().assumptions.is_empty());
        assert_eq!(second.assumptions(), &BTreeSet::from([hash]));
    }

    #[test]
    fn distinct_pure_arguments_can_have_distinct_results() {
        for injective in [false, true] {
            let witness = refuted(&lemma("false equality", h(bit(0)), h(bit(1)), [hash(injective)]));
            assert_eq!(witness.inputs()[&RegId(1)], witness.expected()[0]);
            assert_eq!(witness.inputs()[&RegId(3)], witness.observed()[0]);
        }
    }

    #[test]
    fn injectivity_is_a_separate_manual_premise() {
        let lhs = eq(h(var("x")), h(var("y")));
        let rhs = eq(var("x"), var("y"));
        refuted(&lemma("colliding interpretation", lhs.clone(), rhs.clone(), [hash(false)]));
        prove_lemma(&lemma("injective interpretation", lhs, rhs, [hash(true)])).expect("injectivity prevents collisions");
    }

    fn entropy(source: &str, coupling: EntropyCoupling) -> Abstraction {
        Abstraction::Entropy { source: source.into(), width: Width::B1, coupling }
    }

    fn sample(source: &str, call_site: u32) -> TheoremExpr {
        TheoremExpr::SampleEntropy { source: source.into(), call_site }
    }

    #[test]
    fn independent_samples_replay_two_different_draws() {
        let witness = refuted(&lemma("independent", sample("rng", 0), sample("rng", 1),
            [entropy("rng", EntropyCoupling::Independent)]));
        assert_eq!(witness.inputs()[&RegId(0)], witness.expected()[0]);
        assert_eq!(witness.inputs()[&RegId(1)], witness.observed()[0]);
    }

    #[test]
    fn coupled_sources_share_a_step_but_not_the_whole_stream() {
        let channel = EntropyCoupling::Coupled(ChannelId(1));
        let left = entropy("left", channel);
        let right = entropy("right", channel);
        let coupled = prove_lemma(&lemma("same step", sample("left", 0), sample("right", 0), [left.clone(), right.clone()]))
            .expect("coupled first draws");
        assert_eq!(coupled.assumptions(), &BTreeSet::from([left.clone(), right.clone()]));
        refuted(&lemma("different steps", sample("left", 0), sample("right", 1), [left, right]));
    }

    #[test]
    fn an_opaque_frame_is_retained_transitively() {
        let opaque = Abstraction::OpaqueTransition {
            name: "state step".into(), read_footprint: vec![AccessPoint::Register(RegId(3))],
            write_footprint: vec![AccessPoint::Register(RegId(7))],
        };
        let base = prove_lemma(&lemma("frame premise", var("x"), var("x"), [opaque.clone()])).expect("first lemma");
        let mut middle = lemma("substitute constant", bit(0), bit(0), []);
        middle.dependencies.push(base);
        let mut last = lemma("substitute equality", eq(bit(0), bit(1)), bit(0), []);
        last.dependencies.push(prove_lemma(&middle).expect("second lemma"));
        assert_eq!(prove_lemma(&last).expect("third lemma").assumptions(), &BTreeSet::from([opaque]));
    }

    #[test]
    fn rejects_missing_or_inconsistent_abstractions() {
        let invalid = |lemma| {
            assert!(matches!(prove_lemma(&lemma), Err(CheckedAnswer::Inconclusive(InconclusiveReason::UnsupportedOp(_)))));
        };
        invalid(lemma("no inferred pure function", h(var("x")), h(var("x")), []));
        invalid(lemma("impossible injection", bit(0), bit(1), [Abstraction::PureFunction {
            name: "H".into(), domain: vec![Width::B8], codomain: Width::B1, injective: true,
        }]));
        let first = entropy("rng", EntropyCoupling::Independent);
        let base = prove_lemma(&lemma("rigid sample", sample("rng", 0), sample("rng", 0), [first])).expect("same event");
        let mut dependent = lemma("conflicting sample", sample("rng", 0), sample("rng", 0),
            [entropy("rng", EntropyCoupling::Coupled(ChannelId(1)))]);
        dependent.dependencies.push(base);
        invalid(dependent);
    }

    #[test]
    fn nullary_function_and_variable_use_different_namespaces() {
        let constant = TheoremExpr::ApplyPure { function: "x".into(), args: Vec::new() };
        let declaration = Abstraction::PureFunction { name: "x".into(), domain: Vec::new(), codomain: Width::B1, injective: false };
        refuted(&lemma("distinct symbols", constant, var("x"), [declaration]));
    }
}
