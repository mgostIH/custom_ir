//! Universal equations over typed environmental premises. Each side is one run;
//! evaluating a sample consumes the next draw, even at the same syntactic site.
use crate::{
    Certificate, InconclusiveReason,
    receipt::{
        self, AbstractCountermodel, AbstractReason, AdditionalAxiom, Axiom, ClaimTag, Dependency,
        EntropySource, EntropyStatus, EquationProof, Key, PremiseId, SymbolId, environment::Stream,
    },
    word,
};
use ir_core::ast::{Bits, Width};
use sat_smt::{FunId, Model, Reason, SolveResult, Solver, Sort, Term, UnsatCert};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap},
    sync::Arc,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TheoremExpr {
    Var(String, Width),
    Const(Bits),
    ApplyPure {
        function: SymbolId,
        args: Vec<TheoremExpr>,
    },
    SampleEntropy(SymbolId),
    /// Evaluate the first expression for its draws and return the second value.
    Then(Box<TheoremExpr>, Box<TheoremExpr>),
    Eq(Box<TheoremExpr>, Box<TheoremExpr>),
}
#[derive(Clone, Debug)]
pub struct TheoremSubject {
    pub name: String,
    pub lhs: TheoremExpr,
    pub rhs: TheoremExpr,
    pub assumptions: Vec<Axiom>,
    pub additional: BTreeSet<AdditionalAxiom>,
}
#[derive(Clone, Debug)]
pub struct Lemma {
    pub name: String,
    pub statement: TheoremSubject,
    pub dependencies: Vec<ProvedLemma>,
}

/// A checked universal equality and the full set of premises under which it holds.
///
/// ```compile_fail
/// use ir_sat::theorem::{ProvedLemma, TheoremSubject};
/// fn forge(mut lemma: ProvedLemma, statement: TheoremSubject) -> ProvedLemma {
///     lemma.statement = statement;
///     lemma
/// }
/// ```
#[derive(Clone, Debug)]
pub struct ProvedLemma {
    name: String,
    statement: TheoremSubject,
    certificate: Certificate,
    declarations: BTreeMap<PremiseId, Axiom>,
    additional: BTreeSet<AdditionalAxiom>,
    edge: Dependency,
    proof: Arc<EquationProof>,
    dependencies: Arc<[ProvedLemma]>,
}
impl ProvedLemma {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn statement(&self) -> &TheoremSubject {
        &self.statement
    }
    pub fn certificate(&self) -> &Certificate {
        &self.certificate
    }
    pub fn assumptions(&self) -> &BTreeSet<PremiseId> {
        self.proof.premises()
    }
    pub fn evidence(&self) -> &EquationProof {
        &self.proof
    }
    pub fn dependencies(&self) -> &[ProvedLemma] {
        &self.dependencies
    }
}

#[derive(Debug)]
pub enum TheoremFailure {
    Abstract(AbstractCountermodel),
    Inconclusive(InconclusiveReason),
}

pub fn prove_lemma(lemma: &Lemma) -> Result<ProvedLemma, TheoremFailure> {
    let mut declarations: BTreeMap<_, _> = lemma
        .statement
        .assumptions
        .iter()
        .map(|a| (PremiseId::declaration(a), a.clone()))
        .collect();
    let mut additional = lemma.statement.additional.clone();
    for child in &lemma.dependencies {
        declarations.extend(child.declarations.iter().map(|(&id, a)| (id, a.clone())));
        additional.extend(&child.additional);
    }
    let premises: BTreeSet<_> = declarations
        .keys()
        .copied()
        .chain(additional.iter().copied().map(PremiseId::additional))
        .collect();
    let mut proof = Encoding::new(&declarations, &additional)?;
    let goal = proof.lower_subject(&lemma.statement, &Bindings::new())?;
    let (subject, claim) = receipt::equation_keys(
        &proof.query(goal),
        &premises.iter().map(|p| p.key()).collect::<Vec<_>>(),
    );
    let goal_nodes = proof.nodes.len();
    for dependency in &lemma.dependencies {
        proof.instantiate(&dependency.statement, goal_nodes)?;
    }
    let equal = proof.equal(goal)?;
    let mismatch = proof.solver.not(equal);
    proof.solver.assert(mismatch);
    let certificate = match proof.solver.check_sat() {
        SolveResult::Unsat(UnsatCert::SmtUnsat) => Certificate::SmtUnsat,
        SolveResult::Unsat(UnsatCert::Exhaustive { domain_size }) => {
            match u64::try_from(domain_size) {
                Ok(cases) => Certificate::Exhaustive { cases },
                Err(_) => {
                    return Err(unsupported(
                        "exhaustive certificate case count is out of range",
                    ));
                }
            }
        }
        SolveResult::Sat(model) => return Err(proof.counterexample(goal, &model, claim)),
        SolveResult::Unknown(
            Reason::TickLimit | Reason::RefinementLimit | Reason::GateLimit | Reason::TermLimit,
        ) => {
            return Err(TheoremFailure::Inconclusive(
                InconclusiveReason::SolverBudget,
            ));
        }
        SolveResult::Unknown(Reason::Incomplete(reason) | Reason::Internal(reason)) => {
            return Err(unsupported(reason));
        }
    };
    drop(proof);
    let cases = match &certificate {
        Certificate::Exhaustive { cases } => Some(*cases),
        Certificate::SmtUnsat => None,
        Certificate::Drat(_) | Certificate::Inductive => unreachable!("equation methods"),
    };
    let proof = Arc::new(EquationProof::checked(
        claim,
        lemma.dependencies.iter().map(|p| p.edge).collect(),
        premises,
        cases,
    ));
    Ok(ProvedLemma {
        name: lemma.name.clone(),
        statement: lemma.statement.clone(),
        certificate,
        declarations,
        additional,
        edge: Dependency {
            subject,
            claim,
            proof: proof.root(),
            site: None,
        },
        proof,
        dependencies: lemma.dependencies.clone().into(),
    })
}

fn unsupported(reason: impl Into<String>) -> TheoremFailure {
    TheoremFailure::Inconclusive(InconclusiveReason::UnsupportedOp(reason.into()))
}

fn sort(width: Width) -> Sort {
    Sort::BitVec(u32::from(width.bits()))
}

// A node index also names its candidate value in the replay witness.
type Id = u16;
type Bindings<'a> = BTreeMap<(&'a str, Width), Id>;

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Input<'a> {
    Var(&'a str, Width),
    Draw(Stream, usize),
    Nullary(SymbolId),
}

struct Function<'a> {
    domain: &'a [Width],
    codomain: Width,
    symbol: Option<FunId>,
    inverses: Vec<FunId>,
}

enum Eval<'a> {
    Input(Input<'a>),
    Const(&'a Bits),
    Apply { function: SymbolId, args: Vec<Id> },
    Eq([Id; 2]),
}

struct Node<'a> {
    term: Term,
    eval: Eval<'a>,
}

struct Encoding<'a> {
    solver: Solver,
    functions: BTreeMap<SymbolId, Function<'a>>,
    entropy: BTreeMap<SymbolId, &'a EntropySource>,
    draws: BTreeMap<Stream, usize>,
    run: usize,
    inputs: BTreeMap<Input<'a>, Id>,
    applications: BTreeMap<Term, Id>,
    nodes: Vec<Node<'a>>,
    premises: BTreeMap<Term, [Id; 2]>,
}

impl<'a> Encoding<'a> {
    fn new(
        declarations: &'a BTreeMap<PremiseId, Axiom>,
        additional: &BTreeSet<AdditionalAxiom>,
    ) -> Result<Self, TheoremFailure> {
        let mut solver = Solver::new();
        let mut functions = BTreeMap::new();
        let mut entropy = BTreeMap::new();
        let mut channels = BTreeMap::new();
        let mut ids = BTreeSet::new();
        for (index, a) in declarations.values().enumerate() {
            let id = match a {
                Axiom::Pure(f) => f.id,
                Axiom::Entropy(e) => e.id,
                Axiom::External(t) => t.id,
                Axiom::ConditionalDispatch(d) => d.id,
            };
            if !ids.insert(id) {
                return Err(unsupported("conflicting symbol signatures"));
            }
            match a {
                Axiom::Pure(f) => {
                    let [codomain] = *f.results else {
                        return Err(unsupported("expected a scalar function"));
                    };
                    let domain = &*f.arguments;
                    let injective = additional.contains(&AdditionalAxiom::Injective(id));
                    if injective
                        && domain
                            .iter()
                            .try_fold(codomain.bits(), |bits, w| bits.checked_sub(w.bits()))
                            .is_none()
                    {
                        return Err(unsupported("injective function domain exceeds codomain"));
                    }
                    let symbol = (!domain.is_empty()).then(|| {
                        solver.declare_fun(
                            &format!("uf{index}"),
                            &domain.iter().copied().map(sort).collect::<Vec<_>>(),
                            sort(codomain),
                        )
                    });
                    let inverses = if injective {
                        domain
                            .iter()
                            .enumerate()
                            .map(|(i, &w)| {
                                solver.declare_fun(
                                    &format!("inverse{index}_{i}"),
                                    &[sort(codomain)],
                                    sort(w),
                                )
                            })
                            .collect()
                    } else {
                        vec![]
                    };
                    functions.insert(
                        id,
                        Function {
                            domain,
                            codomain,
                            symbol,
                            inverses,
                        },
                    );
                }
                Axiom::Entropy(e) => {
                    if e.status != EntropyStatus::AlwaysValue {
                        return Err(unsupported(
                            "status-bearing entropy needs a verified host rule",
                        ));
                    }
                    if let receipt::Coupling::SharedChannel(c) = e.coupling
                        && channels
                            .insert(c.0, e.width)
                            .is_some_and(|prior| prior != e.width)
                    {
                        return Err(unsupported("conflicting channel widths"));
                    }
                    entropy.insert(id, e);
                }
                Axiom::External(t) => t.effects.validate(false).map_err(unsupported)?,
                Axiom::ConditionalDispatch(_) => {
                    return Err(unsupported("conditional dispatch premise is not supported in theorem checker"));
                }
            }
        }
        for AdditionalAxiom::Injective(id) in additional {
            if !functions.contains_key(id) {
                return Err(unsupported("injectivity requires a declared pure symbol"));
            }
        }
        Ok(Self {
            solver,
            functions,
            entropy,
            inputs: BTreeMap::new(),
            applications: BTreeMap::new(),
            nodes: vec![],
            premises: BTreeMap::new(),
            draws: BTreeMap::new(),
            run: 0,
        })
    }

    fn query(&self, goal: [Id; 2]) -> Vec<u8> {
        let mut out = Vec::new();
        for node in &self.nodes {
            out.extend(self.solver.width(node.term).to_le_bytes());
            match &node.eval {
                Eval::Input(Input::Var(..)) => out.push(0), // alpha-normalized by the node index
                Eval::Input(Input::Nullary(id)) => {
                    out.push(1);
                    out.extend(id.key().bytes());
                }
                Eval::Input(Input::Draw(stream, n)) => {
                    match stream {
                        Stream::Independent(run, id) => {
                            out.push(2);
                            out.push(*run as u8);
                            out.extend(id.key().bytes());
                        }
                        Stream::Shared(c) => {
                            out.push(3);
                            out.extend(c.to_le_bytes());
                        }
                    }
                    out.extend((*n as u64).to_le_bytes());
                }
                Eval::Const(v) => {
                    out.push(4);
                    let bytes = v.to_le_bytes();
                    out.extend((bytes.len() as u64).to_le_bytes());
                    out.extend(bytes);
                }
                Eval::Apply { function, args } => {
                    out.push(5);
                    out.extend(function.key().bytes());
                    out.extend((args.len() as u64).to_le_bytes());
                    for id in args {
                        out.extend(id.to_le_bytes());
                    }
                }
                Eval::Eq(ids) => {
                    out.push(6);
                    for id in ids {
                        out.extend(id.to_le_bytes());
                    }
                }
            }
        }
        for id in goal {
            out.extend(id.to_le_bytes());
        }
        out
    }

    fn node(&self, id: Id) -> &Node<'a> {
        &self.nodes[usize::from(id)]
    }

    fn push(&mut self, term: Term, eval: Eval<'a>) -> Result<Id, TheoremFailure> {
        let id = Id::try_from(self.nodes.len())
            .map_err(|_| TheoremFailure::Inconclusive(InconclusiveReason::SolverBudget))?;
        self.nodes.push(Node { term, eval });
        Ok(id)
    }

    fn input(&mut self, key: Input<'a>, width: Width) -> Result<Id, TheoremFailure> {
        if let Some(&known) = self.inputs.get(&key) {
            return Ok(known);
        }
        let term = self.fresh(width);
        let node = self.push(term, Eval::Input(key))?;
        self.inputs.insert(key, node);
        Ok(node)
    }

    fn fresh(&mut self, width: Width) -> Term {
        self.solver
            .declare_bv(&self.nodes.len().to_string(), width.bits().into())
    }

    fn lower_subject(
        &mut self,
        subject: &'a TheoremSubject,
        bindings: &Bindings<'a>,
    ) -> Result<[Id; 2], TheoremFailure> {
        self.draws.clear();
        self.run = 0;
        let left = self.lower(&subject.lhs, bindings)?;
        self.draws.clear();
        self.run = 1;
        let right = self.lower(&subject.rhs, bindings)?;
        Ok([left, right])
    }

    fn lower(
        &mut self,
        expr: &'a TheoremExpr,
        bindings: &Bindings<'a>,
    ) -> Result<Id, TheoremFailure> {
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
                let args = args
                    .iter()
                    .map(|arg| self.lower(arg, bindings))
                    .collect::<Result<_, _>>()?;
                self.apply(*function, args)
            }
            TheoremExpr::SampleEntropy(source) => {
                let e = self
                    .entropy
                    .get(source)
                    .ok_or_else(|| unsupported("undeclared entropy source"))?;
                let stream = Stream::new(self.run, *source, e.coupling);
                let cursor = self.draws.entry(stream).or_default();
                let key = Input::Draw(stream, *cursor);
                *cursor += 1;
                self.input(key, e.width)
            }
            TheoremExpr::Then(a, b) => {
                self.lower(a, bindings)?;
                self.lower(b, bindings)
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

    fn equal(&mut self, [a, b]: [Id; 2]) -> Result<Term, TheoremFailure> {
        let (a, b) = (self.node(a).term, self.node(b).term);
        if self.solver.sort(a) != self.solver.sort(b) {
            return Err(unsupported("equality operands have different widths"));
        }
        Ok(self.solver.eq(a, b))
    }

    fn apply(&mut self, name: SymbolId, args: Vec<Id>) -> Result<Id, TheoremFailure> {
        let f = self
            .functions
            .get(&name)
            .ok_or_else(|| unsupported(format!("undeclared pure function {name:?}")))?;
        if args.len() != f.domain.len()
            || args
                .iter()
                .zip(f.domain)
                .any(|(&id, &w)| self.solver.sort(self.node(id).term) != sort(w))
        {
            return Err(unsupported(format!(
                "incorrect argument sorts for {name:?}"
            )));
        }
        let Some(symbol) = f.symbol else {
            return self.input(Input::Nullary(name), f.codomain);
        };
        let terms: Vec<_> = args.iter().map(|&id| self.node(id).term).collect();
        let term = self.solver.apply(symbol, &terms);
        if let Some(&id) = self.applications.get(&term) {
            return Ok(id);
        }
        for (&inverse, arg) in f.inverses.iter().zip(terms) {
            let recovered = self.solver.apply(inverse, &[term]);
            let equal = self.solver.eq(recovered, arg);
            self.solver.assert(equal);
        }
        let id = self.push(
            term,
            Eval::Apply {
                function: name,
                args,
            },
        )?;
        self.applications.insert(term, id);
        Ok(id)
    }

    fn instantiate(
        &mut self,
        subject: &'a TheoremSubject,
        goal_nodes: usize,
    ) -> Result<(), TheoremFailure> {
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
            (TheoremExpr::Var(name, width), _) => {
                self.solver.sort(node.term) == sort(*width)
                    && self
                        .node(*bindings.entry((name, *width)).or_insert(id))
                        .term
                        == node.term
            }
            (TheoremExpr::Const(a), Eval::Const(b)) => a == *b,
            (
                TheoremExpr::ApplyPure { function, args },
                Eval::Apply {
                    function: name,
                    args: ids,
                },
            ) => {
                function == name
                    && args.len() == ids.len()
                    && args
                        .iter()
                        .zip(ids)
                        .all(|(arg, &id)| self.matches(arg, id, bindings))
            }
            (TheoremExpr::ApplyPure { function, args }, Eval::Input(_)) if args.is_empty() => {
                self.inputs.get(&Input::Nullary(*function)) == Some(&id)
            }
            (TheoremExpr::Eq(a, b), Eval::Eq([x, y])) => {
                self.matches(a, *x, bindings) && self.matches(b, *y, bindings)
            }
            _ => false,
        }
    }

    fn counterexample(
        &self,
        [lhs, rhs]: [Id; 2],
        model: &Model,
        claim: Key<ClaimTag>,
    ) -> TheoremFailure {
        let decode = |term| {
            let value = model
                .eval_bv(&self.solver, term)
                .ok_or("non-bitvector model value")?;
            word::bits_of(&value)
        };
        let candidate = || -> Result<_, String> {
            let mut inputs = BTreeMap::new();
            for (id, node) in self.nodes.iter().enumerate() {
                if matches!(node.eval, Eval::Input(_) | Eval::Apply { .. }) {
                    inputs.insert(id as Id, decode(node.term)?);
                }
            }
            Ok((
                inputs,
                decode(self.node(lhs).term)?,
                decode(self.node(rhs).term)?,
            ))
        };
        let (inputs, expected, observed) = match candidate() {
            Ok(values) => values,
            Err(reason) => {
                return TheoremFailure::Inconclusive(InconclusiveReason::WitnessReplayFailed(
                    reason,
                ));
            }
        };
        let values = match self.replay(&inputs) {
            Ok(v)
                if expected != observed
                    && expected.width() == observed.width()
                    && *v[lhs as usize] == expected
                    && *v[rhs as usize] == observed =>
            {
                v
            }
            Ok(_) => {
                return TheoremFailure::Inconclusive(InconclusiveReason::WitnessReplayFailed(
                    "disagreeing theorem observations".into(),
                ));
            }
            Err(e) => {
                return TheoremFailure::Inconclusive(InconclusiveReason::WitnessReplayFailed(e));
            }
        };
        drop(values);
        let mut reasons = BTreeSet::new();
        if !self.functions.is_empty() {
            reasons.insert(AbstractReason::Uninterpreted);
        }
        if !self.entropy.is_empty() {
            reasons.insert(AbstractReason::Entropy);
        }
        if reasons.is_empty() {
            reasons.insert(AbstractReason::Relation);
        }
        TheoremFailure::Abstract(AbstractCountermodel {
            claim,
            reasons,
            assignments: inputs.into_iter().map(|(i, v)| (u32::from(i), v)).collect(),
            ram: None,
        })
    }

    fn replay<'b>(&'b self, inputs: &'b BTreeMap<u16, Bits>) -> Result<Vec<Cow<'b, Bits>>, String> {
        let mut values = Vec::with_capacity(self.nodes.len());
        for (id, node) in self.nodes.iter().enumerate() {
            values.push(match node.eval {
                Eval::Input(_) | Eval::Apply { .. } => {
                    Cow::Borrowed(inputs.get(&(id as Id)).ok_or("missing theorem input")?)
                }
                Eval::Const(bits) => Cow::Borrowed(bits),
                Eval::Eq([a, b]) => Cow::Owned(Bits::from_u64(
                    Width::B1,
                    u64::from(values[usize::from(a)] == values[usize::from(b)]),
                )),
            });
        }
        // Check the concrete finite tables independently of SMT. Every partial
        // injection extends to a total one because the declaration fits.
        let mut forward = HashMap::new();
        let mut reverse = HashMap::new();
        for (id, node) in self.nodes.iter().enumerate() {
            if let Eval::Apply { function, args } = &node.eval {
                let args: Vec<_> = args
                    .iter()
                    .map(|&arg| values[usize::from(arg)].as_ref())
                    .collect();
                let output = values[id].as_ref();
                if !self.functions[function].inverses.is_empty()
                    && reverse.insert((function, output), id).is_some_and(|prior| {
                        let Eval::Apply { args: prior, .. } = &self.nodes[prior].eval else {
                            unreachable!("application table")
                        };
                        prior
                            .iter()
                            .zip(&args)
                            .any(|(&arg, &value)| values[usize::from(arg)].as_ref() != value)
                    })
                {
                    return Err(format!("noninjective replay table for {function:?}"));
                }
                if forward
                    .insert((function, args), output)
                    .is_some_and(|prior| prior != output)
                {
                    return Err(format!("nondeterministic replay table for {function:?}"));
                }
            }
        }
        if self
            .premises
            .values()
            .any(|&[a, b]| values[usize::from(a)] != values[usize::from(b)])
        {
            return Err("replay violates a dependency instance".into());
        }
        Ok(values)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::receipt::{ChannelId, Coupling, PureSymbol, environment};
    fn id(n: u64) -> SymbolId {
        SymbolId::new(1, n)
    }
    fn pure(n: u64, arguments: &[Width]) -> Axiom {
        Axiom::Pure(PureSymbol {
            id: id(n),
            arguments: arguments.into(),
            results: Box::new([Width::B1]),
        })
    }
    fn h(x: TheoremExpr) -> TheoremExpr {
        TheoremExpr::ApplyPure {
            function: id(1),
            args: vec![x],
        }
    }
    fn var(n: &str) -> TheoremExpr {
        TheoremExpr::Var(n.into(), Width::B1)
    }
    fn bit(v: u64) -> TheoremExpr {
        TheoremExpr::Const(Bits::from_u64(Width::B1, v))
    }
    fn eq(a: TheoremExpr, b: TheoremExpr) -> TheoremExpr {
        TheoremExpr::Eq(Box::new(a), Box::new(b))
    }
    fn lemma(lhs: TheoremExpr, rhs: TheoremExpr, assumptions: Vec<Axiom>) -> Lemma {
        Lemma {
            name: "goal".into(),
            statement: TheoremSubject {
                name: "goal".into(),
                lhs,
                rhs,
                assumptions,
                additional: BTreeSet::new(),
            },
            dependencies: vec![],
        }
    }
    fn refuted(l: &Lemma) -> AbstractCountermodel {
        let TheoremFailure::Abstract(m) = prove_lemma(l).expect_err("countermodel") else {
            panic!("expected a finite countermodel")
        };
        m
    }
    fn invalid(l: &Lemma) {
        assert!(matches!(
            prove_lemma(l),
            Err(TheoremFailure::Inconclusive(
                InconclusiveReason::UnsupportedOp(_)
            ))
        ));
    }
    #[test]
    fn collisions_allowed_unless_injectivity_is_a_separate_consistent_premise() {
        let decl = pure(1, &[Width::B1]);
        let mut l = lemma(
            eq(h(var("a")), h(var("b"))),
            eq(var("a"), var("b")),
            vec![decl.clone()],
        );
        assert!(refuted(&l).reasons.contains(&AbstractReason::Uninterpreted));
        let manual = AdditionalAxiom::Injective(id(1));
        l.statement.additional.insert(manual);
        let proved = prove_lemma(&l).expect("injective");
        assert!(matches!(proved.evidence(), EquationProof::Conditional(_)));
        assert_eq!(
            proved.assumptions(),
            &[PremiseId::declaration(&decl), PremiseId::additional(manual)].into()
        );
        let mut goal = lemma(eq(h(bit(0)), h(bit(1))), bit(0), vec![]);
        invalid(&goal);
        goal.dependencies.push(proved.clone());
        let parent = prove_lemma(&goal).expect("instantiated");
        assert_eq!(parent.assumptions(), proved.assumptions());
        let EquationProof::Conditional(e) = parent.evidence() else {
            panic!("promotion")
        };
        assert_eq!(e.dependencies()[0].proof, proved.evidence().root());
        goal.statement.lhs = h(var("x"));
        goal.statement.rhs = h(var("y"));
        refuted(&goal);
        goal.statement.assumptions.push(pure(1, &[Width::B8]));
        invalid(&goal);
        l.statement.assumptions = vec![pure(1, &[Width::B8])];
        invalid(&l);
    }
    #[test]
    fn pure_congruence_and_nullary_namespaces() {
        let f = pure(1, &[Width::B1]);
        prove_lemma(&lemma(h(var("x")), h(var("x")), vec![f.clone()])).expect("congruence");
        let m = refuted(&lemma(h(bit(0)), h(bit(1)), vec![f]));
        assert_ne!(m.assignments[&1], m.assignments[&3]);
        let k = TheoremExpr::ApplyPure {
            function: id(1),
            args: vec![],
        };
        refuted(&lemma(k.clone(), var("x"), vec![pure(1, &[])]));
        prove_lemma(&lemma(k.clone(), k, vec![pure(1, &[])])).expect("one constant");
        assert!(matches!(
            prove_lemma(&lemma(var("x"), var("x"), vec![]))
                .expect("identity")
                .evidence(),
            EquationProof::Closed(_)
        ));
    }
    fn entropy(n: u64, coupling: Coupling) -> Axiom {
        Axiom::Entropy(EntropySource {
            id: id(n),
            width: Width::B1,
            status: EntropyStatus::AlwaysValue,
            coupling,
        })
    }
    fn draw(n: u64) -> TheoremExpr {
        TheoremExpr::SampleEntropy(id(n))
    }
    #[test]
    fn dynamic_visits_and_independent_runs() {
        let e = entropy(2, Coupling::Independent);
        let m = refuted(&lemma(draw(2), draw(2), vec![e.clone()]));
        assert!(m.reasons.contains(&AbstractReason::Entropy));
        assert_ne!(m.assignments[&0], m.assignments[&1]);
        for bit_value in [0, 1] {
            refuted(&lemma(
                eq(draw(2), draw(2)),
                bit(bit_value),
                vec![e.clone()],
            ));
        }
    }
    #[test]
    fn coupled_channels_align_dynamic_ordinals_only() {
        let c = Coupling::SharedChannel(ChannelId(5));
        let ds = vec![entropy(1, c), entropy(2, c)];
        let mut aligned = lemma(eq(draw(1), draw(1)), eq(draw(2), draw(2)), ds.clone());
        let pair = prove_lemma(&aligned).expect("two aligned draws");
        let shifted = TheoremExpr::Then(Box::new(draw(1)), Box::new(draw(1)));
        let m = refuted(&lemma(shifted, draw(2), ds));
        assert_ne!(m.assignments[&0], m.assignments[&1]);
        aligned.statement.assumptions = vec![entropy(1, Coupling::Independent)];
        aligned.dependencies.push(pair);
        invalid(&aligned);
    }
    #[test]
    fn external_frames_are_transitive() {
        let frame = Axiom::External(environment::external(
            id(3),
            [ir_core::ast::RegId(2)],
            [ir_core::ast::RegId(7)],
            Coupling::Independent,
        ));
        let mut child =
            prove_lemma(&lemma(var("x"), var("x"), vec![frame.clone()])).expect("frame");
        for v in [0, 1] {
            let mut l = lemma(bit(v), bit(v), vec![]);
            l.dependencies.push(child);
            child = prove_lemma(&l).expect("composition");
        }
        assert_eq!(
            child.assumptions(),
            &[PremiseId::declaration(&frame)].into()
        );
    }
}
