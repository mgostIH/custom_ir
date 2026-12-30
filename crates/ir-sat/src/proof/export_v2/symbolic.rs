//! Untrusted original-IR and raw-sequent elaboration for the symbolic profile.
//! There are two separate products: caller-owned expected bytes, frozen before
//! discharge, and proof bytes. No live solver identity is serialized.
use crate::proof as p;
use ir_cert_check as k;
use k::induction as i;
use k::machine as m;
use k::theorem_v3::{Artifact, Evidence, Goal, Problem};
use k::wire::theorem_v3 as wire;
use k::{
    CheckerBudget, CheckerLimits, ContextId, ContextNode, DeclId as D, Declaration, Expr,
    ExprId as X, Judgment as J, Op, Ownership, ProofId, ProofNode, Rule, Sort,
};
use p::{Error, RawExprArena, RawKind, RawOp, RawSort};
use sat_smt::{BvVal, Term, Terms};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::num::NonZeroU16;

mod calls;
mod dag;
mod evidence;
mod fixed;
mod fold;
mod logic;
mod original;
mod procedure;
mod segment;
mod specialize;
pub use fixed::{FixedImage, RawMemory, fixed};
mod standalone;

pub use evidence::{RawPacket, equation, obligations};
pub use k::theorem_v3::PROFILE;
pub use logic::WitnessValue;
pub use procedure::{procedure, raw_procedure, simulation};
pub use sat_smt::proof::LratProfile;
pub use standalone::Standalone;

#[derive(Debug)]
pub struct Packet {
    pub expected: Vec<u8>,
    pub certificate: Vec<u8>,
}

type Result<T, E = Error> = std::result::Result<T, E>;
fn invalid(why: impl std::fmt::Debug) -> Error {
    Error::Unsupported(format!("symbolic export: {why:?}"))
}
fn bv(w: u16) -> Sort {
    Sort::Bv(NonZeroU16::new(w).expect("nonzero width"))
}
fn profile(mode: LratProfile) -> k::slr1::LratProfile {
    match mode {
        LratProfile::RupOnly => k::slr1::LratProfile::RupOnly,
        LratProfile::RupRat => k::slr1::LratProfile::RupRat,
    }
}

struct Dag {
    nodes: Vec<Expr>,
    decl: Vec<Declaration>,
    vars: Vec<X>,
    intern: HashMap<Expr, X>,
    proofs: Vec<ProofNode>,
    proved: HashMap<X, ProofId>,
    folded: HashMap<X, (X, Option<ProofId>)>,
    reflexive: HashMap<X, ProofId>,
    stores: std::collections::VecDeque<(X, Vec<X>)>,
    mode: LratProfile,
    faults: Vec<m::FaultProof>,
    affine_budget: CheckerBudget,
}

struct Statement {
    problem: Problem,
    namespaces: Vec<u32>,
    machines: Vec<m::MachineContract>,
    contracts: Vec<i::Contract>,
    expected: Vec<u8>,
}
impl Dag {
    fn new(mode: LratProfile) -> Self {
        Self {
            nodes: vec![],
            decl: vec![],
            vars: vec![],
            intern: HashMap::new(),
            proofs: vec![],
            proved: HashMap::new(),
            folded: HashMap::new(),
            reflexive: HashMap::new(),
            stores: std::collections::VecDeque::new(),
            mode,
            faults: vec![],
            // Cumulative, including failed proposals, at the same bounds
            // as the standalone replay process.
            affine_budget: CheckerBudget::new(CheckerLimits {
                max_declarations: 1_000_000,
                max_expressions: 4_000_000,
                max_work: (1usize << 30).saturating_mul(256),
                max_allocated_bytes: (1usize << 30).saturating_mul(512),
                ..CheckerLimits::default()
            }),
        }
    }
    fn freeze(
        &self,
        goal: Goal,
        subjects: Vec<i::Procedure>,
        namespaces: Vec<u32>,
        machines: Vec<m::MachineContract>,
        contracts: Vec<i::Contract>,
    ) -> Result<Statement> {
        let problem = Problem {
            declarations: self.decl.clone(),
            expressions: self.nodes.clone(),
            subjects,
            goal,
        };
        let expected = wire::encode_problem(
            &problem,
            &namespaces,
            &machines,
            &contracts,
            profile(self.mode),
        )
        .map_err(invalid)?;
        Ok(Statement {
            problem,
            namespaces,
            machines,
            contracts,
            expected,
        })
    }
    fn mathematical(&self, left: X, right: X) -> Result<Statement> {
        self.freeze(
            Goal::Equation { left, right },
            vec![],
            vec![],
            vec![],
            vec![],
        )
    }
    fn package(
        mut self,
        s: Statement,
        inductions: Vec<i::Induction>,
        derivations: Vec<i::Derivation>,
        equation: Option<ProofId>,
    ) -> Result<Packet> {
        let proof_declarations = self.decl.split_off(s.problem.declarations.len());
        let extension = self.nodes.split_off(s.problem.expressions.len());
        let theorem = k::theorem_v2::Artifact {
            problem: s.problem,
            extension,
            contexts: vec![ContextNode::Root],
            proofs: self.proofs,
            inductions,
            equation,
        };
        let a = Artifact {
            theorem,
            image_namespaces: s.namespaces,
            machines: s.machines,
            contracts: s.contracts,
            derivations,
            product: None,
            faults: self.faults,
            lrat_profile: profile(self.mode),
            proof_declarations,
        };
        Ok(Packet {
            expected: s.expected,
            certificate: wire::encode(&a).map_err(invalid)?,
        })
    }
}
