//! Independent raw VC checker and a separate, original-IR-bound theorem profile.
//! Core VC acceptance alone makes no claim about IR translation or lifting.
#![forbid(unsafe_code)]

pub mod array;
mod bitvec;
pub mod budget;
pub mod call;
pub mod circuit;
pub mod context;
pub mod error;
pub mod exchange;
pub mod gf2;
pub mod induction;
pub mod judgment;
pub mod lrat;
pub mod machine;
pub mod modular;
pub mod monitor;
mod scalar;
mod sha256;
pub mod slr1;
pub mod syntax;
pub mod theorem_v2;
pub mod theorem_v3;
pub mod wire;

pub use budget::{CheckerBudget, CheckerLimits};
pub use context::{ContextId, ContextNode, ContextTree};
pub use error::{CheckError, ErrorKind, ErrorLocation, Section};
pub use judgment::{Judgment, JudgmentChecker, ProofId, ProofNode, Rule};
pub use syntax::{
    CheckedBitVector, DeclId, Declaration, Expr, ExprId, Op, Ownership, Sort, TypedDag,
};

/// Untrusted, dense zero-based tables. The last proof is the only root.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Certificate {
    pub declarations: Vec<Declaration>,
    pub expressions: Vec<Expr>,
    pub contexts: Vec<ContextNode>,
    pub proofs: Vec<ProofNode>,
}

/// Supplied independently by the caller. In the core profile the exact raw
/// arena and lexical environment give meaning to the conclusion's numeric IDs.
/// Neither a detached ID nor the certificate's own root specifies the problem.
#[derive(Debug)]
pub struct ExpectedProblem<'a> {
    pub declarations: &'a [Declaration],
    pub expressions: &'a [Expr],
    pub contexts: &'a [ContextNode],
    pub conclusion: &'a Judgment,
}

/// Constructed only after both exact statement matching and logical checking.
#[derive(Debug)]
pub struct VerifiedSummary<'a> {
    expected: &'a ExpectedProblem<'a>,
    budget: CheckerBudget,
}

impl VerifiedSummary<'_> {
    pub fn problem(&self) -> &ExpectedProblem<'_> {
        self.expected
    }

    pub fn conclusion(&self) -> &Judgment {
        self.expected.conclusion
    }

    pub fn budget(&self) -> &CheckerBudget {
        &self.budget
    }
}

pub fn verify<'a>(
    expected: &'a ExpectedProblem<'a>,
    certificate: &[u8],
    limits: CheckerLimits,
) -> Result<VerifiedSummary<'a>, CheckError> {
    let mut budget = CheckerBudget::new(limits);
    let decoded = wire::decode(certificate, &mut budget)?;
    let at = ErrorLocation::new(Section::Statement);
    if decoded.declarations != expected.declarations
        || decoded.expressions != expected.expressions
        || decoded.contexts != expected.contexts
        || decoded.proofs.last().map(|p| &p.conclusion) != Some(expected.conclusion)
    {
        return Err(at.error(
            ErrorKind::ExpectedMismatch,
            "arena, context or root differs",
        ));
    }
    if let Err(error) = JudgmentChecker::check(&decoded, &mut budget) {
        // Only a counterexample to the externally matched root refutes the
        // claim. A satisfiable intermediate reduction says nothing about it.
        if error.kind == ErrorKind::InvalidRule
            && error.location.step == Some(decoded.proofs.len() - 1)
            && let Judgment::Refutation { formula } = *expected.conclusion
            && decoded.expressions[formula.0 as usize].op == Op::Bool(true)
        {
            return Err(error
                .location
                .error(ErrorKind::MathematicallyFalse, "true is satisfiable"));
        }
        return Err(error);
    }
    Ok(VerifiedSummary { expected, budget })
}
