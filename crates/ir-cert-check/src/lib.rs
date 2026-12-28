//! Independent, raw VC-fragment checker. No claim about IR translation, machine
//! semantics, or a solver's normalization follows from acceptance.
#![forbid(unsafe_code)]

pub mod budget;
pub mod context;
pub mod error;
pub mod judgment;
pub mod syntax;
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
pub struct ExpectedProblem<'a> {
    pub declarations: &'a [Declaration],
    pub expressions: &'a [Expr],
    pub contexts: &'a [ContextNode],
    pub conclusion: &'a Judgment,
}

/// Constructed only after both exact statement matching and logical checking.
#[derive(Debug)]
pub struct VerifiedSummary {
    conclusion: Judgment,
    budget: CheckerBudget,
}

impl VerifiedSummary {
    pub fn conclusion(&self) -> &Judgment {
        &self.conclusion
    }

    pub fn budget(&self) -> &CheckerBudget {
        &self.budget
    }
}

pub fn verify(
    expected: &ExpectedProblem<'_>,
    certificate: &[u8],
    limits: CheckerLimits,
) -> Result<VerifiedSummary, CheckError> {
    let mut budget = CheckerBudget::new(limits);
    let mut decoded = wire::decode(certificate, &mut budget)?;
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
    let root = decoded
        .proofs
        .pop()
        .ok_or_else(|| at.malformed("missing proof root"))?;
    Ok(VerifiedSummary {
        conclusion: root.conclusion,
        budget,
    })
}
