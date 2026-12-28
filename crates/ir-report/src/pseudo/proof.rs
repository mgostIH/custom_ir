//! Proof outcomes, not rewrite permissions. In particular neither an annotation
//! nor a failed proof search supplies a concrete counterexample.
use ir_core::{
    ast::{Bits, Operand, Term},
    verified::DefSite,
};

use super::{
    DecompFunc, DecompSubject, EditError, FunctionProofs, ProofAuthority, ProofCompleteness,
    ProofSource, ProofValidity,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BranchArm {
    Then,
    Else,
}

/// Replay of a claim that one arm of the entry branch is unreachable. The
/// verifier accepts only a concrete entry predicate after total, pure work.
/// More general machine counterexamples belong to the SDK execution engine.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BranchWitness {
    subject: DecompSubject,
    arguments: Vec<Bits>,
    claimed_unreachable: BranchArm,
}

impl BranchWitness {
    pub fn arguments(&self) -> &[Bits] {
        &self.arguments
    }
    pub fn arm(&self) -> BranchArm {
        self.claimed_unreachable
    }

    pub fn replay(&self, function: &DecompFunc) -> bool {
        let body = function.body().function();
        if self.subject != *function.subject()
            || body.params.len() != self.arguments.len()
            || body
                .params
                .iter()
                .zip(&self.arguments)
                .any(|(param, arg)| param.width != arg.width())
        {
            return false;
        }
        let Some(entry) = body.blocks.first() else {
            return false;
        };
        let Term::BranchIf { cond, .. } = &entry.term else {
            return false;
        };
        if entry.insts.iter().any(|i| !i.op.is_total_pure()) {
            return false;
        }
        let value = match cond {
            Operand::Imm(bits) => bits,
            Operand::Value(id) => {
                if function.body().verified().value_def(*id).map(|d| d.site)
                    != Some(DefSite::FunctionParam)
                {
                    return false;
                }
                let Some(i) = body.params.iter().position(|p| p.id == *id) else {
                    return false;
                };
                &self.arguments[i]
            }
        };
        (value.low_u64() == 1) == (self.claimed_unreachable == BranchArm::Then)
    }
}

/// Execution of a bounded proof search, independent of coverage, validity,
/// and whether the search proved any facts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofRun {
    Complete,
    Skipped,
    Interrupted,
}

impl ProofRun {
    pub(super) const fn label(self) -> &'static str {
        match self {
            Self::Complete => "complete",
            Self::Skipped => "skipped",
            Self::Interrupted => "interrupted",
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum ProofStatus {
    #[default]
    Unattempted,
    Incomplete {
        reason: String,
    },
    Proved,
    Conditional {
        premises: Vec<String>,
    },
    Disproven(Box<BranchWitness>),
}

impl FunctionProofs {
    /// A receipt can weaken its enclosing evidence, never strengthen it.
    /// Keep completeness independent of assumptions: a successful bounded
    /// search may be both partial and conditional.
    pub(super) fn effective_authority(&self) -> std::borrow::Cow<'_, ProofAuthority> {
        use std::borrow::Cow;
        let mut result = Cow::Borrowed(&self.authority);
        for receipt in &self.site_receipts {
            match receipt.completeness {
                ProofCompleteness::Unknown => {
                    result.to_mut().completeness = ProofCompleteness::Unknown
                }
                ProofCompleteness::Partial
                    if result.completeness == ProofCompleteness::Complete =>
                {
                    result.to_mut().completeness = ProofCompleteness::Partial;
                }
                ProofCompleteness::Complete | ProofCompleteness::Partial => {}
            }
            if receipt.source != ProofSource::SatSmt
                || receipt.validity == ProofValidity::Unverified
                || receipt.original_used
            {
                result.to_mut().validity = ProofValidity::Unverified;
            } else if receipt.validity == ProofValidity::Conditional
                && result.validity == ProofValidity::Valid
            {
                result.to_mut().validity = ProofValidity::Conditional;
            }
            for premise in &receipt.premises {
                if !result.premises.contains(premise) {
                    result.to_mut().premises.push(premise.clone());
                }
            }
        }
        if !result.premises.is_empty() && result.validity == ProofValidity::Valid {
            result.to_mut().validity = ProofValidity::Conditional;
        }
        result
    }
}

impl ProofStatus {
    pub fn label(&self) -> &'static str {
        match self {
            Self::Unattempted => "Unattempted",
            Self::Incomplete { .. } => "Incomplete",
            Self::Proved => "Proved",
            Self::Conditional { .. } => "Conditional",
            Self::Disproven(_) => "Disproven",
        }
    }

    pub(super) fn for_report(facts: Option<&FunctionProofs>, fallback_run: Option<&ProofAuthority>) -> Self {
        if fallback_run.is_some() {
            return Self::Incomplete { reason: "strict fallback; no proof substitutions applied".into() };
        }
        Self::from_facts(facts)
    }

    pub(super) fn from_facts(facts: Option<&FunctionProofs>) -> Self {
        let Some(facts) = facts else {
            return Self::Unattempted;
        };
        let authority = facts.effective_authority();
        if !authority.is_verified_sat() {
            return Self::Incomplete {
                reason: "unverified proof or site receipt".into(),
            };
        }
        if authority.completeness != ProofCompleteness::Complete
            || (facts.branches.is_empty()
                && facts.constants.is_empty()
                && facts.site_receipts.is_empty())
        {
            return Self::Incomplete {
                reason: authority
                    .scope
                    .clone()
                    .unwrap_or_else(|| "no complete certificate".into()),
            };
        }
        if authority.validity == ProofValidity::Conditional {
            Self::Conditional {
                premises: authority.premises.clone(),
            }
        } else {
            Self::Proved
        }
    }
}

impl DecompFunc {
    /// A replayed observation refutes one entry-edge exclusion, never suppresses a site.
    pub fn disprove_entry_exclusion(
        &mut self,
        arm: BranchArm,
        arguments: Vec<Bits>,
    ) -> Result<(), EditError> {
        let witness = BranchWitness {
            subject: self.subject.clone(),
            arguments,
            claimed_unreachable: arm,
        };
        if !witness.replay(self) {
            return Err(EditError::InvalidWitness);
        }
        self.status = ProofStatus::Disproven(Box::new(witness));
        Ok(())
    }
}
