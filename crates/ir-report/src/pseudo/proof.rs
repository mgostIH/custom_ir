//! Proof outcomes, not rewrite permissions. In particular neither an annotation
//! nor a failed proof search supplies a concrete counterexample.
use ir_core::{
    ast::{Bits, Operand, Term},
    verified::DefSite,
};

use super::{
    DecompFunc, DecompSubject, EditError, ProofCompleteness, ProofValidity, plan::PseudoPlan,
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
        let entry = &body.blocks[0];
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

    pub(super) fn from_plan(plan: &PseudoPlan<'_>) -> Self {
        Self::from_facts(plan.sat_proofs())
    }

    pub(super) fn from_facts(facts: Option<&super::FunctionProofs>) -> Self {
        let Some(facts) = facts else {
            return Self::Unattempted;
        };
        let authority = &facts.authority;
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
        if authority.validity == ProofValidity::Conditional || !authority.premises.is_empty() {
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
