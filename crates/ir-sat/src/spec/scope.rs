//! Descriptive proof metadata, never a proof token. Termination, environment
//! premises and the fixed AAPCS entry domain are independent axes.
use super::{BinaryExit, Certificate, Contract, WordInit};
use crate::receipt::{Admission, ExactMethod, MachineKind, PremiseId, Termination};
use std::collections::BTreeSet;

impl From<&Certificate> for ExactMethod {
    fn from(certificate: &Certificate) -> Self {
        match certificate {
            Certificate::Drat(_) => Self::ExactSatDrat,
            Certificate::SmtUnsat => Self::ExactSmtUnsat,
            Certificate::Exhaustive { .. } => Self::ExactExhaustive,
            Certificate::Inductive(_) => Self::ExactInductive,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EntryScope {
    Contract,
    FixedStackAndLink,
}

impl EntryScope {
    pub fn of(contract: &Contract) -> Self {
        use arch_common::registers::gba::{LR, SP};
        if matches!(contract.binary_exit, BinaryExit::Indirect(_))
            && contract
                .machine
                .as_ref()
                .is_none_or(|p| p.machine() == MachineKind::GbaAapcs)
            && [SP, LR]
                .into_iter()
                .all(|r| matches!(contract.registers.get(&r), Some(WordInit::Fixed(_))))
        {
            Self::FixedStackAndLink
        } else {
            Self::Contract
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofScope {
    pub method: ExactMethod,
    pub termination: Termination,
    pub premises: BTreeSet<PremiseId>,
    pub entry: EntryScope,
}

impl ProofScope {
    /// A partial callee can make even a non-inductive certificate partial.
    pub fn proved(
        contract: &Contract,
        certificate: &Certificate,
        termination: Termination,
    ) -> Self {
        let partial = contract.calls.as_ref().is_some_and(|calls| calls.partial())
            || matches!(certificate, Certificate::Inductive(proof) if !proof.termination);
        let mut premises = contract.proof_premises();
        if let Some(axioms) = &contract.site_axioms {
            premises.extend(axioms.premises.keys().copied());
        }
        Self {
            method: certificate.into(),
            termination: if partial {
                Termination::Partial
            } else {
                termination
            },
            premises,
            entry: EntryScope::of(contract),
        }
    }

    /// Use the kernel's transitive premise set and checked termination claim.
    pub fn admitted(entry: EntryScope, proof: &Admission) -> Self {
        Self {
            method: proof.method(),
            termination: proof.statement().claim().exits.termination,
            premises: proof.premises().clone(),
            entry,
        }
    }

    pub fn is_total(&self) -> bool {
        self.termination == Termination::Total
    }
    pub fn is_conditional(&self) -> bool {
        !self.premises.is_empty() || self.entry == EntryScope::FixedStackAndLink
    }
    pub fn is_closed_total(&self) -> bool {
        self.is_total() && !self.is_conditional()
    }
}
