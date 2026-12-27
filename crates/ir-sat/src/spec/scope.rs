//! Descriptive proof metadata, never a proof token. Termination, environment
//! premises and the fixed AAPCS entry domain are independent axes.
use super::{BinaryExit, Certificate, Contract, WordInit};
use crate::receipt::{
    ExactMethod, MachineKind, Plan, PremiseId, Refusal, Termination, wire::RegisterInit,
};
use ir_core::{ast::RegId, provenance::Address};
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
        let BinaryExit::Indirect(_) = contract.binary_exit else {
            return Self::Contract;
        };
        let machine = contract
            .machine
            .as_ref()
            .map_or(MachineKind::GbaAapcs, |p| p.machine());
        Self::indirect(machine, |r| {
            contract
                .registers
                .get(&r)
                .and_then(WordInit::fixed_bits)
                .is_some()
        })
    }

    fn indirect(machine: MachineKind, fixed: impl FnMut(RegId) -> bool) -> Self {
        use arch_common::registers::gba::{LR, SP};
        if machine == MachineKind::GbaAapcs && [SP, LR].into_iter().all(fixed) {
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

    /// Read all axes from the same checked root. The admitted claim's wire
    /// domain must encode singletons as `Fixed`, regardless of caller spelling.
    pub fn admitted(plan: &Plan, at: Address) -> Result<Self, Refusal> {
        let proof = plan.receipt(at).ok_or(Refusal::UnavailableProof)?;
        let (_, domain) = plan.contract(at).ok_or(Refusal::BodyMismatch)?;
        let entry = if domain.target.is_some() {
            let program = plan.program(at).ok_or(Refusal::BodyMismatch)?;
            EntryScope::indirect(program.machine(), |r| {
                domain
                    .registers
                    .iter()
                    .any(|d| d.reg == r && matches!(d.init, RegisterInit::Fixed { .. }))
            })
        } else {
            EntryScope::Contract
        };
        Ok(Self {
            method: proof.method(),
            termination: proof.statement().claim().exits.termination,
            premises: proof.premises().clone(),
            entry,
        })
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
