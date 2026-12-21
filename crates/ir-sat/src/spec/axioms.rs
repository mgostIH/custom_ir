//! Binary call-site bindings for typed `Axiom` and `ConditionalDispatch` premises.
//!
//! Any verification or comparison that attaches a [`SiteAxiomPlan`] is strictly
//! **Conditional** (never `Closed`) and records every [`PremiseId`] in its output.
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use ir_core::{
    ast::{BlockId, Function, RegId},
    provenance::Address,
};

use crate::{
    receipt::{AbstractReason, Axiom, PremiseId, Program},
    spec::{Certificate, Contract, Counterexample, ExactLimits},
};
use ir_core::ast::Bits;

/// Outcome of an exact proof/comparison with binary call-site `Axiom` /
/// `ConditionalDispatch` bindings.
///
/// Strictly separated from [`super::Verdict`] so an axiom-bound proof can never
/// be mistaken for a `Closed` proof, and an abstract `Entropy` countermodel can
/// never be mistaken for a `ReplayedCounterexample`.
#[derive(Debug)]
pub enum AxiomVerdict {
    /// Proved under the listed premises (always strictly `Conditional`).
    ProvedConditional {
        certificate: Certificate,
        premises: BTreeSet<PremiseId>,
    },
    /// Concrete counterexample reproduced on the real original binary body.
    ReplayedCounterexample(Box<Counterexample>),
    /// Abstract countermodel under opaque/entropy premises (not a replayed run).
    AbstractCountermodel {
        reasons: BTreeSet<AbstractReason>,
        assignments: BTreeMap<String, Bits>,
        dispatched_target: Option<Address>,
    },
}

/// Check `binary` against `spec` under `contract` (which carries optional
/// `site_axioms` on the binary side). Any proof is strictly `Conditional`.
pub fn exact_with_axioms(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
) -> Result<AxiomVerdict, String> {
    super::exact::miter_with_axioms(binary, spec, contract, None, false, limits)
}

/// Compare `left` against `right` using shared `Pure` UFs (keyed by `PremiseId`)
/// and `Entropy` streams (`Independent` per run vs `SharedChannel` across runs).
/// Any proof is strictly `Conditional`.
pub fn compare_with_axioms(
    left: &Function,
    right: &Function,
    left_contract: &Contract,
    right_axioms: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
) -> Result<AxiomVerdict, String> {
    super::exact::miter_with_axioms(left, right, left_contract, right_axioms, true, limits)
}

/// Checked call-site bindings attached to a single lifted program (root entry and
/// any direct callees in its call graph).
#[derive(Clone, Debug, Default)]
pub struct SiteAxiomPlan {
    /// Every premise referenced by `sites` (and any transitive bindings).
    pub premises: BTreeMap<PremiseId, Axiom>,
    /// Call-site bindings keyed by `(owner_entry, block_id)` where `owner_entry` is
    /// `None` for the root function and `Some(addr)` for a child callee.
    pub sites: BTreeMap<(Option<Address>, BlockId), SiteAxiom>,
    /// Real lifted callee bodies used exclusively for concrete
    /// `ReplayedCounterexample` replay (never trusted by the SMT solver).
    pub callee_bodies: BTreeMap<Address, Arc<Function>>,
    /// Resume and return convention for each replayable call, including nested calls.
    pub call_resumes: BTreeMap<(Option<Address>, BlockId), (Address, arch_common::call::ReturnBoundary)>,
}

impl SiteAxiomPlan {
    pub fn is_empty(&self) -> bool {
        self.sites.is_empty() && self.premises.is_empty()
    }

    pub fn premise_ids(&self) -> BTreeSet<PremiseId> {
        self.premises.keys().copied().collect()
    }

    pub fn get(&self, owner: Option<Address>, block: BlockId) -> Option<&SiteAxiom> {
        self.sites.get(&(owner, block))
    }

    /// Check the operational binding against the actual owner, not just the premise hash.
    pub fn check_machine_site(&self, program: &Program, owner: Option<Address>, block: BlockId) -> Result<(), String> {
        let body = program.machine_body().ok_or("expected machine call owner")?;
        let abi = program.stack_abi().ok_or("unknown call ABI")?;
        let call = body.calls.get(&block).ok_or("missing machine call")?;
        let boundary = program.boundary().ok_or("missing machine return boundary")?;
        let site = self.get(owner, block).ok_or("missing site binding")?;
        if owner.is_some_and(|entry| entry != program.entry()) || site.site() != call.source()
            || self.call_resumes.get(&(owner, block)) != Some(&(call.resume(), boundary))
        {
            return Err("axiom call source or resume differs from admitted call".into());
        }
        let ax = self.premises.get(&site.premise()).ok_or("undeclared site premise")?;
        if PremiseId::declaration(ax) != site.premise() {
            return Err("axiom declaration differs from premise".into());
        }
        let maps = |regs: &[RegId], widths: &[ir_core::ast::Width], lanes: &[RegId]| {
            regs.len() == widths.len() && lanes.starts_with(regs)
                && regs.iter().zip(widths).all(|(r, w)| body.registers.get(r).is_some_and(|rw| rw.bits() >= w.bits()))
        };
        let (sp, adjust) = match (site, ax) {
            (SiteAxiom::Pure { arg_regs, result_regs, preserved, stack_pointer, stack_adjust, .. }, Axiom::Pure(p))
                if maps(arg_regs, &p.arguments, abi.args) && maps(result_regs, &p.results, abi.results)
                    && preserved.as_ref() == abi.callee_saved => (*stack_pointer, *stack_adjust),
            (SiteAxiom::Entropy { result_reg, preserved, stack_pointer, stack_adjust, .. }, Axiom::Entropy(e))
                if maps(&[*result_reg], &[e.width], abi.results) && preserved.as_ref() == abi.callee_saved =>
                    (*stack_pointer, *stack_adjust),
            (SiteAxiom::ConditionalDispatch { resume, stack_pointer, stack_adjust, .. }, Axiom::ConditionalDispatch(_))
                if *resume == call.resume() && matches!(program.original().function().blocks[block.0 as usize].term,
                    ir_core::ast::Term::Call { target: ir_core::ast::Operand::Value(_), .. }) =>
                    (*stack_pointer, *stack_adjust),
            _ => return Err("axiom binding disagrees with declaration or machine ABI".into()),
        };
        if sp != Some(body.sp) || adjust != i64::from(abi.call_return_stack_adjust) {
            return Err("axiom stack behavior differs from machine ABI".into());
        }
        Ok(())
    }
}

/// How a single binary `Term::Call` site is modeled under a declared premise.
#[derive(Clone, Debug)]
pub enum SiteAxiom {
    /// Opaque pure function (`Axiom::Pure`): replaces the call with an uninterpreted
    /// `sat-smt` function over the ABI argument registers and preserves only `preserved`.
    Pure {
        premise: PremiseId,
        site: Address,
        arg_regs: Box<[RegId]>,
        result_regs: Box<[RegId]>,
        preserved: Box<[RegId]>,
        stack_pointer: Option<RegId>,
        stack_adjust: i64,
    },
    /// Entropy source (`Axiom::Entropy`): replaces the call with a draw from its
    /// `Independent` or `SharedChannel` stream and preserves only `preserved`.
    Entropy {
        premise: PremiseId,
        site: Address,
        result_reg: RegId,
        preserved: Box<[RegId]>,
        stack_pointer: Option<RegId>,
        stack_adjust: i64,
    },
    /// Explicit finite target-set restriction for an indirect call site.
    /// Always strictly `Conditional` and records the SHA-256 bound `premise`.
    ConditionalDispatch {
        premise: PremiseId,
        site: Address,
        /// Caller resume address expected when a dispatched target returns.
        resume: Address,
        /// Dynamically witnessed target bodies `(target_address, body)`.
        targets: Box<[(Address, Arc<Function>)]>,
        stack_pointer: Option<RegId>,
        stack_adjust: i64,
    },
}

impl SiteAxiom {
    pub fn premise(&self) -> PremiseId {
        match self {
            Self::Pure { premise, .. }
            | Self::Entropy { premise, .. }
            | Self::ConditionalDispatch { premise, .. } => *premise,
        }
    }

    pub fn site(&self) -> Address {
        match self {
            Self::Pure { site, .. }
            | Self::Entropy { site, .. }
            | Self::ConditionalDispatch { site, .. } => *site,
        }
    }
}
