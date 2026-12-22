//! Solver-neutral projection DTO separating the 5 distinct receipt-application
//! claims so `ir-report` never imports `ir-sat` and never renders non-eliminated
//! receipts as `"eliminated using receipt X"`.
use super::ConclusionScope;
use ir_analysis::body::BodyId;
use ir_analysis::receipt::{AddressRule, ByteFootprint, Termination, WriteEffect};
use ir_core::{ast::BlockId, provenance::Address};
use ir_sat::receipt::{ApplicationRecord, GuardStatus};
use ir_sat::spec::EliminationTelemetry;
use serde::Serialize;
use std::collections::BTreeMap;

fn format_guard_status(status: GuardStatus) -> &'static str {
    match status {
        GuardStatus::AlwaysSatisfied => "always_satisfied",
        GuardStatus::Guarded => "guarded",
        GuardStatus::Unsatisfiable => "unsatisfiable",
    }
}

fn format_termination(term: Termination) -> &'static str {
    match term {
        Termination::Total => "total",
        Termination::Partial => "partial",
    }
}

fn format_observer(observer: AddressRule) -> &'static str {
    match observer {
        AddressRule::Flat64 => "flat64",
        AddressRule::GbaPhysical => "gba_physical",
        AddressRule::X86Canonical48 => "x86_canonical48",
        AddressRule::MipsSignExtended32 => "mips_sign_extended32",
    }
}

fn format_footprint(footprint: &ByteFootprint) -> String {
    match footprint {
        ByteFootprint::Empty => "empty".into(),
        ByteFootprint::Bounded(spans) => format!("bounded({})", spans.len()),
        ByteFootprint::All => "all".into(),
    }
}

fn format_write_effect(effect: &WriteEffect) -> String {
    match effect {
        WriteEffect::Preserve => "preserve".into(),
        WriteEffect::MayWrite(footprint) => format!("may_write({})", format_footprint(footprint)),
    }
}

/// Five strictly distinct claims about a receipt and a call site.
/// Only [`ApplicationStage::EliminatedInProof`] with `originals_used == false`
/// supports an `"eliminated using receipt X"` presentation annotation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ApplicationStage {
    Exists,
    Admitted,
    BoundToSite,
    GuardsDischarged,
    EliminatedInProof,
}

/// Solver-neutral descriptive projection of one receipt-application record.
/// Carries no proof capability and cannot be converted back into a checked token.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedApplicationProjection {
    pub caller_body: Option<BodyId>,
    pub caller_entry: Address,
    pub call_block: BlockId,
    pub invocation: Address,
    pub target: Option<Address>,
    pub claim: String,
    pub scope: ConclusionScope,
    pub premises: Vec<String>,
    pub guard_status: String,
    pub residual_complement: Option<String>,
    pub termination: String,
    pub observer: String,
    pub reads: String,
    pub writes: String,
    pub originals_used: bool,
    pub stage: ApplicationStage,
}

/// Minimal solver-neutral payload eligible for adaptation into
/// `ir_report::pseudo::SiteReceiptAnnotation` (without coupling `ir-workbench`
/// to `ir-report`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EliminatedSiteNote {
    pub call_block: BlockId,
    pub invocation: Address,
    pub scope: ConclusionScope,
    pub observer: String,
    pub premises: Vec<String>,
    pub guard_status: String,
    pub termination: String,
    pub reads: String,
    pub writes: String,
}

impl CheckedApplicationProjection {
    /// Construct a descriptive projection from an immutable `ir-sat`
    /// [`ApplicationRecord`]. `proof_succeeded` must be `true` only when the
    /// enclosing verification actually proved the claim.
    #[allow(clippy::too_many_arguments)]
    pub fn from_application_record(
        record: &ApplicationRecord,
        caller_body: Option<BodyId>,
        target: Option<Address>,
        claim: impl Into<String>,
        scope: ConclusionScope,
        residual_complement: Option<String>,
        proof_succeeded: bool,
    ) -> Self {
        let originals_used = record.original_used();
        let guard_status = record.guard_status();
        let stage = match (proof_succeeded, originals_used, guard_status) {
            (true, false, GuardStatus::AlwaysSatisfied | GuardStatus::Guarded) => {
                ApplicationStage::EliminatedInProof
            }
            (_, _, GuardStatus::AlwaysSatisfied) => ApplicationStage::GuardsDischarged,
            (_, _, GuardStatus::Guarded | GuardStatus::Unsatisfiable) => ApplicationStage::BoundToSite,
        };
        Self {
            caller_body,
            caller_entry: record.caller_entry(),
            call_block: record.call_block(),
            invocation: record.invocation(),
            target,
            claim: claim.into(),
            scope,
            premises: record
                .premises()
                .iter()
                .map(|id| super::format::digest_hex(id.key().bytes()))
                .collect(),
            guard_status: format_guard_status(guard_status).into(),
            residual_complement,
            termination: format_termination(record.termination()).into(),
            observer: format_observer(record.observer()).into(),
            reads: format_footprint(record.reads()),
            writes: format_write_effect(record.writes()),
            originals_used,
            stage,
        }
    }

    /// Returns a site-elimination annotation for **this single activation**
    /// only when it eliminated the original invocation (`EliminatedInProof`,
    /// `originals_used == false`, no residual complement, and guard not
    /// `unsatisfiable`). Callers emitting static site notes across multiple
    /// paths must use [`Self::eliminated_note_for_site`].
    pub fn eliminated_note(&self) -> Option<EliminatedSiteNote> {
        if self.stage != ApplicationStage::EliminatedInProof
            || self.originals_used
            || self.guard_status == "unsatisfiable"
            || self.guard_status == "Unsatisfiable"
            || self.residual_complement.is_some()
        {
            return None;
        }
        Some(EliminatedSiteNote {
            call_block: self.call_block,
            invocation: self.invocation,
            scope: self.scope,
            observer: self.observer.clone(),
            premises: self.premises.clone(),
            guard_status: self.guard_status.clone(),
            termination: self.termination.clone(),
            reads: self.reads.clone(),
            writes: self.writes.clone(),
        })
    }

    /// Aggregate final records for one exact `(caller_body, caller_entry,
    /// call_block, invocation, target, claim, observer, scope)` site and return
    /// a static site-elimination note **only** when every activation eliminated
    /// the original invocation without residual complement or any original-body
    /// fallback/refusal (e.g. `live_clobber`, `false_guard`, `rejected`).
    pub fn eliminated_note_for_site(
        records: &[Self],
        unrecorded_originals: bool,
    ) -> Option<EliminatedSiteNote> {
        if unrecorded_originals {
            return None;
        }
        let first = records.first()?;
        let site = (
            first.caller_body,
            first.caller_entry,
            first.call_block,
            first.invocation,
            first.target,
            first.claim.as_str(),
            first.observer.as_str(),
            first.scope,
        );
        if records.iter().any(|r| {
            (
                r.caller_body,
                r.caller_entry,
                r.call_block,
                r.invocation,
                r.target,
                r.claim.as_str(),
                r.observer.as_str(),
                r.scope,
            ) != site
                || r.eliminated_note().is_none()
        }) {
            return None;
        }
        let mut premises: Vec<String> = records.iter().flat_map(|r| r.premises.iter().cloned()).collect();
        premises.sort();
        premises.dedup();
        let mut note = first.eliminated_note()?;
        note.premises = premises;
        Some(note)
    }

    /// Project verified, site-keyed elimination notes from a completed run's
    /// [`EliminationTelemetry`]. Emits notes **only** when `proof_succeeded` is
    /// `true`, the caller matches `caller_entry`, and the exact site had zero
    /// original-body activations, zero refusals, and zero residual complements.
    pub fn site_receipt_annotations_from_telemetry(
        telemetry: &EliminationTelemetry,
        caller_body: BodyId,
        caller_entry: Address,
        claim: impl Into<String>,
        scope: ConclusionScope,
        proof_succeeded: bool,
    ) -> Vec<EliminatedSiteNote> {
        if !proof_succeeded {
            return Vec::new();
        }
        let claim = claim.into();
        let mut grouped: BTreeMap<(Address, BlockId, Address), Vec<Self>> = BTreeMap::new();
        for rec in &telemetry.applications {
            if rec.caller_entry() != caller_entry {
                continue;
            }
            let proj = Self::from_application_record(
                rec,
                Some(caller_body),
                None,
                claim.clone(),
                scope,
                None,
                proof_succeeded,
            );
            grouped
                .entry((rec.caller_entry(), rec.call_block(), rec.invocation()))
                .or_default()
                .push(proj);
        }
        let mut out = Vec::new();
        for ((site_caller, call_block, _), records) in grouped {
            let unrecorded = telemetry.site_had_original_or_refusal(site_caller, call_block);
            if let Some(note) = Self::eliminated_note_for_site(&records, unrecorded) {
                out.push(note);
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::ast::ContextId;

    fn sample(stage: ApplicationStage, originals_used: bool) -> CheckedApplicationProjection {
        CheckedApplicationProjection {
            caller_body: None,
            caller_entry: Address { context: ContextId(0), pc: 0x1000 },
            call_block: BlockId(2),
            invocation: Address { context: ContextId(0), pc: 0x1010 },
            target: Some(Address { context: ContextId(0), pc: 0x2000 }),
            claim: "eq_ret".into(),
            scope: ConclusionScope::Machine,
            premises: vec![],
            guard_status: "Unconditional".into(),
            residual_complement: None,
            termination: "Total".into(),
            observer: "GbaPhysical".into(),
            reads: "Empty".into(),
            writes: "Preserve".into(),
            originals_used,
            stage,
        }
    }

    #[test]
    fn only_eliminated_in_proof_without_originals_emits_annotation() {
        for stage in [
            ApplicationStage::Exists,
            ApplicationStage::Admitted,
            ApplicationStage::BoundToSite,
            ApplicationStage::GuardsDischarged,
        ] {
            assert!(sample(stage, false).eliminated_note().is_none(), "{stage:?}");
            assert!(sample(stage, true).eliminated_note().is_none(), "{stage:?}");
        }
        assert!(sample(ApplicationStage::EliminatedInProof, true).eliminated_note().is_none());
        let mut unsat = sample(ApplicationStage::EliminatedInProof, false);
        unsat.guard_status = "Unsatisfiable".into();
        assert!(unsat.eliminated_note().is_none());
        let note = sample(ApplicationStage::EliminatedInProof, false)
            .eliminated_note()
            .expect("eliminated site note");
        assert_eq!(note.call_block, BlockId(2));
        assert_eq!(note.invocation.pc, 0x1010);
        assert_eq!(note.scope, ConclusionScope::Machine);
        // Mixed paths at the same site (one eliminated, one original_used) must
        // suppress the static site note.
        let elim = sample(ApplicationStage::EliminatedInProof, false);
        let retained = sample(ApplicationStage::BoundToSite, true);
        assert!(CheckedApplicationProjection::eliminated_note_for_site(&[elim.clone(), retained], false).is_none());
        let mut residual = sample(ApplicationStage::EliminatedInProof, false);
        residual.residual_complement = Some("guard_complement".into());
        assert!(CheckedApplicationProjection::eliminated_note_for_site(&[elim.clone(), residual], false).is_none());
        assert!(CheckedApplicationProjection::eliminated_note_for_site(&[elim.clone(), elim.clone()], true).is_none());
        let mut other_claim = elim.clone();
        other_claim.claim = "different_claim".into();
        assert!(CheckedApplicationProjection::eliminated_note_for_site(&[elim.clone(), other_claim], false).is_none());
        let mut other_scope = elim.clone();
        other_scope.scope = ConclusionScope::LiftedCfg;
        assert!(CheckedApplicationProjection::eliminated_note_for_site(&[elim.clone(), other_scope], false).is_none());
        let mut other_observer = elim.clone();
        other_observer.observer = "flat64".into();
        assert!(CheckedApplicationProjection::eliminated_note_for_site(&[elim.clone(), other_observer], false).is_none());
        assert!(CheckedApplicationProjection::eliminated_note_for_site(&[elim.clone(), elim], false).is_some());
        assert_eq!(format_guard_status(GuardStatus::AlwaysSatisfied), "always_satisfied");
        assert_eq!(format_termination(Termination::Total), "total");
        assert_eq!(format_observer(AddressRule::GbaPhysical), "gba_physical");
        assert_eq!(format_footprint(&ByteFootprint::Empty), "empty");
        assert_eq!(format_write_effect(&WriteEffect::Preserve), "preserve");
    }
}
