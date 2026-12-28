//! Fetch-conditioned preservation for a bounded, losslessly lifted SysV
//! snapshot. Neither the executable nor a static image/receipt capability can
//! be recovered from this subject or its evidence.
//!
//! ```compile_fail,E0308
//! use ir_workbench::claim::{ProvedOnMachine, snapshot::preservation::PreservationEvidence};
//! fn promote(e: PreservationEvidence) -> ProvedOnMachine { e.into() }
//! ```
//! ```compile_fail,E0277
//! use ir_workbench::claim::snapshot::preservation::PreservationEvidence;
//! let _: PreservationEvidence = serde_json::from_str("{}").unwrap();
//! ```
//! ```compile_fail,E0277
//! use ir_workbench::claim::snapshot::preservation::PreservationEvidence;
//! fn image(e: PreservationEvidence) -> ir_image::AdmittedImage { e.into() }
//! ```

use super::{AssumesFrozenFetchWindow, CodeSnapshot, SnapshotOrigin, emitter::Binding};
use arch_common::MachineTarget;
use ir_core::{ast::RegId, provenance::Address};
pub use ir_sat::{
    footprint::FirstBadStep,
    spec::preservation::{
        FramePreservation, Incomplete, Outcome, Report, TemporalExclusion, Violation,
    },
};
use ir_sat::{
    footprint::{ByteRange, Mapping, Permissions},
    receipt::{Precondition, Program, bind_machine},
    spec::{Byte, Contract, ExactLimits, Region, RegionKind, WordInit, preservation},
};
use std::{collections::BTreeMap, fmt};

/// Publication is a premise, not a conclusion of the RAM proof. The coherent
/// model assumes the producer serialized instruction fetch, no external writes,
/// and a single flat physical coordinate system for all fetch and data aliases.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Publication {
    #[default]
    Undeclared,
    CoherentIdentity,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BindingError {
    MissingPublication,
    NotPreserved,
    UnsupportedTarget,
    ContextMismatch,
    PlacementMismatch,
    EntryMismatch,
    BytesMismatch,
    PolicyMismatch,
    AmbiguousAlias,
    PartialEffect,
    InvalidInput(String),
    Lift(String),
}

impl fmt::Display for BindingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::MissingPublication => "no coherent, serialized fetch publication premise",
            Self::NotPreserved => "the frozen fetch window was not proved preserved",
            Self::UnsupportedTarget => "preservation requires x86-64 SysV, not a cache model",
            Self::ContextMismatch => "transfer and snapshot execution contexts differ",
            Self::PlacementMismatch => "emitted and frozen placements differ",
            Self::EntryMismatch => "exit destination is not the selected frozen entry",
            Self::BytesMismatch => "emitted and frozen bytes differ",
            Self::PolicyMismatch => "emitted and frozen lift policies differ",
            Self::AmbiguousAlias => "conflicting or non-identity physical mapping",
            Self::PartialEffect => "cannot infer RAM commits from a device or partial effect",
            Self::InvalidInput(why) | Self::Lift(why) => why,
        })
    }
}

impl std::error::Error for BindingError {}

/// Compare an observed exit with a proposed entry, not just an offset or a
/// digest of the bytes. This predicate does not authenticate a caller's exit;
/// the materializer must obtain it from the same execution as `output`.
pub fn check_transfer(
    output: &CodeSnapshot,
    destination: Address,
    snapshot: &CodeSnapshot,
    entry: Address,
) -> Result<(), BindingError> {
    let source = output.placement();
    let target = snapshot.placement();
    if source.target() != target.target() || target.target() != MachineTarget::X86_SYSV {
        return Err(BindingError::UnsupportedTarget);
    }
    if destination.context != source.arch_context()
        || entry.context != target.arch_context()
        || destination.context != entry.context
    {
        return Err(BindingError::ContextMismatch);
    }
    if source != target {
        return Err(BindingError::PlacementMismatch);
    }
    if destination != entry || !target.extent().contains_range(entry.pc, 1) {
        return Err(BindingError::EntryMismatch);
    }
    if output.policy() != snapshot.policy() {
        return Err(BindingError::PolicyMismatch);
    }
    if output.bytes() != snapshot.bytes() {
        return Err(BindingError::BytesMismatch);
    }
    Ok(())
}

/// Additional input premises, not a way to supply a program or an observation
/// policy. The ABI frame and the entire writable fetch window are added by the
/// owner. Regions may alias; the solver checks their physical compatibility.
#[derive(Clone, Debug, Default)]
pub struct EntryDomain {
    pub registers: BTreeMap<RegId, WordInit>,
    pub regions: Vec<Region>,
    pub requires: Option<Precondition>,
}

pub struct BoundSnapshot {
    binding: Binding,
    program: Program,
    fetch: Mapping,
}

impl BoundSnapshot {
    /// `entry` must be in this snapshot, but need not be its first byte. This
    /// does not by itself prove a producer actually transfers to `entry`.
    pub fn from_snapshot(
        snapshot: &CodeSnapshot,
        entry: Address,
        origin: SnapshotOrigin,
        publication: Publication,
    ) -> Result<Self, BindingError> {
        if publication != Publication::CoherentIdentity {
            return Err(BindingError::MissingPublication);
        }
        let placement = snapshot.placement();
        if placement.target() != MachineTarget::X86_SYSV {
            return Err(BindingError::UnsupportedTarget);
        }
        let (binding, program) =
            Binding::link(snapshot, entry, origin, false).map_err(BindingError::Lift)?;
        let bytes =
            ByteRange::on_target(placement.target(), placement.base(), placement.len() as u64)
                .map_err(BindingError::InvalidInput)?;
        let fetch = Mapping::new(bytes, Permissions::RWX).map_err(BindingError::InvalidInput)?;
        Ok(Self {
            binding,
            program,
            fetch,
        })
    }

    pub fn check(&self, domain: EntryDomain, limits: ExactLimits) -> PreservationEvidence {
        let mut contract = Contract {
            registers: domain.registers,
            regions: domain.regions,
            requires: domain.requires,
            ..Default::default()
        };
        // Coherence is an *entry* premise. In particular these bytes remain
        // mutable in the shared array, including through every data alias.
        let initial = self
            .binding
            .snapshot
            .bytes()
            .iter()
            .copied()
            .map(Byte::fixed)
            .collect();
        let region = Region::absolute(self.fetch.bytes().start(), initial, RegionKind::Ram)
            .expect("checked non-wrapping snapshot placement");
        contract.regions.push(region);
        let report = match bind_machine(&self.program, &mut contract, limits.max_bytes) {
            Ok(()) => preservation::check(
                self.program.original().function(),
                &contract,
                &[self.fetch.bytes()],
                limits,
            ),
            Err(why) => Report::unknown(Incomplete::Budget(why)),
        };
        PreservationEvidence {
            binding: self.binding.clone(),
            entry: self.program.entry(),
            fetch: self.fetch,
            contract,
            limits,
            report,
        }
    }

    /// Re-run the first bad prefix, never a post-store read-only projection.
    pub fn replay(&self, evidence: &PreservationEvidence) -> Result<(), String> {
        if self.binding.premise != evidence.binding.premise
            || self.binding.origin != evidence.binding.origin
            || self.program.entry() != evidence.entry
        {
            return Err("preservation witness belongs to another snapshot, origin or entry".into());
        }
        evidence.replay().map(drop)
    }
}

/// The exact input map (including symbolic stack and initial code), entry,
/// fetch premise, origin and both results travel together. Even `Preserved`
/// is conditional: the producer, transfer and fetch premise are not proved.
#[must_use]
pub struct PreservationEvidence {
    binding: Binding,
    entry: Address,
    fetch: Mapping,
    contract: Contract,
    limits: ExactLimits,
    report: Report,
}

impl PreservationEvidence {
    pub fn snapshot(&self) -> &CodeSnapshot {
        &self.binding.snapshot
    }
    pub fn origin(&self) -> &SnapshotOrigin {
        &self.binding.origin
    }
    pub fn premise(&self) -> &AssumesFrozenFetchWindow {
        &self.binding.premise
    }
    pub fn entry(&self) -> Address {
        self.entry
    }
    pub fn fetch(&self) -> Mapping {
        self.fetch
    }
    pub fn registers(&self) -> &BTreeMap<RegId, WordInit> {
        &self.contract.registers
    }
    pub fn regions(&self) -> &[Region] {
        &self.contract.regions
    }
    pub fn requires(&self) -> Option<&Precondition> {
        self.contract.requires.as_ref()
    }
    pub fn limits(&self) -> ExactLimits {
        self.limits
    }
    pub fn report(&self) -> &Report {
        &self.report
    }
    pub fn outcome(&self) -> Outcome<'_> {
        self.report.outcome()
    }

    /// Verify the original, successful prefix with this evidence's sealed
    /// program, inputs, dynamic choice tape and block budget. The returned
    /// effect is byte-for-byte equal to the first overlap found by replay.
    pub fn replay(&self) -> Result<&FirstBadStep, String> {
        let Outcome::Violated(witness) = self.outcome() else {
            return Err("no violating prefix to replay".into());
        };
        let program = self
            .contract
            .machine
            .as_ref()
            .expect("bound machine witness");
        preservation::replay(
            program.original().function(),
            &self.contract,
            &[self.fetch.bytes()],
            witness,
            self.limits.max_blocks,
        )?;
        Ok(&witness.first)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::{MachineTarget, registers::x86};
    use ir_analysis::snapshot::{PlacementBinding, SnapshotLiftPolicy};
    use ir_core::ast::{Bits, Width};

    #[test]
    fn aliased_return_slot_does_not_hide_an_original_store_before_a_failed_ret()
    -> Result<(), String> {
        // mov byte [rsp], 0x55; ret. Padding is executable and includes the
        // live entry return token. The store succeeds; the ensuing RET fails.
        let bytes = [
            0xc6, 0x04, 0x24, 0x55, 0xc3, 0x90, 0x90, 0x90, 1, 0, 0, 0, 0, 0, 0, 0,
        ];
        let target = MachineTarget::X86_SYSV;
        let placement = PlacementBinding::new(0x401000, bytes.len(), x86::LONG, target)
            .map_err(|e| e.to_string())?;
        let code = CodeSnapshot::new(placement, bytes, SnapshotLiftPolicy::default_for(target))
            .map_err(|e| e.to_string())?;
        let entry = placement.start_address();
        let subject = BoundSnapshot::from_snapshot(
            &code,
            entry,
            SnapshotOrigin::detached_bytes(&code),
            Publication::CoherentIdentity,
        )
        .map_err(|e| e.to_string())?;
        let rsp = WordInit::Fixed(Bits::from_u64(Width::B64, entry.pc + 8));
        let domain = EntryDomain {
            registers: [(x86::RSP, rsp)].into(),
            ..Default::default()
        };
        let evidence = subject.check(domain, ExactLimits::default());
        let Report::Checked {
            frame: FramePreservation::Unknown(_),
            temporal: TemporalExclusion::Violated(witness),
        } = evidence.report()
        else {
            panic!(
                "expected an overlapping prefix before failed RET: {:?}",
                evidence.report()
            )
        };
        assert_eq!(witness.first.effect.at.pc, Some(entry));
        assert_eq!(witness.first.effect.address, entry.pc + 8);
        subject.replay(&evidence)
    }
}
