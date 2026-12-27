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

use super::{AssumesFrozenFetchWindow, CodeSnapshot, SnapshotOrigin, emitter::Binding};
use ir_core::{ast::RegId, provenance::Address};
pub use ir_sat::spec::preservation::{
    FramePreservation, Outcome, Report, TemporalExclusion, Violation,
};
use ir_sat::{
    footprint::{ByteRange, Mapping, Permissions},
    receipt::{Precondition, Program, bind_machine},
    spec::{Byte, Contract, ExactLimits, Region, RegionKind, WordInit, preservation},
};
use std::collections::BTreeMap;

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
    ) -> Result<Self, String> {
        let (binding, program) = Binding::link(snapshot, entry, origin, false)?;
        let placement = snapshot.placement();
        let bytes =
            ByteRange::on_target(placement.target(), placement.base(), placement.len() as u64)?;
        let fetch = Mapping::new(bytes, Permissions::RWX)?;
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
            Err(why) => Report::unknown(why),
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
        let Outcome::Violated(witness) = evidence.outcome() else {
            return Err("no violating prefix to replay".into());
        };
        preservation::replay(
            self.program.original().function(),
            &evidence.contract,
            &[self.fetch.bytes()],
            witness,
            evidence.limits.max_blocks,
        )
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
        let subject =
            BoundSnapshot::from_snapshot(&code, entry, SnapshotOrigin::detached_bytes(&code))?;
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
