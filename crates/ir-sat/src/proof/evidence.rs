//! Versioned semantic keys. Component digests use the receipt v5 semantic
//! encoders, never presentation names, solver indices or telemetry.

use super::CheckedSummary;
use crate::receipt::{self, Key, Program, ReplayedRun, wire};
use ir_core::{ast::BlockId, provenance::Address};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

pub const SPINE_VERSION: u32 = 2;

#[derive(Clone, Debug, Eq, PartialEq)]
struct CallKey {
    site: BlockId,
    source: Address,
    resume: Address,
    // `bind` distinguishes computed calls and checks both direct targets.
    // The return boundary is determined by the machine target and resume.
    direct: Option<(Address, Option<Address>)>,
}

/// The independently selected original, including live restrictions not in
/// the wire subject (notably specialization and ordinary return sites).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SubjectKey {
    original: Key<receipt::IrTag>,
    origin: receipt::Origin,
    isa: receipt::MachineKind,
    abi: Key<receipt::AbiTag>,
    specialized: bool,
    calls: Box<[CallKey]>,
    returns: Box<[BlockId]>,
}

impl SubjectKey {
    pub fn new(program: &Program) -> Self {
        let machine = program.machine_body();
        Self {
            original: receipt::ir_key(program.original().function()),
            origin: program.origin().clone(),
            isa: program.machine(),
            abi: program.abi(),
            specialized: program.specialized(),
            calls: machine
                .into_iter()
                .flat_map(|m| &m.calls)
                .map(|(&site, call)| CallKey {
                    site,
                    source: call.source(),
                    resume: call.resume(),
                    direct: call.direct_targets(),
                })
                .collect(),
            returns: machine
                .into_iter()
                .flat_map(|m| m.ordinary_rets())
                .filter_map(|s| match s {
                    ir_core::provenance::Site::Term(b) => Some(*b),
                    ir_core::provenance::Site::Inst(..) => None,
                })
                .collect(),
        }
    }

    pub fn entry(&self) -> Address {
        self.origin.entry()
    }

    /// The IR key alone omits the executable mapping and call bindings.
    /// Hash the same subject bytes used in the ordered problem identity.
    pub(super) fn source_keys(program: &Program) -> ([u8; 32], [u8; 32]) {
        let subject = Self::new(program);
        let mut hash = arch_common::sha256::Sha256::new();
        hash.update(b"ir-sat/source\0");
        hash.update(&SPINE_VERSION.to_le_bytes());
        subject.encode(|bytes| hash.update(bytes));
        (*subject.original.bytes(), hash.finish())
    }

    fn encode(&self, mut write: impl FnMut(&[u8])) {
        fn address(write: &mut impl FnMut(&[u8]), at: Address) {
            write(&at.context.0.to_le_bytes());
            write(&at.pc.to_le_bytes());
        }
        write(self.original.bytes());
        address(&mut write, self.entry());
        write(&[match self.isa {
            receipt::MachineKind::X86SysVElf64 => 0,
            receipt::MachineKind::X86Win64Pe32Plus => 1,
            receipt::MachineKind::GbaAapcs => 2,
            receipt::MachineKind::MipsO32N64 => 3,
        }]);
        write(self.abi.bytes());
        write(&[self.specialized.into()]);
        match &self.origin {
            receipt::Origin::SuppliedIr { source, .. } => {
                write(&[0]);
                write(source.bytes());
            }
            receipt::Origin::Machine(m) => {
                write(&[
                    1,
                    m.policy.canonical_memory.into(),
                    m.policy.canonical_control_targets.into(),
                    m.policy.default_mxcsr.into(),
                ]);
                write(m.image.bytes());
                write(m.mapping.bytes());
                write(m.bytes.bytes());
                write(&(m.extents.len() as u64).to_le_bytes());
                for extent in &m.extents {
                    address(&mut write, extent.start);
                    write(&extent.bytes.get().to_le_bytes());
                }
            }
        }
        write(&(self.calls.len() as u64).to_le_bytes());
        for call in &self.calls {
            write(&call.site.0.to_le_bytes());
            address(&mut write, call.source);
            address(&mut write, call.resume);
            write(&[call.direct.is_some().into()]);
            if let Some((target, original)) = call.direct {
                address(&mut write, target);
                write(&[original.is_some().into()]);
                if let Some(at) = original {
                    address(&mut write, at);
                }
            }
        }
        write(&(self.returns.len() as u64).to_le_bytes());
        for block in &self.returns {
            write(&block.0.to_le_bytes());
        }
    }
}

/// Live replay binds both the v5 observation/premises and restrictions on
/// every original, including unvisited callees. Neither component suffices.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LiveReplayIdentity {
    wire: Key<receipt::SubjectTag>,
    originals: Arc<[SubjectKey]>,
}

impl LiveReplayIdentity {
    pub(crate) fn from_resolver(
        wire: Key<receipt::SubjectTag>,
        root: Address,
        programs: &BTreeMap<Address, Program>,
    ) -> Self {
        let originals = std::iter::once(&programs[&root])
            .chain(programs.values().filter(|p| p.entry() != root))
            .map(SubjectKey::new)
            .collect();
        Self { wire, originals }
    }

    pub fn wire(&self) -> Key<receipt::SubjectTag> {
        self.wire
    }

    /// Root first, then all other originals in address order.
    pub fn originals(&self) -> &[SubjectKey] {
        &self.originals
    }
}

/// The domain key includes logical spans (not just physical bytes), fixed
/// bits, input widths, return target and the requested precondition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractKey {
    pub domain: Key<receipt::MapTag>,
    pub relation: Box<[u8]>,
}

impl ContractKey {
    pub fn new(domain: &wire::Domain, relation: Box<[u8]>) -> Self {
        Self {
            domain: domain.key(),
            relation,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnvironmentKey {
    pub host: Key<receipt::SemanticsTag>,
    pub premises: BTreeSet<Key<receipt::EnvironmentTag>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservationKey {
    pub projection: Key<receipt::ObservationTag>,
    pub predicate: Box<[u8]>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TerminationRequirement {
    Partial,
    Total,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UndefinedChoices {
    Reject,
    Independent,
    SharedStream,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SemanticsProfile {
    pub versions: receipt::SemanticsVersion,
    pub choices: UndefinedChoices,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProblemKey {
    /// Ordered roots followed by their original call/control bindings.
    pub subjects: Box<[SubjectKey]>,
    pub input_relation: ContractKey,
    pub environment: EnvironmentKey,
    pub observation: ObservationKey,
    pub termination: TerminationRequirement,
    pub semantics: SemanticsProfile,
}

impl ProblemKey {
    /// V2: little-endian integers, u64 sequence lengths, full 32-byte
    /// component keys. Sets/maps are in key order. No process-local IDs.
    pub fn canonical_bytes(&self) -> Vec<u8> {
        fn count(out: &mut Vec<u8>, n: usize) {
            out.extend((n as u64).to_le_bytes());
        }
        let mut out = b"ir-sat/problem\0".to_vec();
        out.extend(SPINE_VERSION.to_le_bytes());
        count(&mut out, self.subjects.len());
        for subject in &self.subjects {
            subject.encode(|bytes| out.extend_from_slice(bytes));
        }
        out.extend(self.input_relation.domain.bytes());
        count(&mut out, self.input_relation.relation.len());
        out.extend_from_slice(&self.input_relation.relation);
        out.extend(self.environment.host.bytes());
        count(&mut out, self.environment.premises.len());
        for premise in &self.environment.premises {
            out.extend(premise.bytes());
        }
        out.extend(self.observation.projection.bytes());
        count(&mut out, self.observation.predicate.len());
        out.extend_from_slice(&self.observation.predicate);
        out.push(match self.termination {
            TerminationRequirement::Partial => 0,
            TerminationRequirement::Total => 1,
        });
        let v = self.semantics.versions;
        for version in [
            v.lifter,
            v.linker,
            v.canonicalizer,
            v.interpreter,
            v.memory,
            v.receipt,
        ] {
            out.extend(version.to_le_bytes());
        }
        out.push(match self.semantics.choices {
            UndefinedChoices::Reject => 0,
            UndefinedChoices::Independent => 1,
            UndefinedChoices::SharedStream => 2,
        });
        out
    }
}

/// Categories, not an ordering or a capability.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EvidenceGrade {
    Candidate,
    ConcreteReplay,
    LiveChecked,
    PortableVc,
    PortableIrTheorem,
    MachineBoundIrTheorem,
    FormallyChecked,
}

/// Scope and assumptions are borrowed from the actual artifact, never
/// supplied alongside a self-asserted grade. No portable issuer lives here.
/// ```compile_fail
/// use ir_sat::proof::{CheckedSummary, EvidenceGrade};
/// let _: CheckedSummary = EvidenceGrade::LiveChecked.into();
/// ```
/// ```compile_fail
/// use ir_sat::proof::CheckedSummary;
/// fn forge(answer: sat_smt::UnsatCert) -> CheckedSummary { answer.into() }
/// ```
/// ```compile_fail
/// use ir_sat::proof::{CheckedSummary, ProblemKey};
/// fn forge(plan: ProblemKey) -> CheckedSummary { plan.into() }
/// ```
#[derive(Debug)]
pub enum ScopedEvidence<'a> {
    Candidate(&'a ProblemKey),
    ConcreteReplay(&'a ReplayedRun),
    LiveChecked(&'a CheckedSummary),
}

impl ScopedEvidence<'_> {
    pub fn grade(&self) -> EvidenceGrade {
        match self {
            Self::Candidate(_) => EvidenceGrade::Candidate,
            Self::ConcreteReplay(_) => EvidenceGrade::ConcreteReplay,
            Self::LiveChecked(_) => EvidenceGrade::LiveChecked,
        }
    }
}
