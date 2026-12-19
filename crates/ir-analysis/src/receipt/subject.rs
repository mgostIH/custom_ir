pub use super::encode::ir_key;
use super::*;
use arch_common::{
    Abi, ArgBankLayout, CodePointerKind, Lifter, PointerDisplacement, ReturnAddress, TargetProfile,
    Window,
};
use ir_core::{
    ast::Function,
    provenance::{Provenance, Site},
};
use std::num::NonZeroU64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MachineKind {
    X86SysVElf64,
    X86Win64Pe32Plus,
    GbaAapcs,
    MipsO32N64,
}
impl MachineKind {
    pub fn profile(self) -> TargetProfile {
        match self {
            Self::X86SysVElf64 => TargetProfile::x86_64_elf(),
            Self::X86Win64Pe32Plus => TargetProfile::x86_64_pe(),
            Self::GbaAapcs => TargetProfile::gba_rom(),
            Self::MipsO32N64 => TargetProfile::mips_o32_n64(),
        }
    }
    fn tag(self) -> u8 {
        match self {
            Self::X86SysVElf64 => 0,
            Self::X86Win64Pe32Plus => 1,
            Self::GbaAapcs => 2,
            Self::MipsO32N64 => 3,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PointerArithmetic {
    Native(Width),
    SignExtended { register: Width, word: Width },
}
impl From<&Abi<'_>> for PointerArithmetic {
    fn from(a: &Abi<'_>) -> Self {
        match a.pointer_displacement {
            PointerDisplacement::Native => Self::Native(a.pointer_width),
            PointerDisplacement::SignExtended(word) => Self::SignExtended {
                register: a.pointer_width,
                word,
            },
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BodyLayer {
    Lifted,
    CanonicalDiscovery,
    CanonicalFaults,
    CanonicalTerminators,
    SuppliedIr,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SemanticsVersion {
    pub lifter: u32,
    pub linker: u32,
    pub canonicalizer: u32,
    pub interpreter: u32,
    pub memory: u32,
    pub receipt: u32,
}
pub const VERSION: SemanticsVersion = SemanticsVersion {
    lifter: 1,
    linker: 1,
    canonicalizer: 1,
    interpreter: 1,
    memory: 1,
    receipt: 3,
};
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Extent {
    pub start: Address,
    pub bytes: NonZeroU64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MappedBody {
    pub image: Key<ImageTag>,
    pub mapping: Key<MapTag>,
    pub entry: Address,
    pub extents: Box<[Extent]>,
    pub bytes: Key<BodyTag>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Origin {
    Machine(MappedBody),
    SuppliedIr { entry: Address, source: Key<IrTag> },
}
impl Origin {
    pub fn entry(&self) -> Address {
        match self {
            Self::Machine(b) => b.entry,
            Self::SuppliedIr { entry, .. } => *entry,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AddressRule {
    Flat64,
    GbaPhysical,
    X86Canonical48,
    MipsSignExtended32,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImmutableWrite {
    IgnoreCoveredBytes,
    FaultWholeAccess,
    RejectContractViolation,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FaultPolicy {
    NormalExecutions,
    RequireCompletion,
    ObservableKind,
    ObservableFirstAccess,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StackPolicy {
    Flat,
    AbiPrivateLocals,
    HiddenWindow {
        sp: RegId,
        below: NonZeroU64,
        align: NonZeroU64,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EventPolicy {
    Reject,
    OrderedStores,
    OrderedHost,
    HiddenHost,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemoryObservation {
    None,
    Selected,
    PublicFinal,
    PublicAtEventsAndFinal,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExitObservation {
    NormalOnly,
    ReturnAndTarget,
    AllFinite,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HostContract {
    pub address: AddressRule,
    pub immutable_write: ImmutableWrite,
    pub fault: FaultPolicy,
    pub stack: StackPolicy,
    pub events: EventPolicy,
    pub memory: MemoryObservation,
    pub mapping: Key<MapTag>,
    pub policy_version: u32,
}
impl HostContract {
    pub fn validate(&self) -> Result<(), String> {
        use AddressRule::*;
        use EventPolicy::*;
        use FaultPolicy::*;
        use ImmutableWrite::*;
        use MemoryObservation::*;
        use StackPolicy::*;
        let supported = matches!(
            (
                self.address,
                self.immutable_write,
                self.fault,
                self.stack,
                self.events,
                self.memory
            ),
            (
                Flat64 | GbaPhysical,
                RejectContractViolation,
                RequireCompletion,
                Flat,
                OrderedStores | Reject,
                Selected
            ) | (
                Flat64 | MipsSignExtended32,
                IgnoreCoveredBytes,
                NormalExecutions,
                Flat | AbiPrivateLocals,
                HiddenHost | Reject,
                None | Selected
            ) | (
                Flat64,
                FaultWholeAccess,
                ObservableKind,
                Flat | AbiPrivateLocals,
                OrderedHost,
                PublicAtEventsAndFinal
            ) | (
                Flat64 | X86Canonical48,
                FaultWholeAccess,
                ObservableFirstAccess,
                Flat | HiddenWindow { .. },
                HiddenHost,
                None
            ) | (
                Flat64 | X86Canonical48,
                FaultWholeAccess,
                ObservableFirstAccess,
                Flat | HiddenWindow { .. },
                OrderedHost,
                None | PublicAtEventsAndFinal
            )
        );
        if !supported
            || self.policy_version != VERSION.memory
            || matches!(self.stack,HiddenWindow{align,..} if !align.is_power_of_two())
        {
            return Err("unsupported host combination".into());
        }
        Ok(())
    }
    pub fn id(&self) -> Key<SemanticsTag> {
        let mut e = Encoder::new(b"host");
        e.tag(match self.address {
            AddressRule::Flat64 => 0,
            AddressRule::GbaPhysical => 1,
            AddressRule::X86Canonical48 => 2,
            AddressRule::MipsSignExtended32 => 3,
        });
        e.tag(match self.immutable_write {
            ImmutableWrite::IgnoreCoveredBytes => 0,
            ImmutableWrite::FaultWholeAccess => 1,
            ImmutableWrite::RejectContractViolation => 2,
        });
        e.tag(match self.fault {
            FaultPolicy::NormalExecutions => 0,
            FaultPolicy::RequireCompletion => 1,
            FaultPolicy::ObservableKind => 2,
            FaultPolicy::ObservableFirstAccess => 3,
        });
        match self.stack {
            StackPolicy::Flat => e.tag(0),
            StackPolicy::AbiPrivateLocals => e.tag(1),
            StackPolicy::HiddenWindow { sp, below, align } => {
                e.tag(2);
                e.u16(sp.0);
                e.u64(below.get());
                e.u64(align.get())
            }
        }
        e.tag(match self.events {
            EventPolicy::Reject => 0,
            EventPolicy::OrderedStores => 1,
            EventPolicy::OrderedHost => 2,
            EventPolicy::HiddenHost => 3,
        });
        e.tag(match self.memory {
            MemoryObservation::None => 0,
            MemoryObservation::Selected => 1,
            MemoryObservation::PublicFinal => 2,
            MemoryObservation::PublicAtEventsAndFinal => 3,
        });
        e.key(self.mapping);
        e.u32(self.policy_version);
        e.finish()
    }
}
#[derive(Clone, Debug)]
pub struct Observation {
    pub registers: Box<[RegId]>,
    pub words: Box<[ByteSpan]>,
    pub returned: Box<[Width]>,
    pub exits: ExitObservation,
    pub host: HostContract,
}
impl Observation {
    pub fn id(&self) -> Key<ObservationTag> {
        let mut e = Encoder::new(b"observation");
        e.regs(&self.registers);
        e.seq(&self.words, Encoder::span);
        e.widths(&self.returned);
        e.tag(match self.exits {
            ExitObservation::NormalOnly => 0,
            ExitObservation::ReturnAndTarget => 1,
            ExitObservation::AllFinite => 2,
        });
        e.key(self.host.id());
        e.finish()
    }
}

pub fn abi_key(a: &Abi<'_>, bank: &[(RegId, Width)]) -> Key<AbiTag> {
    let mut e = Encoder::new(b"abi");
    e.u16(a.stack_pointer.0);
    e.option(a.program_counter, |e, r| e.u16(r.0));
    e.u16(a.stack_alignment);
    e.option(a.entry_stack, |e, c| {
        e.u16(c.modulus);
        e.u16(c.residue)
    });
    e.regs(a.open_call_flags);
    e.u16(a.call_return_stack_adjust);
    e.u16(a.call_stack_home);
    e.u16(a.pointer_width.bits());
    match a.pointer_displacement {
        PointerDisplacement::Native => e.tag(0),
        PointerDisplacement::SignExtended(w) => {
            e.tag(1);
            e.u16(w.bits())
        }
    }
    match a.return_address {
        ReturnAddress::None => e.tag(0),
        ReturnAddress::Stack { context, endian } => {
            e.tag(1);
            e.u32(context.0);
            e.endian(endian)
        }
        ReturnAddress::Link { reg, contexts } => {
            e.tag(2);
            e.u16(reg.0);
            e.seq(contexts, |e, c| e.u32(c.0))
        }
        ReturnAddress::Interwork { reg } => {
            e.tag(3);
            e.u16(reg.0)
        }
    }
    e.tag(match a.code_pointer {
        CodePointerKind::None => 0,
        CodePointerKind::X86Long => 1,
        CodePointerKind::GbaInterwork => 2,
        CodePointerKind::MipsO32 => 3,
    });
    e.tag(match a.literal_pool_address {
        None => 0,
        Some(arch_common::LiteralPoolKind::GbaPcRelativeWord) => 1,
    });
    for bank in [a.args, a.results, a.fp_args, a.fp_results, a.callee_saved] {
        e.regs(bank)
    }
    e.tag(match a.arg_banks {
        ArgBankLayout::Independent => 0,
        ArgBankLayout::PositionalPaired => 1,
        ArgBankLayout::LeadingFpPrefix => 2,
    });
    e.seq(bank, |e, (r, w)| {
        e.u16(r.0);
        e.u16(w.bits())
    });
    e.finish()
}

pub fn provenance_key(p: &Provenance, sites: &[(Site, Site)]) -> Key<IrTag> {
    let mut e = Encoder::new(b"provenance");
    e.len(p.len());
    for (site, bundle) in p {
        e.site(*site);
        e.seq(bundle, |e, s| {
            e.address(s.address);
            e.bytes(&s.bytes)
        })
    }
    e.seq(sites, |e, (a, b)| {
        e.site(*a);
        e.site(*b)
    });
    e.finish()
}

/// The caller supplies live bytes and the trusted lifter, never wire IR for
/// machine evidence. This constructor admits one complete architectural window.
#[derive(Clone, Debug)]
pub struct Program {
    origin: Origin,
    machine: MachineKind,
    abi: Key<AbiTag>,
    original: Arc<OwnedVerifiedFunction>,
    provenance: Key<IrTag>,
    boundary: ReturnBoundary,
}
impl Program {
    pub fn supplied(
        entry: Address,
        machine: MachineKind,
        abi: &Abi<'_>,
        body: Function,
    ) -> Result<Self, String> {
        let original = Arc::new(OwnedVerifiedFunction::verify(body).map_err(|e| e.to_string())?);
        let source = ir_key(original.function());
        Ok(Self {
            origin: Origin::SuppliedIr { entry, source },
            machine,
            abi: abi_key(abi, &[]),
            original,
            provenance: provenance_key(&Provenance::new(), &[]),
            boundary: ReturnBoundary::IrReturn,
        })
    }
    pub fn lift(
        machine: MachineKind,
        abi: &Abi<'_>,
        lifter: &impl Lifter,
        base: u64,
        image: &[u8],
        entry: Address,
    ) -> Result<Self, String> {
        machine
            .profile()
            .canonicalize_pc(entry.context, entry.pc)
            .map_err(|_| "invalid entry")?;
        let offset = entry
            .pc
            .checked_sub(base)
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("entry outside image")?;
        let bytes = image.get(offset..).ok_or("entry outside image")?;
        let lifted = lifter.lift(Window {
            address: entry,
            bytes,
        })?;
        let size = NonZeroU64::new(lifted.len as u64).ok_or("empty lift")?;
        let code = bytes.get(..lifted.len).ok_or("truncated lift")?;
        base.checked_add(image.len() as u64 - 1)
            .ok_or("wrapping image")?;
        if !matches!(
            (machine, abi.code_pointer),
            (MachineKind::GbaAapcs, CodePointerKind::GbaInterwork)
                | (MachineKind::MipsO32N64, CodePointerKind::MipsO32)
                | (
                    MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus,
                    CodePointerKind::X86Long
                )
        ) {
            return Err("machine/ABI mismatch".into());
        }
        let mut i = Encoder::new(b"image");
        i.tag(machine.tag());
        i.bytes(image);
        let image_id = i.finish();
        let mut m = Encoder::new(b"executable-map");
        m.key(image_id);
        m.u64(base);
        m.len(image.len());
        m.address(entry);
        m.u64(size.get());
        let mut b = Encoder::new(b"machine-body");
        b.address(entry);
        b.bytes(code);
        let origin = Origin::Machine(MappedBody {
            image: image_id,
            mapping: m.finish(),
            entry,
            extents: vec![Extent {
                start: entry,
                bytes: size,
            }]
            .into(),
            bytes: b.finish(),
        });
        let bank: Vec<_> = (0..=u16::MAX)
            .filter_map(|r| lifter.register(RegId(r)).map(|d| (d.id, d.width)))
            .collect();
        let original =
            Arc::new(OwnedVerifiedFunction::verify(lifted.function).map_err(|e| e.to_string())?);
        Ok(Self {
            origin,
            machine,
            abi: abi_key(abi, &bank),
            original,
            provenance: provenance_key(&lifted.provenance, &[]),
            boundary: ReturnBoundary::from_abi(abi, entry)?,
        })
    }
    pub fn entry(&self) -> Address {
        self.origin.entry()
    }
    pub fn boundary(&self) -> ReturnBoundary {
        self.boundary
    }
    pub fn shared_original(&self) -> Arc<OwnedVerifiedFunction> {
        Arc::clone(&self.original)
    }
    pub fn original(&self) -> &OwnedVerifiedFunction {
        &self.original
    }
    pub fn origin(&self) -> &Origin {
        &self.origin
    }
    pub fn machine(&self) -> MachineKind {
        self.machine
    }
    pub fn abi(&self) -> Key<AbiTag> {
        self.abi
    }
}

#[derive(Clone, Debug)]
pub struct Subject {
    origin: Origin,
    machine: MachineKind,
    abi: Key<AbiTag>,
    layer: BodyLayer,
    original_ir: Key<IrTag>,
    canonical_ir: Key<IrTag>,
    provenance: Key<IrTag>,
    semantics: SemanticsVersion,
    host: Key<SemanticsTag>,
    observation: Key<ObservationTag>,
    dependencies: Key<DependencyTag>,
    id: Key<SubjectTag>,
}
impl Subject {
    pub fn new(
        p: &Program,
        o: &Observation,
        deps: &[wire::Dependency],
        premises: &[Key<EnvironmentTag>],
    ) -> Result<Self, String> {
        o.host.validate()?;
        let mut d = Encoder::new(b"dependencies");
        d.seq(deps, |e, x| x.encode(e));
        d.seq(premises, |e, k| e.key(*k));
        let dependencies = d.finish();
        let mut e = Encoder::new(b"subject");
        e.address(p.entry());
        e.tag(p.machine.tag());
        e.key(p.abi);
        let layer = match &p.origin {
            Origin::SuppliedIr { source, .. } => {
                e.tag(0);
                e.key(*source);
                BodyLayer::SuppliedIr
            }
            Origin::Machine(body) => {
                e.tag(1);
                e.key(body.image);
                e.key(body.mapping);
                e.key(body.bytes);
                e.seq(&body.extents, |e, x| {
                    e.address(x.start);
                    e.u64(x.bytes.get())
                });
                BodyLayer::Lifted
            }
        };
        let original_ir = ir_key(p.original.function());
        e.key(original_ir);
        e.key(original_ir);
        e.key(p.provenance);
        for v in [
            VERSION.lifter,
            VERSION.linker,
            VERSION.canonicalizer,
            VERSION.interpreter,
            VERSION.memory,
            VERSION.receipt,
        ] {
            e.u32(v)
        }
        e.key(o.host.id());
        e.key(o.id());
        e.key(dependencies);
        Ok(Self {
            origin: p.origin.clone(),
            machine: p.machine,
            abi: p.abi,
            layer,
            original_ir,
            canonical_ir: original_ir,
            provenance: p.provenance,
            semantics: VERSION,
            host: o.host.id(),
            observation: o.id(),
            dependencies,
            id: e.finish(),
        })
    }
    pub fn id(&self) -> Key<SubjectTag> {
        self.id
    }
    pub fn origin(&self) -> &Origin {
        &self.origin
    }
    pub fn host(&self) -> Key<SemanticsTag> {
        self.host
    }
    pub fn observation(&self) -> Key<ObservationTag> {
        self.observation
    }
    pub fn record(&self) -> wire::SubjectRecord {
        wire::SubjectRecord {
            id: self.id.0,
            entry: self.origin.entry().into(),
            machine: self.machine.tag(),
            abi: self.abi.0,
            layer: match self.layer {
                BodyLayer::Lifted => 0,
                BodyLayer::CanonicalDiscovery => 1,
                BodyLayer::CanonicalFaults => 2,
                BodyLayer::CanonicalTerminators => 3,
                BodyLayer::SuppliedIr => 4,
            },
            original: self.original_ir.0,
            canonical: self.canonical_ir.0,
            provenance: self.provenance.0,
            versions: [
                self.semantics.lifter,
                self.semantics.linker,
                self.semantics.canonicalizer,
                self.semantics.interpreter,
                self.semantics.memory,
                self.semantics.receipt,
            ],
            host: self.host.0,
            observation: self.observation.0,
            dependencies: self.dependencies.0,
            machine_bytes: match &self.origin {
                Origin::Machine(m) => Some((m.image.0, m.mapping.0, m.bytes.0)),
                Origin::SuppliedIr { .. } => None,
            },
        }
    }
}

pub fn invocation_key(
    subject: Key<SubjectTag>,
    site: Site,
    target: Address,
    resume: Address,
) -> Key<InvocationTag> {
    let mut e = Encoder::new(b"invocation");
    e.key(subject);
    e.site(site);
    e.address(target);
    e.address(resume);
    e.finish()
}
pub fn premise_key(axiom: &Axiom) -> Key<EnvironmentTag> {
    let mut e = Encoder::new(b"premise");
    e.axiom(axiom);
    e.finish()
}
