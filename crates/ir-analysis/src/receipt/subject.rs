pub use super::encode::ir_key;
use super::*;
use arch_common::{
    Abi, ArgBankLayout, CodePointerKind, Lifter, PointerDisplacement, ReturnAddress,
    MachineTarget, StackCongruence, Window, call::LiftedCall,
};
use ir_core::{
    ast::{BlockId, Function, Term},
    provenance::{Provenance, Site},
};
use std::{collections::BTreeMap, num::NonZeroU64};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MachineKind {
    X86SysVElf64,
    X86Win64Pe32Plus,
    GbaAapcs,
    MipsO32N64,
}
impl MachineKind {
    pub fn image_key(self, file: &[u8]) -> Key<ImageTag> {
        let mut i = Encoder::new(b"image");
        i.tag(self.tag());
        i.bytes(file);
        i.finish()
    }
    pub fn target(self) -> MachineTarget {
        match self {
            Self::X86SysVElf64 => MachineTarget::X86_SYSV,
            Self::X86Win64Pe32Plus => MachineTarget::X86_WIN64,
            Self::GbaAapcs => MachineTarget::GBA,
            Self::MipsO32N64 => MachineTarget::MIPS_O32,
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
    memory: 2,
    receipt: 5,
};
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Extent {
    pub start: Address,
    pub bytes: NonZeroU64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MappedBody {
    pub policy: arch_common::X86LiftPolicy,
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
    fn lift_policy(&self) -> arch_common::X86LiftPolicy {
        match self {
            Self::Machine(m) => m.policy,
            Self::SuppliedIr { .. } => arch_common::X86LiftPolicy::default(),
        }
    }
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
    /// Ordinary writable bytes [entry SP - below, entry SP + above),
    /// including the dynamic near-return token and any ABI home space.
    ReturnWindow { below: u64, above: NonZeroU64 },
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
    /// All host requests advance the ordinal, only trap notifications are visible.
    TrapNotifications,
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
                Flat64 | GbaPhysical | MipsSignExtended32,
                RejectContractViolation,
                RequireCompletion,
                Flat,
                OrderedStores | Reject,
                Selected
            ) | (
                X86Canonical48,
                RejectContractViolation,
                RequireCompletion,
                ReturnWindow { .. },
                OrderedStores,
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
                Flat | AbiPrivateLocals | HiddenWindow { .. },
                OrderedHost,
                PublicAtEventsAndFinal
            ) | (
                Flat64 | X86Canonical48,
                FaultWholeAccess,
                ObservableFirstAccess,
                Flat | HiddenWindow { .. },
                TrapNotifications,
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
            StackPolicy::ReturnWindow { below, above } => {
                e.tag(3);
                e.u64(below);
                e.u64(above.get());
            }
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
            EventPolicy::TrapNotifications => 4,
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

#[derive(Debug)]
pub struct MachineBody {
    /// Loader placement shared by the image, independent of section layout.
    pub base: u64,
    pub mapped_start: u64,
    pub file_offset: u64,
    pub mapped_len: u64,
    pub stack: StackCongruence,
    pub sp: RegId,
    pub home: u16,
    pub registers: BTreeMap<RegId, Width>,
    pub calls: BTreeMap<BlockId, LiftedCall>,
    pub provenance: Arc<Provenance>,
    ordinary_rets: BTreeSet<Site>,
    specialized: bool,
}

impl MachineBody {
    /// An actual ordinary near RET, not a jump to a coincidentally equal PC
    /// and not RET imm16 (even with a zero immediate).
    pub fn ordinary_ret(&self, site: Site) -> bool {
        self.ordinary_rets.contains(&site)
    }

    pub fn ordinary_rets(&self) -> &BTreeSet<Site> {
        &self.ordinary_rets
    }
}

/// The caller supplies live bytes and the trusted lifter, never wire IR for
/// machine evidence.
#[derive(Clone, Debug)]
pub struct Program {
    origin: Origin,
    machine: MachineKind,
    abi: Key<AbiTag>,
    original: Arc<crate::CanonicalBody>,
    provenance: Key<IrTag>,
    boundary: Option<ReturnBoundary>,
    body: Option<Arc<MachineBody>>,
    // Live, entry-independent restrictions. The receipt mapping key also
    // binds the entry and its extents, so it cannot be compared across calls.
    code_restrictions: Option<Key<MapTag>>,
}
impl Program {
    pub fn supplied(
        entry: Address,
        machine: MachineKind,
        abi: &Abi<'_>,
        body: Function,
    ) -> Result<Self, String> {
        let original = Arc::new(crate::CanonicalBody::new(entry, body, Provenance::new()).map_err(|e| e.to_string())?);
        let source = ir_key(original.function());
        Ok(Self {
            origin: Origin::SuppliedIr { entry, source },
            machine,
            abi: abi_key(abi, &[]),
            original,
            provenance: provenance_key(&Provenance::new(), &[]),
            boundary: None,
            body: None,
            code_restrictions: None,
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
        Self::linked(machine, abi, lifter, base, image, entry, &[entry])
    }

    /// Relift the selected machine windows, preserving all setup operations.
    /// The only synthesized code is the linker's explicit call/resume edge.
    pub fn linked(
        machine: MachineKind,
        abi: &Abi<'_>,
        lifter: &impl Lifter,
        base: u64,
        image: &[u8],
        entry: Address,
        windows: &[Address],
    ) -> Result<Self, String> {
        Self::mapped(machine, abi, lifter, base, (image,base,image), entry, windows)
    }

    /// A file-backed executable submapping. Identity binds the complete file,
    /// its placement and each decoded instruction, not a detached function.
    pub fn mapped(
        machine: MachineKind, abi: &Abi<'_>, lifter: &impl Lifter, base: u64,
        (file,placement,image): (&[u8],u64,&[u8]), entry: Address, windows: &[Address],
    ) -> Result<Self,String> {
        use crate::view::attach_call;
        let offset = (image.as_ptr() as usize).checked_sub(file.as_ptr() as usize)
            .filter(|&start| start.checked_add(image.len()).is_some_and(|end|end<=file.len()))
            .ok_or("executable mapping not backed by file")?;
        let target = machine.target();
        if abi != target.abi() { return Err("machine/ABI mismatch".into()); }
        let stack = abi.entry_stack_congruence();
        let home = abi.call_stack_home;
        let pc = target.pc(entry.context, entry.pc).map_err(|e| e.to_string())?;
        let boundary = target.return_boundary(pc).map_err(|e| e.to_string())?;
        image
            .len()
            .checked_sub(1)
            .and_then(|n| base.checked_add(n as u64))
            .ok_or("empty or wrapping image")?;
        let mut units = BTreeMap::new();
        let mut transfers = BTreeMap::new();
        for &address in windows {
            target.pc(address.context, address.pc)
                .map_err(|_| "invalid machine PC")?;
            let offset = address
                .pc
                .checked_sub(base)
                .and_then(|n| usize::try_from(n).ok())
                .ok_or("window outside image")?;
            let bytes = image.get(offset..).ok_or("window outside image")?;
            let mut unit = lifter.lift(Window { address, bytes })?;
            if unit.len == 0 || unit.len > bytes.len() {
                return Err("empty or truncated lift".into());
            }
            unit.bind_origins(address);
            if let Some((block, _)) = unit.exits.call_site() {
                let call = LiftedCall::capture(target, &unit)?;
                if call.source() != address {
                    return Err("wrong transfer provenance".into());
                }
                let resume = attach_call(&mut unit, abi.pointer_width)?.ok_or("missing call")?;
                transfers.insert((address, block), (call, resume));
            }
            if units.insert(address, unit).is_some() {
                return Err("duplicate machine window".into());
            }
        }
        let (function, provenance, sources) =
            ir_passes::cfg::link_with_phase_sources(entry, &units, |_, _| true)?;
        let mut calls = BTreeMap::new();
        let mut used = BTreeSet::new();
        for (i, &(source, local)) in sources.iter().enumerate() {
            used.insert(source);
            if let Term::Call { continuation, .. } = &function.blocks[i].term {
                let &(call, resume) = transfers.get(&(source, local)).ok_or("unattributed call")?;
                if sources.get(continuation.block.0 as usize) != Some(&(source, resume)) {
                    return Err("wrong linked continuation".into());
                }
                calls.insert(BlockId(i as u32), call);
            }
        }
        if used.len() != units.len() {
            return Err("unreachable machine window".into());
        }
        let image_id = machine.image_key(file);
        let mut m = Encoder::new(b"executable-map");
        let policy = lifter.x86_policy();
        m.lift_policy(policy);
        m.key(image_id);
        m.u64(placement);
        m.u64(base);
        m.len(file.len());
        // The only executable range is this file-backed slice. Everything
        // outside it is excluded even if the decoded extents are identical.
        m.len(offset);
        m.len(image.len());
        m.address(entry);
        let mut b = Encoder::new(b"machine-body");
        let mut extents = Vec::with_capacity(units.len());
        for (start, unit) in units {
            let offset = (start.pc - base) as usize;
            let bytes = NonZeroU64::new(unit.len as u64).ok_or("empty lift")?;
            extents.push(Extent { start, bytes });
            m.address(start);
            m.u64(bytes.get());
            b.address(start);
            b.bytes(&image[offset..offset + unit.len]);
        }
        let windows = extents.iter().map(|e| (e.start, e.start.pc + (e.bytes.get() - 1))).collect();
        let origin = Origin::Machine(MappedBody {
            policy,
            image: image_id,
            mapping: m.finish(),
            entry,
            extents: extents.into(),
            bytes: b.finish(),
        });
        let bank: Vec<_> = target.bank().physical().collect();
        let verified = ir_passes::VerifiedBody::canonical(function, provenance)?;
        let original = Arc::new(crate::LiftedBody::decoded(entry, verified, windows, BTreeMap::new(), false).into_canonical());
        let provenance = original.shared_provenance();
        let ordinary_rets = provenance
            .iter()
            .filter_map(|(&site, b)| {
                b.first()
                    .is_some_and(|s| lifter.is_ordinary_near_return(&s.bytes))
                    .then_some(site)
            })
            .collect();
        Ok(Self {
            origin,
            machine,
            abi: abi_key(abi, &bank),
            original,
            provenance: provenance_key(&provenance, &[]),
            code_restrictions: None,
            boundary: Some(boundary),
            body: Some(Arc::new(MachineBody {
                base: placement,
                mapped_start: base,
                file_offset: offset as u64,
                mapped_len: image.len() as u64,
                stack,
                sp: abi.stack_pointer,
                home,
                registers: bank.into_iter().collect(),
                calls,
                provenance,
                ordinary_rets,
                specialized: lifter.specialized(),
            })),
        })
    }
    /// Bind an executable subset of the backing image. Modes and half-open
    /// ranges are permissions; all bytes outside the union are excluded.
    pub fn restrict_code(mut self, ranges: impl IntoIterator<Item = (Address, u64)>) -> Result<Self, String> {
        let Origin::Machine(body) = &mut self.origin else { return Err("not a machine mapping".into()) };
        let mut ranges: Vec<_> = ranges.into_iter().collect();
        ranges.sort_unstable();
        let mut normalized = Vec::<(Address,u64)>::new();
        for (start,end) in ranges {
            if start.pc >= end { return Err("empty code range".into()); }
            if let Some((prev,last)) = normalized.last_mut() && prev.context == start.context && *last >= start.pc {
                *last = (*last).max(end);
            } else { normalized.push((start,end)); }
        }
        for extent in &body.extents {
            let n = normalized.partition_point(|(start,_)| *start <= extent.start);
            if n == 0 || normalized[n-1].0.context != extent.start.context
                || extent.start.pc.checked_add(extent.bytes.get()).is_none_or(|end| end > normalized[n-1].1) {
                return Err("decoded extent outside executable range".into());
            }
        }
        let mut e = Encoder::new(b"executable-permissions");
        e.key(body.mapping);
        e.seq(&normalized, |e,(start,end)| { e.address(*start); e.u64(*end); });
        body.mapping = e.finish();
        // Keep the entire chain: a later restriction cannot erase an
        // earlier exclusion. Never feed this identity into a wire digest.
        let mut policy = Encoder::domain(b"live-executable-restrictions");
        policy.option(self.code_restrictions, |e, key| e.key(key));
        policy.seq(&normalized, |e,(start,end)| { e.address(*start); e.u64(*end); });
        self.code_restrictions = Some(policy.finish());
        Ok(self)
    }

    /// Compare live machine mappings independently of the decoded entries.
    /// Restrictions must agree at every normalized `restrict_code` step.
    pub fn same_executable_policy(&self, other: &Self) -> bool {
        let (Origin::Machine(a), Origin::Machine(b)) = (self.origin(), other.origin()) else {
            return false;
        };
        let (Some(x), Some(y)) = (self.machine_body(), other.machine_body()) else {
            return false;
        };
        self.machine == other.machine && a.image == b.image && a.policy == b.policy
            && self.code_restrictions == other.code_restrictions
            && (x.base, x.mapped_start, x.file_offset, x.mapped_len)
                == (y.base, y.mapped_start, y.file_offset, y.mapped_len)
    }

    /// Select only a machine ABI known to this checker, never an ABI proposed
    /// by the package. The fingerprint includes the live register bank.
    pub fn stack_abi(&self) -> Option<&'static Abi<'static>> {
        let boundary = self.boundary()?;
        if !matches!(boundary.storage(), arch_common::call::ReturnStorage::Stack { .. }) { return None; }
        let abi = boundary.target().abi();
        let bank: Vec<_> = self.machine_body()?.registers.iter().map(|(&r,&w)| (r,w)).collect();
        (abi_key(abi,&bank) == self.abi).then_some(abi)
    }
    pub fn machine_body(&self) -> Option<&MachineBody> {
        self.body.as_deref()
    }
    pub fn entry(&self) -> Address {
        self.origin.entry()
    }
    pub fn boundary(&self) -> Option<ReturnBoundary> {
        self.boundary
    }
    pub fn shared_original(&self) -> Arc<OwnedVerifiedFunction> {
        self.original.shared_verified()
    }
    pub fn original(&self) -> &OwnedVerifiedFunction {
        self.original.verified()
    }
    /// The original verified machine IR, never the projected receipt model.
    pub fn machine_original(&self) -> Option<Arc<crate::CanonicalBody>> {
        self.body.as_ref().map(|_| Arc::clone(&self.original))
    }
    pub fn origin(&self) -> &Origin {
        &self.origin
    }
    pub fn lift_policy(&self) -> arch_common::X86LiftPolicy {
        self.origin.lift_policy()
    }
    /// Live decoder premises, independent of the serialized x86 lift policy.
    pub fn specialized(&self) -> bool {
        self.machine_body().is_some_and(|body| body.specialized)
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
        let policy = self.origin.lift_policy();
        wire::SubjectRecord {
            id: self.id.0,
            canonical_memory: policy.canonical_memory,
            canonical_control_targets: policy.canonical_control_targets,
            assume_default_mxcsr: policy.default_mxcsr,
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
/// A control-state premise at every modeled scalar SSE operation, not a
/// constraint on just the entry register or on rounding/sticky flag bits.
pub fn default_mxcsr_key() -> Key<EnvironmentTag> {
    Encoder::new(b"x86:each-modeled-sse:mxcsr&!0x603f==0x1f80").finish()
}

pub fn premise_key(axiom: &Axiom) -> Key<EnvironmentTag> {
    let mut e = Encoder::new(b"premise");
    e.axiom(axiom);
    e.finish()
}
