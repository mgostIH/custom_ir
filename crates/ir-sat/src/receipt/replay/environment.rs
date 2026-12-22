use super::*;
use crate::equiv::ObservationKind as Kind;
use ir_eval::{Event, MachineEnv};
use spec::RegionKind;
use std::ops::Range;

pub(super) struct Environment<'a> {
    bodies: &'a OriginalBodies,
    contract: spec::Contract,
    layout: Option<(Vec<spec::PhysicalComponent>, BTreeMap<u64, RegionKind>)>,
    regs: BTreeMap<RegId, Bits>,
    ram: Arc<BTreeMap<u64, u8>>,
    default: Option<u8>,
    hidden: Range<u64>,
    replies: &'a [RecordedReply],
    pub(super) cursor: usize,
    // Notifications advance the host ordinal without consuming a reply.
    ordinal: u64,
    pub(super) site: Site,
    pub(super) path: Vec<CallOccurrence>,
    pub(super) trace: ReplayTrace,
    pub(super) fault: Option<Fault>,
    events: Vec<ConcreteEvent>,
    stores: Vec<spec::Store>,
}

fn invalid(reason: &str) -> Refusal {
    Refusal::Invalid(reason.into())
}

fn canonical(a: u64) -> bool {
    ((a << 16) as i64 >> 16) as u64 == a
}
pub(in crate::receipt) fn physical(rule: AddressRule, a: u64) -> Result<u64, Refusal> {
    match rule {
        AddressRule::GbaPhysical if a > u64::from(u32::MAX) => Err(Refusal::MappingMismatch),
        AddressRule::X86Canonical48 if !canonical(a) => Err(Refusal::MappingMismatch),
        AddressRule::MipsSignExtended32 => {
            let full = i64::from(a as u32 as i32) as u64;
            if a != full && a > u64::from(u32::MAX) {
                return Err(Refusal::MappingMismatch);
            }
            Ok(full)
        }
        AddressRule::Flat64 | AddressRule::GbaPhysical | AddressRule::X86Canonical48 => Ok(a),
    }
}

pub(in crate::receipt) fn memory_contract(
    d: &wire::Domain,
    h: &HostContract,
) -> Result<spec::Contract, Refusal> {
    let mut contract = spec::Contract {
        binary_bus: if d.gba {
            spec::Bus::Gba
        } else {
            spec::Bus::Flat
        },
        ..Default::default()
    };
    for r in &d.regions {
        let base = r.absolute_base()?;
        let mut region = super::super::region(r)?;
        let start = physical(h.address, base)?;
        region.span = ByteSpan::absolute(start, r.span.len.get())?;
        let last = r
            .bytes
            .len()
            .checked_sub(1)
            .ok_or(Refusal::MappingMismatch)? as u64;
        let end = base.checked_add(last).ok_or(Refusal::MappingMismatch)?;
        if physical(h.address, end)?.checked_sub(start) != Some(last) {
            return Err(Refusal::MappingMismatch);
        }
        if region.kind == RegionKind::MmioWrite && h.events != EventPolicy::OrderedStores {
            return Err(Refusal::HostMismatch);
        }
        contract.regions.push(region);
    }
    contract.validate_domain()?;
    Ok(contract)
}

impl<'a> Environment<'a> {
    pub(super) fn new(
        bodies: &'a OriginalBodies,
        initial: &mut InitialState,
        replies: &'a [RecordedReply],
    ) -> Result<Self, Refusal> {
        let d = &bodies.domain;
        let h = &bodies.observation.host;
        let root = &bodies.programs[&bodies.entry];
        let params = &root.original().function().params;
        if initial.params.len() > params.len()
            || params
                .iter()
                .zip(&initial.params)
                .any(|(b, v)| b.width != v.width())
        {
            return Err(invalid("parameter domain"));
        }
        if bodies.binary_args.is_empty() && initial.params.len() < params.len() {
            let mut args = std::mem::take(&mut initial.params).into_vec();
            args.extend(
                params[args.len()..]
                    .iter()
                    .map(|b| Bits::from_u64(b.width, 0)),
            );
            initial.params = args.into();
        }
        if !d.registers.is_sorted_by(|l, r| l.reg < r.reg)
            || !d.regions.is_sorted_by(|l, r| l.span <= r.span)
        {
            return Err(invalid("noncanonical domain"));
        }
        for reg in &d.registers {
            reg.validate().map_err(Refusal::Invalid)?;
            if root
                .machine_body()
                .is_some_and(|b| b.registers.get(&reg.reg) != Some(&reg.width))
            {
                return Err(invalid("invalid register range or bank"));
            }
            let init = interface::to_word_init(reg)?;
            let default_val = match &init {
                spec::WordInit::Full(w) => Bits::from_u64(*w, 0),
                spec::WordInit::Fixed(b) => b.clone(),
                spec::WordInit::Range { lo, .. } => lo.clone(),
            };
            let value = initial.registers.entry(reg.reg).or_insert(default_val);
            if value.width() != reg.width {
                return Err(invalid("entry register wrong width"));
            }
            if !init.contains(value) {
                return Err(invalid("entry register outside domain"));
            }
        }
        if initial.registers.len() != d.registers.len() {
            return Err(invalid("undeclared entry register"));
        }
        if root.machine_body().is_some()
            && root.machine() == MachineKind::MipsO32N64
            && initial
                .registers
                .get(&RegId(0))
                .is_some_and(|v| v.low_u64() != 0)
        {
            return Err(Refusal::AbiMismatch);
        }
        let resolve = |mut span: ByteSpan| -> Result<u64, Refusal> {
            if span.base == Base::EntrySp {
                span.base = Base::EntryReg(root.machine_body().ok_or(Refusal::AbiMismatch)?.sp);
            }
            if h.address == AddressRule::MipsSignExtended32 && let Base::EntryReg(r) = span.base
                && let Some(v) = initial.registers.get(&r) && v.width() == Width::B64
                && v.low_u64() as i32 as i64 as u64 != v.low_u64() { return Err(Refusal::MappingMismatch); }
            Ok(spec::Contract::resolve_frozen_span(&initial.registers, span, h.address)?)
        };
        let mut contract = if d.regions.iter().any(|r| !matches!(r.span.base, Base::Absolute(_)) || r.span.displacement != 0) {
            let mut resolved = d.clone();
            for r in &mut resolved.regions {
                r.span = ByteSpan::absolute(resolve(r.span)?, r.span.len.get())?;
            }
            memory_contract(&resolved, h)?
        } else { memory_contract(d, h)? };
        if let StackPolicy::ReturnWindow { below, above } = h.stack {
            let sp = root.machine_body().ok_or(Refusal::AbiMismatch)?.sp;
            let top = initial.registers.get(&sp).ok_or(Refusal::AbiMismatch)?.low_u64();
            let base = top.checked_sub(below).ok_or(Refusal::AbiMismatch)?;
            let last = top.checked_add(above.get() - 1).ok_or(Refusal::AbiMismatch)?;
            let len = below.checked_add(above.get()).filter(|&n| n <= wire::MAX_RECORD as u64)
                .ok_or(Refusal::Budget("return window"))?;
            if !canonical(base) || !canonical(last) || (base ^ last) >> 47 != 0 {
                return Err(Refusal::AbiMismatch);
            }
            if contract.locate(base, len as usize).is_none() {
                contract.regions.push(spec::Region::absolute(base, vec![spec::Byte::ANY; len as usize], RegionKind::Ram)?);
            }
        }
        let bounded = h.immutable_write == ImmutableWrite::RejectContractViolation;
        if bounded && initial.default_byte.is_some() {
            return Err(invalid("default outside explicit map"));
        }
        if !bounded {
            initial.default_byte.get_or_insert(0);
        }
        if h.address == AddressRule::MipsSignExtended32 {
            for (a, v) in std::mem::take(&mut initial.memory) {
                if initial.memory.insert(physical(h.address, a)?, v).is_some() {
                    return Err(Refusal::Overlap);
                }
            }
        }
        for &a in initial.memory.keys() {
            physical(h.address, a)?;
            if bounded && contract.locate(a, 1).is_none() {
                return Err(Refusal::MappingMismatch);
            }
        }
        let merged = contract.has_overlaps().then(|| contract.physical_layout()).transpose()?;
        for region in &contract.regions {
            let start = region.absolute_base()?;
            for (i, b) in region.bytes.iter().enumerate() {
                let a = start + i as u64;
                let b = merged.as_ref().map_or(b, |(_, bytes)| &bytes[&a].0);
                if region.kind == RegionKind::MmioWrite {
                    if initial.memory.contains_key(&a) {
                        return Err(Refusal::MappingMismatch);
                    }
                    continue;
                }
                let v = initial.memory.entry(a).or_insert(b.value);
                if *v & !b.free != b.value {
                    return Err(invalid("entry byte violates fixed bits"));
                }
            }
        }
        // Bind only after completing both registers and raw entry bytes.
        if !bodies.binary_args.is_empty() {
            let mut args = Vec::with_capacity(params.len());
            for (index, source) in bodies.binary_args.iter().enumerate() {
                let value = match source {
                    spec::Source::Constant(value) => value.clone(),
                    spec::Source::Register(r) => initial.registers.get(r).ok_or(Refusal::UnprovedGuard)?.clone(),
                    spec::Source::Memory(m) => {
                        let base = resolve(m.span)?;
                        let bytes = (0..m.span.len.get()).map(|i| {
                            let a = base.checked_add(i).ok_or(Refusal::MappingMismatch)?;
                            initial.memory.get(&a).copied().ok_or(Refusal::MappingMismatch)
                        }).collect::<Result<Vec<_>, _>>()?;
                        match m.endian {
                            Endian::Little => Bits::from_le_bytes(m.width()?, &bytes),
                            Endian::Big => Bits::from_be_bytes(m.width()?, &bytes),
                        }
                    }
                };
                if initial.params.get(index).is_some_and(|v| *v != value) {
                    return Err(invalid("parameter differs from entry binding"));
                }
                args.push(value);
            }
            initial.params = args.into();
        }
        let hidden = match h.stack {
            StackPolicy::HiddenWindow { sp, below, align } => {
                let v = initial.registers.get(&sp).ok_or(Refusal::AbiMismatch)?;
                let top = v.low_u64();
                if v.width().bits() > 64 || !top.is_multiple_of(align.get()) {
                    return Err(Refusal::AbiMismatch);
                }
                let bottom = top.checked_sub(below.get()).ok_or(Refusal::AbiMismatch)?;
                physical(h.address, bottom)?;
                physical(h.address, top)?;
                bottom..top
            }
            StackPolicy::Flat | StackPolicy::ReturnWindow { .. } => 0..0,
            StackPolicy::AbiPrivateLocals => return Err(Refusal::HostMismatch),
        };
        let trace = ReplayTrace::new(
            bodies.subject(),
            &initial.params,
            &initial.registers,
            &initial.memory,
            initial.default_byte,
        );
        let layout = if contract.has_overlaps() {
            let (components, bytes) = contract.physical_layout().map_err(Refusal::Invalid)?;
            let kinds = bytes.into_iter().map(|(a, (_, k))| (a, k)).collect();
            Some((components, kinds))
        } else {
            None
        };
        Ok(Self {
            bodies,
            contract,
            layout,
            regs: initial.registers.clone(),
            ram: Arc::new(initial.memory.clone()),
            default: initial.default_byte,
            hidden,
            replies,
            cursor: 0,
            ordinal: 0,
            site: Site::Term(BlockId(0)),
            path: Vec::new(),
            trace,
            fault: None,
            events: Vec::new(),
            stores: Vec::new(),
        })
    }

    fn host(&self) -> &HostContract {
        &self.bodies.observation.host
    }
    pub(super) fn reg(&self, r: RegId) -> Result<&Bits, Refusal> {
        self.regs
            .get(&r)
            .ok_or_else(|| invalid("undeclared register"))
    }
    pub(super) fn check_pointer(&self, a: u64) -> Result<(), Refusal> {
        physical(self.host().address, a)?;
        match self.bodies.programs[&self.bodies.entry].machine() {
            MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus if !canonical(a) => {
                Err(Refusal::AbiMismatch)
            }
            MachineKind::MipsO32N64 if i64::from(a as u32 as i32) as u64 != a => {
                Err(Refusal::AbiMismatch)
            }
            MachineKind::X86SysVElf64
            | MachineKind::X86Win64Pe32Plus
            | MachineKind::GbaAapcs
            | MachineKind::MipsO32N64 => Ok(()),
        }
    }
    fn kind(&self, a: u64) -> Option<RegionKind> {
        if let Some((_, kinds)) = &self.layout {
            return kinds.get(&a).copied();
        }
        self.contract
            .locate(a, 1)
            .map(|(i, _)| self.contract.regions[i].kind)
    }
    pub(super) fn stack_range(&self, sp: u64, len: u64) -> Result<(), Refusal> {
        self.check_pointer(sp.checked_add(len - 1).ok_or(Refusal::AbiMismatch)?)?;
        if (0..len).any(|i| !self.mapped(sp + i, true)) {
            return Err(Refusal::MappingMismatch);
        }
        Ok(())
    }
    pub(super) fn slot(&self, sp: u64) -> Result<u64, Refusal> {
        let mut bytes = [0; 8];
        for (i, v) in bytes.iter_mut().enumerate() {
            *v = self.byte(sp + i as u64)?;
        }
        Ok(u64::from_le_bytes(bytes))
    }
    fn mapped(&self, a: u64, write: bool) -> bool {
        match self.kind(a) {
            Some(RegionKind::MmioWrite) => false,
            Some(RegionKind::ReadOnly) => !write,
            Some(RegionKind::ObservedRam | RegionKind::Ram) => true,
            None => self.default.is_some(),
        }
    }
    fn byte(&self, a: u64) -> Result<u8, Refusal> {
        self.ram
            .get(&a)
            .copied()
            .or(self.default)
            .ok_or(Refusal::MappingMismatch)
    }
    fn base(&self, base: Base, initial: &InitialState) -> Result<Bits, Refusal> {
        let reg = match base {
            Base::Absolute(a) => return Ok(Bits::from_u64(Width::B64, a)),
            Base::EntryReg(r) => r,
            Base::EntrySp => {
                self.bodies.programs[&self.bodies.entry]
                    .machine_body()
                    .ok_or(Refusal::AbiMismatch)?
                    .sp
            }
        };
        initial
            .registers
            .get(&reg)
            .filter(|v| v.width().bits() <= 64)
            .cloned()
            .ok_or(Refusal::UnprovedGuard)
    }
    fn span(
        &self,
        span: ByteSpan,
        initial: &InitialState,
    ) -> Result<std::ops::RangeInclusive<u64>, Refusal> {
        let root = &self.bodies.programs[&self.bodies.entry];
        let rule = match (root.machine_body(), root.machine()) {
            (Some(_), MachineKind::MipsO32N64) => AddressRule::MipsSignExtended32,
            (Some(_), MachineKind::GbaAapcs) => AddressRule::GbaPhysical,
            _ => self.host().address,
        };
        let raw_bits = self.base(span.base, initial)?;
        let raw = raw_bits.low_u64();
        let base = if rule == AddressRule::MipsSignExtended32
            && !matches!(span.base, Base::Absolute(_))
            && raw_bits.width().bits() == 32
        {
            physical(rule, i64::from(raw as u32 as i32) as u64)?
        } else {
            physical(rule, raw)?
        };
        if rule == AddressRule::MipsSignExtended32
            && !matches!(span.base, Base::Absolute(_))
            && raw_bits.width().bits() == 64
            && raw != base
        {
            return Err(Refusal::MappingMismatch);
        }
        let word = matches!(rule, AddressRule::MipsSignExtended32 | AddressRule::GbaPhysical);
        let x = if word { u64::from(base as u32) } else { base };
        let start = x.checked_add_signed(span.displacement).ok_or(Refusal::MappingMismatch)?;
        let n = span.len.get() - 1;
        let end = start.checked_add(n).ok_or(Refusal::MappingMismatch)?;
        if word && end > u64::from(u32::MAX) { return Err(Refusal::MappingMismatch); }
        let (start, end) = (physical(rule, start)?, physical(rule, end)?);
        if end.checked_sub(start) != Some(n)
            || matches!(rule, AddressRule::MipsSignExtended32 | AddressRule::X86Canonical48)
                && ((base ^ start) | (base ^ end)) >> 63 != 0 {
            return Err(Refusal::MappingMismatch);
        }
        if n >= wire::MAX_RECORD as u64 {
            return Err(Refusal::Budget("snapshot bytes"));
        }
        Ok(start..=end)
    }
    fn snapshot(&self, span: ByteSpan, initial: &InitialState) -> Result<Vec<u8>, Refusal> {
        self.span(span, initial)?
            .map(|a| {
                if !self.mapped(a, false) {
                    return Err(Refusal::MappingMismatch);
                }
                self.byte(a)
            })
            .collect()
    }
    pub(super) fn check_premises(&self, initial: &InitialState) -> Result<(), Refusal> {
        for requirement in &self.bodies.premises.conjuncts {
            let holds = match requirement {
                // Token::capture already decoded the physical entry slot/link
                // and verified the owning ABI's stack congruence.
                Requirement::StackCongruent | Requirement::ValidReturnToken => self.bodies.programs
                    [&self.bodies.entry].machine_body().is_some(),
                Requirement::Aligned { base, alignment } => {
                    self.base(*base, initial)?.low_u64().is_multiple_of(alignment.get())
                }
                Requirement::Mapped { range, write } => {
                    self.span(*range, initial)?.all(|a| self.mapped(a, *write))
                }
                Requirement::NonWrapping(s) => {
                    self.span(*s, initial)?;
                    true
                }
                Requirement::Disjoint(a, b) => {
                    let a = self.span(*a, initial)?;
                    let b = self.span(*b, initial)?;
                    a.end() < b.start() || b.end() < a.start()
                }
                Requirement::Immutable { range, content } => {
                    self.span(*range, initial)?
                        .all(|a| self.kind(a) == Some(RegionKind::ReadOnly))
                        && immutable_key(&self.snapshot(*range, initial)?) == *content
                }
                Requirement::Predicate(p) => {
                    let f = p.body().function();
                    let mut args = Vec::new();
                    for (src, binding) in p.arguments().iter().zip(&f.params) {
                        args.push(match src {
                            ValueSource::Register {
                                when: Moment::Entry,
                                reg,
                            } => self.reg(*reg)?.clone(),
                            ValueSource::Parameter(i) => initial
                                .params
                                .get(*i as usize)
                                .ok_or(Refusal::UnprovedGuard)?
                                .clone(),
                            ValueSource::Constant(bits) => bits.clone(),
                            ValueSource::Bytes {
                                when: Moment::Entry,
                                range,
                                endian,
                            } => {
                                let b = self.snapshot(*range, initial)?;
                                match endian {
                                    Endian::Little => Bits::from_le_bytes(binding.width, &b),
                                    Endian::Big => Bits::from_be_bytes(binding.width, &b),
                                }
                            }
                            ValueSource::Register {
                                when: Moment::Exit, ..
                            }
                            | ValueSource::Bytes {
                                when: Moment::Exit, ..
                            } => return Err(Refusal::UnprovedGuard),
                        });
                    }
                    let steps = f.blocks.iter().map(|b| b.insts.len() + 1).sum();
                    Interpreter::new(f)?
                        .start(&args)?
                        .run(&mut ir_eval::memory::Ram::default(), steps)?
                        == Transfer::Return(vec![Bits::from_u64(Width::B1, 1)])
                }
            };
            if !holds {
                return Err(Refusal::UnprovedGuard);
            }
        }
        Ok(())
    }

    fn access(
        &mut self,
        address: u64,
        access: Access,
        value: Option<&Bits>,
    ) -> Result<Option<Bits>, String> {
        let write = value.is_some();
        let n = usize::from(access.width.bits() / 8);
        let rule = self.host().address;
        let fault = Fault {
            address,
            access,
            write,
        };
        let fail = |env: &mut Self| {
            if matches!(
                env.host().fault,
                FaultPolicy::ObservableKind | FaultPolicy::ObservableFirstAccess
            ) {
                env.fault = Some(fault);
            }
            "memory transfer outside contract".to_string()
        };
        let Ok(start) = self.contract.binary_bus.physical(address, access) else {
            return Err(fail(self));
        };
        let Some(last) = start.checked_add(n as u64 - 1) else {
            return Err(fail(self));
        };
        let a = physical(rule, start).map_err(|e| e.to_string())?;
        if rule == AddressRule::MipsSignExtended32 && a != start && self.bodies.programs[&self.bodies.entry].machine_body().is_some() {
            return Err("non-sign-extended O32 CPU address".into());
        }
        let end = physical(rule, last).map_err(|e| e.to_string())?;
        if end.checked_sub(a) != Some(n as u64 - 1) {
            return Err("discontinuous address".into());
        }
        let bounded = self.host().immutable_write == ImmutableWrite::RejectContractViolation;
        let kind = if let Some((components, _)) = &self.layout {
            components
                .iter()
                .find(|c| a >= c.start && end <= c.end)
                .map(|c| c.kind)
        } else {
            self.contract
                .locate(a, n)
                .map(|(i, _)| self.contract.regions[i].kind)
        };
        if bounded && kind.is_none() {
            return Err(fail(self));
        }
        if let Some(value) = value {
            if self.host().immutable_write != ImmutableWrite::IgnoreCoveredBytes
                && (a..=end).any(|p| self.kind(p) == Some(RegionKind::ReadOnly))
            {
                return Err(fail(self));
            }
            if self.host().events == EventPolicy::OrderedStores
                && (a..=end).any(|p| matches!(self.kind(p), Some(RegionKind::ObservedRam | RegionKind::MmioWrite)))
            {
                self.stores.push(spec::Store {
                    address,
                    access,
                    value: value.clone(),
                });
            }
            if kind != Some(RegionKind::MmioWrite) {
                let mut bytes = value.to_le_bytes();
                if access.endian == Endian::Big {
                    bytes.reverse();
                }
                for (p, b) in (a..=end).zip(bytes) {
                    if self.kind(p) != Some(RegionKind::ReadOnly) {
                        Arc::make_mut(&mut self.ram).insert(p, b);
                    }
                }
            }
            Ok(None)
        } else {
            if kind == Some(RegionKind::MmioWrite) {
                return Err(fail(self));
            }
            let bytes = (a..=end)
                .map(|p| self.byte(p))
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| e.to_string())?;
            Ok(Some(match access.endian {
                Endian::Big => Bits::from_be_bytes(access.width, &bytes),
                Endian::Little => Bits::from_le_bytes(access.width, &bytes),
            }))
        }
    }

    fn public_memory(&self) -> Arc<BTreeMap<u64, u8>> {
        let mut memory = Arc::clone(&self.ram);
        if !self.hidden.is_empty()
            || self
                .contract
                .regions
                .iter()
                .any(|r| r.kind == RegionKind::ReadOnly)
        {
            Arc::make_mut(&mut memory).retain(|a, _| {
                !self.hidden.contains(a) && self.kind(*a) != Some(RegionKind::ReadOnly)
            });
        }
        memory
    }
    fn request(&mut self, kind: Kind, payload: Option<&Bits>) -> Result<Option<Bits>, String> {
        let visible = HostEvent::Request.visible(self.host().events).ok_or("host request not permitted")?;
        let record = self.replies.get(self.cursor).ok_or("missing reply")?;
        if record.key.ordinal != self.ordinal
            || record.key.site != self.site
            || record.key.invocation.0.as_ref() != self.path
        {
            return Err("reply occurrence mismatch".into());
        }
        let (value, registers) = match (kind, &record.reply) {
            (Kind::ReadInput(id, w), Reply::Input { source, value })
                if id == *source && w == value.width() =>
            {
                (Some(value), None)
            }
            (Kind::Barrier(ir_core::ast::BarrierReason::Fence), Reply::Barrier {
                reason: ir_core::ast::BarrierReason::Fence, registers,
            }) if *registers == self.regs => (None, Some(registers)),
            // No executable device/architecture adapter backs this tape. Its
            // proposed post-state is not evidence of concrete execution.
            (Kind::DeviceRead(..) | Kind::DeviceWrite(..) | Kind::Barrier(_), _) => {
                return Err("untrusted host poststate".into());
            }
            _ => return Err("reply does not match request".into()),
        };
        if visible {
            self.events.push(ConcreteEvent {
                key: record.key.clone(),
                request: kind,
                payload: payload.cloned(),
                registers: if registers.is_some() {
                    self.regs.clone()
                } else {
                    BTreeMap::new()
                },
                memory: if self.host().memory == MemoryObservation::PublicAtEventsAndFinal {
                    self.public_memory()
                } else {
                    Arc::default()
                },
            });
        }
        self.trace.response(value, registers);
        self.cursor += 1;
        self.ordinal += 1;
        Ok(value.cloned())
    }
    pub(super) fn observe(
        &mut self,
        exit: Option<Exit>,
        target: Option<Address>,
        point: Option<ReplayPoint>,
        returned: Vec<Bits>,
        results: Vec<Bits>,
        initial: &InitialState,
    ) -> Result<ConcreteObservation, Refusal> {
        let o = &self.bodies.observation;
        if let Some(stop) = &exit {
            match (o.exits, stop) {
                (ExitObservation::AllFinite, _)
                | (_, Exit::Returned)
                | (ExitObservation::ReturnAndTarget, Exit::Indirect(_)) => (),
                _ => return Err(Refusal::UnsupportedObservation),
            }
        }
        let mut registers = BTreeMap::new();
        if !matches!(exit, Some(Exit::Fault(_))) {
            for &r in &o.registers {
                registers.insert(r, self.reg(r)?.clone());
            }
        }
        let memory = match o.host.memory {
            MemoryObservation::None => BTreeMap::new(),
            MemoryObservation::PublicFinal | MemoryObservation::PublicAtEventsAndFinal => {
                let mut memory = self.public_memory();
                self.ram = Arc::default();
                std::mem::take(Arc::make_mut(&mut memory))
            }
            MemoryObservation::Selected => {
                let mut memory = BTreeMap::new();
                for &span in &o.words {
                    for a in self.span(span, initial)? {
                        if !self.mapped(a, false) {
                            return Err(Refusal::MappingMismatch);
                        }
                        memory.insert(a, self.byte(a)?);
                    }
                }
                memory
            }
        };
        Ok(ConcreteObservation {
            exit,
            target,
            point,
            registers,
            memory,
            returned: returned.into(),
            results: results.into(),
            events: std::mem::take(&mut self.events).into(),
            stores: std::mem::take(&mut self.stores).into(),
        })
    }
}
impl MachineEnv for Environment<'_> {
    fn memory_address(&self, operand: &Bits) -> u64 {
        spec::cpu_address(self.host().address, operand)
    }

    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(r, w) => self
                .regs
                .get(&r)
                .filter(|v| v.width() == w)
                .cloned()
                .map(Some)
                .ok_or_else(|| format!("undeclared or wrong-width register {}", r.0)),
            Event::WriteReg(r, v) => {
                if let Some(slot) = self.regs.get_mut(&r).filter(|b| b.width() == v.width()) {
                    slot.clone_from(v);
                } else if self.bodies.programs[&self.bodies.entry].machine_body()
                    .is_some_and(|m| m.registers.get(&r) == Some(&v.width())) {
                    self.regs.insert(r,v.clone());
                } else { return Err(format!("undeclared or wrong-width register {}",r.0)); }
                Ok(None)
            }
            Event::ReadMem(a, access) => self.access(a, access, None),
            Event::WriteMem(a, access, v) => self.access(a, access, Some(v)),
            Event::ReadInput(id, w) => self.request(Kind::ReadInput(id, w), None),
            Event::DeviceRead(id, w) => self.request(Kind::DeviceRead(id, w), None),
            Event::DeviceWrite(id, v) => self.request(Kind::DeviceWrite(id, v.width()), Some(v)),
            Event::Barrier(k) => self.request(Kind::Barrier(k), None),
            Event::Trap(reason @ TrapReason::Arch(_)) => {
                if HostEvent::Notification.visible(self.host().events).ok_or("host request not permitted")? {
                    self.events.push(ConcreteEvent {
                        key: EventKey {
                            invocation: InvocationPath(self.path.clone().into()),
                            site: self.site,
                            ordinal: self.ordinal,
                        },
                        request: Kind::Trap(reason),
                        payload: None,
                        registers: BTreeMap::new(),
                        memory: if self.host().memory == MemoryObservation::PublicAtEventsAndFinal {
                            self.public_memory()
                        } else {
                            Arc::default()
                        },
                    });
                }
                self.ordinal += 1;
                Ok(None)
            }
            Event::Trap(_) => Err("unsupported synthetic trap notification".into()),
        }
    }
}
