use std::collections::{BTreeMap, BTreeSet};

use ir_core::{ast::{Op, RegId}, verify::verify};

use super::*;

/// Only the physical byte-RAM windows are modeled; their mirrors would need
/// aliasing across independently declared regions. Cartridge windows are
/// read-only. Other parts of the bus have behaviors this model does not cover.
#[derive(Clone, Copy, PartialEq, Eq)]
enum GbaWindow {
    Ewram,
    Iwram,
    Io,
    CartridgeRom,
    SaveBus,
    Unsupported,
}

impl GbaWindow {
    fn at(address: u64) -> Self {
        match address {
            0x0200_0000..=0x0203_ffff => Self::Ewram,
            0x0300_0000..=0x0300_7fff => Self::Iwram,
            0x0400_0000..=0x0400_03ff => Self::Io,
            0x0800_0000..=0x0dff_ffff => Self::CartridgeRom,
            0x0e00_0000..=0x0fff_ffff => Self::SaveBus,
            _ => Self::Unsupported,
        }
    }

    fn allows(self, kind: RegionKind) -> bool {
        match self {
            Self::Ewram | Self::Iwram => matches!(kind, RegionKind::Ram | RegionKind::ObservedRam | RegionKind::ReadOnly),
            Self::CartridgeRom => kind == RegionKind::ReadOnly,
            Self::Io => kind == RegionKind::MmioWrite,
            Self::SaveBus | Self::Unsupported => false,
        }
    }

    fn validate(base: u64, last: u64, kind: RegionKind) -> Result<(), String> {
        let window = Self::at(base);
        let last_window = Self::at(last);
        // Cartridge GPIO repeats in each wait-state bank. EEPROM can occupy
        // the final bank; without a cartridge-device contract it is not ROM.
        if window == Self::CartridgeRom && ([0x0800_00c4,0x0a00_00c4,0x0c00_00c4].iter()
            .any(|&gpio| base < gpio + 6 && last >= gpio) || last >= 0x0d00_0000 && base < 0x0e00_0000) {
            return Err("GBA region intersects unsupported cartridge GPIO or EEPROM".into());
        }
        if window == last_window && window.allows(kind) {
            return Ok(());
        }
        let reason = if last > u64::from(u32::MAX) {
            "exceeds the 32-bit GBA address space"
        } else if window != last_window {
            "straddles GBA bus windows"
        } else {
            match window {
                Self::Ewram | Self::Iwram => "is over ordinary GBA RAM (not I/O MMIO)",
                Self::Io => "is over GBA I/O MMIO (only write monitoring is modeled)",
                Self::CartridgeRom => "is over read-only cartridge ROM",
                Self::SaveBus => "is on the cartridge save bus (its 8-bit lanes are not modeled)",
                Self::Unsupported => "is outside the modeled GBA bus windows (RAM mirrors are not supported)",
            }
        };
        Err(format!("invalid {kind:?} region {base:#010x}..={last:#010x}: {reason}"))
    }
}

/// An invalid transfer description is not evidence that the guest faulted.
#[derive(Debug)]
pub(super) enum MemoryError {
    Fault(String),
    Invalid(String),
}

impl From<MemoryError> for String {
    fn from(error: MemoryError) -> Self {
        match error {
            MemoryError::Fault(reason) | MemoryError::Invalid(reason) => reason,
        }
    }
}

impl Bus {
    /// Address of the first physical byte in this explicitly supplied memory model.
    /// `align` constrains the original CPU address; a checked aligned-analysis
    /// lift cannot establish its precondition by rounding the address down first.
    pub fn physical(self, address: u64, access: Access) -> Result<u64, String> {
        self.checked_physical(address, access).map_err(Into::into)
    }

    pub(super) fn checked_physical(self, address: u64, access: Access) -> Result<u64, MemoryError> {
        if !access.width.bits().is_multiple_of(8) || !access.align.is_power_of_two() {
            return Err(MemoryError::Invalid(format!("unsupported memory access {access:?}")));
        }
        let size = access.width.bits() / 8;
        if self == Self::Gba && (address > u64::from(u32::MAX) || access.endian != Endian::Little
            || !matches!(size, 1 | 2 | 4) || !(access.align == 1 || access.align == size)) {
            return Err(MemoryError::Invalid(format!("unsupported GBA bus access: {access:?}")));
        }
        // Only a supported access can fault on its original CPU alignment.
        if !address.is_multiple_of(u64::from(access.align)) {
            return Err(MemoryError::Fault(format!("alignment precondition failed at {address:#x}: {access:?}")));
        }
        Ok(match self {
            Self::Flat => address,
            Self::Gba => address & !u64::from(size - 1),
        })
    }
}

/// Connected physical interval of compatible overlapping regions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct PhysicalComponent {
    pub start: u64,
    pub end: u64,
    pub kind: RegionKind,
}

pub(crate) type PhysicalLayout = (Vec<PhysicalComponent>, BTreeMap<u64, (Byte, RegionKind)>);

impl Contract {
    /// Proof conditions of the actual lift and every selected callee, even
    /// when the enclosing function has no SSE operations of its own.
    pub fn proof_premises(&self) -> BTreeSet<crate::receipt::PremiseId> {
        let mut ids: BTreeSet<_> = self.calls.iter().flat_map(|plan| plan.premises()).copied().collect();
        if self.machine.as_ref().is_some_and(|p| p.lift_policy().default_mxcsr) {
            ids.insert(crate::receipt::PremiseId::default_mxcsr());
        }
        ids
    }

    /// Successful-execution specifications require representable physical
    /// ranges. MachineReturn additionally requires a valid entry return token.
    /// Unlike exception-inclusive RAM comparison, a trap cannot satisfy this interface.
    pub fn address_rule(&self) -> AddressRule {
        use crate::receipt::MachineKind;
        match self.machine.as_ref().map(|p| p.machine()) {
            Some(MachineKind::MipsO32N64) => AddressRule::MipsSignExtended32,
            Some(MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus) => AddressRule::X86Canonical48,
            _ if self.binary_bus == Bus::Gba || self.spec_bus == Bus::Gba => AddressRule::GbaPhysical,
            _ => AddressRule::Flat64,
        }
    }

    pub(crate) fn bound_span(&self, mut span: ByteSpan) -> Result<ByteSpan, String> {
        if span.base == Base::EntrySp {
            let body = self.machine.as_ref().and_then(|p| p.machine_body()).ok_or("missing machine SP binding")?;
            span.base = Base::EntryReg(body.sp);
        }
        Ok(span)
    }

    pub fn resolve(&self, regs: &BTreeMap<RegId, Bits>, span: ByteSpan) -> Result<u64, String> {
        let span = self.bound_span(span)?;
        let rule = self.address_rule();
        if let Base::EntryReg(r) = span.base
            && let Some(v) = regs.get(&r)
            && rule == AddressRule::MipsSignExtended32 && v.width().bits() == 64
            && v.low_u64() != i64::from(v.low_u64() as u32 as i32) as u64
        {
            return Err("non-sign-extended MIPS O32 entry pointer".into());
        }
        Self::resolve_frozen_span(regs, span, rule)
    }

    pub(crate) fn dynamic_layout(&self) -> bool {
        self.regions.iter().any(|r| !matches!(r.span.base, Base::Absolute(_)))
    }

    /// The concrete memory host always sees resolved, canonical physical intervals.
    pub(crate) fn frozen(&self, regs: &BTreeMap<RegId, Bits>) -> Result<std::borrow::Cow<'_, Self>, String> {
        use std::borrow::Cow;
        if !self.dynamic_layout() && self.address_rule() != AddressRule::MipsSignExtended32 {
            return Ok(Cow::Borrowed(self));
        }
        let mut frozen = self.clone();
        for r in &mut frozen.regions {
            r.span = ByteSpan::absolute(self.resolve(regs, r.span)?, r.span.len.get())?;
        }
        frozen.validate_domain()?;
        Ok(Cow::Owned(frozen))
    }

    /// True if any two declared regions share at least one physical byte,
    /// or if a region wraps past `u64::MAX` (fail closed).
    pub(crate) fn has_overlaps(&self) -> bool {
        let mut spans = Vec::with_capacity(self.regions.len());
        for r in &self.regions {
            let Some(last) = r.bytes.len().checked_sub(1) else {
                continue;
            };
            let Ok(base) = r.absolute_base() else { return true };
            let Some(end) = base.checked_add(last as u64) else { return true };
            spans.push((base, end));
        }
        spans.sort_unstable();
        spans.windows(2).any(|p| p[0].1 >= p[1].0)
    }

    /// Merge compatible overlapping regions into connected physical components
    /// and conjunctive per-byte initializer constraints. Single source of truth
    /// shared by domain validation, sampling, and `PhysicalMemory`.
    pub(crate) fn physical_layout(&self) -> Result<PhysicalLayout, String> {
        let mut bytes: BTreeMap<u64, (Byte, RegionKind)> = BTreeMap::new();
        let mut raw_spans: Vec<PhysicalComponent> = Vec::with_capacity(self.regions.len());
        for r in &self.regions {
            let len = r.bytes.len();
            if len == 0 {
                continue;
            }
            let base = r.absolute_base()?;
            let end = base.checked_add((len - 1) as u64).ok_or("wrapping interface region")?;
            raw_spans.push(PhysicalComponent {
                start: base,
                end,
                kind: r.kind,
            });
            for (i, &byte) in r.bytes.iter().enumerate() {
                let addr = base + i as u64;
                if let Some((prev_byte, prev_kind)) = bytes.get_mut(&addr) {
                    let compatible = matches!(
                        (*prev_kind, r.kind),
                        (RegionKind::Ram | RegionKind::ObservedRam, RegionKind::Ram | RegionKind::ObservedRam)
                            | (RegionKind::ReadOnly, RegionKind::ReadOnly)
                    );
                    if !compatible {
                        return Err(format!("incompatible overlapping regions at {addr:#x}"));
                    }
                    if (prev_byte.value ^ byte.value) & !(prev_byte.free | byte.free) != 0 {
                        return Err(format!("contradictory overlapping region initializers at {addr:#x}"));
                    }
                    if r.kind == RegionKind::ObservedRam {
                        *prev_kind = RegionKind::ObservedRam;
                    }
                    prev_byte.value |= byte.value;
                    prev_byte.free &= byte.free;
                } else {
                    bytes.insert(addr, (byte, r.kind));
                }
            }
        }
        // Only merge windows that strictly overlap (not merely adjacent), so
        // unrelated adjacent Ram/ReadOnly/MmioWrite windows remain distinct.
        raw_spans.sort_by_key(|c| (c.start, c.end));
        let mut components: Vec<PhysicalComponent> = Vec::new();
        for span in raw_spans {
            if let Some(prev) = components.last_mut()
                && span.start <= prev.end
            {
                prev.end = prev.end.max(span.end);
                if span.kind == RegionKind::ObservedRam {
                    prev.kind = RegionKind::ObservedRam;
                }
            } else {
                components.push(span);
            }
        }
        Ok((components, bytes))
    }

    /// Resolve an entry-relative byte span against frozen invocation-entry registers
    /// under `rule` without machine-width wrapping.
    pub(crate) fn resolve_frozen_span(
        regs: &BTreeMap<RegId, Bits>,
        span: ir_analysis::receipt::ByteSpan,
        rule: ir_analysis::receipt::AddressRule,
    ) -> Result<u64, String> {
        use ir_analysis::receipt::{AddressRule, Base};
        let raw_base = match span.base {
            Base::Absolute(a) => a,
            Base::EntryReg(r) => {
                let raw = regs
                    .get(&r)
                    .ok_or_else(|| format!("missing entry base register r{}", r.0))?;
                if raw.width().bits() > 64 {
                    return Err("precondition base register wider than 64 bits".into());
                }
                raw.low_u64()
            }
            Base::EntrySp => {
                return Err("symbolic EntrySp byte span requires an explicit machine SP binding".into());
            }
        };
        let normalize = |a: u64| -> Result<u64, String> {
            match rule {
                AddressRule::GbaPhysical if a > u64::from(u32::MAX) => Err("GBA address exceeds 32 bits".into()),
                AddressRule::X86Canonical48 if !arch_common::registers::x86::canonical(a) => {
                    Err("non-canonical x86-64 address".into())
                }
                AddressRule::MipsSignExtended32 => {
                    let full = i64::from(a as u32 as i32) as u64;
                    if a != full && a > u64::from(u32::MAX) {
                        return Err("non-sign-extended MIPS O32 address".into());
                    }
                    Ok(full)
                }
                AddressRule::Flat64 | AddressRule::GbaPhysical | AddressRule::X86Canonical48 => Ok(a),
            }
        };
        let base = normalize(raw_base)?;
        let word = matches!(rule, AddressRule::MipsSignExtended32 | AddressRule::GbaPhysical);
        let x = if word { u64::from(base as u32) } else { base };
        let start = x
            .checked_add_signed(span.displacement)
            .ok_or("wrapping byte span displacement")?;
        let n = span.len.get() - 1;
        let end = start.checked_add(n).ok_or("wrapping resolved byte span end")?;
        if word && end > u64::from(u32::MAX) {
            return Err("resolved 32-bit byte span exceeds u32::MAX".into());
        }
        let (start, end) = (normalize(start)?, normalize(end)?);
        if end.checked_sub(start) != Some(n)
            || (matches!(rule, AddressRule::MipsSignExtended32 | AddressRule::X86Canonical48)
                && ((base ^ start) | (base ^ end)) >> 63 != 0)
        {
            return Err("resolved byte span crosses address-space half".into());
        }
        Ok(start)
    }

    /// Look up a nonempty raw byte range, requiring it to fit entirely in one
    /// declared region. The index is also its index in `Case::memory`.
    pub fn locate(&self, address: u64, len: usize) -> Option<(usize, usize)> {
        if len == 0 { return None }
        self.regions.iter().enumerate().find_map(|(i, r)| {
            let off = usize::try_from(address.checked_sub(r.absolute_base().ok()?)?).ok()?;
            (off <= r.bytes.len().checked_sub(len)?).then_some((i, off))
        })
    }

    pub(super) fn memory_word(&self, slot: MemoryWord) -> Result<Width, String> {
        let width = slot.width()?;
        let span = self.bound_span(slot.span)?;
        let position = |s: ByteSpan| -> Result<i128, String> {
            Ok(match s.base {
                Base::Absolute(_) => self.resolve(&BTreeMap::new(), s)?.into(),
                Base::EntryReg(_) | Base::EntrySp => s.displacement.into(),
            })
        };
        let start = position(span)?;
        let end = start + i128::from(span.len.get());
        // Require a connected cover in a single entry coordinate. Adjacent
        // unrelated windows cannot jointly authorize a straddling transfer.
        let mut ranges = Vec::new();
        for r in self.regions.iter().filter(|r| r.kind != RegionKind::MmioWrite) {
            let outer = self.bound_span(r.span)?;
            if outer.base == span.base || matches!((outer.base, span.base), (Base::Absolute(_), Base::Absolute(_))) {
                let a = position(outer)?;
                let b = a + i128::from(outer.len.get());
                if a <= start && end <= b { return Ok(width); }
                ranges.push((a, b));
            }
        }
        ranges.sort_unstable();
        let mut through = start;
        for (a, b) in ranges {
            if a <= start || a < through {
                through = through.max(b);
                if through >= end { return Ok(width); }
            }
        }
        Err(format!("interface memory word {slot:?} is not a readable mapped byte range"))
    }

    fn input_width(&self, source: &Source) -> Result<Width, String> {
        match source {
            Source::Constant(bits) => Ok(bits.width()),
            Source::Register(r) => self.registers.get(r).map(WordInit::width)
                .ok_or_else(|| format!("undeclared entry register {}", r.0)),
            Source::Memory(slot) => self.memory_word(*slot),
        }
    }

    fn side(&self, f: &Function, params: &[Source]) -> Result<BTreeMap<RegId, Width>, String> {
        verify(f)?;
        if let Some(program) = &self.machine {
            let body = program.machine_body();
            if body.is_none() && f.blocks.iter().any(|b| matches!(b.term, ir_core::ast::Term::Call { .. })) {
                return Err("supplied O32 addressing does not support calls".into());
            }
            for (&reg, init) in &self.registers {
                let width = match body {
                    Some(body) => body.registers.get(&reg).copied(),
                    // validate_subject admitted only a call-free O32 comparison.
                    None => program.machine().target().bank().width(reg),
                };
                if width != Some(init.width()) {
                    return Err(format!("invalid machine register r{} width", reg.0));
                }
            }
        }
        if params.len() != f.params.len() { return Err(format!("{}: incorrect interface parameter count", f.name)) }
        for (binding, param) in f.params.iter().zip(params) {
            if self.input_width(param)? != binding.width {
                return Err(format!("{}: parameter {} has incompatible interface width", f.name, binding.id.0));
            }
        }
        let mut widths: BTreeMap<_,_> = self.registers.iter().map(|(&r, init)| (r, init.width())).collect();
        for inst in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Op::ReadReg(r, w) | Op::WriteReg(r, w) = inst.op
                && widths.insert(r, w).is_some_and(|prev| prev != w) {
                return Err(format!("{}: inconsistent width of register {}", f.name, r.0));
            }
        }
        Ok(widths)
    }

    fn output_width(&self, place: Output, f: &Function, registers: &BTreeMap<RegId, Width>, exit: BinaryExit) -> Result<Width, String> {
        match place {
            Output::Return(n) => {
                if exit != BinaryExit::Return { return Err("indirect machine return has no explicit SSA results".into()) }
                f.returns.get(n).copied().ok_or_else(|| format!("{}: no return value {n}", f.name))
            }
            Output::Register(id) => registers.get(&id).copied()
                .ok_or_else(|| format!("{}: no declared or accessed register {}", f.name, id.0)),
            Output::Memory(slot) => self.memory_word(slot),
        }
    }

    /// Check both typed interfaces and the shared input domain before invoking
    /// a backend. All accepted domains are nonempty; an impossible range cannot
    /// turn an arbitrary candidate spec into a vacuous proof.
    pub fn validate(&self, binary: &Function, spec: &Function) -> Result<(), String> {
        self.validate_subject(binary)?;
        let lhs = self.side(binary, &self.binary_args)?;
        let rhs = self.side(spec, &self.spec_args)?;
        for &(a, b) in &self.outputs {
            let left = self.output_width(a, binary, &lhs, self.binary_exit)?;
            let right = self.output_width(b, spec, &rhs, BinaryExit::Return)?;
            if left != right { return Err(format!("output mapping {a:?} ({left}) vs {b:?} ({right}) has incompatible widths")); }
        }
        if let Some(plan) = &self.calls {
            plan.validate(binary, self).map_err(|e| e.to_string())?;
        }
        if let Some(predicate) = &self.postcondition {
            use crate::receipt::{Moment, ValueSource};
            for (arg, param) in predicate.arguments().iter().zip(&predicate.body().function().params) {
                let width = match arg {
                    ValueSource::Register { when: Moment::Entry, reg } => self.registers.get(reg).map(WordInit::width),
                    ValueSource::Register { when: Moment::Exit, reg } => lhs.get(reg).copied(),
                    ValueSource::Constant(value) => Some(value.width()),
                    ValueSource::Bytes { .. } | ValueSource::Parameter(_) => None,
                };
                if width != Some(param.width) {
                    return Err("unavailable or wrong-width snapshot binding".into());
                }
            }
        }
        if self.postcondition.is_none() && self.outputs.is_empty() && self.preserved.is_empty()
            && !self.regions.iter().any(|r| matches!(r.kind, RegionKind::ObservedRam | RegionKind::MmioWrite)) {
            return Err("empty observation contract: map an output, preserve a register, or monitor stores".into());
        }
        Ok(())
    }

    /// Check the binary's typed interface and the input domain, as a binary-only query
    /// ([`super::reachable_call`], [`super::reachable_access`]) needs.
    pub fn validate_binary(&self, binary: &Function) -> Result<(), String> {
        self.validate_subject(binary)?;
        let lhs = self.side(binary, &self.binary_args)?;
        for &(place, _) in &self.outputs {
            self.output_width(place, binary, &lhs, self.binary_exit)?;
        }
        if let Some(plan) = &self.calls {
            plan.validate(binary, self).map_err(|e| e.to_string())?;
        }
        Ok(())
    }

    fn validate_subject(&self, binary: &Function) -> Result<(), String> {
        if let Some(p) = &self.machine {
            if p.machine_body().is_none() {
                // A patched O32 lift supplies only signed pointer semantics for
                // an explicit exit. It cannot authorize returns or call sites.
                let fr0 = arch_common::registers::mips::MIPS;
                if p.machine() != crate::receipt::MachineKind::MipsO32N64
                    || p.abi() != crate::receipt::abi_key(&arch_common::abi::O32, &[])
                    || p.entry().context != fr0 || self.symbolic_undefined_flags
                    || !matches!(self.binary_exit, BinaryExit::Indirect(at) if at.context == fr0)
                    || self.binary_bus != Bus::Flat || self.spec_bus != Bus::Flat
                    || self.calls.is_some() || self.site_axioms.is_some()
                    || p.original().function() != binary
                {
                    return Err("contract is not bound to the original live machine body".into());
                }
            } else if ir_analysis::receipt::ir_key(p.original().function()) != ir_analysis::receipt::ir_key(binary) {
                return Err("contract is not bound to the original live machine body".into());
            }
        } else if self.binary_exit == BinaryExit::MachineReturn {
            return Err("MachineReturn requires an original live machine body".into());
        }
        self.validate_domain()?;
        if let Some(requires) = &self.requires {
            use crate::receipt::{Moment, Requirement};
            let widths = self.registers.iter().map(|(&r, v)| (r, v.width())).collect();
            let mapped = self.regions.iter().filter(|r| r.kind != RegionKind::MmioWrite).map(|r| r.span).collect::<Vec<_>>();
            for req in &requires.conjuncts {
                if let Requirement::Predicate(pred) = req {
                    pred.validate_against(Moment::Entry, &widths, &[], &mapped)?;
                } else {
                    return Err("only pure entry predicates are supported in Contract.requires".into());
                }
            }
        }
        Ok(())
    }

    pub(crate) fn validate_domain(&self) -> Result<(), String> {
        for (&r, init) in &self.registers {
            init.validate()
                .map_err(|e| format!("invalid unsigned entry domain for register {}: {e}", r.0))?;
        }
        let mut spans = Vec::with_capacity(self.regions.len());
        for r in &self.regions {
            if r.span.len.get() != r.bytes.len() as u64 {
                return Err("unmapped bytes: region size does not match its span".into());
            }
            match self.bound_span(r.span)?.base {
                Base::Absolute(_) => {
                    let base = self.resolve(&BTreeMap::new(), r.span)?;
                    let end = base + (r.span.len.get() - 1);
                    if self.binary_bus == Bus::Gba || self.spec_bus == Bus::Gba {
                        GbaWindow::validate(base, end, r.kind)?;
                    }
                    spans.push((base, end));
                }
                Base::EntryReg(reg) => {
                    if self.registers.get(&reg).is_none_or(|v| v.width().bits() > 64) {
                        return Err("missing or wide region base register".into());
                    }
                }
                Base::EntrySp => unreachable!("bound stack base"),
            }
            if r.bytes.iter().any(|b| b.value & b.free != 0) {
                return Err(format!("fixed and symbolic bits overlap in region {:?}", r.span));
            }
            if r.kind == RegionKind::MmioWrite && r.bytes.iter().any(|b| *b != Byte::fixed(0)) {
                return Err("write-only MMIO has no initial data; use fixed zero extent bytes".into());
            }
        }
        spans.sort_unstable();
        if !self.dynamic_layout() && spans.windows(2).any(|p| p[0].1 >= p[1].0) {
            self.physical_layout()?;
        }
        let mut saved = BTreeSet::new();
        for &r in &self.preserved {
            if !self.registers.contains_key(&r) || !saved.insert(r) {
                return Err(format!("undeclared or duplicate preserved register {}", r.0));
            }
        }
        Ok(())
    }

    /// Check a supplied/replayed model against the declared input constraints.
    pub fn validate_case(&self, case: &Case) -> Result<(), String> {
        if self.registers.len() != case.registers.len() || self.regions.len() != case.memory.len() {
            return Err("counterexample has the wrong number of registers or memory regions".into());
        }
        for (&reg, init) in &self.registers {
            let value = case.registers.get(&reg).ok_or_else(|| format!("missing register {}", reg.0))?;
            let allowed = init.contains(value);
            if !allowed { return Err(format!("register {} outside its input domain", reg.0)) }
        }
        for (region, input) in self.regions.iter().zip(&case.memory) {
            if input.len() != region.bytes.len() || input.iter().zip(&region.bytes).any(|(&n, byte)| n & !byte.free != byte.value) {
                return Err(format!("invalid initial bytes for region {:?}", region.span));
            }
        }
        let frozen = self.frozen(&case.registers)?;
        if frozen.has_overlaps() {
            let mut physical: BTreeMap<u64, u8> = BTreeMap::new();
            for (region, input) in frozen.regions.iter().zip(&case.memory) {
                let base = region.absolute_base()?;
                for (i, &value) in input.iter().enumerate() {
                    let addr = base + i as u64;
                    if let Some(&prev) = physical.get(&addr)
                        && prev != value
                    {
                        return Err(format!("inconsistent overlapping alias byte at {addr:#x}: {prev:#x} != {value:#x}"));
                    }
                    physical.insert(addr, value);
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;

    #[test]
    fn observation_mapping_rejects_straddles_and_impossible_domains() -> Result<(), String> {
        let f = parse("fn @byte() -> bv8 {\nentry:\n ret 0:bv8\n}")?;
        let byte = MemoryWord::absolute(u64::MAX, Width::B8, Endian::Little).expect("valid word");
        let mut c = Contract {
            regions: vec![Region::absolute(u64::MAX, vec![Byte::ANY], RegionKind::Ram).expect("valid region")],
            outputs: vec![(Output::Memory(byte), Output::Return(0))],
            ..Default::default()
        };
        c.validate(&f, &f)?;
        assert_eq!(c.locate(u64::MAX, 1), Some((0, 0)));
        assert_eq!(c.locate(u64::MAX - 1, 1), None);
        assert_eq!(c.locate(u64::MAX, 2), None);
        assert!(WordInit::range(Bits::from_u64(Width::B8, 2), Bits::from_u64(Width::B8, 1)).is_err());
        assert!(WordInit::range(Bits::from_u64(Width::B8, 0), Bits::from_u64(Width::B16, 1)).is_err());
        c.registers.insert(RegId(0), WordInit::Range {
            lo: Bits::from_u64(Width::B8, 2),
            hi: Bits::from_u64(Width::B8, 1),
        });
        assert!(c.validate(&f, &f).is_err());
        c.registers.insert(RegId(0), WordInit::Full(Width::new(128).expect("128-bit width")));
        assert!(c.validate(&f, &f).is_ok());
        Ok(())
    }

    #[test]
    fn gba_map_accepts_only_the_supported_kinds_and_physical_windows() {
        use RegionKind::{MmioWrite, ObservedRam, Ram, ReadOnly};
        for (base, count, kind, accepted) in [
            (0x0200_0000, 1, Ram, true),
            (0x0203_ffff, 1, ReadOnly, true),
            (0x0203_ffff, 2, Ram, false),
            (0x0204_0000, 1, Ram, false), // EWRAM mirror
            (0x0300_7fff, 1, ObservedRam, true),
            (0x0300_8000, 1, ReadOnly, false), // IWRAM mirror
            (0x0400_03ff, 1, MmioWrite, true),
            (0x0400_03ff, 2, MmioWrite, false),
            (0x0400_0000, 1, ReadOnly, false),
            (0x0300_0000, 1, MmioWrite, false),
            (0x0800_0000, 1, ReadOnly, true),
            (0x0dff_ffff, 1, ReadOnly, false),
            (0x0800_00c3, 8, ReadOnly, false),
            (0x0a00_00c4, 1, ReadOnly, false),
            (0x0cff_ffff, 1, ReadOnly, true),
            (0x0dff_ffff, 2, ReadOnly, false),
            (0x0800_0000, 1, ObservedRam, false),
            (0x0000_0000, 1, ReadOnly, false), // BIOS
            (0x0500_0000, 1, Ram, false),      // palette
            (0x0600_0000, 1, Ram, false),      // VRAM
            (0x0700_0000, 1, ReadOnly, false), // OAM
            (0x1000_0000, 1, Ram, false),      // unmapped
            (0xffff_ffff, 2, ReadOnly, false), // extends beyond 32 bits
        ] {
            let byte = if kind == MmioWrite { Byte::fixed(0) } else { Byte::ANY };
            let mut contract = Contract { regions: vec![Region::absolute(base, vec![byte; count], kind).expect("valid region")], ..Default::default() };
            assert!(contract.validate_domain().is_ok(), "flat {kind:?} at {base:#x}");
            for (binary_bus, spec_bus) in [(Bus::Gba, Bus::Flat), (Bus::Flat, Bus::Gba), (Bus::Gba, Bus::Gba)] {
                (contract.binary_bus, contract.spec_bus) = (binary_bus, spec_bus);
                assert_eq!(contract.validate_domain().is_ok(), accepted, "{kind:?} at {base:#x}, {count} bytes");
            }
        }
    }

    #[test]
    fn alignment_preconditions_apply_before_physical_bus_translation() {
        let half = Access { width: Width::B16, endian: Endian::Little, align: 1 };
        assert_eq!(Bus::Flat.physical(0x2001, half), Ok(0x2001));
        assert_eq!(Bus::Gba.physical(0x2001, half), Ok(0x2000));
        assert!(Bus::Gba.physical(0x2001, Access { align: 2, ..half }).is_err());
    }

    #[test]
    fn supplied_o32_is_only_an_address_rule_for_the_same_call_free_indirect_body() -> Result<(), String> {
        use crate::receipt::{MachineKind, Program};
        use ir_core::provenance::Address;
        let at = Address { context: arch_common::registers::mips::MIPS, pc: 0xffff_ffff_8000_1000 };
        let program = |source| Program::supplied(at, MachineKind::MipsO32N64, &arch_common::abi::O32, ir_core::text::parse(source)?);
        let p = program("fn @f() -> () { entry: ret }")?;
        let f = p.original().function();
        let mut c = Contract { machine: Some(p.clone()), binary_exit: BinaryExit::Indirect(at), ..Default::default() };
        c.validate_binary(f)?;
        assert_eq!(c.address_rule(), AddressRule::MipsSignExtended32);
        c.registers.insert(arch_common::abi::O32.stack_pointer, WordInit::Full(Width::B32));
        assert!(c.validate_binary(f).is_err());
        c.registers.clear();
        assert!(c.validate_binary(&ir_core::text::parse("fn @other() -> bv8 { entry: ret 1:bv8 }")?).is_err());
        for exit in [BinaryExit::Return, BinaryExit::MachineReturn] {
            c.binary_exit = exit;
            assert!(c.validate_binary(f).is_err());
        }
        c.binary_exit = BinaryExit::Indirect(at);
        c.site_axioms = Some(Default::default());
        assert!(c.validate_binary(f).is_err());
        c.site_axioms = None;
        let call = program("fn @g() -> () { entry: call 0:bv32, 4096:bv64, next\n next: ret }")?;
        c.machine = Some(call.clone());
        assert!(c.validate_binary(call.original().function()).is_err());
        Ok(())
    }

    #[test]
    fn x86_address_rule_stays_canonical_for_indirect_exit() {
        let p = crate::receipt::Program::supplied(
            ir_core::provenance::Address { context: arch_common::registers::x86::LONG, pc: 0x1000 },
            crate::receipt::MachineKind::X86Win64Pe32Plus,
            &arch_common::abi::WIN64,
            ir_core::text::parse("fn @f() -> () { entry: ret }").expect("parse"),
        )
        .expect("program");
        let c = Contract {
            machine: Some(p),
            binary_exit: BinaryExit::Indirect(ir_core::provenance::Address {
                context: arch_common::registers::x86::LONG,
                pc: 0x2000,
            }),
            ..Default::default()
        };
        assert_eq!(c.address_rule(), AddressRule::X86Canonical48);
    }
}
