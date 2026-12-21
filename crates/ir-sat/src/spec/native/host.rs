use std::{cell::Cell, collections::BTreeMap};

use ir_core::{
    ast::{Access, Bits, BlockId, Endian, RegId, Width},
    provenance::{Address, Site},
};
use ir_cranelift::{FastAlignment, FastMemoryEnv, FastRegion, MAX_FAST_REGIONS};
use ir_eval::{Event, MachineEnv};

use crate::spec::{Bus, Case, Contract, MemoryWord, RegionKind, Store};

/// Stable dynamic choice identity used to isolate nested callee undefined-flag
/// reads from their caller's choice stream during concrete replay.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) struct ChoiceKey {
    pub side: super::Side,
    pub root: Address,
    pub call_path: Vec<(BlockId, u32)>,
    pub inst: Site,
    pub visit: u32,
    pub width: Width,
}

pub(super) struct ChoiceFrame {
    isolated: bool,
    queue: Option<std::cell::RefCell<std::collections::VecDeque<u16>>>,
    default_undef_flags: bool,
    root: Address,
    visit: u32,
    call_counts: BTreeMap<BlockId, u32>,
}

struct SharedMap {
    components: Vec<crate::spec::contract::PhysicalComponent>,
    bytes: BTreeMap<u64, (Cell<u8>, RegionKind)>,
}

impl SharedMap {
    fn contains(&self, address: u64, len: usize) -> Option<RegionKind> {
        if len == 0 {
            return None;
        }
        let end = address.checked_add((len - 1) as u64)?;
        self.components
            .iter()
            .find(|c| address >= c.start && end <= c.end)
            .map(|c| c.kind)
    }
}

pub(super) struct PhysicalMemory {
    regions: Vec<Backing>,
    /// Single coherent physical byte map populated when `contract.has_overlaps()`.
    /// Disables independent `FastRegion` windows and unifies compatible overlapping
    /// components while forbidding straddles across unrelated adjacent regions.
    shared: Option<SharedMap>,
}

impl PhysicalMemory {
    pub(super) fn all(contract: &Contract) -> Self {
        let shared = if contract.has_overlaps() {
            contract.physical_layout().ok().map(|(components, layout)| {
                let bytes = layout
                    .into_iter()
                    .map(|(addr, (b, kind))| (addr, (Cell::new(b.value), kind)))
                    .collect();
                SharedMap { components, bytes }
            })
        } else {
            None
        };
        Self {
            regions: Backing::all(contract),
            shared,
        }
    }

    pub(super) fn reset_all(&mut self, contract: &Contract, case: &Case) {
        Backing::reset_all(&mut self.regions, case);
        if let Some(shared) = &mut self.shared {
            for (region, input) in contract.regions.iter().zip(&case.memory) {
                for (i, &byte) in input.iter().enumerate() {
                    if let Some(addr) = region.absolute_base().expect("frozen region").checked_add(i as u64)
                        && let Some((cell, _)) = shared.bytes.get_mut(&addr)
                    {
                        *cell.get_mut() = byte;
                    }
                }
            }
        }
    }

    pub(super) fn bytes_for(&self, contract: &Contract, index: usize) -> Vec<u8> {
        if let Some(shared) = &self.shared {
            let r = &contract.regions[index];
            if r.kind == RegionKind::MmioWrite {
                return Vec::new();
            }
            return (0..r.bytes.len())
                .map(|i| {
                    r.absolute_base().expect("frozen region")
                        .checked_add(i as u64)
                        .and_then(|a| shared.bytes.get(&a))
                        .map_or(0, |(c, _)| c.get())
                })
                .collect();
        }
        self.regions[index].bytes()
    }

    pub(super) fn all_bytes(&self, contract: &Contract) -> Vec<Vec<u8>> {
        (0..contract.regions.len())
            .map(|i| self.bytes_for(contract, i))
            .collect()
    }

    pub(super) fn write_physical_byte(&mut self, contract: &Contract, addr: u64, byte: u8) {
        if let Some(shared) = &mut self.shared {
            if let Some((cell, kind)) = shared.bytes.get_mut(&addr)
                && matches!(*kind, RegionKind::Ram | RegionKind::ObservedRam)
            {
                *cell.get_mut() = byte;
            }
            return;
        }
        for (r, backing) in contract.regions.iter().zip(&mut self.regions) {
            if let Backing::Ram(bytes) = backing
                && addr >= r.absolute_base().expect("frozen region")
                && (addr - r.absolute_base().expect("frozen region")) < r.bytes.len() as u64
            {
                bytes[(addr - r.absolute_base().expect("frozen region")) as usize].set(byte);
            }
        }
    }

    pub(super) fn read_word(
        &self,
        contract: &Contract,
        address: u64,
        width: Width,
        endian: Endian,
    ) -> Result<Bits, String> {
        let len = usize::from(width.bits() / 8);
        if let Some(shared) = &self.shared {
            let kind = shared
                .contains(address, len)
                .ok_or_else(|| format!("unmapped access at {address:#x}"))?;
            if kind == RegionKind::MmioWrite {
                return Err("read from write-only MMIO".into());
            }
            let mut bytes = Vec::with_capacity(len);
            for i in 0..len {
                let addr = address
                    .checked_add(i as u64)
                    .ok_or_else(|| format!("wrapping read at {address:#x}"))?;
                let (cell, bkind) = shared
                    .bytes
                    .get(&addr)
                    .ok_or_else(|| format!("unmapped access at {addr:#x}"))?;
                if *bkind == RegionKind::MmioWrite {
                    return Err("read from write-only MMIO".into());
                }
                bytes.push(cell.get());
            }
            return Ok(match endian {
                Endian::Little => Bits::from_le_bytes(width, &bytes),
                Endian::Big => Bits::from_be_bytes(width, &bytes),
            });
        }
        let (index, offset) = contract
            .locate(address, len)
            .ok_or_else(|| format!("unmapped access at {address:#x}"))?;
        self.regions[index].read(offset, width, endian)
    }

    fn write_word(
        &self,
        contract: &Contract,
        address: u64,
        access: Access,
        value: &Bits,
    ) -> Result<bool, String> {
        if value.width() != access.width {
            return Err(format!(
                "write width mismatch: value {} != access {}",
                value.width(),
                access.width
            ));
        }
        let len = usize::from(access.width.bits() / 8);
        if let Some(shared) = &self.shared {
            // Pre-validate the entire access fits one component and every byte is
            // mapped and writable BEFORE mutating any cell (atomic on error).
            shared
                .contains(address, len)
                .ok_or_else(|| format!("unmapped access at {address:#x}"))?;
            let mut observed = false;
            let mut targets = Vec::with_capacity(len);
            for i in 0..len {
                let addr = address
                    .checked_add(i as u64)
                    .ok_or_else(|| format!("wrapping write at {address:#x}"))?;
                let (cell, kind) = shared
                    .bytes
                    .get(&addr)
                    .ok_or_else(|| format!("unmapped access at {addr:#x}"))?;
                match kind {
                    RegionKind::ReadOnly => {
                        return Err(format!("write to read-only memory at {addr:#x}"));
                    }
                    RegionKind::Ram => {}
                    RegionKind::ObservedRam | RegionKind::MmioWrite => observed = true,
                }
                targets.push((cell, *kind));
            }
            let raw = value.to_le_bytes();
            for (i, (cell, kind)) in targets.into_iter().enumerate() {
                if matches!(kind, RegionKind::Ram | RegionKind::ObservedRam) {
                    let byte = match access.endian {
                        Endian::Little => raw[i],
                        Endian::Big => raw[len - 1 - i],
                    };
                    cell.set(byte);
                }
            }
            return Ok(observed);
        }
        let (index, offset) = contract
            .locate(address, len)
            .ok_or_else(|| format!("unmapped access at {address:#x}"))?;
        match &self.regions[index] {
            Backing::Ram(cells) => Backing::write(cells, offset, access.endian, value),
            Backing::ReadOnly { .. } => return Err(format!("write to read-only memory at {address:#x}")),
            Backing::MmioWrite => {}
        }
        Ok(matches!(
            contract.regions[index].kind,
            RegionKind::ObservedRam | RegionKind::MmioWrite
        ))
    }
}

pub(super) enum Backing {
    Ram(Vec<Cell<u8>>),
    ReadOnly { bytes: Vec<u8>, variable: bool },
    MmioWrite,
}

impl Backing {
    pub(super) fn all(contract: &Contract) -> Vec<Self> {
        contract
            .regions
            .iter()
            .map(|region| match region.kind {
                RegionKind::Ram | RegionKind::ObservedRam => {
                    Self::Ram(vec![Cell::new(0); region.bytes.len()])
                }
                RegionKind::ReadOnly => Self::ReadOnly {
                    bytes: region.bytes.iter().map(|byte| byte.value).collect(),
                    variable: region.bytes.iter().any(|byte| byte.free != 0),
                },
                RegionKind::MmioWrite => Self::MmioWrite,
            })
            .collect()
    }

    pub(super) fn reset_all(memory: &mut [Self], case: &Case) {
        for (region, input) in memory.iter_mut().zip(&case.memory) {
            match region {
                Self::Ram(cells) => {
                    for (dst, &byte) in cells.iter_mut().zip(input) {
                        *dst.get_mut() = byte;
                    }
                }
                Self::ReadOnly { bytes, variable: true } => bytes.copy_from_slice(input),
                Self::ReadOnly { variable: false, .. } | Self::MmioWrite => {}
            }
        }
    }

    /// The region's current bytes (none for a write-only port).
    pub(super) fn bytes(&self) -> Vec<u8> {
        match self {
            Self::Ram(cells) => cells.iter().map(Cell::get).collect(),
            Self::ReadOnly { bytes, .. } => bytes.clone(),
            Self::MmioWrite => Vec::new(),
        }
    }

    fn read(&self, offset: usize, width: Width, endian: Endian) -> Result<Bits, String> {
        let len = usize::from(width.bits() / 8);
        let mut stack = [0; 8];
        let wide;
        let bytes = match self {
            Self::ReadOnly { bytes, .. } => &bytes[offset..offset + len],
            Self::Ram(cells) => {
                let cells = &cells[offset..offset + len];
                if len <= stack.len() {
                    for (dst, src) in stack.iter_mut().zip(cells) {
                        *dst = src.get();
                    }
                    &stack[..len]
                } else {
                    wide = cells.iter().map(Cell::get).collect::<Vec<_>>();
                    &wide
                }
            }
            Self::MmioWrite => return Err("read from write-only MMIO".into()),
        };
        Ok(match endian {
            Endian::Little => Bits::from_le_bytes(width, bytes),
            Endian::Big => Bits::from_be_bytes(width, bytes),
        })
    }

    fn write(cells: &[Cell<u8>], offset: usize, endian: Endian, value: &Bits) {
        let len = usize::from(value.width().bits() / 8);
        let dst = &cells[offset..offset + len];
        let word;
        let wide;
        let src = if len <= 8 {
            word = value.low_u64().to_le_bytes();
            &word[..len]
        } else {
            wide = value.to_le_bytes();
            &wide
        };
        match endian {
            Endian::Little => {
                for (cell, &byte) in dst.iter().zip(src) {
                    cell.set(byte);
                }
            }
            Endian::Big => {
                for (cell, &byte) in dst.iter().zip(src.iter().rev()) {
                    cell.set(byte);
                }
            }
        }
    }
}

pub(super) fn raw_word(
    contract: &Contract,
    memory: &PhysicalMemory,
    word: MemoryWord,
    entry: &BTreeMap<RegId, Bits>,
) -> Result<Bits, String> {
    memory.read_word(contract, contract.resolve(entry, word.span)?, word.width()?, word.endian)
}

pub(super) struct Host<'a> {
    contract: &'a Contract,
    bus: Bus,
    memory: &'a PhysicalMemory,
    registers: &'a mut BTreeMap<RegId, Bits>,
    stores: &'a mut Vec<Store>,
    windows: [FastRegion<'a>; MAX_FAST_REGIONS],
    window_count: usize,
    undef_flags: Option<std::cell::RefCell<std::collections::VecDeque<u16>>>,
    /// Only enabled when replaying an axiom-abstracted real callee body whose
    /// internal `UNDEFINED_FLAGS` (`input 0, bv16`) reads were not in the SMT model.
    default_undef_flags: bool,
    /// Active nested call-path stack so dynamic choices are scoped per call site.
    call_stack: Vec<ChoiceFrame>,
    side: super::Side,
    root: Address,
    call_path: Vec<(BlockId, u32)>,
    visit: u32,
    call_counts: BTreeMap<BlockId, u32>,
    active_site: Site,
    choices: Vec<(ChoiceKey, u16)>,
    pub(super) protected: Vec<u64>,
    entry_link: Option<u64>,
}

impl<'a> Host<'a> {
    pub(super) fn new(
        contract: &'a Contract,
        bus: Bus,
        memory: &'a PhysicalMemory,
        registers: &'a mut BTreeMap<RegId, Bits>,
        stores: &'a mut Vec<Store>,
        fast_count: usize,
    ) -> Self {
        Self::with_undef_flags(contract, bus, memory, registers, stores, fast_count, &[])
    }

    pub(super) fn with_undef_flags(
        contract: &'a Contract,
        bus: Bus,
        memory: &'a PhysicalMemory,
        registers: &'a mut BTreeMap<RegId, Bits>,
        stores: &'a mut Vec<Store>,
        fast_count: usize,
        undef_flags: &[u16],
    ) -> Self {
        Self::with_undef_flags_mode(contract, super::Side::Binary, bus, memory, registers, stores, fast_count, undef_flags, false)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn with_undef_flags_mode(
        contract: &'a Contract,
        side: super::Side,
        bus: Bus,
        memory: &'a PhysicalMemory,
        registers: &'a mut BTreeMap<RegId, Bits>,
        stores: &'a mut Vec<Store>,
        fast_count: usize,
        undef_flags: &[u16],
        default_undef_flags: bool,
    ) -> Self {
        let alignment = match bus {
            Bus::Flat => FastAlignment::AccessAlign,
            Bus::Gba => FastAlignment::NaturalOnly,
        };
        let mut windows = [FastRegion::readonly(0, &[], alignment); MAX_FAST_REGIONS];
        let mut window_count = 0;
        // Disable independent-region fast paths whenever overlapping windows are present.
        if memory.shared.is_none() {
            for (region, backing) in contract.regions.iter().zip(&memory.regions) {
                if window_count == fast_count {
                    break;
                }
                // Callback misses and inline hits refer to the very same bytes. In
                // particular, no address producing an ordered store may hit here.
                windows[window_count] = match (region.kind, backing) {
                    (RegionKind::Ram, Backing::Ram(cells)) => {
                        FastRegion::writable(region.absolute_base().expect("frozen region"), cells, alignment)
                    }
                    (RegionKind::ReadOnly, Backing::ReadOnly { bytes, .. }) => {
                        FastRegion::readonly(region.absolute_base().expect("frozen region"), bytes, alignment)
                    }
                    _ => continue,
                };
                window_count += 1;
            }
        }
        let undef_flags = (!undef_flags.is_empty())
            .then(|| std::cell::RefCell::new(undef_flags.iter().copied().collect()));
        Self {
            contract,
            bus,
            memory,
            registers,
            stores,
            windows,
            window_count,
            undef_flags,
            default_undef_flags,
            call_stack: Vec::new(),
            side,
            root: Address {
                context: ir_core::ast::ContextId(0),
                pc: 0,
            },
            call_path: Vec::new(),
            visit: 0,
            call_counts: BTreeMap::new(),
            active_site: Site::Inst(BlockId(0), 0),
            choices: Vec::new(),
            protected: Vec::new(),
            entry_link: None,
        }
    }

    /// Record the active instruction site so `ChoiceKey` distinguishes distinct
    /// undefined-flag read sites inside the same frame.
    pub(super) fn set_site(&mut self, site: Site) {
        self.active_site = site;
    }

    /// Push a call frame for `ChoiceKey` tracking. When `isolate_choices` is true
    /// (unmodeled/axiom-abstracted callee), isolate its undefined-flag queue from
    /// the caller so hidden reads never shift caller ordinals; when false (modeled
    /// callee), keep the shared SMT choice tape active while tracking `call_path`.
    pub(super) fn enter_call(&mut self, site: BlockId, target: Address, isolate_choices: bool) {
        let occ = {
            let count = self.call_counts.entry(site).or_insert(0);
            let current = *count;
            *count = count.saturating_add(1);
            current
        };
        let (queue, default_undef_flags) = if isolate_choices {
            (
                self.undef_flags.take(),
                std::mem::replace(&mut self.default_undef_flags, true),
            )
        } else {
            (None, self.default_undef_flags)
        };
        let saved = ChoiceFrame {
            isolated: isolate_choices,
            queue,
            default_undef_flags,
            root: std::mem::replace(&mut self.root, target),
            visit: std::mem::replace(&mut self.visit, 0),
            call_counts: std::mem::take(&mut self.call_counts),
        };
        self.call_path.push((site, occ));
        self.call_stack.push(saved);
    }

    /// Restore the caller's exact dynamic choice stream after returning from a callee.
    pub(super) fn leave_call(&mut self) {
        self.call_path.pop();
        if let Some(saved) = self.call_stack.pop() {
            if saved.isolated {
                self.undef_flags = saved.queue;
                self.default_undef_flags = saved.default_undef_flags;
            }
            self.root = saved.root;
            self.visit = saved.visit;
            self.call_counts = saved.call_counts;
        }
    }

    #[cfg(test)]
    pub(super) fn recorded_choices(&self) -> &[(ChoiceKey, u16)] {
        &self.choices
    }

    /// The register bank as the run has left it so far.
    pub(super) fn registers(&self) -> &BTreeMap<RegId, Bits> {
        self.registers
    }

    pub(super) fn bind_return(&mut self, case: &Case) -> Result<(), String> {
        if self.contract.binary_exit != crate::spec::BinaryExit::MachineReturn { return Ok(()); }
        let program = self.contract.machine.as_ref().ok_or("missing machine provenance")?;
        if let arch_common::call::ReturnStorage::Link { reg } = program.boundary().ok_or("missing boundary")?.storage() {
            self.entry_link = Some(case.registers.get(&reg).ok_or("missing link")?.low_u64());
        }
        Ok(())
    }

    pub(super) fn check_return(&self, site: Option<Site>, machine: &ir_eval::Machine<'_>, exit: &ir_eval::Exit) -> Result<(), String> {
        if self.contract.binary_exit != crate::spec::BinaryExit::MachineReturn || !matches!(self.side, super::Side::Binary)
            || !matches!(exit, ir_eval::Exit::IndirectJump(_)) { return Ok(()); }
        let Some(Site::Term(block)) = site else { return Err("missing machine return site".into()); };
        let program = self.contract.machine.as_ref().ok_or("missing machine provenance")?;
        let operand = crate::receipt::return_operand(program, block).ok_or("not an authentic machine return")?;
        if let Some(raw) = self.entry_link {
            let actual = match operand {
                ir_core::ast::Operand::Imm(bits) => bits,
                ir_core::ast::Operand::Value(id) => machine.value(*id).ok_or("missing consumed return token")?,
            };
            if actual.low_u64() != raw { return Err("machine return consumed a different link token".into()); }
        }
        Ok(())
    }

    fn transfer(
        &mut self,
        address: u64,
        access: Access,
        value: Option<&Bits>,
    ) -> Result<Option<Bits>, String> {
        let physical = self.bus.physical(address, access)?;
        if self.contract.address_rule() == crate::spec::AddressRule::MipsSignExtended32
            && (address as i32 as i64 as u64) != address {
            return Err("non-sign-extended O32 CPU address".into());
        }
        if value.is_some() && self.protected.iter().any(|&slot| {
            (0..u64::from(access.width.bits()/8)).any(|i| physical.wrapping_add(i).wrapping_sub(slot) < 8)
        }) { return Err("write to active return slot".into()); }
        let Some(value) = value else {
            return self
                .memory
                .read_word(self.contract, physical, access.width, access.endian)
                .map(Some);
        };
        if self.memory.write_word(self.contract, physical, access, value)? {
            self.stores.push(Store { address, access, value: value.clone() });
        }
        Ok(None)
    }

    pub(super) fn read_reg(&self, reg: RegId) -> Option<Bits> {
        self.registers.get(&reg).cloned()
    }
}

impl MachineEnv for Host<'_> {
    fn memory_address(&self, operand: &Bits) -> u64 {
        crate::spec::cpu_address(self.contract.address_rule(), operand)
    }

    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadMem(addr, access) => self.transfer(addr, access, None),
            Event::WriteMem(addr, access, value) => self.transfer(addr, access, Some(value)),
            Event::ReadReg(reg, width) => self
                .registers
                .get(&reg)
                .filter(|value| value.width() == width)
                .cloned()
                .map(Some)
                .ok_or_else(|| format!("undefined or wrong-width register {}", reg.0)),
            Event::WriteReg(reg, value) => {
                self.registers.insert(reg, value.clone());
                Ok(None)
            }
            Event::ReadInput(0, Width::B16) => {
                let val = if let Some(queue) = &self.undef_flags
                    && let Some(val) = queue.borrow_mut().pop_front()
                {
                    val
                } else if self.default_undef_flags {
                    0
                } else {
                    return Err("unconfigured input 0".into());
                };
                let key = ChoiceKey {
                    side: self.side,
                    root: self.root,
                    call_path: self.call_path.clone(),
                    inst: self.active_site,
                    visit: self.visit,
                    width: Width::B16,
                };
                self.visit = self.visit.saturating_add(1);
                self.choices.push((key, val));
                Ok(Some(Bits::from_u64(Width::B16, u64::from(val))))
            }
            Event::ReadInput(id, _) => Err(format!("unconfigured input {id}")),
            Event::Trap(reason) => Err(format!("unhandled trap {reason}")),
            Event::Barrier(_) => Ok(None),
            Event::DeviceRead(id, _) | Event::DeviceWrite(id, _) => {
                Err(format!("unmapped device {id}"))
            }
        }
    }
}

impl<'a> FastMemoryEnv<'a> for Host<'a> {
    fn fast_regions(&self) -> &[FastRegion<'a>] {
        &self.windows[..self.window_count]
    }
}
