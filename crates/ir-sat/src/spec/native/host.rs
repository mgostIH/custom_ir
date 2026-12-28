use std::{cell::Cell, collections::BTreeMap};

use ir_core::{
    ast::{Access, Bits, BlockId, Endian, RegId, Width},
    provenance::{Address, ExitRole, OriginRecord, Provenance, Site},
};
use ir_cranelift::{FastAlignment, FastMemoryEnv, FastRegion, MAX_FAST_REGIONS};
use ir_eval::{Event, MachineEnv};

use super::StepReplayError;
use crate::spec::{Bus, Case, Contract, MemoryWord, RegionKind, Store, contract::MemoryError};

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

impl ChoiceKey {
    pub(crate) fn from_entry(entry: &crate::spec::ChoiceEntry) -> Result<(Self, u16), String> {
        let width = match entry.width {
            1 => Width::B1,
            8 => Width::B8,
            16 => Width::B16,
            32 => Width::B32,
            64 => Width::B64,
            w => return Err(format!("unsupported choice width {w}")),
        };
        let inst = if entry.site_is_term {
            Site::Term(BlockId(entry.site_block))
        } else {
            Site::Inst(BlockId(entry.site_block), usize::try_from(entry.site_index).map_err(|_| "choice site index overflow")?)
        };
        Ok((
            Self {
                side: if entry.binary { super::Side::Binary } else { super::Side::Spec },
                root: Address { context: ir_core::ast::ContextId(entry.root_context), pc: entry.root_pc },
                call_path: entry.call_path.iter().map(|&(b, n)| (BlockId(b), n)).collect(),
                inst,
                visit: entry.visit,
                width,
            },
            entry.value,
        ))
    }

    pub(crate) fn to_entry(&self, value: u16) -> crate::spec::ChoiceEntry {
        let (site_is_term, site_block, site_index) = match self.inst {
            Site::Term(b) => (true, b.0, 0),
            Site::Inst(b, i) => (false, b.0, u32::try_from(i).expect("choice site index fits u32")),
        };
        crate::spec::ChoiceEntry {
            binary: self.side == super::Side::Binary,
            root_context: self.root.context.0,
            root_pc: self.root.pc,
            call_path: self.call_path.iter().map(|&(b, n)| (b.0, n)).collect(),
            site_is_term,
            site_block,
            site_index,
            visit: self.visit,
            width: u32::from(self.width.bits()),
            value,
        }
    }

    /// Presentation-only crosswalk mapping a dynamic replay-tape [`ChoiceKey`]
    /// to machine provenance and a uniquely established displayed L1 site,
    /// without renumbering replay tapes.
    ///
    /// `leaf_provenance` must describe the body executing at `self.call_path`;
    /// passing a root table when `self.call_path` is non-empty is not safe,
    /// so `displayed_site` is only populated for un-derived `SiteOrigin::Original`
    /// records with a single candidate displayed site.
    pub fn crosswalk(
        &self,
        body_id: Option<[u8; 32]>,
        layer: &'static str,
        leaf_provenance: Option<&Provenance>,
        displayed_candidates: &[Site],
    ) -> ChoiceCrosswalkEntry {
        let record: Option<OriginRecord> = leaf_provenance.and_then(|p| {
            p.records().find(|(site, _)| *site == self.inst).map(|(_, rec)| rec)
        });
        let (machine, derived) = match record.map(OriginRecord::origin) {
            Some(ir_core::provenance::SiteOrigin::Original(m)) => (Some(m), Some(false)),
            Some(ir_core::provenance::SiteOrigin::Derived(m)) => (Some(m), Some(true)),
            Some(ir_core::provenance::SiteOrigin::Synthetic) | None => (None, None),
        };
        let displayed_site = if derived == Some(false) && displayed_candidates.len() == 1 {
            Some(displayed_candidates[0])
        } else {
            None
        };
        ChoiceCrosswalkEntry {
            binary_side: self.side == super::Side::Binary,
            root: self.root,
            body_id,
            layer,
            call_path: self.call_path.clone(),
            local_site: self.inst,
            machine_window: machine.map(|m| m.window_address),
            original_local_site: machine.map(|m| m.original_local_site),
            phase: machine.map(|m| m.phase),
            derived,
            transfer_role: record.and_then(OriginRecord::role),
            displayed_site,
            visit: self.visit,
            width: self.width,
        }
    }
}

/// Non-authoritative presentation crosswalk for a dynamic `undef_flags` choice
/// site. Replay tapes continue to key off [`crate::spec::ChoiceEntry`] directly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChoiceCrosswalkEntry {
    pub binary_side: bool,
    pub root: Address,
    pub body_id: Option<[u8; 32]>,
    pub layer: &'static str,
    pub call_path: Vec<(BlockId, u32)>,
    pub local_site: Site,
    pub machine_window: Option<Address>,
    pub original_local_site: Option<Site>,
    pub phase: Option<u32>,
    pub derived: Option<bool>,
    pub transfer_role: Option<ExitRole>,
    pub displayed_site: Option<Site>,
    pub visit: u32,
    pub width: Width,
}

impl std::fmt::Display for ChoiceCrosswalkEntry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let side = if self.binary_side { "binary" } else { "spec" };
        write!(f, "{side} root={:#x}/ctx{}", self.root.pc, self.root.context.0)?;
        if let Some(id) = self.body_id {
            write!(f, " body={:02x}{:02x}{:02x}{:02x}", id[0], id[1], id[2], id[3])?;
        }
        if !self.call_path.is_empty() {
            write!(f, " call_path={:?}", self.call_path)?;
        }
        write!(f, " layer={} site={:?} visit={} width={}", self.layer, self.local_site, self.visit, self.width)?;
        if let Some(win) = self.machine_window {
            write!(f, " window={:#x}/ctx{}", win.pc, win.context.0)?;
            if let Some(phase) = self.phase {
                write!(f, "+{phase}")?;
            }
            if self.derived == Some(true) {
                write!(f, " (derived)")?;
            }
        }
        if let Some(role) = self.transfer_role {
            write!(f, " role={role:?}")?;
        }
        if let Some(displayed) = self.displayed_site {
            write!(f, " displayed={displayed:?}")?;
        }
        Ok(())
    }
}

/// The same dynamic numbering in symbolic exploration and original replay.
/// A skipped frame still advances its caller's call-site occurrence.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ChoiceCursor {
    root: Option<Address>,
    path: Vec<(BlockId, u32)>,
    calls: BTreeMap<BlockId, u32>,
    visits: BTreeMap<Site, u32>,
}
impl ChoiceCursor {
    pub(crate) fn child(&mut self, site: BlockId) -> Self {
        let n = self.calls.entry(site).or_default();
        let mut path = self.path.clone();
        path.push((site, *n));
        *n += 1;
        Self { root: self.root, path, ..Default::default() }
    }
    pub(crate) fn key(&mut self, contract: &Contract, binary: bool, inst: Site) -> ChoiceKey {
        let root = self.root.or_else(|| contract.calls.as_ref().map(|p| p.root()))
            .or_else(|| contract.machine.as_ref().map(|p| p.entry()))
            .unwrap_or(Address { context: ir_core::ast::ContextId(0), pc: 0 });
        let visit = self.visits.entry(inst).or_default();
        let key = ChoiceKey { side: if binary { super::Side::Binary } else { super::Side::Spec },
            root, call_path: self.path.clone(), inst, visit: *visit, width: Width::B16 };
        *visit += 1;
        key
    }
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


    pub(super) fn read_word(
        &self,
        contract: &Contract,
        address: u64,
        width: Width,
        endian: Endian,
    ) -> Result<Bits, MemoryError> {
        let len = usize::from(width.bits() / 8);
        if let Some(shared) = &self.shared {
            let kind = shared
                .contains(address, len)
                .ok_or_else(|| MemoryError::Fault(format!("unmapped access at {address:#x}")))?;
            if kind == RegionKind::MmioWrite {
                return Err(MemoryError::Fault("read from write-only MMIO".into()));
            }
            let mut bytes = Vec::with_capacity(len);
            for i in 0..len {
                let addr = address
                    .checked_add(i as u64)
                    .ok_or_else(|| MemoryError::Fault(format!("wrapping read at {address:#x}")))?;
                let (cell, bkind) = shared
                    .bytes
                    .get(&addr)
                    .ok_or_else(|| MemoryError::Fault(format!("unmapped access at {addr:#x}")))?;
                if *bkind == RegionKind::MmioWrite {
                    return Err(MemoryError::Fault("read from write-only MMIO".into()));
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
            .ok_or_else(|| MemoryError::Fault(format!("unmapped access at {address:#x}")))?;
        self.regions[index].read(offset, width, endian)
    }

    fn write_word(
        &self,
        contract: &Contract,
        address: u64,
        access: Access,
        value: &Bits,
    ) -> Result<bool, MemoryError> {
        let len = usize::from(access.width.bits() / 8);
        if let Some(shared) = &self.shared {
            // Pre-validate the entire access fits one component and every byte is
            // mapped and writable BEFORE mutating any cell (atomic on error).
            shared
                .contains(address, len)
                .ok_or_else(|| MemoryError::Fault(format!("unmapped access at {address:#x}")))?;
            let mut observed = false;
            let mut targets = Vec::with_capacity(len);
            for i in 0..len {
                let addr = address
                    .checked_add(i as u64)
                    .ok_or_else(|| MemoryError::Fault(format!("wrapping write at {address:#x}")))?;
                let (cell, kind) = shared
                    .bytes
                    .get(&addr)
                    .ok_or_else(|| MemoryError::Fault(format!("unmapped access at {addr:#x}")))?;
                match kind {
                    RegionKind::ReadOnly => {
                        return Err(MemoryError::Fault(format!("write to read-only memory at {addr:#x}")));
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
            .ok_or_else(|| MemoryError::Fault(format!("unmapped access at {address:#x}")))?;
        match &self.regions[index] {
            Backing::Ram(cells) => Backing::write(cells, offset, access.endian, value),
            Backing::ReadOnly { .. } => return Err(MemoryError::Fault(format!("write to read-only memory at {address:#x}"))),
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

    fn read(&self, offset: usize, width: Width, endian: Endian) -> Result<Bits, MemoryError> {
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
            Self::MmioWrite => return Err(MemoryError::Fault("read from write-only MMIO".into())),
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
    memory.read_word(contract, contract.resolve(entry, word.span)?, word.width()?, word.endian).map_err(Into::into)
}

pub(super) struct Host<'a> {
    contract: &'a Contract,
    bus: Bus,
    memory: &'a PhysicalMemory,
    registers: &'a mut BTreeMap<RegId, Bits>,
    stores: &'a mut Vec<Store>,
    windows: [FastRegion<'a>; MAX_FAST_REGIONS],
    window_count: usize,
    undef_flags: BTreeMap<ChoiceKey, u16>,
    default_undef_flags: bool,
    explicit_undef_flags: bool,
    allow_dead_undef: bool,
    dead_undef_sites: std::collections::BTreeSet<Site>,
    call_stack: Vec<(ChoiceCursor, bool, std::collections::BTreeSet<Site>)>,
    side: super::Side,
    cursor: ChoiceCursor,
    path: Vec<crate::receipt::CallOccurrence>,
    active_site: Site,
    choices: Vec<(ChoiceKey, u16)>,
    pub(super) protected: Vec<u64>,
    entry_link: Option<u64>,
    // MachineEnv erases error types. An event error stops execution immediately;
    // only a positively identified fault or missing flags override Unexpected.
    pub(super) replay_failure: fn(String) -> StepReplayError,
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
        undef_flags: &[(ChoiceKey, u16)],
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
        undef_flags: &[(ChoiceKey, u16)],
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
        let undef_flags = undef_flags.iter().cloned().collect();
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
            explicit_undef_flags: false,
            allow_dead_undef: side == super::Side::Binary,
            dead_undef_sites: std::collections::BTreeSet::new(),
            call_stack: Vec::new(),
            side,
            cursor: ChoiceCursor::default(),
            path: Vec::new(),
            active_site: Site::Inst(BlockId(0), 0),
            choices: Vec::new(),
            protected: Vec::new(),
            entry_link: None,
            replay_failure: StepReplayError::Unexpected,
        }
    }

    /// Record the active instruction site so `ChoiceKey` distinguishes distinct
    /// undefined-flag read sites inside the same frame.
    pub(super) fn set_site(&mut self, site: Site) {
        self.active_site = site;
    }

    pub(super) fn set_dead_undef_sites(&mut self, sites: std::collections::BTreeSet<Site>) {
        self.dead_undef_sites = sites;
    }

    pub(super) fn enter_call(&mut self, site: BlockId, allow_default: bool) {
        let child = self.cursor.child(site);
        let saved = std::mem::replace(&mut self.cursor, child);
        let saved_dead = std::mem::take(&mut self.dead_undef_sites);
        self.call_stack.push((saved, std::mem::replace(&mut self.default_undef_flags, allow_default), saved_dead));
    }

    pub(super) fn leave_call(&mut self) {
        (self.cursor, self.default_undef_flags, self.dead_undef_sites) = self.call_stack.pop().expect("active choice scope");
    }

    /// Drive the same authenticated invocation stack as receipt replay, even
    /// during a step from a fresh cut. Return the original caller site on RET.
    pub(super) fn advance<'f>(&mut self, stack: &mut crate::receipt::InvocationStack<'f>,
        machine: &mut ir_eval::Machine<'f>, site: Site, exit: &ir_eval::Exit) -> Result<Option<Site>, String> {
        let caller = self.path.last().map(|frame| frame.site.site);
        let before = stack.owner;
        if !stack.advance(machine, site, exit, self).map_err(|why| why.to_string())? {
            if stack.nested() { return Err("invalid nested return".into()); }
            return Ok(None);
        }
        let plan = self.contract.calls.as_ref().expect("original calls");
        let entering = matches!(exit, ir_eval::Exit::Call(_));
        let target = if entering { stack.owner } else { before };
        if let Some(arch_common::call::ReturnStorage::Stack { sp, .. }) =
            plan.bodies.programs()[&target].boundary().map(|b| b.storage()) {
            if entering { self.protected.push(self.registers[&sp].low_u64()); } else { self.protected.pop(); }
        }
        if entering {
            let Site::Term(block) = site else { return Err("not a call site".into()) };
            let callee_dead = dead_undef_flag_sites(plan.bodies.programs()[&target].original().function());
            self.enter_call(block, self.default_undef_flags);
            self.dead_undef_sites = callee_dead;
            Ok(Some(site))
        } else {
            self.leave_call();
            Ok(caller)
        }
    }

    pub(super) fn set_choice_root(&mut self, root: Address) {
        self.cursor.root = Some(root);
    }

    pub(super) fn set_explicit_undef_flags(&mut self, explicit: bool) {
        self.explicit_undef_flags = explicit;
    }

    pub(super) fn set_allow_dead_undef(&mut self, allow: bool) {
        self.allow_dead_undef = allow;
    }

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

    pub(super) fn check_return(&self, site: Option<Site>, machine: &ir_eval::Machine<'_>, exit: &ir_eval::Exit) -> Result<(), StepReplayError> {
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
            if actual.low_u64() != raw {
                return Err(StepReplayError::Fault("machine return consumed a different link token".into()));
            }
        }
        Ok(())
    }

    fn transfer(
        &mut self,
        address: u64,
        access: Access,
        value: Option<&Bits>,
    ) -> Result<Option<Bits>, MemoryError> {
        if let Some(value) = value && value.width() != access.width {
            return Err(MemoryError::Invalid(format!(
                "write width mismatch: value {} != access {}", value.width(), access.width
            )));
        }
        let physical = self.bus.checked_physical(address, access)?;
        if self.contract.address_rule() == crate::spec::AddressRule::MipsSignExtended32
            && (address as i32 as i64 as u64) != address {
            return Err(MemoryError::Fault("non-sign-extended O32 CPU address".into()));
        }
        if value.is_some() && self.protected.iter().any(|&slot| {
            (0..u64::from(access.width.bits()/8)).any(|i| physical.wrapping_add(i).wrapping_sub(slot) < 8)
        }) { return Err(MemoryError::Fault("write to active return slot".into())); }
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

    fn memory_event(&mut self, address: u64, access: Access, value: Option<&Bits>) -> Result<Option<Bits>, String> {
        self.transfer(address, access, value).map_err(|error| match error {
            MemoryError::Fault(reason) => {
                self.replay_failure = StepReplayError::Fault;
                reason
            }
            MemoryError::Invalid(reason) => reason,
        })
    }

    pub(super) fn read_reg(&self, reg: RegId) -> Option<Bits> {
        self.registers.get(&reg).cloned()
    }
}

impl crate::receipt::BoundaryHost for Host<'_> {
    fn register_value(&mut self, r: RegId, width: Width) -> Result<u64, crate::receipt::Refusal> {
        self.registers.get(&r).filter(|b| b.width() == width).map(Bits::low_u64).ok_or(crate::receipt::Refusal::AbiMismatch)
    }
    fn check_pointer(&self, a: u64) -> Result<(), crate::receipt::Refusal> {
        use crate::spec::AddressRule;
        let ok = match self.contract.address_rule() {
            AddressRule::Flat64 => true,
            AddressRule::GbaPhysical => u32::try_from(a).is_ok(),
            AddressRule::X86Canonical48 => arch_common::registers::x86::canonical(a),
            AddressRule::MipsSignExtended32 => a as i32 as i64 as u64 == a,
        };
        ok.then_some(()).ok_or(crate::receipt::Refusal::AbiMismatch)
    }
    fn stack_range(&self, sp: u64, len: u64) -> Result<(), crate::receipt::Refusal> {
        if len == 0 {
            return Ok(());
        }
        self.check_pointer(sp.checked_add(len - 1).ok_or(crate::receipt::Refusal::AbiMismatch)?)?;
        for i in 0..len {
            if !self.contract.regions.iter().any(|r| matches!(r.kind, RegionKind::Ram | RegionKind::ObservedRam)
                && r.absolute_base().is_ok_and(|base| (sp + i).wrapping_sub(base) < r.span.len.get())) {
                return Err(crate::receipt::Refusal::MappingMismatch);
            }
        }
        Ok(())
    }
    fn slot(&mut self, sp: u64) -> Result<u64, crate::receipt::Refusal> {
        Ok(self.memory.read_word(self.contract, sp, Width::B64, Endian::Little).map_err(String::from)?.low_u64())
    }
    fn path(&mut self) -> &mut Vec<crate::receipt::CallOccurrence> { &mut self.path }
}

impl MachineEnv for Host<'_> {
    fn memory_address(&self, operand: &Bits) -> u64 {
        crate::spec::cpu_address(self.contract.address_rule(), operand)
    }

    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadMem(addr, access) => self.memory_event(addr, access, None),
            Event::WriteMem(addr, access, value) => self.memory_event(addr, access, Some(value)),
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
                let key = self.cursor.key(self.contract, self.side == super::Side::Binary, self.active_site);
                // Only an unmodeled, hidden internal choice OR a provably dead
                // undefined-flag read (zero uses, never under an explicit witness
                // tape) may default to zero. Record the actual dynamic key.
                let allow_dead_default = !self.explicit_undef_flags
                    && self.contract.symbolic_undefined_flags
                    && self.allow_dead_undef
                    && self.dead_undef_sites.contains(&self.active_site);
                let val = self.undef_flags.remove(&key)
                    .or_else(|| (self.default_undef_flags || allow_dead_default).then_some(0))
                    .ok_or_else(|| {
                        self.replay_failure = |_| StepReplayError::UndefinedFlags;
                        "unconfigured input 0"
                    })?;
                self.choices.push((key, val));
                Ok(Some(Bits::from_u64(Width::B16, u64::from(val))))
            }
            Event::ReadInput(id, _) => Err(format!("unconfigured input {id}")),
            Event::Trap(reason) => {
                self.replay_failure = StepReplayError::Fault;
                Err(format!("unhandled trap {reason}"))
            }
            Event::Barrier(_) => Ok(None),
            Event::DeviceRead(id, _) | Event::DeviceWrite(id, _) => {
                Err(format!("unmapped device {id}"))
            }
        }
    }
}

/// Collect `Op::ReadInput(0, Width::B16)` instruction sites whose result value
/// has zero uses anywhere in `func`. Such reads are provably dead and cannot
/// affect any observable behavior.
pub(super) fn dead_undef_flag_sites(func: &ir_core::ast::Function) -> std::collections::BTreeSet<Site> {
    use ir_core::ast::{Op, Operand};
    let mut used = std::collections::BTreeSet::new();
    for block in &func.blocks {
        for inst in &block.insts {
            for arg in &inst.args {
                if let Operand::Value(id) = arg {
                    used.insert(*id);
                }
            }
        }
        block.term.visit_operands(|arg| {
            if let Operand::Value(id) = arg {
                used.insert(*id);
            }
        });
    }
    let mut dead = std::collections::BTreeSet::new();
    for (b, block) in func.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            if matches!(inst.op, Op::ReadInput(0, Width::B16))
                && inst.results.len() == 1
                && !used.contains(&inst.results[0].id)
            {
                dead.insert(Site::Inst(BlockId(b as u32), i));
            }
        }
    }
    dead
}

impl<'a> FastMemoryEnv<'a> for Host<'a> {
    fn fast_regions(&self) -> &[FastRegion<'a>] {
        &self.windows[..self.window_count]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::{ast::ContextId, provenance::{MachineOrigin, SiteOrigin}};

    #[test]
    fn choice_crosswalk_preserves_key_and_requires_unique_machine_origin() {
        let root = Address { context: ContextId(0), pc: 0x1000 };
        let win = Address { context: ContextId(1), pc: 0x2000 };
        let site = Site::Inst(BlockId(0), 2);
        let key = ChoiceKey {
            side: super::super::Side::Binary,
            root,
            call_path: vec![(BlockId(0), 0)],
            inst: site,
            visit: 3,
            width: Width::B16,
        };
        let entry_before = key.to_entry(0x55);
        let mut prov = Provenance::new();
        prov.set_inst_origin(
            BlockId(0),
            2,
            SiteOrigin::Original(MachineOrigin {
                window_address: win,
                original_local_site: Site::Inst(BlockId(0), 0),
                phase: 4,
            }),
        );
        let digest = [0xab; 32];
        let unique = key.crosswalk(Some(digest), "L1", Some(&prov), &[Site::Inst(BlockId(1), 0)]);
        assert_eq!(unique.machine_window, Some(win));
        assert_eq!(unique.phase, Some(4));
        assert_eq!(unique.derived, Some(false));
        assert_eq!(unique.displayed_site, Some(Site::Inst(BlockId(1), 0)));
        assert_eq!(unique.body_id, Some(digest));
        let rendered = unique.to_string();
        assert!(rendered.contains("body=abababab") && rendered.contains("call_path=[(BlockId(0), 0)]") && rendered.contains("displayed=Inst(BlockId(1), 0)"), "{rendered}");

        let mut derived_prov = Provenance::new();
        derived_prov.set_inst_origin(
            BlockId(0),
            2,
            SiteOrigin::Derived(MachineOrigin {
                window_address: win,
                original_local_site: Site::Inst(BlockId(0), 0),
                phase: 4,
            }),
        );
        let derived = key.crosswalk(Some(digest), "L1", Some(&derived_prov), &[Site::Inst(BlockId(1), 0)]);
        assert_eq!(derived.derived, Some(true));
        assert_eq!(derived.displayed_site, None);
        assert!(derived.to_string().contains("(derived)"));

        let ambiguous = key.crosswalk(Some(digest), "L1", Some(&prov), &[Site::Inst(BlockId(1), 0), Site::Inst(BlockId(2), 0)]);
        assert_eq!(ambiguous.displayed_site, None);

        let synthetic = key.crosswalk(Some(digest), "L1", None, &[Site::Inst(BlockId(1), 0)]);
        assert_eq!(synthetic.machine_window, None);
        assert_eq!(synthetic.displayed_site, None);

        assert_eq!(key.to_entry(0x55), entry_before);
    }
}
