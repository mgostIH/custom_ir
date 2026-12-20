use std::{cell::Cell, collections::BTreeMap};

use ir_core::ast::{Access, Bits, Endian, RegId, Width};
use ir_cranelift::{FastAlignment, FastMemoryEnv, FastRegion, MAX_FAST_REGIONS};
use ir_eval::{Event, MachineEnv};

use crate::spec::{Bus, Case, Contract, MemoryWord, RegionKind, Store};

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
    memory: &[Backing],
    word: MemoryWord,
) -> Result<Bits, String> {
    let (region, offset) = contract
        .locate(word.address, usize::from(word.width.bits() / 8))
        .ok_or_else(|| format!("unmapped raw word at {:#x}", word.address))?;
    memory[region].read(offset, word.width, word.endian)
}

pub(super) struct Host<'a> {
    contract: &'a Contract,
    bus: Bus,
    memory: &'a [Backing],
    registers: &'a mut BTreeMap<RegId, Bits>,
    stores: &'a mut Vec<Store>,
    windows: [FastRegion<'a>; MAX_FAST_REGIONS],
    window_count: usize,
    undef_flags: Option<std::cell::RefCell<std::collections::VecDeque<u16>>>,
    /// Only enabled when replaying an axiom-abstracted real callee body whose
    /// internal `UNDEFINED_FLAGS` (`input 0, bv16`) reads were not in the SMT model.
    default_undef_flags: bool,
}

impl<'a> Host<'a> {
    pub(super) fn new(
        contract: &'a Contract,
        bus: Bus,
        memory: &'a [Backing],
        registers: &'a mut BTreeMap<RegId, Bits>,
        stores: &'a mut Vec<Store>,
        fast_count: usize,
    ) -> Self {
        Self::with_undef_flags(contract, bus, memory, registers, stores, fast_count, &[])
    }

    pub(super) fn with_undef_flags(
        contract: &'a Contract,
        bus: Bus,
        memory: &'a [Backing],
        registers: &'a mut BTreeMap<RegId, Bits>,
        stores: &'a mut Vec<Store>,
        fast_count: usize,
        undef_flags: &[u16],
    ) -> Self {
        Self::with_undef_flags_mode(contract, bus, memory, registers, stores, fast_count, undef_flags, false)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn with_undef_flags_mode(
        contract: &'a Contract,
        bus: Bus,
        memory: &'a [Backing],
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
        for (region, backing) in contract.regions.iter().zip(memory) {
            if window_count == fast_count {
                break;
            }
            // Callback misses and inline hits refer to the very same bytes. In
            // particular, no address producing an ordered store may hit here.
            windows[window_count] = match (region.kind, backing) {
                (RegionKind::Ram, Backing::Ram(cells)) => {
                    FastRegion::writable(region.base, cells, alignment)
                }
                (RegionKind::ReadOnly, Backing::ReadOnly { bytes, .. }) => {
                    FastRegion::readonly(region.base, bytes, alignment)
                }
                _ => continue,
            };
            window_count += 1;
        }
        let undef_flags = (!undef_flags.is_empty())
            .then(|| std::cell::RefCell::new(undef_flags.iter().copied().collect()));
        Self { contract, bus, memory, registers, stores, windows, window_count, undef_flags, default_undef_flags }
    }

    /// The register bank as the run has left it so far.
    pub(super) fn registers(&self) -> &BTreeMap<RegId, Bits> {
        self.registers
    }

    fn transfer(
        &mut self,
        address: u64,
        access: Access,
        value: Option<&Bits>,
    ) -> Result<Option<Bits>, String> {
        let physical = self.bus.physical(address, access)?;
        let (index, offset) = self
            .contract
            .locate(physical, usize::from(access.width.bits() / 8))
            .ok_or_else(|| format!("unmapped access at {address:#x} (physical {physical:#x})"))?;
        let mem = &self.memory[index];
        let Some(value) = value else {
            return mem.read(offset, access.width, access.endian).map(Some);
        };
        match mem {
            Backing::Ram(cells) => Backing::write(cells, offset, access.endian, value),
            Backing::ReadOnly { .. } => return Err(format!("write to read-only memory at {address:#x}")),
            Backing::MmioWrite => {}
        }
        if matches!(self.contract.regions[index].kind, RegionKind::ObservedRam | RegionKind::MmioWrite) {
            self.stores.push(Store { address, access, value: value.clone() });
        }
        Ok(None)
    }

    pub(super) fn swap_undef_mode(
        &mut self,
        queue: Option<std::cell::RefCell<std::collections::VecDeque<u16>>>,
        default_undef_flags: bool,
    ) -> (Option<std::cell::RefCell<std::collections::VecDeque<u16>>>, bool) {
        (
            std::mem::replace(&mut self.undef_flags, queue),
            std::mem::replace(&mut self.default_undef_flags, default_undef_flags),
        )
    }

    pub(super) fn read_reg(&self, reg: RegId) -> Option<Bits> {
        self.registers.get(&reg).cloned()
    }
}

impl MachineEnv for Host<'_> {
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
                if let Some(queue) = &self.undef_flags
                    && let Some(val) = queue.borrow_mut().pop_front()
                {
                    return Ok(Some(Bits::from_u64(Width::B16, u64::from(val))));
                }
                if self.default_undef_flags {
                    return Ok(Some(Bits::from_u64(Width::B16, 0)));
                }
                Err("unconfigured input 0".into())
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
