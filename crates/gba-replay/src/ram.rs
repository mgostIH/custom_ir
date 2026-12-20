use arch_gba::{bus::{Region, region}, trace::{Bus, Trace}};
use ir_core::ast::{Bits, Endian, Width};
use ir_cranelift::{FastAlignment, FastRegion, MAX_FAST_REGIONS};
use ir_eval::{Event, trace::Record};
use std::{cell::Cell, collections::BTreeMap};

const EWRAM: (u32, u32) = (0x0200_0000, 0x4_0000);
const IWRAM: (u32, u32) = (0x0300_0000, 0x8000);
const PALETTE: (u32, u32) = (0x0500_0000, 0x400);
const VRAM: (u32, u32) = (0x0600_0000, 0x1_8000);
const OAM: (u32, u32) = (0x0700_0000, 0x400);
const SRAM: u32 = 0x0e00_0000;

#[derive(Clone)]
pub(super) struct Ram(BTreeMap<u32, Vec<Cell<u8>>>);

pub(super) struct FastWindows<'a> {
    regions: [FastRegion<'a>; MAX_FAST_REGIONS],
    bounds: [(u64, u64); MAX_FAST_REGIONS],
    len: usize,
}

impl<'a> FastWindows<'a> {
    pub(super) fn regions(&self) -> &[FastRegion<'a>] {
        &self.regions[..self.len]
    }

    pub(super) fn contains(&self, addr: u64, width: Width) -> bool {
        let count = u64::from(width.bits() / 8);
        addr.is_multiple_of(count) && self.bounds[..self.len].iter().any(|&(base, end)| {
            addr >= base && addr.checked_add(count).is_some_and(|stop| stop <= end)
        })
    }
}

pub fn check_bus(bus: &Bus) -> Result<(), String> {
    if !matches!(bus.bytes, 1 | 2 | 4)
        || !bus.address.is_multiple_of(u32::from(bus.bytes))
        || (bus.bytes < 4 && bus.value >= (1 << (bus.bytes * 8)))
        || (region(bus.address) == Region::GamePakSave && bus.bytes != 1)
    {
        Err(format!("invalid physical bus record: {bus:?}"))
    } else {
        Ok(())
    }
}

impl Ram {
    pub(super) fn new(trace: &Trace) -> Result<Self, String> {
        let mut previous_end = 0;
        let mut cells = BTreeMap::new();
        if trace.initial_ram.len() != trace.final_ram.len() {
            return Err("initial and final RAM ranges differ".into());
        }
        for (&base, bytes) in &trace.initial_ram {
            let end = u32::try_from(bytes.len()).ok().and_then(|len| base.checked_add(len))
                .ok_or("RAM snapshot address overflow")?;
            let canonical = [EWRAM, IWRAM, PALETTE, VRAM, OAM].iter().any(|&(start, len)| {
                base >= start && end <= start + len
            });
            let sram = base == SRAM && matches!(bytes.len(), 0x8000 | 0x1_0000);
            if bytes.is_empty() || base < previous_end || !(canonical || sram) {
                return Err(format!("not a disjoint physical backing range: {base:#010x}..{end:#010x}"));
            }
            if !trace.final_ram.get(&base).is_some_and(|other| other.len() == bytes.len()) {
                return Err(format!("initial and final RAM ranges differ at {base:#010x}"));
            }
            cells.insert(base, bytes.iter().copied().map(Cell::new).collect());
            previous_end = end;
        }
        Ok(Self(cells))
    }

    pub(super) fn finish(&self, trace: &Trace) -> Result<(), String> {
        for (&base, bytes) in &self.0 {
            for (offset, (cell, &expected)) in bytes.iter().zip(&trace.final_ram[&base]).enumerate() {
                let actual = cell.get();
                if actual != expected {
                    return Err(format!("final RAM at {:#010x}: expected {expected:02x}, got {actual:02x}", base + offset as u32));
                }
            }
        }
        Ok(())
    }

    pub(super) fn fast_windows(&self) -> FastWindows<'_> {
        let alignment = FastAlignment::NaturalOnly;
        let mut windows = FastWindows {
            regions: [FastRegion::writable(0, &[], alignment); MAX_FAST_REGIONS],
            bounds: [(0, 0); MAX_FAST_REGIONS],
            len: 0,
        };
        // These are canonical windows. The slow bus handles mirrored effective
        // addresses and unaligned accesses against the very same cells.
        for (&base, bytes) in self.0.range(EWRAM.0..IWRAM.0 + IWRAM.1).take(MAX_FAST_REGIONS) {
            let base = u64::from(base);
            windows.regions[windows.len] = FastRegion::writable(base, bytes, alignment);
            windows.bounds[windows.len] = (base, base + bytes.len() as u64);
            windows.len += 1;
        }
        windows
    }

    fn cells(&self, address: u32, len: usize) -> Result<&[Cell<u8>], String> {
        self.0.range(..=address).next_back().and_then(|(&base, bytes)| {
            let offset = (address - base) as usize;
            bytes.get(offset..offset + len)
        }).ok_or_else(|| format!("physical RAM backing not captured at {address:#010x} ({len} bytes)"))
    }

    pub(super) fn check_fetch(&self, address: ir_core::provenance::Address, opcode: u32) -> Result<(), String> {
        let address_u32 = u32::try_from(address.pc).map_err(|_| "GBA fetch address exceeds 32 bits")?;
        let (base, size) = match region(address_u32) {
            Region::ExternalRam => EWRAM,
            Region::InternalRam => IWRAM,
            Region::Bios | Region::Io | Region::Palette | Region::Vram | Region::Oam
            | Region::GamePak(_) | Region::GamePakSave | Region::Unmapped => return Ok(()),
        };
        let len = if address.context == arch_common::registers::gba::THUMB { 2 } else { 4 };
        let canonical = base + (address_u32 & (size - 1));
        compare_word("RAM fetch", address_u32, opcode, load(self.cells(canonical, len)?))
    }

    pub(super) fn dma(&self, event: &Bus) -> Result<(), String> {
        check_bus(event)?;
        let Record { request, outcome } = event.record();
        self.transact(request.as_event(), outcome?, false).map(|_| ())
    }

    pub(super) fn transact(&self, event: Event<'_>, observed: Option<Bits>, inlined: bool) -> Result<Option<Bits>, String> {
        let (address, access, value) = match event {
            Event::ReadMem(address, access) => (address, access, None),
            Event::WriteMem(address, access, value) => (address, access, Some(value)),
            Event::ReadReg(..) | Event::WriteReg(..) | Event::ReadInput(..) | Event::Trap(_)
            | Event::Barrier(_) | Event::DeviceRead(..) | Event::DeviceWrite(..) =>
                return Err("expected a physical bus access".into()),
        };
        let address = u32::try_from(address).map_err(|_| "physical address exceeds GBA bus")?;
        let len = access.width.bits() / 8;
        if !matches!(access.width, Width::B8 | Width::B16 | Width::B32)
            || access.endian != Endian::Little || access.align != len
            || !address.is_multiple_of(u32::from(len))
        {
            return Err(format!("invalid physical access at {address:#010x}: {access:?}"));
        }
        let write = value.is_some();
        let (base, size) = match region(address) {
            Region::ExternalRam => EWRAM,
            Region::InternalRam => IWRAM,
            Region::Palette => PALETTE,
            Region::Vram => VRAM,
            Region::Oam => OAM,
            Region::GamePakSave if len == 1 && self.0.contains_key(&SRAM) => {
                (SRAM, self.0[&SRAM].len() as u32)
            }
            // MMIO and non-backed reads are external observations, not synthetic
            // RAM. An MMIO write is checked as an ordered bus action; its device
            // effects, if observable, must be present in later reads/boundaries.
            Region::Io if address < 0x0400_0400 && !inlined => return Ok(observed),
            Region::Bios | Region::GamePak(_) | Region::GamePakSave | Region::Unmapped | Region::Io
                if !write && !inlined => return Ok(observed),
            other @ (Region::Bios | Region::Io | Region::GamePak(_) | Region::GamePakSave
                | Region::Unmapped) => return Err(format!("unsupported {other:?} access at {address:#010x}")),
        };
        let offset = if base == VRAM.0 {
            // The final 32 KiB of each 128 KiB window mirrors 0x10000..0x17fff.
            // Capture rejects the inaccessible part of this mirror in bitmap modes.
            let offset = address & 0x1_ffff;
            if offset < size { offset } else { offset - 0x8000 }
        } else {
            address & (size - 1)
        };
        let canonical = base + offset;
        let cells = self.cells(canonical, usize::from(len))?;
        if let Some(value) = value {
            let value = value.low_u64() as u32;
            if inlined {
                compare_word("inline write", address, value, load(cells))?;
            } else if len != 1 || !matches!(base, 0x0500_0000 | 0x0600_0000 | 0x0700_0000) {
                for (cell, byte) in cells.iter().zip(value.to_le_bytes()) {
                    cell.set(byte);
                }
            } else if base == PALETTE.0 {
                for cell in self.cells(canonical & !1, 2)? {
                    cell.set(value as u8);
                }
            } else if base == VRAM.0 {
                return Err(format!("VRAM byte writes require video mode at {address:#010x}"));
            }
            // OAM byte writes are ignored by the device.
            Ok(None)
        } else {
            let actual = load(cells);
            let expected = observed.filter(|bits| bits.width() == access.width)
                .ok_or_else(|| format!("invalid trace read result at {address:#010x}"))?;
            compare_word("RAM read", address, expected.low_u64() as u32, actual)?;
            Ok(Some(Bits::from_u64(access.width, actual.into())))
        }
    }
}

fn load(cells: &[Cell<u8>]) -> u32 {
    let mut bytes = [0; 4];
    for (byte, cell) in bytes.iter_mut().zip(cells) {
        *byte = cell.get();
    }
    u32::from_le_bytes(bytes)
}

fn compare_word(kind: &str, address: u32, expected: u32, actual: u32) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!("{kind} at {address:#010x}: expected {expected:#010x}, got {actual:#010x}"))
    }
}
