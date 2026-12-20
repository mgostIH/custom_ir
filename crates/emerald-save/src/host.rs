//! Ordinary EWRAM/IWRAM and a read-only cartridge. No flash timing, DMA, or
//! device substitution: the validation slice starts *after* ReadFlashSector.
use crate::{ROM, SECTOR, SENTINEL, SP, TABLE, image::Image};
use arch_gba::bus::GbaBus;
use ir_core::ast::{Access, Bits, Endian, RegId, Width};
use ir_cranelift::{FastAlignment, FastMemoryEnv, FastRegion, Machine};
use ir_eval::{Event, Exit, MachineEnv};
use std::{cell::Cell, collections::BTreeMap};

const IWRAM: u64 = 0x0300_0000;
pub(crate) const FAST_REGIONS: usize = 3;

struct Memory<'a> {
    rom: &'a [u8],
    ewram: &'a [Cell<u8>],
    iwram: &'a [Cell<u8>],
    regs: &'a mut BTreeMap<RegId, Bits>,
}

impl Memory<'_> {
    fn ram(&self, addr: u64, access: Access, store: Option<&Bits>) -> Result<Option<Bits>, String> {
        let (base, bytes) = match addr >> 24 {
            2 => (SECTOR, self.ewram),
            3 => (IWRAM, self.iwram),
            _ => return Err(format!("outside showcase RAM at {addr:#x}")),
        };
        if store.is_some_and(|value| access.width != value.width()) {
            return Err("incorrect store width".into());
        }
        if !access.align.is_power_of_two() || !addr.is_multiple_of(u64::from(access.align)) {
            return Err(format!("misaligned access at {addr:#x}"));
        }
        // GbaBus forwards only little-endian byte, halfword and word accesses.
        debug_assert_eq!(access.endian, Endian::Little);
        debug_assert!(matches!(access.width, Width::B8 | Width::B16 | Width::B32));
        let start = (addr - base) as usize;
        let count = usize::from(access.width.bits() / 8);
        let cells = bytes
            .get(start..start + count)
            .ok_or_else(|| format!("unmapped access at {addr:#x}"))?;
        if let Some(value) = store {
            let word = (value.low_u64() as u32).to_le_bytes();
            for (dst, byte) in cells.iter().zip(word) {
                dst.set(byte);
            }
            Ok(None)
        } else {
            let mut word = [0; 4];
            for (dst, src) in word.iter_mut().zip(cells) {
                *dst = src.get();
            }
            Ok(Some(Bits::from_u64(
                access.width,
                u32::from_le_bytes(word).into(),
            )))
        }
    }
}
impl MachineEnv for Memory<'_> {
    fn event(&mut self, e: Event<'_>) -> Result<Option<Bits>, String> {
        match e {
            Event::ReadMem(addr, a) if addr >= ROM => {
                let size = usize::from(a.width.bits().div_ceil(8));
                let start = usize::try_from(addr - ROM).map_err(|_| "ROM address overflow")?;
                let bytes = start
                    .checked_add(size)
                    .and_then(|end| self.rom.get(start..end))
                    .ok_or_else(|| format!("unmapped ROM at {addr:#x}"))?;
                Ok(Some(Bits::from_le_bytes(a.width, bytes)))
            }
            Event::ReadMem(addr, access) => self.ram(addr, access, None),
            Event::WriteMem(addr, access, value) => self.ram(addr, access, Some(value)),
            Event::ReadReg(id, width) => self
                .regs
                .get(&id)
                .filter(|bits| bits.width() == width)
                .cloned()
                .map(Some)
                .ok_or_else(|| format!("undefined or wrong-width register {}", id.0)),
            Event::WriteReg(id, value) => {
                self.regs.insert(id, value.clone());
                Ok(None)
            }
            Event::ReadInput(id, _) => Err(format!("unconfigured input {id}")),
            Event::Barrier(_) => Ok(None),
            Event::Trap(code) => Err(format!("unhandled trap {code}")),
            Event::DeviceRead(id, _) | Event::DeviceWrite(id, _) => {
                Err(format!("unmapped device {id}"))
            }
        }
    }
}

struct FastHost<'a> {
    bus: GbaBus<Memory<'a>>,
    regions: [FastRegion<'a>; FAST_REGIONS],
}

impl MachineEnv for FastHost<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        self.bus.event(event)
    }
}

impl<'a> FastMemoryEnv<'a> for FastHost<'a> {
    fn fast_regions(&self) -> &[FastRegion<'a>] {
        &self.regions
    }
}

#[derive(Clone)]
pub struct Host<'a> {
    rom: &'a [u8],
    ewram: Vec<u8>,
    iwram: Vec<u8>,
    regs: BTreeMap<RegId, Bits>,
}
impl PartialEq for Host<'_> {
    fn eq(&self, other: &Self) -> bool {
        (std::ptr::eq(self.rom, other.rom) || self.rom == other.rom)
            && self.regs == other.regs
            && self.ewram == other.ewram
            && self.iwram == other.iwram
    }
}
impl Eq for Host<'_> {}
impl std::fmt::Debug for Host<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Host")
            .field("regs", &self.regs)
            .finish_non_exhaustive()
    }
}
impl<'a> Host<'a> {
    fn base(image: &'a Image, sector: &[u8; 4096], pc: u64) -> Self {
        let mut regs = BTreeMap::new();
        for id in 0..=arch_common::registers::gba::T.0 {
            let reg = RegId(id);
            let width = if id < 16 { Width::B32 } else { Width::B1 };
            let raw = if reg == arch_common::registers::gba::T {
                1
            } else if reg == arch_common::registers::gba::SP {
                SP
            } else if reg == arch_common::registers::gba::LR {
                SENTINEL | 1
            } else if reg == arch_common::registers::gba::PC {
                pc
            } else {
                0
            };
            regs.insert(reg, Bits::from_u64(width, raw));
        }
        let mut ewram = vec![0; 256 * 1024];
        ewram[..sector.len()].copy_from_slice(sector);
        Self {
            rom: &image.rom,
            ewram,
            iwram: vec![0; 32 * 1024],
            regs,
        }
    }
    fn set(&mut self, id: u16, v: u64) {
        self.regs.insert(RegId(id), Bits::from_u64(Width::B32, v));
    }
    pub fn reg(&self, id: RegId) -> u64 {
        self.regs[&id].low_u64()
    }

    fn memory(&mut self) -> Memory<'_> {
        Memory {
            rom: self.rom,
            ewram: Cell::from_mut(self.ewram.as_mut_slice()).as_slice_of_cells(),
            iwram: Cell::from_mut(self.iwram.as_mut_slice()).as_slice_of_cells(),
            regs: &mut self.regs,
        }
    }

    /// Run code checked once at compilation for GBA CPU transfer shapes.
    /// For these transfers a naturally aligned hit matches the GbaBus transaction.
    pub(crate) fn run_fast(
        &mut self,
        machine: &mut Machine<'_, '_>,
        budget: u64,
    ) -> Result<Exit, String> {
        // The bus and the JIT share the cells. Neither can reach the owning
        // vectors while the windows are live.
        let memory = self.memory();
        let alignment = FastAlignment::NaturalOnly;
        let regions = [
            FastRegion::writable(SECTOR, memory.ewram, alignment),
            FastRegion::writable(IWRAM, memory.iwram, alignment),
            FastRegion::readonly(ROM, memory.rom, alignment),
        ];
        machine.run_fast(
            &mut FastHost {
                bus: GbaBus { inner: memory },
                regions,
            },
            budget,
        )
    }

    pub fn checksum(image: &'a Image, sector: &[u8; 4096], size: u16) -> Result<Self, String> {
        if usize::from(size) > sector.len() {
            return Err("checksum size exceeds supplied sector".into());
        }
        let mut host = Self::base(image, sector, image.checksum);
        host.set(0, SECTOR);
        host.set(1, size.into());
        Ok(host)
    }
    pub fn validator(image: &'a Image, sector: &[u8; 4096]) -> Result<Self, String> {
        let mut host = Self::base(image, sector, image.validator);
        host.set(7, image.gptr);
        host.set(10, TABLE);
        // SaveBlock1 chunk zero: logical ID 1, full 3968-byte data region.
        for (addr, width, value) in [
            (image.gptr, Width::B32, SECTOR),
            (TABLE + 8 + 4, Width::B16, 3968),
        ] {
            let access = Access {
                width,
                endian: Endian::Little,
                align: width.bits() / 8,
            };
            host.memory()
                .event(Event::WriteMem(addr, access, &Bits::from_u64(width, value)))?;
        }
        Ok(host)
    }
}
impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        GbaBus {
            inner: self.memory(),
        }
        .event(event)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fallback_uses_shared_cells_and_gba_bus_rules() -> Result<(), String> {
        let image = Image::fixture()?;
        let mut host = Host::checksum(&image, &[0; 4096], 4096)?;
        let memory = host.memory();
        let cells = memory.ewram;
        let mut bus = GbaBus { inner: memory };
        let word = Access {
            width: Width::B32,
            endian: Endian::Little,
            align: 1,
        };
        cells[0].set(0x5b);
        assert_eq!(
            bus.event(Event::ReadMem(SECTOR + 1, word))?,
            Some(Bits::from_u64(Width::B32, 0x5b))
        );
        let value = Bits::from_u64(Width::B32, 0x4433_2211);
        bus.event(Event::WriteMem(SECTOR + 3, word, &value))?;
        assert_eq!(
            std::array::from_fn(|i| cells[i].get()),
            [0x11, 0x22, 0x33, 0x44]
        );
        assert_eq!(
            bus.event(Event::WriteMem(ROM, word, &value)),
            Err(format!("outside showcase RAM at {ROM:#x}"))
        );
        let unmapped = IWRAM + 32 * 1024;
        assert_eq!(
            bus.event(Event::ReadMem(unmapped, word)),
            Err(format!("unmapped access at {unmapped:#x}"))
        );
        Ok(())
    }
}
