//! Ordinary EWRAM/IWRAM and a read-only cartridge. No flash timing, DMA, or
//! device substitution: the validation slice starts *after* ReadFlashSector.
use crate::{ROM, SECTOR, SENTINEL, SP, TABLE, image::Image};
use arch_gba::bus::GbaBus;
use ir_core::ast::{Access, Bits, Endian, RegId, Width};
use ir_eval::{Event, MachineEnv, memory::Ram};
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
struct Memory<'a> {
    rom: &'a [u8],
    ewram: Ram,
    iwram: Ram,
}

impl Memory<'_> {
    fn ram(&mut self, addr: u64) -> Result<&mut Ram, String> {
        match addr >> 24 {
            2 => Ok(&mut self.ewram),
            3 => Ok(&mut self.iwram),
            _ => Err(format!("outside showcase RAM at {addr:#x}")),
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
                Ok(Some(match a.endian {
                    Endian::Little => Bits::from_le_bytes(a.width, bytes),
                    Endian::Big => Bits::from_be_bytes(a.width, bytes),
                }))
            }
            Event::ReadMem(addr, _) | Event::WriteMem(addr, ..) => self.ram(addr)?.event(e),
            Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadInput(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..)
            | Event::Trap(_)
            | Event::Barrier(_) => self.ewram.event(e),
        }
    }
}

pub struct Host<'a>(GbaBus<Memory<'a>>);
impl Clone for Host<'_> {
    fn clone(&self) -> Self {
        Self(GbaBus {
            inner: self.0.inner.clone(),
        })
    }
}
impl PartialEq for Host<'_> {
    fn eq(&self, other: &Self) -> bool {
        let (a, b) = (&self.0.inner, &other.0.inner);
        (std::ptr::eq(a.rom, b.rom) || a.rom == b.rom)
            && a.ewram.regs == b.ewram.regs
            && a.ewram.bytes == b.ewram.bytes
            && a.iwram.bytes == b.iwram.bytes
    }
}
impl Eq for Host<'_> {}
impl std::fmt::Debug for Host<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Host")
            .field("regs", &self.0.inner.ewram.regs)
            .finish_non_exhaustive()
    }
}
impl<'a> Host<'a> {
    fn base(image: &'a Image, sector: &[u8; 4096], pc: u64) -> Self {
        let mut regs = BTreeMap::new();
        for id in 0..=arch_gba::T.0 {
            let reg = RegId(id);
            let width = if id < 16 { Width::B32 } else { Width::B1 };
            let raw = if reg == arch_gba::T {
                1
            } else if reg == arch_gba::SP {
                SP
            } else if reg == arch_gba::LR {
                SENTINEL | 1
            } else if reg == arch_gba::PC {
                pc
            } else {
                0
            };
            regs.insert(reg, Bits::from_u64(width, raw));
        }
        let mut ewram = Ram {
            base: SECTOR,
            bytes: vec![0; 256 * 1024],
            regs,
        };
        ewram.bytes[..sector.len()].copy_from_slice(sector);
        Self(GbaBus {
            inner: Memory {
                rom: &image.rom,
                ewram,
                iwram: Ram {
                    base: 0x03000000,
                    bytes: vec![0; 32 * 1024],
                    ..Default::default()
                },
            },
        })
    }
    fn set(&mut self, id: u16, v: u64) {
        self.0
            .inner
            .ewram
            .regs
            .insert(RegId(id), Bits::from_u64(Width::B32, v));
    }
    pub fn reg(&self, id: RegId) -> u64 {
        self.0.inner.ewram.regs[&id].low_u64()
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
            host.0
                .inner
                .event(Event::WriteMem(addr, access, &Bits::from_u64(width, value)))?;
        }
        Ok(host)
    }
}
impl MachineEnv for Host<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        self.0.event(event)
    }
}
