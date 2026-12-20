//! Translate ARM7TDMI data-memory requests to physical GBA bus transactions.
//!
//! Timing, Game Pak GPIO/EEPROM, BIOS read protection, and open bus still require an
//! external system model; the adapter does not turn those regions into ordinary RAM.
use ir_core::ast::{Access, Bits, Endian, Width};
use ir_eval::{Event, MachineEnv};

const BYTE: Access = Access {
    width: Width::B8,
    endian: Endian::Little,
    align: 1,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Region {
    Bios,
    ExternalRam,
    InternalRam,
    Io,
    Palette,
    Vram,
    Oam,
    GamePak(u8),
    GamePakSave,
    Unmapped,
}

/// The wait-state window number distinguishes the three aliases of the Game Pak bus.
pub fn region(address: u32) -> Region {
    match address >> 24 {
        0 if address < 0x4000 => Region::Bios,
        2 => Region::ExternalRam,
        3 => Region::InternalRam,
        4 => Region::Io,
        5 => Region::Palette,
        6 => Region::Vram,
        7 => Region::Oam,
        n @ 8..=13 => Region::GamePak(((n - 8) / 2) as u8),
        14..=15 => Region::GamePakSave,
        _ => Region::Unmapped,
    }
}

/// Wrap the physical bus host when replaying IR from the GBA lifter.
///
/// CPU memory events carry the original effective address, the CPU transfer width,
/// and either `align=1` (the CPU accepts unaligned addresses) or, for reads from
/// [`crate::checked_assume_aligned_loads`], the natural alignment of the transfer.
/// A naturally aligned event at a misaligned address violates that view's
/// precondition and is rejected before reaching the host. The physical host sees one
/// naturally aligned transaction per event on the normal bus. On the 8-bit Game Pak
/// save bus it sees one byte transaction at the original address: reads replicate the
/// byte across the CPU result, and writes select the lane named by the low address bits.
/// The CPU's own word/halfword load rotation happens in IR after the read.
/// Non-memory events and callback errors pass through in order.
pub struct GbaBus<E> {
    pub inner: E,
}

impl<E: MachineEnv> MachineEnv for GbaBus<E> {
    fn observations(&mut self) -> Option<&mut ir_eval::ObservationState> { self.inner.observations() }
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadMem(address, cpu) => {
                let (address, physical) = physical_access(address, cpu)?;
                let result = self.inner.event(Event::ReadMem(address, physical))?;
                if physical.width == cpu.width {
                    return Ok(result);
                }
                result
                    .map(|byte| {
                        if byte.width() != Width::B8 {
                            return Err("GBA save bus read did not return a byte".into());
                        }
                        Ok(Bits::from_u64(cpu.width, byte.low_u64() * 0x0101_0101))
                    })
                    .transpose()
            }
            Event::WriteMem(address, cpu, value) => {
                let (address, physical) = physical_access(address, cpu)?;
                if physical.width == cpu.width {
                    return self.inner.event(Event::WriteMem(address, physical, value));
                }
                let lane = address & u64::from(cpu.width.bits() / 8 - 1);
                let byte = Bits::from_u64(Width::B8, value.low_u64() >> (lane * 8));
                self.inner.event(Event::WriteMem(address, physical, &byte))
            }
            other @ (Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadInput(..)
            | Event::Trap(_)
            | Event::Barrier(_)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..)) => self.inner.event(other),
        }
    }
}

fn physical_access(address: u64, cpu: Access) -> Result<(u64, Access), String> {
    let cpu_address = u32::try_from(address).map_err(|_| "GBA address exceeds 32 bits")?;
    if cpu.endian != Endian::Little || !matches!(cpu.width, Width::B8 | Width::B16 | Width::B32) {
        return Err("invalid GBA CPU memory access".into());
    }
    let natural = cpu.width.bits() / 8;
    if cpu.align != 1 && cpu.align != natural {
        return Err("invalid GBA CPU memory access".into());
    }
    if !address.is_multiple_of(u64::from(cpu.align)) {
        return Err(format!("misaligned access at {address:#x}"));
    }
    // Select the bus before alignment: the save chip sees the original low address bits.
    if region(cpu_address) == Region::GamePakSave {
        return Ok((address, BYTE));
    }
    Ok((address & !u64::from(natural - 1), Access { align: natural, ..cpu }))
}
