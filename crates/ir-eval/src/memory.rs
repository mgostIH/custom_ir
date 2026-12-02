//! A bounded RAM region suitable for replay. MMIO and machine-specific alignment belong in `MachineEnv`.
use crate::{Event, MachineEnv};
use ir_core::ast::*;
use std::{collections::BTreeMap, ops::Range};

#[derive(Clone, Debug, Default)]
pub struct Ram {
    pub base: u64,
    pub bytes: Vec<u8>,
    pub regs: BTreeMap<RegId, Bits>,
}
impl Ram {
    fn range(&self, address: u64, access: Access) -> Result<Range<usize>, String> {
        if !access.width.bits().is_multiple_of(8) {
            return Err("access width is not whole bytes".into());
        }
        if !access.align.is_power_of_two() || !address.is_multiple_of(u64::from(access.align)) {
            return Err(format!("misaligned access at {address:#x}"));
        }
        let count = usize::from(access.width.bits() / 8);
        if address.checked_add((count - 1) as u64).is_none() {
            return Err("access crosses address space".into());
        }
        let start = address
            .checked_sub(self.base)
            .and_then(|n| usize::try_from(n).ok());
        start
            .and_then(|s| {
                s.checked_add(count)
                    .filter(|e| *e <= self.bytes.len())
                    .map(|e| s..e)
            })
            .ok_or_else(|| format!("unmapped access at {address:#x}"))
    }
    pub fn load(&self, addr: u64, a: Access) -> Result<Bits, String> {
        let bytes = &self.bytes[self.range(addr, a)?];
        Ok(if a.width.bits() <= 64 {
            let mut word = [0; 8];
            if a.endian == Endian::Little {
                word[..bytes.len()].copy_from_slice(bytes);
            } else {
                for (dst, src) in word.iter_mut().zip(bytes.iter().rev()) {
                    *dst = *src;
                }
            }
            Bits::from_u64(a.width, u64::from_le_bytes(word))
        } else if a.endian == Endian::Little {
            Bits::from_le_bytes(a.width, bytes)
        } else {
            let reversed: Vec<_> = bytes.iter().rev().copied().collect();
            Bits::from_le_bytes(a.width, &reversed)
        })
    }
}
impl MachineEnv for Ram {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(id, width) => self
                .regs
                .get(&id)
                .filter(|b| b.width() == width)
                .cloned()
                .map(Some)
                .ok_or_else(|| format!("undefined or wrong-width register {}", id.0)),
            Event::WriteReg(id, v) => {
                self.regs.insert(id, v.clone());
                Ok(None)
            }
            Event::ReadMem(addr, a) => self.load(addr, a).map(Some),
            Event::WriteMem(addr, a, v) => {
                if a.width != v.width() {
                    return Err("incorrect store width".into());
                }
                let range = self.range(addr, a)?;
                let dst = &mut self.bytes[range];
                let word;
                let wide;
                let src = if a.width.bits() <= 64 {
                    word = v.low_u64().to_le_bytes();
                    &word[..dst.len()]
                } else {
                    wide = v.to_le_bytes();
                    wide.as_slice()
                };
                if a.endian == Endian::Little {
                    dst.copy_from_slice(src);
                } else {
                    for (dest, b) in dst.iter_mut().zip(src.iter().rev()) {
                        *dest = *b;
                    }
                }
                Ok(None)
            }
            Event::ReadInput(id, _) => Err(format!("unconfigured input {id}")),
            Event::Barrier(_) => Ok(None), // All RAM operations have already completed.
            Event::Trap(n) => Err(format!("unhandled trap {n}")),
            Event::DeviceRead(id, _) | Event::DeviceWrite(id, _) => {
                Err(format!("unmapped device {id}"))
            }
        }
    }
}
