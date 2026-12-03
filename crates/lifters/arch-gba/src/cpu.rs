//! The L0 register IDs name the active bank. Switching a host-supplied CPSR selects a bank;
//! it never copies registers between modes. Exception entry itself is a host decision.
use crate::{C, N, T, V, Z};
use ir_core::ast::{Bits, RegId, Width};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    User,
    Fiq,
    Irq,
    Supervisor,
    Abort,
    Undefined,
    System,
}
impl Mode {
    pub(crate) fn decode(cpsr: u32) -> Result<Self, String> {
        Ok(match cpsr & 31 {
            0x10 => Self::User,
            0x11 => Self::Fiq,
            0x12 => Self::Irq,
            0x13 => Self::Supervisor,
            0x17 => Self::Abort,
            0x1b => Self::Undefined,
            0x1f => Self::System,
            n => return Err(format!("invalid ARM7 processor mode {n:#x}")),
        })
    }
    fn slot(self, r: u16) -> usize {
        // 0..15: shared/user view. FIQ has seven additional registers, four other banks two each.
        match (self, r) {
            (Self::Fiq, 8..=14) => 16 + usize::from(r - 8),
            (Self::Irq, 13..=14) => 23 + usize::from(r - 13),
            (Self::Supervisor, 13..=14) => 25 + usize::from(r - 13),
            (Self::Abort, 13..=14) => 27 + usize::from(r - 13),
            (Self::Undefined, 13..=14) => 29 + usize::from(r - 13),
            _ => usize::from(r),
        }
    }
}
#[derive(Clone, Debug)]
pub struct RegisterFile {
    bank: [u32; 31],
    cpsr: u32,
    mode: Mode,
}
fn flag_bit(r: RegId) -> Option<u8> {
    match r {
        N => Some(31),
        Z => Some(30),
        C => Some(29),
        V => Some(28),
        T => Some(5),
        _ => None,
    }
}
impl RegisterFile {
    pub fn new(cpsr: u32) -> Result<Self, String> {
        Ok(Self {
            bank: [0; 31],
            cpsr,
            mode: Mode::decode(cpsr)?,
        })
    }
    pub fn cpsr(&self) -> u32 {
        self.cpsr
    }
    pub fn set_cpsr(&mut self, cpsr: u32) -> Result<(), String> {
        self.mode = Mode::decode(cpsr)?;
        self.cpsr = cpsr;
        Ok(())
    }
    pub fn mode(&self) -> Mode {
        self.mode
    }
    pub fn read(&self, id: RegId) -> Result<Bits, String> {
        if id.0 <= 15 {
            Ok(Bits::from_u64(
                Width::B32,
                self.bank[self.mode.slot(id.0)].into(),
            ))
        } else if let Some(bit) = flag_bit(id) {
            Ok(Bits::from_u64(Width::B1, ((self.cpsr >> bit) & 1).into()))
        } else {
            Err(format!("unknown ARM7 register {}", id.0))
        }
    }
    pub fn write(&mut self, id: RegId, value: &Bits) -> Result<(), String> {
        if id.0 <= 15 && value.width() == Width::B32 {
            self.bank[self.mode.slot(id.0)] = value.low_u64() as u32;
        } else if let Some(bit) = flag_bit(id)
            && value.width() == Width::B1
        {
            self.cpsr = (self.cpsr & !(1 << bit)) | ((value.low_u64() as u32) << bit);
        } else {
            return Err(format!(
                "invalid ARM7 register write to {} of {}",
                id.0,
                value.width()
            ));
        }
        Ok(())
    }
}
