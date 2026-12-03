use arch_gba::{ARM, PC, THUMB, cpu::{Mode, RegisterFile}, trace::Cpu};
use ir_core::{ast::{Bits, RegId, Width}, provenance::Address};

const THUMB_BIT: u32 = 0x20;
const IRQ_MASK: u32 = 0x80;
const IRQ_MODE: u32 = 0x12;

pub(crate) struct CpuFile {
    regs: RegisterFile,
    // The wire has the active register view, not initial values of hidden banks.
    seen: u16,
    irq_spsr: Option<u32>,
}

// A group becomes known when its bank is first visible. LR can be replaced
// independently by exception entry; it does not make that bank's SP known.
fn bank(mode: Mode, reg: u16) -> u8 {
    match (mode, reg) {
        (Mode::Fiq, 8..=12) => 1,
        (_, 8..=12) => 2,
        (Mode::Fiq, 13..=14) => 3,
        (Mode::Irq, 13..=14) => 4,
        (Mode::Supervisor, 13..=14) => 5,
        (Mode::Abort, 13..=14) => 6,
        (Mode::Undefined, 13..=14) => 7,
        (Mode::User | Mode::System, 13..=14) => 8,
        _ => 0,
    }
}

fn check_pc(cpu: &Cpu) -> Result<(), String> {
    let alignment = if cpu.cpsr & THUMB_BIT != 0 { 2 } else { 4 };
    if cpu.regs[15].is_multiple_of(alignment) {
        Ok(())
    } else {
        Err(format!("misaligned snapshot PC {:#010x}", cpu.regs[15]))
    }
}

impl CpuFile {
    pub(crate) fn new(initial: &Cpu) -> Result<Self, String> {
        check_pc(initial)?;
        let mut file = Self {
            regs: RegisterFile::new(initial.cpsr)?,
            seen: 0,
            irq_spsr: None,
        };
        for (reg, value) in (0..16).zip(initial.regs) {
            file.set_word(reg, value)?;
            file.seen |= 1 << bank(file.regs.mode(), reg);
        }
        Ok(file)
    }

    pub(crate) fn read(&self, reg: RegId, width: Width) -> Result<Bits, String> {
        let value = self.regs.read(reg)?;
        if value.width() != width {
            return Err(format!("wrong read width for ARM7 register {}", reg.0));
        }
        Ok(value)
    }

    pub(crate) fn write(&mut self, reg: RegId, value: &Bits) -> Result<(), String> {
        self.regs.write(reg, value)
    }

    fn word(&self, reg: u16) -> Result<u32, String> {
        self.read(RegId(reg), Width::B32).map(|bits| bits.low_u64() as u32)
    }

    fn set_word(&mut self, reg: u16, value: u32) -> Result<(), String> {
        self.write(RegId(reg), &Bits::from_u64(Width::B32, value.into()))
    }

    pub(super) fn address(&self) -> Result<Address, String> {
        Ok(Address {
            pc: self.word(PC.0)?.into(),
            context: if self.regs.cpsr() & THUMB_BIT == 0 { ARM } else { THUMB },
        })
    }

    pub(super) fn expect(&self, cpu: &Cpu) -> Result<(), String> {
        let actual = self.regs.cpsr();
        if actual != cpu.cpsr {
            return Err(format!("CPSR: expected {:#010x}, got {actual:#010x}", cpu.cpsr));
        }
        for (reg, expected) in (0..16).zip(cpu.regs) {
            compare_register(reg, expected, self.word(reg)?)?;
        }
        Ok(())
    }

    pub(crate) fn snapshot(&self) -> Result<Cpu, String> {
        let mut regs = [0; 16];
        for (reg, value) in (0..16).zip(&mut regs) {
            *value = self.word(reg)?;
        }
        Ok(Cpu { cpsr: self.regs.cpsr(), regs })
    }

    pub(super) fn irq(&mut self, entered: bool, post: &Cpu) -> Result<(), String> {
        check_pc(post)?;
        let pre_cpsr = self.regs.cpsr();
        let pre_pc = self.word(PC.0)?;
        let (cpsr, pc, link) = if entered {
            if pre_cpsr & IRQ_MASK != 0 {
                return Err("IRQ entry while IRQs are masked".into());
            }
            (pre_cpsr & !0x3f | IRQ_MODE | IRQ_MASK, 0x18, Some(pre_pc.wrapping_add(4)))
        } else {
            if self.regs.mode() != Mode::Irq || post.cpsr & 0x1f == IRQ_MODE {
                return Err("IRQ exit must leave IRQ mode".into());
            }
            // An IRQ already active at the start has no captured SPSR. In that
            // case the external event supplies it, not any guest instruction.
            let cpsr = self.irq_spsr.unwrap_or(post.cpsr);
            let mask = if cpsr & THUMB_BIT == 0 { !3 } else { !1 };
            (cpsr, self.word(14)?.wrapping_sub(4) & mask, None)
        };
        if post.cpsr != cpsr {
            return Err(format!("IRQ boundary CPSR: expected {cpsr:#010x}, got {:#010x}", post.cpsr));
        }

        // Work on a copy: verify every inferable field before publishing the
        // boundary, and import only the previously unobserved bank registers.
        let mut next = Self { regs: self.regs.clone(), seen: self.seen, irq_spsr: entered.then_some(pre_cpsr) };
        next.regs.set_cpsr(cpsr)?;
        for (reg, observed) in (0..16).zip(post.regs) {
            let group = 1 << bank(next.regs.mode(), reg);
            let value = match (reg, link) {
                (15, _) => Some(pc),
                (14, Some(lr)) => Some(lr),
                _ if self.seen & group != 0 => Some(next.word(reg)?),
                _ => None,
            };
            if let Some(value) = value {
                compare_register(reg, observed, value)?;
            }
            next.set_word(reg, value.unwrap_or(observed))?;
            next.seen |= group;
        }
        *self = next;
        Ok(())
    }
}

fn compare_register(reg: u16, expected: u32, actual: u32) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!("R{reg}: expected {expected:#010x}, got {actual:#010x}"))
    }
}
