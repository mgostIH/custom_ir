use ir_core::ast::{Bits, RegId, Width};
use arch_common::registers::x86::{FLAGS, RFLAGS};
use ir_runtime::{ProtocolError, RuntimeError, StateDelta};

use super::{Result, Tracee};
use crate::sys::{Fp, Gp};

pub(super) const TF: u64 = 1 << 8;
// Linux arch/x86/kernel/ptrace.c FLAG_MASK: CF PF AF ZF SF TF DF OF NT RF AC.
const WRITABLE_FLAGS: u64 = 0x8d5 | TF | (1 << 10) | (1 << 14) | (1 << 16) | (1 << 18);

pub(super) struct Registers {
    pub gp: Gp,
    fp: Option<Fp>,
}

fn flag(id: RegId) -> Option<u32> {
    FLAGS.iter().find(|(reg, _)| *reg == id).map(|&(_, bit)| bit)
}

impl Registers {
    pub fn load(child: &Tracee) -> Result<Self> {
        Ok(Self { gp: child.gp()?, fp: None })
    }

    fn fp(&mut self, child: &Tracee) -> Result<&mut Fp> {
        if self.fp.is_none() { self.fp = Some(child.fp()?); }
        Ok(self.fp.as_mut().expect("loaded FP registers"))
    }

    // RegId follows x86 instruction-encoding order, not Linux struct order.
    fn integer(&mut self, id: RegId) -> Result<&mut u64> {
        let gp = &mut self.gp;
        Ok(match id {
            RegId(0) => &mut gp.rax,
            RegId(1) => &mut gp.rcx,
            RegId(2) => &mut gp.rdx,
            RegId(3) => &mut gp.rbx,
            arch_common::registers::x86::RSP => &mut gp.rsp,
            RegId(5) => &mut gp.rbp,
            RegId(6) => &mut gp.rsi,
            RegId(7) => &mut gp.rdi,
            RegId(8) => &mut gp.r8,
            RegId(9) => &mut gp.r9,
            RegId(10) => &mut gp.r10,
            RegId(11) => &mut gp.r11,
            RegId(12) => &mut gp.r12,
            RegId(13) => &mut gp.r13,
            RegId(14) => &mut gp.r14,
            RegId(15) => &mut gp.r15,
            arch_common::registers::x86::RIP => &mut gp.rip,
            arch_common::registers::x86::FS_BASE => &mut gp.fs_base,
            arch_common::registers::x86::GS_BASE => &mut gp.gs_base,
            RFLAGS => &mut gp.eflags,
            _ => return Err(RuntimeError::UnknownRegister(id)),
        })
    }

    pub fn read(&mut self, child: &Tracee, id: RegId) -> Result<Bits> {
        if let Some(bit) = flag(id) {
            return Ok(Bits::from_u64(Width::B1, self.gp.eflags >> bit));
        }
        Ok(match id {
            arch_common::registers::x86::MXCSR => Bits::from_u64(Width::B32, self.fp(child)?.mxcsr.into()),
            RegId(n @ 32..=47) => {
                let lanes = self.fp(child)?.xmm_space.as_chunks::<4>().0[usize::from(n - 32)];
                let bytes = lanes.map(u32::to_le_bytes);
                Bits::from_le_bytes(Width::new(128).expect("XMM width"), bytes.as_flattened())
            }
            _ => Bits::from_u64(Width::B64, *self.integer(id)?),
        })
    }

    pub fn word(&mut self, child: &Tracee, reg: RegId) -> Result<u64> {
        let value = self.read(child, reg)?;
        if value.width().bits() > 64 {
            return Err(RuntimeError::RegisterWidth { reg, expected: Width::B64, actual: value.width() });
        }
        Ok(value.low_u64())
    }

    /// IRPB has already checked widths and consistency of individual flags
    /// with the aggregate. Stage both banks before changing either one.
    pub fn stage(&self, child: &Tracee, delta: &StateDelta) -> Result<Self> {
        let mut next = Self { gp: self.gp, fp: None };
        for (&id, bits) in &delta.regs {
            let value = bits.low_u64();
            match id {
                RFLAGS if (value ^ self.gp.eflags) & !WRITABLE_FLAGS != 0 => {
                    return Err(ProtocolError::InvalidValue.into());
                }
                arch_common::registers::x86::MXCSR => {
                    if value > 0xffff { return Err(ProtocolError::InvalidValue.into()); }
                    next.fp(child)?.mxcsr = value as u32;
                }
                RegId(n @ 32..=47) => {
                    let lanes = &mut next.fp(child)?.xmm_space.as_chunks_mut::<4>().0[usize::from(n - 32)];
                    for (lane, bytes) in lanes.iter_mut().zip(bits.to_le_bytes().as_chunks::<4>().0) {
                        *lane = u32::from_le_bytes(*bytes);
                    }
                }
                _ => if let Some(bit) = flag(id) {
                    next.gp.eflags = (next.gp.eflags & !(1 << bit)) | (value << bit);
                } else {
                    *next.integer(id)? = value;
                },
            }
        }
        Ok(next)
    }

    pub fn commit(self, child: &Tracee, delta: &StateDelta) -> Result<Self> {
        if let Some(fp) = self.fp { child.set_fp(&fp)?; }
        if delta.regs.keys().any(|id| !matches!(*id, arch_common::registers::x86::MXCSR | RegId(32..=47))) {
            child.set_gp(&self.gp)?;
        }
        // Some kernel register setters silently mask unsupported changes.
        let mut actual = Self::load(child)?;
        for (&reg, expected) in &delta.regs {
            if actual.read(child, reg)? != *expected { return Err(RuntimeError::RemoteIo); }
        }
        Ok(actual)
    }
}
