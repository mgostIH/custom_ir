use ir_protocol::{Bits, ProtocolError, RegId, RuntimeError, StateDelta, Width, registers::x86::{FLAGS, RFLAGS}};

use super::{Result, Tracee};
use crate::sys::{Fp, Gp};

pub(super) const TF: u64 = 1 << 8;
// Linux arch/x86/kernel/ptrace.c FLAG_MASK: CF PF AF ZF SF TF DF OF NT RF AC.
const WRITABLE_FLAGS: u64 = 0x8d5 | TF | (1 << 10) | (1 << 14) | (1 << 16) | (1 << 18);
const XFEATURE_MASK_SSE: u64 = 1 << 1;
const XFEATURE_MASK_YMM: u64 = 1 << 2;
const FP_XSTATE_MAGIC1: u32 = 0x4650_5853;
const FPX_SW_MAGIC1_OFF: usize = 464;
const FPX_SW_XFEATURES_OFF: usize = 472;
const FPX_SW_XSTATE_SIZE_OFF: usize = 480;
const XSTATE_MXCSR_OFF: usize = 24;
const XSTATE_XMM_OFF: usize = 160;
const XSTATE_BV_OFF: usize = 512;
const XSTATE_COMP_BV_OFF: usize = 520;
const XSTATE_YMMH_OFF: usize = 576;
const XSTATE_YMMH_END: usize = XSTATE_YMMH_OFF + 16 * 16;

#[derive(Clone)]
enum VectorState {
    Xstate(Vec<u8>),
    LegacyFp(Box<Fp>),
}

fn xstate_has_standard_ymm(buf: &[u8]) -> bool {
    if buf.len() < XSTATE_YMMH_END {
        return false;
    }
    let magic1 = u32::from_le_bytes(buf[FPX_SW_MAGIC1_OFF..FPX_SW_MAGIC1_OFF + 4].try_into().expect("4 bytes"));
    if magic1 == FP_XSTATE_MAGIC1 {
        let xfeatures = u64::from_le_bytes(buf[FPX_SW_XFEATURES_OFF..FPX_SW_XFEATURES_OFF + 8].try_into().expect("8 bytes"));
        let xstate_size = u32::from_le_bytes(buf[FPX_SW_XSTATE_SIZE_OFF..FPX_SW_XSTATE_SIZE_OFF + 4].try_into().expect("4 bytes"));
        if (xfeatures & XFEATURE_MASK_YMM) == 0 || usize::try_from(xstate_size).is_ok_and(|sz| sz > buf.len()) {
            return false;
        }
    }
    let xcomp_bv = u64::from_le_bytes(buf[XSTATE_COMP_BV_OFF..XSTATE_COMP_BV_OFF + 8].try_into().expect("8 bytes"));
    // Refuse compacted XSAVE headers rather than misreading fixed offset 576.
    (xcomp_bv & (1u64 << 63)) == 0
}

fn xstate_bv(buf: &[u8]) -> u64 {
    u64::from_le_bytes(buf[XSTATE_BV_OFF..XSTATE_BV_OFF + 8].try_into().expect("8 bytes"))
}

fn set_xstate_bv(buf: &mut [u8], bv: u64) {
    buf[XSTATE_BV_OFF..XSTATE_BV_OFF + 8].copy_from_slice(&bv.to_le_bytes());
}

pub(super) struct Registers {
    pub gp: Gp,
    vec: Option<VectorState>,
}

fn flag(id: RegId) -> Option<u32> {
    FLAGS.iter().find(|(reg, _)| *reg == id).map(|&(_, bit)| bit)
}

impl Registers {
    pub fn load(child: &Tracee) -> Result<Self> {
        Ok(Self { gp: child.gp()?, vec: None })
    }

    fn vec_state(&mut self, child: &Tracee) -> Result<&mut VectorState> {
        if self.vec.is_none() {
            self.vec = Some(match child.xstate()? {
                Some(buf) => VectorState::Xstate(buf),
                None => VectorState::LegacyFp(Box::new(child.fp()?)),
            });
        }
        Ok(self.vec.as_mut().expect("loaded vector/FP state"))
    }

    // RegId follows x86 instruction-encoding order, not Linux struct order.
    fn integer(&mut self, id: RegId) -> Result<&mut u64> {
        let gp = &mut self.gp;
        Ok(match id {
            RegId(0) => &mut gp.rax,
            RegId(1) => &mut gp.rcx,
            RegId(2) => &mut gp.rdx,
            RegId(3) => &mut gp.rbx,
            ir_protocol::registers::x86::RSP => &mut gp.rsp,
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
            ir_protocol::registers::x86::RIP => &mut gp.rip,
            ir_protocol::registers::x86::FS_BASE => &mut gp.fs_base,
            ir_protocol::registers::x86::GS_BASE => &mut gp.gs_base,
            RFLAGS => &mut gp.eflags,
            _ => return Err(RuntimeError::UnknownRegister(id)),
        })
    }

    pub fn read(&mut self, child: &Tracee, id: RegId) -> Result<Bits> {
        if let Some(bit) = flag(id) {
            return Ok(Bits::from_u64(Width::B1, self.gp.eflags >> bit));
        }
        Ok(match id {
            ir_protocol::registers::x86::MXCSR => match self.vec_state(child)? {
                VectorState::Xstate(buf) => {
                    let val = u32::from_le_bytes(buf[XSTATE_MXCSR_OFF..XSTATE_MXCSR_OFF + 4].try_into().expect("4 bytes"));
                    Bits::from_u64(Width::B32, val.into())
                }
                VectorState::LegacyFp(fp) => Bits::from_u64(Width::B32, fp.mxcsr.into()),
            },
            RegId(n @ 32..=47) => {
                let xmm_w = Width::new(128).expect("XMM width");
                match self.vec_state(child)? {
                    VectorState::Xstate(buf) => {
                        if (xstate_bv(buf) & XFEATURE_MASK_SSE) == 0 {
                            Bits::from_le_bytes(xmm_w, &[0u8; 16])
                        } else {
                            let off = XSTATE_XMM_OFF + usize::from(n - 32) * 16;
                            Bits::from_le_bytes(xmm_w, &buf[off..off + 16])
                        }
                    }
                    VectorState::LegacyFp(fp) => {
                        let lanes = fp.xmm_space.as_chunks::<4>().0[usize::from(n - 32)];
                        let bytes = lanes.map(u32::to_le_bytes);
                        Bits::from_le_bytes(xmm_w, bytes.as_flattened())
                    }
                }
            }
            RegId(n @ 48..=63) => {
                let ymmh_w = Width::new(128).expect("YMMH width");
                match self.vec_state(child)? {
                    VectorState::Xstate(buf) if xstate_has_standard_ymm(buf) => {
                        // Available component in architectural initial state reads as 0;
                        // unavailable component (below) returns UnknownRegister instead of fabricating 0.
                        if (xstate_bv(buf) & XFEATURE_MASK_YMM) == 0 {
                            Bits::from_le_bytes(ymmh_w, &[0u8; 16])
                        } else {
                            let off = XSTATE_YMMH_OFF + usize::from(n - 48) * 16;
                            Bits::from_le_bytes(ymmh_w, &buf[off..off + 16])
                        }
                    }
                    VectorState::Xstate(_) | VectorState::LegacyFp(_) => {
                        return Err(RuntimeError::UnknownRegister(id));
                    }
                }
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
        let mut next = Self { gp: self.gp, vec: None };
        for (&id, bits) in &delta.regs {
            let value = bits.low_u64();
            match id {
                RFLAGS if (value ^ self.gp.eflags) & !WRITABLE_FLAGS != 0 => {
                    return Err(ProtocolError::InvalidValue.into());
                }
                ir_protocol::registers::x86::MXCSR => {
                    if value > 0xffff { return Err(ProtocolError::InvalidValue.into()); }
                    match next.vec_state(child)? {
                        VectorState::Xstate(buf) => {
                            let bv = xstate_bv(buf);
                            if (bv & XFEATURE_MASK_SSE) == 0 {
                                buf[XSTATE_XMM_OFF..XSTATE_XMM_OFF + 16 * 16].fill(0);
                            }
                            buf[XSTATE_MXCSR_OFF..XSTATE_MXCSR_OFF + 4].copy_from_slice(&(value as u32).to_le_bytes());
                            set_xstate_bv(buf, bv | XFEATURE_MASK_SSE);
                        }
                        VectorState::LegacyFp(fp) => fp.mxcsr = value as u32,
                    }
                }
                RegId(n @ 32..=47) => {
                    let bytes = bits.to_le_bytes();
                    match next.vec_state(child)? {
                        VectorState::Xstate(buf) => {
                            let bv = xstate_bv(buf);
                            if (bv & XFEATURE_MASK_SSE) == 0 {
                                buf[XSTATE_XMM_OFF..XSTATE_XMM_OFF + 16 * 16].fill(0);
                                if buf[XSTATE_MXCSR_OFF..XSTATE_MXCSR_OFF + 4] == [0; 4] {
                                    buf[XSTATE_MXCSR_OFF..XSTATE_MXCSR_OFF + 4].copy_from_slice(&0x1f80u32.to_le_bytes());
                                }
                            }
                            let off = XSTATE_XMM_OFF + usize::from(n - 32) * 16;
                            buf[off..off + 16].copy_from_slice(&bytes[..16]);
                            set_xstate_bv(buf, bv | XFEATURE_MASK_SSE);
                        }
                        VectorState::LegacyFp(fp) => {
                            let lanes = &mut fp.xmm_space.as_chunks_mut::<4>().0[usize::from(n - 32)];
                            for (lane, chunk) in lanes.iter_mut().zip(bytes.as_chunks::<4>().0) {
                                *lane = u32::from_le_bytes(*chunk);
                            }
                        }
                    }
                }
                RegId(n @ 48..=63) => {
                    let bytes = bits.to_le_bytes();
                    match next.vec_state(child)? {
                        VectorState::Xstate(buf) if xstate_has_standard_ymm(buf) => {
                            let bv = xstate_bv(buf);
                            if (bv & XFEATURE_MASK_YMM) == 0 {
                                buf[XSTATE_YMMH_OFF..XSTATE_YMMH_END].fill(0);
                            }
                            let off = XSTATE_YMMH_OFF + usize::from(n - 48) * 16;
                            buf[off..off + 16].copy_from_slice(&bytes[..16]);
                            set_xstate_bv(buf, bv | XFEATURE_MASK_YMM);
                        }
                        VectorState::Xstate(_) | VectorState::LegacyFp(_) => {
                            return Err(RuntimeError::UnknownRegister(id));
                        }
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
        match self.vec {
            Some(VectorState::Xstate(buf)) => child.set_xstate(&buf)?,
            Some(VectorState::LegacyFp(fp)) => child.set_fp(&fp)?,
            None => {}
        }
        if delta.regs.keys().any(|id| !matches!(*id, ir_protocol::registers::x86::MXCSR | RegId(32..=63))) {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn xstate_header_checks_length_and_compacted_format() {
        assert!(!xstate_has_standard_ymm(&vec![0u8; 576]));
        let mut std_buf = vec![0u8; XSTATE_YMMH_END];
        assert!(xstate_has_standard_ymm(&std_buf));
        std_buf[FPX_SW_MAGIC1_OFF..FPX_SW_MAGIC1_OFF + 4]
            .copy_from_slice(&FP_XSTATE_MAGIC1.to_le_bytes());
        assert!(!xstate_has_standard_ymm(&std_buf), "FP_XSTATE_MAGIC1 without YMM feature bit must be rejected");
        std_buf[FPX_SW_XFEATURES_OFF..FPX_SW_XFEATURES_OFF + 8]
            .copy_from_slice(&(XFEATURE_MASK_SSE | XFEATURE_MASK_YMM).to_le_bytes());
        std_buf[FPX_SW_XSTATE_SIZE_OFF..FPX_SW_XSTATE_SIZE_OFF + 4]
            .copy_from_slice(&(XSTATE_YMMH_END as u32).to_le_bytes());
        assert!(xstate_has_standard_ymm(&std_buf));
        std_buf[FPX_SW_XSTATE_SIZE_OFF..FPX_SW_XSTATE_SIZE_OFF + 4]
            .copy_from_slice(&((XSTATE_YMMH_END + 64) as u32).to_le_bytes());
        assert!(!xstate_has_standard_ymm(&std_buf), "truncated xstate_size must be rejected");
        std_buf[FPX_SW_XSTATE_SIZE_OFF..FPX_SW_XSTATE_SIZE_OFF + 4]
            .copy_from_slice(&(XSTATE_YMMH_END as u32).to_le_bytes());
        std_buf[XSTATE_COMP_BV_OFF..XSTATE_COMP_BV_OFF + 8]
            .copy_from_slice(&(1u64 << 63).to_le_bytes());
        assert!(!xstate_has_standard_ymm(&std_buf));
    }
}
