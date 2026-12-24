//! Architectural numbering, independent of transport register order.
use crate::RegDesc;
use ir_core::ast::{ContextId, RegId, Width};

pub struct RegisterBank {
    pub pc: RegId,
    gprs: u16,
    end: u16,
    lookup: fn(RegId) -> Option<RegDesc>,
}

impl RegisterBank {
    /// Lifted IR can refer to physical cells, not aggregate views such as RFLAGS.
    pub fn register(&self, id: RegId) -> Option<RegDesc> {
        if id.0 >= self.end { return None; }
        (self.lookup)(id)
    }
    pub fn name(&self, id: RegId) -> Option<&'static str> { Some((self.lookup)(id)?.name) }
    pub fn width(&self, id: RegId) -> Option<Width> { Some((self.lookup)(id)?.width) }
    pub fn is_gpr(&self, id: RegId) -> bool { id.0 < self.gprs }

    /// Physical cells only; aggregate views such as RFLAGS alias those cells.
    pub fn physical(&self) -> impl Iterator<Item = (RegId, Width)> + '_ {
        (0..self.end).map(RegId).filter_map(|id| Some((id, self.width(id)?)))
    }
}

pub mod x86 {
    use super::*;

    /// Contexts are local to the selected architecture and address space.
    pub const LONG: ContextId = ContextId(0);
    pub const RIP: RegId = RegId(16);
    pub const CF: RegId = RegId(17);
    pub const PF: RegId = RegId(18);
    pub const AF: RegId = RegId(19);
    pub const ZF: RegId = RegId(20);
    pub const SF: RegId = RegId(21);
    pub const OF: RegId = RegId(22);
    pub const MXCSR: RegId = RegId(23);
    /// RFLAGS direction flag, used by string instructions.
    pub const DF: RegId = RegId(24);
    /// Linear-address base of the FS segment.
    pub const FS_BASE: RegId = RegId(25);
    /// Linear-address base of the GS segment.
    pub const GS_BASE: RegId = RegId(26);
    pub const RSP: RegId = RegId(4);
    pub const fn canonical(address: u64) -> bool {
        ((address << 16) as i64 >> 16) as u64 == address
    }
    /// Aggregate status word, distinct from the individual flags in lifted IR.
    pub const RFLAGS: RegId = RegId(u16::MAX);
    pub const FLAGS: [(RegId, u32); 7] = [(CF, 0), (PF, 2), (AF, 4), (ZF, 6), (SF, 7), (DF, 10), (OF, 11)];
    /// Split upper 128-bit companion cells for `xmm0..xmm15` (`ymm0h..ymm15h`).
    /// Logical `YMMn` is `concat(ymmNh, xmmN)`; Win64 preserves only low `xmm6..15`.
    pub const YMMH_BASE: RegId = RegId(48);

    pub const fn ymm_high(xmm: RegId) -> Option<RegId> {
        if xmm.0 >= 32 && xmm.0 < 48 {
            Some(RegId(xmm.0 + 16))
        } else {
            None
        }
    }

    pub const fn is_ymm_high(reg: RegId) -> bool {
        reg.0 >= 48 && reg.0 < 64
    }

    pub static BANK: RegisterBank = RegisterBank { pc: RIP, gprs: 16, end: 64, lookup };

    fn lookup(id: RegId) -> Option<RegDesc> {
        const NAMES: [&str; 24] = [
            "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11",
            "r12", "r13", "r14", "r15", "rip", "cf", "pf", "af", "zf", "sf", "of", "mxcsr",
        ];
        const XMM: [&str; 16] = [
            "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9",
            "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
        ];
        const YMMH: [&str; 16] = [
            "ymm0h", "ymm1h", "ymm2h", "ymm3h", "ymm4h", "ymm5h", "ymm6h", "ymm7h", "ymm8h",
            "ymm9h", "ymm10h", "ymm11h", "ymm12h", "ymm13h", "ymm14h", "ymm15h",
        ];
        let (width, name) = match id.0 {
            0..=16 => (Width::B64, NAMES[id.0 as usize]),
            17..=22 => (Width::B1, NAMES[id.0 as usize]),
            23 => (Width::B32, "mxcsr"),
            24 => (Width::B1, "df"),
            25 => (Width::B64, "fs_base"),
            26 => (Width::B64, "gs_base"),
            u16::MAX => (Width::B64, "rflags"),
            32..=47 => (Width::new(128)?, XMM[id.0 as usize - 32]),
            48..=63 => (Width::new(128)?, YMMH[id.0 as usize - 48]),
            _ => return None,
        };
        Some(RegDesc { id, width, name })
    }
}

pub mod gba {
    use super::*;

    pub const ARM: ContextId = ContextId(0);
    pub const THUMB: ContextId = ContextId(1);
    pub const SP: RegId = RegId(13);
    pub const LR: RegId = RegId(14);
    pub const PC: RegId = RegId(15);
    pub const N: RegId = RegId(16);
    pub const Z: RegId = RegId(17);
    pub const C: RegId = RegId(18);
    pub const V: RegId = RegId(19);
    pub const T: RegId = RegId(20);

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum ReturnEncoding {
        Conventional,
        /// A low-register BX could instead be a trampoline. Its encoding alone
        /// is never enough to close control.
        RequiresLinkAndSpProof,
    }

    pub fn return_encoding(source: &ir_core::provenance::SourceInst) -> Option<ReturnEncoding> {
        use ReturnEncoding::*;
        match (source.address.context, &*source.bytes) {
            (THUMB, [lo, hi]) => match u16::from_le_bytes([*lo, *hi]) {
                0x4770 | 0x46f7 | 0xbd00..=0xbdff => Some(Conventional),
                half if half & 0xffc7 == 0x4700 => Some(RequiresLinkAndSpProof),
                _ => None,
            },
            (ARM, [a, b, c, d]) => {
                let raw = u32::from_le_bytes([*a, *b, *c, *d]);
                (raw >> 28 != 15 && (matches!(raw & 0x0fff_ffff, 0x012f_ff1e | 0x01a0_f00e | 0x049d_f004)
                    || raw & 0x0fff_8000 == 0x08bd_8000)).then_some(Conventional)
            }
            _ => None,
        }
    }

    pub static BANK: RegisterBank = RegisterBank { pc: PC, gprs: 16, end: 21, lookup };

    fn lookup(id: RegId) -> Option<RegDesc> {
        const NAMES: [&str; 21] = [
            "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r7", "r8", "r9", "r10", "r11", "r12", "sp",
            "lr", "pc", "n", "z", "c", "v", "t",
        ];
        Some(RegDesc {
            id,
            width: if id.0 < 16 { Width::B32 } else { Width::B1 },
            name: NAMES.get(usize::from(id.0))?,
        })
    }
}

pub mod mips {
    use super::*;

    pub const MIPS: ContextId = ContextId(0);
    pub const MIPS_FR1: ContextId = ContextId(1);
    pub const HI: RegId = RegId(32);
    pub const LO: RegId = RegId(33);
    pub const PC: RegId = RegId(34);
    pub const FPR0: RegId = RegId(35);
    pub const FCSR: RegId = RegId(67);

    const NAMES: [&str; 68] = [
        "$zero", "$at", "$v0", "$v1", "$a0", "$a1", "$a2", "$a3", "$t0", "$t1", "$t2", "$t3", "$t4",
        "$t5", "$t6", "$t7", "$s0", "$s1", "$s2", "$s3", "$s4", "$s5", "$s6", "$s7", "$t8", "$t9",
        "$k0", "$k1", "$gp", "$sp", "$fp", "$ra", "$hi", "$lo", "$pc", "$f0", "$f1", "$f2", "$f3",
        "$f4", "$f5", "$f6", "$f7", "$f8", "$f9", "$f10", "$f11", "$f12", "$f13", "$f14", "$f15",
        "$f16", "$f17", "$f18", "$f19", "$f20", "$f21", "$f22", "$f23", "$f24", "$f25", "$f26", "$f27",
        "$f28", "$f29", "$f30", "$f31", "$fcsr",
    ];

    pub static BANK: RegisterBank = RegisterBank { pc: PC, gprs: 32, end: 68, lookup };

    fn lookup(id: RegId) -> Option<RegDesc> {
        Some(RegDesc {
            id,
            name: NAMES.get(usize::from(id.0))?,
            width: if id == FCSR { Width::B32 } else { Width::B64 },
        })
    }
}
