use crate::{
    FCSR, FPR0,
    build::{Builder, Val, lit},
    memory::{aligned_access, effective_address},
};
use ir_core::ast::*;

mod math;

// NEC U10504EJ7V0UM00 Fig. 7-4 specifies Imp=0x0b and leaves Rev chip-specific.
// Retail N64 hardware reports Imp=0x0a, Rev=0.0:
// https://github.com/lemmy-64/n64-systemtest/blob/196f5421173220eb2f63a7a99c64795dc0ea0698/src/tests/cop1/mod.rs#L60-L80
const FIR: u64 = 0x0a00;
// Fig. 7-2: FS, condition, Cause, Enables, Flags, and RM; all other bits read zero.
const FCSR_MASK: u64 = 0x0183_ffff;
const CAUSES: u64 = 0x0003_f000;
const UNIMPLEMENTED_CAUSE: u64 = 1 << 17;
const FPE: TrapReason = TrapReason::Arch(15);

/// FR=0 exposes 16 pairs backed by even physical cells: f2n is the low word
/// and f2n+1 is the high word of cell 2n. A doubleword names the pair by its
/// even register. FR=1 exposes all 32 cells independently, with word reads
/// from the low half (manual Fig. 7-1 and Chapter 17).
pub(crate) fn valid_fpr(b: &Builder, r: u32, width: Width) -> bool {
    width == Width::B32 || r & 1 == 0 || b.fr1()
}

fn fpr_cell(b: &Builder, r: u32) -> RegId {
    let index = if b.fr1() { r } else { r & !1 };
    RegId(FPR0.0 + index as u16)
}

pub(crate) fn read_fpr(b: &mut Builder, r: u32, width: Width) -> Val {
    debug_assert!(valid_fpr(b, r, width));
    let raw = b.reg(fpr_cell(b, r), Width::B64);
    if width == Width::B64 {
        raw
    } else {
        let lo = if !b.fr1() && r & 1 != 0 { 32 } else { 0 };
        b.extract(raw, lo, Width::B32)
    }
}

/// Write a whole cell or merge a single transfer word. FR=1 MTC1/LWC1
/// preserve the upper half on retail hardware, though the manual leaves it
/// undefined. Computational writes needing a different upper half pass B64.
/// https://github.com/lemmy-64/n64-systemtest/blob/196f5421173220eb2f63a7a99c64795dc0ea0698/src/tests/cop1/full_vs_half_mode.rs#L236-L326
pub(crate) fn write_fpr(b: &mut Builder, r: u32, value: Val) {
    debug_assert!(valid_fpr(b, r, value.width()));
    let id = fpr_cell(b, r);
    let raw = if value.width() == Width::B64 {
        value
    } else {
        let old = b.reg(id, Width::B64);
        let (hi, lo) = if !b.fr1() && r & 1 != 0 {
            (value, b.extract(old, 0, Width::B32))
        } else {
            (b.extract(old, 32, Width::B32), value)
        };
        b.emit(Op::Concat, Width::B64, &[hi, lo])
    };
    b.set_reg(id, raw);
}

pub(crate) fn read_fcsr(b: &mut Builder) -> Val {
    let raw = b.reg(FCSR, Width::B32);
    b.bin(Binary::And, raw, lit(Width::B32, FCSR_MASK))
}

fn trap_pending(b: &mut Builder, fcsr: Val) {
    // Align Enables (11:7) with Causes (16:12); E (17) has no enable bit.
    let enables = b.bin(Binary::Shl, fcsr, lit(Width::B32, 5));
    let enables = b.bin(Binary::Or, enables, lit(Width::B32, UNIMPLEMENTED_CAUSE));
    let enabled = b.bin(Binary::And, fcsr, enables);
    let pending = b.bin(Binary::And, enabled, lit(Width::B32, CAUSES));
    let pending = b.bin(Binary::Ne, pending, lit(Width::B32, 0));
    b.trap_if(pending, FPE);
}

fn raise_unimplemented(b: &mut Builder) {
    let old = b.reg(FCSR, Width::B32);
    let preserved = b.bin(Binary::And, old, lit(Width::B32, FCSR_MASK & !CAUSES));
    let next = b.bin(Binary::Or, preserved, lit(Width::B32, UNIMPLEMENTED_CAUSE));
    b.set_reg(FCSR, next);
    b.trap(FPE);
}

pub(crate) fn lower(b: &mut Builder, w: u32) -> bool {
    let op = w >> 26;
    let rt = w >> 16 & 31;
    let (width, store) = match op {
        0x11 => return lower_cop1(b, w, rt),
        0x31 => (Width::B32, false), // LWC1
        0x35 => (Width::B64, false), // LDC1
        0x39 => (Width::B32, true),  // SWC1
        0x3d => (Width::B64, true),  // SDC1
        _ => return false,
    };
    if !valid_fpr(b, rt, width) {
        return false;
    }
    let addr = effective_address(b, w);
    let access = aligned_access(b, addr, width, store);
    if store {
        let value = read_fpr(b, rt, width);
        b.effect(Op::WriteMem(access), &[addr, value]);
    } else {
        let value = b.emit(Op::ReadMem(access), width, &[addr]);
        write_fpr(b, rt, value);
    }
    true
}

fn lower_cop1(b: &mut Builder, w: u32, rt: u32) -> bool {
    let sub = w >> 21 & 31;
    let fs = w >> 11 & 31;
    match sub {
        0..=7 if w & 0x7ff != 0 => return false,
        0 | 1 | 4 | 5 => {
            let width = if sub & 1 == 0 { Width::B32 } else { Width::B64 };
            if !valid_fpr(b, fs, width) {
                return false;
            }
            if sub & 4 != 0 {
                // MTC1 / DMTC1
                let value = b.gpr(rt);
                let value = b.cast(value, width, false);
                write_fpr(b, fs, value);
            } else if rt != 0 {
                // MFC1 / DMFC1
                let value = read_fpr(b, fs, width);
                let value = b.cast(value, Width::B64, true);
                b.set_gpr(rt, value);
            }
        }
        2 if matches!(fs, 0 | 31) => {
            // CFC1
            if rt != 0 {
                let value = if fs == 0 {
                    lit(Width::B64, FIR)
                } else {
                    let fcsr = read_fcsr(b);
                    b.cast(fcsr, Width::B64, true)
                };
                b.set_gpr(rt, value);
            }
        }
        3 | 7 => raise_unimplemented(b), // DCFC1 / DCTC1
        6 if fs == 0 => {}               // CTC1 to read-only FIR
        6 if fs == 31 => {
            // CTC1 commits the masked value before a pending-cause exception.
            if rt == 0 {
                b.set_reg(FCSR, lit(Width::B32, 0));
            } else {
                let value = b.gpr(rt);
                let value = b.cast(value, Width::B32, false);
                let fcsr = b.bin(Binary::And, value, lit(Width::B32, FCSR_MASK));
                b.set_reg(FCSR, fcsr);
                trap_pending(b, fcsr);
            }
        }
        16..=31 => {
            if !math::lower(b, w) {
                raise_unimplemented(b);
            }
        }
        _ => return false,
    }
    true
}
