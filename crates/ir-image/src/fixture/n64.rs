//! Synthetic big-endian VR4300/O32 image; no ROM, assembler, or linker required.
//!
//! `entry(a0: Record *, a1: selector)` calls `helper(&a0->half)` in its JAL slot,
//! sums three strided words, switches on the saved selector, then stores and
//! returns the result. Record fields are word/half/byte at +0/+4/+6, output
//! at +8, and three 8-byte records at +16 with a word member at offset 4.
//! The downward 40-byte stack frame has outgoing home at SP+0..16, a reused
//! word at SP+24 (selector, then helper result), and S0/RA at SP+32/+36.
//!
//! Image offsets: entry text [0x000, 0x0a4), helper text [0x100, 0x118),
//! jump table [0x200, 0x20c), with non-executable zero fill between them.
//! The table holds absolute 32-bit addresses; LW sign-extends their KSEG0
//! representations just as the loads that restore S0 and RA do.
use arch_common::registers::mips::MIPS;
use arch_common::{Lifted, Window};
use arch_mips::Vr4300;
use ir_core::provenance::Address;
pub const CODE: u64 = 0xffff_ffff_8000_1000;
pub const ENTRY: Address = Address {
    context: MIPS,
    pc: CODE,
};
pub const HELPER: Address = Address {
    context: MIPS,
    pc: CODE + 0x100,
};
pub const TABLE: u64 = CODE + 0x200;
pub const RAM: u64 = 0xffff_ffff_8000_4000;
pub const STOP: u64 = 0xffff_ffff_8000_f000;

// Machine words (guest offsets and delay slots called out in the listing).
const ENTRY_TEXT: [u32; 41] = [
    0x27bd_ffd8, // 00  addiu sp,sp,-40
    0xafbf_0024, // 04  sw    ra,36(sp)
    0xafb0_0020, // 08  sw    s0,32(sp)
    0x0080_8025, // 0c  or    s0,a0,zero
    0xafa5_0018, // 10  sw    a1,24(sp)
    0x0c00_0440, // 14  jal   helper
    0x6604_0004, // 18    daddiu a0,s0,4 (slot)
    0x8fad_0018, // 1c  lw    t5,24(sp)
    0xafa2_0018, // 20  sw    v0,24(sp)
    0x2408_0000, // 24  addiu t0,zero,0
    0x0000_1021, // 28  addu  v0,zero,zero
    0x2d09_0003, // 2c  sltiu t1,t0,3     (loop)
    0x1120_0006, // 30  beq   t1,zero,0x4c
    0x0008_50f8, // 34    dsll  t2,t0,3 (slot)
    0x020a_502d, // 38  daddu t2,s0,t2
    0x8d4b_0014, // 3c  lw    t3,20(t2)
    0x004b_1021, // 40  addu  v0,v0,t3
    0x1000_fff9, // 44  b     0x2c
    0x2508_0001, // 48    addiu t0,t0,1 (slot)
    0x8fac_0018, // 4c  lw    t4,24(sp)
    0x004c_1021, // 50  addu  v0,v0,t4
    0x2da9_0003, // 54  sltiu t1,t5,3     (switch)
    0x1120_000c, // 58  beq   t1,zero,0x8c
    0x000d_50b8, // 5c    dsll  t2,t5,2 (slot)
    0x3c09_8000, // 60  lui   t1,0x8000
    0x012a_502d, // 64  daddu t2,t1,t2
    0x8d59_1200, // 68  lw    t9,0x1200(t2)
    0x0320_0008, // 6c  jr    t9
    0x0000_0000, // 70    nop           (slot)
    0x1000_0006, // 74  b     0x90       (case 0)
    0x2442_000a, // 78    addiu v0,v0,10 (slot)
    0x1000_0004, // 7c  b     0x90       (case 1)
    0x2442_0014, // 80    addiu v0,v0,20 (slot)
    0x1000_0002, // 84  b     0x90       (case 2)
    0x0002_1023, // 88    subu  v0,zero,v0 (slot)
    0x2442_fff6, // 8c  addiu v0,v0,-10  (default)
    0xae02_0008, // 90  sw    v0,8(s0)    (epilogue)
    0x8fbf_0024, // 94  lw    ra,36(sp)
    0x8fb0_0020, // 98  lw    s0,32(sp)
    0x03e0_0008, // 9c  jr    ra
    0x27bd_0028, // a0    addiu sp,sp,40 (slot)
];

const HELPER_TEXT: [u32; 6] = [
    0x8c82_fffc, // 100  lw   v0,-4(a0)
    0x8488_0000, // 104  lh   t0,0(a0)
    0x8089_0002, // 108  lb   t1,2(a0)
    0x0048_1021, // 10c  addu v0,v0,t0
    0x03e0_0008, // 110  jr   ra
    0x0049_1021, // 114    addu v0,v0,t1 (slot)
];

const CASES: [u32; 3] = [
    (CODE + 0x74) as u32,
    (CODE + 0x7c) as u32,
    (CODE + 0x84) as u32,
];
const ENTRY_END: u64 = ENTRY.pc + 4 * ENTRY_TEXT.len() as u64;
const HELPER_END: u64 = HELPER.pc + 4 * HELPER_TEXT.len() as u64;
pub const TEXT: [std::ops::Range<u64>; 2] = [ENTRY.pc..ENTRY_END, HELPER.pc..HELPER_END];
const IMAGE_END: u64 = TABLE + 4 * CASES.len() as u64;

const _: () = {
    assert!(ENTRY_END <= HELPER.pc && HELPER_END <= TABLE && IMAGE_END <= RAM && RAM < STOP);
    assert!(RAM.is_multiple_of(8) && STOP.is_multiple_of(4));
};

/// The whole backing image is immutable; neither the object nor the stack is in it.
pub fn image() -> Vec<u8> {
    let mut bytes = vec![0; (IMAGE_END - CODE) as usize];
    for (start, words) in [
        (ENTRY.pc, ENTRY_TEXT.as_slice()),
        (HELPER.pc, HELPER_TEXT.as_slice()),
        (TABLE, CASES.as_slice()),
    ] {
        let offset = (start - CODE) as usize;
        for (i, word) in words.iter().enumerate() {
            bytes[offset + 4 * i..offset + 4 * (i + 1)].copy_from_slice(&word.to_be_bytes());
        }
    }
    bytes
}

/// Bound every fetch (including a delay slot) to its executable range.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Loads {
    Architectural,
    Aligned,
}
impl From<bool> for Loads {
    fn from(aligned: bool) -> Self {
        if aligned {
            Self::Aligned
        } else {
            Self::Architectural
        }
    }
}
pub fn decode(bytes: &[u8], addr: Address, ceiling: Option<u64>) -> Result<Option<Lifted>, String> {
    decode_with_contract(bytes, addr, ceiling, Loads::Architectural)
}

pub fn decode_with_contract(
    bytes: &[u8],
    addr: Address,
    ceiling: Option<u64>,
    loads: Loads,
) -> Result<Option<Lifted>, String> {
    if addr.context != MIPS || !addr.pc.is_multiple_of(4) {
        return Ok(None);
    }
    let Some(range) = TEXT.iter().find(|range| range.contains(&addr.pc)) else {
        return Ok(None);
    };
    let end = range.end.min(ceiling.unwrap_or(u64::MAX));
    if end.saturating_sub(addr.pc) < 4 {
        return Ok(None);
    }
    let start = (addr.pc - CODE) as usize;
    let end = ((addr.pc + 8).min(end) - CODE) as usize;
    let bytes = bytes
        .get(start..end)
        .ok_or_else(|| format!("truncated fixture instruction window at {:#x}", addr.pc))?;
    Vr4300
        .lift_with_load_contract(
            Window {
                address: addr,
                bytes,
            },
            loads == Loads::Aligned,
        )
        .map(Some)
}
