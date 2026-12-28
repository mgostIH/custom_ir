use crate::build::{Builder, Val, lit};
use ir_core::ast::*;

pub(crate) fn effective_address(b: &mut Builder, w: u32) -> Val {
    let base = b.gpr(w >> 21 & 31);
    let offset = w as i16 as i64;
    if offset == 0 {
        base
    } else {
        b.bin(Binary::Add, base, lit(Width::B64, offset as u64))
    }
}

/// Check the natural alignment before issuing an integer or coprocessor memory request.
pub(crate) fn aligned_access(b: &mut Builder, addr: Val, width: Width, store: bool) -> Access {
    let align = width.bits() / 8;
    if align > 1 && (store || b.loads == arch_common::Loads::Architectural) {
        let low = b.bin(Binary::And, addr, lit(Width::B64, u64::from(align - 1)));
        let misaligned = b.bin(Binary::Ne, low, lit(Width::B64, 0));
        b.trap_if(misaligned, TrapReason::Arch(if store { 5 } else { 4 }));
    }
    Access {
        width,
        endian: Endian::Big,
        align,
    }
}

pub(crate) fn lower(b: &mut Builder, w: u32) -> bool {
    enum Kind {
        Load(Width, bool),
        Store(Width),
        Merge { left: bool, store: bool },
    }
    use Kind::*;

    let kind = match w >> 26 {
        0x20 => Load(Width::B8, true),
        0x21 => Load(Width::B16, true),
        0x23 => Load(Width::B32, true),
        0x24 => Load(Width::B8, false),
        0x25 => Load(Width::B16, false),
        0x27 => Load(Width::B32, false),
        0x37 => Load(Width::B64, false),
        0x28 => Store(Width::B8),
        0x29 => Store(Width::B16),
        0x2b => Store(Width::B32),
        0x3f => Store(Width::B64),
        0x22 => Merge {
            left: true,
            store: false,
        },
        0x26 => Merge {
            left: false,
            store: false,
        },
        0x2a => Merge {
            left: true,
            store: true,
        },
        0x2e => Merge {
            left: false,
            store: true,
        },
        _ => return false,
    };
    let addr = effective_address(b, w);
    let rt = w >> 16 & 31;
    match kind {
        Load(width, signed) => {
            let access = aligned_access(b, addr, width, false);
            let value = b.emit(Op::ReadMem(access), width, &[addr]);
            if rt != 0 {
                let value = b.cast(value, Width::B64, signed);
                b.set_gpr(rt, value);
            }
        }
        Store(width) => {
            let access = aligned_access(b, addr, width, true);
            let value = b.gpr(rt);
            let value = b.cast(value, width, false);
            b.effect(Op::WriteMem(access), &[addr, value]);
        }
        Merge { left, store } => merge(b, addr, rt, left, store),
    }
    true
}

fn merge(b: &mut Builder, addr: Val, rt: u32, left: bool, store: bool) {
    let source = store.then(|| b.gpr(rt));
    let high = b.extract(addr, 1, Width::B1);
    let low = b.extract(addr, 0, Width::B1);
    let (upper, lower) = b.split(high);
    b.at(lower);
    let (lane1, lane0) = b.split(low);
    b.at(upper);
    let (lane3, lane2) = b.split(low);
    let join = b.block();

    for (lane, block) in [lane0, lane1, lane2, lane3].into_iter().enumerate() {
        b.at(block);
        // Left touches EA through the end of the word; right touches its start through EA.
        // One request describes the active lanes, not a full word or a sequence of bus cycles.
        let count = if left { 4 - lane } else { lane + 1 };
        let width = Width::new(8 * count as u16).expect("nonempty lane access");
        let addr = if !left && lane != 0 {
            b.bin(Binary::Sub, addr, lit(Width::B64, lane as u64))
        } else {
            addr
        };
        let access = Access {
            width,
            endian: Endian::Big,
            align: if count == 3 { 1 } else { count as u16 },
        };
        if let Some(source) = source {
            let bit = if left { 32 - width.bits() } else { 0 };
            let value = b.extract(source, bit, width);
            b.effect(Op::WriteMem(access), &[addr, value]);
        } else {
            let old = (count < 4 && rt != 0).then(|| b.gpr(rt));
            let value = b.emit(Op::ReadMem(access), width, &[addr]);
            if rt != 0 {
                let value = match old {
                    None => b.cast(value, Width::B64, true),
                    Some(old) if left => {
                        let keep = Width::new(32 - width.bits()).expect("partial word");
                        let low = b.cast(old, keep, false);
                        let word = b.emit(Op::Concat, Width::B32, &[value, low]);
                        b.cast(word, Width::B64, true)
                    }
                    Some(old) => {
                        // VR4300 LWR preserves the upper half unless it loads bit 31.
                        let keep = Width::new(64 - width.bits()).expect("partial word");
                        let high = b.extract(old, width.bits(), keep);
                        b.emit(Op::Concat, Width::B64, &[high, value])
                    }
                };
                b.set_gpr(rt, value);
            }
        }
        b.jump(join);
    }
    b.at(join);
}
