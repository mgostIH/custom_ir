//! Pure safe-Rust ARMv4T (ARM + Thumb) transfer classification.

use ir_protocol::TransferKind;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DecodedTransfer {
    pub kind: TransferKind,
    pub is_return: bool,
}

/// Evaluate whether an ARM 4-bit condition code holds against CPSR[31:28] (NZCV).
pub fn arm_cond_passes(cond: u32, cpsr: u32) -> bool {
    let n = (cpsr >> 31) & 1 != 0;
    let z = (cpsr >> 30) & 1 != 0;
    let c = (cpsr >> 29) & 1 != 0;
    let v = (cpsr >> 28) & 1 != 0;
    match cond & 0xf {
        0 => z,                     // EQ
        1 => !z,                    // NE
        2 => c,                     // CS / HS
        3 => !c,                    // CC / LO
        4 => n,                     // MI
        5 => !n,                    // PL
        6 => v,                     // VS
        7 => !v,                    // VC
        8 => c && !z,               // HI
        9 => !c || z,               // LS
        10 => n == v,               // GE
        11 => n != v,               // LT
        12 => !z && (n == v),       // GT
        13 => z || (n != v),        // LE
        14 => true,                 // AL
        _ => false,                 // NV
    }
}

/// Classify a Thumb (16-bit) instruction if it performs a control transfer
/// (`DirectCall` for a `BL` prefix paired with its suffix, or `IndirectJump`).
pub fn classify_thumb(opcode: u16, next_half: Option<u16>) -> Option<DecodedTransfer> {
    // BL prefix (1111 0xxx xxxx xxxx) followed by suffix (1111 1xxx xxxx xxxx)
    if (opcode & 0xf800) == 0xf000 && next_half.is_some_and(|s| (s & 0xf800) == 0xf800) {
        return Some(DecodedTransfer {
            kind: TransferKind::DirectCall,
            is_return: false,
        });
    }
    // BX Rm: 0100 0111 0 Rm 000
    if opcode & 0xff87 == 0x4700 {
        let rm = (opcode >> 3) & 0xf;
        let is_return = rm == 14;
        return Some(DecodedTransfer {
            kind: TransferKind::IndirectJump,
            is_return,
        });
    }
    // High-register MOV PC, Rm / ADD PC, Rm (Rd == 15)
    // ADD Rd, Rm: 0100 0100 H1 H2 Rm Rd
    // MOV Rd, Rm: 0100 0110 H1 H2 Rm Rd
    if matches!(opcode & 0xfd87, 0x4487 | 0x4687) {
        let rm = ((opcode >> 3) & 0x7) | (((opcode >> 6) & 1) << 3);
        let is_return = (opcode & 0xfe00) == 0x4600 && rm == 14;
        return Some(DecodedTransfer {
            kind: TransferKind::IndirectJump,
            is_return,
        });
    }
    // POP {..., PC}: 1011 1101 reglist
    if opcode & 0xff00 == 0xbd00 {
        return Some(DecodedTransfer {
            kind: TransferKind::IndirectJump,
            is_return: true,
        });
    }
    None
}

/// Classify an ARM (32-bit) instruction if it performs an indirect control transfer
/// whose condition passes under `cpsr`.
pub fn classify_arm(opcode: u32, cpsr: u32) -> Option<DecodedTransfer> {
    let cond = opcode >> 28;
    if !arm_cond_passes(cond, cpsr) {
        return None;
    }
    // BX Rm: xxxx 0001 0010 1111 1111 1111 0001 Rm
    if opcode & 0x0fff_fff0 == 0x012f_ff10 {
        let rm = opcode & 0xf;
        return Some(DecodedTransfer {
            kind: TransferKind::IndirectJump,
            is_return: rm == 14,
        });
    }
    // Data processing with Rd == PC (15) and non-test opcode (bits 24:21 != 1000..1011)
    if (opcode >> 26) & 0b11 == 0b00 {
        let dp_op = (opcode >> 21) & 0xf;
        let rd = (opcode >> 12) & 0xf;
        let is_test = matches!(dp_op, 0x8..=0xb);
        if rd == 15 && !is_test {
            let is_imm = (opcode >> 25) & 1 != 0;
            // Exclude plain MOV PC, #imm (not indirect); everything register-driven is indirect.
            let is_mov_imm = is_imm && matches!(dp_op, 0xd | 0xf);
            if !is_mov_imm {
                let rm = opcode & 0xf;
                let is_return = !is_imm && dp_op == 0xd && rm == 14 && ((opcode >> 4) & 0xff) == 0;
                return Some(DecodedTransfer {
                    kind: TransferKind::IndirectJump,
                    is_return,
                });
            }
        }
    }
    // BL imm24: xxxx 1011 xxxx xxxx xxxx xxxx xxxx xxxx
    if (opcode >> 24) & 0xf == 0xb {
        return Some(DecodedTransfer {
            kind: TransferKind::DirectCall,
            is_return: false,
        });
    }
    // Single-data transfer LDR PC, [...] (bit 20 = Load, Rd = 15)
    if (opcode >> 26) & 0b11 == 0b01 {
        let load = (opcode >> 20) & 1 != 0;
        let rd = (opcode >> 12) & 0xf;
        if load && rd == 15 {
            let rn = (opcode >> 16) & 0xf;
            let pre_indexed = (opcode >> 24) & 1 != 0;
            let up = (opcode >> 23) & 1 != 0;
            let writeback = (opcode >> 21) & 1 != 0;
            let is_imm = (opcode >> 25) & 1 == 0;
            // Only post-indexed increment from SP (`ldr pc, [sp], #imm`) is a pop-return;
            // `[sp, #imm]` without pop is a stack-held indirect jump.
            let is_return = rn == 13 && is_imm && !pre_indexed && up && !writeback;
            return Some(DecodedTransfer {
                kind: TransferKind::IndirectJump,
                is_return,
            });
        }
    }
    // LDM {..., PC}: xxxx 100P USWL Rn reglist (bit 20 = L, bit 15 = PC)
    if (opcode >> 25) & 0b111 == 0b100 && (opcode >> 20) & 1 != 0 && (opcode >> 15) & 1 != 0 {
        let rn = (opcode >> 16) & 0xf;
        let pre_indexed = (opcode >> 24) & 1 != 0;
        let up = (opcode >> 23) & 1 != 0;
        let writeback = (opcode >> 21) & 1 != 0;
        // Only `ldmia sp!, {..., pc}` (`pop {..., pc}`) is a return.
        let is_return = rn == 13 && !pre_indexed && up && writeback;
        return Some(DecodedTransfer {
            kind: TransferKind::IndirectJump,
            is_return,
        });
    }
    None
}

pub fn classify_instruction(thumb: bool, opcode: u32, next_half: Option<u16>, cpsr: u32) -> Option<DecodedTransfer> {
    if thumb {
        classify_thumb(opcode as u16, next_half)
    } else {
        classify_arm(opcode, cpsr)
    }
}

#[cfg(test)]
mod tests {
    use super::{classify_arm, classify_thumb};
    use ir_protocol::TransferKind;

    #[test]
    fn classifies_thumb_indirect_transfers() {
        assert_eq!(classify_thumb(0x4708, None).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, false))); // bx r1
        assert_eq!(classify_thumb(0x4770, None).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, true))); // bx lr
        assert_eq!(classify_thumb(0x46f7, None).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, true))); // mov pc, lr
        assert_eq!(classify_thumb(0x468f, None).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, false))); // mov pc, r1
        assert_eq!(classify_thumb(0xbd10, None).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, true))); // pop {r4, pc}
        assert_eq!(classify_thumb(0xf000, Some(0xf800)).map(|t| (t.kind, t.is_return)), Some((TransferKind::DirectCall, false))); // bl
        assert_eq!(classify_thumb(0x46c0, None), None); // nop
    }

    #[test]
    fn classifies_arm_indirect_transfers_and_conditions() {
        assert_eq!(classify_arm(0xe12fff11, 0).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, false))); // bx r1
        assert_eq!(classify_arm(0xe12fff1e, 0).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, true))); // bx lr
        assert_eq!(classify_arm(0x012fff1e, 0), None); // bxeq lr when Z=0
        assert_eq!(classify_arm(0x012fff1e, 1 << 30).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, true))); // bxeq lr when Z=1
        assert_eq!(classify_arm(0xeb000010, 0).map(|t| (t.kind, t.is_return)), Some((TransferKind::DirectCall, false))); // bl
        assert_eq!(classify_arm(0xe8bd8010, 0).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, true))); // pop {r4, pc}
        assert_eq!(classify_arm(0xe99d8010, 0).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, false))); // ldmib sp, {r4, pc} (not return)
        assert_eq!(classify_arm(0xe49df004, 0).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, true))); // ldr pc, [sp], #4
        assert_eq!(classify_arm(0xe59df004, 0).map(|t| (t.kind, t.is_return)), Some((TransferKind::IndirectJump, false))); // ldr pc, [sp, #4] (not return)
        assert_eq!(classify_arm(0xe1a00000, 0), None); // nop
    }
}
