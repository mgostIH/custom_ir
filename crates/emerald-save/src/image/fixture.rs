//! Hand-assembled ARMv4T Thumb for the same sector layout, with no external assets.
use super::{Image, LITERAL_VALUES, ROM, bne, ldr_literal, thumb_bl};

pub(super) fn build() -> Result<Image, String> {
    let symbol = ROM + 0x100;
    let validator = symbol + 0x26;
    let call = validator + 0x1c;
    let resume = call + 4;
    let stop = validator + 0x3a;
    let checksum = ROM + 0x200;
    let gptr = 0x0300_0010;
    let literals = [0x80, 0x84, 0x88, 0x8c, 0x90, 0x94].map(|off| symbol + off);
    let [cell, sig_off, sig, id, check, counter] = literals;
    let [bl_hi, bl_lo] = thumb_bl(call, checksum)?;
    let predicate = [
        0x683a,                                     // ldr r2, [r7]
        ldr_literal(validator + 0x02, 3, sig_off)?, // ldr r3, =4088
        0x18d0,                                     // adds r0, r2, r3
        0x6801,                                     // ldr r1, [r0]
        ldr_literal(validator + 0x08, 0, sig)?,     // ldr r0, =0x08012025
        0x4281,                                     // cmp r1, r0
        bne(validator + 0x0c, stop)?,               // bne stop (signature rejection)
        0x2501,                                     // movs r5, #1
        ldr_literal(validator + 0x10, 3, id)?,      // ldr r3, =4084
        0x5ad0,                                     // ldrh r0, [r2, r3]
        0x00c0,                                     // lsls r0, r0, #3
        0x4450,                                     // add r0, r10
        0x8881,                                     // ldrh r1, [r0, #4]
        0x1c10,                                     // adds r0, r2, #0
        bl_hi,
        bl_lo,                                      // bl checksum
        0x6839,                                     // ldr r1, [r7]
        ldr_literal(validator + 0x22, 3, check)?,   // ldr r3, =4086
        0x5aca,                                     // ldrh r2, [r1, r3]
        0x4290,                                     // cmp r0, r2
        bne(validator + 0x28, stop)?,               // bne stop (checksum rejection)
        ldr_literal(validator + 0x2a, 2, counter)?, // ldr r2, =4092
        0x5888,                                     // ldr r0, [r1, r2]
        0x4680,                                     // mov r8, r0
        0x3b02,                                     // subs r3, #2 (id offset)
        0x5ac9,                                     // ldrh r1, [r1, r3]
        0x1c28,                                     // adds r0, r5, #0
        0x4088,                                     // lsls r0, r1
        0x4306,                                     // orrs r6, r0
    ];
    let calc = [
        0xb510, // push {r4, lr}
        0x1c04, // adds r4, r0, #0
        0x0409, // lsls r1, r1, #16
        0x0c89, // lsrs r1, r1, #18 (zero-extend size, divide by four)
        0x2200, // movs r2, #0
        0x2900, // cmp r1, #0
        0xd003, // beq fold
        0xcc01, // loop: ldmia r4!, {r0}
        0x1812, // adds r2, r2, r0
        0x3901, // subs r1, #1
        0xd1fb, // bne loop
        0x0c10, // fold: lsrs r0, r2, #16
        0x1880, // adds r0, r0, r2
        0x0400, // lsls r0, r0, #16
        0x0c00, // lsrs r0, r0, #16
        0xbc10, // pop {r4}
        0xbc02, // pop {r1}
        0x4708, // bx r1
    ];
    let checksum_end = checksum + (2 * calc.len()) as u64;
    let mut rom = vec![0; (checksum_end - ROM) as usize];
    let setup = symbol + 0x1a;
    write_code(&mut rom, setup, &[ldr_literal(setup, 7, cell)?]);
    write_code(&mut rom, validator, &predicate);
    write_code(&mut rom, stop, &[0x46c0]); // nop; not part of the checked predicate
    write_code(&mut rom, checksum, &calc);
    for (addr, value) in literals
        .into_iter()
        .zip(std::iter::once(gptr as u32).chain(LITERAL_VALUES))
    {
        let i = (addr - ROM) as usize;
        rom[i..i + 4].copy_from_slice(&value.to_le_bytes());
    }
    Ok(Image {
        rom,
        checksum,
        checksum_end,
        validator_symbol: symbol,
        validator,
        resume,
        stop,
        gptr,
        literals,
        call,
    })
}

fn write_code(rom: &mut [u8], addr: u64, words: &[u16]) {
    let start = (addr - ROM) as usize;
    for (bytes, word) in rom[start..start + 2 * words.len()]
        .as_chunks_mut::<2>()
        .0
        .iter_mut()
        .zip(words)
    {
        bytes.copy_from_slice(&word.to_le_bytes());
    }
}
