//! Portable L1 IR gates shared by the concolic engine and SDK replay tests.
use ir_core::{ast::Function, text::parse};

pub const CRC_INPUT: u32 = u32::from_le_bytes(*b"1234");
pub const MBA_INPUT: u32 = 0xc0ff_ee21;

/// Reflected IEEE CRC-32 of four little-endian bytes. The standard check value for
/// `1234` is 0x9be3e0a3; only the final comparison depends on the symbolic input.
pub fn crc32() -> Result<Function, String> {
    parse(
        "fn @crc32(%x: bv32) -> bv32 {
        entry:
            %start: bv32 = xor %x, 0xffffffff:bv32
            jump step(0:bv8, %start)
        step(%i: bv8, %crc: bv32):
            %low: bv1 = trunc[bv1] %crc
            %mask: bv32 = sext[bv32] %low
            %poly: bv32 = and %mask, 0xedb88320:bv32
            %shift: bv32 = lshr %crc, 1:bv32
            %next: bv32 = xor %shift, %poly
            %count: bv8 = add %i, 1:bv8
            %done: bv1 = eq %count, 32:bv8
            br_if %done, check(%next), step(%count, %next)
        check(%raw: bv32):
            %out: bv32 = xor %raw, 0xffffffff:bv32
            %ok: bv1 = eq %out, 0x9be3e0a3:bv32
            br_if %ok, hit, miss
        hit:
            trap_exit[7]
        miss:
            ret %out
        }",
    )
}

/// (x XOR k) + 2(x AND k) = x + k. The odd multiplier makes the preimage unique.
pub fn linear_mba() -> Result<Function, String> {
    let target = MBA_INPUT.wrapping_add(0x5a5a_a5a5).wrapping_mul(13);
    parse(&format!(
        "fn @linear_mba(%x: bv32) -> bv32 {{
        entry:
            %bits: bv32 = xor %x, 0x5a5aa5a5:bv32
            %both: bv32 = and %x, 0x5a5aa5a5:bv32
            %carry: bv32 = shl %both, 1:bv32
            %sum: bv32 = add %bits, %carry
            %out: bv32 = mul %sum, 13:bv32
            %ok: bv1 = eq %out, {target}:bv32
            br_if %ok, hit, miss
        hit:
            trap_exit[7]
        miss:
            ret %out
        }}"
    ))
}
