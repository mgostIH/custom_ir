pub const HEADER_PC: u32 = 0x8000_4200;
pub const ENTRY: u64 = 0xffff_ffff_8000_4200;
pub const BOOT: usize = 0x1000;
pub const JAL: u32 = 0x0c00_1084; // jal 0x80004210
pub const ADDIU: u32 = 0x2402_1234; // addiu $v0, $zero, 0x1234
pub fn word(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_be_bytes());
}

pub fn rom(entry: u32, length: usize) -> Vec<u8> {
    let mut bytes = vec![0; length];
    word(&mut bytes, 0, 0x8037_1240);
    word(&mut bytes, 8, entry);
    word(&mut bytes, 0x10, 0x8765_abcd);
    word(&mut bytes, 0x14, 0xfedc_1234);
    bytes[0x20..0x34].copy_from_slice(b"SYNTHETIC ROM    \0 \0");
    bytes[0x3b..0x3f].copy_from_slice(b"NXYP");
    bytes
}
