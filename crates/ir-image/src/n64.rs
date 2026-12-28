use arch_common::{ByteSpan, FileOffset, ImagePlacement, Lifted, Loads, RuntimeVa, StaticVa, TargetProfile, Window, static_to_file};
use arch_common::registers::mips::MIPS;
use arch_mips::Vr4300;
use ir_core::provenance::Address;
use std::{fmt, ops::Range, path::Path};

const HEADER_LEN: usize = 0x40;
pub const BOOT_START: usize = 0x1000;
const BOOT_LIMIT: usize = BOOT_START + 0x10_0000;
pub const MAX_ROM_BYTES: usize = 64 * 1024 * 1024;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ByteOrder {
    Z64,
    V64,
    N64,
}

impl ByteOrder {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Z64 => "z64",
            Self::V64 => "v64",
            Self::N64 => "n64",
        }
    }
}

impl fmt::Display for ByteOrder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CicChip {
    Cic6101,
    Cic6102,
    Cic6103,
    Cic6105,
    Cic6106,
    Unknown(u32),
}

impl CicChip {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Cic6101 => "CIC-6101",
            Self::Cic6102 => "CIC-6102",
            Self::Cic6103 => "CIC-6103",
            Self::Cic6105 => "CIC-6105",
            Self::Cic6106 => "CIC-6106",
            Self::Unknown(_) => "unknown/homebrew",
        }
    }

    /// Boot-entry subtraction offset applied by N64 IPL3 (`CIC-6103`: `-0x100000`,
    /// `CIC-6106`: `-0x200000`; `6101`/`6102`/`6105`/unknown: `0`).
    pub const fn entry_subtract_offset(self) -> u32 {
        match self {
            Self::Cic6103 => 0x0010_0000,
            Self::Cic6106 => 0x0020_0000,
            Self::Cic6101 | Self::Cic6102 | Self::Cic6105 | Self::Unknown(_) => 0,
        }
    }

    pub fn from_ipl3(ipl3: &[u8]) -> Self {
        let crc = crc32_ieee(ipl3);
        match crc {
            0x6170_A4A1 => Self::Cic6101,
            0x90BB_6CB5 => Self::Cic6102,
            0x0B05_0EE0 => Self::Cic6103,
            0x98BC_2C86 => Self::Cic6105,
            0xACC8_580A => Self::Cic6106,
            other => Self::Unknown(other),
        }
    }
}

fn crc32_ieee(bytes: &[u8]) -> u32 {
    let mut crc = 0xffff_ffff_u32;
    for &b in bytes {
        crc ^= u32::from(b);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xedb8_8320 & mask);
        }
    }
    !crc
}

#[derive(Clone)]
pub struct Image {
    pub order: ByteOrder,
    pub cic: CicChip,
    pub sha1: [u8; 20],
    pub title: String,
    pub code: String,
    pub media: u8,
    pub region: u8,
    pub crc1: u32,
    pub crc2: u32,
    /// Raw sign-extended entry address declared in the ROM header (`0x08..0x0c`).
    pub header_entry: Address,
    /// Effective runtime entry/load address after CIC-specific IPL3 offset adjustment.
    pub entry: Address,
    pub normalized: Vec<u8>,
    kernel: Range<u64>,
}

fn sign_extend(word: u32) -> u64 {
    i64::from(word as i32) as u64
}

impl Image {
    pub fn read(path: &Path) -> Result<Self, String> {
        let bytes = ir_core::io::read_file(path, MAX_ROM_BYTES)
            .map_err(|error| format!("{}: {error}", path.display()))?;
        Self::parse(bytes)
    }

    pub fn parse(mut bytes: Vec<u8>) -> Result<Self, String> {
        if bytes.len() > MAX_ROM_BYTES { return Err("N64 ROM exceeds 64 MiB".into()); }
        if bytes.len() < HEADER_LEN {
            return Err("truncated N64 ROM header".into());
        }
        let order = match bytes[..4] {
            [0x80, 0x37, 0x12, 0x40] => ByteOrder::Z64,
            [0x37, 0x80, 0x40, 0x12] => ByteOrder::V64,
            [0x40, 0x12, 0x37, 0x80] => ByteOrder::N64,
            _ => return Err("unrecognized N64 ROM byte-order magic".into()),
        };
        if !bytes.len().is_multiple_of(4) {
            return Err("N64 ROM length is not a multiple of four bytes".into());
        }
        if bytes.len() < BOOT_START + 4 {
            return Err("N64 ROM has no complete instruction in the boot payload".into());
        }
        match order {
            ByteOrder::Z64 => {}
            ByteOrder::V64 => {
                for pair in bytes.as_chunks_mut::<2>().0 {
                    pair.swap(0, 1);
                }
            }
            ByteOrder::N64 => {
                for word in bytes.as_chunks_mut::<4>().0 {
                    word.reverse();
                }
            }
        }

        let header = bytes[..HEADER_LEN].as_chunks::<4>().0;
        let raw_pc32 = u32::from_be_bytes(header[2]);
        let header_pc = sign_extend(raw_pc32);
        if !header_pc.is_multiple_of(4) {
            return Err(format!("misaligned N64 ROM header entry {header_pc:#018x}"));
        }
        let cic = CicChip::from_ipl3(&bytes[HEADER_LEN..BOOT_START]);
        let effective_pc32 = raw_pc32
            .checked_sub(cic.entry_subtract_offset())
            .ok_or_else(|| {
                format!(
                    "N64 {} entry offset {:#x} underflows header PC {raw_pc32:#010x}",
                    cic.name(),
                    cic.entry_subtract_offset()
                )
            })?;
        let pc = sign_extend(effective_pc32);
        if !pc.is_multiple_of(4) {
            return Err(format!("misaligned N64 effective entry {pc:#018x}"));
        }
        let boot_len = bytes.len().min(BOOT_LIMIT) - BOOT_START;
        let end = pc
            .checked_add(boot_len as u64)
            .ok_or("N64 boot address range overflows")?;
        let last = end - 1;
        if sign_extend(last as u32) != last {
            return Err("N64 boot address range leaves sign-extended 32-bit addresses".into());
        }

        let title = &bytes[0x20..0x34];
        let title_len = title
            .iter()
            .rposition(|b| !matches!(b, b' ' | 0))
            .map_or(0, |i| i + 1);

        // The CRCs are header metadata, not signatures or validated checksums.
        Ok(Self {
            order,
            cic,
            sha1: arch_common::image_sha1(&bytes),
            title: String::from_utf8_lossy(&title[..title_len]).into_owned(),
            code: String::from_utf8_lossy(&bytes[0x3c..0x3e]).into_owned(),
            media: bytes[0x3b],
            region: bytes[0x3e],
            crc1: u32::from_be_bytes(header[4]),
            crc2: u32::from_be_bytes(header[5]),
            header_entry: Address { context: MIPS, pc: header_pc },
            entry: Address { context: MIPS, pc },
            normalized: bytes,
            kernel: pc..end,
        })
    }

    /// File-backed part of the uncompressed boot payload in the header's virtual address
    /// range. This describes the initial bytes for decoding, not immutable runtime RDRAM.
    pub fn kernel_range(&self) -> Range<u64> {
        self.kernel.clone()
    }

    /// Normalized big-endian `.z64` ROM bytes matching `self.sha1`.
    pub fn normalized_bytes(&self) -> &[u8] {
        &self.normalized
    }

    /// Initial boot RAM only. No IPL3 or unmapped ROM tail is addressable.
    pub fn payload(&self) -> &[u8] {
        &self.normalized[BOOT_START..BOOT_START + (self.kernel.end - self.kernel.start) as usize]
    }

    pub fn payload_slice(&self, range: Range<u64>) -> Option<&[u8]> {
        if range.start < self.kernel.start || range.start >= range.end || range.end > self.kernel.end {
            return None;
        }
        let offset = (range.start - self.kernel.start) as usize;
        Some(&self.payload()[offset..offset + (range.end - range.start) as usize])
    }

    pub const fn profile(&self) -> TargetProfile { TargetProfile::mips_o32_n64() }

    pub fn placement(&self) -> ImagePlacement {
        let start = RuntimeVa(self.kernel.start);
        let span = ByteSpan::new(start, self.kernel.end - self.kernel.start).expect("validated boot payload");
        ImagePlacement::new(StaticVa(start.get()), start, vec![span])
    }

    /// Locate a byte in the normalized ROM, not the surrounding unmapped IPL3 or tail.
    pub fn file_offset_of(&self, addr: StaticVa) -> Option<FileOffset> {
        let span = ByteSpan::new(StaticVa(self.kernel.start), self.kernel.end - self.kernel.start).ok()?;
        static_to_file(span, FileOffset(BOOT_START as u64), addr)
    }

    pub(crate) fn clone_with_patches(&self, edits: &[(u64, &[u8])]) -> Self {
        let mut cloned = self.clone();
        for &(addr, bytes) in edits {
            let off = cloned
                .file_offset_of(StaticVa(addr))
                .expect("validated N64 patch edit offset")
                .get() as usize;
            cloned.normalized[off..off + bytes.len()].copy_from_slice(bytes);
        }
        cloned.sha1 = arch_common::image_sha1(&cloned.normalized);
        cloned
    }

    pub fn decode(&self, address: Address, ceiling: Option<u64>) -> Result<Option<Lifted>, String> {
        self.decode_with_contract(address, ceiling.map(StaticVa), Loads::Architectural)
    }

    pub fn decode_with_contract(&self, address: Address, ceiling: Option<StaticVa>, loads: Loads) -> Result<Option<Lifted>, String> {
        let Some(start) = (address.context == MIPS).then(|| self.file_offset_of(StaticVa(address.pc))).flatten() else {
            return Ok(None);
        };
        if !address.pc.is_multiple_of(4) {
            return Err(format!(
                "misaligned N64 instruction at {:#018x}",
                address.pc
            ));
        }
        // Both span and offset are bounded by BOOT_LIMIT. Never supply a delay slot
        // beyond the mapped span, even if the ROM file contains further bytes.
        let start = start.get() as usize;
        let end = self.kernel.end.min(ceiling.map_or(u64::MAX, StaticVa::get));
        let remaining = end.saturating_sub(address.pc) as usize;
        if remaining < 4 {
            return Ok(None);
        }
        let bytes = &self.normalized[start..start + remaining.min(8)];
        Vr4300
            .lift_with_load_contract(Window { address, bytes }, loads)
            .map(Some)
            .map_err(|error| format!("{:#018x}: {error}", address.pc))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::{MappedAddress, Rva};

    #[test]
    fn target_coordinates_stop_at_the_mapped_boot_limit() -> Result<(), String> {
        let mut rom = vec![0; BOOT_LIMIT + 4];
        rom[..4].copy_from_slice(&0x8037_1240_u32.to_be_bytes());
        rom[8..12].copy_from_slice(&0x8000_0400_u32.to_be_bytes());
        let image = Image::parse(rom)?;
        let range = image.kernel_range();
        let placement = image.placement();
        assert_eq!(placement.static_to_rva(StaticVa(range.start)), Some(Rva(0)));
        assert_eq!(image.file_offset_of(StaticVa(range.start - 1)), None);
        assert_eq!(image.file_offset_of(StaticVa(range.start)), Some(FileOffset(BOOT_START as u64)));
        assert_eq!(image.file_offset_of(StaticVa(range.end - 1)), Some(FileOffset(BOOT_LIMIT as u64 - 1)));
        assert_eq!(image.file_offset_of(StaticVa(range.end)), None);
        assert_eq!(placement.classify(RuntimeVa(range.end)), MappedAddress::External(RuntimeVa(range.end)));
        Ok(())
    }

    /// Synthesize a 4032-byte IPL3 slice whose IEEE CRC32 equals `target_crc`
    /// by solving the final 4 bytes via inverse CRC32 step (no proprietary IPL3 bytes).
    fn forge_ipl3_for_crc(target_crc: u32) -> Vec<u8> {
        let mut buf = vec![0u8; BOOT_START - HEADER_LEN];
        let prefix_len = buf.len() - 4;
        // Forward CRC state after `prefix_len` zero bytes (before final invert).
        let mut fwd = 0xffff_ffff_u32;
        for &b in &buf[..prefix_len] {
            fwd ^= u32::from(b);
            for _ in 0..8 {
                let mask = (fwd & 1).wrapping_neg();
                fwd = (fwd >> 1) ^ (0xedb8_8320 & mask);
            }
        }
        // Invert 32 reflected CRC32 bit-steps backward from `!target_crc` to obtain
        // the exact state before the final 4 bytes; XOR with `fwd` yields those 4 bytes.
        let mut state = !target_crc;
        for _ in 0..32 {
            if (state & 0x8000_0000) != 0 {
                state = ((state ^ 0xedb8_8320) << 1) | 1;
            } else {
                state <<= 1;
            }
        }
        let patch = (state ^ fwd).to_le_bytes();
        buf[prefix_len..].copy_from_slice(&patch);
        assert_eq!(crc32_ieee(&buf), target_crc);
        buf
    }

    fn encode_order(z64: &[u8], order: ByteOrder) -> Vec<u8> {
        let mut out = z64.to_vec();
        match order {
            ByteOrder::Z64 => {}
            ByteOrder::V64 => {
                for pair in out.as_chunks_mut::<2>().0 {
                    pair.swap(0, 1);
                }
            }
            ByteOrder::N64 => {
                for word in out.as_chunks_mut::<4>().0 {
                    word.reverse();
                }
            }
        }
        out
    }

    #[test]
    fn cic_6102_6103_6105_6106_matrix_across_all_three_byte_orders() -> Result<(), String> {
        let cases = [
            (0x90BB_6CB5_u32, CicChip::Cic6102, 0x8000_0400_u32, 0x8000_0400_u32),
            (0x0B05_0EE0_u32, CicChip::Cic6103, 0x8010_0400_u32, 0x8000_0400_u32),
            (0x98BC_2C86_u32, CicChip::Cic6105, 0x8000_0400_u32, 0x8000_0400_u32),
            (0xACC8_580A_u32, CicChip::Cic6106, 0x8020_0400_u32, 0x8000_0400_u32),
        ];
        for (crc, expected_cic, header_pc, expected_entry) in cases {
            let mut z64 = vec![0u8; BOOT_START + 16];
            z64[..4].copy_from_slice(&0x8037_1240_u32.to_be_bytes());
            z64[8..12].copy_from_slice(&header_pc.to_be_bytes());
            z64[HEADER_LEN..BOOT_START].copy_from_slice(&forge_ipl3_for_crc(crc));
            for order in [ByteOrder::Z64, ByteOrder::V64, ByteOrder::N64] {
                let raw = encode_order(&z64, order);
                let img = Image::parse(raw)?;
                assert_eq!(img.order, order);
                assert_eq!(img.cic, expected_cic);
                assert_eq!(img.header_entry.pc, sign_extend(header_pc));
                assert_eq!(img.entry.pc, sign_extend(expected_entry));
                assert_eq!(img.kernel_range().start, sign_extend(expected_entry));
            }
        }
        // Underflowing CIC-6106 header PC (< 0x0020_0000) is cleanly refused.
        let mut bad = vec![0u8; BOOT_START + 16];
        bad[..4].copy_from_slice(&0x8037_1240_u32.to_be_bytes());
        bad[8..12].copy_from_slice(&0x0010_0000_u32.to_be_bytes());
        bad[HEADER_LEN..BOOT_START].copy_from_slice(&forge_ipl3_for_crc(0xACC8_580A));
        assert!(Image::parse(bad).is_err());
        Ok(())
    }
}

