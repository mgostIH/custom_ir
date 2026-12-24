use arch_common::{ByteSpan, FileOffset, ImagePlacement, Lifted, RuntimeVa, StaticVa, TargetProfile, Window, static_to_file};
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

#[derive(Clone)]
pub struct Image {
    pub order: ByteOrder,
    pub sha1: [u8; 20],
    pub title: String,
    pub code: String,
    pub media: u8,
    pub region: u8,
    pub crc1: u32,
    pub crc2: u32,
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
        let pc = sign_extend(u32::from_be_bytes(header[2]));
        if !pc.is_multiple_of(4) {
            return Err(format!("misaligned N64 ROM header entry {pc:#018x}"));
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
            sha1: arch_common::image_sha1(&bytes),
            title: String::from_utf8_lossy(&title[..title_len]).into_owned(),
            code: String::from_utf8_lossy(&bytes[0x3c..0x3e]).into_owned(),
            media: bytes[0x3b],
            region: bytes[0x3e],
            crc1: u32::from_be_bytes(header[4]),
            crc2: u32::from_be_bytes(header[5]),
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
        self.decode_with_contract(address, ceiling, false)
    }

    pub fn decode_with_contract(&self, address: Address, ceiling: Option<u64>, aligned: bool) -> Result<Option<Lifted>, String> {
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
        let end = self.kernel.end.min(ceiling.unwrap_or(u64::MAX));
        let remaining = end.saturating_sub(address.pc) as usize;
        if remaining < 4 {
            return Ok(None);
        }
        let bytes = &self.normalized[start..start + remaining.min(8)];
        Vr4300
            .lift_with_load_contract(Window { address, bytes }, aligned)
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
}

