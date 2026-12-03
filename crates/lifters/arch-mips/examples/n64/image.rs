use arch_common::{Lifted, Lifter, Window};
use arch_mips::{MIPS, Vr4300};
use ir_core::provenance::Address;
use std::{fmt, ops::Range};

const HEADER_LEN: usize = 0x40;
const BOOT_START: usize = 0x1000;
const BOOT_LIMIT: usize = BOOT_START + 0x10_0000;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ByteOrder {
    Z64,
    V64,
    N64,
}

impl fmt::Display for ByteOrder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Z64 => "z64",
            Self::V64 => "v64",
            Self::N64 => "n64",
        })
    }
}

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
    normalized: Vec<u8>,
    kernel: Range<u64>,
}

fn sign_extend(word: u32) -> u64 {
    i64::from(word as i32) as u64
}

impl Image {
    pub fn parse(mut bytes: Vec<u8>) -> Result<Self, String> {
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
            sha1: sha1(&bytes),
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

    pub fn decode(&self, address: Address) -> Result<Option<Lifted>, String> {
        if address.context != MIPS || !self.kernel.contains(&address.pc) {
            return Ok(None);
        }
        if !address.pc.is_multiple_of(4) {
            return Err(format!(
                "misaligned N64 instruction at {:#018x}",
                address.pc
            ));
        }
        // Both span and offset are bounded by BOOT_LIMIT. Never supply a delay slot
        // beyond the mapped span, even if the ROM file contains further bytes.
        let start = BOOT_START + (address.pc - self.kernel.start) as usize;
        let remaining = (self.kernel.end - address.pc) as usize;
        let bytes = &self.normalized[start..start + remaining.min(8)];
        Vr4300
            .lift(Window { address, bytes })
            .map(Some)
            .map_err(|error| format!("{:#018x}: {error}", address.pc))
    }
}

// SHA-1 identifies a normalized dump; it does not authenticate it.
fn sha1(bytes: &[u8]) -> [u8; 20] {
    let mut state = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];
    let (blocks, tail) = bytes.as_chunks::<64>();
    for block in blocks {
        sha1_block(&mut state, block);
    }
    let mut block = [0; 64];
    block[..tail.len()].copy_from_slice(tail);
    block[tail.len()] = 0x80;
    if tail.len() >= 56 {
        sha1_block(&mut state, &block);
        block.fill(0);
    }
    block[56..].copy_from_slice(&(bytes.len() as u64).wrapping_mul(8).to_be_bytes());
    sha1_block(&mut state, &block);

    let mut digest = [0; 20];
    for (out, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(state) {
        *out = word.to_be_bytes();
    }
    digest
}

fn sha1_block(state: &mut [u32; 5], block: &[u8; 64]) {
    let words = block.as_chunks::<4>().0;
    let mut schedule: [u32; 16] = std::array::from_fn(|i| u32::from_be_bytes(words[i]));
    let [mut a, mut b, mut c, mut d, mut e] = *state;
    for t in 0..80 {
        let i = t % 16;
        if t >= 16 {
            schedule[i] = (schedule[(t - 3) % 16]
                ^ schedule[(t - 8) % 16]
                ^ schedule[(t - 14) % 16]
                ^ schedule[i])
                .rotate_left(1);
        }
        let (f, k) = match t {
            0..20 => ((b & c) | (!b & d), 0x5a827999),
            20..40 => (b ^ c ^ d, 0x6ed9eba1),
            40..60 => ((b & c) | (b & d) | (c & d), 0x8f1bbcdc),
            _ => (b ^ c ^ d, 0xca62c1d6),
        };
        let next = a
            .rotate_left(5)
            .wrapping_add(f)
            .wrapping_add(e)
            .wrapping_add(k)
            .wrapping_add(schedule[i]);
        (a, b, c, d, e) = (next, a, b.rotate_left(30), c, d);
    }
    for (acc, word) in state.iter_mut().zip([a, b, c, d, e]) {
        *acc = acc.wrapping_add(word);
    }
}

#[cfg(test)]
mod tests {
    use super::sha1;

    #[test]
    fn sha1_standard_vectors() {
        let cases: &[(&[u8], &str)] = &[
            (b"", "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
            (b"abc", "a9993e364706816aba3e25717850c26c9cd0d89d"),
            (
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                "84983e441c3bd26ebaae4aa1f95129e5e54670f1",
            ),
            (
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
                  ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
                "a49b2446a02c645bf419f995b67091253a04a259",
            ),
        ];
        let hex = b"0123456789abcdef";
        for (input, expected) in cases {
            let digits =
                sha1(input).map(|byte| [hex[usize::from(byte >> 4)], hex[usize::from(byte & 15)]]);
            assert_eq!(digits.as_flattened(), expected.as_bytes());
        }
    }
}
