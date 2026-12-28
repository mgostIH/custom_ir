//! Image identity for inspection and trace matching, not authentication.

/// Lowercase hexadecimal in byte order, including leading zeroes.
pub fn hex_bytes(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        out.push(char::from(DIGITS[usize::from(byte >> 4)]));
        out.push(char::from(DIGITS[usize::from(byte & 15)]));
    }
    out
}

/// Incremental SHA-1 hasher for structural digests without buffering inputs.
#[derive(Clone)]
pub struct Sha1 {
    state: [u32; 5],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Default for Sha1 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha1 {
    pub const fn new() -> Self {
        Self {
            state: [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0],
            buf: [0; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    pub fn update(&mut self, mut bytes: &[u8]) {
        self.total_len = self.total_len.wrapping_add(bytes.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(bytes.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&bytes[..take]);
            self.buf_len += take;
            bytes = &bytes[take..];
            if self.buf_len == 64 {
                sha1_block(&mut self.state, &self.buf);
                self.buf_len = 0;
            }
        }
        let (blocks, tail) = bytes.as_chunks::<64>();
        for block in blocks {
            sha1_block(&mut self.state, block);
        }
        if !tail.is_empty() {
            self.buf[..tail.len()].copy_from_slice(tail);
            self.buf_len = tail.len();
        }
    }

    pub fn update_u8(&mut self, value: u8) {
        self.update(&[value]);
    }

    pub fn update_u32(&mut self, value: u32) {
        self.update(&value.to_le_bytes());
    }

    pub fn update_u64(&mut self, value: u64) {
        self.update(&value.to_le_bytes());
    }

    pub fn update_bytes(&mut self, bytes: &[u8]) {
        self.update_u64(bytes.len() as u64);
        self.update(bytes);
    }

    pub fn finish(mut self) -> [u8; 20] {
        self.buf[self.buf_len] = 0x80;
        if self.buf_len >= 56 {
            self.buf[self.buf_len + 1..].fill(0);
            sha1_block(&mut self.state, &self.buf);
            self.buf.fill(0);
        } else {
            self.buf[self.buf_len + 1..56].fill(0);
        }
        self.buf[56..].copy_from_slice(&self.total_len.wrapping_mul(8).to_be_bytes());
        sha1_block(&mut self.state, &self.buf);

        let mut digest = [0; 20];
        for (out, word) in digest.as_chunks_mut::<4>().0.iter_mut().zip(self.state) {
            *out = word.to_be_bytes();
        }
        digest
    }
}

/// SHA-1 over exactly the supplied bytes (normalize any container byte order first).
pub fn image_sha1(bytes: &[u8]) -> [u8; 20] {
    let mut hasher = Sha1::new();
    hasher.update(bytes);
    hasher.finish()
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
    use super::image_sha1;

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
                image_sha1(input).map(|byte| [hex[usize::from(byte >> 4)], hex[usize::from(byte & 15)]]);
            assert_eq!(digits.as_flattened(), expected.as_bytes());
        }
    }
}
