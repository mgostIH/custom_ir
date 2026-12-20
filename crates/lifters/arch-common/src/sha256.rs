//! Streaming SHA-256 (FIPS 180-4) for content identity, not proof authority.
//! No dependency on an external tool or a copy of the input file.
use std::io::{self, Read};

pub fn digest(bytes: &[u8]) -> [u8; 32] {
    digest_parts([bytes])
}

pub fn digest_parts<'a>(parts: impl IntoIterator<Item = &'a [u8]>) -> [u8; 32] {
    let mut sha = Sha256::new();
    for bytes in parts {
        sha.update(bytes);
    }
    sha.finish()
}

/// Identity of ordered immutable spans, including locations and boundaries.
pub fn readonly_spans<'a>(spans: impl IntoIterator<Item = (u64, &'a [u8])>) -> Option<[u8; 32]> {
    let mut digest = Sha256::new();
    let mut any = false;
    for (start, bytes) in spans {
        if bytes.is_empty() { continue; }
        any = true;
        digest.update(&start.to_le_bytes());
        digest.update(&(bytes.len() as u64).to_le_bytes());
        digest.update(bytes);
    }
    any.then(|| digest.finish())
}

pub struct DigestReader<R> {
    reader: R,
    sha: Sha256,
}

impl<R> DigestReader<R> {
    pub fn new(reader: R) -> Self {
        Self {
            reader,
            sha: Sha256::new(),
        }
    }
    pub fn finish(self) -> [u8; 32] {
        self.sha.finish()
    }
}

impl<R: Read> Read for DigestReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.reader.read(buf)?;
        self.sha.update(&buf[..n]);
        Ok(n)
    }
}

pub struct Sha256 {
    state: [u32; 8],
    tail: [u8; 64],
    len: u64,
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sha256 {
    pub fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            tail: [0; 64],
            len: 0,
        }
    }

    pub fn update(&mut self, mut bytes: &[u8]) {
        let used = (self.len % 64) as usize;
        self.len = self.len.wrapping_add(bytes.len() as u64);
        if used != 0 {
            let n = bytes.len().min(64 - used);
            self.tail[used..used + n].copy_from_slice(&bytes[..n]);
            if used + n < 64 {
                return;
            }
            block(&mut self.state, &self.tail);
            bytes = &bytes[n..];
        }
        let (blocks, tail) = bytes.as_chunks();
        for chunk in blocks {
            block(&mut self.state, chunk);
        }
        self.tail[..tail.len()].copy_from_slice(tail);
    }

    pub fn finish(mut self) -> [u8; 32] {
        let used = (self.len % 64) as usize;
        self.tail[used] = 0x80;
        self.tail[used + 1..].fill(0);
        if used >= 56 {
            block(&mut self.state, &self.tail);
            self.tail.fill(0);
        }
        self.tail[56..].copy_from_slice(&self.len.wrapping_mul(8).to_be_bytes());
        block(&mut self.state, &self.tail);
        let mut out = [0; 32];
        for (word, dest) in self.state.into_iter().zip(out.as_chunks_mut::<4>().0) {
            *dest = word.to_be_bytes();
        }
        out
    }
}

impl io::Write for Sha256 {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.update(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn block(state: &mut [u32; 8], bytes: &[u8; 64]) {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut w = [0u32; 64];
    for (word, bytes) in w.iter_mut().zip(bytes.as_chunks::<4>().0) {
        *word = u32::from_be_bytes(*bytes);
    }
    for i in 16..64 {
        let x = w[i - 15];
        let y = w[i - 2];
        let s0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
        let s1 = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10);
        w[i] = w[i - 16]
            .wrapping_add(s0)
            .wrapping_add(w[i - 7])
            .wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for (w, k) in w.into_iter().zip(K) {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let choice = (e & f) ^ (!e & g);
        let t1 = h
            .wrapping_add(s1)
            .wrapping_add(choice)
            .wrapping_add(k)
            .wrapping_add(w);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let majority = (a & b) ^ (a & c) ^ (b & c);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(s0).wrapping_add(majority);
    }
    for (acc, sum) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        *acc = acc.wrapping_add(sum);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_standard_vectors_across_chunk_boundaries() {
        let cases: &[(&[u8], &str)] = &[
            (
                b"",
                "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
            ),
            (
                b"abc",
                "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
            ),
            (
                b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            ),
            (
                b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmno\
                ijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
                "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1",
            ),
        ];
        for &(input, expected) in cases {
            for size in [1, 17, 64, 128] {
                let mut sha = Sha256::new();
                for chunk in input.chunks(size) {
                    sha.update(chunk);
                }
                assert_eq!(
                    format!("{:02x?}", sha.finish()).replace(['[', ']', ',', ' '], ""),
                    expected
                );
            }
        }
    }
}
