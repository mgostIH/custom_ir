//! Image identity for inspection and trace matching, not authentication.
/// SHA-1 over exactly the supplied bytes (normalize any container byte order first).
pub fn image_sha1(bytes: &[u8]) -> [u8; 20] {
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
