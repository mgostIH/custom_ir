use ir_sdk::verify::script::*;

pub(super) const POLY: u32 = 0x82f6_3b78;
pub(super) const FIRST_POWER: u32 = 0xbf81_8109;

fn bit(state: u32) -> u32 {
    (state >> 1) ^ (POLY & 0u32.wrapping_sub(state & 1))
}

pub(super) fn checksum(seed: u32, bytes: &[u8]) -> u32 {
    let mut state = !seed;
    for &byte in bytes {
        state ^= u32::from(byte);
        for _ in 0..8 {
            state = bit(state);
        }
    }
    !state
}

fn word(value: u32) -> BvVal {
    BvVal::from_u64(u64::from(value), 32)
}

// A one in stream position j enters the LFSR with 512-j clocks left.
pub(super) fn manual_columns() -> Vec<BvVal> {
    let mut columns = Vec::with_capacity(512);
    let mut residue = 1;
    for _ in 0..512 {
        residue = bit(residue);
        columns.push(word(residue));
    }
    columns.reverse();
    columns
}

pub(super) fn manual() -> Result<AffineMap, Error> {
    AffineMap::new(LinearMap::new(manual_columns())?, word(0))
}

pub(super) fn synthesize() -> Result<AffineMap, Error> {
    // Dense affine basis: all ones followed by each single bit cleared.
    let mut samples = Vec::with_capacity(513);
    let mut bytes = [0xff; 64];
    for j in 0..=512 {
        if j != 0 {
            bytes[(j - 1) / 8] ^= 1 << ((j - 1) % 8);
        }
        let raw = !checksum(!0, &bytes);
        samples.push((BvVal::from_le_bytes(&bytes, 512), word(raw)));
        if j != 0 {
            bytes[(j - 1) / 8] ^= 1 << ((j - 1) % 8);
        }
    }
    solve_gf2_linear(&samples)
}

pub(super) fn transition(bytes: usize) -> Result<LinearMap, Error> {
    let zeros = [0; 64];
    LinearMap::new(
        (0..32)
            .map(|j| word(!checksum(!(1 << j), &zeros[..bytes])))
            .collect(),
    )
}

// Compose the checked byte operator, not 512 samples of a black box. The
// j-th byte (from the end) contributes T^j applied to its low eight bits.
pub(super) fn block_transfer() -> Result<LinearMap, Error> {
    let t = transition(1)?;
    let mut power = t.clone();
    let mut columns = Vec::with_capacity(512);
    for i in 0..64 {
        columns.extend(power.columns()[..8].iter().rev().cloned());
        if i != 63 {
            power = power.then(&t)?;
        }
    }
    columns.reverse();
    // The initial raw CRC enters by XOR with the first 32 little-endian bits.
    assert_eq!(&columns[..32], power.columns());
    assert_eq!(power, transition(64)?);
    LinearMap::new(columns)
}

// Exact column calculations produce candidates, not proof hypotheses.
pub(super) struct Maps {
    pub lane: LinearMap,
    pub f: LinearMap,
    pub h: LinearMap,
    pub t64: LinearMap,
}

impl Maps {
    pub fn new(m: &AffineMap) -> Result<Self, Error> {
        let mut f = Vec::with_capacity(512);
        let mut lane = Vec::with_capacity(128);
        for j in 0..512 {
            let key = if j % 128 < 64 {
                0x740e_ef02u128
            } else {
                0x9e4a_ddf8
            };
            let product = key << (j % 64);
            let mut words = [0; 8];
            let offset = (j / 128) * 2;
            words[offset] = product as u64;
            words[offset + 1] = (product >> 64) as u64;
            if j < 128 {
                lane.push(BvVal::from_u128(product, 128));
            }
            f.push(BvVal::from_limbs(512, &words));
        }
        let f = LinearMap::new(f)?;
        let h = block_transfer()?;
        let t64 = transition(64)?;
        assert_eq!(f.then(m.linear())?, m.linear().then(&t64)?, "MF = T^64 M");
        assert_eq!(m.linear(), &h, "MG = H_64 (G is the identity)");
        assert_eq!(&m.linear().columns()[..32], t64.columns(), "MJ = T^64");
        assert_eq!(m.constant(), &word(0));
        Ok(Self {
            lane: LinearMap::new(lane)?,
            f,
            h,
            t64,
        })
    }
}

// GF(2) product followed by exactly 64 clocks. Each L_p below has column
// j = reduce(p << j). No irreducibility or period assumption is involved.
fn product(mut a: u32, p: u32) -> u32 {
    let mut wide = 0u64;
    while a != 0 {
        wide ^= u64::from(p) << a.trailing_zeros();
        a &= a - 1;
    }
    !checksum(!0, &wide.to_le_bytes())
}

pub(super) fn ladder() -> Result<Vec<LinearMap>, Error> {
    let mut power = FIRST_POWER;
    let mut matrix = transition(1)?;
    let mut powers = Vec::with_capacity(u64::BITS as usize);
    for _ in 0..u64::BITS {
        let represented = LinearMap::new((0..32).map(|j| word(product(1 << j, power))).collect())?;
        assert_eq!(represented, matrix, "L_p = T^(2^j)");
        power = product(power, power);
        let square = matrix.then(&matrix)?;
        powers.push(matrix);
        matrix = square;
    }
    Ok(powers)
}

pub(super) fn advance(mut state: u32, n: u64, powers: &[LinearMap]) -> u32 {
    for (j, power) in powers.iter().enumerate() {
        if n & (1 << j) != 0 {
            let mut next = 0;
            while state != 0 {
                next ^= power.columns()[state.trailing_zeros() as usize].low_u64() as u32;
                state &= state - 1;
            }
            state = next;
        }
    }
    state
}

// Symbolic specification. State is raw: complement once at either ABI edge.
pub(super) fn byte(s: &mut Terms, state: Term, input: Term) -> Term {
    let data = s.zext(input, 24);
    let mut crc = s.bvxor(state, data);
    let poly = s.bv_u64(u64::from(POLY), 32);
    let one = s.bv_u64(1, 32);
    let set = s.bv_u64(1, 1);
    for _ in 0..8 {
        let bit = s.extract(crc, 0, 0);
        let odd = s.eq(bit, set);
        let shifted = s.bvlshr(crc, one);
        let feedback = s.bvxor(shifted, poly);
        crc = s.ite(odd, feedback, shifted);
    }
    crc
}

// A symbolic, variable-by-variable polynomial product, not a basis sample.
pub(super) fn multiply(s: &mut Terms, a: Term, p: Term) -> Term {
    let x = s.zext(a, 96);
    let zero = s.bv_zero(128);
    let one = s.bv_u64(1, 1);
    let mut wide = zero;
    for j in 0..32 {
        let bit = s.extract(p, j, j);
        let set = s.eq(bit, one);
        let count = s.bv_u64(u64::from(j), 128);
        let shifted = s.bvshl(x, count);
        let part = s.ite(set, shifted, zero);
        wide = s.bvxor(wide, part);
    }
    let mut state = s.bv_zero(32);
    for j in 0..8 {
        let octet = s.extract(wide, 8 * j + 7, 8 * j);
        state = byte(s, state, octet);
    }
    state
}
