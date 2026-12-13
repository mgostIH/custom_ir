//! Must facts at a program point. No host event is removed, even on a hit.
use super::*;

// A saturated map loses precision, never the corresponding writes.
const MAX_BYTES: usize = 256;

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct State {
    pub regs: BTreeMap<RegId, Bits>,
    pub image: bool,
    pub ram: BTreeMap<u64, u8>,
}

impl State {
    pub fn cost(&self) -> usize { self.regs.len() + self.ram.len() + 1 }

    pub fn intersect(&mut self, other: &Self) {
        self.regs.retain(|r, v| other.regs.get(r) == Some(v));
        self.image &= other.image;
        self.ram.retain(|a, v| other.ram.get(a) == Some(v));
    }

    fn forget_bytes(&mut self) {
        self.image = false;
        self.ram.clear();
    }

    fn load(&self, image: &ReadOnlyImage<'_>, addr: &Bits, access: Access) -> Option<Bits> {
        let (start, len) = interval(addr, access)?;
        if self.image && let Some(bits) = image.read(start, access) { return Some(bits); }
        if len > self.ram.len() { return None; }
        let mut bytes = [0; MAX_BYTES];
        for (i, dst) in bytes[..len].iter_mut().enumerate() {
            *dst = *self.ram.get(&(start + i as u64))?;
        }
        Some(match access.endian {
            Endian::Little => Bits::from_le_bytes(access.width, &bytes[..len]),
            Endian::Big => Bits::from_be_bytes(access.width, &bytes[..len]),
        })
    }

    fn store(&mut self, image: &ReadOnlyImage<'_>, access: Access, addr: Option<&Bits>, value: Option<&Bits>, closed: bool) {
        let Some((start, len)) = addr.and_then(|a| interval(a, access)) else {
            self.forget_bytes();
            return;
        };
        let last = start + (len - 1) as u64;
        if self.image {
            let ranges = image.ranges();
            let i = ranges.partition_point(|&(base, bytes)| base + (bytes.len() as u64 - 1) < start);
            self.image = ranges.get(i).is_none_or(|&(base, _)| last < base);
        }
        if !closed { return; }
        if len > MAX_BYTES {
            self.ram.clear();
        } else if let Some(bits) = value {
            let bytes = bits.to_le_bytes();
            for i in 0..len {
                let offset = match access.endian { Endian::Little => i, Endian::Big => len - i - 1 };
                self.ram.insert(start + i as u64, bytes[offset]);
            }
            if self.ram.len() > MAX_BYTES { self.ram.clear(); }
        } else {
            for i in 0..len { self.ram.remove(&(start + i as u64)); }
        }
    }

    pub fn event(&mut self, op: &Op, args: &[Option<&Bits>], image: &ReadOnlyImage<'_>, memory: MemoryContract, closed: bool) -> Option<Bits> {
        if memory.register_effect(op) == RegisterEffect::Clobber {
            *self = Self::default();
        } else if let Op::ReadReg(reg, width) = op {
            return self.regs.get(reg).filter(|v| v.width() == *width).cloned();
        } else if let Op::WriteReg(reg, _) = op {
            if let Some(value) = args[0] { self.regs.insert(*reg, value.clone()); }
            else { self.regs.remove(reg); }
        } else if let Op::ReadMem(access) = op {
            return self.load(image, args[0]?, *access);
        } else if let Op::WriteMem(access) = op {
            self.store(image, *access, args[0], args[1], closed);
        } else if matches!(op, Op::ReadInput(..)) && !closed {
            self.forget_bytes();
        }
        None
    }
}

// Unaligned accesses may round down on a bus. No truncation or wrapping ranges.
fn interval(addr: &Bits, access: Access) -> Option<(u64, usize)> {
    let start = addr.low_u64();
    let len = u64::from(access.width.bits() / 8);
    if len == 0 || !start.is_multiple_of(len) || !start.is_multiple_of(u64::from(access.align)) { return None; }
    let last = start.checked_add(len - 1)?;
    if addr.width().bits() < 64 && last >> addr.width().bits() != 0 { return None; }
    Some((start, len as usize))
}
