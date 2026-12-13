//! Must facts on the normal successor of each event. Frame offsets live in
//! Z/2^64: no concrete stack base, alignment or non-alias promise is needed.
use super::*;

const MAX_BYTES: usize = 256;

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Fact {
    Constant(Bits),
    Frame(u64),
}

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct State {
    pub regs: BTreeMap<RegId, Fact>,
    pub image: bool,
    pub ram: BTreeMap<u64, u8>,
    pub frame: BTreeMap<u64, u8>,
    // Low bits of entry SP established by a *taken* alignment test.
    pub low: (u16, u64),
}

#[derive(Clone, Default)]
pub(super) struct Scope {
    // Source value -> emitted operand. Frame facts are keyed by emitted ID,
    // and never substitute an offset for an actual pointer in the residual.
    pub vars: HashMap<ValueId, Operand>,
    pub frames: HashMap<ValueId, u64>,
}

impl Scope {
    pub fn frame(&self, arg: &Operand) -> Option<u64> {
        if let Operand::Value(id) = arg { self.frames.get(id).copied() } else { None }
    }

    pub fn fact(&self, arg: &Operand) -> Option<Fact> {
        match arg {
            Operand::Imm(bits) => Some(Fact::Constant(bits.clone())),
            Operand::Value(_) => self.frame(arg).map(Fact::Frame),
        }
    }

    pub fn bind(&mut self, key: ValueId, id: ValueId, fact: Option<&Fact>) {
        let value = match fact {
            Some(Fact::Constant(bits)) => Operand::Imm(bits.clone()),
            Some(Fact::Frame(offset)) => {
                self.frames.insert(id, *offset);
                Operand::Value(id)
            }
            None => Operand::Value(id),
        };
        self.vars.insert(key, value);
    }

    pub fn relative(&self, op: &Op, args: &[Operand]) -> Option<u64> {
        let carry = || imm(&args[2]).map(Bits::low_u64);
        if matches!(op, Op::Binary(Binary::Add) | Op::Adc) {
            let (base, offset) = if let Some(base) = self.frame(&args[0]) {
                (base, imm(&args[1])?)
            } else { (self.frame(&args[1])?, imm(&args[0])?) };
            Some(base.wrapping_add(offset.low_u64()).wrapping_add(if *op == Op::Adc { carry()? } else { 0 }))
        } else if matches!(op, Op::Binary(Binary::Sub) | Op::Sbb) {
            Some(self.frame(&args[0])?.wrapping_sub(imm(&args[1])?.low_u64())
                .wrapping_sub(if *op == Op::Sbb { carry()? } else { 0 }))
        } else { None }
    }
}

impl State {
    pub fn cost(&self) -> usize { self.regs.len() + self.ram.len() + self.frame.len() + 1 }

    pub fn intersect(&mut self, other: &Self) {
        self.regs.retain(|r, v| other.regs.get(r) == Some(v));
        self.image &= other.image;
        self.ram.retain(|a, v| other.ram.get(a) == Some(v));
        self.frame.retain(|a, v| other.frame.get(a) == Some(v));
        if self.low != other.low { self.low = (0, 0); }
    }

    fn forget_bytes(&mut self) {
        self.image = false;
        self.ram.clear();
        self.frame.clear();
    }

    fn load(&self, image: &ReadOnlyImage<'_>, scope: &Scope, addr: &Operand, access: Access) -> Option<Bits> {
        let (map, start, len) = if let Some(offset) = scope.frame(addr) {
            (&self.frame, offset, usize::from(access.width.bits() / 8))
        } else {
            let (start, len) = interval(imm(addr)?, access)?;
            if self.image && let Some(bits) = image.read(start, access) { return Some(bits); }
            (&self.ram, start, len)
        };
        if len == 0 || len > map.len() { return None; }
        let mut bytes = [0; MAX_BYTES];
        for (i, dst) in bytes[..len].iter_mut().enumerate() {
            *dst = *map.get(&start.wrapping_add(i as u64))?;
        }
        Some(match access.endian {
            Endian::Little => Bits::from_le_bytes(access.width, &bytes[..len]),
            Endian::Big => Bits::from_be_bytes(access.width, &bytes[..len]),
        })
    }

    fn store(&mut self, image: &ReadOnlyImage<'_>, access: Access, scope: &Scope, args: &[Operand], closed: bool) {
        // A pointer can escape, or an arbitrary absolute address could be in
        // the frame. Never assume the two coordinate systems disjoint.
        let (map, start, len) = if let Some(offset) = scope.frame(&args[0]) {
            self.image = false;
            self.ram.clear();
            (&mut self.frame, offset, usize::from(access.width.bits() / 8))
        } else if let Some((start, len)) = imm(&args[0]).and_then(|a| interval(a, access)) {
            self.frame.clear();
            let last = start + (len - 1) as u64;
            if self.image {
                let ranges = image.ranges();
                let i = ranges.partition_point(|&(base, bytes)| base + (bytes.len() as u64 - 1) < start);
                self.image = ranges.get(i).is_none_or(|&(base, _)| last < base);
            }
            (&mut self.ram, start, len)
        } else {
            self.forget_bytes();
            return;
        };
        if !closed { return; }
        if len == 0 || len > MAX_BYTES {
            map.clear();
        } else if let Some(bits) = imm(&args[1]) {
            let bytes = bits.to_le_bytes();
            for i in 0..len {
                let offset = match access.endian { Endian::Little => i, Endian::Big => len - i - 1 };
                map.insert(start.wrapping_add(i as u64), bytes[offset]);
            }
            if map.len() > MAX_BYTES { map.clear(); }
        } else {
            for i in 0..len { map.remove(&start.wrapping_add(i as u64)); }
        }
    }

    pub fn event(&mut self, op: &Op, scope: &Scope, args: &[Operand], image: &ReadOnlyImage<'_>, memory: MemoryContract, closed: bool) -> Option<Fact> {
        if memory.register_effect(op) == RegisterEffect::Clobber {
            *self = Self::default();
        } else if let Op::ReadReg(reg, width) = op {
            return self.regs.get(reg).filter(|v| match v {
                Fact::Constant(bits) => bits.width() == *width,
                Fact::Frame(_) => *width == Width::B64,
            }).cloned();
        } else if let Op::WriteReg(reg, _) = op {
            if let Some(value) = scope.fact(&args[0]) { self.regs.insert(*reg, value); }
            else { self.regs.remove(reg); }
        } else if let Op::ReadMem(access) = op {
            return self.load(image, scope, &args[0], *access).map(Fact::Constant);
        } else if let Op::WriteMem(access) = op {
            self.store(image, *access, scope, args, closed);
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
