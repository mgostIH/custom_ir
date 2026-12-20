//! Must facts on the normal successor of each event. Displacements wrap
//! at the entry pointer's width, not the host's address width.
use super::*;

const MAX_BYTES: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Frame {
    pub offset: u64,
    width: Width,
    // A word ABI may form sext(trunc(SP) + k) and then add a native
    // displacement. Do not equate this with SP + k across a sign boundary.
    signed_at: Option<u32>,
}

impl Frame {
    pub fn entry(width: Width) -> Self { Self { offset: 0, width, signed_at: None } }

    pub fn same_base(self, other: Self) -> bool {
        self.width == other.width && self.signed_at == other.signed_at
    }

    pub fn low_bits(self) -> u16 { if self.signed_at.is_some() { 32 } else { self.width.bits() } }

    fn mask(self, value: u64) -> u64 {
        if self.width == Width::B32 { value & u64::from(u32::MAX) } else { value }
    }

    fn add(self, delta: u64) -> Self {
        Self { offset: self.mask(self.offset.wrapping_add(delta)), ..self }
    }

    pub fn distance(self, other: Self) -> u64 { self.mask(self.offset.wrapping_sub(other.offset)) }

    pub fn depth(self) -> u64 { self.mask(self.offset.wrapping_neg()) }

    pub fn within(self, depth: u64, access: Access) -> bool {
        self.width == Width::B64 && self.signed_at.is_none()
            && (u64::from(access.width.bits() / 8)..=depth).contains(&self.depth())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct Byte {
    value: Option<u8>,
    // Narrow addresses are widened before memory access. At a 32-bit wrap,
    // an adjacent byte need not alias a load starting on the other side.
    origin: u32,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Fact {
    Constant(Bits),
    Frame(Frame),
    /// Dynamic, but proved not to carry an opaque save/restore token.
    Defined,
}

#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct State {
    pub regs: BTreeMap<RegId, Fact>,
    pub image: bool,
    pub ram: BTreeMap<Frame, Byte>,
    pub frame: BTreeMap<Frame, Byte>,
    // Low bits of entry SP established by a *taken* alignment test.
    pub low: (u16, u64),
}

#[derive(Clone, Default)]
pub(super) struct Scope {
    // Source value -> emitted operand. Frame facts are keyed by emitted ID,
    // and never substitute an offset for an actual pointer in the residual.
    pub vars: HashMap<ValueId, Operand>,
    pub frames: HashMap<ValueId, Frame>,
    pub defined: std::collections::HashSet<ValueId>,
}

impl Scope {
    pub fn frame(&self, arg: &Operand) -> Option<Frame> {
        if let Operand::Value(id) = arg { self.frames.get(id).copied() } else { None }
    }

    pub fn non_opaque(&self, arg: &Operand) -> bool {
        match arg {
            Operand::Imm(_) => true,
            Operand::Value(id) => self.defined.contains(id) || self.frames.contains_key(id),
        }
    }

    pub fn fact(&self, arg: &Operand) -> Option<Fact> {
        match arg {
            Operand::Imm(bits) => Some(Fact::Constant(bits.clone())),
            Operand::Value(id) if self.defined.contains(id) => Some(Fact::Defined),
            Operand::Value(_) => self.frame(arg).map(Fact::Frame),
        }
    }

    pub fn bind(&mut self, key: ValueId, id: ValueId, fact: Option<&Fact>) {
        let value = match fact {
            Some(Fact::Constant(bits)) => Operand::Imm(bits.clone()),
            Some(Fact::Defined) => {
                self.defined.insert(id);
                Operand::Value(id)
            }
            Some(Fact::Frame(offset)) => {
                self.frames.insert(id, *offset);
                Operand::Value(id)
            }
            None => Operand::Value(id),
        };
        self.vars.insert(key, value);
    }

    pub fn relative(&self, op: &Op, args: &[Operand]) -> Option<Frame> {
        if matches!(op, Op::Trunc(Width::B32) | Op::Extract { lo: 0, width: Width::B32 }) {
            let offset = self.frame(&args[0])?.offset;
            return Some(Frame::entry(Width::B32).add(offset));
        }
        if *op == Op::SExt(Width::B64) {
            let addr = self.frame(&args[0])?;
            return (addr.width == Width::B32).then_some(Frame {
                offset: addr.offset, width: Width::B64, signed_at: Some(addr.offset as u32),
            });
        }
        let carry = || imm(&args[2]).map(Bits::low_u64);
        if matches!(op, Op::Binary(Binary::Add) | Op::Adc) {
            let (base, offset) = if let Some(base) = self.frame(&args[0]) {
                (base, imm(&args[1])?)
            } else { (self.frame(&args[1])?, imm(&args[0])?) };
            Some(base.add(offset.low_u64().wrapping_add(if *op == Op::Adc { carry()? } else { 0 })))
        } else if matches!(op, Op::Binary(Binary::Sub) | Op::Sbb) {
            let delta = imm(&args[1])?.low_u64().wrapping_add(if *op == Op::Sbb { carry()? } else { 0 });
            Some(self.frame(&args[0])?.add(delta.wrapping_neg()))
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

    fn load(&self, image: &ReadOnlyImage<'_>, scope: &Scope, addr: &Operand, access: Access) -> Option<Fact> {
        let (map, start, len) = if let Some(offset) = scope.frame(addr) {
            (&self.frame, offset, usize::from(access.width.bits() / 8))
        } else {
            let (start, len) = interval(imm(addr)?, access)?;
            if self.image && let Some(bits) = image.read(start, access) { return Some(Fact::Constant(bits)); }
            (&self.ram, Frame::entry(Width::B64).add(start), len)
        };
        if len == 0 || len > map.len() { return None; }
        let mut bytes = [0; MAX_BYTES];
        let mut dynamic = false;
        for (i, dst) in bytes[..len].iter_mut().enumerate() {
            let byte = map.get(&start.add(i as u64))?;
            if start.width == Width::B32 && byte.origin != start.offset as u32 { return None; }
            if let Some(value) = byte.value { *dst = value; } else { dynamic = true; }
        }
        if dynamic { return Some(Fact::Defined); }
        Some(Fact::Constant(match access.endian {
            Endian::Little => Bits::from_le_bytes(access.width, &bytes[..len]),
            Endian::Big => Bits::from_be_bytes(access.width, &bytes[..len]),
        }))
    }

    fn store(&mut self, image: &ReadOnlyImage<'_>, access: Access, scope: &Scope, args: &[Operand], policy: &Policy<'_, '_, '_>) {
        // Disjointness from the loader is not disjointness from arbitrary RAM.
        let (map, start, len) = if let Some(offset) = scope.frame(&args[0]) {
            self.image &= policy.closed.leaf_abi.is_some_and(|abi| offset.within(abi.private_bytes, access));
            self.ram.clear();
            if self.frame.first_key_value().is_some_and(|(key, _)| !key.same_base(offset)) {
                self.frame.clear();
            }
            (&mut self.frame, offset, usize::from(access.width.bits() / 8))
        } else if let Some((start, len)) = imm(&args[0]).and_then(|a| interval(a, access)) {
            self.frame.clear();
            let last = start + (len - 1) as u64;
            if self.image {
                let ranges = image.ranges();
                let i = ranges.partition_point(|&(base, bytes)| base + (bytes.len() as u64 - 1) < start);
                self.image = ranges.get(i).is_none_or(|&(base, _)| last < base);
            }
            (&mut self.ram, Frame::entry(Width::B64).add(start), len)
        } else {
            self.forget_bytes();
            return;
        };
        if policy.resolve.is_none() { return; }
        if len == 0 || len > MAX_BYTES {
            map.clear();
        } else if imm(&args[1]).is_some() || matches!(args[1], Operand::Value(id) if scope.defined.contains(&id)) {
            let bytes = imm(&args[1]).map(Bits::to_le_bytes);
            for i in 0..len {
                let offset = match access.endian { Endian::Little => i, Endian::Big => len - i - 1 };
                let value = bytes.as_ref().map(|bytes| bytes[offset]);
                map.insert(start.add(i as u64), Byte { value, origin: start.offset as u32 });
            }
            if map.len() > MAX_BYTES { map.clear(); }
        } else {
            for i in 0..len { map.remove(&start.add(i as u64)); }
        }
    }

    pub fn event(&mut self, op: &Op, scope: &Scope, args: &[Operand], image: &ReadOnlyImage<'_>, policy: &Policy<'_, '_, '_>) -> Option<Fact> {
        if let Op::Observe(ObservationOp::WriteStatus(slot)) = op {
            let reg = policy.observation.layout()?.carrier(*slot)?;
            // A later read can only complete after RequireValid succeeds.
            self.regs.insert(reg, scope.fact(&args[0]).unwrap_or(Fact::Defined));
        } else if policy.observation.memory().register_effect(op) == RegisterEffect::Clobber {
            *self = Self::default();
        } else if let Op::ReadReg(reg, width) = op {
            return self.regs.get(reg).filter(|v| match v {
                Fact::Constant(bits) => bits.width() == *width,
                Fact::Frame(frame) => *width == frame.width,
                Fact::Defined => true,
            }).cloned();
        } else if let Op::WriteReg(reg, _) = op {
            if let Some(value) = scope.fact(&args[0]) { self.regs.insert(*reg, value); }
            else { self.regs.remove(reg); }
        } else if let Op::ReadMem(access) = op {
            return self.load(image, scope, &args[0], *access);
        } else if let Op::WriteMem(access) = op {
            self.store(image, *access, scope, args, policy);
        } else if matches!(op, Op::ReadInput(..)) && policy.resolve.is_none() {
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
