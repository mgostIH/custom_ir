use std::collections::BTreeMap;

use ir_core::ast::{Bits, RegId, Width};

use crate::{AddrSpan, Arch, ImageDigest, MemoryMap, ProtocolError, X86_RFLAGS};

use super::MAX_FRAME_BYTES;

pub(super) type Result<T, E = ProtocolError> = std::result::Result<T, E>;

pub(super) struct Encoder {
    pub bytes: Vec<u8>,
    pub arch: Arch,
}

impl Encoder {
    pub fn raw(&mut self, data: &[u8]) -> Result<()> {
        let len = self.bytes.len() + data.len();
        if len > MAX_FRAME_BYTES + 1 { return Err(ProtocolError::Oversized((len - 1) as u64)); }
        self.bytes.extend_from_slice(data);
        Ok(())
    }
}

pub(super) struct Decoder<'a> {
    pub bytes: &'a [u8],
    pub arch: Arch,
}

impl<'a> Decoder<'a> {
    pub fn raw(&mut self, len: usize) -> Result<&'a [u8]> {
        let (head, tail) = self.bytes.split_at_checked(len).ok_or(ProtocolError::Truncated)?;
        self.bytes = tail;
        Ok(head)
    }

    fn count(&mut self) -> Result<usize> {
        let count = u32::get(self)? as usize;
        if count > self.bytes.len() { return Err(ProtocolError::Truncated); }
        Ok(count)
    }
}

pub(super) trait Wire: Sized {
    fn put(&self, out: &mut Encoder) -> Result<()>;
    fn get(input: &mut Decoder<'_>) -> Result<Self>;
    fn get_tag(_tag: u8, _input: &mut Decoder<'_>) -> Result<Self> { Err(ProtocolError::InvalidValue) }

    fn put_slice(slice: &[Self], out: &mut Encoder) -> Result<()> {
        for item in slice { item.put(out)?; }
        Ok(())
    }
    fn get_vec(input: &mut Decoder<'_>, count: usize) -> Result<Vec<Self>> {
        // Bound preallocation by bytes already present, and avoid reserving
        // enormous tagged Rust values for a tiny malformed wire prefix.
        let mut vec = Vec::with_capacity(count.min(1024));
        for _ in 0..count { vec.push(Self::get(input)?); }
        Ok(vec)
    }
}

macro_rules! number {
    ($($ty:ty),+ $(,)?) => {$(
        impl Wire for $ty {
            fn put(&self, out: &mut Encoder) -> Result<()> { out.raw(&self.to_le_bytes()) }
            fn get(input: &mut Decoder<'_>) -> Result<Self> {
                Ok(Self::from_le_bytes(input.raw(size_of::<Self>())?.try_into().expect("fixed length")))
            }
        }
    )+};
}
number!(u16, u32, u64, i32, i64);

impl Wire for u8 {
    fn put(&self, out: &mut Encoder) -> Result<()> { out.raw(&[*self]) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok(input.raw(1)?[0]) }
    fn put_slice(slice: &[Self], out: &mut Encoder) -> Result<()> { out.raw(slice) }
    fn get_vec(input: &mut Decoder<'_>, count: usize) -> Result<Vec<Self>> { Ok(input.raw(count)?.to_vec()) }
}

impl Wire for bool {
    fn put(&self, out: &mut Encoder) -> Result<()> { u8::from(*self).put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        match u8::get(input)? { 0 => Ok(false), 1 => Ok(true), _ => Err(ProtocolError::InvalidValue) }
    }
}

impl Wire for String {
    fn put(&self, out: &mut Encoder) -> Result<()> { put_slice(self.as_bytes(), out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { String::from_utf8(Vec::get(input)?).map_err(|_| ProtocolError::InvalidUtf8) }
}

impl Wire for Width {
    fn put(&self, out: &mut Encoder) -> Result<()> { self.bits().put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Width::new(u16::get(input)?).ok_or(ProtocolError::InvalidValue) }
}

impl Wire for Bits {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        let width = self.width();
        width.put(out)?;
        if width.bits() <= 64 { out.raw(&self.low_u64().to_le_bytes()[..usize::from(width.bits().div_ceil(8))]) }
        else { out.raw(&self.to_le_bytes()) }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let width = Width::get(input)?;
        let data = input.raw(usize::from(width.bits().div_ceil(8)))?;
        let unused = width.bits() % 8;
        if unused != 0 && data[data.len() - 1] >> unused != 0 { return Err(ProtocolError::InvalidValue); }
        Ok(Self::from_le_bytes(width, data))
    }
}

impl Wire for ImageDigest {
    fn put(&self, out: &mut Encoder) -> Result<()> { out.raw(&self.0) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok(Self(input.raw(20)?.try_into().expect("fixed length"))) }
}

impl Wire for AddrSpan {
    fn put(&self, out: &mut Encoder) -> Result<()> { self.start.put(out)?; self.len.put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok(Self { start: u64::get(input)?, len: u64::get(input)? }) }
}

impl<T: Wire> Wire for Option<T> {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        self.is_some().put(out)?;
        if let Some(value) = self { value.put(out)?; }
        Ok(())
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { bool::get(input)?.then(|| T::get(input)).transpose() }
}

fn put_slice<T: Wire>(slice: &[T], out: &mut Encoder) -> Result<()> {
    let len = u32::try_from(slice.len()).map_err(|_| ProtocolError::Oversized(slice.len() as u64))?;
    len.put(out)?;
    T::put_slice(slice, out)
}

impl<T: Wire> Wire for Vec<T> {
    fn put(&self, out: &mut Encoder) -> Result<()> { put_slice(self, out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { let len = input.count()?; T::get_vec(input, len) }
}

impl<A: Wire, B: Wire> Wire for (A, B) {
    fn put(&self, out: &mut Encoder) -> Result<()> { self.0.put(out)?; self.1.put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok((A::get(input)?, B::get(input)?)) }
}

impl<T: Wire> Wire for BTreeMap<RegId, T> {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        (self.len() as u32).put(out)?;
        // Native RegId ordering is not the ABI's x86 wire ordering.
        let mut rows = self.iter().map(|(&reg, val)| Ok((wire_register(out.arch, reg)?, val))).collect::<Result<Vec<_>>>()?;
        rows.sort_unstable_by_key(|row| row.0);
        for (reg, value) in rows { reg.put(out)?; value.put(out)?; }
        Ok(())
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let count = input.count()?;
        let mut last = None;
        let mut map = BTreeMap::new();
        for _ in 0..count {
            let id = u16::get(input)?;
            if last.is_some_and(|last| last >= id) { return Err(ProtocolError::InvalidValue); }
            last = Some(id);
            let reg = native_register(input.arch, id)?;
            map.insert(reg, T::get(input)?);
        }
        Ok(map)
    }
}

const X86: [RegId; 18] = [RegId(0), RegId(3), RegId(1), RegId(2), RegId(6), RegId(7), RegId(5), RegId(4), RegId(8), RegId(9), RegId(10), RegId(11), RegId(12), RegId(13), RegId(14), RegId(15), arch_x86::RIP, X86_RFLAGS];

pub fn wire_register(arch: Arch, reg: RegId) -> Result<u16> {
    if arch == Arch::X86_64 && let Some(index) = X86.iter().position(|&id| id == reg) { return Ok(index as u16); }
    arch.lifter().register(reg).map(|_| if arch == Arch::X86_64 { 0x8000 | reg.0 } else { reg.0 }).ok_or(ProtocolError::InvalidValue)
}

pub fn native_register(arch: Arch, id: u16) -> Result<RegId> {
    let reg = if arch == Arch::X86_64 {
        if let Some(&reg) = X86.get(usize::from(id)) { return Ok(reg); }
        let reg = RegId(id & 0x7fff);
        if id & 0x8000 == 0 || X86.contains(&reg) { return Err(ProtocolError::InvalidValue); }
        reg
    } else { RegId(id) };
    arch.lifter().register(reg).map(|_| reg).ok_or(ProtocolError::InvalidValue)
}

impl Wire for RegId {
    fn put(&self, out: &mut Encoder) -> Result<()> { wire_register(out.arch, *self)?.put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { native_register(input.arch, u16::get(input)?) }
}

impl Wire for MemoryMap {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        let rows = self.segments();
        let count = u32::try_from(rows.len()).map_err(|_| ProtocolError::Oversized(rows.len() as u64))?;
        count.put(out)?;
        for (addr, segment) in rows { addr.put(out)?; segment.writable.put(out)?; segment.bytes.put(out)?; }
        Ok(())
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let count = input.count()?;
        let mut last = None;
        let mut map = MemoryMap::default();
        for _ in 0..count {
            let addr = u64::get(input)?;
            let writable = bool::get(input)?;
            let bytes = Vec::<u8>::get(input)?;
            if bytes.is_empty() || last.is_some_and(|(end, prior)| end > addr || end == addr && prior == writable) { return Err(ProtocolError::InvalidValue); }
            last = Some((addr.checked_add(bytes.len() as u64).ok_or(ProtocolError::InvalidValue)?, writable));
            map.insert(addr, bytes, writable).map_err(|_| ProtocolError::InvalidValue)?;
        }
        Ok(map)
    }
}
