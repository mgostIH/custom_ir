use std::collections::BTreeMap;

use ir_core::ast::{Bits, RegId, Width};

use arch_common::MachineTarget;
use arch_common::registers::x86::{FLAGS, RFLAGS};
use crate::{AddrSpan, ImageDigest, MAX_SNAPSHOT_BYTES, MemoryMap, Placement, ProtocolError};

use super::{MAX_FRAME_BYTES, MAX_MEM_SEGMENTS, MAX_REGS_PER_MAP};

pub(super) type Result<T, E = ProtocolError> = std::result::Result<T, E>;

pub(super) struct Encoder {
    pub bytes: Vec<u8>,
    pub arch: MachineTarget,
    heap_left: usize,
}

const DECODED_HEAP: usize = MAX_FRAME_BYTES * 3;

impl Encoder {
    pub fn new(arch: MachineTarget) -> Self { Self { bytes: Vec::new(), arch, heap_left: DECODED_HEAP } }

    pub fn charge(&mut self, bytes: usize) -> Result<()> {
        self.heap_left = self.heap_left.checked_sub(bytes).ok_or(ProtocolError::Oversized(bytes as u64))?;
        Ok(())
    }

    pub fn mark(&self) -> (usize, usize) { (self.bytes.len(), self.heap_left) }

    pub fn rewind(&mut self, (len, heap_left): (usize, usize)) {
        self.bytes.truncate(len);
        self.heap_left = heap_left;
    }

    pub fn raw(&mut self, data: &[u8]) -> Result<()> {
        let len = self.bytes.len() + data.len();
        if len > MAX_FRAME_BYTES + 1 { return Err(ProtocolError::Oversized((len - 1) as u64)); }
        self.bytes.extend_from_slice(data);
        Ok(())
    }
}

pub(super) struct Decoder<'a> {
    pub bytes: &'a [u8],
    pub arch: MachineTarget,
    pub placement: Option<&'a Placement>,
    heap_left: usize,
}

impl<'a> Decoder<'a> {
    pub fn new(bytes: &'a [u8], arch: MachineTarget, placement: Option<&'a Placement>) -> Self {
        Self { bytes, arch, placement, heap_left: DECODED_HEAP }
    }

    fn charge(&mut self, bytes: usize) -> Result<()> {
        self.heap_left = self.heap_left.checked_sub(bytes).ok_or(ProtocolError::Oversized(bytes as u64))?;
        Ok(())
    }
}

impl<'a> Decoder<'a> {
    pub fn raw(&mut self, len: usize) -> Result<&'a [u8]> {
        let (head, tail) = self.bytes.split_at_checked(len).ok_or(ProtocolError::Truncated)?;
        self.bytes = tail;
        Ok(head)
    }

    pub fn blob(&mut self, max: usize) -> Result<Vec<u8>> {
        let count = self.count(max, 1)?;
        Ok(self.raw(count)?.to_vec())
    }

    fn count(&mut self, max: usize, element_size: usize) -> Result<usize> {
        let count = u32::get(self)? as usize;
        if count > max { return Err(ProtocolError::Oversized(count as u64)); }
        if count > self.bytes.len() { return Err(ProtocolError::Truncated); }
        self.charge(count.saturating_mul(element_size))?;
        Ok(count)
    }
}

pub(super) trait Wire: Sized {
    const MAX_ELEMENTS: usize = 4096;
    fn put(&self, out: &mut Encoder) -> Result<()>;
    fn get(input: &mut Decoder<'_>) -> Result<Self>;
    fn get_tag(_tag: u8, _input: &mut Decoder<'_>) -> Result<Self> { Err(ProtocolError::InvalidValue) }
    fn known_tag(_tag: u8) -> bool { false }

    fn put_slice(slice: &[Self], out: &mut Encoder) -> Result<()> {
        for item in slice { item.put(out)?; }
        Ok(())
    }
    fn get_vec(input: &mut Decoder<'_>, count: usize) -> Result<Vec<Self>> {
        let mut vec = Vec::with_capacity(count);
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
    const MAX_ELEMENTS: usize = MAX_FRAME_BYTES;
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
        else {
            out.charge(usize::from(width.bits().div_ceil(8)).next_multiple_of(8))?;
            out.raw(&self.to_le_bytes())
        }
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let width = Width::get(input)?;
        let len = usize::from(width.bits().div_ceil(8));
        if len > 8 { input.charge(len.next_multiple_of(8))?; }
        let data = input.raw(len)?;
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
    if slice.len() > T::MAX_ELEMENTS { return Err(ProtocolError::Oversized(slice.len() as u64)); }
    let len = slice.len() as u32;
    out.charge(slice.len().saturating_mul(size_of::<T>()))?;
    len.put(out)?;
    T::put_slice(slice, out)
}

impl<T: Wire> Wire for Vec<T> {
    fn put(&self, out: &mut Encoder) -> Result<()> { put_slice(self, out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { let len = input.count(T::MAX_ELEMENTS, size_of::<T>())?; T::get_vec(input, len) }
}

impl<A: Wire, B: Wire> Wire for (A, B) {
    fn put(&self, out: &mut Encoder) -> Result<()> { self.0.put(out)?; self.1.put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { Ok((A::get(input)?, B::get(input)?)) }
}

trait RegisterValue: Wire {
    fn validate(arch: MachineTarget, regs: &BTreeMap<RegId, Self>) -> Result<()>;
}

impl RegisterValue for Bits {
    fn validate(arch: MachineTarget, regs: &BTreeMap<RegId, Self>) -> Result<()> {
        crate::contract::validate_regs(arch, regs).map_err(|_| ProtocolError::InvalidValue)
    }
}

impl RegisterValue for u64 {
    fn validate(arch: MachineTarget, regs: &BTreeMap<RegId, Self>) -> Result<()> {
        if regs.is_empty() || regs.iter().any(|(&reg, &value)| {
            arch.bank().width(reg).is_none_or(|w| w.bits() > 64 || w.bits() < 64 && value >> w.bits() != 0)
        }) || arch.profile().isa() == arch_common::Isa::X86_64 && regs.get(&RFLAGS).is_some_and(|flags| {
            FLAGS.iter().any(|&(reg, bit)| regs.get(&reg).is_some_and(|v| *v != (flags >> bit & 1)))
        }) {
            return Err(ProtocolError::InvalidValue);
        }
        Ok(())
    }
}

impl<T: RegisterValue> Wire for BTreeMap<RegId, T> {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        if self.len() > MAX_REGS_PER_MAP { return Err(ProtocolError::Oversized(self.len() as u64)); }
        T::validate(out.arch, self)?;
        out.charge(self.len().saturating_mul(size_of::<(RegId, T)>() * 2))?;
        (self.len() as u32).put(out)?;
        // Native RegId ordering is not the ABI's x86 wire ordering.
        let mut rows = self.iter().map(|(&reg, val)| Ok((wire_register(out.arch, reg)?, val))).collect::<Result<Vec<_>>>()?;
        rows.sort_unstable_by_key(|row| row.0);
        for (reg, value) in rows { reg.put(out)?; value.put(out)?; }
        Ok(())
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let count = input.count(MAX_REGS_PER_MAP, size_of::<(RegId, T)>() * 2)?;
        let mut last = None;
        let mut map = BTreeMap::new();
        for _ in 0..count {
            let id = u16::get(input)?;
            if last.is_some_and(|last| last >= id) { return Err(ProtocolError::InvalidValue); }
            last = Some(id);
            let reg = native_register(input.arch, id)?;
            map.insert(reg, T::get(input)?);
        }
        T::validate(input.arch, &map)?;
        Ok(map)
    }
}

impl Wire for BTreeMap<u32, u64> {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        if self.len() > Self::MAX_ELEMENTS { return Err(ProtocolError::Oversized(self.len() as u64)); }
        out.charge(self.len().saturating_mul(size_of::<(u32, u64)>() * 2))?;
        (self.len() as u32).put(out)?;
        for (&port, &value) in self {
            port.put(out)?;
            value.put(out)?;
        }
        Ok(())
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let count = input.count(Self::MAX_ELEMENTS, size_of::<(u32, u64)>() * 2)?;
        let mut last = None;
        let mut map = BTreeMap::new();
        for _ in 0..count {
            let port = u32::get(input)?;
            if last.is_some_and(|last| last >= port) { return Err(ProtocolError::InvalidValue); }
            last = Some(port);
            map.insert(port, u64::get(input)?);
        }
        Ok(map)
    }
}

const X86: [RegId; 18] = [RegId(0), RegId(3), RegId(1), RegId(2), RegId(6), RegId(7), RegId(5), RegId(4), RegId(8), RegId(9), RegId(10), RegId(11), RegId(12), RegId(13), RegId(14), RegId(15), arch_common::registers::x86::RIP, RFLAGS];

const X86_EXTENDED: u16 = 0x8000;

pub fn wire_register(arch: MachineTarget, reg: RegId) -> Result<u16> {
    let id = if arch.profile().isa() == arch_common::Isa::X86_64 {
        // RFLAGS is a dedicated wire index despite its native ID of 0xffff.
        if let Some(index) = X86.iter().position(|&id| id == reg) { return Ok(index as u16); }
        if reg.0 & X86_EXTENDED != 0 { return Err(ProtocolError::InvalidValue); }
        X86_EXTENDED | reg.0
    } else { reg.0 };
    arch.bank().register(reg).map(|_| id).ok_or(ProtocolError::InvalidValue)
}

pub fn native_register(arch: MachineTarget, id: u16) -> Result<RegId> {
    let reg = if arch.profile().isa() == arch_common::Isa::X86_64 {
        if let Some(&reg) = X86.get(usize::from(id)) { return Ok(reg); }
        let reg = RegId(id & !X86_EXTENDED);
        if id & X86_EXTENDED == 0 || X86.contains(&reg) { return Err(ProtocolError::InvalidValue); }
        reg
    } else { RegId(id) };
    arch.bank().register(reg).map(|_| reg).ok_or(ProtocolError::InvalidValue)
}
impl Wire for RegId {
    fn put(&self, out: &mut Encoder) -> Result<()> { wire_register(out.arch, *self)?.put(out) }
    fn get(input: &mut Decoder<'_>) -> Result<Self> { native_register(input.arch, u16::get(input)?) }
}

impl Wire for MemoryMap {
    fn put(&self, out: &mut Encoder) -> Result<()> {
        let rows = self.segments();
        if rows.len() > MAX_MEM_SEGMENTS { return Err(ProtocolError::Oversized(rows.len() as u64)); }
        let bytes = self.segments().map(|(_, seg)| seg.bytes.len() as u64).sum::<u64>();
        if bytes > MAX_SNAPSHOT_BYTES { return Err(ProtocolError::Oversized(bytes)); }
        let count = rows.len() as u32;
        out.charge(rows.len().saturating_mul(size_of::<(u64, crate::MemSegment)>() * 2))?;
        count.put(out)?;
        for (addr, segment) in rows { addr.put(out)?; segment.writable.put(out)?; segment.bytes.put(out)?; }
        Ok(())
    }
    fn get(input: &mut Decoder<'_>) -> Result<Self> {
        let count = input.count(MAX_MEM_SEGMENTS, size_of::<(u64, crate::MemSegment)>() * 2)?;
        let mut available = MAX_SNAPSHOT_BYTES as usize;
        let mut last = None;
        let mut map = MemoryMap::default();
        for _ in 0..count {
            let addr = u64::get(input)?;
            let writable = bool::get(input)?;
            let bytes = input.blob(available)?;
            available -= bytes.len();
            if bytes.is_empty() || last.is_some_and(|(end, prior)| end > addr || end == addr && prior == writable) { return Err(ProtocolError::InvalidValue); }
            last = Some((addr.checked_add(bytes.len() as u64).ok_or(ProtocolError::InvalidValue)?, writable));
            map.insert(addr, bytes, writable).map_err(|_| ProtocolError::InvalidValue)?;
        }
        Ok(map)
    }
}
