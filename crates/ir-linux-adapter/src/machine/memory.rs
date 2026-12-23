use std::collections::BTreeMap;

use iced_x86::{Decoder, DecoderOptions, Instruction};
use ir_protocol::{AddrSpan, MAX_MEM_SEGMENTS, MemoryMap, RuntimeError, StateDelta, TransferKind};

use super::{Result, Tracee, image::{Backing, Image, Mapping}};

const INT3: u8 = 0xcc;
const MAX_INSTRUCTION: usize = 15;

#[derive(Clone, Copy)]
struct Breakpoint {
    byte: u8,
    backing: Backing,
    refs: usize,
    transfers: usize,
    protected_len: u64,
}

#[derive(Default)]
pub(super) struct Memory {
    points: BTreeMap<u64, Breakpoint>,
    maps: Option<Vec<Mapping>>,
}

impl Memory {
    pub fn invalidate_maps(&mut self) { self.maps = None; }

    fn mappings(&mut self, child: &Tracee) -> Result<&[Mapping]> {
        if self.maps.is_none() { self.maps = Some(Mapping::all(child)?); }
        Ok(self.maps.as_deref().expect("loaded mappings"))
    }

    pub fn armed(&self, pc: u64) -> bool { self.points.contains_key(&pc) }

    pub fn breakpoint_addrs(&self) -> impl Iterator<Item = u64> + '_ {
        self.points.keys().copied()
    }

    pub fn arm(&mut self, child: &Tracee, image: &Image, pc: u64, transfer_len: Option<u64>) -> Result<()> {
        if !image.executable(pc) { return Err(RuntimeError::InvalidProbe); }
        let backing = Mapping::patch_site(self.mappings(child)?, pc).ok_or(RuntimeError::InvalidProbe)?;
        let mut byte = [0];
        if child.read(pc, &mut byte) != 1 { return Err(RuntimeError::InvalidProbe); }
        if let Some(point) = self.points.get_mut(&pc) {
            if point.backing != backing || byte[0] != INT3 { return Err(RuntimeError::RemoteIo); }
            if let Some(len) = transfer_len {
                if point.transfers != 0 && point.protected_len != len { return Err(RuntimeError::InvalidProbe); }
                point.protected_len = len;
                point.transfers += 1;
            }
            point.refs += 1;
        } else {
            if byte[0] == INT3 { return Err(RuntimeError::InvalidProbe); }
            child.patch(pc, byte[0], INT3)?;
            self.points.insert(pc, Breakpoint {
                byte: byte[0], backing, refs: 1,
                transfers: usize::from(transfer_len.is_some()), protected_len: transfer_len.unwrap_or(1),
            });
        }
        Ok(())
    }

    pub fn patch(&mut self, child: &Tracee, pc: u64, armed: bool) -> Result<()> {
        let point = self.points[&pc];
        // Mappings are invalidated on every resume. Never write into a
        // replacement mapping, or overwrite a byte the guest changed.
        if Mapping::patch_site(self.mappings(child)?, pc) != Some(point.backing) {
            return Err(RuntimeError::RemoteIo);
        }
        let (expected, byte) = if armed { (point.byte, INT3) } else { (INT3, point.byte) };
        child.patch(pc, expected, byte)?;
        Ok(())
    }

    pub fn remove(&mut self, child: &Tracee, pc: u64, live: bool, transfer: bool) -> Result<()> {
        let point = self.points.get_mut(&pc).expect("installed breakpoint");
        if point.refs > 1 {
            point.refs -= 1;
            point.transfers -= usize::from(transfer);
            if point.transfers == 0 { point.protected_len = 1; }
        } else {
            if live { self.patch(child, pc, false)?; }
            self.points.remove(&pc);
        }
        Ok(())
    }

    fn read(&self, child: &Tracee, start: u64, data: &mut [u8]) -> usize {
        let n = child.read(start, data);
        for (&pc, point) in self.points.range(start..start.saturating_add(n as u64)) {
            data[(pc - start) as usize] = point.byte;
        }
        n
    }

    pub fn watch_bytes(&self, child: &Tracee, span: AddrSpan) -> Result<[u8; 8]> {
        let mut bytes = [0; 8];
        let len = span.len as usize;
        if self.read(child, span.start, &mut bytes[..len]) != len {
            return Err(RuntimeError::MissingMemorySpan(span));
        }
        Ok(bytes)
    }

    pub fn bytes(&self, child: &Tracee, span: AddrSpan) -> Result<Vec<u8>> {
        let mut bytes = vec![0; span.len as usize];
        if self.read(child, span.start, &mut bytes) != bytes.len() {
            return Err(RuntimeError::MissingMemorySpan(span));
        }
        Ok(bytes)
    }

    pub fn decode(&self, child: &Tracee, pc: u64) -> Instruction {
        let mut bytes = [0; MAX_INSTRUCTION];
        let n = self.read(child, pc, &mut bytes);
        Decoder::with_ip(64, &bytes[..n], pc, DecoderOptions::NONE).decode()
    }

    pub fn transfer(&self, child: &Tracee, pc: u64) -> Result<(TransferKind, u64)> {
        let inst = self.decode(child, pc);
        let kind = if inst.is_call_near() { TransferKind::DirectCall }
            else if inst.is_call_near_indirect() { TransferKind::IndirectCall }
            else if inst.is_jmp_near_indirect() { TransferKind::IndirectJump }
            else { return Err(RuntimeError::InvalidProbe); };
        Ok((kind, inst.len() as u64))
    }

    pub fn capture(&mut self, child: &Tracee, target: &mut MemoryMap, span: AddrSpan) -> Result<()> {
        // A readable VMA may extend past EOF. Stage the complete node before
        // inserting even its first page into a readable-prefix snapshot.
        let maps = self.mappings(child)?;
        let mut pieces = Vec::new();
        visit(maps, span, |part, writable| {
            pieces.push((part, writable));
            Ok(())
        })?;
        let mut bytes = self.bytes(child, span)?;
        for (part, writable) in pieces.into_iter().rev() {
            let data = bytes.split_off((part.start - span.start) as usize);
            target.insert(part.start, data, writable)?;
            if target.segments().len() > MAX_MEM_SEGMENTS {
                return Err(RuntimeError::FrameTooLarge(target.segments().len() as u64));
            }
        }
        Ok(())
    }

    pub fn preflight(&mut self, child: &Tracee, delta: &StateDelta) -> Result<()> {
        let mut scratch = [0; 8192];
        for (addr, bytes) in &delta.mem {
            let span = AddrSpan::new(*addr, bytes.len() as u64)?;
            let first = addr.saturating_sub(MAX_INSTRUCTION as u64 - 1);
            for (&pc, point) in self.points.range(first..*addr + span.len) {
                let protected = AddrSpan { start: pc, len: point.protected_len };
                if protected.overlaps(span) { return Err(RuntimeError::ReadOnlyMemory(protected)); }
            }
            visit(self.mappings(child)?, span, |part, writable| {
                if !writable { return Err(RuntimeError::ReadOnlyMemory(part)); }
                let mut pos = part.start;
                let end = pos + part.len;
                while pos < end {
                    let n = scratch.len().min((end - pos) as usize);
                    if child.read(pos, &mut scratch[..n]) != n {
                        return Err(RuntimeError::MissingMemorySpan(part));
                    }
                    pos += n as u64;
                }
                Ok(())
            })?;
        }
        Ok(())
    }
}

fn visit(maps: &[Mapping], span: AddrSpan, mut f: impl FnMut(AddrSpan, bool) -> Result<()>) -> Result<()> {
    let end = span.start + span.len;
    let mut pos = span.start;
    for map in &maps[maps.partition_point(|m| m.end <= pos)..] {
        let next = map.end.min(end);
        if pos < map.start || !map.readable {
            let stop = if pos < map.start { map.start.min(end) } else { next };
            return Err(RuntimeError::MissingMemorySpan(AddrSpan { start: pos, len: stop - pos }));
        }
        f(AddrSpan { start: pos, len: next - pos }, map.writable)?;
        pos = next;
        if pos == end { return Ok(()); }
    }
    Err(RuntimeError::MissingMemorySpan(AddrSpan { start: pos, len: end - pos }))
}
