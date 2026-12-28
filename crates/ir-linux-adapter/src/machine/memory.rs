use std::collections::{BTreeMap, BTreeSet};

use iced_x86::{Decoder, DecoderOptions, Instruction};
use ir_protocol::{AddrSpan, MAX_MEM_SEGMENTS, MemoryMap, RuntimeError, StateDelta, TransferKind};

use super::{Result, Tracee, image::{Backing, Image, Mapping}};

const INT3: u8 = 0xcc;
const MAX_INSTRUCTION: usize = 15;

#[derive(Clone, Copy)]
struct Breakpoint {
    byte: u8,
    backing: Backing,
    identity: Option<(u64, u64)>,
    refs: usize,
    transfers: usize,
    inst_len: u64,
    protected_len: u64,
}

#[derive(Default)]
pub(super) struct Memory {
    pub dynamic: Option<super::dynamic::Mappings>,
    points: BTreeMap<u64, Breakpoint>,
    maps: Option<Vec<Mapping>>,
}

impl Memory {
    pub fn new(dynamic: Option<super::dynamic::Mappings>) -> Self {
        Self { dynamic, ..Self::default() }
    }

    // V8 has only the procfs tuple. V9 must also own this exact physical
    // byte: MAP_FIXED can recreate the same tuple with a fresh lifetime.
    fn owns(&self, pc: u64, point: &Breakpoint) -> bool {
        match &self.dynamic {
            None => true,
            Some(maps) => point.identity.is_some() && point.identity == maps.byte_identity(pc),
        }
    }

    pub fn invalidate_maps(&mut self) { self.maps = None; }

    pub fn mappings(&mut self, child: &Tracee) -> Result<&[Mapping]> {
        if self.maps.is_none() { self.maps = Some(Mapping::all(child)?); }
        Ok(self.maps.as_deref().expect("loaded mappings"))
    }

    pub fn read_overlay(&self, child: &Tracee, start: u64, data: &mut [u8]) -> usize {
        self.read(child, start, data)
    }

    pub fn armed(&self, pc: u64) -> bool {
        self.points.get(&pc).is_some_and(|point| self.owns(pc, point))
    }

    pub fn breakpoint_addrs(&self) -> impl Iterator<Item = u64> + '_ {
        self.points.iter().filter_map(|(&pc, point)| self.owns(pc, point).then_some(pc))
    }

    pub fn arm(
        &mut self,
        child: &Tracee,
        image: &Image,
        observed: &BTreeSet<u64>,
        pc: u64,
        transfer_len: Option<u64>,
        require_boundary: bool,
    ) -> Result<()> {
        if !image.executable(pc) { return Err(RuntimeError::InvalidProbe); }
        let backing = Mapping::patch_site(self.mappings(child)?, pc).ok_or(RuntimeError::InvalidProbe)?;
        let identity = self.dynamic.as_ref()
            .map(|maps| maps.byte_identity(pc).ok_or(RuntimeError::InvalidProbe)).transpose()?;
        let mut byte = [0];
        if child.read(pc, &mut byte) != 1 { return Err(RuntimeError::InvalidProbe); }
        if let Some(point) = self.points.get_mut(&pc) {
            if point.identity != identity || point.backing != backing || byte[0] != INT3 {
                return Err(RuntimeError::RemoteIo);
            }
            if let Some(len) = transfer_len {
                if point.inst_len != len { return Err(RuntimeError::InvalidProbe); }
                point.transfers += 1;
            }
            point.refs += 1;
        } else {
            if byte[0] == INT3 { return Err(RuntimeError::InvalidProbe); }
            if require_boundary && !image.is_established_boundary(child, self, observed, pc) {
                return Err(RuntimeError::InvalidProbe);
            }
            // Decode the full instruction through the original-byte overlay so
            // invalid/truncated encodings and intersecting spans are rejected.
            let mut inst_bytes = [0u8; MAX_INSTRUCTION];
            let n = self.read(child, pc, &mut inst_bytes);
            if n == 0 { return Err(RuntimeError::InvalidProbe); }
            let inst = Decoder::with_ip(64, &inst_bytes[..n], pc, DecoderOptions::NONE).decode();
            if inst.is_invalid() || inst.len() == 0 || inst.len() > n {
                return Err(RuntimeError::InvalidProbe);
            }
            let inst_len = inst.len() as u64;
            if let Some(len) = transfer_len && len != inst_len {
                return Err(RuntimeError::InvalidProbe);
            }
            let cand_end = pc.checked_add(inst_len).ok_or(RuntimeError::InvalidProbe)?;
            // Reject any instruction whose bytes cross out of private executable mappings.
            let maps = self.mappings(child)?;
            if Mapping::patch_site(maps, cand_end - 1).is_none() {
                return Err(RuntimeError::InvalidProbe);
            }
            // Reject overlapping instruction spans in either installation order.
            let scan_lo = pc.saturating_sub(MAX_INSTRUCTION as u64 - 1);
            for (&other_pc, other) in self.points.range(scan_lo..cand_end) {
                let other_end = other_pc.saturating_add(other.inst_len);
                if other_pc < cand_end && pc < other_end {
                    return Err(RuntimeError::InvalidProbe);
                }
            }
            child.patch(pc, byte[0], INT3)?;
            self.points.insert(pc, Breakpoint {
                byte: byte[0],
                backing,
                identity,
                refs: 1,
                transfers: usize::from(transfer_len.is_some()),
                inst_len,
                protected_len: inst_len,
            });
        }
        Ok(())
    }

    pub fn patch(&mut self, child: &Tracee, pc: u64, armed: bool) -> Result<()> {
        let point = self.points[&pc];
        // Mappings are invalidated on every resume. Never write into a
        // replacement mapping, or overwrite a byte the guest changed.
        if !self.owns(pc, &point) || Mapping::patch_site(self.mappings(child)?, pc) != Some(point.backing) {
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
            // Keep full instruction span protected until the last probe at `pc` is removed.
        } else {
            if live && self.armed(pc) { self.patch(child, pc, false)?; }
            self.points.remove(&pc);
        }
        Ok(())
    }

    fn read(&self, child: &Tracee, start: u64, data: &mut [u8]) -> usize {
        let n = child.read(start, data);
        for (&pc, point) in self.points.range(start..start.saturating_add(n as u64)) {
            if self.owns(pc, point) { data[(pc - start) as usize] = point.byte; }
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

    pub fn code_bytes(&self, child: &Tracee, span: AddrSpan) -> Result<Vec<u8>> {
        let mut bytes = vec![0; span.len as usize];
        if child.read(span.start, &mut bytes) != bytes.len() {
            return Err(RuntimeError::MissingMemorySpan(span));
        }
        // Never substitute saved instruction bytes for a breakpoint the
        // guest has overwritten or whose private VMA has been replaced.
        let mut maps = None;
        for (&pc, point) in self.points.range(span.start..span.start + span.len) {
            if !self.owns(pc, point) { continue; }
            let slot = &mut bytes[(pc - span.start) as usize];
            if maps.is_none() { maps = Some(Mapping::all(child)?); }
            if *slot != INT3 || Mapping::patch_site(maps.as_deref().expect("loaded maps"), pc) != Some(point.backing) {
                return Err(RuntimeError::MissingMemorySpan(span));
            }
            *slot = point.byte;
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
        visit(maps, span, |part, writable, _private| {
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
                if protected.overlaps(span) && self.owns(pc, point) { return Err(RuntimeError::ReadOnlyMemory(protected)); }
            }
            visit(self.mappings(child)?, span, |part, writable, private| {
                // Refuse non-writable and MAP_SHARED mappings: live mutation
                // must never persist edits into shared host files.
                if !writable || !private { return Err(RuntimeError::ReadOnlyMemory(part)); }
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

fn visit(maps: &[Mapping], span: AddrSpan, mut f: impl FnMut(AddrSpan, bool, bool) -> Result<()>) -> Result<()> {
    let end = span.start + span.len;
    let mut pos = span.start;
    for map in &maps[maps.partition_point(|m| m.end <= pos)..] {
        let next = map.end.min(end);
        if pos < map.start || !map.readable {
            let stop = if pos < map.start { map.start.min(end) } else { next };
            return Err(RuntimeError::MissingMemorySpan(AddrSpan { start: pos, len: stop - pos }));
        }
        f(AddrSpan { start: pos, len: next - pos }, map.writable, map.private)?;
        pos = next;
        if pos == end { return Ok(()); }
    }
    Err(RuntimeError::MissingMemorySpan(AddrSpan { start: pos, len: end - pos }))
}
