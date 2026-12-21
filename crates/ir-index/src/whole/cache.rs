//! Run-local canonical artifacts. Only encoded bodies survive cataloging; a
//! region still materializes its IR and value environments just once.

use ir_analysis::CanonicalBody;
use ir_core::{
    ast::{BlockId, ContextId, Function},
    provenance::{Address, Bundle, ExitRole, MachineOrigin, Provenance, Site, SiteOrigin, SourceInst},
    text,
};
use serde::Serialize;
use std::{
    cell::RefCell,
    collections::HashMap,
    fs::File,
    io::{self, Read, Seek, SeekFrom, Write},
    sync::{Arc, Mutex},
};

// Independently cap the scratch space and decoder input for one artifact.
const MAX_ARTIFACT_BYTES: usize = 8 * 1024 * 1024;

std::thread_local! {
    // At most one artifact per SCC worker, freed with the worker.
    static RELOAD_BYTES: RefCell<Vec<u8>> = const { RefCell::new(Vec::new()) };
}

/// Encoded byte budgets for one sweep. An artifact that does not fit is
/// rediscovered through the exact canonical callback when needed.
#[derive(Clone, Copy, Debug)]
pub struct CacheLimits {
    pub memory_bytes: usize,
    pub spool_bytes: usize,
}

impl CacheLimits {
    pub const DISABLED: Self = Self { memory_bytes: 0, spool_bytes: 0 };
}

impl Default for CacheLimits {
    fn default() -> Self {
        Self { memory_bytes: 8 * 1024 * 1024, spool_bytes: 1024 * 1024 * 1024 }
    }
}

#[derive(Default, Serialize)]
pub struct CacheProfile {
    pub memory_hits: usize,
    pub spool_hits: usize,
    /// Nondestructive reads of canonical bodies for exact specialization planning.
    pub planner_memory_hits: usize,
    pub planner_spool_hits: usize,
    pub planner_read_errors: usize,
    /// Callbacks invoked after cataloging, including failed reloads.
    pub reloads: usize,
    /// Successfully stored encoded bytes; disk usage is bounded even when a write fails.
    pub memory_bytes: usize,
    pub spool_bytes: usize,
    pub capacity_rejections: usize,
    pub codec_rejections: usize,
    pub io_errors: usize,
}

/// No bytes is a miss. Once bytes were read, even an undecodable record
/// is evidence of a changed artifact and must reach the admission witness.
#[derive(Debug)]
pub(super) struct Corrupt;
pub(super) type Decoded = Result<Artifact, Corrupt>;

impl CacheProfile {
    fn planner_read(&mut self, stored: &Stored, hit: &Decoded) {
        match (hit, stored) {
            (Ok(_), Stored::Memory(_)) => self.planner_memory_hits += 1,
            (Ok(_), Stored::Spool { .. }) => self.planner_spool_hits += 1,
            (Err(_), _) => self.codec_rejections += 1,
        }
    }
}

pub(super) enum Stored {
    Memory(Box<[u8]>),
    Spool { offset: u64, len: usize },
}

pub(super) struct Cache {
    limits: CacheLimits,
    spool: Option<File>,
    spool_writable: bool,
    scratch: Vec<u8>,
    pub profile: CacheProfile,
    /// Fail this many upcoming planner reads, as an unreadable spool would.
    #[cfg(test)]
    pub planner_faults: usize,
}

impl Cache {
    pub fn finish(self) -> CacheProfile {
        self.profile
    }

    pub fn new(limits: CacheLimits) -> Self {
        Self {
            limits, spool: None, spool_writable: true, scratch: Vec::new(), profile: CacheProfile::default(),
            #[cfg(test)]
            planner_faults: 0,
        }
    }

    /// Whether any store can keep an artifact.
    pub fn enabled(&self) -> bool {
        self.limits.memory_bytes != 0 || self.limits.spool_bytes != 0
    }

    /// The largest artifact any store can still keep.
    fn limit(&self) -> usize {
        let memory_left = self.limits.memory_bytes - self.profile.memory_bytes;
        let spool_left = if self.spool_writable { self.limits.spool_bytes - self.profile.spool_bytes } else { 0 };
        MAX_ARTIFACT_BYTES.min(memory_left.max(spool_left))
    }

    /// The largest artifact any store could ever keep: what encoding ahead of
    /// the in-order store may produce.
    pub fn ahead_limit(&self) -> usize {
        MAX_ARTIFACT_BYTES.min(self.limits.memory_bytes.max(self.limits.spool_bytes))
    }

    pub fn store(&mut self, body: &CanonicalBody, binding: [u8; 32]) -> Option<Stored> {
        if !self.enabled() {
            return None;
        }
        let limit = self.limit();
        self.scratch.clear();
        if let Err(err) = encode(&mut self.scratch, limit, body, binding) {
            self.reject(&err);
            return None;
        }
        self.keep()
    }

    /// Keep an artifact encoded ahead against [`Self::ahead_limit`], within what
    /// the budgets have left now: it fits exactly when encoding against that
    /// limit would have (every provenance site costs at least nine bytes, and
    /// a capped write fails only past the cap).
    pub fn store_encoded(&mut self, encoded: Encoded) -> Option<Stored> {
        if !self.enabled() {
            return None;
        }
        match encoded.0 {
            Ok(bytes) if bytes.len() <= self.limit() => self.scratch = bytes,
            Ok(_) => {
                self.profile.capacity_rejections += 1;
                return None;
            }
            Err(err) => {
                self.reject(&err);
                return None;
            }
        }
        self.keep()
    }

    fn reject(&mut self, err: &io::Error) {
        if matches!(err.kind(), io::ErrorKind::FileTooLarge | io::ErrorKind::OutOfMemory) {
            self.profile.capacity_rejections += 1;
        } else {
            self.profile.codec_rejections += 1;
        }
    }

    /// Keep the encoded artifact in `scratch`, in memory if it fits there.
    fn keep(&mut self) -> Option<Stored> {
        let len = self.scratch.len();
        if len <= self.limits.memory_bytes - self.profile.memory_bytes {
            self.profile.memory_bytes += len;
            return Some(Stored::Memory(std::mem::take(&mut self.scratch).into_boxed_slice()));
        }
        // A partial append can leave a tail, but it cannot overwrite
        // earlier records or exceed the spool budget.
        match self.append() {
            Ok(record) => {
                self.profile.spool_bytes += len;
                Some(record)
            }
            Err(_) => {
                self.profile.io_errors += 1;
                self.spool_writable = false;
                None
            }
        }
    }

    fn append(&mut self) -> io::Result<Stored> {
        let offset = u64::try_from(self.profile.spool_bytes).map_err(|_| io::ErrorKind::FileTooLarge)?;
        if self.spool.is_none() {
            self.spool = Some(tempfile::tempfile()?);
        }
        let file = self.spool.as_mut().ok_or(io::ErrorKind::NotFound)?;
        file.seek(SeekFrom::Start(offset))?;
        file.write_all(&self.scratch)?;
        // A decodable substitution must reach BodyStore for identity checking,
        // never turn into a recoverable miss via a separate spool checksum.
        Ok(Stored::Spool { offset, len: self.scratch.len() })
    }

    /// Only speculative I/O misses defer to the planner's own read.
    pub fn body_ahead(shared: &Mutex<Self>, stored: &Stored, scratch: &mut Vec<u8>) -> Option<Decoded> {
        use super::schedule::lock;
        // Injected faults belong to the planner's own reads.
        #[cfg(test)]
        if lock(shared).planner_faults != 0 {
            return None;
        }
        let body = decode(Self::shared_bytes(shared, stored, scratch)?).ok_or(Corrupt);
        lock(shared).profile.planner_read(stored, &body);
        Some(body)
    }

    fn shared_bytes<'a>(shared: &Mutex<Self>, stored: &'a Stored, scratch: &'a mut Vec<u8>) -> Option<&'a [u8]> {
        match stored {
            Stored::Memory(bytes) => Some(bytes),
            Stored::Spool { offset, len } => {
                // Only seek/read need exclusive access to the spool cursor.
                {
                    let mut cache = super::schedule::lock(shared);
                    let file = cache.spool.as_mut()?;
                    read_spool(file, scratch, *offset, *len).ok()?;
                }
                Some(scratch)
            }
        }
    }

    pub fn body(&mut self, stored: &Stored) -> Option<Decoded> {
        #[cfg(test)]
        if self.planner_faults != 0 {
            self.planner_faults -= 1;
            self.profile.planner_read_errors += 1;
            return None;
        }
        let Some(bytes) = self.bytes(stored) else {
            self.profile.planner_read_errors += 1;
            return None;
        };
        let body = decode(bytes).ok_or(Corrupt);
        self.profile.planner_read(stored, &body);
        Some(body)
    }

    pub fn take(shared: &Mutex<Self>, stored: Stored) -> Option<Decoded> {
        let artifact = RELOAD_BYTES.with_borrow_mut(|scratch| {
            Self::shared_bytes(shared, &stored, scratch).map(|bytes| decode(bytes).ok_or(Corrupt))
        });
        let profile = &mut super::schedule::lock(shared).profile;
        match (&artifact, stored) {
            (Some(Ok(_)), Stored::Memory(_)) => profile.memory_hits += 1,
            (Some(Ok(_)), Stored::Spool { .. }) => profile.spool_hits += 1,
            (Some(Err(_)), _) => profile.codec_rejections += 1,
            (None, _) => profile.io_errors += 1,
        }
        artifact
    }

    fn bytes<'a>(&'a mut self, stored: &'a Stored) -> Option<&'a [u8]> {
        match stored {
            Stored::Memory(bytes) => Some(bytes),
            Stored::Spool { offset, len } => {
                if self.read(*offset, *len).is_err() {
                    self.profile.io_errors += 1;
                    return None;
                }
                Some(&self.scratch)
            }
        }
    }

    fn read(&mut self, offset: u64, len: usize) -> io::Result<()> {
        let file = self.spool.as_mut().ok_or(io::ErrorKind::NotFound)?;
        read_spool(file, &mut self.scratch, offset, len)
    }
}

fn read_spool(file: &mut File, scratch: &mut Vec<u8>, offset: u64, len: usize) -> io::Result<()> {
    if len > scratch.capacity() {
        scratch.try_reserve_exact(len - scratch.len()).map_err(|_| io::ErrorKind::OutOfMemory)?;
    }
    scratch.resize(len, 0);
    file.seek(SeekFrom::Start(offset))?;
    file.read_exact(scratch)
}

/// An artifact encoded before its in-order store (see [`Cache::store_encoded`]),
/// against [`Cache::ahead_limit`].
pub(super) struct Encoded(io::Result<Vec<u8>>);

impl Encoded {
    pub fn new(body: &CanonicalBody, binding: [u8; 32], limit: usize) -> Self {
        let mut bytes = Vec::new();
        Self(encode(&mut bytes, limit, body, binding).map(|()| bytes))
    }

    /// Bytes it holds until stored.
    pub fn bytes(&self) -> usize {
        self.0.as_ref().map_or(0, Vec::len)
    }
}

struct Capped<'a> {
    bytes: &'a mut Vec<u8>,
    limit: usize,
}

impl Write for Capped<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > self.limit - self.bytes.len() {
            return Err(io::ErrorKind::FileTooLarge.into());
        }
        let needed = self.bytes.len() + bytes.len();
        if needed > self.bytes.capacity() {
            let capacity = self.bytes.capacity().saturating_mul(2).max(needed).min(self.limit);
            self.bytes.try_reserve_exact(capacity - self.bytes.len()).map_err(|_| io::ErrorKind::OutOfMemory)?;
        }
        self.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn count(len: usize) -> io::Result<u32> {
    u32::try_from(len).ok().filter(|&n| n != u32::MAX).ok_or(io::ErrorKind::FileTooLarge.into())
}

// The function is mnemonic text with explicit SSA IDs. The source stream is
// length-prefixed binary; a bundle ID introduces its contents only at first use.
fn encode(bytes: &mut Vec<u8>, limit: usize, body: &CanonicalBody, binding: [u8; 32]) -> io::Result<()> {
    let (f, source) = (body.function(), body.provenance());
    let mut out = Capped { bytes, limit };
    out.write_all(&[0; 4])?;
    write!(out, "{f}")?;
    let text_end = out.bytes.len();
    out.bytes[..4].copy_from_slice(&count(text_end - 4)?.to_le_bytes());
    out.write_all(&binding)?;
    {
        out.write_all(&count(source.len())?.to_le_bytes())?;
        if source.len() > (limit - out.bytes.len()) / 9 {
            return Err(io::ErrorKind::FileTooLarge.into());
        }
        let mut bundles = HashMap::new();
        for (&site, bundle) in source {
            let (block, inst) = match site {
                Site::Term(block) => (block, None),
                Site::Inst(block, idx) => (block, Some(idx)),
            };
            out.write_all(&block.0.to_le_bytes())?;
            out.write_all(&[u8::from(inst.is_some())])?;
            if let Some(idx) = inst {
                out.write_all(&u64::try_from(idx).map_err(|_| io::ErrorKind::FileTooLarge)?.to_le_bytes())?;
            }
            let id = count(bundles.len())?;
            let assigned = *bundles.entry(bundle.as_ref()).or_insert(id);
            out.write_all(&assigned.to_le_bytes())?;
            if assigned == id {
                out.write_all(&count(bundle.len())?.to_le_bytes())?;
                for inst in bundle.as_ref() {
                    out.write_all(&inst.address.context.0.to_le_bytes())?;
                    out.write_all(&inst.address.pc.to_le_bytes())?;
                    out.write_all(&count(inst.bytes.len())?.to_le_bytes())?;
                    out.write_all(&inst.bytes)?;
                }
            }
        }
        // Bundle IDs compress equal byte sequences only. Machine identity is
        // encoded independently, including original sites without bytes.
        out.write_all(&count(source.records().count())?.to_le_bytes())?;
        for (site, record) in source.records() {
            let (origin, role) = (record.origin(), record.role());
            let m = origin.machine().ok_or(io::ErrorKind::InvalidData)?;
            for site in [site, m.original_local_site] {
                let (block, index) = match site {
                    Site::Inst(block, i) => (block, count(i)?),
                    Site::Term(block) => (block, u32::MAX),
                };
                out.write_all(&block.0.to_le_bytes())?;
                out.write_all(&index.to_le_bytes())?;
            }
            out.write_all(&m.window_address.context.0.to_le_bytes())?;
            out.write_all(&m.window_address.pc.to_le_bytes())?;
            out.write_all(&m.phase.to_le_bytes())?;
            let tag = match role {
                None => 0, Some(ExitRole::Taken) => 1, Some(ExitRole::Fallthrough) => 2,
                Some(ExitRole::Call) => 3, Some(ExitRole::Resume) => 4, Some(ExitRole::Internal) => 5,
                Some(ExitRole::Dispatch(_)) => 6,
            };
            out.write_all(&[u8::from(matches!(origin, SiteOrigin::Derived(_))), tag])?;
            if let Some(ExitRole::Dispatch(id)) = role { out.write_all(&id.0.to_le_bytes())?; }
        }
    }
    // Never turn a display-only or lossy representation into analysis input.
    let encoded = str::from_utf8(&out.bytes[4..text_end]).map_err(|_| io::ErrorKind::InvalidData)?;
    if !text::parse(encoded).is_ok_and(|decoded| decoded == *f) {
        return Err(io::ErrorKind::InvalidData.into());
    }
    Ok(())
}

fn take_bytes<'a>(input: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (bytes, tail) = input.split_at_checked(n)?;
    *input = tail;
    Some(bytes)
}

fn take_array<const N: usize>(input: &mut &[u8]) -> Option<[u8; N]> {
    let (bytes, tail) = input.split_first_chunk()?;
    *input = tail;
    Some(*bytes)
}

fn take_u32(input: &mut &[u8]) -> Option<u32> {
    Some(u32::from_le_bytes(take_array(input)?))
}

fn take_u64(input: &mut &[u8]) -> Option<u64> {
    Some(u64::from_le_bytes(take_array(input)?))
}

fn take_bundle(input: &mut &[u8]) -> Option<Bundle> {
    let len = take_u32(input)? as usize;
    if len > input.len() / 16 {
        return None;
    }
    let mut bundle = Vec::with_capacity(len);
    for _ in 0..len {
        let context = ContextId(take_u32(input)?);
        let pc = take_u64(input)?;
        let size = take_u32(input)? as usize;
        bundle.push(SourceInst { address: Address { context, pc }, bytes: take_bytes(input, size)?.into() });
    }
    Some(bundle.into())
}

fn body_text<'a>(input: &mut &'a [u8]) -> Option<&'a str> {
    let len = take_u32(input)? as usize;
    str::from_utf8(take_bytes(input, len)?).ok()
}

/// Untrusted until BodyStore rebinds and verifies it against the admission seal.
pub(super) struct Artifact {
    pub function: Function,
    pub source: Provenance,
    pub binding: [u8; 32],
}

fn decode(mut input: &[u8]) -> Option<Artifact> {
    let text = body_text(&mut input)?;
    let binding = take_array(&mut input)?;
    let sites = take_u32(&mut input)?;
    let source = {
        if sites as usize > input.len() / 9 {
            return None;
        }
        let mut source = Provenance::new();
        let mut bundles = Vec::<Bundle>::new();
        for _ in 0..sites {
            let block = BlockId(take_u32(&mut input)?);
            let site = match take_array(&mut input)? {
                [0] => Site::Term(block),
                [1] => Site::Inst(block, take_u64(&mut input)?.try_into().ok()?),
                _ => return None,
            };
            let id = take_u32(&mut input)? as usize;
            if id == bundles.len() {
                bundles.push(take_bundle(&mut input)?);
            }
            if source.insert(site, Arc::clone(bundles.get(id)?)).is_some() {
                return None;
            }
        }
        let records = take_u32(&mut input)? as usize;
        if records > input.len() / 34 { return None; }
        for _ in 0..records {
            let mut site = || {
                let block = BlockId(take_u32(&mut input)?);
                Some(match take_u32(&mut input)? {
                    u32::MAX => Site::Term(block), i => Site::Inst(block, i as usize),
                })
            };
            let at = site()?;
            let original_local_site = site()?;
            let window_address = Address { context: ContextId(take_u32(&mut input)?), pc: take_u64(&mut input)? };
            let machine = MachineOrigin { window_address, original_local_site, phase: take_u32(&mut input)? };
            let [derived, role] = take_array(&mut input)?;
            let origin = match derived {
                0 => SiteOrigin::Original(machine), 1 => SiteOrigin::Derived(machine), _ => return None,
            };
            let role = match role {
                0 => None, 1 => Some(ExitRole::Taken), 2 => Some(ExitRole::Fallthrough),
                3 => Some(ExitRole::Call), 4 => Some(ExitRole::Resume), 5 => Some(ExitRole::Internal),
                6 => Some(ExitRole::Dispatch(BlockId(take_u32(&mut input)?))),
                _ => return None,
            };
            if source.origin(at) != SiteOrigin::Synthetic { return None; }
            match (at, role) {
                (Site::Term(block), role) => source.set_term_origin(block, origin, role),
                (Site::Inst(block, index), None) => source.set_inst_origin(block, index, origin),
                (Site::Inst(..), Some(_)) => return None,
            }
        }
        source
    };
    if !input.is_empty() {
        return None;
    }
    Some(Artifact { function: text::parse(text).ok()?, source, binding })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(f: Function, source: Provenance) -> Result<CanonicalBody, String> {
        CanonicalBody::new(Address { context: ContextId(0), pc: 0 }, f, source).map_err(|e| e.to_string())
    }

    #[test]
    fn corrupt_spool_role_is_not_a_rediscovery_opportunity() -> Result<(), String> {
        use super::super::{BodyStore, Discovery, ReloadError};
        let entry = Address { context: ContextId(0), pc: 0 };
        let mut source = Provenance::new();
        let site = Site::Term(BlockId(0));
        source.set_term_origin(BlockId(0), SiteOrigin::Original(MachineOrigin {
            window_address: entry, original_local_site: site, phase: 0,
        }), Some(ExitRole::Taken));
        let body = unit(text::parse("fn @f() -> () { entry: ret }")?, source)?;
        let found = Discovery::single(Arc::new(body));
        let mut store = BodyStore::admit(entry, &found)?;
        let mut cache = Cache::new(CacheLimits { memory_bytes: 0, spool_bytes: MAX_ARTIFACT_BYTES });
        store.keep(&mut cache, &found.bodies[&entry], None)?;
        let file = cache.spool.as_mut().expect("spooled body");
        file.seek(SeekFrom::End(-1)).map_err(|e| e.to_string())?;
        file.write_all(&[0xff]).map_err(|e| e.to_string())?;
        let mut reload = |_| panic!("corrupt cache was treated as a miss");
        let Err(ReloadError::Integrity(error)) = store.plan(entry, &mut cache, &mut reload) else {
            panic!("planner accepted a corrupt role")
        };
        let cache = Mutex::new(cache);
        assert_eq!(store.ahead(entry, &cache, &mut Vec::new()).err(), Some(error));
        assert!(matches!(store.take(entry, &cache, &mut reload), Err(ReloadError::Integrity(e)) if e == error));
        Ok(())
    }

    #[test]
    fn terminator_origin_without_exit_role_round_trips() -> Result<(), String> {
        let entry = Address { context: ContextId(0), pc: 0x100 };
        let term = Site::Term(BlockId(0));
        let mut source = Provenance::new();
        let origin = SiteOrigin::Original(MachineOrigin {
            window_address: entry, original_local_site: term, phase: 0,
        });
        source.set_term_origin(BlockId(0), origin, None);
        let body = unit(text::parse("fn @f() -> () { entry: ret }")?, source)?;
        let mut buf = Vec::new();
        encode(&mut buf, MAX_ARTIFACT_BYTES, &body, [0u8; 32]).map_err(|e| e.to_string())?;
        let decoded = decode(&buf).expect("terminator origin without role must decode");
        assert_eq!(decoded.source.origin(term), origin);
        assert_eq!(decoded.source.transfer(BlockId(0)), None);
        // Instruction origins still reject any non-None role on decode.
        let mut inst_source = Provenance::new();
        let inst_site = Site::Inst(BlockId(0), 0);
        inst_source.set_inst_origin(BlockId(0), 0, SiteOrigin::Original(MachineOrigin {
            window_address: entry, original_local_site: inst_site, phase: 0,
        }));
        let inst_body = unit(text::parse("fn @g() -> bv32 { entry: %0: bv32 = read_reg[0, bv32]\n  ret %0 }")?, inst_source)?;
        let mut inst_buf = Vec::new();
        encode(&mut inst_buf, MAX_ARTIFACT_BYTES, &inst_body, [0u8; 32]).map_err(|e| e.to_string())?;
        let last = inst_buf.len() - 1;
        inst_buf[last] = 1;
        assert!(decode(&inst_buf).is_none());
        Ok(())
    }

    #[test]
    fn spooled_artifact_preserves_quoted_names_numeric_ids_and_shared_bundles() -> Result<(), String> {
        let f = text::parse(r#"fn @"odd \" ƒ"(%80: bv32) -> bv32 {
            entry:
                %4294967295: bv32 = add %80, 1:bv32
                ret %4294967295
        }"#)?;
        let inst = Site::Inst(BlockId(0), 0);
        let term = Site::Term(BlockId(0));
        let bundle: Bundle = vec![
            SourceInst { address: Address { context: ContextId(3), pc: 0xffff_0000_0000_1234 }, bytes: [0, 0xff].into() },
            SourceInst { address: Address { context: ContextId(1), pc: 0x4321 }, bytes: [4, 3, 2, 1].into() },
        ].into();
        let mut source = Provenance::from([(inst, Arc::clone(&bundle)), (term, bundle)]);
        let machine = MachineOrigin { window_address: source[&term][0].address, original_local_site: term, phase: 0 };
        source.set_term_origin(BlockId(0), SiteOrigin::Derived(machine), Some(ExitRole::Dispatch(BlockId(7))));
        let mut cache = Cache::new(CacheLimits { memory_bytes: 0, spool_bytes: MAX_ARTIFACT_BYTES });
        let admitted = unit(f.clone(), source.clone())?;
        let stored = cache.store(&admitted, [1; 32]).ok_or("expected spool record")?;
        assert_eq!(cache.body(&stored).map(|hit| hit.expect("valid artifact").function), Some(f.clone()));
        assert_eq!(cache.profile.planner_spool_hits, 1);
        assert_eq!(cache.profile.spool_hits, 0);
        let cache = Mutex::new(cache);
        let Artifact { function: body, source: restored, binding } = Cache::take(&cache, stored).ok_or("expected cached artifact")?.expect("valid artifact");
        assert_eq!(binding, [1; 32]);
        assert_eq!(body, f);
        assert_eq!(restored, source);
        assert_eq!(restored[&inst], restored[&term]);
        assert_eq!(super::super::schedule::lock(&cache).profile.spool_hits, 1);
        Ok(())
    }

    fn round_trip(unit: &arch_common::Lifted, window: Address) -> Result<Provenance, String> {
        let mut unit = unit.clone();
        unit.bind_origins(window);
        let input = ir_passes::VerifiedBody::canonical(unit.function, unit.provenance)?;
        let product = ir_passes::canonicalize(input, &ir_passes::ReadOnlyImage::new(&[])?)?;
        let (f, source) = product.transformed.body.into_parts();
        let mut detached = source.clone();
        for (&site, bytes) in &source {
            detached.insert(site, Arc::from(bytes.to_vec()));
        }
        assert_eq!(source, detached);
        let mut cache = Cache::new(CacheLimits { memory_bytes: 0, spool_bytes: MAX_ARTIFACT_BYTES });
        let admitted = CanonicalBody::new(window, f, detached).map_err(|e| e.to_string())?;
        let stored = cache.store(&admitted, [2; 32]).ok_or("expected spool record")?;
        let hit = Cache::take(&Mutex::new(cache), stored).ok_or("expected cached artifact")?.expect("valid artifact");
        let restored = admitted.seal().restore(hit.function, hit.source).map_err(|e| e.to_string())?;
        assert_eq!(admitted.id(), restored.id());
        let (_, restored) = restored.into_parts();
        assert_eq!(restored, source);
        Ok(restored)
    }

    #[test]
    fn byte_identical_siblings_keep_distinct_transfers_through_compaction_and_spooling() -> Result<(), String> {
        use arch_common::{Exits, Lifted, Transfer};
        let address = Address { context: ContextId(3), pc: 0x1000 };
        let f = text::parse("fn @siblings(%p: bv1, %target: bv64) -> () {
            entry: br_if %p, taken, skipped
            taken: indirect_jump 3:bv32, %target
            skipped: indirect_jump 3:bv32, 0x1008:bv64
        }")?;
        let bytes: Bundle = vec![SourceInst { address, bytes: [0; 4].into() }].into();
        let source = Provenance::from([(Site::Term(BlockId(1)), bytes.clone()), (Site::Term(BlockId(2)), bytes)]);
        let unit = Lifted::new(f, source, 4).with_exits(Exits::new(Transfer::Jump, [Some(BlockId(2)), None]));
        let restored = round_trip(&unit, address)?;
        let taken = restored.transfer(BlockId(1)).ok_or("lost computed exit")?;
        let skipped = restored.transfer(BlockId(2)).ok_or("lost fallthrough exit")?;
        assert_eq!(taken.exit_role, ExitRole::Taken);
        assert_eq!(skipped.exit_role, ExitRole::Fallthrough);
        assert_ne!(taken.machine.original_local_site, skipped.machine.original_local_site);
        Ok(())
    }

    #[test]
    fn delayed_branch_to_resume_and_fused_thumb_call_retain_machine_roles() -> Result<(), String> {
        use arch_common::{Lifter, Window, registers::{gba::THUMB, mips::MIPS}};
        let address = Address { context: MIPS, pc: 0x1000 };
        // beq a0,a1,+1 targets the sequential PC; addiu t0,t0,1 in its delay slot.
        let unit = arch_mips::Vr4300.lift(Window { address, bytes: &[0x10,0x85,0,1, 0x25,8,0,1] })?;
        let source = round_trip(&unit, address)?;
        for exit in [ExitRole::Taken, ExitRole::Fallthrough] {
            assert!(source.records().any(|(_, rec)| rec.role() == Some(exit)), "missing {exit:?}");
        }
        let address = Address { context: THUMB, pc: 0x0800_0000 };
        let unit = arch_gba::Gba.lift(Window { address, bytes: &[0,0xf0,8,0xf8] })?;
        let source = round_trip(&unit, address)?;
        let (site, rec) = source.records().find(|(_, rec)| rec.role() == Some(ExitRole::Call)).ok_or("lost fused call")?;
        assert_eq!(rec.origin().machine().ok_or("missing call origin")?.window_address, address);
        assert_eq!(source[&site].len(), 2);
        Ok(())
    }

    #[test]
    fn append_after_reading_earlier_spool_record_preserves_all_records() -> Result<(), String> {
        let a = text::parse("fn @a() -> () { entry: ret }")?;
        let b = text::parse("fn @b() -> () { entry: ret }")?;
        let c = text::parse("fn @c() -> () { entry: ret }")?;
        let mut cache = Cache::new(CacheLimits { memory_bytes: 0, spool_bytes: MAX_ARTIFACT_BYTES });
        let [a, b, c] = [unit(a, Provenance::new())?, unit(b, Provenance::new())?, unit(c, Provenance::new())?];
        let stored_a = cache.store(&a, [1; 32]).ok_or("expected spool record A")?;
        let stored_b = cache.store(&b, [2; 32]).ok_or("expected spool record B")?;
        assert_eq!(cache.body(&stored_a).as_ref().map(|hit| &hit.as_ref().expect("valid artifact").function), Some(a.function()));
        let stored_c = cache.store(&c, [3; 32]).ok_or("expected spool record C")?;
        let cache = Mutex::new(cache);
        for (stored, original) in [(stored_a, a), (stored_b, b), (stored_c, c)] {
            let hit = Cache::take(&cache, stored).ok_or("missing spool record")?.expect("valid artifact");
            assert_eq!(hit.function, *original.function());
            assert_eq!(hit.source, *original.provenance());
        }
        Ok(())
    }

    #[test]
    fn full_or_unreadable_spool_is_not_an_analysis_artifact() -> Result<(), String> {
        let f = text::parse("fn @empty() -> () { entry: ret }")?;
        let mut bytes = Vec::new();
        let body = unit(f, Provenance::new())?;
        encode(&mut bytes, MAX_ARTIFACT_BYTES, &body, [0; 32]).map_err(|e| e.to_string())?;
        let mut cache = Cache::new(CacheLimits { memory_bytes: 0, spool_bytes: bytes.len() });
        let stored = cache.store(&body, [0; 32]).ok_or("expected spool record")?;
        assert!(cache.store(&body, [0; 32]).is_none());
        assert_eq!(cache.profile.capacity_rejections, 1);
        cache.spool.as_ref().ok_or("missing spool")?.set_len(0).map_err(|e| e.to_string())?;
        assert!(cache.body(&stored).is_none());
        assert_eq!(cache.profile.planner_read_errors, 1);
        let shared = Mutex::new(cache);
        assert!(Cache::take(&shared, stored).is_none());
        let cache = super::super::schedule::lock(&shared);
        assert_eq!(cache.profile.io_errors, 2);
        assert_eq!(cache.profile.spool_hits, 0);
        Ok(())
    }
}
