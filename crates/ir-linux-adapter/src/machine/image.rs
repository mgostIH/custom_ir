use std::{collections::{BTreeMap, BTreeSet, VecDeque}, ffi::OsString, fs::{self, File}, io::{Read, Seek, SeekFrom}, os::unix::{ffi::OsStringExt, fs::MetadataExt}, path::PathBuf};

use iced_x86::{Decoder, DecoderOptions, FlowControl};
use ir_protocol::{AddrSpan, Address, MachineTarget, Coord, ImageContract, ImageDigest, LoadedObject, ObjectId, Placement, RuntimeError, TargetAddr};
use object::{LittleEndian as Le, Object, ObjectSection, ObjectSymbol, elf, read::elf::{ElfFile64, FileHeader, ProgramHeader, SectionHeader}};

use super::{Result, Tracee, memory::Memory};

const MAX_OBJECT_BYTES: u64 = 128 * 1024 * 1024;
const MAX_ELF_HEADER_BYTES: usize = 64 * 1024;

pub(super) type FileId = ((u32, u32), u64);
type ObjectKey = (FileId, u64);

fn dev_major_minor(dev: u64) -> (u32, u32) {
    let major = ((dev >> 8) & 0xfff) | ((dev >> 32) & !0xfff);
    let minor = (dev & 0xff) | ((dev >> 12) & !0xff);
    (major as u32, minor as u32)
}

fn unescape_maps_path(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len());
    let mut i = 0;
    while i < raw.len() {
        if raw[i] == b'\\' && i + 3 < raw.len() {
            let octal = &raw[i + 1..i + 4];
            if octal.iter().all(|b| (b'0'..=b'7').contains(b)) {
                let value = ((octal[0] - b'0') << 6) | ((octal[1] - b'0') << 3) | (octal[2] - b'0');
                out.push(value);
                i += 4;
                continue;
            }
        }
        out.push(raw[i]);
        i += 1;
    }
    out
}

fn next_field(bytes: &[u8]) -> Option<(&[u8], &[u8])> {
    let start = bytes.iter().position(|b| !b.is_ascii_whitespace())?;
    let rest = &bytes[start..];
    match rest.iter().position(|b| b.is_ascii_whitespace()) {
        Some(len) => Some((&rest[..len], &rest[len..])),
        None => Some((rest, &[])),
    }
}

#[derive(Clone, Copy, PartialEq)]
pub(super) struct Backing {
    device: (u32, u32),
    inode: u64,
    offset: u64,
}

pub(super) struct Mapping {
    pub start: u64,
    pub end: u64,
    pub readable: bool,
    pub writable: bool,
    executable: bool,
    pub private: bool,
    backing: Backing,
    pathname: Option<PathBuf>,
    deleted: bool,
}

impl Mapping {
    pub(super) fn parse(line: &[u8]) -> Option<Self> {
        let (addr, rest) = next_field(line)?;
        let (perms, rest) = next_field(rest)?;
        let (offset_bytes, rest) = next_field(rest)?;
        let (dev_bytes, rest) = next_field(rest)?;
        let (inode_bytes, rest) = next_field(rest)?;
        let (start, end) = std::str::from_utf8(addr).ok()?.split_once('-')?;
        let offset = u64::from_str_radix(std::str::from_utf8(offset_bytes).ok()?, 16).ok()?;
        let (major, minor) = std::str::from_utf8(dev_bytes).ok()?.split_once(':')?;
        let device = (u32::from_str_radix(major, 16).ok()?, u32::from_str_radix(minor, 16).ok()?);
        let inode = std::str::from_utf8(inode_bytes).ok()?.parse().ok()?;
        let tail_start = rest.iter().position(|b| !b.is_ascii_whitespace());
        let (pathname, deleted) = match tail_start {
            None => (None, false),
            Some(pos) => {
                let raw = &rest[pos..];
                if let Some(stripped) = raw.strip_suffix(b" (deleted)") {
                    let unescaped = unescape_maps_path(stripped);
                    (Some(PathBuf::from(OsString::from_vec(unescaped))), true)
                } else {
                    let unescaped = unescape_maps_path(raw);
                    (Some(PathBuf::from(OsString::from_vec(unescaped))), false)
                }
            }
        };
        let start = u64::from_str_radix(start, 16).ok()?;
        let end = u64::from_str_radix(end, 16).ok()?;
        if start >= end {
            return None;
        }
        Some(Self {
            start,
            end,
            readable: *perms.first()? == b'r',
            writable: *perms.get(1)? == b'w',
            executable: *perms.get(2)? == b'x',
            private: perms.get(3) == Some(&b'p'),
            backing: Backing { device, inode, offset },
            pathname,
            deleted,
        })
    }

    pub fn file_id(&self) -> Option<FileId> {
        (self.backing.inode != 0).then_some((self.backing.device, self.backing.inode))
    }

    pub fn file_offset(&self) -> u64 { self.backing.offset }

    pub fn is_heap(&self) -> bool {
        self.pathname.as_deref() == Some(std::path::Path::new("[heap]"))
    }

    pub fn permissions(&self) -> ir_protocol::MappingPermissions {
        let bits = u8::from(self.readable) | (u8::from(self.writable) << 1) | (u8::from(self.executable) << 2);
        ir_protocol::MappingPermissions::from_bits(bits).expect("rwx bits")
    }

    fn at(&self, pc: u64) -> Option<Backing> {
        if !(self.start..self.end).contains(&pc) { return None; }
        let offset = self.backing.offset.checked_add(pc - self.start)?;
        Some(Backing { offset, ..self.backing })
    }

    pub fn patch_site(maps: &[Self], pc: u64) -> Option<Backing> {
        maps.iter().filter(|m| m.private && m.executable).find_map(|m| m.at(pc))
    }

    pub fn all(child: &Tracee) -> Result<Vec<Self>> {
        let data = fs::read(child.proc("maps"))?;
        data.split(|&b| b == b'\n')
            .filter(|line| !line.is_empty())
            .map(|line| Self::parse(line).ok_or(RuntimeError::RemoteIo))
            .collect()
    }
}

#[derive(Clone)]
struct ActiveObject {
    object: LoadedObject,
    mappings: Vec<(u64, u64, Backing)>,
}

pub(super) struct ObjectRefresh {
    pub added: Vec<LoadedObject>,
    next_active: BTreeMap<ObjectKey, ActiveObject>,
    next_id: u32,
    changed: bool,
}

pub(super) enum DsoResolution {
    MainOrUnchanged,
    Refresh(ObjectRefresh),
    StaleReplacement { addr: u64 },
}

pub(super) struct Image {
    pub contract: ImageContract,
    pub objects: Vec<LoadedObject>,
    pub exec_spans: Vec<AddrSpan>,
    exec_file_spans: Vec<(AddrSpan, u64)>,
    exe_file: File,
    pub exec_bytes: u64,
    main_file: FileId,
    active: BTreeMap<ObjectKey, ActiveObject>,
    published_spans: Vec<(ObjectId, AddrSpan)>,
    decode_origins: BTreeSet<u64>,
    next_object_id: u32,
    non_code: Vec<AddrSpan>,
}

impl Image {
    /// No pathname supplied by the caller is consulted after exec. Bind the
    /// kernel's AT_PHDR to the mapped offset and the live program header bytes.
    pub fn attest(child: &Tracee) -> Result<Self> {
        let status = fs::read("/proc/self/status")?;
        if !local_procfs(&String::from_utf8_lossy(&status), std::process::id()) {
            return Err(std::io::Error::other("procfs is not in the adapter's PID namespace").into());
        }
        let mut exe = File::open(child.proc("exe"))?;
        let meta = exe.metadata()?;
        let inode = meta.ino();
        let main_file = (dev_major_minor(meta.dev()), inode);
        let mut bytes = Vec::new();
        exe.read_to_end(&mut bytes)?;
        let header = elf::FileHeader64::<Le>::parse(&*bytes).map_err(|_| RuntimeError::RemoteIo)?;
        if !header.is_little_endian() || header.e_machine(Le) != elf::EM_X86_64
            || !matches!(header.e_type(Le), elf::ET_EXEC | elf::ET_DYN) {
            return Err(RuntimeError::RemoteIo);
        }
        let headers = header.program_headers(Le, &*bytes).map_err(|_| RuntimeError::RemoteIo)?;
        let offset = header.e_phoff(Le);
        let table = bytes.get(offset as usize..).and_then(|bytes| bytes.get(..size_of_val(headers)))
            .filter(|table| !table.is_empty()).ok_or(RuntimeError::RemoteIo)?;
        let mut declared = None;
        let mut covering = None;
        let mut loads = Vec::new();
        for p in headers {
            let start = p.p_vaddr(Le);
            let len = p.p_memsz(Le);
            let file_len = p.p_filesz(Le);
            match p.p_type(Le) {
                elf::PT_PHDR => declared = Some(start),
                elf::PT_LOAD if len != 0 => {
                    if file_len > len { return Err(RuntimeError::RemoteIo); }
                    loads.push((AddrSpan::new(start, len)?, p.p_offset(Le), file_len, p.p_flags(Le)));
                    let Some(delta) = offset.checked_sub(p.p_offset(Le)) else { continue; };
                    // binfmt_elf uses the last PT_LOAD covering e_phoff.
                    if delta < file_len { covering = Some(start + delta); }
                }
                _ => {}
            }
        }
        let phdr = covering.or(declared).ok_or(RuntimeError::RemoteIo)?;
        let base = load_bias(child, inode, offset, phdr, table)?;
        if loads.is_empty() || (header.e_type(Le) == elf::ET_EXEC && base != 0) {
            return Err(RuntimeError::RemoteIo);
        }
        let mut placement = Placement { static_base: 0, runtime_base: base, mapping_spans: Vec::new() };
        let mut non_code = Vec::new();
        let mut exec_spans = Vec::new();
        let mut exec_file_spans = Vec::new();
        let mut exec_bytes = 0u64;
        for (span, file_off, file_len, flags) in loads {
            let start = placement.static_to_runtime(span.start).ok_or(RuntimeError::InvalidSpan(span))?;
            let mapped = AddrSpan::new(start, span.len)?;
            placement.mapping_spans.push(mapped);
            if flags & elf::PF_X != elf::PF_X {
                non_code.push(mapped);
            } else {
                // Verify and count only the file-backed executable bytes actually compared.
                if file_len > 0 {
                    let f_start = usize::try_from(file_off).map_err(|_| RuntimeError::RemoteIo)?;
                    let f_end = f_start.checked_add(usize::try_from(file_len).map_err(|_| RuntimeError::RemoteIo)?)
                        .ok_or(RuntimeError::RemoteIo)?;
                    let disk = bytes.get(f_start..f_end).ok_or(RuntimeError::RemoteIo)?;
                    let mut live = vec![0u8; 64 * 1024];
                    let mut pos = 0usize;
                    while pos < disk.len() {
                        let take = live.len().min(disk.len() - pos);
                        let addr = start.checked_add(pos as u64).ok_or(RuntimeError::RemoteIo)?;
                        if child.read(addr, &mut live[..take]) != take || live[..take] != disk[pos..pos + take] {
                            return Err(RuntimeError::RemoteIo);
                        }
                        pos += take;
                    }
                    exec_file_spans.push((AddrSpan::new(start, file_len)?, file_off));
                    exec_bytes = exec_bytes.saturating_add(file_len);
                }
                exec_spans.push(mapped);
            }
        }
        let sha1 = ImageDigest(ir_protocol::image_sha1(&bytes));
        let maps = Mapping::all(child)?;
        let refresh = scan_loaded_objects_from_maps(child, &maps, main_file.1, &placement.mapping_spans, &BTreeMap::new(), 1)?;
        let objects: Vec<_> = refresh.next_active.values().map(|a| a.object.clone()).collect();
        let mut published_spans = Vec::new();
        for obj in &objects {
            for &span in &obj.spans {
                published_spans.push((obj.id, span));
            }
        }
        let decode_origins = collect_decode_origins(&bytes, &placement, &exec_file_spans, header.e_entry(Le));
        Ok(Self {
            contract: ImageContract { target: MachineTarget::X86_SYSV, sha1, placement },
            objects,
            exec_spans,
            exec_file_spans,
            exe_file: exe,
            exec_bytes,
            main_file,
            active: refresh.next_active,
            published_spans,
            decode_origins,
            next_object_id: refresh.next_id,
            non_code,
        })
    }

    /// Verify cached external address attribution against live `/proc/<pid>/maps`
    /// before trusting it, or discover newly loaded objects if uncovered.
    /// If a previously attributed VA was unmapped, deleted, or replaced by a
    /// different backing object (e.g., `dlclose` + `dlopen` at the same VA),
    /// conservatively report `StaleReplacement` instead of reusing stale DSO
    /// identity or emitting an overlapping `ObjectMapped`.
    pub fn verify_or_discover_for(&self, child: &Tracee, maps: &[Mapping], addr: u64) -> DsoResolution {
        if self.contract.placement.contains_runtime_addr(addr) {
            return DsoResolution::MainOrUnchanged;
        }
        if let Some((_key, active)) = self.active.iter().find(|(_, a)| a.object.offset_of(addr).is_some()) {
            let still_matches = maps
                .iter()
                .find(|m| m.start <= addr && addr < m.end)
                .is_some_and(|m| {
                    !m.deleted
                        && (m.readable || m.executable)
                        && m.at(addr).is_some_and(|cur| {
                            active.mappings.iter().any(|&(s, e, b)| {
                                (s..e).contains(&addr)
                                    && cur.device == b.device
                                    && cur.inode == b.inode
                                    && cur.offset == b.offset.wrapping_add(addr - s)
                            })
                        })
                });
            if still_matches {
                return DsoResolution::MainOrUnchanged;
            }
            return DsoResolution::StaleReplacement { addr };
        }
        if self.published_spans.iter().any(|(_, span)| span.contains(addr)) {
            return DsoResolution::StaleReplacement { addr };
        }
        let Ok(mut refresh) = scan_loaded_objects_from_maps(
            child,
            maps,
            self.main_file.1,
            &self.contract.placement.mapping_spans,
            &self.active,
            self.next_object_id,
        ) else {
            return DsoResolution::MainOrUnchanged;
        };
        // Never emit or cache an object whose spans overlap a previously
        // published span of a different object (`insert_loaded_object` rejects overlaps).
        let mut collided_ids = BTreeSet::new();
        let mut collided_target = false;
        let overlaps_published = |obj: &LoadedObject| {
            obj.spans.iter().any(|&span| {
                self.published_spans
                    .iter()
                    .any(|&(prev_id, prev_span)| prev_id != obj.id && prev_span.overlaps(span))
            })
        };
        refresh.added.retain(|obj| {
            if overlaps_published(obj) {
                collided_ids.insert(obj.id);
                if obj.offset_of(addr).is_some() {
                    collided_target = true;
                }
                false
            } else {
                true
            }
        });
        refresh.next_active.retain(|_, active| {
            if collided_ids.contains(&active.object.id) || overlaps_published(&active.object) {
                if active.object.offset_of(addr).is_some() {
                    collided_target = true;
                }
                false
            } else {
                true
            }
        });
        if collided_target {
            return DsoResolution::StaleReplacement { addr };
        }
        if refresh.added.is_empty() && !refresh.changed && refresh.next_active.len() == self.active.len() {
            return DsoResolution::MainOrUnchanged;
        }
        DsoResolution::Refresh(refresh)
    }

    pub fn evict_stale_at(&mut self, addr: u64) {
        self.active.retain(|_, a| a.object.offset_of(addr).is_none());
        self.objects = self.active.values().map(|a| a.object.clone()).collect();
    }

    pub fn commit_refresh(&mut self, refresh: ObjectRefresh) {
        for obj in &refresh.added {
            for &span in &obj.spans {
                self.published_spans.push((obj.id, span));
            }
        }
        self.active = refresh.next_active;
        self.objects = self.active.values().map(|a| a.object.clone()).collect();
        self.next_object_id = refresh.next_id;
    }

    /// Return true iff `pc` is an established x86-64 instruction boundary:
    /// either observed as an actual execution `rip`, listed as a trusted ELF
    /// decode origin (`e_entry`, defined exec symbols, `.eh_frame_hdr` FDEs,
    /// `.init_array`/`.fini_array`), or reached as an instruction start by
    /// bounded CFG decoding from the nearest preceding trusted origin.
    pub fn is_established_boundary(&self, child: &Tracee, memory: &Memory, observed: &BTreeSet<u64>, pc: u64) -> bool {
        if observed.contains(&pc) || self.decode_origins.contains(&pc) {
            return true;
        }
        let Some(&(seg_span, _)) = self.exec_file_spans.iter().find(|(span, _)| span.contains(pc)) else {
            return false;
        };
        let Some(seg_end) = seg_span.end() else { return false; };
        let Some(&origin) = self.decode_origins.range(seg_span.start..=pc).next_back() else {
            return false;
        };
        const MAX_SCAN_SPAN: u64 = 256 * 1024;
        const MAX_DECODED_INSTS: usize = 8192;
        if pc.saturating_sub(origin) > MAX_SCAN_SPAN {
            return false;
        }
        let next_origin = self
            .decode_origins
            .range((std::ops::Bound::Excluded(origin), std::ops::Bound::Unbounded))
            .next()
            .copied()
            .unwrap_or(seg_end);
        let bound = next_origin.min(seg_end).min(origin.saturating_add(MAX_SCAN_SPAN));
        let mut visited = BTreeSet::new();
        let mut queue = VecDeque::new();
        visited.insert(origin);
        queue.push_back(origin);
        let mut decoded = 0usize;
        while let Some(cur) = queue.pop_front() {
            if cur == pc {
                return true;
            }
            if decoded >= MAX_DECODED_INSTS || cur < origin || cur >= bound {
                continue;
            }
            decoded += 1;
            let mut buf = [0u8; 15];
            let n = memory.read_overlay(child, cur, &mut buf);
            if n == 0 {
                continue;
            }
            let inst = Decoder::with_ip(64, &buf[..n], cur, DecoderOptions::NONE).decode();
            if inst.is_invalid() || inst.len() == 0 || inst.len() > n {
                continue;
            }
            let Some(next_ip) = cur.checked_add(inst.len() as u64) else { continue; };
            if cur < pc && pc < next_ip {
                // `pc` falls strictly inside a decoded instruction from a trusted origin.
                continue;
            }
            match inst.flow_control() {
                FlowControl::Next | FlowControl::Call | FlowControl::IndirectCall => {
                    if next_ip < bound && visited.insert(next_ip) {
                        queue.push_back(next_ip);
                    }
                }
                FlowControl::ConditionalBranch => {
                    if next_ip < bound && visited.insert(next_ip) {
                        queue.push_back(next_ip);
                    }
                    let target = inst.near_branch_target();
                    if (origin..bound).contains(&target) && visited.insert(target) {
                        queue.push_back(target);
                    }
                }
                FlowControl::UnconditionalBranch => {
                    let target = inst.near_branch_target();
                    if (origin..bound).contains(&target) && visited.insert(target) {
                        queue.push_back(target);
                    }
                }
                FlowControl::IndirectBranch | FlowControl::Return | FlowControl::Interrupt
                | FlowControl::XbeginXabortXend | FlowControl::Exception => {}
            }
        }
        false
    }

    pub fn location(&self, pc: u64) -> TargetAddr {
        self.contract.placement.target(Address { context: ir_protocol::registers::x86::LONG, pc })
    }

    pub fn address(&self, at: Coord) -> Option<u64> {
        let placement = &self.contract.placement;
        let pc = placement.static_to_runtime(at.addr)?;
        (at.context == ir_protocol::registers::x86::LONG.0 && placement.contains_runtime_addr(pc)).then_some(pc)
    }
    // Internal return continuations may be external to the main image.
    pub fn executable(&self, pc: u64) -> bool {
        !self.non_code.iter().any(|span| span.contains(pc))
    }

    /// Check that every file-backed main-image executable extent remains mapped
    /// non-writable, backed by the attested executable inode, and byte-identical
    /// outside owned software breakpoint (`INT3`) addresses.
    pub fn verify_exec_maps_immutable(&mut self, child: &Tracee, breakpoints: &[u64]) -> bool {
        let Ok(maps) = Mapping::all(child) else { return false; };
        for &(span, file_off) in &self.exec_file_spans {
            let Some(end) = span.end() else { return false; };
            let mut pos = span.start;
            while pos < end {
                let Some(m) = maps.iter().find(|m| m.start <= pos && pos < m.end) else {
                    return false;
                };
                if m.writable || !m.executable || m.backing.inode != self.main_file.1 {
                    return false;
                }
                pos = m.end.min(end);
            }
            if self.exe_file.seek(SeekFrom::Start(file_off)).is_err() {
                return false;
            }
            let mut disk = vec![0u8; 64 * 1024];
            let mut live = vec![0u8; 64 * 1024];
            let mut off = 0u64;
            while off < span.len {
                let take = disk.len().min((span.len - off) as usize);
                let Some(addr) = span.start.checked_add(off) else { return false; };
                if self.exe_file.read_exact(&mut disk[..take]).is_err()
                    || child.read(addr, &mut live[..take]) != take
                {
                    return false;
                }
                if live[..take] != disk[..take] {
                    for i in 0..take {
                        if live[i] != disk[i] {
                            let cur = addr + i as u64;
                            if !(live[i] == 0xcc && breakpoints.contains(&cur)) {
                                return false;
                            }
                        }
                    }
                }
                off += take as u64;
            }
        }
        true
    }
}

const PAGE_SIZE: u64 = 4096;

type LoadSegment = (u64, u64, u64, object::elf::ProgramFlags);

fn is_verifiable_map(map: &Mapping) -> bool {
    map.readable && !map.writable && map.end > map.start
}

/// Return all readable, non-writable mappings ordered best-first for live byte
/// verification: file offset 0 (ELF header), then executable `.text`, then
/// largest span. Never choose an unreadable guard gap or writable segment.
fn verification_candidates<'a>(maps: &'a [&'a Mapping]) -> Vec<&'a Mapping> {
    let mut cands: Vec<&'a Mapping> = maps.iter().copied().filter(|m| is_verifiable_map(m)).collect();
    cands.sort_by_key(|m| {
        (
            std::cmp::Reverse(m.backing.offset == 0),
            std::cmp::Reverse(m.executable),
            std::cmp::Reverse(m.end.saturating_sub(m.start)),
            m.start,
        )
    });
    cands
}

#[cfg(test)]
fn select_verification_map<'a>(maps: &'a [&'a Mapping]) -> Option<&'a Mapping> {
    verification_candidates(maps).into_iter().next()
}

fn verify_live_mapping(child: &Tracee, file: &mut File, map: &Mapping) -> bool {
    if !is_verifiable_map(map) {
        return false;
    }
    let len = (map.end.saturating_sub(map.start)).min(64) as usize;
    if len == 0 {
        return false;
    }
    let mut disk = vec![0u8; len];
    if file.seek(SeekFrom::Start(map.backing.offset)).is_err() || file.read_exact(&mut disk).is_err() {
        return false;
    }
    let mut live = vec![0u8; len];
    child.read(map.start, &mut live) == len && live == disk
}

fn read_elf_and_digest(
    child: &Tracee,
    path: &PathBuf,
    expected: FileId,
    candidate_maps: &[&Mapping],
) -> Option<(ImageDigest, Vec<LoadSegment>)> {
    let candidates = verification_candidates(candidate_maps);
    if candidates.is_empty() {
        return None;
    }
    let mut file = File::open(path).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.ino() != expected.1 || meta.len() > MAX_OBJECT_BYTES {
        return None;
    }
    // Btrfs and overlayfs can report a different st_dev than /proc/<pid>/maps.
    // Match inode and verify live bytes against any readable, non-writable mapping.
    if !candidates.iter().any(|&map| verify_live_mapping(child, &mut file, map)) {
        return None;
    }
    file.seek(SeekFrom::Start(0)).ok()?;
    let mut hasher = ir_protocol::Sha1::new();
    let mut prefix = Vec::with_capacity(MAX_ELF_HEADER_BYTES.min(meta.len() as usize));
    let mut buf = [0u8; 64 * 1024];
    let mut total = 0u64;
    loop {
        let n = file.read(&mut buf).ok()?;
        if n == 0 { break; }
        total = total.checked_add(n as u64)?;
        if total > MAX_OBJECT_BYTES {
            return None;
        }
        let chunk = &buf[..n];
        hasher.update(chunk);
        if prefix.len() < MAX_ELF_HEADER_BYTES {
            let take = (MAX_ELF_HEADER_BYTES - prefix.len()).min(n);
            prefix.extend_from_slice(&chunk[..take]);
        }
    }
    let mut loads = Vec::new();
    if let Ok(header) = elf::FileHeader64::<Le>::parse(prefix.as_slice())
        && header.is_little_endian()
        && let Ok(phdrs) = header.program_headers(Le, prefix.as_slice())
    {
        for p in phdrs {
            if p.p_type(Le) == elf::PT_LOAD && p.p_memsz(Le) != 0 {
                loads.push((p.p_offset(Le), p.p_vaddr(Le), p.p_filesz(Le), p.p_flags(Le)));
            }
        }
    }
    Some((ImageDigest(hasher.finish()), loads))
}

fn infer_load_bias_for_map(map: &Mapping, loads: &[LoadSegment], page_size: u64) -> Option<u64> {
    if !page_size.is_power_of_two() || page_size == 0 {
        return loads.is_empty().then(|| map.start.checked_sub(map.backing.offset)).flatten();
    }
    let mask = page_size - 1;
    // Pick the best matching PT_LOAD for this mapping's page-aligned file offset.
    // Note: when two consecutive PT_LOADs share a file page (e.g., .text ends at
    // 0x1ef92d and RELRO/data begins at 0x1efb78 with p_vaddr=0x1f0b78), matching
    // `aligned_off == map.backing.offset` and `PF_X == map.executable` selects the
    // right segment instead of producing a bias shifted by one page.
    let mut best: Option<((bool, bool, bool, bool), u64)> = None;
    for &(p_offset, p_vaddr, p_filesz, p_flags) in loads {
        if p_filesz == 0 || (p_offset & mask) != (p_vaddr & mask) {
            continue;
        }
        let aligned_off = p_offset & !mask;
        let aligned_vaddr = p_vaddr & !mask;
        let Some(aligned_end) = p_offset.checked_add(p_filesz).and_then(|e| e.checked_add(mask)).map(|e| e & !mask) else {
            continue;
        };
        if map.backing.offset < aligned_off || map.backing.offset >= aligned_end {
            continue;
        }
        let delta = map.backing.offset - aligned_off;
        let Some(vaddr) = aligned_vaddr.checked_add(delta) else { continue };
        let Some(bias) = map.start.checked_sub(vaddr) else { continue };
        let seg_exec = p_flags & elf::PF_X == elf::PF_X;
        let seg_write = p_flags & elf::PF_W == elf::PF_W;
        let exact_start = map.backing.offset == aligned_off;
        let exact_in_raw = map.backing.offset >= p_offset && map.backing.offset < p_offset.saturating_add(p_filesz);
        let score = (seg_exec == map.executable, seg_write == map.writable, exact_in_raw, exact_start);
        if best.is_none_or(|(prev, _)| score > prev) {
            best = Some((score, bias));
        }
    }
    if let Some((_, bias)) = best {
        return Some(bias);
    }
    // Only fall back when the ELF header exposed no PT_LOAD entries at all.
    if loads.is_empty() {
        map.start.checked_sub(map.backing.offset)
    } else {
        None
    }
}

fn coalesce_spans(spans: &mut Vec<AddrSpan>) {
    if spans.len() <= 1 {
        return;
    }
    spans.sort_unstable();
    let mut write = 0usize;
    for read in 1..spans.len() {
        let prev = spans[write];
        let next = spans[read];
        let prev_end = prev.start.saturating_add(prev.len);
        let next_end = next.start.saturating_add(next.len);
        if next.start <= prev_end {
            spans[write].len = prev_end.max(next_end).saturating_sub(prev.start);
        } else {
            write += 1;
            spans[write] = next;
        }
    }
    spans.truncate(write + 1);
}

struct ReconcileState<'a> {
    existing: &'a BTreeMap<ObjectKey, ActiveObject>,
    next_active: BTreeMap<ObjectKey, ActiveObject>,
    added: Vec<LoadedObject>,
    next_id: u32,
    changed: bool,
}

fn reconcile_file_objects(
    file_id: FileId,
    path: &std::path::Path,
    digest: ImageDigest,
    by_bias: BTreeMap<u64, Vec<&Mapping>>,
    state: &mut ReconcileState<'_>,
) {
    for (runtime_base, instance_maps) in by_bias {
        let key = (file_id, runtime_base);
        let mut spans = Vec::new();
        let mut mappings = Vec::new();
        for m in &instance_maps {
            if m.start >= runtime_base
                && let Ok(span) = AddrSpan::new(m.start, m.end.saturating_sub(m.start))
            {
                spans.push(span);
                mappings.push((m.start, m.end, m.backing));
            }
        }
        if spans.is_empty() {
            continue;
        }
        coalesce_spans(&mut spans);
        if let Some(prev) = state.existing.get(&key) {
            if prev.object.spans == spans {
                state.next_active.insert(key, ActiveObject { object: prev.object.clone(), mappings });
            } else {
                let mut updated = prev.object.clone();
                let expanded = prev.object.spans.iter().all(|&old| {
                    let old_end = old.start.saturating_add(old.len);
                    spans.iter().any(|&new| new.start <= old.start && old_end <= new.start.saturating_add(new.len))
                });
                updated.spans = spans;
                if updated.validate().is_ok() {
                    state.next_active.insert(key, ActiveObject { object: updated.clone(), mappings });
                    state.changed = true;
                    // Publish monotonic span expansion so clients stay synchronized
                    // via the existing `ObjectMapped` event (checked by insert_loaded_object).
                    if expanded {
                        state.added.push(updated);
                    }
                } else {
                    state.next_active.insert(key, prev.clone());
                }
            }
            continue;
        }
        let name = Some(path.to_string_lossy().into_owned());
        let id = ObjectId(state.next_id);
        state.next_id = state.next_id.saturating_add(1);
        let obj = LoadedObject { id, digest, runtime_base, spans, name };
        if obj.validate().is_ok() {
            state.next_active.insert(key, ActiveObject { object: obj.clone(), mappings });
            state.added.push(obj);
        }
    }
}

fn file_maps_match_existing(
    file_id: FileId,
    file_maps: &[&Mapping],
    existing: &BTreeMap<ObjectKey, ActiveObject>,
) -> bool {
    let entries: Vec<_> = existing.iter().filter(|((fid, _), _)| *fid == file_id).collect();
    if entries.is_empty() {
        return false;
    }
    let mut current: Vec<(u64, u64, Backing)> = file_maps
        .iter()
        .map(|m| (m.start, m.end, m.backing))
        .collect();
    current.sort_unstable_by_key(|&(s, e, _)| (s, e));
    let mut recorded: Vec<(u64, u64, Backing)> = entries
        .iter()
        .flat_map(|(_, a)| a.mappings.iter().copied())
        .collect();
    recorded.sort_unstable_by_key(|&(s, e, _)| (s, e));
    current == recorded
}

fn scan_loaded_objects_from_maps(
    child: &Tracee,
    maps: &[Mapping],
    main_inode: u64,
    main_spans: &[AddrSpan],
    existing: &BTreeMap<ObjectKey, ActiveObject>,
    next_id: u32,
) -> Result<ObjectRefresh> {
    let mut groups: BTreeMap<FileId, Vec<&Mapping>> = BTreeMap::new();
    for map in maps {
        let file_id = (map.backing.device, map.backing.inode);
        let in_main = map.backing.inode == main_inode && main_spans.iter().any(|s| s.contains(map.start));
        if map.backing.inode == 0 || in_main || map.deleted {
            continue;
        }
        // Ignore PROT_NONE guard gaps completely: they are neither verifiable
        // nor accessible code/data spans.
        if !map.readable && !map.writable && !map.executable {
            continue;
        }
        let Some(path) = map.pathname.as_deref() else { continue; };
        if !path.is_absolute() {
            continue;
        }
        groups.entry(file_id).or_default().push(map);
    }

    let mut state = ReconcileState {
        existing,
        next_active: BTreeMap::new(),
        added: Vec::new(),
        next_id,
        changed: false,
    };
    for (file_id, file_maps) in groups {
        if !file_maps.iter().any(|m| m.executable) {
            continue;
        }
        if file_maps_match_existing(file_id, &file_maps, state.existing) {
            for (k, obj) in state.existing.iter().filter(|((fid, _), _)| *fid == file_id) {
                state.next_active.insert(*k, obj.clone());
            }
            continue;
        }
        let Some(path) = file_maps.first().and_then(|m| m.pathname.as_ref()) else { continue; };
        let Some((digest, loads)) = read_elf_and_digest(child, path, file_id, &file_maps) else {
            continue;
        };
        let mut by_bias: BTreeMap<u64, Vec<&Mapping>> = BTreeMap::new();
        for &map in &file_maps {
            if let Some(bias) = infer_load_bias_for_map(map, &loads, PAGE_SIZE) {
                by_bias.entry(bias).or_default().push(map);
            }
        }
        reconcile_file_objects(file_id, path, digest, by_bias, &mut state);
    }
    Ok(ObjectRefresh {
        added: state.added,
        next_active: state.next_active,
        next_id: state.next_id,
        changed: state.changed,
    })
}

fn collect_decode_origins(
    bytes: &[u8],
    placement: &Placement,
    exec_file_spans: &[(AddrSpan, u64)],
    entry: u64,
) -> BTreeSet<u64> {
    let mut origins = BTreeSet::new();
    let mut record_static = |va: u64| {
        if let Some(rt) = placement.static_to_runtime(va)
            && exec_file_spans.iter().any(|(span, _)| span.contains(rt))
        {
            origins.insert(rt);
        }
    };
    if entry != 0 {
        record_static(entry);
    }
    if let Ok(elf_file) = ElfFile64::<Le>::parse(bytes) {
        for sym in elf_file.symbols().chain(elf_file.dynamic_symbols()) {
            if !sym.is_definition() || sym.address() == 0 {
                continue;
            }
            if matches!(
                sym.kind(),
                object::SymbolKind::Data
                    | object::SymbolKind::Tls
                    | object::SymbolKind::File
                    | object::SymbolKind::Section
            ) {
                continue;
            }
            if let Some(sec_idx) = sym.section_index()
                && let Ok(sec) = elf_file.section_by_index(sec_idx)
                && sec.elf_section_header().sh_flags(Le) & elf::SHF_EXECINSTR != elf::SHF_EXECINSTR
            {
                continue;
            }
            record_static(sym.address());
        }
        for section in elf_file.sections() {
            if let Ok(name) = section.name()
                && matches!(name, ".init_array" | ".fini_array")
                && let Ok(data) = section.data()
            {
                for &chunk in data.as_chunks::<8>().0 {
                    let va = u64::from_le_bytes(chunk);
                    if va != 0 {
                        record_static(va);
                    }
                }
            }
        }
        // Parse `.eh_frame_hdr` (PT_GNU_EH_FRAME) binary search table for
        // function starts even in stripped binaries.
        if let Some(hdr) = elf_file.elf_program_headers().iter().find(|p| p.p_type(Le) == elf::PT_GNU_EH_FRAME)
            && let Ok(data) = hdr.data(Le, bytes)
        {
            parse_eh_frame_hdr_starts(data, hdr.p_vaddr(Le), &mut record_static);
        }
    }
    origins
}

fn parse_eh_frame_hdr_starts(data: &[u8], hdr_va: u64, emit: &mut impl FnMut(u64)) {
    if data.len() < 4 || data[0] != 1 {
        return;
    }
    let eh_frame_ptr_enc = data[1];
    let fde_count_enc = data[2];
    let table_enc = data[3];
    // Standard x86-64 GCC/LLVM `.eh_frame_hdr` uses datarel sdata4 (0x3b) table entries.
    if table_enc != 0x3b {
        return;
    }
    let mut pos = 4usize;
    let enc_size = |enc: u8| -> Option<usize> {
        if enc == 0xff { return Some(0); }
        match enc & 0x0f {
            0x02 | 0x0a => Some(2),
            0x03 | 0x0b => Some(4),
            0x04 | 0x0c => Some(8),
            _ => None,
        }
    };
    let Some(eh_sz) = enc_size(eh_frame_ptr_enc) else { return; };
    let Some(cnt_sz) = enc_size(fde_count_enc) else { return; };
    pos = pos.saturating_add(eh_sz);
    if cnt_sz == 0 || pos.saturating_add(cnt_sz) > data.len() {
        return;
    }
    let fde_count = match cnt_sz {
        2 => u16::from_le_bytes(data[pos..pos + 2].try_into().expect("2B")) as usize,
        4 => u32::from_le_bytes(data[pos..pos + 4].try_into().expect("4B")) as usize,
        8 => u64::from_le_bytes(data[pos..pos + 8].try_into().expect("8B")) as usize,
        _ => return,
    };
    pos += cnt_sz;
    let max_entries = ((data.len().saturating_sub(pos)) / 8).min(fde_count).min(1_000_000);
    for i in 0..max_entries {
        let off = pos + i * 8;
        let rel = i32::from_le_bytes(data[off..off + 4].try_into().expect("4B"));
        if let Some(va) = hdr_va.checked_add_signed(i64::from(rel)) {
            emit(va);
        }
    }
}

fn local_procfs(status: &str, pid: u32) -> bool {
    let Some(ids) = status.lines().find_map(|line| line.strip_prefix("NSpid:")) else { return false; };
    let mut ids = ids.split_ascii_whitespace();
    // An ancestor mount lists its PID first and our local PID last.
    ids.next().and_then(|s| s.parse().ok()) == Some(pid) && ids.next().is_none()
}

fn load_bias(child: &Tracee, inode: u64, offset: u64, phdr: u64, table: &[u8]) -> Result<u64> {
    let auxv = fs::read(child.proc("auxv"))?;
    let runtime = auxv.as_chunks::<16>().0.iter().find_map(|pair| {
        let [tag, value] = pair.as_chunks::<8>().0 else { unreachable!() };
        (u64::from_ne_bytes(*tag) == libc::AT_PHDR).then(|| u64::from_ne_bytes(*value))
    }).ok_or(RuntimeError::RemoteIo)?;
    let backing = Mapping::all(child)?.iter().find_map(|m| m.at(runtime)).ok_or(RuntimeError::RemoteIo)?;
    // Overlayfs may report a different device for the lower mapping. Verify
    // the actual table, not a pathname or inode alone.
    if backing.inode != inode || backing.offset != offset { return Err(RuntimeError::RemoteIo); }
    let mut live = vec![0; table.len()];
    if child.read(runtime, &mut live) != table.len() || live != table { return Err(RuntimeError::RemoteIo); }
    runtime.checked_sub(phdr).ok_or(RuntimeError::RemoteIo)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, reason = "unit test fixture assertions")]
mod tests {
    use super::{
        Mapping, PAGE_SIZE, ReconcileState, coalesce_spans, infer_load_bias_for_map, local_procfs,
        reconcile_file_objects, select_verification_map,
    };
    use ir_protocol::{AddrSpan, ImageDigest};
    use std::{collections::BTreeMap, path::Path};

    #[test]
    fn procfs_must_number_processes_in_the_local_namespace() {
        assert!(local_procfs("Name:\tadapter\nNSpid:\t42\n", 42));
        assert!(!local_procfs("NSpid:\t17\t42\n", 42));
        assert!(!local_procfs("NSpid:\t17\n", 42));
        assert!(!local_procfs("Pid:\t42\n", 42));
    }

    #[test]
    fn maps_parser_preserves_spaces_escapes_and_deleted_flag() {
        let line = b"7f000000-7f001000 r-xp 00001000 00:26 42 /opt/my\\040dir/libfoo.so (deleted)";
        let map = Mapping::parse(line).expect("parse maps line");
        assert_eq!(map.start, 0x7f00_0000);
        assert_eq!(map.end, 0x7f00_1000);
        assert!(map.executable && map.readable && map.private);
        assert!(map.deleted);
        assert_eq!(map.backing.inode, 42);
        assert_eq!(map.backing.offset, 0x1000);
        assert_eq!(map.pathname.as_deref(), Some(std::path::Path::new("/opt/my dir/libfoo.so")));
    }

    #[test]
    fn verification_map_rejects_guard_and_writable_segments() {
        let guard = Mapping::parse(b"7f000000-7f001000 ---p 00000000 00:26 42 /usr/lib/libfoo.so").unwrap();
        let data = Mapping::parse(b"7f003000-7f004000 rw-p 00002000 00:26 42 /usr/lib/libfoo.so").unwrap();
        assert_eq!(select_verification_map(&[&guard, &data]).map(|m| m.start), None);

        let text = Mapping::parse(b"7f001000-7f003000 r-xp 00001000 00:26 42 /usr/lib/libfoo.so").unwrap();
        assert_eq!(select_verification_map(&[&guard, &data, &text]).map(|m| m.start), Some(0x7f00_1000));

        let hdr = Mapping::parse(b"7f000000-7f001000 r--p 00000000 00:26 42 /usr/lib/libfoo.so").unwrap();
        assert_eq!(select_verification_map(&[&guard, &data, &text, &hdr]).map(|m| m.start), Some(0x7f00_0000));
    }

    #[test]
    fn load_bias_matches_page_shifted_multi_segment_dso() {
        use object::elf::{PF_R, PF_W, PF_X};
        let base = 0x7ffb_47ae_6000u64;
        // Real glibc layout where .text ends at 0x1ef92d and RELRO/data begins
        // inside the SAME file page at 0x1efb78 with p_vaddr=0x1f0b78.
        let loads = [
            (0x000000, 0x000000, 0x079780, PF_R),
            (0x07a000, 0x07a000, 0x17592d, PF_R | PF_X),
            (0x1efb78, 0x1f0b78, 0x004b10, PF_R | PF_W),
        ];
        let hdr = Mapping::parse(b"7ffb47ae6000-7ffb47b60000 r--p 00000000 00:26 9 /usr/lib/libc.so.6").unwrap();
        let text = Mapping::parse(b"7ffb47b60000-7ffb47cd6000 r-xp 0007a000 00:26 9 /usr/lib/libc.so.6").unwrap();
        let relro = Mapping::parse(b"7ffb47cd6000-7ffb47cda000 r--p 001ef000 00:26 9 /usr/lib/libc.so.6").unwrap();
        let data = Mapping::parse(b"7ffb47cda000-7ffb47cdb000 rw-p 001f3000 00:26 9 /usr/lib/libc.so.6").unwrap();
        let outside = Mapping::parse(b"7ffb47cdb000-7ffb47cdc000 rw-p 001f5000 00:26 9 /usr/lib/libc.so.6").unwrap();
        for m in [&hdr, &text, &relro, &data] {
            assert_eq!(infer_load_bias_for_map(m, &loads, PAGE_SIZE), Some(base));
        }
        // Outside all PT_LOAD file-backed ranges must NOT fabricate a shifted bias.
        assert_eq!(infer_load_bias_for_map(&outside, &loads, PAGE_SIZE), None);
    }

    #[test]
    fn reconcile_keeps_id_stable_and_updates_changed_spans() {
        let file_id = ((0, 0x26), 99);
        let path = Path::new("/usr/lib/libfoo.so");
        let digest = ImageDigest([7; 20]);
        let m1 = Mapping::parse(b"7f000000-7f001000 r--p 00000000 00:26 99 /usr/lib/libfoo.so").unwrap();
        let m2 = Mapping::parse(b"7f001000-7f002000 r-xp 00001000 00:26 99 /usr/lib/libfoo.so").unwrap();
        let m3 = Mapping::parse(b"7f003000-7f004000 r--p 00003000 00:26 99 /usr/lib/libfoo.so").unwrap();

        let empty = BTreeMap::new();
        let mut state = ReconcileState { existing: &empty, next_active: BTreeMap::new(), added: Vec::new(), next_id: 1, changed: false };
        let mut by_bias = BTreeMap::new();
        by_bias.insert(0x7f00_0000, vec![&m1, &m2]);
        reconcile_file_objects(file_id, path, digest, by_bias, &mut state);
        let added = state.added;
        let active = state.next_active;
        let next_id = state.next_id;
        assert_eq!(added.len(), 1);
        assert_eq!(added[0].spans, vec![AddrSpan::new(0x7f00_0000, 0x2000).unwrap()]);

        // Same coalesced coverage after split -> stable ID, no change, no duplicate event.
        let mut state2 = ReconcileState { existing: &active, next_active: BTreeMap::new(), added: Vec::new(), next_id, changed: false };
        let mut by_bias2 = BTreeMap::new();
        by_bias2.insert(0x7f00_0000, vec![&m1, &m2]);
        reconcile_file_objects(file_id, path, digest, by_bias2, &mut state2);
        assert!(state2.added.is_empty());
        assert!(!state2.changed);
        assert_eq!(state2.next_active.values().next().unwrap().object.id, added[0].id);

        // Additional mapped span -> updates active spans and publishes monotonic expansion without duplicating ObjectId.
        let mut state3 = ReconcileState { existing: &active, next_active: BTreeMap::new(), added: Vec::new(), next_id, changed: false };
        let mut by_bias3 = BTreeMap::new();
        by_bias3.insert(0x7f00_0000, vec![&m1, &m2, &m3]);
        reconcile_file_objects(file_id, path, digest, by_bias3, &mut state3);
        assert_eq!(state3.added.len(), 1);
        assert_eq!(state3.added[0].id, added[0].id);
        assert!(state3.changed);
        let updated = state3.next_active.values().next().unwrap();
        assert_eq!(updated.object.id, added[0].id);
        assert_eq!(
            updated.object.spans,
            vec![
                AddrSpan::new(0x7f00_0000, 0x2000).unwrap(),
                AddrSpan::new(0x7f00_3000, 0x1000).unwrap(),
            ]
        );
    }

    #[test]
    fn coalesce_merges_adjacent_and_overlapping_spans() {
        let mut spans = vec![
            AddrSpan::new(0x3000, 0x1000).unwrap(),
            AddrSpan::new(0x1000, 0x1000).unwrap(),
            AddrSpan::new(0x1800, 0x1000).unwrap(),
        ];
        coalesce_spans(&mut spans);
        assert_eq!(
            spans,
            vec![
                AddrSpan::new(0x1000, 0x1800).unwrap(),
                AddrSpan::new(0x3000, 0x1000).unwrap(),
            ]
        );
    }
}
