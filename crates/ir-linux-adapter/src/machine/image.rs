use std::{collections::BTreeMap, ffi::OsString, fs::{self, File}, io::{Read, Seek, SeekFrom}, os::unix::{ffi::OsStringExt, fs::MetadataExt}, path::PathBuf};

use ir_core::provenance::Address;
use ir_runtime::{AddrSpan, Arch, Coord, ImageContract, ImageDigest, LoadedObject, ObjectId, Placement, RuntimeError, TargetAddr};
use object::{LittleEndian as Le, elf, read::elf::{FileHeader, ProgramHeader}};

use super::{Result, Tracee};

const MAX_OBJECT_BYTES: u64 = 128 * 1024 * 1024;
const MAX_ELF_HEADER_BYTES: usize = 64 * 1024;

type FileId = ((u32, u32), u64);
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
    private: bool,
    backing: Backing,
    pathname: Option<PathBuf>,
    deleted: bool,
}

impl Mapping {
    fn parse(line: &[u8]) -> Option<Self> {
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
        Some(Self {
            start: u64::from_str_radix(start, 16).ok()?,
            end: u64::from_str_radix(end, 16).ok()?,
            readable: *perms.first()? == b'r',
            writable: *perms.get(1)? == b'w',
            executable: *perms.get(2)? == b'x',
            private: perms.get(3) == Some(&b'p'),
            backing: Backing { device, inode, offset },
            pathname,
            deleted,
        })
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

pub(super) struct ObjectRefresh {
    pub added: Vec<LoadedObject>,
    next_active: BTreeMap<ObjectKey, LoadedObject>,
    next_id: u32,
}

pub(super) struct Image {
    pub contract: ImageContract,
    pub objects: Vec<LoadedObject>,
    main_file: FileId,
    active: BTreeMap<ObjectKey, LoadedObject>,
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
                    loads.push((AddrSpan::new(start, len)?, p.p_flags(Le)));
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
        for (span, flags) in loads {
            let start = placement.static_to_runtime(span.start).ok_or(RuntimeError::InvalidSpan(span))?;
            let mapped = AddrSpan::new(start, span.len)?;
            placement.mapping_spans.push(mapped);
            if flags & elf::PF_X != elf::PF_X { non_code.push(mapped); }
        }
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let refresh = scan_loaded_objects(child, main_file.1, &placement.mapping_spans, &BTreeMap::new(), 1)?;
        let objects: Vec<_> = refresh.next_active.values().cloned().collect();
        Ok(Self {
            contract: ImageContract { arch: Arch::X86_64, sha1, placement },
            objects,
            main_file,
            active: refresh.next_active,
            next_object_id: refresh.next_id,
            non_code,
        })
    }

    /// Discover current file-backed executable shared objects if `addr` is not yet covered,
    /// without mutating `self`. Call `commit_refresh` only after all emitted `ObjectMapped`
    /// events commit.
    pub fn discover_for(&self, child: &Tracee, addr: u64) -> Option<ObjectRefresh> {
        if self.contract.placement.contains_runtime_addr(addr)
            || ir_runtime::resolve_loaded_object(&self.objects, addr).is_some()
        {
            return None;
        }
        let refresh = scan_loaded_objects(
            child,
            self.main_file.1,
            &self.contract.placement.mapping_spans,
            &self.active,
            self.next_object_id,
        ).ok()?;
        if refresh.added.is_empty() && refresh.next_active.len() == self.active.len() {
            return None;
        }
        Some(refresh)
    }

    pub fn commit_refresh(&mut self, refresh: ObjectRefresh) {
        self.active = refresh.next_active;
        self.objects = self.active.values().cloned().collect();
        self.next_object_id = refresh.next_id;
    }

    pub fn location(&self, pc: u64) -> TargetAddr {
        self.contract.placement.target(Address { context: arch_x86::LONG, pc })
    }

    pub fn address(&self, at: Coord) -> Option<u64> {
        let placement = &self.contract.placement;
        let pc = placement.static_to_runtime(at.addr)?;
        (at.context == arch_x86::LONG.0 && placement.contains_runtime_addr(pc)).then_some(pc)
    }

    // Internal return continuations may be external to the main image.
    pub fn executable(&self, pc: u64) -> bool {
        !self.non_code.iter().any(|span| span.contains(pc))
    }
}

type LoadSegment = (u64, u64, u64);

fn verify_live_mapping(child: &Tracee, file: &mut File, map: &Mapping) -> bool {
    if !map.readable {
        return true;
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
    verify_map: &Mapping,
) -> Option<(ImageDigest, Vec<LoadSegment>)> {
    let mut file = File::open(path).ok()?;
    let meta = file.metadata().ok()?;
    if !meta.is_file() || meta.ino() != expected.1 || meta.len() > MAX_OBJECT_BYTES {
        return None;
    }
    // Btrfs and overlayfs can report a different st_dev than /proc/<pid>/maps.
    // Match inode and verify live mapped bytes against the file directly.
    if !verify_live_mapping(child, &mut file, verify_map) {
        return None;
    }
    file.seek(SeekFrom::Start(0)).ok()?;
    let mut hasher = arch_common::Sha1::new();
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
                loads.push((p.p_offset(Le), p.p_vaddr(Le), p.p_filesz(Le)));
            }
        }
    }
    Some((ImageDigest(hasher.finish()), loads))
}

fn infer_load_bias(maps: &[&Mapping], loads: &[(u64, u64, u64)]) -> Option<u64> {
    for map in maps {
        for &(p_offset, p_vaddr, p_filesz) in loads {
            let p_end = p_offset.checked_add(p_filesz)?;
            if map.backing.offset >= p_offset && map.backing.offset < p_end {
                let delta = map.backing.offset - p_offset;
                let vaddr = p_vaddr.checked_add(delta)?;
                if let Some(bias) = map.start.checked_sub(vaddr) {
                    return Some(bias);
                }
            }
        }
    }
    let first = maps.iter().min_by_key(|m| m.start)?;
    first.start.checked_sub(first.backing.offset)
}

fn scan_loaded_objects(
    child: &Tracee,
    main_inode: u64,
    main_spans: &[AddrSpan],
    existing: &BTreeMap<ObjectKey, LoadedObject>,
    mut next_id: u32,
) -> Result<ObjectRefresh> {
    let maps = Mapping::all(child)?;
    let mut groups: BTreeMap<FileId, Vec<&Mapping>> = BTreeMap::new();
    for map in &maps {
        let file_id = (map.backing.device, map.backing.inode);
        let in_main = map.backing.inode == main_inode && main_spans.iter().any(|s| s.contains(map.start));
        if map.backing.inode == 0 || in_main || map.deleted {
            continue;
        }
        let Some(path) = map.pathname.as_deref() else { continue; };
        if !path.is_absolute() {
            continue;
        }
        groups.entry(file_id).or_default().push(map);
    }

    let mut next_active = BTreeMap::new();
    let mut added = Vec::new();
    for (file_id, file_maps) in groups {
        if !file_maps.iter().any(|m| m.executable) {
            continue;
        }
        let Some(path) = file_maps.first().and_then(|m| m.pathname.as_ref()) else { continue; };
        // Partition contiguous/related loads of the same file by inferred load bias.
        let mut by_bias: BTreeMap<u64, Vec<&Mapping>> = BTreeMap::new();
        let mut parsed_digest = None;
        let mut loads = Vec::new();
        for &map in &file_maps {
            if parsed_digest.is_none() {
                // Only inspect the file on disk when no existing active entry already matches.
                let fast_key = (file_id, map.start.saturating_sub(map.backing.offset));
                if let Some(existing_obj) = existing.get(&fast_key)
                    && existing_obj.spans.iter().any(|s| s.start == map.start && s.len == map.end.saturating_sub(map.start))
                {
                    by_bias.entry(existing_obj.runtime_base).or_default().push(map);
                    continue;
                }
                let Some((digest, file_loads)) = read_elf_and_digest(child, path, file_id, map) else {
                    break;
                };
                parsed_digest = Some(digest);
                loads = file_loads;
            }
            let Some(bias) = infer_load_bias(&[map], &loads) else { continue; };
            by_bias.entry(bias).or_default().push(map);
        }

        for (runtime_base, instance_maps) in by_bias {
            let key = (file_id, runtime_base);
            let mut spans = Vec::new();
            for m in &instance_maps {
                if m.start >= runtime_base && let Ok(span) = AddrSpan::new(m.start, m.end.saturating_sub(m.start)) {
                    spans.push(span);
                }
            }
            if spans.is_empty() {
                continue;
            }
            spans.sort_unstable();
            if let Some(prev) = existing.get(&key) {
                next_active.insert(key, prev.clone());
                continue;
            }
            let digest = match parsed_digest {
                Some(d) => d,
                None => {
                    let Some(first_map) = instance_maps.first() else { continue; };
                    let Some((d, _)) = read_elf_and_digest(child, path, file_id, first_map) else { continue; };
                    parsed_digest = Some(d);
                    d
                }
            };
            let name = Some(path.to_string_lossy().into_owned());
            let id = ObjectId(next_id);
            next_id = next_id.saturating_add(1);
            let obj = LoadedObject { id, digest, runtime_base, spans, name };
            if obj.validate().is_ok() {
                next_active.insert(key, obj.clone());
                added.push(obj);
            }
        }
    }
    Ok(ObjectRefresh { added, next_active, next_id })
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
mod tests {
    use super::{Mapping, local_procfs};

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
}
