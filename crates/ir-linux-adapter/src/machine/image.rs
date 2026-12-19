use std::{collections::BTreeMap, fs::{self, File}, io::Read, os::unix::fs::MetadataExt};

use ir_core::provenance::Address;
use ir_runtime::{AddrSpan, Arch, Coord, ImageContract, ImageDigest, LoadedObject, ObjectId, Placement, RuntimeError, TargetAddr};
use object::{LittleEndian as Le, elf, read::elf::{FileHeader, ProgramHeader}};

use super::{Result, Tracee};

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
    pathname: Option<String>,
}

impl Mapping {
    fn parse(line: &str) -> Option<Self> {
        let mut fields = line.split_ascii_whitespace();
        let (start, end) = fields.next()?.split_once('-')?;
        let permissions = fields.next()?.as_bytes();
        let offset = u64::from_str_radix(fields.next()?, 16).ok()?;
        let (major, minor) = fields.next()?.split_once(':')?;
        let device = (u32::from_str_radix(major, 16).ok()?, u32::from_str_radix(minor, 16).ok()?);
        let inode = fields.next()?.parse().ok()?;
        let pathname = fields.next().map(str::to_owned);
        Some(Self {
            start: u64::from_str_radix(start, 16).ok()?,
            end: u64::from_str_radix(end, 16).ok()?,
            readable: *permissions.first()? == b'r',
            writable: *permissions.get(1)? == b'w',
            executable: *permissions.get(2)? == b'x',
            private: permissions.get(3) == Some(&b'p'),
            backing: Backing { device, inode, offset },
            pathname,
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
        String::from_utf8_lossy(&data).lines()
            .map(|line| Self::parse(line).ok_or(RuntimeError::RemoteIo)).collect()
    }
}

pub(super) struct Image {
    pub contract: ImageContract,
    pub objects: Vec<LoadedObject>,
    main_inode: u64,
    seen_files: BTreeMap<((u32, u32), u64), LoadedObject>,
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
        let inode = exe.metadata()?.ino();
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
        let (objects, seen_files, next_object_id) = scan_loaded_objects(child, inode, &BTreeMap::new(), 1)?;
        Ok(Self {
            contract: ImageContract { arch: Arch::X86_64, sha1, placement },
            objects,
            main_inode: inode,
            seen_files,
            next_object_id,
            non_code,
        })
    }

    /// Refresh file-backed executable shared objects if `addr` is not yet covered.
    /// Returns any newly discovered objects so the caller emits `ObjectMapped` before
    /// the event referencing `addr`.
    pub fn refresh_for(&mut self, child: &Tracee, addr: u64) -> Vec<LoadedObject> {
        if self.contract.placement.contains_runtime_addr(addr)
            || ir_runtime::resolve_loaded_object(&self.objects, addr).is_some()
        {
            return Vec::new();
        }
        let Ok((added, seen, next_id)) = scan_loaded_objects(child, self.main_inode, &self.seen_files, self.next_object_id) else {
            return Vec::new();
        };
        if !added.is_empty() {
            self.objects.extend(added.iter().cloned());
            self.seen_files = seen;
            self.next_object_id = next_id;
        }
        added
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

fn scan_loaded_objects(
    child: &Tracee,
    main_inode: u64,
    existing: &BTreeMap<((u32, u32), u64), LoadedObject>,
    mut next_id: u32,
) -> Result<(Vec<LoadedObject>, BTreeMap<((u32, u32), u64), LoadedObject>, u32)> {
    let maps = Mapping::all(child)?;
    let mut by_file: BTreeMap<((u32, u32), u64), (u64, Vec<AddrSpan>, Option<String>, bool)> = BTreeMap::new();
    for map in maps {
        let key = (map.backing.device, map.backing.inode);
        if map.backing.inode == 0 || map.backing.inode == main_inode || existing.contains_key(&key) {
            continue;
        }
        let Some(name) = map.pathname.as_deref() else { continue; };
        if !name.starts_with('/') {
            continue;
        }
        let Ok(span) = AddrSpan::new(map.start, map.end.saturating_sub(map.start)) else { continue; };
        let entry = by_file.entry(key).or_insert_with(|| {
            (map.start, Vec::new(), Some(name.to_owned()), false)
        });
        entry.0 = entry.0.min(map.start);
        entry.1.push(span);
        entry.3 |= map.executable;
    }
    let mut added = Vec::new();
    let mut seen = existing.clone();
    for (key, (runtime_base, mut spans, name, has_exec)) in by_file {
        if !has_exec {
            continue;
        }
        let Some(path) = name.as_deref() else { continue; };
        let Ok(bytes) = fs::read(path) else { continue; };
        let digest = ImageDigest(arch_common::image_sha1(&bytes));
        spans.sort_unstable();
        let id = ObjectId(next_id);
        next_id = next_id.saturating_add(1);
        let obj = LoadedObject { id, digest, runtime_base, spans, name };
        if obj.validate().is_ok() {
            seen.insert(key, obj.clone());
            added.push(obj);
        }
    }
    Ok((added, seen, next_id))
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
    use super::local_procfs;

    #[test]
    fn procfs_must_number_processes_in_the_local_namespace() {
        assert!(local_procfs("Name:\tadapter\nNSpid:\t42\n", 42));
        assert!(!local_procfs("NSpid:\t17\t42\n", 42));
        assert!(!local_procfs("NSpid:\t17\n", 42));
        assert!(!local_procfs("Pid:\t42\n", 42));
    }
}
