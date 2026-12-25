//! Versioned workspace `patches/<name>.json` store (`[patch_set] version = 1`)
//! and read-only `Overlay v2` anchor re-binding across `ImageRevision`s.
//!
//! Patches are semantic `ImageRevision` inputs and NEVER live inside `Overlay v2`.
//! Every filesystem operation rejects symlinks, path traversal, and oversized files,
//! and writes atomically via a temporary sibling file + `sync_all` + `rename`.
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{self, File, OpenOptions},
    io::{self, Read, Write},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, Instant},
};

use arch_common::MachineTarget;
use ir_image::{
    AdmittedImage, ImageRevision, MAX_PATCH_EDITS, MAX_PATCH_TOTAL_BYTES, PatchEdit, PatchSet,
    RevisionId,
};
use ir_index::overlay::{Overlay, PcSelector, Stamped};
use serde::{Deserialize, Serialize};

pub const PATCH_SET_VERSION: u32 = 1;
pub const PATCHES_DIR: &str = "patches";
pub const PATCHED_OVERLAY_MARKER: &str = "[patched site — overlay note from base revision]";
pub const MAX_PATCH_FILE_BYTES: u64 = 2 << 20;
const MAX_PATCH_NAME_LEN: usize = 64;
const MAX_PATCH_FILES: usize = 256;
const MAX_PATCH_DIR_SCAN: usize = 1024;
pub const PATCH_LOCK_FILE: &str = ".patches.lock";
const PATCH_LOCK_TIMEOUT: Duration = Duration::from_secs(5);

static PATCH_STAGE_NONCE: AtomicU64 = AtomicU64::new(1);

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PatchEditFile {
    pub addr: String,
    pub original_hex: String,
    pub replacement_hex: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub label: Option<String>,
}

/// On-disk JSON representation (`<workspace>/patches/<name>.json`, `format_version = 1`).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PatchSetFile {
    pub format_version: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    pub base_sha1: String,
    pub target: String,
    pub static_base: String,
    pub revision_id: String,
    #[serde(default)]
    pub edits: Vec<PatchEditFile>,
}

/// Read-only `Overlay v2` projection anchored onto an [`ImageRevision`] without
/// ever modifying `overlay.json` on disk.
#[derive(Clone, Debug)]
pub struct ReboundOverlay {
    pub overlay: Overlay,
    pub patched_functions: BTreeSet<String>,
    pub patched_sites: BTreeSet<String>,
    pub patched_globals: BTreeSet<String>,
}

pub fn parse_target_tag(text: &str) -> Result<MachineTarget, String> {
    [
        MachineTarget::X86_SYSV,
        MachineTarget::X86_WIN64,
        MachineTarget::GBA,
        MachineTarget::MIPS_O32,
    ]
    .into_iter()
    .find(|&t| format_target_tag(t) == text)
    .ok_or_else(|| format!("unsupported patch target {text:?}"))
}

pub fn format_target_tag(target: MachineTarget) -> String {
    let (isa, abi) = target.identity();
    format!("{isa}:{abi}")
}

pub fn parse_hex_u64(text: &str, label: &str) -> Result<u64, String> {
    let trimmed = text.trim();
    if trimmed.starts_with('+') {
        return Err(format!("invalid {label} {text:?}"));
    }
    if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("invalid {label} {text:?}"));
        }
        u64::from_str_radix(hex, 16).map_err(|e| format!("invalid {label} {text:?}: {e}"))
    } else {
        trimmed.parse::<u64>().map_err(|e| format!("invalid {label} {text:?}: {e}"))
    }
}

pub fn decode_hex_bytes(text: &str, label: &str) -> Result<Vec<u8>, String> {
    let trimmed = text.trim();
    let hex = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    if !hex.len().is_multiple_of(2) || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("invalid {label}: expected even-length hexadecimal bytes"));
    }
    if hex.len() / 2 > MAX_PATCH_TOTAL_BYTES {
        return Err(format!("{label} exceeds maximum patch byte limit ({MAX_PATCH_TOTAL_BYTES})"));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    for chunk in hex.as_bytes().as_chunks::<2>().0 {
        let pair = std::str::from_utf8(chunk).map_err(|_| format!("invalid {label}"))?;
        let byte = u8::from_str_radix(pair, 16).map_err(|_| format!("invalid {label}"))?;
        out.push(byte);
    }
    Ok(out)
}

pub fn encode_hex_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write;
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Strictly validate a patch name (no traversal, separators, dots prefix, or control chars).
pub fn validate_patch_name(name: &str) -> Result<(), String> {
    if name.is_empty() || name.len() > MAX_PATCH_NAME_LEN {
        return Err(format!("patch name must be 1..={MAX_PATCH_NAME_LEN} ASCII characters"));
    }
    if name.starts_with('.') || name.ends_with('.') || name.contains("..") {
        return Err(format!("invalid patch name {name:?}: cannot start/end with '.' or contain '..'"));
    }
    let stem = name.split('.').next().unwrap_or(name).to_ascii_lowercase();
    if matches!(
        stem.as_str(),
        "con"
            | "prn"
            | "aux"
            | "nul"
            | "base"
            | "com1"
            | "com2"
            | "com3"
            | "com4"
            | "com5"
            | "com6"
            | "com7"
            | "com8"
            | "com9"
            | "lpt1"
            | "lpt2"
            | "lpt3"
            | "lpt4"
            | "lpt5"
            | "lpt6"
            | "lpt7"
            | "lpt8"
            | "lpt9"
    ) {
        return Err(format!("reserved patch name {name:?}"));
    }
    if !name
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    {
        return Err(format!("invalid patch name {name:?}: use [A-Za-z0-9._-] only"));
    }
    Ok(())
}

impl PatchEditFile {
    pub fn from_edit(edit: &PatchEdit) -> Self {
        Self {
            addr: format!("{:#x}", edit.addr()),
            original_hex: encode_hex_bytes(edit.original()),
            replacement_hex: encode_hex_bytes(edit.replacement()),
            label: edit.label().map(str::to_owned),
        }
    }

    pub fn to_edit(&self) -> Result<PatchEdit, String> {
        let addr = parse_hex_u64(&self.addr, "patch edit addr")?;
        let original = decode_hex_bytes(&self.original_hex, "original_hex")?;
        let replacement = decode_hex_bytes(&self.replacement_hex, "replacement_hex")?;
        PatchEdit::new(addr, original, replacement, self.label.clone()).map_err(|e| e.to_string())
    }
}

impl PatchSetFile {
    pub fn from_revision(name: Option<String>, rev: &ImageRevision) -> Self {
        Self {
            format_version: PATCH_SET_VERSION,
            name,
            base_sha1: rev.base_sha1().to_owned(),
            target: format_target_tag(rev.admitted_image().target()),
            static_base: format!("{:#x}", rev.admitted_image().load_base()),
            revision_id: rev.revision_id().to_id_string(),
            edits: rev.patches().edits().iter().map(PatchEditFile::from_edit).collect(),
        }
    }

    pub fn new_empty(name: Option<String>, base: &AdmittedImage) -> Self {
        Self {
            format_version: PATCH_SET_VERSION,
            name,
            base_sha1: base.digest().to_owned(),
            target: format_target_tag(base.target()),
            static_base: format!("{:#x}", base.load_base()),
            revision_id: RevisionId::BASE.to_id_string(),
            edits: Vec::new(),
        }
    }

    pub fn from_patch_set(name: Option<String>, base: &AdmittedImage, patches: &PatchSet) -> Self {
        let rev_id = RevisionId::compute(base.digest(), base.target(), base.load_base(), patches);
        Self {
            format_version: PATCH_SET_VERSION,
            name,
            base_sha1: base.digest().to_owned(),
            target: format_target_tag(base.target()),
            static_base: format!("{:#x}", base.load_base()),
            revision_id: rev_id.to_id_string(),
            edits: patches.edits().iter().map(PatchEditFile::from_edit).collect(),
        }
    }

    pub fn validate_and_decode(&self) -> Result<(PatchSet, RevisionId), String> {
        if self.format_version != PATCH_SET_VERSION {
            return Err(format!(
                "unsupported patch_set format_version {}; expected {PATCH_SET_VERSION}",
                self.format_version
            ));
        }
        if let Some(name) = &self.name {
            validate_patch_name(name)?;
        }
        if self.base_sha1.len() != 40 || !self.base_sha1.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(format!("invalid base_sha1 {:?}", self.base_sha1));
        }
        let target = parse_target_tag(&self.target)?;
        let static_base = parse_hex_u64(&self.static_base, "static_base")?;
        if self.edits.len() > MAX_PATCH_EDITS {
            return Err(format!("patch set exceeds max edit count ({MAX_PATCH_EDITS})"));
        }
        let edits: Vec<PatchEdit> = self
            .edits
            .iter()
            .map(PatchEditFile::to_edit)
            .collect::<Result<_, _>>()?;
        let set = PatchSet::from_edits(edits).map_err(|e| e.to_string())?;
        let declared_rev = RevisionId::from_str_id(&self.revision_id).map_err(|e| e.to_string())?;
        let computed = RevisionId::compute(&self.base_sha1.to_ascii_lowercase(), target, static_base, &set);
        if declared_rev != computed {
            return Err(format!(
                "patch revision_id mismatch: file declares {declared_rev}, computed {computed}"
            ));
        }
        Ok((set, declared_rev))
    }

    /// Verify exact binding against `base` (`base_sha1`, `target`, `static_base`,
    /// `revision_id`, structural regions, and `original` bytes) and derive an [`ImageRevision`].
    pub fn bind_and_apply(&self, base: &AdmittedImage) -> Result<ImageRevision, String> {
        let (set, declared_rev) = self.validate_and_decode()?;
        if !self.base_sha1.eq_ignore_ascii_case(base.digest()) {
            return Err(format!(
                "patch base_sha1 mismatch: patch targets {}, bound image is {}",
                self.base_sha1,
                base.digest()
            ));
        }
        let expected_target = format_target_tag(base.target());
        if self.target != expected_target {
            return Err(format!(
                "patch target mismatch: patch targets {}, bound image is {expected_target}",
                self.target
            ));
        }
        let file_base = parse_hex_u64(&self.static_base, "static_base")?;
        if file_base != base.load_base() {
            return Err(format!(
                "patch static_base mismatch: patch uses {file_base:#x}, bound image uses {:#x}",
                base.load_base()
            ));
        }
        let computed = RevisionId::compute(base.digest(), base.target(), base.load_base(), &set);
        if declared_rev != computed {
            return Err(format!(
                "patch revision_id mismatch: file declares {declared_rev}, computed {computed}"
            ));
        }
        base.with_patch_set(set).map_err(|e| e.to_string())
    }
}

fn open_regular_nofollow(path: &Path, label: &Path) -> Result<File, String> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(0o400000 | 0o4000);
    }
    let file = opts.open(path).map_err(|e| format!("{}: {e}", label.display()))?;
    let meta = file.metadata().map_err(|e| format!("{}: {e}", label.display()))?;
    if !meta.is_file() {
        return Err(format!("{}: not a regular file", label.display()));
    }
    if meta.len() > MAX_PATCH_FILE_BYTES {
        return Err(format!("{}: exceeds {MAX_PATCH_FILE_BYTES} bytes", label.display()));
    }
    Ok(file)
}

fn reject_symlink(path: &Path) -> Result<(), String> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => {
            Err(format!("{}: refusing symlink path", path.display()))
        }
        Ok(_) => Ok(()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
}

/// Reject symlinks at every existing prefix component of `path` (prevents `link/project` escapes).
fn reject_symlink_chain(path: &Path) -> Result<(), String> {
    let mut current = PathBuf::new();
    for component in path.components() {
        current.push(component);
        if matches!(component, std::path::Component::RootDir | std::path::Component::CurDir) {
            continue;
        }
        if matches!(component, std::path::Component::ParentDir) {
            return Err(format!("{}: refusing parent traversal in patch-store path", path.display()));
        }
        reject_symlink(&current)?;
    }
    Ok(())
}

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
fn open_dir_nofollow(path: &Path) -> Result<File, String> {
    use std::os::unix::fs::OpenOptionsExt;
    OpenOptions::new()
        .read(true)
        .custom_flags(0o200000 | 0o400000 | 0o2000000) // O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))
}

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
fn pin_dir_chain(path: &Path, create_missing: bool) -> Result<File, String> {
    use std::os::fd::AsRawFd;
    use std::path::Component;
    let mut cur: Option<File> = None;
    let mut display = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::RootDir => {
                display.push(comp);
                cur = Some(open_dir_nofollow(Path::new("/"))?);
            }
            Component::CurDir => {
                if cur.is_none() {
                    cur = Some(open_dir_nofollow(Path::new("."))?);
                }
            }
            Component::ParentDir => {
                return Err(format!("{}: refusing parent traversal in patch-store path", path.display()));
            }
            Component::Prefix(_) => {
                return Err(format!("{}: unsupported path prefix", path.display()));
            }
            Component::Normal(name) => {
                display.push(name);
                let _cwd_guard;
                let step = match &cur {
                    Some(parent) => PathBuf::from(format!("/proc/self/fd/{}", parent.as_raw_fd())).join(name),
                    None => {
                        let cwd = open_dir_nofollow(Path::new("."))?;
                        let p = PathBuf::from(format!("/proc/self/fd/{}", cwd.as_raw_fd())).join(name);
                        _cwd_guard = cwd;
                        p
                    }
                };
                if create_missing {
                    match fs::create_dir(&step) {
                        Ok(()) => {}
                        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {}
                        Err(e) => return Err(format!("{}: {e}", display.display())),
                    }
                }
                let next = open_dir_nofollow(&step).map_err(|_| format!("{}: refusing symlink or non-directory component", display.display()))?;
                cur = Some(next);
            }
        }
    }
    cur.ok_or_else(|| format!("{}: empty directory path", path.display()))
}

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
fn pinned_child(dir: &File, name: &str) -> PathBuf {
    use std::os::fd::AsRawFd;
    PathBuf::from(format!("/proc/self/fd/{}/{name}", dir.as_raw_fd()))
}

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
fn random_stage_suffix() -> Result<String, String> {
    let mut rand = [0u8; 16];
    let mut urand = File::open("/dev/urandom").map_err(|e| format!("/dev/urandom: {e}"))?;
    urand.read_exact(&mut rand).map_err(|e| format!("/dev/urandom: {e}"))?;
    let nonce = PATCH_STAGE_NONCE.fetch_add(1, Ordering::Relaxed);
    Ok(format!("{}.{nonce}.{}", std::process::id(), encode_hex_bytes(&rand)))
}

/// Exclusively create `dst` inside a symlink-free pinned parent directory chain
/// (`O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC`) by staging inside a private `0700`
/// random-named subdirectory, syncing, verifying `(dev, ino)` with the open
/// handle still alive, and publishing via `hard_link` (never overwriting an
/// existing file, never following symlinks, and never unlinking `dst` on failure).
pub fn write_new_file_safe(dst: &Path, bytes: &[u8]) -> Result<(), String> {
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    {
        let _ = (dst, bytes);
        Err("safe patch export requires Linux x86/x86_64 directory-fd pinning".into())
    }
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
        let leaf = dst
            .file_name()
            .and_then(|n| n.to_str())
            .filter(|n| !n.is_empty() && *n != "." && *n != ".." && *n != PATCH_LOCK_FILE)
            .ok_or_else(|| format!("{}: invalid or reserved output file name", dst.display()))?;
        let parent = match dst.parent() {
            Some(p) if !p.as_os_str().is_empty() => p,
            _ => Path::new("."),
        };
        let dir_fd = pin_dir_chain(parent, false)?;
        let child = pinned_child(&dir_fd, leaf);
        let suffix = random_stage_suffix()?;
        let stage_name = format!(".{leaf}.stage.{suffix}");
        let stage_path = pinned_child(&dir_fd, &stage_name);
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&stage_path)
            .map_err(|e| format!("{}: failed creating private staging dir ({e})", dst.display()))?;
        let proc_uid = fs::metadata("/proc/self").map_err(|e| format!("/proc/self: {e}"))?.uid();
        let stage_fd = match open_dir_nofollow(&stage_path) {
            Ok(fd) => fd,
            Err(_) => return Err(format!("{}: staging dir unexpectedly replaced", dst.display())),
        };
        let stage_meta = stage_fd.metadata().map_err(|e| format!("{}: {e}", dst.display()))?;
        if !stage_meta.is_dir()
            || (stage_meta.mode() & 0o777) != 0o700
            || stage_meta.uid() != proc_uid
        {
            return Err(format!("{}: staging dir ownership, permissions, or type unexpectedly changed", dst.display()));
        }
        let tmp_path = pinned_child(&stage_fd, "payload");
        let mut created_payload = false;
        let res = (|| -> Result<(), String> {
            let mut f = OpenOptions::new()
                .create_new(true)
                .write(true)
                .mode(0o600)
                .custom_flags(0o400000 | 0o2000000) // O_NOFOLLOW | O_CLOEXEC
                .open(&tmp_path)
                .map_err(|e| format!("{}: failed staging temp file ({e})", dst.display()))?;
            created_payload = true;
            f.write_all(bytes).map_err(|e| format!("{}: {e}", dst.display()))?;
            f.sync_all().map_err(|e| format!("{}: {e}", dst.display()))?;
            let open_meta = f.metadata().map_err(|e| format!("{}: {e}", dst.display()))?;
            let link_meta = fs::symlink_metadata(&tmp_path).map_err(|e| format!("{}: {e}", dst.display()))?;
            if !link_meta.is_file()
                || link_meta.dev() != open_meta.dev()
                || link_meta.ino() != open_meta.ino()
            {
                return Err(format!("{}: staged file inode changed before publish", dst.display()));
            }
            // Keep `f` and `stage_fd` open through `hard_link` so the staged inode stays pinned.
            fs::hard_link(&tmp_path, &child)
                .map_err(|e| format!("{}: refusing to overwrite existing/symlink output ({e})", dst.display()))?;
            drop(f);
            let _ = dir_fd.sync_all();
            Ok(())
        })();
        // Always clean up via the retained `stage_fd`; verify `stage_path` matches our pinned
        // `stage_fd` (`dev`/`ino`, plus `uid`/mode `0700` and empty check via `/proc/self/fd` in
        // untrusted parents) before removing it. `rmdir` cannot follow symlinks or delete
        // non-empty dirs; residual POSIX caveat: wherever another principal can rename entries,
        // a concurrent rename could substitute a different empty directory name between verify
        // and rmdir.
        if created_payload {
            let _ = fs::remove_file(&tmp_path);
        }
        let proc_gid = fs::metadata("/proc/self").ok().map(|m| m.gid());
        let parent_trusted = dir_fd.metadata().is_ok_and(|dm| {
            let mode = dm.mode();
            let sticky = (mode & 0o1000) != 0;
            let other_w = (mode & 0o002) != 0;
            let group_w = (mode & 0o020) != 0;
            sticky || (!other_w && (!group_w || (dm.uid() == proc_uid && proc_gid == Some(dm.gid()))))
        });
        use std::os::fd::AsRawFd;
        let fd_dir = format!("/proc/self/fd/{}", stage_fd.as_raw_fd());
        let should_unlink = if parent_trusted {
            fs::symlink_metadata(&stage_path)
                .is_ok_and(|meta| meta.dev() == stage_meta.dev() && meta.ino() == stage_meta.ino())
        } else {
            fs::symlink_metadata(&stage_path).is_ok_and(|meta| {
                meta.is_dir()
                    && meta.dev() == stage_meta.dev()
                    && meta.ino() == stage_meta.ino()
                    && meta.uid() == proc_uid
                    && (meta.mode() & 0o777) == 0o700
            }) && fs::read_dir(&fd_dir).is_ok_and(|mut it| it.next().is_none())
        };
        if should_unlink {
            let _ = fs::remove_dir(&stage_path);
        }
        drop(stage_fd);
        res
    }
}

/// Exclusively create a new patch-set JSON file (refusing existing files and symlinks).
pub fn write_patch_file_exclusive(path: &Path, file: &PatchSetFile) -> Result<(), String> {
    let _ = file.validate_and_decode()?;
    let mut encoded = serde_json::to_vec_pretty(file).map_err(|e| e.to_string())?;
    encoded.push(b'\n');
    if encoded.len() as u64 > MAX_PATCH_FILE_BYTES {
        return Err(format!("encoded patch file exceeds {MAX_PATCH_FILE_BYTES} bytes"));
    }
    write_new_file_safe(path, &encoded)
}

/// Locked handle pinning a patch file's parent directory descriptor so
/// read–modify–publish transactions cannot escape the lock via parent rename
/// and share `.patches.lock` with workspace store operations.
pub struct PatchFileLock {
    dir_fd: File,
    dir_display: PathBuf,
    file_name: String,
    _file: File,
}

impl PatchFileLock {
    pub fn read(&self) -> Result<PatchSetFile, String> {
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
        {
            let target = pinned_child(&self.dir_fd, &self.file_name);
            read_patch_from_path(&target, &self.dir_display.join(&self.file_name))
        }
        #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
        {
            Err("patch file locking requires Linux x86/x86_64 directory-fd pinning".into())
        }
    }

    pub fn write(&self, file: &PatchSetFile) -> Result<(), String> {
        write_patch_in_dir(Some(&self.dir_fd), &self.dir_display, &self.file_name, file, true)
    }
}

/// Hold the shared `.patches.lock` inside `path`'s pinned parent directory for
/// read–modify–publish CLI edits without reopening `path` by name.
pub fn with_patch_file_lock<T>(path: &Path, f: impl FnOnce(&PatchFileLock) -> Result<T, String>) -> Result<T, String> {
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    {
        let _ = (path, f);
        Err("patch file locking requires Linux x86/x86_64 directory-fd pinning".into())
    }
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        let leaf = path
            .file_name()
            .and_then(|n| n.to_str())
            .filter(|n| !n.is_empty() && *n != "." && *n != ".." && *n != PATCH_LOCK_FILE)
            .ok_or_else(|| format!("{}: invalid or reserved patch file name", path.display()))?;
        let parent = match path.parent() {
            Some(p) if !p.as_os_str().is_empty() => p,
            _ => Path::new("."),
        };
        let dir_fd = pin_dir_chain(parent, false)?;
        let lock_path = pinned_child(&dir_fd, PATCH_LOCK_FILE);
        reject_symlink(&lock_path)?;
        let file = OpenOptions::new()
            .create(true)
            .read(true)
            .write(true)
            .truncate(false)
            .custom_flags(0o400000 | 0o4000 | 0o2000000)
            .open(&lock_path)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if !file.metadata().map_err(|e| format!("{}: {e}", path.display()))?.is_file() {
            return Err(format!("{}: expected a regular lock file", path.display()));
        }
        let deadline = Instant::now() + PATCH_LOCK_TIMEOUT;
        let mut backoff = Duration::from_millis(1);
        loop {
            match file.try_lock() {
                Ok(()) => break,
                Err(fs::TryLockError::WouldBlock) if Instant::now() < deadline => {
                    std::thread::sleep(backoff);
                    backoff = (backoff * 2).min(Duration::from_millis(10));
                }
                Err(e) => return Err(format!("{}: lock contention or error: {e}", path.display())),
            }
        }
        let guard = PatchFileLock {
            dir_fd,
            dir_display: parent.to_path_buf(),
            file_name: leaf.to_owned(),
            _file: file,
        };
        f(&guard)
    }
}

fn read_patch_from_path(path: &Path, label: &Path) -> Result<PatchSetFile, String> {
    let mut file = open_regular_nofollow(path, label)?;
    let mut buf = Vec::new();
    Read::by_ref(&mut file)
        .take(MAX_PATCH_FILE_BYTES + 1)
        .read_to_end(&mut buf)
        .map_err(|e| format!("{}: {e}", label.display()))?;
    if buf.len() as u64 > MAX_PATCH_FILE_BYTES {
        return Err(format!("{}: exceeds {MAX_PATCH_FILE_BYTES} bytes", label.display()));
    }
    let parsed: PatchSetFile =
        serde_json::from_slice(&buf).map_err(|e| format!("{}: {e}", label.display()))?;
    let _ = parsed.validate_and_decode()?;
    Ok(parsed)
}

fn write_patch_in_dir(
    dir_handle: Option<&File>,
    dir_display: &Path,
    file_name: &str,
    file: &PatchSetFile,
    overwrite: bool,
) -> Result<(), String> {
    let _ = file.validate_and_decode()?;
    let mut encoded = serde_json::to_vec_pretty(file).map_err(|e| e.to_string())?;
    encoded.push(b'\n');
    if encoded.len() as u64 > MAX_PATCH_FILE_BYTES {
        return Err(format!("encoded patch file exceeds {MAX_PATCH_FILE_BYTES} bytes"));
    }
    let nonce = PATCH_STAGE_NONCE.fetch_add(1, Ordering::Relaxed);
    let tmp_name = format!(".{file_name}.tmp.{}.{nonce}", std::process::id());
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    let (tmp_path, dst_path) = match dir_handle {
        Some(h) => (pinned_child(h, &tmp_name), pinned_child(h, file_name)),
        None => (dir_display.join(&tmp_name), dir_display.join(file_name)),
    };
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    let (tmp_path, dst_path) = {
        let _ = dir_handle;
        (dir_display.join(&tmp_name), dir_display.join(file_name))
    };
    let display_dst = dir_display.join(file_name);
    let mut created = false;
    let write_res = (|| -> Result<(), String> {
        let mut opts = OpenOptions::new();
        opts.create_new(true).write(true);
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
        {
            use std::os::unix::fs::OpenOptionsExt;
            opts.custom_flags(0o400000 | 0o2000000);
        }
        let mut f = opts.open(&tmp_path).map_err(|e| format!("{}: {e}", display_dst.display()))?;
        created = true;
        f.write_all(&encoded).map_err(|e| format!("{}: {e}", display_dst.display()))?;
        f.sync_all().map_err(|e| format!("{}: {e}", display_dst.display()))?;
        drop(f);
        reject_symlink(&dst_path)?;
        if overwrite {
            fs::rename(&tmp_path, &dst_path).map_err(|e| format!("{}: {e}", display_dst.display()))?;
        } else {
            // Atomic no-clobber publication: fails with EEXIST if another writer won the race.
            let link_res = fs::hard_link(&tmp_path, &dst_path)
                .map_err(|e| format!("{}: {e}", display_dst.display()));
            let _ = fs::remove_file(&tmp_path);
            link_res?;
            created = false;
        }
        if let Some(h) = dir_handle {
            let _ = h.sync_all();
        } else {
            let _ = ir_index::overlay::sync_parent_dir(dir_display);
        }
        Ok(())
    })();
    if created && write_res.is_err() {
        let _ = fs::remove_file(&tmp_path);
    }
    write_res
}

pub fn read_patch_file(path: &Path) -> Result<PatchSetFile, String> {
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        let file_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or_else(|| format!("{}: invalid patch filename", path.display()))?;
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
        let dir = pin_dir_chain(parent, false)?;
        let target = pinned_child(&dir, file_name);
        read_patch_from_path(&target, path)
    }
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    {
        let _ = path;
        Err("symlink-safe patch store requires Linux x86/x86_64".into())
    }
}

pub fn write_patch_file(path: &Path, file: &PatchSetFile) -> Result<(), String> {
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        let file_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty() && *s != "." && *s != ".." && *s != PATCH_LOCK_FILE)
            .ok_or_else(|| format!("{}: invalid or reserved patch filename", path.display()))?;
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
        let dir = pin_dir_chain(parent, true)?;
        write_patch_in_dir(Some(&dir), parent, file_name, file, true)
    }
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    {
        let _ = (path, file);
        Err("symlink-safe patch store requires Linux x86/x86_64".into())
    }
}

fn patches_dir(workspace_dir: &Path) -> Result<PathBuf, String> {
    reject_symlink_chain(workspace_dir)?;
    let dir = workspace_dir.join(PATCHES_DIR);
    reject_symlink_chain(&dir)?;
    Ok(dir)
}

pub fn workspace_patch_path(workspace_dir: &Path, name: &str) -> Result<PathBuf, String> {
    validate_patch_name(name)?;
    Ok(patches_dir(workspace_dir)?.join(format!("{name}.json")))
}

/// Exclusive lock guard pinning the workspace `patches/` directory handle.
pub struct PatchesLock {
    dir: PathBuf,
    dir_handle: Option<File>,
    _file: File,
}

impl PatchesLock {
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    fn child_path(&self, file_name: &str) -> PathBuf {
        match &self.dir_handle {
            Some(h) => pinned_child(h, file_name),
            None => self.dir.join(file_name),
        }
    }

    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    fn child_path(&self, file_name: &str) -> PathBuf {
        self.dir.join(file_name)
    }
}

pub fn lock_patches(workspace_dir: &Path) -> Result<PatchesLock, String> {
    let dir = workspace_dir.join(PATCHES_DIR);
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    let dir_handle = {
        let h = pin_dir_chain(&dir, true)?;
        Some(h)
    };
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    let dir_handle: Option<File> = {
        let _ = (workspace_dir, dir);
        return Err("symlink-safe patch store requires Linux x86/x86_64".into());
    };
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    let lock_path = pinned_child(dir_handle.as_ref().expect("pinned dir"), PATCH_LOCK_FILE);
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    let lock_path = dir.join(PATCH_LOCK_FILE);
    reject_symlink(&lock_path)?;
    let mut opts = OpenOptions::new();
    opts.create(true).read(true).write(true).truncate(false);
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(0o400000 | 0o4000 | 0o2000000);
    }
    let file = opts.open(&lock_path).map_err(|e| format!("{}: {e}", dir.join(PATCH_LOCK_FILE).display()))?;
    if !file
        .metadata()
        .map_err(|e| format!("{}: {e}", dir.join(PATCH_LOCK_FILE).display()))?
        .is_file()
    {
        return Err(format!("{}: expected a regular lock file", dir.join(PATCH_LOCK_FILE).display()));
    }
    let deadline = Instant::now() + PATCH_LOCK_TIMEOUT;
    let mut backoff = Duration::from_millis(1);
    loop {
        match file.try_lock() {
            Ok(()) => break,
            Err(fs::TryLockError::WouldBlock) if Instant::now() < deadline => {
                std::thread::sleep(backoff);
                backoff = (backoff * 2).min(Duration::from_millis(10));
            }
            Err(e) => return Err(format!("{}: lock contention or error: {e}", dir.join(PATCH_LOCK_FILE).display())),
        }
    }
    Ok(PatchesLock { dir, dir_handle, _file: file })
}

pub fn with_patches_lock<T>(workspace_dir: &Path, f: impl FnOnce(&PatchesLock) -> Result<T, String>) -> Result<T, String> {
    let lock = lock_patches(workspace_dir)?;
    f(&lock)
}

fn count_existing_patch_files(read_target: &Path, display_dir: &Path) -> Result<usize, String> {
    let mut count = 0usize;
    let mut scanned = 0usize;
    for entry in fs::read_dir(read_target).map_err(|e| format!("{}: {e}", display_dir.display()))? {
        scanned += 1;
        if scanned > MAX_PATCH_DIR_SCAN {
            return Err(format!("patches directory exceeds scan limit ({MAX_PATCH_DIR_SCAN})"));
        }
        let entry = entry.map_err(|e| format!("{}: {e}", display_dir.display()))?;
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) == Some("json")
            && path.file_stem().and_then(|s| s.to_str()).is_some_and(|s| !s.starts_with('.'))
        {
            count += 1;
        }
    }
    Ok(count)
}

pub fn save_workspace_patch_locked(lock: &PatchesLock, name: &str, file: &PatchSetFile) -> Result<PathBuf, String> {
    save_workspace_patch_mode_locked(lock, name, file, true)
}

pub fn save_workspace_patch_mode_locked(
    lock: &PatchesLock,
    name: &str,
    file: &PatchSetFile,
    overwrite: bool,
) -> Result<PathBuf, String> {
    validate_patch_name(name)?;
    if let Some(declared) = &file.name
        && declared != name
    {
        return Err(format!("patch file declares name {declared:?}, refusing write as {name:?}"));
    }
    let file_name = format!("{name}.json");
    let target = lock.child_path(&file_name);
    let display_path = lock.dir.join(&file_name);
    let replacing = match fs::symlink_metadata(&target) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(format!("{}: refusing symlink path", display_path.display()));
        }
        Ok(meta) if !meta.is_file() => {
            return Err(format!("{}: not a regular file", display_path.display()));
        }
        Ok(_) => {
            if !overwrite {
                return Err(format!("patch {name:?} already exists in patches/; pass overwrite=true to replace it"));
            }
            // Never overwrite an existing non-patch file (e.g. a bound input binary or overlay).
            let _ = read_patch_from_path(&target, &display_path)?;
            true
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => false,
        Err(e) => return Err(format!("{}: {e}", display_path.display())),
    };
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    let read_target = match &lock.dir_handle {
        Some(h) => {
            use std::os::fd::AsRawFd;
            PathBuf::from(format!("/proc/self/fd/{}", h.as_raw_fd()))
        }
        None => lock.dir.clone(),
    };
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    let read_target = lock.dir.clone();
    if !replacing && count_existing_patch_files(&read_target, &lock.dir)? >= MAX_PATCH_FILES {
        return Err(format!("workspace exceeds maximum patch count ({MAX_PATCH_FILES})"));
    }
    write_patch_in_dir(lock.dir_handle.as_ref(), &lock.dir, &file_name, file, overwrite)?;
    Ok(display_path)
}

pub fn save_workspace_patch(workspace_dir: &Path, name: &str, file: &PatchSetFile) -> Result<PathBuf, String> {
    with_patches_lock(workspace_dir, |lock| save_workspace_patch_locked(lock, name, file))
}

pub fn save_workspace_patch_mode(
    workspace_dir: &Path,
    name: &str,
    file: &PatchSetFile,
    overwrite: bool,
) -> Result<PathBuf, String> {
    with_patches_lock(workspace_dir, |lock| save_workspace_patch_mode_locked(lock, name, file, overwrite))
}

pub fn load_workspace_patch(workspace_dir: &Path, name: &str) -> Result<PatchSetFile, String> {
    validate_patch_name(name)?;
    let file_name = format!("{name}.json");
    let display = workspace_dir.join(PATCHES_DIR).join(&file_name);
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        let dir = pin_dir_chain(&workspace_dir.join(PATCHES_DIR), false)?;
        let target = pinned_child(&dir, &file_name);
        read_patch_from_path(&target, &display)
    }
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    {
        let _ = (workspace_dir, name);
        Err("symlink-safe patch store requires Linux x86/x86_64".into())
    }
}

pub fn remove_workspace_patch_locked(lock: &PatchesLock, name: &str) -> Result<bool, String> {
    validate_patch_name(name)?;
    let file_name = format!("{name}.json");
    let target = lock.child_path(&file_name);
    let display = lock.dir.join(&file_name);
    match fs::symlink_metadata(&target) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(format!("{}: refusing symlink path", display.display()));
        }
        Ok(meta) if !meta.is_file() => {
            return Err(format!("{}: not a regular file", display.display()));
        }
        Ok(_) => {}
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(format!("{}: {e}", display.display())),
    }
    fs::remove_file(&target).map_err(|e| format!("{}: {e}", display.display()))?;
    Ok(true)
}

pub fn remove_workspace_patch(workspace_dir: &Path, name: &str) -> Result<bool, String> {
    with_patches_lock(workspace_dir, |lock| remove_workspace_patch_locked(lock, name))
}

#[derive(Clone, Debug, Default)]
pub struct WorkspacePatchList {
    pub entries: Vec<(String, PatchSetFile)>,
    pub skipped: Vec<(String, String)>,
}

pub fn list_workspace_patches(workspace_dir: &Path) -> Result<Vec<(String, PatchSetFile)>, String> {
    let list = list_workspace_patches_tolerant(workspace_dir)?;
    if let Some((name, err)) = list.skipped.first() {
        return Err(format!("{name}: {err}"));
    }
    Ok(list.entries)
}

/// List valid patch files under `<workspace_dir>/patches/*.json`, skipping and
/// reporting malformed, non-patch, or invalid-name `.json` entries instead of aborting.
pub fn list_workspace_patches_tolerant(workspace_dir: &Path) -> Result<WorkspacePatchList, String> {
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        let dir = workspace_dir.join(PATCHES_DIR);
        let (pinned, read_target) = match pin_dir_chain(&dir, false) {
            Ok(h) => {
                use std::os::fd::AsRawFd;
                let rt = PathBuf::from(format!("/proc/self/fd/{}", h.as_raw_fd()));
                (h, rt)
            }
            Err(msg) => {
                // Distinguish missing directory from symlink/non-directory refusal.
                if matches!(fs::symlink_metadata(&dir), Err(e) if e.kind() == io::ErrorKind::NotFound)
                    && reject_symlink_chain(workspace_dir).is_ok()
                {
                    return Ok(WorkspacePatchList::default());
                }
                return Err(msg);
            }
        };
        let mut entries = Vec::new();
        let mut skipped = Vec::new();
        let mut scanned = 0usize;
        for entry in fs::read_dir(&read_target).map_err(|e| format!("{}: {e}", dir.display()))? {
            scanned += 1;
            if scanned > MAX_PATCH_DIR_SCAN {
                return Err(format!("patches directory exceeds scan limit ({MAX_PATCH_DIR_SCAN})"));
            }
            let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
            let os_name = entry.file_name();
            let Some(file_name) = os_name.to_str() else { continue };
            let Some(stem) = file_name.strip_suffix(".json") else { continue };
            if stem.starts_with('.') {
                continue;
            }
            if entries.len() >= MAX_PATCH_FILES {
                return Err(format!("workspace exceeds maximum patch count ({MAX_PATCH_FILES})"));
            }
            if let Err(err) = validate_patch_name(stem) {
                skipped.push((file_name.to_owned(), err));
                continue;
            }
            let target = pinned_child(&pinned, file_name);
            match read_patch_from_path(&target, &dir.join(file_name)) {
                Ok(file) => entries.push((stem.to_owned(), file)),
                Err(err) => skipped.push((file_name.to_owned(), err)),
            }
        }
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        skipped.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(WorkspacePatchList { entries, skipped })
    }
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    {
        let _ = workspace_dir;
        Err("symlink-safe patch store requires Linux x86/x86_64".into())
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct PatchEditDiff {
    pub addr: String,
    pub status: &'static str,
    pub before: Option<PatchEditFile>,
    pub after: Option<PatchEditFile>,
}

/// Compare two patch sets by edit address (added, removed, changed).
pub fn diff_patch_sets(before: &PatchSet, after: &PatchSet) -> Vec<PatchEditDiff> {
    let mut by_addr: BTreeMap<u64, (Option<&PatchEdit>, Option<&PatchEdit>)> = BTreeMap::new();
    for edit in before.edits() {
        by_addr.entry(edit.addr()).or_default().0 = Some(edit);
    }
    for edit in after.edits() {
        by_addr.entry(edit.addr()).or_default().1 = Some(edit);
    }
    let mut diffs = Vec::new();
    for (addr, (b, a)) in by_addr {
        let status = match (b, a) {
            (None, Some(_)) => "added",
            (Some(_), None) => "removed",
            (Some(x), Some(y))
                if x.original() != y.original() || x.replacement() != y.replacement() || x.label() != y.label() =>
            {
                "changed"
            }
            _ => continue,
        };
        diffs.push(PatchEditDiff {
            addr: format!("{addr:#x}"),
            status,
            before: b.map(PatchEditFile::from_edit),
            after: a.map(PatchEditFile::from_edit),
        });
    }
    diffs
}

/// Produce patched raw file bytes without modifying the source file on disk.
///
/// Authenticates `raw_file_bytes` against `base` / `rev` (`base_sha1`, target,
/// placement, and `revision_id`). For ELF/PE, translates edits strictly through
/// all file-backed mappings (`code` + `data`), refusing unbacked/BSS bytes and
/// refusing file-offset aliases that map to multiple virtual addresses.
/// For GBA/N64, returns the patched ROM bytes (normalized z64 order for N64).
pub fn export_patched_bytes(
    base: &AdmittedImage,
    raw_file_bytes: &[u8],
    rev: &ImageRevision,
) -> Result<Vec<u8>, String> {
    if rev.base_sha1() != base.digest() {
        return Err("revision base_sha1 does not match base image".into());
    }
    if rev.admitted_image().target() != base.target()
        || rev.admitted_image().load_base() != base.load_base()
    {
        return Err("revision target or placement does not match base image".into());
    }
    let expected_rev = RevisionId::compute(base.digest(), base.target(), base.load_base(), rev.patches());
    if rev.revision_id() != expected_rev {
        return Err("revision_id does not match base image and patch set".into());
    }
    match rev.admitted_image().bytes() {
        ir_image::ImageBytes::Gba { rom, .. } => {
            let raw_sha1 = ir_image::hex_digest(arch_common::image_sha1(raw_file_bytes));
            if raw_sha1 != rev.base_sha1() {
                return Err(format!(
                    "raw GBA ROM SHA-1 mismatch: got {raw_sha1}, expected {}",
                    rev.base_sha1()
                ));
            }
            Ok(rom.clone())
        }
        ir_image::ImageBytes::N64(img) => {
            let parsed = ir_image::n64::Image::parse(raw_file_bytes.to_vec())?;
            let raw_sha1 = ir_image::hex_digest(parsed.sha1);
            if raw_sha1 != rev.base_sha1() {
                return Err(format!(
                    "raw N64 ROM normalized SHA-1 mismatch: got {raw_sha1}, expected {}",
                    rev.base_sha1()
                ));
            }
            Ok(img.normalized.clone())
        }
        ir_image::ImageBytes::Elf(_) | ir_image::ImageBytes::Pe(_) => {
            let raw_sha1 = ir_image::hex_digest(arch_common::image_sha1(raw_file_bytes));
            if raw_sha1 != rev.base_sha1() {
                return Err(format!(
                    "raw image SHA-1 mismatch: got {raw_sha1}, expected {}",
                    rev.base_sha1()
                ));
            }
            let mut out = raw_file_bytes.to_vec();
            let mappings = base.file_backed_mappings();
            for edit in rev.patches().edits() {
                let edit_len = edit.len() as u64;
                let edit_end = edit.end();
                let mut matches = mappings.iter().filter(|m| {
                    let m_end = m.guest.pc.saturating_add(m.len);
                    edit.addr() >= m.guest.pc && edit_end <= m_end
                });
                let Some(m) = matches.next() else {
                    return Err(format!(
                        "patch edit at {:#x} ({edit_len} bytes) has no contiguous backing file mapping (BSS/zero-fill?)",
                        edit.addr()
                    ));
                };
                if matches.next().is_some() {
                    return Err(format!(
                        "patch edit at {:#x} matches multiple overlapping virtual mappings",
                        edit.addr()
                    ));
                }
                let file_off = m
                    .file_offset
                    .checked_add(edit.addr() - m.guest.pc)
                    .ok_or_else(|| format!("file offset overflow for patch edit at {:#x}", edit.addr()))?;
                let file_end = file_off
                    .checked_add(edit_len)
                    .ok_or_else(|| format!("file end overflow for patch edit at {:#x}", edit.addr()))?;
                // Reject aliased file offsets mapped to any other virtual address.
                for other in &mappings {
                    let other_end = other.file_offset.saturating_add(other.len);
                    if other.guest.pc != m.guest.pc
                        && file_off < other_end
                        && other.file_offset < file_end
                    {
                        return Err(format!(
                            "patch edit at {:#x} overlaps aliased file offset {file_off:#x} (also mapped at {:#x})",
                            edit.addr(),
                            other.guest.pc
                        ));
                    }
                }
                let off = usize::try_from(file_off)
                    .map_err(|_| format!("file offset overflow for patch edit at {:#x}", edit.addr()))?;
                let slot = out
                    .get_mut(off..off + edit.len())
                    .ok_or_else(|| format!("patch edit at {:#x} exceeds raw file length", edit.addr()))?;
                if slot != edit.original() {
                    return Err(format!(
                        "raw file bytes at offset {off:#x} (VA {:#x}) disagree with patch edit original bytes",
                        edit.addr()
                    ));
                }
                slot.copy_from_slice(edit.replacement());
            }
            Ok(out)
        }
    }
}

fn normalize_overlay_sel(sel: PcSelector, is_arm: bool) -> PcSelector {
    if is_arm { sel.arm() } else { sel }
}

fn base_inst_span_len(base: &AdmittedImage, sel: PcSelector, fallback_ctx: u32) -> u64 {
    let ctx = ir_core::ast::ContextId(sel.context.unwrap_or(fallback_ctx));
    if let Ok(exec_pc) = base.target().pc(ctx, sel.pc)
        && let Ok(Some(lifted)) = base.decode(exec_pc)
        && lifted.len > 0
    {
        return lifted.len as u64;
    }
    1
}

/// Re-bind presentation-only `Overlay v2` metadata onto `rev` in memory.
///
/// Function names, structs, enums, and site notes carry over via existing
/// `PcSelector` / `<entry>@<source>` anchors. Any site or function
/// overlapping patched bytes (including bytes inside a multi-byte base
/// instruction) is recorded in `patched_functions` / `patched_sites`, and
/// existing comments are suffixed with [`PATCHED_OVERLAY_MARKER`] without
/// fabricating provenance on commentless notes.
/// `overlay.json` on disk is never modified.
pub fn rebind_overlay_for_revision(
    overlay: &Overlay,
    base: &AdmittedImage,
    rev: &ImageRevision,
    func_bounds: Option<(u64, u64)>,
    patched_site_pcs: &BTreeSet<(Option<u32>, u64)>,
) -> ReboundOverlay {
    let mut out = overlay.clone();
    let mut patched_functions = BTreeSet::new();
    let mut patched_sites = BTreeSet::new();
    let mut patched_globals = BTreeSet::new();
    if !rev.is_patched() {
        return ReboundOverlay { overlay: out, patched_functions, patched_sites, patched_globals };
    }
    let is_arm = matches!(base.target().identity().0, "gba" | "arm");
    let base_funcs = base.symbols().functions();
    let base_scopes = base.executable().scopes();
    for (key, note) in &mut out.functions {
        let is_dirty = PcSelector::parse(key).map(|s| normalize_overlay_sel(s, is_arm)).is_some_and(|sel| {
            let matching_scopes: Vec<(u64, u64)> = base_scopes
                .iter()
                .filter(|(pc, _, _)| pc.1 == sel.pc && sel.context.is_none_or(|c| pc.0 == c))
                .map(|&(_, start, end)| (start, end))
                .collect();
            let scope_dirty = matching_scopes
                .iter()
                .any(|&(start, end)| rev.patches().overlaps(start, end.saturating_sub(start)));
            if scope_dirty {
                return true;
            }
            if let Some((start, end)) = func_bounds
                && sel.pc >= start
                && sel.pc < end
                && rev.patches().overlaps(start, end.saturating_sub(start))
            {
                return true;
            }
            if !matching_scopes.is_empty()
                || (func_bounds.is_some_and(|(start, end)| sel.pc >= start && sel.pc < end))
            {
                return false;
            }
            if let Some((_, (_, size))) = base_funcs
                .iter()
                .find(|(addr, _)| addr.pc == sel.pc && sel.context.is_none_or(|c| addr.context.0 == c))
                && *size > 0
            {
                return rev.is_symbol_patched(sel.pc, *size);
            }
            let len = if is_arm && sel.context.is_none() {
                // Bare GBA function keys may decode in either ARM (ctx 0) or Thumb (ctx 1).
                base_inst_span_len(base, sel, 0).max(base_inst_span_len(base, sel, 1))
            } else {
                base_inst_span_len(base, sel, 0)
            };
            rev.patches().overlaps(sel.pc, len)
                || patched_site_pcs.contains(&(sel.context, sel.pc))
                || patched_site_pcs.contains(&(None, sel.pc))
        });
        if is_dirty {
            patched_functions.insert(key.clone());
            append_marker(&mut note.comment);
        }
    }
    for (key, note) in &mut out.globals {
        let addr_opt = PcSelector::parse(key)
            .map(|s| s.pc)
            .or_else(|| parse_hex_u64(key, "global addr").ok());
        if let Some(addr) = addr_opt {
            let span_len = base
                .symbols()
                .objects()
                .iter()
                .filter(|obj| !obj.import && obj.base == addr && obj.size > 0)
                .map(|obj| obj.size)
                .max()
                .unwrap_or(1);
            if rev.patches().overlaps(addr, span_len) {
                patched_globals.insert(key.clone());
                append_marker(&mut note.comment);
            }
        }
    }
    for (key, note) in &mut out.site_notes {
        let parsed = match key.split_once('@') {
            Some((entry_s, src_s)) => PcSelector::parse(entry_s)
                .map(|s| normalize_overlay_sel(s, is_arm))
                .zip(PcSelector::parse(src_s).map(|s| normalize_overlay_sel(s, is_arm)))
                .map(|(entry_sel, src_sel)| (Some(entry_sel), src_sel)),
            None => PcSelector::parse(key).map(|s| (None, normalize_overlay_sel(s, is_arm))),
        };
        let is_dirty = parsed.is_some_and(|(_entry_sel, src_sel)| {
            // Canonical Overlay v2 keys encode context 0 by omitting `/ctxN`;
            // never inherit the entry's context onto a bare source PC.
            let len = base_inst_span_len(base, src_sel, 0);
            if rev.patches().overlaps(src_sel.pc, len) {
                return true;
            }
            patched_site_pcs.contains(&(src_sel.context, src_sel.pc))
                || patched_site_pcs.contains(&(None, src_sel.pc))
        });
        if is_dirty {
            patched_sites.insert(key.clone());
            append_marker(&mut note.comment);
        }
    }
    ReboundOverlay { overlay: out, patched_functions, patched_sites, patched_globals }
}

fn append_marker(slot: &mut Option<Stamped<String>>) {
    if let Some(stamped) = slot
        && !stamped.value.contains(PATCHED_OVERLAY_MARKER)
    {
        stamped.value = format!("{} {PATCHED_OVERLAY_MARKER}", stamped.value);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_image::{AdmissionPolicy, ImageSource, PlacementRequest, admit};
    use ir_index::overlay::{FunctionNote, OVERLAY_VERSION, OverlayProvenance, SiteNote};

    #[test]
    fn patch_store_validates_names_symlinks_bindings_and_rebinds_overlay_read_only() {
        for bad in ["", "../escape", "a/b", ".hidden", "foo..bar", "foo.", "base", "BASE", "CON", "con.txt", "com1", "a b"] {
            assert!(validate_patch_name(bad).is_err(), "accepted bad name {bad:?}");
        }
        assert!(validate_patch_name("noclip_v1").is_ok());
        assert!(parse_hex_u64("+100", "addr").is_err());

        let rom = vec![0u8; 0x200];
        let base = admit(
            ImageSource::Gba { rom: &rom, symbols: None },
            PlacementRequest::default(),
            AdmissionPolicy::AllowRawCartridge,
        )
        .expect("gba base");
        let ps = PatchSet::from_edits(vec![
            PatchEdit::new(0x0800_0100, vec![0, 0], vec![0x00, 0xbf], Some("nop".into())).expect("e"),
        ])
        .expect("ps");
        let rev = base.with_patch_set(ps).expect("rev");
        let file = PatchSetFile::from_revision(Some("noclip".into()), &rev);

        let dir = std::env::temp_dir().join(format!("ir-wb-patch-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
        {
            let saved = save_workspace_patch(&dir, "noclip", &file).expect("save");
            assert!(saved.ends_with("patches/noclip.json"));
            let loaded = load_workspace_patch(&dir, "noclip").expect("load");
            assert_eq!(loaded.format_version, PATCH_SET_VERSION);
            let applied = loaded.bind_and_apply(&base).expect("apply");
            assert_eq!(applied.revision_id(), rev.revision_id());

            let listed = list_workspace_patches(&dir).expect("list");
            assert_eq!(listed.len(), 1);
            assert_eq!(listed[0].0, "noclip");

            let link = dir.join("patches/link.json");
            std::os::unix::fs::symlink(dir.join("patches/noclip.json"), &link).expect("symlink");
            assert!(read_patch_file(&link).is_err());
            assert!(write_patch_file(&link, &file).is_err());
            let dangling = dir.join("patches/dangling.json");
            std::os::unix::fs::symlink(dir.join("patches/nonexistent.json"), &dangling).expect("dangling");
            assert!(remove_workspace_patch(&dir, "dangling").is_err());
            let _ = fs::remove_file(&dangling);
            let outside_link = dir.join("link_parent");
            std::os::unix::fs::symlink(&dir, &outside_link).expect("parent symlink");
            assert!(save_workspace_patch(&outside_link.join("nested"), "escape", &file).is_err());
            assert!(load_workspace_patch(&outside_link, "noclip").is_err());
            let _ = fs::remove_file(&outside_link);

            assert!(save_workspace_patch(&dir, "other", &file).is_err());
        }
        #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
        {
            assert!(save_workspace_patch(&dir, "noclip", &file).is_err());
            assert!(load_workspace_patch(&dir, "noclip").is_err());
            assert!(list_workspace_patches(&dir).is_err());
        }

        // Wrong base_sha1, tampered revision_id, and bogus nonzero revision_id rejected on all hosts.
        let mut bad_sha = file.clone();
        bad_sha.base_sha1 = "f".repeat(40);
        assert!(bad_sha.bind_and_apply(&base).is_err());
        let mut bad_rev = file.clone();
        bad_rev.revision_id = RevisionId::BASE.to_id_string();
        assert!(bad_rev.bind_and_apply(&base).is_err());
        let mut bad_empty = PatchSetFile::new_empty(Some("empty".into()), &base);
        bad_empty.revision_id = rev.revision_id().to_id_string();
        assert!(bad_empty.validate_and_decode().is_err());
        let mut bad_id = file.clone();
        bad_id.revision_id = "f".repeat(64);
        assert!(bad_id.validate_and_decode().is_err());
        let exported = export_patched_bytes(&base, &rom, &rev).expect("export");
        assert_eq!(&exported[0x100..0x102], &[0x00, 0xbf]);
        assert_eq!(&rom[0x100..0x102], &[0x00, 0x00], "base ROM bytes stay untouched");
        // Tampered raw input byte rejected even outside patched span.
        let mut wrong_raw = rom.clone();
        wrong_raw[0x1ff] ^= 0x1;
        assert!(export_patched_bytes(&base, &wrong_raw, &rev).is_err());
        assert_eq!(diff_patch_sets(&PatchSet::empty(), rev.patches()).len(), 1);

        // Overlay v2 re-binding marks patched function & site without touching disk overlay.
        let mut ov = Overlay {
            overlay_version: OVERLAY_VERSION,
            revision: 1,
            image_sha1: base.digest().to_owned(),
            image_base: Some(0x0800_0000),
            functions: Default::default(),
            globals: Default::default(),
            structs: Default::default(),
            enums: Default::default(),
            site_notes: Default::default(),
        };
        ov.functions.insert(
            "0x08000100".into(),
            FunctionNote {
                name: Some(Stamped::new("fn_patched".into(), OverlayProvenance::Analyst)),
                ..Default::default()
            },
        );
        ov.site_notes.insert(
            "0x08000100/ctx1@0x08000101/ctx1".into(),
            SiteNote {
                comment: Some(Stamped::new("orig note".into(), OverlayProvenance::Analyst)),
                ..Default::default()
            },
        );
        ov.site_notes.insert(
            "0x08000101".into(),
            SiteNote {
                comment: Some(Stamped::new("thumb odd key".into(), OverlayProvenance::Analyst)),
                ..Default::default()
            },
        );
        ov.site_notes.insert(
            "0x08000100/ctx1@0x08000180/ctx1".into(),
            SiteNote {
                comment: Some(Stamped::new("clean note".into(), OverlayProvenance::Analyst)),
                ..Default::default()
            },
        );
        let orig_ov = ov.clone();
        let rebound = rebind_overlay_for_revision(&ov, &base, &rev, Some((0x0800_0100, 0x0800_0120)), &BTreeSet::new());
        assert_eq!(ov, orig_ov, "original overlay must stay untouched");
        assert!(rebound.patched_functions.contains("0x08000100"));
        assert!(
            rebound.overlay.functions["0x08000100"].comment.is_none(),
            "commentless dirty function must not synthesize fake [overlay:agent] comment provenance"
        );
        assert!(rebound.patched_sites.contains("0x08000100/ctx1@0x08000101/ctx1"));
        assert!(rebound.patched_sites.contains("0x08000101"));
        assert!(!rebound.patched_sites.contains("0x08000100/ctx1@0x08000180/ctx1"));
        assert!(
            rebound.overlay.site_notes["0x08000100/ctx1@0x08000101/ctx1"]
                .comment_str()
                .expect("comment")
                .contains(PATCHED_OVERLAY_MARKER)
        );
        assert_eq!(
            rebound.overlay.site_notes["0x08000100/ctx1@0x08000180/ctx1"].comment_str(),
            Some("clean note")
        );

        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
        {
            assert!(remove_workspace_patch(&dir, "noclip").expect("remove"));
            assert!(!remove_workspace_patch(&dir, "noclip").expect("remove missing"));
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    #[test]
    fn write_new_file_safe_is_exclusive_symlink_safe_and_lock_serializes() {
        use std::os::unix::fs::PermissionsExt;
        let dir = std::env::temp_dir().join(format!("ir-wb-safe-export-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("mkdir");
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).expect("chmod 0700");

        let dst = dir.join("out.bin");
        write_new_file_safe(&dst, b"first").expect("initial exclusive write");
        assert_eq!(fs::read(&dst).expect("read"), b"first");
        assert!(write_new_file_safe(&dst, b"second").is_err(), "must refuse overwrite");
        assert_eq!(fs::read(&dst).expect("read preserved"), b"first", "failed write must preserve existing file");

        let link = dir.join("link.bin");
        std::os::unix::fs::symlink(&dst, &link).expect("symlink");
        assert!(write_new_file_safe(&link, b"via-link").is_err(), "must refuse symlink destination");
        assert_eq!(fs::read(&dst).expect("read via target"), b"first");

        let dangling = dir.join("dangling.bin");
        std::os::unix::fs::symlink(dir.join("never.bin"), &dangling).expect("dangling");
        assert!(write_new_file_safe(&dangling, b"via-dangling").is_err(), "must refuse dangling symlink");
        assert!(!dir.join("never.bin").exists());

        // Verify no leftover staging dirs/temp files remain in dir.
        let names: Vec<String> = fs::read_dir(&dir)
            .expect("readdir")
            .map(|e| e.expect("ent").file_name().to_string_lossy().into_owned())
            .collect();
        assert!(names.iter().all(|n| !n.contains(".tmp.") && !n.contains(".stage.")), "unexpected temp entries: {names:?}");

        // Verify with_patch_file_lock genuinely serializes against another holder of `.patches.lock`.
        let lock_target = dir.join("patch.json");
        let (tx_locked, rx_locked) = std::sync::mpsc::channel();
        let (tx_release, rx_release) = std::sync::mpsc::channel();
        let dir_clone = dir.clone();
        let holder = std::thread::spawn(move || {
            let lock_file = OpenOptions::new()
                .create(true)
                .read(true)
                .write(true)
                .truncate(false)
                .open(dir_clone.join(PATCH_LOCK_FILE))
                .expect("open lock");
            lock_file.try_lock().expect("holder acquires shared .patches.lock");
            tx_locked.send(()).expect("notify locked");
            let _ = rx_release.recv();
            drop(lock_file);
        });
        rx_locked.recv().expect("wait holder");
        let entered = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let entered_clone = std::sync::Arc::clone(&entered);
        let waiter_path = lock_target.clone();
        let waiter = std::thread::spawn(move || {
            with_patch_file_lock(&waiter_path, |_| {
                entered_clone.store(true, Ordering::SeqCst);
                Ok(42usize)
            })
        });
        std::thread::sleep(Duration::from_millis(40));
        assert!(!entered.load(Ordering::SeqCst), "waiter must block while .patches.lock is held");
        tx_release.send(()).expect("release holder");
        holder.join().expect("holder join");
        assert_eq!(waiter.join().expect("waiter join").expect("lock ok"), 42);
        assert!(entered.load(Ordering::SeqCst));
        let _ = fs::remove_dir_all(&dir);
    }
}
