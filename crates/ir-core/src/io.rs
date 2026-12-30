//! Bounded reads and safe atomic artifact publication for analysis tools.
use std::{
    ffi::OsString,
    fmt::Display,
    fs::{self, File, OpenOptions},
    io::{self, BufWriter, Read, Write},
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

/// Upper bound for raw ELF/PE executable files admitted from disk (1 GiB).
pub const MAX_EXECUTABLE_BYTES: usize = 1 << 30;

/// Publication policy for [`write_atomic_with`] and [`write_atomic_bytes`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WritePolicy {
    /// Atomically replace any existing target via rename.
    Replace,
    /// Refuse to overwrite any existing file or symlink at the target path.
    CreateNew,
}

static TEMP_NONCE: AtomicU64 = AtomicU64::new(1);

#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
const LINUX_O_DIRECTORY: i32 = 0o200000;
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
const LINUX_O_NOFOLLOW: i32 = 0o400000;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const LINUX_O_DIRECTORY: i32 = 0o40000;
#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
const LINUX_O_NOFOLLOW: i32 = 0o100000;
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
const LINUX_O_NONBLOCK_CLOEXEC: i32 = 0o4000 | 0o2000000;

/// Reject overlarge files before allocating. Also enforce the limit while reading:
/// metadata alone cannot bound a file that grows after opening.
pub fn read_file(path: &Path, limit: usize) -> io::Result<Vec<u8>> {
    read_file_with_metadata(path, limit).map(|(_, bytes)| bytes)
}

/// Same bounded nonblocking regular-file read as [`read_file`], also returning
/// metadata captured from the opened file descriptor.
pub fn read_file_with_metadata(path: &Path, limit: usize) -> io::Result<(fs::Metadata, Vec<u8>)> {
    // Open with O_NONBLOCK on Unix so a regular-file-to-FIFO swap between stat
    // and open fails immediately on the open descriptor instead of blocking.
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(LINUX_O_NONBLOCK_CLOEXEC);
    }
    let mut file = opts.open(path)?;
    let too_large = || io::Error::new(io::ErrorKind::InvalidData, format!("file exceeds {limit}-byte limit"));
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
    }
    let len = meta.len();
    if len > limit as u64 { return Err(too_large()); }
    let mut bytes = Vec::with_capacity(len as usize);
    (&mut file).take(limit as u64).read_to_end(&mut bytes)?;
    if bytes.len() == limit {
        match file.read_exact(&mut [0]) {
            Ok(()) => return Err(too_large()),
            Err(error) if error.kind() == io::ErrorKind::UnexpectedEof => (),
            Err(error) => return Err(error),
        }
    }
    Ok((meta, bytes))
}

/// Canonicalize `path`'s parent directory and join its leaf name so outputs that
/// do not yet exist can still be compared for aliasing before analysis starts.
pub fn path_identity(path: &Path) -> io::Result<PathBuf> {
    let raw = path.as_os_str().as_encoded_bytes();
    if raw.ends_with(b"/") || cfg!(windows) && raw.ends_with(b"\\") {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected output filename"));
    }
    let name = path
        .file_name()
        .filter(|n| !n.is_empty() && *n != "." && *n != "..")
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "expected output filename"))?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    Ok(parent.canonicalize()?.join(name))
}

/// Return true if `a` and `b` refer to the same file or would resolve to the
/// same directory entry (including symlinks and Unix hard links).
pub fn paths_alias(a: &Path, b: &Path) -> bool {
    if a == b {
        return true;
    }
    if let (Ok(ca), Ok(cb)) = (fs::canonicalize(a), fs::canonicalize(b))
        && ca == cb
    {
        return true;
    }
    if let (Ok(ia), Ok(ib)) = (path_identity(a), path_identity(b))
        && ia == ib
    {
        return true;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if let (Ok(ma), Ok(mb)) = (fs::metadata(a), fs::metadata(b))
            && ma.dev() == mb.dev()
            && ma.ino() == mb.ino()
        {
            return true;
        }
    }
    false
}

/// Preflight output paths against input paths and against each other before
/// running expensive analysis. Refuses overwriting any input and refuses
/// distinct output flags resolving to the same destination.
pub fn reject_output_aliasing(
    outputs: &[(&str, &Path)],
    inputs: &[(&str, &Path)],
) -> Result<(), String> {
    for (out_role, out_path) in outputs {
        // Validate parent + filename up front so bad paths fail before work.
        let _ = path_identity(out_path)
            .map_err(|e| format!("{}: {e}", out_path.display()))?;
        for (in_role, in_path) in inputs {
            if paths_alias(out_path, in_path) {
                return Err(format!(
                    "refusing to overwrite {in_role} ({}) with {out_role} ({})",
                    in_path.display(),
                    out_path.display()
                ));
            }
        }
    }
    for (i, (role_a, path_a)) in outputs.iter().enumerate() {
        for (role_b, path_b) in &outputs[i + 1..] {
            if paths_alias(path_a, path_b) {
                return Err(format!(
                    "{role_a} and {role_b} must have different output paths ({})",
                    path_a.display()
                ));
            }
        }
    }
    Ok(())
}

fn unique_temp_suffix() -> String {
    let nonce = TEMP_NONCE.fetch_add(1, Ordering::Relaxed);
    let mut rand = [0u8; 8];
    let got_random = File::open("/dev/urandom")
        .and_then(|mut f| f.read_exact(&mut rand))
        .is_ok();
    if !got_random {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0u128, |d| d.as_nanos());
        rand = (nanos as u64 ^ (nonce.wrapping_mul(0x9e37_79b9_7f4a_7c15))).to_le_bytes();
    }
    let mut hex = String::with_capacity(16);
    for b in rand {
        use std::fmt::Write as _;
        let _ = write!(hex, "{b:02x}");
    }
    format!("{}.{nonce}.{hex}", std::process::id())
}

/// A preflighted output destination pinned to the resolved parent directory
/// descriptor so parent-symlink swaps between preflight and publication cannot
/// redirect writes onto an input path.
#[derive(Debug)]
pub struct PinnedOutput {
    display: PathBuf,
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
    parent_path: PathBuf,
    leaf: OsString,
    policy: WritePolicy,
    #[cfg(unix)]
    parent_dir: File,
}

impl PinnedOutput {
    /// Validate `path`, verify `CreateNew` non-existence up front, and pin the
    /// resolved parent directory descriptor.
    pub fn prepare(path: &Path, policy: WritePolicy) -> Result<Self, String> {
        let resolved = path_identity(path).map_err(|e| format!("{}: {e}", path.display()))?;
        let parent_path = resolved
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."))
            .to_path_buf();
        let leaf = resolved
            .file_name()
            .expect("validated filename")
            .to_os_string();
        #[cfg(unix)]
        let parent_dir = {
            let mut opts = OpenOptions::new();
            opts.read(true);
            #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.custom_flags(LINUX_O_DIRECTORY | LINUX_O_NOFOLLOW | 0o2000000);
            }
            opts.open(&parent_path)
                .map_err(|e| format!("{}: {e}", path.display()))?
        };
        let pinned_target = {
            #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
            {
                use std::os::fd::AsRawFd;
                PathBuf::from(format!("/proc/self/fd/{}", parent_dir.as_raw_fd())).join(&leaf)
            }
            #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
            {
                parent_path.join(&leaf)
            }
        };
        if policy == WritePolicy::CreateNew && fs::symlink_metadata(&pinned_target).is_ok() {
            return Err(format!(
                "{}: {}",
                path.display(),
                io::Error::from(io::ErrorKind::AlreadyExists)
            ));
        }
        Ok(Self {
            display: path.to_path_buf(),
            #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
            parent_path,
            leaf,
            policy,
            #[cfg(unix)]
            parent_dir,
        })
    }

    fn base_dir(&self) -> PathBuf {
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
        {
            use std::os::fd::AsRawFd;
            PathBuf::from(format!("/proc/self/fd/{}", self.parent_dir.as_raw_fd()))
        }
        #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
        {
            self.parent_path.clone()
        }
    }

    /// Return the pinned parent directory path (`/proc/self/fd/<fd>` on Linux).
    pub fn pinned_parent(&self) -> PathBuf {
        self.base_dir()
    }

    /// Return the validated leaf filename within [`Self::pinned_parent`].
    pub fn leaf(&self) -> &std::ffi::OsStr {
        &self.leaf
    }

    /// Pin an output directly to an already-open parent directory descriptor
    /// without canonicalizing or reopening the parent directory by path.
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
    pub fn from_dir_fd(
        parent_dir: File,
        leaf: OsString,
        display: PathBuf,
        policy: WritePolicy,
    ) -> Result<Self, String> {
        let raw = leaf.as_encoded_bytes();
        if raw.is_empty()
            || raw == b"."
            || raw == b".."
            || raw.contains(&b'/')
            || raw.contains(&b'\0')
        {
            return Err(format!("{}: expected output filename", display.display()));
        }
        let meta = parent_dir
            .metadata()
            .map_err(|e| format!("{}: {e}", display.display()))?;
        if !meta.is_dir() {
            return Err(format!("{}: pinned parent is not a directory", display.display()));
        }
        use std::os::fd::AsRawFd;
        let pinned_target = PathBuf::from(format!("/proc/self/fd/{}", parent_dir.as_raw_fd())).join(&leaf);
        if policy == WritePolicy::CreateNew && fs::symlink_metadata(&pinned_target).is_ok() {
            return Err(format!(
                "{}: {}",
                display.display(),
                io::Error::from(io::ErrorKind::AlreadyExists)
            ));
        }
        Ok(Self { display, leaf, policy, parent_dir })
    }

    /// Return true iff this pinned output destination aliases `other_path`
    /// (same pinned parent directory + leaf, or same existing target inode).
    pub fn aliases_path(&self, other_path: &Path) -> bool {
        let pinned_target = self.base_dir().join(&self.leaf);
        if paths_alias(&pinned_target, other_path) || paths_alias(&self.display, other_path) {
            return true;
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if let Ok(pm) = self.parent_dir.metadata() {
                if let Ok(other_id) = path_identity(other_path)
                    && let Some(other_leaf) = other_id.file_name()
                    && other_leaf == self.leaf
                    && let Some(other_parent) = other_id.parent()
                    && let Ok(om) = fs::metadata(other_parent)
                    && om.dev() == pm.dev()
                    && om.ino() == pm.ino()
                {
                    return true;
                }
                if let (Ok(tm), Ok(om)) = (fs::metadata(&pinned_target), fs::metadata(other_path))
                    && tm.dev() == om.dev()
                    && tm.ino() == om.ino()
                {
                    return true;
                }
            }
        }
        false
    }

    /// Return true iff two pinned outputs target the same destination directory entry or inode.
    fn aliases_pinned(&self, other: &Self) -> bool {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            if let (Ok(pa), Ok(pb)) = (self.parent_dir.metadata(), other.parent_dir.metadata())
                && pa.dev() == pb.dev()
                && pa.ino() == pb.ino()
                && self.leaf == other.leaf
            {
                return true;
            }
        }
        let target_a = self.base_dir().join(&self.leaf);
        let target_b = other.base_dir().join(&other.leaf);
        paths_alias(&target_a, &target_b) || paths_alias(&self.display, &other.display)
    }

    /// Stage payload inside a private `0o700` staging directory under the pinned
    /// parent directory (on Linux), flush + `sync_all()`, verify staged inode
    /// identity, publish atomically, and sync the pinned parent directory.
    /// Returns the published file length in bytes.
    pub fn write_atomic_with_len<E: Display>(
        self,
        write: impl FnOnce(&mut BufWriter<File>) -> Result<(), E>,
    ) -> Result<u64, String> {
        self.write_atomic_inner(write, || Ok(()))
            .map(|(len, _)| len)
    }

    fn write_atomic_inner<E: Display>(
        self,
        write: impl FnOnce(&mut BufWriter<File>) -> Result<(), E>,
        before_rename: impl FnOnce() -> Result<(), String>,
    ) -> Result<(u64, Option<(u64, u64)>), String> {
        let base = self.base_dir();
        let target = base.join(&self.leaf);
        if self.policy == WritePolicy::CreateNew && fs::symlink_metadata(&target).is_ok() {
            return Err(format!(
                "{}: {}",
                self.display.display(),
                io::Error::from(io::ErrorKind::AlreadyExists)
            ));
        }
        let suffix = unique_temp_suffix();
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")))]
        {
            use std::os::fd::AsRawFd;
            use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
            let proc_uid = fs::metadata("/proc/self")
                .map_err(|e| format!("{}: {e}", self.display.display()))?
                .uid();
            let stage_path = base.join(format!(".ir.stage.{suffix}"));
            fs::DirBuilder::new()
                .mode(0o700)
                .create(&stage_path)
                .map_err(|e| format!("{}: {e}", self.display.display()))?;
            let stage_fd = OpenOptions::new()
                .read(true)
                .custom_flags(LINUX_O_DIRECTORY | LINUX_O_NOFOLLOW | 0o2000000) // O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC
                .open(&stage_path)
                .map_err(|_| format!("{}: staging dir unexpectedly replaced", self.display.display()))?;
            let stage_meta = stage_fd
                .metadata()
                .map_err(|e| format!("{}: {e}", self.display.display()))?;
            if !stage_meta.is_dir() || (stage_meta.mode() & 0o777) != 0o700 || stage_meta.uid() != proc_uid {
                return Err(format!(
                    "{}: staging dir ownership or permissions unexpectedly changed",
                    self.display.display()
                ));
            }
            let tmp = PathBuf::from(format!("/proc/self/fd/{}/payload", stage_fd.as_raw_fd()));
            let result = (|| -> Result<(u64, Option<(u64, u64)>), String> {
                let file = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .mode(0o600)
                    .custom_flags(LINUX_O_NOFOLLOW | 0o2000000) // O_NOFOLLOW | O_CLOEXEC
                    .open(&tmp)
                    .map_err(|e| e.to_string())?;
                let mut writer = BufWriter::new(file);
                write(&mut writer).map_err(|e| e.to_string())?;
                writer.flush().map_err(|e| e.to_string())?;
                let file = writer.into_inner().map_err(|e| e.into_error().to_string())?;
                file.sync_all().map_err(|e| e.to_string())?;
                let open_meta = file.metadata().map_err(|e| e.to_string())?;
                let link_meta = fs::symlink_metadata(&tmp).map_err(|e| e.to_string())?;
                if !link_meta.is_file() || link_meta.dev() != open_meta.dev() || link_meta.ino() != open_meta.ino() {
                    return Err("staged file inode changed before publish".into());
                }
                before_rename()?;
                match self.policy {
                    WritePolicy::Replace => {
                        fs::rename(&tmp, &target).map_err(|e| e.to_string())?;
                    }
                    WritePolicy::CreateNew => {
                        fs::hard_link(&tmp, &target).map_err(|e| e.to_string())?;
                        let _ = fs::remove_file(&tmp);
                    }
                }
                let len = open_meta.len();
                let staged_id = Some((open_meta.dev(), open_meta.ino()));
                drop(file);
                let _ = self.parent_dir.sync_all();
                Ok((len, staged_id))
            })();
            if result.is_err() {
                let _ = fs::remove_file(&tmp);
            }
            let proc_gid = fs::metadata("/proc/self").ok().map(|m| m.gid());
            let parent_trusted = self.parent_dir.metadata().is_ok_and(|dm| {
                let mode = dm.mode();
                let sticky = (mode & 0o1000) != 0;
                let other_w = (mode & 0o002) != 0;
                let group_w = (mode & 0o020) != 0;
                sticky || (!other_w && (!group_w || (dm.uid() == proc_uid && proc_gid == Some(dm.gid()))))
            });
            // Verify the directory matches our pinned `stage_fd` (`dev`/`ino`/`uid`/mode `0700`)
            // and is empty via `/proc/self/fd` before removing it. `rmdir` cannot follow symlinks
            // or delete non-empty dirs; residual POSIX caveat: in a non-sticky `0777` parent a
            // concurrent rename could substitute a different empty directory name between verify and rmdir.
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
            result.map_err(|e| format!("{}: {e}", self.display.display()))
        }
        #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64"))))]
        {
            let tmp = base.join(format!(".ir.{suffix}.tmp"));
            let mut opts = OpenOptions::new();
            opts.write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.mode(0o600);
            }
            let file = opts
                .open(&tmp)
                .map_err(|e| format!("{}: {e}", self.display.display()))?;
            let result = (|| -> Result<(u64, Option<(u64, u64)>), String> {
                let mut writer = BufWriter::new(file);
                write(&mut writer).map_err(|e| e.to_string())?;
                writer.flush().map_err(|e| e.to_string())?;
                let file = writer.into_inner().map_err(|e| e.into_error().to_string())?;
                file.sync_all().map_err(|e| e.to_string())?;
                let meta = file.metadata().map_err(|e| e.to_string())?;
                let len = meta.len();
                #[cfg(unix)]
                let staged_id = {
                    use std::os::unix::fs::MetadataExt;
                    Some((meta.dev(), meta.ino()))
                };
                #[cfg(not(unix))]
                let staged_id = None;
                before_rename()?;
                match self.policy {
                    WritePolicy::Replace => {
                        fs::rename(&tmp, &target).map_err(|e| e.to_string())?;
                    }
                    WritePolicy::CreateNew => {
                        fs::hard_link(&tmp, &target).map_err(|e| e.to_string())?;
                        let _ = fs::remove_file(&tmp);
                    }
                }
                drop(file);
                #[cfg(unix)]
                {
                    let _ = self.parent_dir.sync_all();
                }
                #[cfg(not(unix))]
                if let Ok(dir) = File::open(&self.parent_path) {
                    let _ = dir.sync_all();
                }
                Ok((len, staged_id))
            })();
            if result.is_err() {
                let _ = fs::remove_file(&tmp);
            }
            result.map_err(|e| format!("{}: {e}", self.display.display()))
        }
    }

    /// Stage and publish atomically, discarding the byte count.
    pub fn write_atomic_with<E: Display>(
        self,
        write: impl FnOnce(&mut BufWriter<File>) -> Result<(), E>,
    ) -> Result<(), String> {
        self.write_atomic_with_len(write).map(|_| ())
    }

    /// Convenience wrapper around [`Self::write_atomic_with`] for byte slices.
    pub fn write_atomic_bytes(self, bytes: &[u8]) -> Result<(), String> {
        self.write_atomic_with(|w| w.write_all(bytes))
    }

    /// Stage and publish a byte slice atomically, invoking `before_rename`
    /// after syncing the staged file and immediately before publishing it into
    /// place. On Unix, returns the staged file's `(dev, ino)` captured before
    /// rename.
    pub fn write_atomic_bytes_checked(
        self,
        bytes: &[u8],
        before_rename: impl FnOnce() -> Result<(), String>,
    ) -> Result<Option<(u64, u64)>, String> {
        self.write_atomic_inner(|w| w.write_all(bytes), before_rename)
            .map(|(_, id)| id)
    }
}

/// Pin every output destination's parent directory FIRST, then verify aliasing
/// against the pinned descriptors so a symlink swap between aliasing checks and
/// opening the output directory cannot redirect writes onto an input path.
pub fn prepare_outputs(
    outputs: &[(&str, &Path, WritePolicy)],
    inputs: &[(&str, &Path)],
) -> Result<Vec<PinnedOutput>, String> {
    let mut pinned = Vec::with_capacity(outputs.len());
    for &(_, path, policy) in outputs {
        pinned.push(PinnedOutput::prepare(path, policy)?);
    }
    for ((out_role, out_path, _), pin) in outputs.iter().zip(&pinned) {
        for &(in_role, in_path) in inputs {
            if pin.aliases_path(in_path) {
                return Err(format!(
                    "refusing to overwrite {in_role} ({}) with {out_role} ({})",
                    in_path.display(),
                    out_path.display()
                ));
            }
        }
    }
    for i in 0..pinned.len() {
        for j in (i + 1)..pinned.len() {
            if pinned[i].aliases_pinned(&pinned[j]) {
                return Err(format!(
                    "{} and {} must have different output paths ({})",
                    outputs[i].0,
                    outputs[j].0,
                    outputs[i].1.display()
                ));
            }
        }
    }
    Ok(pinned)
}

/// Write an artifact via a unique temporary file in the destination directory,
/// flush + `sync_all()`, publish atomically according to `policy`, and sync the
/// parent directory where supported.
pub fn write_atomic_with<E: Display>(
    path: &Path,
    policy: WritePolicy,
    write: impl FnOnce(&mut BufWriter<File>) -> Result<(), E>,
) -> Result<(), String> {
    PinnedOutput::prepare(path, policy)?.write_atomic_with(write)
}

/// Convenience wrapper around [`write_atomic_with`] for in-memory byte slices.
pub fn write_atomic_bytes(path: &Path, policy: WritePolicy, bytes: &[u8]) -> Result<(), String> {
    PinnedOutput::prepare(path, policy)?.write_atomic_bytes(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn temp_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "ir_core_io_{tag}_{}_{}",
            std::process::id(),
            TEMP_NONCE.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    #[test]
    fn path_identity_rejects_trailing_slash() {
        let dir = temp_dir("slash");
        let with_slash = PathBuf::from(format!("{}/", dir.join("out.bin").display()));
        assert!(path_identity(&with_slash).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn pinned_output_supports_long_leaf_and_create_new_preflight() {
        let dir = temp_dir("longleaf");
        let long_name = "a".repeat(250);
        let path = dir.join(long_name);
        let pinned = PinnedOutput::prepare(&path, WritePolicy::CreateNew).expect("prepare");
        pinned.write_atomic_bytes(b"ok").expect("write");
        assert_eq!(fs::read(&path).expect("read"), b"ok");
        assert!(PinnedOutput::prepare(&path, WritePolicy::CreateNew).is_err());
        let _ = fs::remove_dir_all(&dir);
    }

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    #[test]
    fn pinned_output_resists_parent_symlink_swap() {
        use std::os::unix::fs::symlink;
        let dir = temp_dir("symlink_swap");
        let safe_dir = dir.join("safe");
        let victim_dir = dir.join("victim");
        fs::create_dir(&safe_dir).expect("create safe_dir");
        fs::create_dir(&victim_dir).expect("create victim_dir");
        let victim_file = victim_dir.join("target.bin");
        fs::write(&victim_file, b"precious").expect("write victim_file");

        let link = dir.join("out_dir");
        symlink(&safe_dir, &link).expect("symlink safe_dir");
        let out_path = link.join("target.bin");

        let pinned = PinnedOutput::prepare(&out_path, WritePolicy::Replace).expect("pin");
        // Swap parent symlink to point to victim_dir AFTER preflight.
        fs::remove_file(&link).expect("remove link");
        symlink(&victim_dir, &link).expect("symlink victim_dir");

        pinned.write_atomic_bytes(b"new").expect("publish to pinned dir");
        assert_eq!(fs::read(&victim_file).expect("read victim"), b"precious");
        assert_eq!(fs::read(safe_dir.join("target.bin")).expect("read safe"), b"new");
        let _ = fs::remove_dir_all(&dir);
    }
}
