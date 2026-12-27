//! Pin inputs and destinations before analysis. Managed workspaces publish
//! the archive and provenance as one generation, never a partial rewrite.
use super::{BuildRequest, IndexBuildResult, Replay};
use crate::workspace::{
    Identity, project_semantic_digest,
    refresh::{self, AcceptedPremise},
};
use ir_analysis::project::Project;
use ir_core::io::{PinnedOutput, WritePolicy, prepare_outputs};
use ir_index::driver::{ArchiveFormat, ProfileCensus};
use std::{
    collections::BTreeSet,
    io::{self, Write},
    path::{Path, PathBuf},
    time::Instant,
};

#[derive(Clone, Debug)]
pub struct IndexOutput {
    pub archive: PathBuf,
    pub profile: Option<PathBuf>,
    /// Presentation revision only; never included in the semantic digest.
    pub overlay: Option<PathBuf>,
    /// Additional inputs to protect alongside the program's origin paths.
    pub sources: Vec<PathBuf>,
}
impl IndexOutput {
    pub fn new(path: impl Into<PathBuf>) -> Self {
        Self {
            archive: path.into(),
            profile: None,
            overlay: None,
            sources: Vec::new(),
        }
    }
}

#[derive(Debug)]
pub struct PublishedArchive {
    pub bytes: u64,
    pub serialization_us: u64,
    pub managed: bool,
}

pub(super) struct ProjectInput {
    pub data: Option<Project>,
    path: Option<PathBuf>,
    digest: String,
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    ))]
    directory: Option<(std::fs::File, bool, std::ffi::OsString)>,
}
impl ProjectInput {
    pub fn load(dir: Option<&Path>, identity: Identity<'_>) -> Result<Self, String> {
        let loaded_path = dir
            .map(|path| std::fs::canonicalize(path).map_err(|e| format!("{}: {e}", path.display())))
            .transpose()?;
        #[cfg(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        ))]
        let loaded_dir = loaded_path
            .as_deref()
            .map(
                |canon| -> Result<(std::fs::File, bool, std::ffi::OsString), String> {
                    use std::os::unix::fs::OpenOptionsExt;
                    #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
                    const O_DIRECTORY_NOFOLLOW_CLOEXEC: i32 = 0o200000 | 0o400000 | 0o2000000;
                    #[cfg(target_arch = "aarch64")]
                    const O_DIRECTORY_NOFOLLOW_CLOEXEC: i32 = 0o40000 | 0o100000 | 0o2000000;
                    let (root_dir, is_dir, manifest_name) = if canon.is_dir() {
                        (canon, true, std::ffi::OsString::from("manifest.json"))
                    } else {
                        let root = canon
                            .parent()
                            .filter(|p| !p.as_os_str().is_empty())
                            .unwrap_or_else(|| std::path::Path::new("."));
                        let name = canon.file_name().ok_or_else(|| {
                            format!("{}: expected project manifest filename", canon.display())
                        })?;
                        (root, false, name.to_os_string())
                    };
                    let dir_fd = std::fs::OpenOptions::new()
                        .read(true)
                        .custom_flags(O_DIRECTORY_NOFOLLOW_CLOEXEC)
                        .open(root_dir)
                        .map_err(|e| format!("{}: {e}", root_dir.display()))?;
                    Ok((dir_fd, is_dir, manifest_name))
                },
            )
            .transpose()?;
        #[cfg(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        ))]
        let load_target = loaded_dir.as_ref().map(|(dir_fd, is_dir, manifest_name)| {
            use std::os::fd::AsRawFd;
            let base = PathBuf::from(format!("/proc/self/fd/{}", dir_fd.as_raw_fd()));
            if *is_dir {
                base
            } else {
                base.join(manifest_name)
            }
        });
        #[cfg(not(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        )))]
        let load_target = loaded_path.clone();

        let digest = project_semantic_digest(load_target.as_deref())?;
        let data = load_target
            .as_deref()
            .map(|p| identity.load_static_project(p))
            .transpose()?;
        Ok(Self {
            path: load_target,
            digest,
            data,
            #[cfg(all(
                target_os = "linux",
                any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
            ))]
            directory: loaded_dir,
        })
    }
    fn verify(&self) -> Result<(), String> {
        if self.digest != project_semantic_digest(self.path.as_deref())? {
            return Err("project semantic inputs changed during build; refusing to publish stale provenance".into());
        }
        Ok(())
    }

    // Protect the complete facts/receipt subtrees, including children that
    // do not yet exist or whose containing directory was just renamed.
    fn protect(&self, parent: &Path, leaf: &std::ffi::OsStr) -> Result<(), String> {
        let Some(project_path) = self.path.as_deref() else {
            return Ok(());
        };
        let target = parent.join(leaf);
        let reject = || {
            Err(format!(
                "output {} cannot target project input metadata under {}",
                target.display(),
                project_path.display()
            ))
        };
        #[cfg(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        ))]
        let checked_by_fd = if let Some((proj_dir_fd, _is_dir, manifest_name)) =
            self.directory.as_ref()
        {
            use std::os::fd::AsRawFd;
            use std::os::unix::fs::MetadataExt;
            let dir_id = |m: &std::fs::Metadata| (m.dev(), m.ino());
            let proj_id = dir_id(
                &proj_dir_fd
                    .metadata()
                    .map_err(|e| format!("cannot stat loaded project directory: {e}"))?,
            );
            let prof_parent_path = parent.to_path_buf();
            let prof_name = leaf;
            let prof_entry_path = prof_parent_path.join(prof_name);
            let prof_entry_id = std::fs::symlink_metadata(&prof_entry_path)
                .ok()
                .map(|m| dir_id(&m));
            let aliases_entry = |p: &Path| {
                prof_entry_id
                    .is_some_and(|id| std::fs::symlink_metadata(p).is_ok_and(|m| dir_id(&m) == id))
            };
            let mut cur = prof_parent_path;
            let prof_id =
                dir_id(&std::fs::metadata(&cur).map_err(|e| format!("{}: {e}", target.display()))?);
            let mut ancestors = BTreeSet::new();
            let mut prev = prof_id;
            ancestors.insert(prev);
            for step in 0..256 {
                cur.push("..");
                let next = dir_id(
                    &std::fs::metadata(&cur).map_err(|e| format!("{}: {e}", target.display()))?,
                );
                if next == prev {
                    break;
                }
                if step == 255 {
                    return Err(format!(
                        "{}: directory ancestry exceeds 256 levels",
                        target.display()
                    ));
                }
                ancestors.insert(next);
                prev = next;
            }
            let proj_fd_dir = PathBuf::from(format!("/proc/self/fd/{}", proj_dir_fd.as_raw_fd()));
            let proj_casefold =
                refresh::dir_is_casefold(&proj_fd_dir, Some(manifest_name.as_os_str()))
                    != Some(false);
            let non_ascii_in_casefold = proj_casefold && !prof_name.as_encoded_bytes().is_ascii();
            let hits_manifest = (prof_id == proj_id
                && (same_leaf_ci(prof_name, manifest_name.as_os_str()) || non_ascii_in_casefold))
                || aliases_entry(&proj_fd_dir.join(manifest_name));
            let hits_facts = (prof_id == proj_id
                && (same_leaf_ci(prof_name, std::ffi::OsStr::new("facts"))
                    || non_ascii_in_casefold))
                || aliases_entry(&proj_fd_dir.join("facts"))
                || std::fs::symlink_metadata(proj_fd_dir.join("facts"))
                    .is_ok_and(|m| m.is_dir() && ancestors.contains(&dir_id(&m)));
            let hits_receipts =
                if let Some(ir_analysis::project::ReceiptPackage::V5 { path: rel }) = self
                    .data
                    .as_ref()
                    .and_then(|p| p.manifest.receipt_package.as_ref())
                {
                    let comps: Vec<_> = Path::new(rel)
                        .components()
                        .filter_map(|c| match c {
                            std::path::Component::Normal(seg) => Some(seg),
                            std::path::Component::Prefix(_)
                            | std::path::Component::RootDir
                            | std::path::Component::CurDir
                            | std::path::Component::ParentDir => None,
                        })
                        .collect();
                    let mut walk = proj_fd_dir.clone();
                    let mut walk_parent_id = proj_id;
                    let mut hit = false;
                    for (idx, seg) in comps.iter().enumerate() {
                        walk.push(seg);
                        let is_last = idx + 1 == comps.len();
                        match std::fs::symlink_metadata(&walk) {
                            Ok(m) if m.file_type().is_symlink() => break,
                            Ok(m) if is_last => {
                                if (prof_id == walk_parent_id
                                    && (same_leaf_ci(prof_name, seg) || non_ascii_in_casefold))
                                    || aliases_entry(&walk)
                                    || (m.is_dir() && ancestors.contains(&dir_id(&m)))
                                {
                                    hit = true;
                                }
                            }
                            Ok(m) if m.is_dir() => {
                                walk_parent_id = dir_id(&m);
                            }
                            Err(e) if is_last && e.kind() == std::io::ErrorKind::NotFound => {
                                if prof_id == walk_parent_id
                                    && (same_leaf_ci(prof_name, seg) || non_ascii_in_casefold)
                                {
                                    hit = true;
                                }
                            }
                            _ => break,
                        }
                    }
                    hit
                } else {
                    false
                };
            if hits_manifest || hits_facts || hits_receipts {
                return reject();
            }
            true
        } else {
            false
        };
        #[cfg(not(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
        )))]
        let checked_by_fd = false;
        if !checked_by_fd {
            let (prof_dir, prof_name) = refresh::target_key(&target)?;
            let (proj_root, manifest_path) = if project_path.is_dir() {
                (project_path, project_path.join("manifest.json"))
            } else {
                (
                    project_path
                        .parent()
                        .filter(|p| !p.as_os_str().is_empty())
                        .unwrap_or_else(|| Path::new(".")),
                    project_path.to_path_buf(),
                )
            };
            let targets_dir_or_child = |target: &Path| {
                let matches_path = |base: &Path| {
                    let same_entry = base
                        .file_name()
                        .is_some_and(|n| same_leaf_ci(n, prof_name.as_os_str()))
                        && base.parent().is_some_and(|p| p == prof_dir.as_path());
                    same_entry || prof_dir == base || prof_dir.starts_with(base)
                };
                if matches_path(target) {
                    return true;
                }
                std::fs::canonicalize(target).is_ok_and(|canon| matches_path(&canon))
            };
            if let Ok(proj_canon) = std::fs::canonicalize(proj_root) {
                let manifest_name = manifest_path.file_name();
                let hits_manifest = manifest_name.is_some_and(|n| {
                    prof_dir == proj_canon && same_leaf_ci(prof_name.as_os_str(), n)
                });
                let hits_facts = targets_dir_or_child(&proj_canon.join("facts"));
                let hits_receipts = self
                    .data
                    .as_ref()
                    .and_then(|p| p.manifest.receipt_package.as_ref())
                    .is_some_and(|ir_analysis::project::ReceiptPackage::V5 { path: rel }| {
                        targets_dir_or_child(&proj_canon.join(rel))
                    });
                if hits_manifest || hits_facts || hits_receipts {
                    return reject();
                }
            }
            if ir_core::io::paths_alias(&target, &manifest_path) {
                return Err(format!(
                    "output {} cannot alias project manifest {}",
                    target.display(),
                    manifest_path.display()
                ));
            }
        }

        Ok(())
    }
}

fn same_leaf_ci(a: &std::ffi::OsStr, b: &std::ffi::OsStr) -> bool {
    a.as_encoded_bytes()
        .eq_ignore_ascii_case(b.as_encoded_bytes())
}

fn check_profile_replay(dest: &Path, replay: Option<&Path>) -> Result<(), String> {
    if replay.is_some_and(|path| ir_core::io::paths_alias(path, dest)) {
        return Err("profile cannot overwrite replay archive".into());
    }
    Ok(())
}

pub(super) struct Destination<'a> {
    output: &'a IndexOutput,
    archive: PinnedOutput,
    profile: Option<PinnedOutput>,
    premises: Option<BTreeSet<AcceptedPremise>>,
    inputs: Vec<(&'static str, &'a Path)>,
    origins: &'a [super::OriginFile],
    replay_path: Option<&'a Path>,
}
impl<'a> Destination<'a> {
    pub fn prepare(
        output: &'a IndexOutput,
        request: &'a BuildRequest<'_>,
        project: &'a ProjectInput,
    ) -> Result<Self, String> {
        let mut destinations = vec![("index", output.archive.as_path(), WritePolicy::Replace)];
        if let Some(path) = output.profile.as_deref() {
            destinations.push(("profile", path, WritePolicy::Replace));
        }
        let mut inputs = Vec::new();
        inputs.extend(
            request
                .origin_sources
                .iter()
                .map(|o| ("source", o.path.as_path()))
                .chain(output.sources.iter().map(|p| ("source", p.as_path()))),
        );
        inputs.extend(output.overlay.as_deref().map(|p| ("overlay", p)));
        inputs.extend(
            request
                .links
                .iter()
                .chain(project.data.iter().flat_map(|p| &p.linked_libraries))
                .map(|(_, p)| ("linked library", p.as_path())),
        );
        let mut pins = prepare_outputs(&destinations, &inputs)?.into_iter();
        let archive = pins.next().expect("one archive");
        let profile = pins.next();
        let parent = archive.pinned_parent();
        for (role, pin) in std::iter::once(("index", &archive))
            .chain(profile.as_ref().map(|p| ("profile", p)))
        {
            let output_dir = pin.pinned_parent();
            let dest = output_dir.join(pin.leaf());
            refresh::check_origin_aliases(request.origin_sources, &dest, role)?;
            refresh::ensure_no_reserved_alias(&parent, &dest, "output")?;
            if output_dir != parent {
                refresh::ensure_no_reserved_alias(&output_dir, &dest, "output")?;
            }
            project.protect(&output_dir, pin.leaf())?;
        }
        // Replacing a replay archive with its successor is supported. A
        // profile, however, must never truncate the file supplying replay.
        let replay_path = match &request.options.replay {
            Replay::From(path) => Some(path.as_path()),
            Replay::Disabled | Replay::Record => None,
        };
        if let Some(pin) = &profile {
            let dest = pin.pinned_parent().join(pin.leaf());
            check_profile_replay(&dest, replay_path)?;
            let (idx_dir, idx_leaf) = refresh::target_key(&parent.join(archive.leaf()))?;
            let (prof_dir, prof_leaf) = refresh::target_key(&dest)?;
            if idx_dir == prof_dir && same_leaf_ci(&idx_leaf, &prof_leaf) {
                return Err("profile and index must have different output paths".into());
            }
        }
        let present = |name: &str| match std::fs::symlink_metadata(parent.join(name)) {
            Ok(_) => Ok(true),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(format!("{}: {e}", parent.join(name).display())),
        };
        let premises = if present(refresh::BUILD_PROVENANCE_FILE)?
            || present(refresh::ACCEPTED_PREMISES_FILE)?
        {
            // A replay may intentionally replace its own archive, but it can
            // never be an implicit workspace destination.
            if let Some(path) = replay_path {
                inputs.push(("replay archive", path));
            }
            refresh::check_build_inputs(&parent, &inputs)?;
            for name in refresh::BUILD_METADATA_FILES {
                refresh::check_origin_aliases(request.origin_sources, &parent.join(name), name)?;
                project.protect(&parent, name.as_ref())?;
            }
            Some(refresh::read_accepted_premises(&parent)?)
        } else {
            None
        };
        Ok(Self {
            output,
            archive,
            profile,
            premises,
            inputs,
            origins: request.origin_sources,
            replay_path,
        })
    }
    pub fn default_mxcsr(&self) -> bool {
        self.premises
            .as_ref()
            .is_some_and(|p| p.contains(&AcceptedPremise::DefaultMxcsr))
    }
    pub fn publish(
        self,
        result: &IndexBuildResult,
        project: &ProjectInput,
        jobs: usize,
    ) -> Result<PublishedArchive, String> {
        let index = &result.artifact;
        let format = ArchiveFormat::for_path(&self.output.archive);
        let mut census = self
            .profile
            .as_ref()
            .map(|_| ProfileCensus::measure(index, jobs))
            .transpose()?;
        let parent = self.archive.pinned_parent();
        let target = parent.join(self.archive.leaf());
        let start = Instant::now();
        let managed = self.premises.is_some();
        let mut staged_profile = None;
        let (bytes, serialization) = if let Some(accepted_premises) = self.premises {
            let mut archive = Staging::new(512 << 20);
            format.write(index, &mut archive, jobs)?;
            let elapsed = start.elapsed();
            if let Some(census) = census.take() {
                let mut profile = Staging::new(64 << 20);
                census.write(&mut profile, &result.profile, result.timing, elapsed)?;
                staged_profile = Some(profile.bytes);
            }
            let revision = self
                .output
                .overlay
                .as_deref()
                .map(|p| crate::workspace::tx::status(p).map(|s| s.revision.get()))
                .transpose()?
                .unwrap_or(0);
            project.verify()?;
            let project_semantic_sha256 = project.digest.clone();
            let placement_json = serde_json::to_vec(&index.header.semantic_contract.placement)
                .map_err(|e| e.to_string())?;
            let placement_digest = arch_common::sha256::digest(&placement_json)
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<String>();
            let inputs = refresh::SemanticInputs {
                image_sha1: index.header.semantic_contract.sha1.clone(),
                placement_digest,
                project_semantic_sha256,
                accepted_premises,
                schema_version: ir_index::CURRENT_SCHEMA_VERSION,
                qidx_version: ir_index::QIDX_VERSION,
            };

            refresh::publish_archive(
                &parent,
                &target,
                &archive.bytes,
                None,
                &inputs,
                refresh::PublishOptions {
                    presentation_revision: revision,
                    protected_inputs: &self.inputs,
                    protected_origins: self.origins,
                    fail_before_publish: false,
                },
            )?;
            (archive.bytes.len() as u64, elapsed)
        } else {
            refresh::check_origin_aliases(self.origins, &target, "index")?;
            let len = self.archive.write_atomic_with_len(|out| {
                format.write(index, out, jobs).map_err(io::Error::other)?;
                project.verify().map_err(io::Error::other)
            })?;
            (len, start.elapsed())
        };
        if let Some(pin) = self.profile {
            let dest = pin.pinned_parent().join(pin.leaf());
            check_profile_replay(&dest, self.replay_path)?;
            refresh::check_origin_aliases(self.origins, &dest, "profile")?;
            if ir_core::io::paths_alias(&dest, &target) {
                return Err("profile cannot overwrite committed archive".into());
            }
            refresh::ensure_no_reserved_alias(&pin.pinned_parent(), &dest, "profile")?;
            refresh::ensure_no_reserved_alias(&parent, &dest, "profile")?;
            match staged_profile {
                Some(bytes) => pin.write_atomic_bytes(&bytes)?,
                None => pin.write_atomic_with(|out| {
                    census
                        .expect("standalone census")
                        .write(out, &result.profile, result.timing, serialization)
                        .map_err(io::Error::other)
                })?,
            }
        }
        Ok(PublishedArchive {
            bytes,
            serialization_us: serialization.as_micros() as u64,
            managed,
        })
    }
}

// The managed generation swap consumes bounded byte slices. Enforce the
// limits while encoding, before allocating a too-large publication buffer.
struct Staging {
    bytes: Vec<u8>,
    limit: usize,
}
impl Staging {
    fn new(limit: usize) -> Self {
        Self {
            bytes: Vec::new(),
            limit,
        }
    }
}
impl Write for Staging {
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        if data.len() > self.limit - self.bytes.len() {
            return Err(io::Error::other(
                "managed index publication exceeds staging limit",
            ));
        }
        self.bytes.extend_from_slice(data);
        Ok(data.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
