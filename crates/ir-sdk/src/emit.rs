//! IR exports and bounded checks of dynamically emitted machine code.
mod emitter;
pub use emitter::{
    AssumesFrozenFetchWindow, EmittedLeaf, EmitterCheck, EmitterEvidence, EmitterOutcome,
    MAX_EMITTED_BYTES, MAX_EMITTER_CASES, MachineTarget,
};

use ir_analysis::view::PreparedModule;
use ir_core::{
    ast::{BlockId, Function, Term},
    provenance::{Address, Provenance, Site},
};
use ir_report::dossier::Supplements;
use std::{io::Write, path::Path};

pub use ir_index::{CURRENT_SCHEMA_VERSION, QIDX_VERSION};
pub use ir_protocol::transport::protocol::VERSION as IRPB_VERSION;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Format {
    Ir,
    Dossier,
}

pub fn functions(
    out: &mut impl Write,
    prepared: &PreparedModule<'_>,
    discovery: &ir_analysis::discover::Discovery,
    supplements: &Supplements<'_>,
) -> Result<(), String> {
    supplements
        .write_declared_contracts(out, "// Contract: ")
        .map_err(|e| e.to_string())?;
    for d in &discovery.graph.diagnostics {
        writeln!(
            out,
            "// {:?} at {:#x}/ctx{} (owner {:#x})",
            d.kind, d.source.pc, d.source.context.0, d.function.pc
        )
        .map_err(|e| e.to_string())?;
    }
    for (address, body) in prepared.bodies.iter().map(|(a, body)| (a, body.function())) {
        write!(out, "// entry {:#x}/ctx{}", address.pc, address.context.0)
            .map_err(|e| e.to_string())?;
        if let Some(name) = supplements.names.and_then(|m| m.get(address)) {
            write!(out, " {name:?}").map_err(|e| e.to_string())?;
        }
        if let Some(evidence) = supplements.declared_evidence(discovery, *address) {
            write!(out, " declared-contract: {evidence}").map_err(|e| e.to_string())?;
        }
        writeln!(out, "\n{body}").map_err(|e| e.to_string())?;
    }
    Ok(())
}

/// An IR request remains useful when the accompanying type report is
/// unavailable. Never emit a complete-looking dossier in its place.
pub fn without_analysis(
    out: &mut impl Write,
    prepared: &PreparedModule<'_>,
    discovery: &ir_analysis::discover::Discovery,
    supplements: &Supplements<'_>,
    format: Format,
    reason: &str,
) -> Result<(), String> {
    if format == Format::Dossier {
        let mut row = |v| ir_report::dossier::write_row(out, &v).map_err(|e| e.to_string());
        row(
            serde_json::json!({"kind":"analysis_unavailable","reason":reason,
            "declared_callee_bodies":supplements.declared_contracts, "proved_receipt_bodies":[]}),
        )?;
        for (at, f) in prepared.bodies.iter().map(|(a, body)| (a, body.function())) {
            row(
                serde_json::json!({"kind":"raw_ir","entry":format!("{:#x}",at.pc),"context":at.context.0,"ir":f.to_string(),
                "declared_contract_evidence":supplements.declared_evidence(discovery, *at),
                "proved_receipt_sha1":null}),
            )?;
        }
        Ok(())
    } else {
        writeln!(out, "// analysis unavailable: {reason}").map_err(|e| e.to_string())?;
        functions(out, prepared, discovery, supplements)
    }
}

pub use crate::eval::{diagnostic_kind, diagnostic_term};

pub fn replay_sites(
    out: &mut impl Write,
    body: &Function,
    provenance: &Provenance,
) -> std::io::Result<()> {
    for (i, block) in body.blocks.iter().enumerate() {
        for (index, inst) in block.insts.iter().enumerate() {
            let Some(kind) = diagnostic_kind(&inst.op) else {
                continue;
            };
            if let Some(at) = provenance
                .get(&Site::Inst(BlockId(i as u32), index))
                .and_then(|b| b.first())
            {
                writeln!(
                    out,
                    "// {kind}-site bb{i}:{index} {:#x}/ctx{}",
                    at.address.pc, at.address.context.0
                )?;
            }
        }
        let Some(bundle) = provenance.get(&Site::Term(BlockId(i as u32))) else {
            continue;
        };
        // A paired call must be decoded from its first instruction.
        if matches!(block.term, Term::Call { .. })
            && let Some(at) = bundle.first()
        {
            writeln!(
                out,
                "// call-site bb{i} {:#x}/ctx{}",
                at.address.pc, at.address.context.0
            )?;
        } else if let Some(kind) = diagnostic_term(&block.term)
            && let Some(at) = bundle.first()
        {
            writeln!(
                out,
                "// {kind}-site bb{i} {:#x}/ctx{}",
                at.address.pc, at.address.context.0
            )?;
        }
    }
    Ok(())
}

pub fn same_file(a: &Path, b: &Path) -> bool {
    ir_core::io::paths_alias(a, b)
}

#[cfg(unix)]
fn random_export_suffix() -> Result<String, String> {
    use std::io::Read as _;
    static EXPORT_NONCE: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
    let mut rand = [0u8; 16];
    let mut urand =
        std::fs::File::open("/dev/urandom").map_err(|e| format!("/dev/urandom: {e}"))?;
    urand
        .read_exact(&mut rand)
        .map_err(|e| format!("/dev/urandom: {e}"))?;
    let nonce = EXPORT_NONCE.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let mut hex = String::with_capacity(32);
    for b in rand {
        use std::fmt::Write as _;
        let _ = write!(hex, "{b:02x}");
    }
    Ok(format!("{}.{nonce}.{hex}", std::process::id()))
}

/// Exclusively export standalone IR via `ir_workbench::workspace::patches::write_new_file_safe`
/// (pinned directory chain, private `0o700` staging dir, `hard_link` publish) so protected
/// patched exports can never replace or overwrite any existing file, symlink, or input image.
pub fn export_exclusive(
    path: &Path,
    root: Address,
    prepared: &PreparedModule<'_>,
) -> Result<(), String> {
    let body = prepared.bodies.get(&root).ok_or_else(|| format!("cannot export IR: root {} has no lifted body; check the entry address and executable code ranges", ir_analysis::Pc::from(root)))?;
    let mut buf = Vec::new();
    replay_sites(&mut buf, body.function(), body.provenance())
        .map_err(|e| format!("{}: {e}", path.display()))?;
    write!(&mut buf, "{}", body.function()).map_err(|e| format!("{}: {e}", path.display()))?;
    ir_workbench::workspace::patches::write_new_file_safe(path, &buf)
}

pub fn export_pinned(
    pinned: ir_core::io::PinnedOutput,
    root: Address,
    prepared: &PreparedModule<'_>,
) -> Result<(), String> {
    let body = prepared.bodies.get(&root).ok_or_else(|| format!("cannot export IR: root {} has no lifted body; check the entry address and executable code ranges", ir_analysis::Pc::from(root)))?;
    pinned.write_atomic_with(|out| {
        replay_sites(out, body.function(), body.provenance())?;
        write!(out, "{}", body.function())
    })
}

pub fn export(path: &Path, root: Address, prepared: &PreparedModule<'_>) -> Result<(), String> {
    let body = prepared.bodies.get(&root).ok_or_else(|| format!("cannot export IR: root {} has no lifted body; check the entry address and executable code ranges", ir_analysis::Pc::from(root)))?;
    let leaf = path
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|n| !n.is_empty() && *n != "." && *n != "..")
        .ok_or_else(|| {
            format!(
                "{}: invalid IR output file name; specify a nonempty UTF-8 file name",
                path.display()
            )
        })?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        use std::os::fd::AsRawFd;
        use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};
        let proc_uid = std::fs::metadata("/proc/self")
            .map_err(|e| format!("/proc/self: {e}"))?
            .uid();
        let dir_fd = std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000 | 0o2000000) // O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC
            .open(parent)
            .map_err(|e| format!("{}: {e}", parent.display()))?;
        let suffix = random_export_suffix()?;
        let stage_path = std::path::PathBuf::from(format!(
            "/proc/self/fd/{}/.{leaf}.stage.{suffix}",
            dir_fd.as_raw_fd()
        ));
        let target_path =
            std::path::PathBuf::from(format!("/proc/self/fd/{}/{leaf}", dir_fd.as_raw_fd()));
        std::fs::DirBuilder::new()
            .mode(0o700)
            .create(&stage_path)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        let stage_fd = std::fs::OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000 | 0o2000000)
            .open(&stage_path)
            .map_err(|_| format!("{}: staging dir unexpectedly replaced", path.display()))?;
        let stage_meta = stage_fd
            .metadata()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        if !stage_meta.is_dir()
            || (stage_meta.mode() & 0o777) != 0o700
            || stage_meta.uid() != proc_uid
        {
            return Err(format!(
                "{}: staging dir ownership or permissions unexpectedly changed",
                path.display()
            ));
        }
        let tmp =
            std::path::PathBuf::from(format!("/proc/self/fd/{}/payload", stage_fd.as_raw_fd()));
        let mut created = false;
        let res = (|| -> Result<(), String> {
            let file = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .custom_flags(0o400000 | 0o2000000)
                .open(&tmp)
                .map_err(|e| format!("{}: {e}", path.display()))?;
            created = true;
            let mut out = std::io::BufWriter::new(file);
            replay_sites(&mut out, body.function(), body.provenance())
                .map_err(|e| format!("{}: {e}", path.display()))?;
            let body = body.function();
            write!(out, "{body}")
                .and_then(|()| out.flush())
                .map_err(|e| format!("{}: {e}", path.display()))?;
            let file = out
                .into_inner()
                .map_err(|e| format!("{}: {e}", path.display()))?;
            file.sync_all()
                .map_err(|e| format!("{}: {e}", path.display()))?;
            let open_meta = file
                .metadata()
                .map_err(|e| format!("{}: {e}", path.display()))?;
            let link_meta =
                std::fs::symlink_metadata(&tmp).map_err(|e| format!("{}: {e}", path.display()))?;
            if !link_meta.is_file()
                || link_meta.dev() != open_meta.dev()
                || link_meta.ino() != open_meta.ino()
            {
                return Err(format!(
                    "{}: staged export inode changed before publish",
                    path.display()
                ));
            }
            // Keep `file` and `stage_fd` open across rename so the staged inode stays pinned;
            // atomic rename never truncates an existing or hard-linked inode.
            std::fs::rename(&tmp, &target_path).map_err(|e| format!("{}: {e}", path.display()))?;
            drop(file);
            Ok(())
        })();
        if created && res.is_err() {
            let _ = std::fs::remove_file(&tmp);
        }
        // Verify the directory matches our pinned `stage_fd` (`dev`/`ino`, plus `uid`/mode `0700`
        // and empty check via `/proc/self/fd` in untrusted parents) before removing it. `rmdir`
        // cannot follow symlinks or delete non-empty dirs; residual POSIX caveat: wherever
        // another principal can rename entries, a concurrent rename could substitute a different
        // empty directory name between verify and rmdir.
        let proc_gid = std::fs::metadata("/proc/self").ok().map(|m| m.gid());
        let parent_trusted = dir_fd.metadata().is_ok_and(|dm| {
            let mode = dm.mode();
            let sticky = (mode & 0o1000) != 0;
            let other_w = (mode & 0o002) != 0;
            let group_w = (mode & 0o020) != 0;
            sticky
                || (!other_w && (!group_w || (dm.uid() == proc_uid && proc_gid == Some(dm.gid()))))
        });
        let fd_dir = format!("/proc/self/fd/{}", stage_fd.as_raw_fd());
        let should_unlink = if parent_trusted {
            std::fs::symlink_metadata(&stage_path)
                .is_ok_and(|meta| meta.dev() == stage_meta.dev() && meta.ino() == stage_meta.ino())
        } else {
            std::fs::symlink_metadata(&stage_path).is_ok_and(|meta| {
                meta.is_dir()
                    && meta.dev() == stage_meta.dev()
                    && meta.ino() == stage_meta.ino()
                    && meta.uid() == proc_uid
                    && (meta.mode() & 0o777) == 0o700
            }) && std::fs::read_dir(&fd_dir).is_ok_and(|mut it| it.next().is_none())
        };
        if should_unlink {
            let _ = std::fs::remove_dir(&stage_path);
        }
        drop(stage_fd);
        res
    }
    #[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86"))))]
    {
        let _ = (path, body, leaf, parent);
        Err("safe IR export requires Linux x86/x86_64 directory-fd pinning".into())
    }
}

#[cfg(all(
    test,
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86")
))]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn export_cleans_stage_dir_in_non_sticky_0777_parent() {
        let dir = std::env::temp_dir().join(format!(
            "custom_ir_emit_0777_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .expect("system clock after epoch")
                .as_nanos()
        ));
        std::fs::create_dir(&dir).expect("create 0777 test dir");
        std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o777)).expect("chmod 0777");
        let addr = Address {
            context: ir_core::ast::ContextId(0),
            pc: 0x401000,
        };
        let func = ir_core::text::parse("fn @t() -> bv64 {\nbb0:\n  ret 0:bv64\n}\n")
            .expect("parse test IR");
        let mut bodies = ir_analysis::body::BodyMap::new();
        bodies.insert(
            addr,
            std::sync::Arc::new(
                ir_analysis::body::CanonicalBody::declared(addr, func).expect("declared body"),
            ),
        );
        let prepared = PreparedModule {
            bodies: std::borrow::Cow::Owned(bodies),
        };
        let out_path = dir.join("out.ir");
        let res = export(&out_path, addr, &prepared);
        let leftovers: Vec<String> = std::fs::read_dir(&dir)
            .expect("read test dir")
            .filter_map(|e| e.ok())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .filter(|n| n.contains(".stage."))
            .collect();
        let _ = std::fs::remove_dir_all(&dir);
        res.expect("emit::export in 0777 dir");
        assert!(
            leftovers.is_empty(),
            "leftover stage dirs in non-sticky 0777 dir: {leftovers:?}"
        );
    }
}
