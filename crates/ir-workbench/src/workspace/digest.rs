//! Content identity of project inputs. Presentation sidecars are deliberately excluded.
use super::refresh;
use std::path::{Path, PathBuf};

pub fn project_semantic_digest(project: Option<&Path>) -> Result<String, String> {
    let Some(path) = project else {
        return Ok("none".into());
    };
    let root = if path.is_dir() {
        path
    } else {
        path.parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."))
    };
    let manifest = if path.is_dir() {
        path.join("manifest.json")
    } else {
        path.to_path_buf()
    };
    let manifest_bytes = {
        let file = ir_index::overlay::stores::open_regular_nofollow(&manifest)
            .map_err(|e| format!("{}: {e}", manifest.display()))?;
        let mut buf = Vec::new();
        std::io::Read::read_to_end(&mut std::io::Read::take(file, (16 << 20) + 1), &mut buf)
            .map_err(|e| format!("{}: {e}", manifest.display()))?;
        if buf.len() > (16 << 20) {
            return Err(format!(
                "{}: exceeds 16 MiB manifest limit",
                manifest.display()
            ));
        }
        buf
    };
    let mut h = arch_common::sha256::Sha256::new();
    h.update(b"custom-ir-project-semantic-v1\0");
    h.update(&arch_common::sha256::digest(&manifest_bytes));
    h.update(b"\0");
    let facts_dir = root.join("facts");
    let facts_exists = match std::fs::symlink_metadata(&facts_dir) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(format!(
                "{}: refusing symlink facts directory",
                facts_dir.display()
            ));
        }
        Ok(meta) if !meta.file_type().is_dir() => {
            return Err(format!("{}: expected facts directory", facts_dir.display()));
        }
        Ok(_) => true,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => false,
        Err(e) => return Err(format!("{}: {e}", facts_dir.display())),
    };
    if facts_exists {
        let mut names = Vec::new();
        for entry in
            std::fs::read_dir(&facts_dir).map_err(|e| format!("{}: {e}", facts_dir.display()))?
        {
            let entry = entry.map_err(|e| format!("{}: {e}", facts_dir.display()))?;
            let path = entry.path();
            if path.extension().and_then(|e| e.to_str()) == Some("jsonl") {
                names.push((entry.file_name(), path));
            }
        }
        names.sort_by(|(a, _), (b, _)| a.as_encoded_bytes().cmp(b.as_encoded_bytes()));
        for (fname, fact) in names {
            h.update(fname.as_encoded_bytes());
            h.update(b"=");
            h.update(refresh::file_sha256(&fact)?.as_bytes());
            h.update(b"\0");
        }
    }
    // Include referenced receipt_package and linked_libraries indexes from manifest.json.
    // Match Project::load_with strict relative, component-by-component no-symlink policy.
    let parsed_manifest: serde_json::Value = serde_json::from_slice(&manifest_bytes)
        .map_err(|e| format!("{}: invalid manifest JSON: {e}", manifest.display()))?;
    let map = parsed_manifest.as_object().ok_or_else(|| {
        format!(
            "{}: manifest.json must be a JSON object",
            manifest.display()
        )
    })?;
    let resolve_project_rel = |rel: &str| -> Result<PathBuf, String> {
        let rel_path = Path::new(rel);
        if rel.is_empty() || rel_path.is_absolute() {
            return Err(format!(
                "{}: project reference {rel:?} must be a non-empty relative path",
                manifest.display()
            ));
        }
        let mut cur = root.to_path_buf();
        for comp in rel_path.components() {
            match comp {
                std::path::Component::Normal(seg) => {
                    cur.push(seg);
                    let meta = std::fs::symlink_metadata(&cur)
                        .map_err(|e| format!("{}: {e}", cur.display()))?;
                    if meta.file_type().is_symlink() {
                        return Err(format!(
                            "{}: refusing symlink in project reference {rel:?}",
                            cur.display()
                        ));
                    }
                }
                std::path::Component::CurDir
                | std::path::Component::ParentDir
                | std::path::Component::RootDir
                | std::path::Component::Prefix(_) => {
                    return Err(format!(
                        "{}: invalid component in project reference {rel:?}",
                        manifest.display()
                    ));
                }
            }
        }
        Ok(cur)
    };
    if let Some(pkg_path) = map
        .get("receipt_package")
        .and_then(|v| v.get("path"))
        .and_then(serde_json::Value::as_str)
    {
        let pkg_dir = resolve_project_rel(pkg_path)?;
        let pkg_meta = std::fs::symlink_metadata(&pkg_dir)
            .map_err(|e| format!("{}: {e}", pkg_dir.display()))?;
        if pkg_meta.file_type().is_symlink() || !pkg_meta.file_type().is_dir() {
            return Err(format!(
                "{}: receipt_package path must be a regular directory",
                pkg_dir.display()
            ));
        }
        let mut stack = vec![pkg_dir.clone()];
        let mut pkg_files = Vec::new();
        while let Some(dir) = stack.pop() {
            for entry in std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))? {
                let entry = entry.map_err(|e| format!("{}: {e}", dir.display()))?;
                let p = entry.path();
                let meta =
                    std::fs::symlink_metadata(&p).map_err(|e| format!("{}: {e}", p.display()))?;
                if meta.file_type().is_symlink() {
                    return Err(format!(
                        "{}: refusing symlink in receipt_package",
                        p.display()
                    ));
                } else if meta.file_type().is_dir() {
                    stack.push(p);
                } else if meta.file_type().is_file() {
                    let rel = p
                        .strip_prefix(&pkg_dir)
                        .unwrap_or(&p)
                        .as_os_str()
                        .as_encoded_bytes()
                        .to_vec();
                    pkg_files.push((rel, p));
                }
            }
        }
        pkg_files.sort_by(|(a, _), (b, _)| a.cmp(b));
        for (rel, p) in pkg_files {
            h.update(b"receipt:");
            h.update(&rel);
            h.update(b"=");
            h.update(refresh::file_sha256(&p)?.as_bytes());
            h.update(b"\0");
        }
    }
    if let Some(serde_json::Value::Array(libs)) = map.get("linked_libraries") {
        let mut lib_entries = Vec::new();
        for lib in libs {
            if let (Some(name), Some(index)) = (
                lib.get("name").and_then(serde_json::Value::as_str),
                lib.get("index").and_then(serde_json::Value::as_str),
            ) {
                lib_entries.push((name, index));
            }
        }
        lib_entries.sort();
        for (name, index) in lib_entries {
            let lib_path = resolve_project_rel(index)?;
            h.update(b"lib:");
            h.update(name.as_bytes());
            h.update(b"=");
            h.update(refresh::file_sha256(&lib_path)?.as_bytes());
            h.update(b"\0");
        }
    }
    let mut out = String::with_capacity(64);
    for b in h.finish() {
        use std::fmt::Write;
        let _ = write!(out, "{b:02x}");
    }
    Ok(out)
}
