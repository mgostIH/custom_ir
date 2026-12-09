//! `verify --callee-summary --proof-dir`: every refutation of a composed proof (the
//! summary obligations and the miter, or its inductive obligation miters) is written as
//! `NAME.cnf` and `NAME.drat`, checked by the in-repo independent DRAT checker, and bound
//! by `proof-manifest.json`, which is written last. A run removes an earlier manifest
//! first, so artifacts of an interrupted run in a reused directory never look complete.
use std::{
    fs,
    io::{ErrorKind, Write},
    path::{Path, PathBuf},
};

use arch_common::image_sha1;
use ir_core::ast::Function;
use ir_sat::spec::{Contract, Proof};
use sat_types::dimacs::{ParseOptions, parse_dimacs};
use serde::Serialize;

use crate::n64::dossier::sha1_hex;

pub(super) const MANIFEST: &str = "proof-manifest.json";
pub(super) const LOCK: &str = ".proof-dir.lock";
const FORMAT: &str = "custom-ir-verify-proof-manifest-v2";
/// Clause-literal visits the quadratic checker may spend on one refutation.
const CHECK_WORK: u64 = 1 << 34;

#[derive(Serialize)]
struct Refutation {
    name: String,
    cnf: String,
    cnf_sha1: String,
    drat: String,
    drat_sha1: String,
    lemmas: usize,
    rat_lemmas: usize,
}

#[derive(Serialize)]
struct Manifest<'a> {
    format: &'static str,
    checker: &'static str,
    /// SHA-1 of the composed guest's IR text.
    guest_sha1: String,
    /// SHA-1 of the spec's IR text.
    spec_sha1: String,
    /// SHA-1 of the decoded (and composition-narrowed) contract's canonical rendering.
    contract_sha1: String,
    contract: serde_json::Value,
    /// Every receipt of the composition project: entry and receipt SHA-1.
    receipts: &'a [(ir_analysis::Pc, String)],
    refutations: &'a [Refutation],
}

pub(super) struct Proofs<'a> {
    dir: &'a Path,
    refutations: Vec<Refutation>,
    _lock: DirLock,
}

/// An exclusive advisory lock on a proof directory, held from removing its manifest
/// until the run's artifacts (and manifest) are written: runs sharing a directory
/// cannot interleave their files.
pub(super) struct DirLock {
    _file: fs::File,
}

fn digest(bytes: &[u8]) -> String {
    sha1_hex(image_sha1(bytes))
}

fn path_error(path: &Path, error: impl std::fmt::Display) -> String {
    format!("{}: {error}", path.display())
}

/// Removes `path`'s directory entry (a link itself, never its target) if present.
fn unlink(path: &Path) -> Result<(), String> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(()),
        Err(error) => Err(path_error(path, error)),
    }
}

/// Writes `bytes` to a fresh regular file at `path`: an existing entry is unlinked
/// first, so a link left in a reused directory cannot redirect the write.
pub(super) fn publish(path: &Path, bytes: &[u8]) -> Result<(), String> {
    unlink(path)?;
    let mut file = fs::OpenOptions::new().write(true).create_new(true).open(path).map_err(|error| path_error(path, error))?;
    file.write_all(bytes).map_err(|error| path_error(path, error))
}

/// Locks `dir` and removes its manifest before any run writes proof artifacts there,
/// so they never pair with an earlier or concurrent run's manifest.
pub(super) fn invalidate(dir: &Path) -> Result<DirLock, String> {
    fs::create_dir_all(dir).map_err(|error| path_error(dir, error))?;
    let path = dir.join(LOCK);
    // A link left in a reused directory must not move the lock onto another file
    // (such as an artifact this run later replaces, which would free the lock).
    let irregular = || format!("{}: the proof-directory lock is not a regular file", path.display());
    if fs::symlink_metadata(&path).is_ok_and(|entry| !entry.file_type().is_file()) {
        return Err(irregular());
    }
    let file = fs::OpenOptions::new().create(true).truncate(false).write(true).open(&path).map_err(|error| path_error(&path, error))?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        let opened = file.metadata().map_err(|error| path_error(&path, error))?;
        let entry = fs::symlink_metadata(&path).map_err(|error| path_error(&path, error))?;
        if !entry.file_type().is_file() || (opened.dev(), opened.ino()) != (entry.dev(), entry.ino()) {
            return Err(irregular());
        }
    }
    file.try_lock().map_err(|error| match error {
        fs::TryLockError::WouldBlock => format!("{}: the proof directory is in use by another run", dir.display()),
        fs::TryLockError::Error(error) => path_error(&path, error),
    })?;
    unlink(&dir.join(MANIFEST))?;
    Ok(DirLock { _file: file })
}

pub(super) fn check(name: &str, proof: &Proof) -> Result<sat_testkit::rup::DrupStats, String> {
    let formula = parse_dimacs(&proof.dimacs, ParseOptions { relaxed: false })
        .map_err(|error| format!("{name}: CNF does not parse: {error:?}"))?;
    let text = std::str::from_utf8(&proof.drat).map_err(|_| format!("{name}: DRAT proof is not text"))?;
    sat_testkit::rup::check_drat_bounded(&formula.cnf, text, CHECK_WORK)
        .map_err(|error| format!("{name}: DRAT refutation not certified: {error}"))
}

impl<'a> Proofs<'a> {
    /// Starts a certified run in `dir`, removing an earlier run's manifest.
    pub(super) fn begin(dir: &'a Path) -> Result<Self, String> {
        let lock = invalidate(dir)?;
        Ok(Self { dir, refutations: Vec::new(), _lock: lock })
    }

    /// Writes `NAME.cnf` and `NAME.drat` and checks the refutation; an unchecked one is
    /// an error (never recorded as certified).
    pub(super) fn record(&mut self, name: &str, proof: &Proof) -> Result<(PathBuf, PathBuf), String> {
        if self.refutations.iter().any(|r| r.name == name) {
            return Err(format!("duplicate refutation name {name}"));
        }
        let (cnf, drat) = (self.dir.join(format!("{name}.cnf")), self.dir.join(format!("{name}.drat")));
        publish(&cnf, &proof.dimacs)?;
        publish(&drat, &proof.drat)?;
        let stats = check(name, proof)?;
        self.refutations.push(Refutation {
            name: name.to_owned(),
            cnf: format!("{name}.cnf"), cnf_sha1: digest(&proof.dimacs),
            drat: format!("{name}.drat"), drat_sha1: digest(&proof.drat),
            lemmas: stats.lemmas, rat_lemmas: stats.rat_lemmas,
        });
        Ok((cnf, drat))
    }

    /// Writes the manifest, binding every checked refutation to the proved guest, spec,
    /// contract and imported receipts.
    pub(super) fn finish(
        self, guest: &Function, spec: &Function, contract: &Contract, receipts: &[(ir_analysis::Pc, String)],
    ) -> Result<PathBuf, String> {
        if self.refutations.is_empty() {
            return Err("no DRAT refutation to certify".into());
        }
        let contract = super::evidence::contract(contract);
        let manifest = Manifest {
            format: FORMAT,
            checker: "sat-testkit rup::check_drat_bounded (independent RUP/RAT replay)",
            guest_sha1: digest(guest.to_string().as_bytes()),
            spec_sha1: digest(spec.to_string().as_bytes()),
            contract_sha1: super::evidence::contract_sha1(&contract),
            contract,
            receipts,
            refutations: &self.refutations,
        };
        let bytes = serde_json::to_vec_pretty(&manifest).map_err(|error| error.to_string())?;
        let (pending, path) = (self.dir.join(format!("{MANIFEST}.pending")), self.dir.join(MANIFEST));
        publish(&pending, &bytes)?;
        fs::rename(&pending, &path).map_err(|error| path_error(&path, error))?;
        Ok(path)
    }
}
