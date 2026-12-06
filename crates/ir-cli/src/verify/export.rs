use std::{
    collections::BTreeMap,
    fs::{self, File, OpenOptions},
    io::{self, Write},
    ops::RangeInclusive,
    path::{Path, PathBuf},
};

use arch_gba::AAPCS;
use gba_image::rom_bytes;
use ir_analysis::project::{
    Manifest, Project, SummaryContract, SummaryFootprint, SummaryStack, ValueConstraint, ValuePrecondition, Verification,
    VerifiedSummary,
};
use ir_core::{
    ast::{Function, RegId},
    provenance::Address,
};
use ir_sat::spec::{Contract, ExactLimits};

pub(super) struct Source {
    pub name: String,
    pub entry: Address,
    pub body_len: u64,
    pub rom: Vec<u8>,
    pub catalog: BTreeMap<Address, (String, u64)>,
    pub spec_text: String,
    pub projection: SummaryContract,
    pub footprint: SummaryFootprint,
}

impl Source {
    /// Whether the proved `binary` is parametric in the entry SP and link the verify
    /// `contract` fixed (see [`super::parametric`]; `limits` bound its exact query); the
    /// receipt's fixed-state note.
    pub(super) fn parametric(&self, binary: &Function, contract: &Contract, limits: ExactLimits) -> Result<String, String> {
        let below_sp = match self.projection.stack {
            SummaryStack::AbiPrivate { below_sp } => below_sp,
            SummaryStack::None => 0,
        };
        super::parametric::check(binary, contract, self.entry, self.body_len, below_sp, limits)
    }

    /// The projection of an exact proof: a narrowed entry range (`--entry-range`) of a
    /// parameter register becomes its precondition (intersected with an existing range
    /// on that register, one guard per register). `fixed` names the entry state the
    /// proof fixed and why the receipt still holds for every ABI-valid SP and return.
    pub(super) fn exact(
        mut self, narrowed: Option<(RegId, RangeInclusive<u64>)>, certificate: &str, fixed: &str,
    ) -> Result<Self, String> {
        let mut scope = String::new();
        if let Some((register, range)) = narrowed {
            let width = self.projection.parameters.iter().find(|p| p.register == register.0).map(|p| p.width)
                .ok_or_else(|| format!("--entry-range narrows r{}, which is not a summary parameter", register.0))?;
            let (mut min, mut max) = (*range.start(), *range.end());
            let preconditions = &mut self.projection.preconditions;
            if let Some(at) = preconditions.iter().position(|p| p.register == register.0) {
                let ValueConstraint::UnsignedRange { min: was_min, max: was_max } = preconditions[at].constraint else {
                    return Err(format!("r{} already carries a non-range precondition", register.0));
                };
                (min, max) = (min.max(was_min), max.min(was_max));
                if min > max {
                    return Err(format!("--entry-range r{} is disjoint from its precondition {was_min:#x}..={was_max:#x}", register.0));
                }
                preconditions.remove(at);
            }
            preconditions.push(ValuePrecondition { register: register.0, width, constraint: ValueConstraint::UnsignedRange { min, max } });
            scope = format!("; precondition r{} in {min:#x}..={max:#x}", register.0);
            self.projection.domain.push_str(&scope);
        }
        self.projection.test_domain = format!("exact proof ({certificate}) under the verify contract{scope}; {fixed}");
        Ok(self)
    }

    /// Seals and appends the receipt with `verification` as its evidence.
    pub(super) fn write(self, dir: &Path, verification: Verification) -> Result<VerifiedSummary, String> {
        let Self { name, entry, body_len, rom, catalog, spec_text, projection, footprint } = self;
        let fetch = |entry: Address, len: u64| {
            if catalog.get(&entry).is_none_or(|(_, size)| *size != len || len == 0) {
                return Err(format!("summary extent does not match executable ELF function {entry:?}"));
            }
            rom_bytes(&rom, entry.pc, usize::try_from(len).map_err(|error| error.to_string())?)
        };
        let summary = VerifiedSummary::seal(
            entry.into(), &rom, fetch(entry, body_len)?, format!("specs/{name}.ir"), &spec_text,
            projection, verification, footprint, &AAPCS,
        )?;
        append(dir, &summary, &spec_text, |project| {
            project.bind_summaries(&rom, "gba", "aapcs", &AAPCS, fetch).map(|_| ())
        })?;
        Ok(summary)
    }
}

fn append(dir: &Path, record: &VerifiedSummary, text: &str, check: impl FnOnce(&Project) -> Result<(), String>) -> Result<(), String> {
    let manifest = dir.join("manifest.json");
    // Do not turn a nonempty directory of unrecognized files into a project.
    let new_project = match fs::symlink_metadata(&manifest) {
        Ok(meta) if meta.is_file() => false,
        Ok(_) => return Err(format!("{}: expected a regular manifest file", manifest.display())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            match fs::read_dir(dir) {
                Ok(mut entries) => {
                    if entries.next().is_some() {
                        return Err(format!("{}: nonempty directory without a project manifest", dir.display()));
                    }
                }
                Err(error) if error.kind() == io::ErrorKind::NotFound => {
                    fs::create_dir_all(dir).map_err(|error| path_error(dir, error))?;
                }
                Err(error) => return Err(path_error(dir, error)),
            }
            true
        }
        Err(error) => return Err(path_error(&manifest, error)),
    };
    let facts = dir.join("facts");
    directory(&facts)?;
    let (pending, mut file) = Pending::begin(facts.join(".summaries.pending"))?;
    let mut records = if new_project {
        let contents = Manifest {
            version: 1, sha1: record.image_sha1.clone(), isa: "gba".into(), abi: "aapcs".into(),
            contracts: Vec::new(), rule_packs: Vec::new(), code: Vec::new(), memory: Vec::new(),
        };
        let bytes = serde_json::to_vec_pretty(&contents).map_err(|error| path_error(&manifest, error))?;
        write_new(&manifest, &bytes)?;
        Vec::new()
    } else {
        let project = Project::load(dir)?;
        check(&project)?;
        project.summaries
    };
    if let Some(prior) = records.iter().find(|prior| prior.entry == record.entry) {
        if prior == record { return Ok(()); }
        return Err(format!("summary {} already exists with different spec, evidence, or projection", record.entry));
    }
    let specs = facts.join("specs");
    directory(&specs)?;
    let path = facts.join(&record.spec);
    match fs::symlink_metadata(&path) {
        Ok(meta) if meta.is_file() => {
            if fs::read(&path).map_err(|error| path_error(&path, error))? != text.as_bytes() {
                return Err(format!("{}: summary spec already exists with different content", path.display()));
            }
        }
        Ok(_) => return Err(format!("{}: expected a regular spec file", path.display())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => write_new(&path, text.as_bytes())?,
        Err(error) => return Err(path_error(&path, error)),
    }
    records.push(record.clone());
    records.sort_unstable_by_key(|r| r.entry);
    for record in &records {
        serde_json::to_writer(&mut file, record).map_err(|error| path_error(pending.path(), error))?;
        file.write_all(b"\n").map_err(|error| path_error(pending.path(), error))?;
    }
    drop(file);
    pending.publish(&facts.join("summaries.jsonl"))
}

fn directory(path: &Path) -> Result<(), String> {
    match fs::create_dir(path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_dir() => Ok(()),
            Ok(_) => Err(format!("{}: expected a directory, not a symlink", path.display())),
            Err(error) => Err(path_error(path, error)),
        },
        Err(error) => Err(path_error(path, error)),
    }
}

fn create_new(path: &Path) -> Result<File, String> {
    OpenOptions::new().write(true).create_new(true).open(path).map_err(|error| path_error(path, error))
}

fn write_new(path: &Path, bytes: &[u8]) -> Result<(), String> {
    create_new(path)?.write_all(bytes).map_err(|error| path_error(path, error))
}

fn path_error(path: &Path, error: impl std::fmt::Display) -> String { format!("{}: {error}", path.display()) }

struct Pending(Option<PathBuf>);

impl Pending {
    fn begin(path: PathBuf) -> Result<(Self, File), String> {
        let file = create_new(&path)?;
        Ok((Self(Some(path)), file))
    }

    fn path(&self) -> &Path { self.0.as_deref().expect("unpublished file") }

    fn publish(mut self, index: &Path) -> Result<(), String> {
        fs::rename(self.path(), index).map_err(|error| path_error(index, error))?;
        self.0 = None;
        Ok(())
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        if let Some(path) = self.0.take() { let _ = fs::remove_file(path); }
    }
}
