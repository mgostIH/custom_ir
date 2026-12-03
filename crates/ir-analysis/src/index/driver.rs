//! Shared file/argument boundary for the GBA and N64 inspectors. Query mode never decodes code.
use super::Index;
use crate::{
    project::{Annotations, FunctionAnnotation, Project},
    whole::RunProfile,
};
use flate2::{Compression, write::GzEncoder};
use serde::Serialize;
use std::{
    collections::BTreeSet,
    ffi::OsString,
    fs::{self, File},
    io::{BufReader, BufWriter, Write},
    path::{Path, PathBuf},
    time::Instant,
};

pub const USAGE: &str = "--project DIR                 Matched image manifest, entries, hints and annotations\n  --index-all --index-out FILE  Build a deterministic whole-image summary (canonical L1)\n  --index-private-stack-values  Assume aligned byte RAM for private stack selector loads in guarded L2 only\n  --profile-out FILE            Separate timing profile, never part of index identity\n  --query-index FILE            Query an existing snapshot, without lifting or loading a ROM\n    --who-touches HEX | --global-struct HEX | --callers NAME_OR_HEX | --callees NAME_OR_HEX | --top-globals N | --stats";

/// Persist entry names as project assertions even when an ELF name is also present.
pub fn annotations(project: Option<&Project>) -> Annotations {
    let Some(project) = project else {
        return Annotations::default();
    };
    let mut annotations = project.annotations.clone();
    let named: BTreeSet<_> = annotations.functions.iter().map(|a| a.address).collect();
    annotations.functions.extend(
        project
            .entries
            .iter()
            .filter(|(at, _)| !named.contains(&(**at).into()))
            .map(|(&at, name)| FunctionAnnotation {
                address: at.into(),
                name: name.clone(),
            }),
    );
    annotations.functions.sort_unstable_by_key(|a| a.address);
    annotations
}

#[derive(Default)]
pub struct IndexOptions {
    pub project: Option<PathBuf>,
    pub index_out: Option<PathBuf>,
    pub profile_out: Option<PathBuf>,
    pub query_index: Option<PathBuf>,
    pub max_functions_explicit: bool,
    private_stack_values: bool,
    queries: Vec<(String, Option<String>)>,
}

/// Microseconds in image admission, per-instruction lifting and linking/canonicalization.
/// The latter two are subsets of whole::RunProfile's discovery wall time, not extra stages.
#[derive(Default, Serialize)]
pub struct DriverTiming {
    pub load_us: u64,
    pub decode_us: u64,
    pub canonical_us: u64,
}

impl IndexOptions {
    pub fn build_options(&self, frame: crate::frame::FrameContract, contracts: &mut Vec<String>) -> Result<crate::whole::BuildOptions, String> {
        if self.private_stack_values {
            if frame != crate::frame::FrameContract::AbiPrivateLocals {
                return Err("--index-private-stack-values requires ABI-private frame isolation".into());
            }
            contracts.push(crate::whole::PRIVATE_STACK_VALUE_CONTRACT.to_owned());
        }
        Ok(crate::whole::BuildOptions {
            frame_contract: frame, sample_memory: self.profile_out.is_some(), private_stack_values: self.private_stack_values,
            ..Default::default()
        })
    }

    /// Leave architecture-specific arguments intact, including non-UTF8 ROM paths.
    pub fn peel_os(
        args: impl IntoIterator<Item = OsString>,
    ) -> Result<(Self, Vec<OsString>), String> {
        let mut result = Self::default();
        let mut rest = Vec::new();
        let mut build = false;
        let mut args = args.into_iter();
        while let Some(arg) = args.next() {
            let flag = arg.to_str().unwrap_or("");
            let mut value = || {
                args.next()
                    .filter(|v| !v.to_string_lossy().starts_with("--"))
                    .ok_or_else(|| format!("{flag} requires a value"))
            };
            match flag {
                "--" => {
                    rest.push(arg);
                    rest.extend(args);
                    break;
                }
                "--index-all" => {
                    if std::mem::replace(&mut build, true) {
                        return Err("repeated --index-all".into());
                    }
                }
                "--index-private-stack-values" => {
                    if std::mem::replace(&mut result.private_stack_values, true) {
                        return Err("repeated --index-private-stack-values".into());
                    }
                }
                "--project" | "--index-out" | "--profile-out" | "--query-index" => {
                    let slot = match flag {
                        "--project" => &mut result.project,
                        "--index-out" => &mut result.index_out,
                        "--profile-out" => &mut result.profile_out,
                        _ => &mut result.query_index,
                    };
                    if slot.replace(value()?.into()).is_some() {
                        return Err(format!("repeated {flag}"));
                    }
                }
                "--stats" => result.queries.push((flag.into(), None)),
                "--who-touches" | "--global-struct" | "--callers" | "--callees"
                | "--top-globals" => {
                    let query = value()?
                        .into_string()
                        .map_err(|_| format!("{flag} requires UTF-8"))?;
                    result.queries.push((flag.into(), Some(query)));
                }
                _ => {
                    result.max_functions_explicit |= flag == "--max-functions";
                    rest.push(arg);
                }
            }
        }
        if build != result.index_out.is_some() {
            return Err("--index-all and --index-out FILE must be specified together".into());
        }
        if !build && result.private_stack_values {
            return Err("--index-private-stack-values requires --index-all".into());
        }
        if !build && result.profile_out.is_some() {
            return Err("--profile-out requires --index-all".into());
        }
        if result.query_index.is_some() && (build || !rest.is_empty()) {
            return Err("--query-index cannot be combined with lifting or display options".into());
        }
        if result.query_index.is_none() && !result.queries.is_empty() {
            return Err("index queries require --query-index FILE".into());
        }
        Ok((result, rest))
    }

    pub fn peel(args: impl IntoIterator<Item = String>) -> Result<(Self, Vec<String>), String> {
        let (opts, rest) = Self::peel_os(args.into_iter().map(OsString::from))?;
        Ok((
            opts,
            rest.into_iter()
                .map(|arg| arg.into_string().expect("original UTF-8 argument"))
                .collect(),
        ))
    }

    pub fn run_query(&self, out: &mut impl Write) -> Result<bool, String> {
        let Some(file) = &self.query_index else {
            return Ok(false);
        };
        let reader = BufReader::new(File::open(file).map_err(|e| format!("{}: {e}", file.display()))?);
        let index = Index::read(reader)?;
        let project = self.project.as_deref().map(Project::load).transpose()?;
        if self.queries.is_empty() {
            index.query_with_project("--stats", None, &mut *out, project.as_ref())?;
        }
        for (flag, value) in &self.queries {
            index.query_with_project(flag, value.as_deref(), &mut *out, project.as_ref())?;
        }
        Ok(true)
    }

    pub fn publish(
        &self,
        index: &Index,
        profile: &RunProfile,
        timing: DriverTiming,
        out: &mut impl Write,
    ) -> Result<(), String> {
        let path = self
            .index_out
            .as_deref()
            .ok_or("missing index destination")?;
        if let Some(other) = self.profile_out.as_deref()
            && output_path(other)? == output_path(path)?
        {
            return Err("profile and index must have different output paths".into());
        }
        // Measure the full cross-image merge separately from the SCC-local
        // shape projection. Persist site evidence once rather than duplicating
        // potentially huge field memberships in both layouts and functions.
        let census = self.profile_out.as_ref().map(|_| {
            let start=Instant::now();
            let layouts=super::globals::synthesize(index)?;
            let counts=super::globals::counts(&layouts);
            Ok::<_,String>((counts,start.elapsed().as_micros()))
        }).transpose()?;
        let start = Instant::now();
        atomic_write(path, |out| {
            if path.extension().is_some_and(|ext| ext == "jsonl") {
                return index.write(out);
            }
            // A standard reproducible gzip stream; no CLI compressor or C library.
            let mut writer = GzEncoder::new(out, Compression::default());
            index.write(&mut writer)?;
            writer.finish().map_err(|e| e.to_string())?;
            Ok(())
        })?;
        let serialization_us = start.elapsed().as_micros();
        #[derive(Serialize)]
        struct Profile<'a> {
            run: &'a RunProfile,
            driver: DriverTiming,
            serialization_us: u128,
            global_synthesis_us: u128,
            global_counts: super::globals::Counts,
        }
        if let Some(file) = &self.profile_out {
            let (global_counts,global_synthesis_us)=census.expect("requested census");
            atomic_write(file, |out| {
                serde_json::to_writer(
                    out,
                    &Profile {
                        run: profile,
                        driver: timing,
                        serialization_us,
                        global_counts,
                        global_synthesis_us,
                    },
                )
                .map_err(|e| e.to_string())
            })?;
        }
        writeln!(
            out,
            "{}: {} function records; {} bytes; index write {} us",
            path.display(),
            index.functions.len(),
            fs::metadata(path).map_err(|e| e.to_string())?.len(),
            serialization_us
        )
        .map_err(|e| e.to_string())
    }
}

fn output_path(path: &Path) -> Result<PathBuf, String> {
    let name = path.file_name().ok_or("expected output filename")?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    Ok(parent
        .canonicalize()
        .map_err(|e| format!("{}: {e}", parent.display()))?
        .join(name))
}

// A failed serialization must leave an existing, usable snapshot untouched.
fn atomic_write(
    path: &Path,
    write: impl FnOnce(&mut BufWriter<File>) -> Result<(), String>,
) -> Result<(), String> {
    let path = output_path(path)?;
    let mut name = path.file_name().expect("validated filename").to_owned();
    name.push(format!(".{}.tmp", std::process::id()));
    let tmp = path.with_file_name(name);
    let file = File::create_new(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
    let result = (|| {
        let mut writer = BufWriter::new(file);
        write(&mut writer)?;
        writer.flush().map_err(|e| e.to_string())?;
        drop(writer);
        fs::rename(&tmp, &path).map_err(|e| e.to_string())
    })();
    if result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result.map_err(|e| format!("{}: {e}", path.display()))
}
