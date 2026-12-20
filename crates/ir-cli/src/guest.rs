//! CLI parsing and startup binding for single-function guest queries.
use std::{iter::Peekable, path::Path};

use ir_analysis::project::Project;
use ir_passes::ReadOnlyImage;

use crate::{check::{self, BoundImage, BoundOptions}, format::TextFormat, image_bytes::{self, Image, value}};

const INPUT: &str = "choose one guest image: --elf FILE, --pe FILE, --real [DIR], or --n64 PATH";

#[derive(Default)]
pub(super) struct Input {
    image: image_bytes::Options,
    project: Option<String>,
    target: Option<String>,
    entry: Option<ir_index::overlay::PcSelector>,
    settings: BoundOptions,
    format: TextFormat,
}

#[derive(Clone, Copy)]
pub(super) struct Target<'a> {
    pub text: &'a str,
    pub root: check::BoundRoot<'a>,
}

impl<'a> From<&'a str> for Target<'a> {
    fn from(text: &'a str) -> Self { Self { text, root: text.into() } }
}

impl Input {
    pub(super) fn set_target(&mut self, target: String) -> Result<(), String> {
        assign(&mut self.target, target, "--symbol/--entry")
    }

    pub(super) fn set_entry(&mut self, pc: ir_index::overlay::PcSelector) -> Result<(), String> {
        self.set_target(pc.to_string())?;
        self.entry = Some(pc);
        Ok(())
    }

    pub(super) fn take(&mut self, flag: &str, args: &mut Peekable<impl Iterator<Item = String>>) -> Result<bool, String> {
        match flag {
            "--project" => assign(&mut self.project, value(flag, args)?, flag)?,
            "--symbol" => self.set_target(value(flag, args)?)?,
            "--entry" => {
                let addr = value(flag, args)?;
                let pc = ir_index::overlay::PcSelector::parse(&addr).ok_or_else(|| format!("invalid entry address {addr:?}"))?;
                self.set_entry(pc)?;
            }
            "--ram" => self.settings.ordinary_ram = true,
            "--private-stack" => self.settings.private_stack = true,
            "--assume-default-mxcsr" => self.settings.mxcsr = true,
            "--assume-aligned-loads" => self.settings.aligned = true,
            "--format" => {
                self.format = match value(flag, args)?.as_str() {
                    "text" => TextFormat::Text,
                    "json" => TextFormat::Json,
                    _ => return Err("--format expects text or json".into()),
                };
            }
            _ => return self.image.take(flag, args),
        }
        Ok(true)
    }

    pub(super) fn index_only(&self) -> Option<(Option<&str>, TextFormat)> {
        (!self.image.is_set() && self.project.is_none())
            .then_some((self.target.as_deref(), self.format))
    }

    pub(super) fn run<T>(self,
        f: impl FnOnce(&BoundImage<'_, '_>, Option<Target<'_>>, BoundOptions, TextFormat) -> Result<T, String>,
    ) -> Result<T, String> {
        let (image, source) = self.image.load_for_project(self.project.is_some())?;
        with_image(&image.ok_or(INPUT)?, source, self.project.as_deref().map(Path::new), |bound| {
            let entry = self.entry.map(|pc| ir_index::GuestSite::resolve(bound.abi(), pc)).transpose()?;
            let target = self.target.as_deref().map(|text| Target { text, root: match entry {
                Some(site) => check::BoundRoot::Explicit(check::ElfRoot::Entry(site)),
                None => text.into(),
            }});
            f(bound, target, self.settings, self.format)
        })
    }
}

fn assign(slot: &mut Option<String>, value: String, flag: &str) -> Result<(), String> {
    if slot.replace(value).is_some() { return Err(format!("repeated {flag}")); }
    Ok(())
}
pub(super) fn with_image<T>(image: &Image, source: Option<Vec<u8>>, project_path: Option<&Path>,
    f: impl FnOnce(&BoundImage<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    with_input(image, source, project_path.map(Package::Project), |bound| f(bound).map_err(Into::into))
        .map_err(|e| e.to_string())
}

#[derive(Clone, Copy)]
pub(crate) enum Package<'a> { Project(&'a Path), Summary(&'a Path) }

pub(crate) fn with_input<T>(image: &Image, source: Option<Vec<u8>>, input: Option<Package<'_>>,
    f: impl FnOnce(&BoundImage<'_, '_>) -> Result<T, check::AnalysisError>,
) -> Result<T, check::AnalysisError> {
    let project_path = match input { Some(Package::Project(p)) => Some(p), _ => None };
    let elf = crate::eval::cartridge_elf(image)?;
    let cartridge = match (image, elf.as_ref()) {
        (Image::Real { bytes, .. }, Some(elf)) => Some(gba_image::ExecutableRom::new(elf, bytes)?),
        _ => None,
    };
    let session = if let Some(Package::Summary(dir)) = input {
        Some(check::Session::load(dir,image,cartridge.as_ref(),source.as_deref())?)
    } else if let Some(dir) = project_path {
        let path = dir.join("manifest.json");
        let meta = path.symlink_metadata().map_err(|e|format!("{}: {e}",path.display()))?;
        if !meta.is_file() || meta.len() > ir_sat::receipt::wire::MAX_RECORD as u64 { return Err("invalid project manifest".into()); }
        let header: serde_json::Value = serde_json::from_slice(&std::fs::read(path).map_err(|e|e.to_string())?).map_err(|e|e.to_string())?;
        if header["format"] == ir_sat::receipt::wire::PACKAGE {
            Some(check::Session::load(dir,image,cartridge.as_ref(),source.as_deref())?)
        } else { None }
    } else { None };
    let project = project_path.filter(|_| session.is_none()).map(Project::load).transpose()?;
    if let Some(project) = &project {
        if !project.summaries.is_empty() { return Err("legacy summary receipts cannot authorize checks; publish a v3 proof package".into()); }
        if project.manifest.memory_contract() == Some(ir_core::memory::MemoryContract::PreciseFaults) {
            return Err("project requires precise faults; guest queries use normal memory".into());
        }
        let (isa, abi) = match image {
            Image::Real { .. } => ("gba", "aapcs"), Image::Elf(_) => ("x86", "sysv"),
            Image::Pe(_) => ("x86", "win64"), Image::N64 { .. } => ("mips", "o32"),
        };
        project.check_image(image.digest(),isa,abi)?;
        project.check_placement(image.placement().load_base())?;
    }
    let ranges = cartridge.as_ref().and_then(|cart| project.as_ref().filter(|p|!p.manifest.memory.is_empty()).map(|p|p.readonly(cart.readonly())));
    let readonly = ranges.as_deref().map(ReadOnlyImage::new).transpose()?;
    f(&BoundImage { image, cartridge: cartridge.as_ref(), readonly: readonly.as_ref(),
        receipts: session.as_ref(), project_data: project.as_ref() })
}