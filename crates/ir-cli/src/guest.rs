//! CLI parsing and startup binding for single-function guest queries.
use ir_image::ImageBytes;
use std::{iter::Peekable, path::Path};

use ir_analysis::project::Project;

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
        let package = self.project.as_deref().map(Path::new).map(Package::Project);
        with_input(&image.ok_or(INPUT)?, source, package, self.settings.mxcsr, |bound| {
            let entry = self.entry.map(|pc| ir_index::GuestSite::resolve(bound.abi(), pc)).transpose()?;
            let target = self.target.as_deref().map(|text| Target { text, root: match entry {
                Some(site) => check::BoundRoot::Explicit(check::ElfRoot::Entry(site)),
                None => text.into(),
            }});
            f(bound, target, self.settings, self.format).map_err(Into::into)
        }).map_err(|e| e.to_string())
    }
}

fn assign(slot: &mut Option<String>, value: String, flag: &str) -> Result<(), String> {
    if slot.replace(value).is_some() { return Err(format!("repeated {flag}")); }
    Ok(())
}
pub(super) fn with_image<T>(image: &Image, source: Option<Vec<u8>>, project_path: Option<&Path>,
    f: impl FnOnce(&BoundImage<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    with_image_policy(image, source, project_path, false, f)
}

pub(super) fn with_image_policy<T>(image: &Image, source: Option<Vec<u8>>, project_path: Option<&Path>, mxcsr: bool,
    f: impl FnOnce(&BoundImage<'_, '_>) -> Result<T, String>,
) -> Result<T, String> {
    with_input(image, source, project_path.map(Package::Project), mxcsr, |bound| f(bound).map_err(Into::into))
        .map_err(|e| e.to_string())
}

#[derive(Clone, Copy)]
pub(crate) enum Package<'a> { Project(&'a Path), Summary(&'a Path) }

pub(crate) fn with_input<T>(image: &Image, source: Option<Vec<u8>>, input: Option<Package<'_>>, mxcsr: bool,
    f: impl FnOnce(&BoundImage<'_, '_>) -> Result<T, check::AnalysisError>,
) -> Result<T, check::AnalysisError> {
    let elf = crate::eval::cartridge_elf(image)?;
    let cartridge = match (image.bytes(), elf.as_ref()) {
        (ImageBytes::Gba { rom: bytes, .. }, Some(elf)) => Some(gba_image::ExecutableRom::new(elf, bytes)?),
        _ => None,
    };
    let (project, package) = match input {
        None => (None, None),
        Some(Package::Summary(dir)) => (None, Some(dir)),
        Some(Package::Project(dir)) => {
            let path = dir.join("manifest.json");
            let meta = path.symlink_metadata().map_err(|e|format!("{}: {e}",path.display()))?;
            if !meta.is_file() { return Err("invalid project manifest".into()); }
            let bytes = ir_core::io::read_file(&path, ir_sat::receipt::wire::MAX_RECORD).map_err(|e|e.to_string())?;
            let header: serde_json::Value = serde_json::from_slice(&bytes).map_err(|e|e.to_string())?;
            if header["format"] == ir_sat::receipt::wire::PACKAGE {
                (None, Some(dir))
            } else {
                (Some(Project::load(dir)?), None)
            }
        }
    };
    if let Some(project) = &project {
        if project.manifest.memory_contract() == Some(ir_core::memory::MemoryContract::PreciseFaults) {
            return Err("project requires precise faults; guest queries use normal memory".into());
        }
        let (isa, abi) = match image.bytes() {
            ImageBytes::Gba { .. } => ("gba", "aapcs"), ImageBytes::Elf(_) => ("x86", "sysv"),
            ImageBytes::Pe(_) => ("x86", "win64"), ImageBytes::N64(_) => ("mips", "o32"),
        };
        project.check_image(image.digest(),isa,abi)?;
        project.check_placement(image.placement().load_base())?;
    }
    let package = package.or_else(|| project.as_ref()?.receipt_package.as_deref());
    let session = package.map(|dir| check::Session::load(dir, image, source.as_deref(), project.as_ref(), mxcsr)).transpose()?;
    f(&BoundImage { image, cartridge: cartridge.as_ref(),
        receipts: session.as_ref(), project_data: project.as_ref() })
}