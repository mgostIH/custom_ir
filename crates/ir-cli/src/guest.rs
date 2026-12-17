//! CLI parsing and startup binding for single-function guest queries.
use std::{iter::Peekable, path::Path};

use ir_analysis::{project::{BoundSummaries, Project, ReadonlySummaries}, view::ValidatedSummaries};
use ir_passes::ReadOnlyImage;

use crate::{check::{self, BoundImage, BoundOptions}, format::TextFormat, image_bytes::{self, Image, value}};

const INPUT: &str = "choose one guest image: --elf FILE, --pe FILE, --real [DIR], or --n64 PATH";

#[derive(Default)]
pub(super) struct Input {
    image: image_bytes::Options,
    real: bool,
    checkout: Option<String>,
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
        let optional_path = |args: &mut Peekable<_>| {
            if args.peek().is_some_and(|s: &String| !s.starts_with("--")) { args.next() } else { None }
        };
        match flag {
            "--real" => {
                if std::mem::replace(&mut self.real, true) { return Err("repeated --real".into()); }
                if let Some(path) = optional_path(args) { assign(&mut self.checkout, path, flag)?; }
            }
            "--checkout" => assign(&mut self.checkout, value(flag, args)?, flag)?,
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
        (!self.real && self.checkout.is_none() && !self.image.is_set() && self.project.is_none())
            .then_some((self.target.as_deref(), self.format))
    }

    pub(super) fn run<T>(mut self,
        f: impl FnOnce(&BoundImage<'_, '_>, Option<Target<'_>>, BoundOptions, TextFormat) -> Result<T, String>,
    ) -> Result<T, String> {
        if self.checkout.is_some() && !self.real { return Err("--checkout requires --real".into()); }
        if self.real {
            let path = gba_image::checkout(self.checkout.map(Into::into))?;
            self.image.take("--real", &mut [path.into_os_string().into_string().map_err(|_| "non-UTF-8 image path")?].into_iter())?;
        }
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
    let elf = crate::eval::cartridge_elf(image)?;
    let cartridge = match (image, elf.as_ref()) {
        (Image::Real { bytes, .. }, Some(elf)) => Some(gba_image::ExecutableRom::new(elf, bytes)?),
        _ => None,
    };
    let mut project = project_path.map(Project::load).transpose()?;
    if let Some(project) = &mut project { crate::inspect::keep_unshadowed_summaries(project); }
    let other_summaries = project.as_ref().map(|project| bind_executable_summaries(image, source.as_deref(), project))
        .transpose()?.flatten();
    drop(source);
    let summaries: Option<ReadonlySummaries<'_>> = match (image, cartridge.as_ref(), project.as_ref()) {
        (Image::Real { bytes, .. }, Some(cartridge), Some(project)) => Some(check::bind_summaries(project, cartridge, bytes)?),
        (Image::Real { .. }, None, Some(_)) => return Err("--project requires a matched cartridge ELF and ROM".into()),
        _ => None,
    };
    let readonly = summaries.as_ref().map(|view| ReadOnlyImage::new(view.ranges.as_ref())).transpose()?;
    let receipts = match (&summaries, &readonly, image) {
        (Some(view), Some(readonly), Image::Real { bytes, .. }) => Some(ValidatedSummaries::new(&view.bound, readonly, bytes)?),
        _ => None,
    };
    let bound_summaries = receipts.as_ref().map(ValidatedSummaries::bound).or(other_summaries.as_ref());
    f(&BoundImage { image, cartridge: cartridge.as_ref(), readonly: readonly.as_ref(),
        receipts: receipts.as_ref(), project_data: project.as_ref(), bound_summaries })
}


fn bind_executable_summaries(image: &Image, raw: Option<&[u8]>, project: &Project) -> Result<Option<BoundSummaries>, String> {
    use crate::inspect::executable::{elf_body_bytes, pe_body_bytes};
    use ir_core::provenance::Address;
    if project.manifest.memory_contract() == Some(ir_core::memory::MemoryContract::PreciseFaults) {
        return Err("project requires precise faults; guest queries use normal memory".into());
    }
    let admit = |entry: Address, len: u64| {
        if project.manifest.code.is_empty() || project.admits_code(entry, len) { Ok(()) }
        else { Err(format!("receipt extent excluded by project code ranges at {entry:?}")) }
    };
    let bound = match image {
        Image::Real { .. } => return Ok(None),
        Image::Elf(executable) => {
            project.check_image(image.digest(), "x86", "sysv")?;
            if project.summaries.is_empty() { return Ok(None); }
            let raw = raw.ok_or("receipt validation requires the startup ELF bytes")?;
            let mappings = executable.mappings();
            project.bind_summaries(raw, "x86", "sysv", &arch_x86::SYSV, |entry, len| {
                admit(entry, len)?;
                elf_body_bytes(executable, raw, &mappings, entry, len)
            })?
        }
        Image::Pe(executable) => {
            project.check_image(image.digest(), "x86", "win64")?;
            if project.summaries.is_empty() { return Ok(None); }
            let raw = raw.ok_or("receipt validation requires the startup PE bytes")?;
            let mappings = executable.mappings();
            project.bind_summaries(raw, "x86", "win64", &arch_x86::WIN64, |entry, len| {
                admit(entry, len)?;
                pe_body_bytes(executable, raw, &mappings, entry, len)
            })?
        }
        Image::N64 { image: boot, .. } => {
            project.check_image(image.digest(), "mips", "o32")?;
            if project.summaries.is_empty() { return Ok(None); }
            let span = boot.kernel_range();
            project.bind_summaries(&boot.normalized, "mips", "o32", &arch_mips::O32, |entry, len| {
                admit(entry, len)?;
                let offset = entry.pc.checked_sub(span.start)
                    .filter(|_| entry.context == arch_mips::MIPS && entry.pc.is_multiple_of(4)
                        && len != 0 && len.is_multiple_of(4) && entry.pc.checked_add(len).is_some_and(|end| end <= span.end))
                    .ok_or("receipt extent is outside mapped boot code")?;
                let start = crate::n64::image::BOOT_START + offset as usize;
                Ok(&boot.normalized[start..start + len as usize])
            })?
        }
    };
    Ok(Some(bound))
}