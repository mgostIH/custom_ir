use std::{io::Write, path::{Path, PathBuf}};

use ir_index::overlay::Overlay;

use crate::image_bytes::Options as ImageOptions;

mod c_header;
mod dwarf;

pub(crate) const USAGE: &str = "Usage: custom-ir overlay init --output PATH (--pe|--elf|--real|--n64) IMAGE\n\
  custom-ir overlay import-c --header PATH --overlay PATH [--abi win64|sysv|aapcs|o32] [--ptr-bits 64|32]\n\
      [--image-sha1 SHA1 | (--pe|--elf|--real|--n64) IMAGE]\n\
  custom-ir overlay import-dwarf --elf PATH --overlay PATH [--base HEX]\n\
Overlay data is presentation-only; hypotheses do not supply proof premises.";

#[derive(Default)]
pub(crate) struct Options {
    pub(crate) path: Option<PathBuf>,
    pub(crate) allow_mismatch: bool,
}

impl Options {
    pub(crate) fn take(&mut self, flag: &str, args: &mut impl Iterator<Item = String>) -> Result<bool, String> {
        match flag {
            "--overlay" => {
                let value = argument(flag, args)?;
                if self.path.replace(value.into()).is_some() { return Err("repeated --overlay".into()); }
            }
            "--allow-sha1-mismatch" => {
                if std::mem::replace(&mut self.allow_mismatch, true) { return Err("repeated --allow-sha1-mismatch".into()); }
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub(crate) fn load(&self, project: Option<&Path>, sha1: Option<&str>) -> Result<Option<Overlay>, String> {
        let overlay = if let Some(path) = &self.path { Some(Overlay::read(path)?) }
            else if let Some(project) = project { Overlay::read_optional(&project.join("overlay.json"))? }
            else { None };
        if let Some(overlay) = &overlay {
            overlay.check_image(sha1.ok_or("overlay requires an active guest image or index")?, self.allow_mismatch)?;
        } else if self.allow_mismatch {
            return Err("--allow-sha1-mismatch requires an overlay".into());
        }
        Ok(overlay)
    }
}

pub(crate) fn placement(origin: &str) -> Option<u64> {
    if origin.starts_with("Linux x86-64 ELF64 executable, fixed addresses:") { return Some(0); }
    let tail = origin.split_once(" at base ")?.1;
    let (base, _) = tail.split_once(':')?;
    ir_index::overlay::parse_address(base)
}

pub(crate) fn index_base(header: &ir_index::Header) -> Option<u64> {
    if header.isa != "x86" { Some(0) } else { header.contracts.first().and_then(|origin| placement(origin)) }
}

pub(crate) fn argument(flag: &str, args: &mut impl Iterator<Item = String>) -> Result<String, String> {
    args.next().filter(|s| !s.is_empty() && !s.starts_with("--")).ok_or_else(|| format!("{flag} requires a value"))
}

pub(crate) fn update(path: &Path, image_sha1: Option<&str>) -> Result<Overlay, String> {
    if let Some(overlay) = Overlay::read_optional(path)? {
        if let Some(digest) = image_sha1 { overlay.check_image(digest, false)?; }
        Ok(overlay)
    } else {
        Overlay::new(image_sha1.ok_or("a new overlay requires --image-sha1 or a guest image")?)
    }
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let mut args = args.into_iter();
    let Some(command) = args.next() else { return Err(USAGE.into()); };
    if matches!(command.as_str(), "-h" | "--help") {
        return writeln!(out, "{USAGE}").map_err(|e| e.to_string());
    }
    let (mut output, mut path, mut header, mut elf, mut sha1, mut ptr_bits) = (None, None, None, None, None, None);
    let (mut abi, mut base) = (None, None);
    let mut image = ImageOptions::default();
    while let Some(flag) = args.next() {
        let slot = match (command.as_str(), flag.as_str()) {
            ("init", "--output") => &mut output,
            ("import-c" | "import-dwarf", "--overlay") => &mut path,
            ("import-c", "--header") => &mut header,
            ("import-c", "--ptr-bits") => &mut ptr_bits,
            ("import-c", "--abi") => &mut abi,
            ("import-dwarf", "--base") => &mut base,
            ("import-c", "--image-sha1") => &mut sha1,
            ("import-dwarf", "--elf") => &mut elf,
            ("init" | "import-c", _) if image.take(&flag, &mut args)? => continue,
            _ => return Err(format!("unknown overlay command or option {command} {flag}\n{USAGE}")),
        };
        if slot.replace(argument(&flag, &mut args)?).is_some() { return Err(format!("repeated {flag}")); }
    }
    match command.as_str() {
        "init" => {
            let output = PathBuf::from(output.ok_or("overlay init requires --output")?);
            let image = image.load()?.ok_or("overlay init requires a guest image")?;
            if Overlay::read_optional(&output)?.is_some() { return Err("overlay already exists".into()); }
            let mut overlay = Overlay::new(image.digest())?;
            overlay.image_base = Some(image.load_base());
            overlay.write_atomic(&output)
        }
        "import-c" => {
            let path = PathBuf::from(path.ok_or("overlay import-c requires --overlay")?);
            let header = PathBuf::from(header.ok_or("overlay import-c requires --header")?);
            if image.is_set() && sha1.is_some() { return Err("--image-sha1 and a guest image are mutually exclusive".into()); }
            use c_header::Abi;
            use crate::image_bytes::Image;
            let ptr_bytes = match ptr_bits.as_deref() {
                None => None, Some("32") => Some(4), Some("64") => Some(8),
                Some(_) => return Err("--ptr-bits requires 64 or 32".into()),
            };
            let image = image.load()?;
            let inferred = image.as_ref().map(|image| match image {
                Image::Pe(_) => Abi::Win64, Image::Elf(_) => Abi::Sysv,
                Image::Real { .. } => Abi::Aapcs, Image::N64 { .. } => Abi::O32,
            });
            let explicit = match abi.as_deref() {
                None => None, Some("win64") => Some(Abi::Win64), Some("sysv") => Some(Abi::Sysv),
                Some("aapcs") => Some(Abi::Aapcs), Some("o32") => Some(Abi::O32),
                Some(_) => return Err("--abi requires win64, sysv, aapcs or o32".into()),
            };
            if explicit.zip(inferred).is_some_and(|(a, b)| a != b) { return Err("--abi conflicts with guest image".into()); }
            let layout = explicit.or(inferred);
            if layout.zip(ptr_bytes).is_some_and(|(abi, ptr)| abi.ptr() != ptr) {
                return Err("--ptr-bits conflicts with target ABI".into());
            }
            let ptr_bytes = ptr_bytes.or(layout.map(Abi::ptr)).unwrap_or(8);
            let digest = image.as_ref().map(crate::image_bytes::Image::digest).or(sha1.as_deref());
            let mut overlay = update(&path, digest)?;
            if let Some(image) = &image {
                overlay.check_base(Some(image.load_base()))?;
                overlay.image_base = Some(image.load_base());
            }
            let bytes = read_regular(&header, c_header::MAX_BYTES)?;
            let text = std::str::from_utf8(&bytes).map_err(|e| format!("{}: {e}", header.display()))?;
            overlay.structs.extend(c_header::parse(text, ptr_bytes, layout).map_err(|e| format!("{}: {e}", header.display()))?);
            overlay.write_atomic(&path)
        }
        "import-dwarf" => {
            let path = PathBuf::from(path.ok_or("overlay import-dwarf requires --overlay")?);
            let elf = PathBuf::from(elf.ok_or("overlay import-dwarf requires --elf")?);
            let bytes = read_regular(&elf, dwarf::MAX_ELF_BYTES)?;
            let digest = crate::inspect::target::hex_digest(arch_common::image_sha1(&bytes));
            let mut overlay = update(&path, Some(&digest))?;
            let base = base.as_deref().map(|text| ir_index::overlay::parse_address(text).ok_or("--base requires a hexadecimal address")).transpose()?;
            dwarf::import(&bytes, &mut overlay, base).map_err(|e| format!("{}: {e}", elf.display()))?;
            overlay.write_atomic(&path)
        }
        _ => Err(USAGE.into()),
    }
}

fn read_regular(path: &Path, cap: usize) -> Result<Vec<u8>, String> {
    if !std::fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?.is_file() {
        return Err(format!("{}: expected a regular file", path.display()));
    }
    ir_core::io::read_file(path, cap).map_err(|e| format!("{}: {e}", path.display()))
}
