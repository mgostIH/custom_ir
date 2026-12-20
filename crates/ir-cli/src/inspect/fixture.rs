use arch_common::MachineTarget;
use std::collections::BTreeMap;

use arch_common::{Abi, Lifted, Lifter, Window, image_sha1};
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::Gba;
use arch_common::registers::x86::LONG;
use arch_x86::assume_canonical_memory_and_control_targets;
use ir_core::{ast::ContextId, provenance::Address};
use ir_report::{dossier::Image, dossier::ImageMapping};

use super::target::hex_digest;

macro_rules! corpus {
    ($mode:literal) => {
        (
            include_str!(concat!(
                "../../../ir-analysis/tests/fixtures/inspect-",
                $mode,
                ".hex"
            )),
            include_str!(concat!(
                "../../../ir-analysis/tests/fixtures/inspect-",
                $mode,
                ".map"
            )),
        )
    };
}

pub fn visit(
    mode: Option<&str>, mut inspect: impl FnMut(Fixture<'_>) -> Result<(), String>,
) -> Result<(), String> {
    let modes = ["arm", "thumb", "x86"];
    let x86 = assume_canonical_memory_and_control_targets();
    for mode in mode.as_ref().map_or(modes.as_slice(), std::slice::from_ref) {
        let (context, target, lifter, (bytes, manifest)): (_, _, &dyn Lifter, _) = match *mode {
            "arm" => (ARM, MachineTarget::GBA, &Gba, corpus!("arm")),
            "thumb" => (THUMB, MachineTarget::GBA, &Gba, corpus!("thumb")),
            // Fixture objects, near targets, and stack occupy canonical ranges.
            "x86" => (LONG, MachineTarget::X86_SYSV, &x86, corpus!("x86")),
            _ => return Err(format!("unknown fixture architecture {mode:?}; expected arm, thumb or x86")),
        };
        let profile = arch_common::TargetProfile::for_format(target.profile().isa(), arch_common::BinaryFormat::Raw)
            .ok_or("invalid fixture target")?;
        let target = MachineTarget::bind(profile, target.abi_id()).map_err(|e| e.to_string())?;
        load(mode, context, target, lifter, bytes, manifest, &mut inspect)?;
    }
    Ok(())
}

pub struct Fixture<'a> {
    pub mode: &'a str,
    pub target: MachineTarget,
    pub abi: &'static Abi<'static>,
    pub lifter: &'a dyn Lifter,
    pub names: BTreeMap<Address, String>,
    pub roots: Vec<Address>,
    pub readonly: Vec<(u64, &'a [u8])>,
    context: ContextId,
    code: Vec<(u64, &'a [u8])>,
    mappings: Vec<ImageMapping>,
    digest: String,
}

impl Fixture<'_> {
    pub fn image(&self) -> Image<'_> {
        Image {
            origin: super::target::fixture_origin(self.target),
            readonly_contract: Default::default(),
            digest: Some(&self.digest),
            placement: ir_index::ImagePlacement::Unmapped,
            mappings: &self.mappings,
            readonly: &self.readonly,
        }
    }

    pub(super) fn decode_ranges(&self) -> Vec<ir_analysis::project::CodeRange> {
        self.code.iter().map(|&(start, bytes)| ir_analysis::project::CodeRange {
            context: self.context.0, start, end: start + bytes.len() as u64,
        }).collect()
    }

    pub fn code_window(&self, address: Address) -> Option<&[u8]> {
        if address.context != self.context || self.target.pc(address.context, address.pc).is_err() {
            return None;
        }
        for &(start, bytes) in &self.code {
            if let Some(window) = address.pc.checked_sub(start)
                .and_then(|offset| usize::try_from(offset).ok())
                .and_then(|offset| bytes.get(offset..))
                .filter(|window| !window.is_empty())
            {
                return Some(window);
            }
        }
        None
    }

    pub fn decode(&self, address: Address, lifter: &dyn Lifter) -> Result<Option<Lifted>, String> {
        self.code_window(address).map(|bytes| lifter.lift(Window { address, bytes })).transpose()
    }
}

fn load(
    mode: &str,
    context: ContextId,
    target: MachineTarget,
    lifter: &dyn Lifter,
    hex: &str,
    manifest: &str,
    inspect: &mut impl FnMut(Fixture<'_>) -> Result<(), String>,
) -> Result<(), String> {
    let image = hex
        .split_ascii_whitespace()
        .map(|pair| u8::from_str_radix(pair, 16))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|error| format!("invalid {mode} fixture bytes: {error}"))?;
    let mut lines = manifest.lines();
    let base = lines
        .next()
        .and_then(|line| line.strip_prefix("image "))
        .and_then(parse_pc)
        .ok_or_else(|| format!("missing {mode} fixture image base"))?;
    let mut names = BTreeMap::new();
    let mut roots = Vec::new();
    let mut code = Vec::new();
    let mut readonly = Vec::new();
    for line in lines {
        let invalid = || format!("invalid {mode} fixture manifest record: {line:?}");
        let mut words = line.split_ascii_whitespace();
        let kind = words.next().ok_or_else(invalid)?;
        let start = words.next().and_then(parse_pc).ok_or_else(invalid)?;
        let end = words.next().and_then(parse_pc).ok_or_else(invalid)?;
        let offset = |pc: u64| pc.checked_sub(base).and_then(|n| usize::try_from(n).ok());
        let bytes = image
            .get(offset(start).ok_or_else(invalid)?..offset(end).ok_or_else(invalid)?)
            .filter(|bytes| !bytes.is_empty())
            .ok_or_else(invalid)?;
        let address = Address { context, pc: start };
        match kind {
            "fn" | "root" | "object" => {
                let name = words.next().ok_or_else(invalid)?;
                names.insert(address, name.to_owned());
                if kind == "root" {
                    roots.push(address);
                }
            }
            "code" => code.push((start, bytes)),
            "readonly" => readonly.push((start, bytes)),
            _ => return Err(invalid()),
        }
        if words.next().is_some() {
            return Err(invalid());
        }
    }
    if roots.is_empty() {
        return Err(format!("missing {mode} fixture root"));
    }
    let digest = hex_digest(image_sha1(&image));
    let mappings = code.iter().chain(&readonly).map(|&(pc, bytes)| ImageMapping {
        guest: Address { context, pc },
        file_offset: pc - base,
        len: bytes.len() as u64,
    }).collect();
    inspect(Fixture {
        mode, target, context, lifter, names, roots, code, readonly, mappings, digest,
        abi: target.abi(),
    })
}

fn parse_pc(text: &str) -> Option<u64> {
    u64::from_str_radix(text, 16).ok()
}
