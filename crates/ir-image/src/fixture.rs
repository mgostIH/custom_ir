//! Embedded, manifest-scoped loader fixtures. Code and immutable data windows
//! are independent, just as on an admitted binary.
use arch_common::MachineTarget;
use std::collections::BTreeMap;

use crate::{ImageMapping, hex_digest};
pub mod n64;
use arch_common::registers::gba::{ARM, THUMB};
use arch_common::registers::x86::LONG;
use arch_common::{Lifted, Lifter, Window, image_sha1};
use arch_gba::Gba;
use arch_x86::assume_canonical_memory_and_control_targets;
use ir_core::{ast::ContextId, provenance::Address};
macro_rules! corpus {
    ($mode:literal) => {
        (
            include_str!(concat!(
                "../../ir-analysis/tests/fixtures/inspect-",
                $mode,
                ".hex"
            )),
            include_str!(concat!(
                "../../ir-analysis/tests/fixtures/inspect-",
                $mode,
                ".map"
            )),
        )
    };
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EmbeddedFixture {
    Arm,
    Thumb,
    X86,
    N64,
}

impl EmbeddedFixture {
    pub fn visit<R>(
        self,
        inspect: impl FnOnce(Fixture<'_>) -> Result<R, String>,
    ) -> Result<R, String> {
        let x86 = assume_canonical_memory_and_control_targets();
        let (mode, context, target, lifter, (hex, manifest)): (_, _, _, &dyn Lifter, _) = match self
        {
            Self::N64 => {
                let bytes=n64::image();
                let code=n64::TEXT.iter().map(|r|(r.start,&bytes[(r.start-n64::CODE)as usize..(r.end-n64::CODE)as usize])).collect();
                return inspect(Fixture{target:MachineTarget::MIPS_O32,context:n64::ENTRY.context,lifter:&arch_mips::Vr4300,
                    names:BTreeMap::from([(n64::ENTRY,"entry".into()),(n64::HELPER,"helper".into())]),
                    roots:vec![n64::ENTRY,n64::HELPER],code,readonly:vec![(n64::CODE,&bytes)],
                    mappings:vec![ImageMapping{guest:n64::ENTRY,file_offset:0,len:bytes.len() as u64}],
                    digest:hex_digest(image_sha1(&bytes)),
                });
            }
            Self::Arm => ("arm", ARM, MachineTarget::GBA, &Gba, corpus!("arm")),
            Self::Thumb => ("thumb", THUMB, MachineTarget::GBA, &Gba, corpus!("thumb")),
            Self::X86 => ("x86", LONG, MachineTarget::X86_SYSV, &x86, corpus!("x86")),
        };
        let profile = arch_common::TargetProfile::for_format(
            target.profile().isa(),
            arch_common::BinaryFormat::Raw,
        )
        .ok_or("invalid fixture target")?;
        let target = MachineTarget::bind(profile, target.abi_id()).map_err(|e| e.to_string())?;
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
        let mappings = code
            .iter()
            .chain(&readonly)
            .map(|&(pc, bytes)| ImageMapping {
                guest: Address { context, pc },
                file_offset: pc - base,
                len: bytes.len() as u64,
            })
            .collect();
        inspect(Fixture {
            target,
            context,
            lifter,
            names,
            roots,
            code,
            readonly,
            mappings,
            digest,
        })
    }
}

pub struct Fixture<'a> {
    pub target: MachineTarget,
    pub lifter: &'a dyn Lifter,
    pub names: BTreeMap<Address, String>,
    pub roots: Vec<Address>,
    pub readonly: Vec<(u64, &'a [u8])>,
    context: ContextId,
    code: Vec<(u64, &'a [u8])>,
    pub mappings: Vec<ImageMapping>,
    pub digest: String,
}

impl Fixture<'_> {
    pub fn origin(&self) -> &'static str {
        use arch_common::Isa;
        match self.target.profile().isa() {
            Isa::Gba => {
                "embedded ARMv4T fixture; manifest authorizes code windows and immutable data separately"
            }
            Isa::X86_64 => {
                "embedded x86-64 fixture; assumes 48-bit canonical dynamic data memory spans and canonical dynamic near control targets; other host faults and static noncanonical guards retained"
            }
            Isa::MipsO32 => "embedded VR4300 fixture",
        }
    }
    pub fn decode_ranges(&self) -> Vec<ir_analysis::project::CodeRange> {
        self.code
            .iter()
            .map(|&(start, bytes)| ir_analysis::project::CodeRange {
                context: self.context.0,
                start,
                end: start + bytes.len() as u64,
            })
            .collect()
    }

    pub fn code_window(&self, address: Address) -> Option<&[u8]> {
        if address.context != self.context || self.target.pc(address.context, address.pc).is_err() {
            return None;
        }
        for &(start, bytes) in &self.code {
            if let Some(window) = address
                .pc
                .checked_sub(start)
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
        self.code_window(address)
            .map(|bytes| lifter.lift(Window { address, bytes }))
            .transpose()
    }
}

fn parse_pc(text: &str) -> Option<u64> {
    u64::from_str_radix(text, 16).ok()
}
