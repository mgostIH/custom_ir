//! Loader byte admission shared by evaluation, inspection and checking.
use std::collections::BTreeMap;

use crate::image_bytes::{Image, ReadonlyPurpose};
use arch_common::Lifted;
use ir_core::{
    ast::{BlockId, Term},
    provenance::{Address, Site as IrSite},
};

pub(crate) fn cartridge_elf(image: &Image) -> Result<Option<gba_image::Elf<'_>>, String> {
    match image {
        Image::Real { elf: Some(elf), .. } => gba_image::parse_elf(elf).map(Some),
        Image::Pe(_) | Image::Elf(_) | Image::Real { elf: None, .. } | Image::N64 { .. } => Ok(None),
    }
}

pub(crate) fn concrete_readonly(image: &Image) -> Vec<(u64, &[u8])> {
    match image {
        Image::Elf(image) => image.readonly(ReadonlyPurpose::EvalNumeric),
        Image::Pe(image) => image.readonly(ReadonlyPurpose::EvalNumeric),
        Image::Real { bytes, .. } => bytes
            .get((gba_image::FOLDABLE_START - gba_image::ROM) as usize..)
            .filter(|data| !data.is_empty())
            .map_or_else(Vec::new, |data| vec![(gba_image::FOLDABLE_START, data)]),
        Image::N64 { .. } => Vec::new(),
    }
}

fn overlaps_unverified_loader_bytes(image: &Image, at: Address, len: usize) -> bool {
    match image {
        Image::Elf(image) => image.overlaps_unverified_bytes(at.pc, len),
        Image::Pe(image) => image.overlaps_import_slot(at.pc, len),
        Image::Real { .. } | Image::N64 { .. } => false,
    }
}

/// Do not ask the lifter to decode an unknown first byte, and do not accept a
/// decoded instruction that consumed any unverified loader byte.
pub(crate) fn guard_loader_bytes(
    image: &Image,
    at: Address,
    decode: impl FnOnce() -> Result<Option<Lifted>, String>,
    unverified: impl FnOnce(ir_core::provenance::Bundle, usize) -> Result<Option<Lifted>, String>,
) -> Result<Option<Lifted>, String> {
    guard_instruction(
        |len| overlaps_unverified_loader_bytes(image, at, len),
        decode,
        |unit| {
            if let Some(unit) = unit {
                let bundle =
                    unit.provenance.values().next().cloned().ok_or("relocated instruction has no provenance")?;
                return unverified(bundle, unit.len);
            }
            let span = match image {
                Image::Elf(image) => image.byte_span(at.pc),
                Image::Pe(image) => image.byte_span(at.pc),
                Image::Real { .. } | Image::N64 { .. } => None,
            }
            .ok_or("unverified instruction has no backing byte")?;
            let point = ir_core::provenance::SourceInst { address: at, bytes: span.bytes[..1].into() };
            unverified([point].into(), 1)
        },
    )
}

pub(crate) fn guard_instruction(
    overlaps: impl Fn(usize) -> bool,
    decode: impl FnOnce() -> Result<Option<Lifted>, String>,
    reject: impl FnOnce(Option<&Lifted>) -> Result<Option<Lifted>, String>,
) -> Result<Option<Lifted>, String> {
    if overlaps(1) {
        return reject(None);
    }
    let unit = decode()?;
    if let Some(unit) = &unit
        && overlaps(unit.len)
    {
        return reject(Some(unit));
    }
    Ok(unit)
}

pub(crate) fn unverified_instruction(bundle: ir_core::provenance::Bundle, len: usize) -> Lifted {
    use ir_core::ast::{Block, Function, Inst, Op, TrapReason};
    Lifted::new(
        Function {
            name: String::new(),
            params: Vec::new(),
            returns: Vec::new(),
            blocks: vec![Block {
                params: Vec::new(),
                insts: vec![Inst { results: Vec::new(), op: Op::Trap(TrapReason::Unimplemented), args: Vec::new() }],
                term: Term::TrapExit(TrapReason::Unimplemented),
            }],
        },
        BTreeMap::from([(IrSite::Inst(BlockId(0), 0), bundle.clone()), (IrSite::Term(BlockId(0)), bundle)]),
        len,
    )
}

pub(super) fn verified_instruction(image: &Image, at: Address, unit: &Lifted) -> bool {
    match image {
        Image::Elf(image) => image.immutable_bytes(at.pc, unit.len),
        Image::Pe(image) => image.immutable_bytes(at.pc, unit.len),
        Image::Real { .. } | Image::N64 { .. } => true,
    }
}
