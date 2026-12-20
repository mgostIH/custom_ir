//! Loader byte admission shared by evaluation, inspection and checking.
use ir_image::ImageBytes;
use std::collections::BTreeMap;

use crate::image_bytes::Image;
use arch_common::Lifted;
use ir_core::{
    ast::{BlockId, Term},
    provenance::{Address, Site as IrSite},
};

pub(crate) fn cartridge_elf(image: &Image) -> Result<Option<gba_image::Elf<'_>>, String> {
    match image.bytes() {
        ImageBytes::Gba { symbols: Some(elf), .. } => gba_image::parse_elf(elf).map(Some),
        ImageBytes::Pe(_) | ImageBytes::Elf(_) | ImageBytes::Gba { symbols: None, .. } | ImageBytes::N64(_) => Ok(None),
    }
}

pub(crate) fn concrete_readonly(image: &Image) -> Vec<(u64, &[u8])> {
    image.numeric().into_spans()
}

/// Do not ask the lifter to decode an unknown first byte, and do not accept a
/// decoded instruction that consumed any unverified loader byte.
pub(crate) fn guard_loader_bytes(
    image: &Image,
    at: Address,
    decode: impl FnOnce() -> Result<Option<Lifted>, String>,
    unverified: impl FnOnce(ir_core::provenance::Bundle, usize) -> Result<Option<Lifted>, String>,
) -> Result<Option<Lifted>, String> {
    ir_image::guard_instruction(
        |len| image.overlaps_unverified_bytes(at.pc, len),
        decode,
        |unit| {
            if let Some(unit) = unit {
                let bundle =
                    unit.provenance.values().next().cloned().ok_or("relocated instruction has no provenance")?;
                return unverified(bundle, unit.len);
            }
            let (_, span) = image.locate(at.pc).ok_or("unverified instruction has no backing byte")?;
            let point = ir_core::provenance::SourceInst { address: at, bytes: span.bytes[..1].into() };
            unverified([point].into(), 1)
        },
    )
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
    match image.bytes() {
        ImageBytes::Elf(image) => image.immutable_bytes(at.pc, unit.len),
        ImageBytes::Pe(image) => image.immutable_bytes(at.pc, unit.len),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => true,
    }
}
