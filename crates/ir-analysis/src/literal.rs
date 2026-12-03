//! Exact immutable read observations, conditional on the caller's byte image.
use crate::value::{AbsVal, ValueAnalysis};
use ir_core::{
    ast::{Access, Bits, BlockId, Function, Op},
    provenance::{Address, Provenance, Site},
};
use ir_passes::ReadOnlyImage;
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImmutableLiteral {
    /// Effective data address, independent of the instruction's code mode.
    pub address: u64,
    pub access: Access,
    /// Result of a successful read; the ordered read can still fault or be traced.
    pub value: Bits,
    /// Present only when this exact IR site has a single source instruction.
    pub pc: Option<Address>,
}

impl ImmutableLiteral {
    pub fn value_hex(&self) -> String {
        match self.value.as_biguint() {
            Some(bits) => format!("{bits:#x}"),
            None => format!("{:#x}", self.value.low_u64()),
        }
    }
}

pub(crate) fn exact_read(
    image: &ReadOnlyImage<'_>,
    address: AbsVal,
    access: Access,
) -> Option<(u64, Bits)> {
    let (lo, hi) = address.unsigned()?;
    if lo != hi {
        return None;
    }
    Some((lo, image.read(lo, access)?))
}

pub(crate) fn collect(
    f: &Function,
    ranges: &ValueAnalysis,
    image: Option<&ReadOnlyImage<'_>>,
    provenance: Option<&Provenance>,
) -> BTreeMap<Site, ImmutableLiteral> {
    let mut literals = BTreeMap::new();
    let Some(image) = image else { return literals };
    for &b in ranges.rpo() {
        let block = BlockId(b as u32);
        if !ranges.reachable(block) {
            continue;
        }
        for (index, inst) in f.blocks[b].insts.iter().enumerate() {
            let Op::ReadMem(access) = inst.op else { continue };
            let Some((address, value)) = ranges
                .operand(block, &inst.args[0])
                .and_then(|address| exact_read(image, address, access))
            else { continue };
            let site = Site::Inst(block, index);
            let pc = provenance.and_then(|p| match p.get(&site)?.as_ref() {
                [source] => Some(source.address),
                _ => None,
            });
            literals.insert(site, ImmutableLiteral { address, access, value, pc });
        }
    }
    literals
}
