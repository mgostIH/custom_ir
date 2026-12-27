//! The nested call writes its own return slot and leaves the callee's RAX live.
use ir_core::ast::{RegId, Width};
use ir_sat::spec::{Base, Byte, ByteSpan, Contract, Region, RegionKind, WordInit};

pub fn caller(mut leaf: Contract) -> Contract {
    leaf.registers.insert(RegId(0), WordInit::Full(Width::B64));
    leaf.regions.push(Region {
        span: ByteSpan {
            base: Base::EntrySp,
            displacement: -16,
            len: 16u64.try_into().expect("nonempty call frame"),
        },
        kind: RegionKind::Ram,
        bytes: vec![Byte::ANY; 16],
    });
    leaf
}
