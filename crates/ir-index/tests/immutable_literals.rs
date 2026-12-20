//! Folded literal-pool reads stay out of the whole-program index's global accesses.
use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::discover::{Discovery, Limits};
use ir_core::{
    ast::BlockId,
    provenance::{Address, Provenance, Site, SourceInst},
    text::parse,
};
use ir_index::{Index, whole};
use std::collections::BTreeMap;

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn inst(index: usize) -> Site {
    Site::Inst(BlockId(0), index)
}

#[test]
fn indexed_who_touches_excludes_pc_relative_pool_loads() -> Result<(), String> {
    let entry = at(0x1000);
    let f = parse("fn @memory() -> () {
        entry:
            %romptr: bv32 = read_mem[bv32, le, align=4] 4112:bv32
            %big: bv32 = read_mem[bv32, be, align=4] 8196:bv32
            %ram: bv32 = read_mem[bv32, le, align=4] %romptr
            %field: bv16 = read_mem[bv16, le, align=2] %ram
            write_mem[bv16, le, align=2] %romptr, %field
            ret
    }")?;
    let fns = BTreeMap::from([(entry, f)]);
    let bytes = [0x00, 0x30, 0x00, 0x00, 0x12, 0x34, 0x56, 0x78];
    let readonly: [(u64, &[u8]); 2] = [(0x1010, &bytes[..4]), (0x2004, &bytes[4..])];
    let source = |pc| SourceInst { address: at(pc), bytes: [0; 4].into() };
    let provenance = BTreeMap::from([(entry, Provenance::from([
        (inst(0), [SourceInst { address: at(0x1004), bytes: 0xe59f_0004_u32.to_le_bytes().into() }].into()),
        (inst(1), [source(0x1014), source(0x1018)].into()),
    ]))]);
    let (functions, profile) = whole::build(&BTreeMap::from([(entry, "consumer".into())]), &AAPCS,
        &readonly, Limits::default(), |_| {
            let mut d = Discovery::default();
            d.functions.clone_from(&fns);
            d.provenance.clone_from(&provenance);
            Ok(d)
        })?;
    assert_eq!(profile.failed_functions, 0);
    let index = Index { functions, ..Index::default() };
    for (selector, found) in [("0x1010", false), ("0x2004", true)] {
        let mut output = Vec::new();
        index.query("--who-touches", Some(selector), &mut output)?;
        assert_eq!(String::from_utf8_lossy(&output).contains("observed direct access"), found);
    }
    Ok(())
}
