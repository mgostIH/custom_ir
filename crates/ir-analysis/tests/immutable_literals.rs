use arch_gba::{AAPCS, ARM};
use ir_analysis::{
    analyze, analyze_with_readonly,
    effects::{self, RegionBase},
    frame::FrameContract,
    globals::{self, CellKey},
    layout::Layout,
};
use ir_core::{
    ast::{Access, BlockId, Endian, Op, Width},
    provenance::{Address, Provenance, Site, SourceInst},
    text::parse,
};
use std::collections::{BTreeMap, BTreeSet};

fn at(pc: u64) -> Address {
    Address { context: ARM, pc }
}

fn inst(index: usize) -> Site {
    Site::Inst(BlockId(0), index)
}

#[test]
fn folded_reads_distinguish_pc_relative_pool_loads_from_external_data() -> Result<(), String> {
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
    let a = analyze_with_readonly(
        &fns, &AAPCS, 100_000, &provenance, FrameContract::default(), &readonly,
    )?;
    assert_eq!(a.immutable_literals.len(), 2);
    let literal = &a.immutable_literals[&(entry, inst(0))];
    assert_eq!(literal.address, 0x1010);
    assert_eq!(literal.access, Access { width: Width::B32, endian: Endian::Little, align: 4 });
    assert_eq!(literal.value.low_u64(), 0x3000);
    assert_eq!(literal.pc, Some(at(0x1004)));
    assert!(literal.local_pool);
    let literal = &a.immutable_literals[&(entry, inst(1))];
    assert_eq!(literal.access.endian, Endian::Big);
    assert_eq!(literal.value.low_u64(), 0x1234_5678);
    assert_eq!(literal.pc, None, "no arbitrary PC for a composite bundle");
    assert!(!literal.local_pool);
    assert_eq!(fns[&entry].blocks[0].insts.len(), 5);
    for (index, read) in fns[&entry].blocks[0].insts[..4].iter().enumerate() {
        assert!(matches!(read.op, Op::ReadMem(_)), "read {index} remains ordered");
        assert!(a.values.contains_key(&(entry, read.results[0].id)), "retain exact SSA IDs");
    }
    for site in [inst(0), inst(1)] {
        assert!(!a.constant_accesses.contains_key(&(entry, site)));
        assert!(!a.strided.contains_key(&(entry, site)));
    }
    assert!(a.constraints.field_origins.values().all(|origins| {
        origins.iter().all(|o| o.site != inst(0) && o.site != inst(1))
    }));
    let ef = effects::summarize(&fns, &a, &AAPCS)?;
    assert_eq!(ef[&entry].immutable_reads, BTreeSet::from([(entry, inst(0)), (entry, inst(1))]));
    assert_eq!(ef[&entry].memory_reads.len(), 1);
    assert_eq!(ef[&entry].memory_reads.first().expect("RAM read").base, RegionBase::Global(0x3000));
    assert_eq!(ef[&entry].memory_writes.first().expect("RAM write").base, RegionBase::Global(0x3000));
    let globals = globals::aggregate(&a, &fns, &ef);
    let cell = CellKey { address: 0x3000, width: Width::B32 };
    assert_eq!(globals.pointer_cells.keys().copied().collect::<Vec<_>>(), [cell]);
    assert_eq!(globals.pointer_cells[&cell].fields.len(), 1);
    let addresses: Vec<_> = globals.clusters.iter().flat_map(|c| c.direct.keys().map(|&(addr, _)| addr)).collect();
    assert!(!addresses.contains(&0x1010), "PC-relative pool is not a global read");
    assert!(addresses.contains(&0x2004), "external ROM word remains a data read");
    assert_eq!(addresses.iter().filter(|&&a| a == 0x3000).count(), 2);

    use ir_analysis::{discover::{Discovery, Limits}, index::Index, whole};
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

#[test]
fn partial_adjacent_and_unaligned_loads_are_not_literals() -> Result<(), String> {
    let entry = at(0x1000);
    let f = parse("fn @coverage() -> () {
        entry:
            %good: bv32 = read_mem[bv32, le, align=4] 8192:bv32
            %unaligned: bv32 = read_mem[bv32, le, align=1] 8193:bv32
            %misaligned_ir: bv32 = read_mem[bv32, le, align=16] 8200:bv32
            %across_adjacent: bv32 = read_mem[bv32, le, align=4] 8208:bv32
            %partial: bv32 = read_mem[bv32, le, align=4] 8216:bv32
            %undeclared: bv32 = read_mem[bv32, le, align=4] 8224:bv32
            ret
    }")?;
    let fns = BTreeMap::from([(entry, f)]);
    let bytes = [7; 12];
    let readonly: [(u64, &[u8]); 4] = [
        (0x2012, &[1, 2]), (0x2000, &bytes), (0x2010, &[3, 4]), (0x2018, &[5, 6]),
    ];
    let run = |readonly: &[(u64, &[u8])]| {
        analyze_with_readonly(&fns, &AAPCS, 100_000, &BTreeMap::new(), FrameContract::default(), readonly)
    };
    let a = run(&readonly)?;
    assert_eq!(a.immutable_literals.keys().copied().collect::<Vec<_>>(), [(entry, inst(0))]);
    assert_eq!(a.immutable_literals[&(entry, inst(0))].pc, None);
    assert_eq!(a.constant_accesses.len(), 5);
    let ef = effects::summarize(&fns, &a, &AAPCS)?;
    assert_eq!(ef[&entry].memory_reads.len(), 5);
    assert!(!ef[&entry].unknown_memory_read);
    let plain = analyze(&fns, &AAPCS)?;
    assert!(plain.immutable_literals.is_empty());
    assert_eq!(plain.constant_accesses.len(), 6);
    let overlap = run(&[(0x2000, &bytes), (0x2008, &bytes)]).err().expect("reject overlapping declaration");
    assert!(overlap.contains("overlapping read-only range"));
    let wrap = run(&[(u64::MAX, &bytes)]).err().expect("reject address wrapping declaration");
    assert!(wrap.contains("crosses the address space"));
    Ok(())
}

#[test]
fn guarded_and_callee_reads_have_only_exact_originating_sites() -> Result<(), String> {
    let parent = at(0x1000);
    let caller = at(0x1100);
    let leaf = at(0x1200);
    let functions = BTreeMap::from([
        (parent, parse("fn @parent() -> () {
            entry:
                call 0:bv32, 4352:bv32, done
            done:
                ret
        }")?),
        (caller, parse("fn @caller() -> () {
            entry:
                call 0:bv32, 4608:bv32, done
            done:
                ret
        }")?),
        (leaf, parse("fn @leaf(%addr: bv32) -> () {
            entry:
                %matches: bv1 = eq %addr, 8192:bv32
                br_if %matches, read, done
            read:
                %value: bv32 = read_mem[bv32, le, align=4] %addr
                call 0:bv32, 4352:bv32, done
            done:
                ret
        }")?),
    ]);
    let a = analyze_with_readonly(&functions, &AAPCS, 100_000, &BTreeMap::new(), FrameContract::default(), &[(8192, &[1, 2, 3, 4])])?;
    let site = (leaf, Site::Inst(BlockId(1), 0));
    assert_eq!(a.immutable_literals.keys().copied().collect::<Vec<_>>(), [site]);
    assert!(a.constant_accesses.is_empty());
    assert!(a.constraints.fields.is_empty());
    assert!(Layout::build(&a)?.shapes().is_empty());
    let ef = effects::summarize(&functions, &a, &AAPCS)?;
    for summary in ef.values() {
        assert_eq!(summary.immutable_reads, BTreeSet::from([site]));
        assert!(summary.memory_reads.is_empty());
        assert!(!summary.unknown_memory_read);
    }
    let globals = globals::aggregate(&a, &functions, &ef);
    let direct = &globals.clusters[0].direct[&(8192, Width::B32)];
    assert_eq!(direct.reads.keys().copied().collect::<Vec<_>>(), [site], "only the leaf executes the ROM read");
    Ok(())
}
