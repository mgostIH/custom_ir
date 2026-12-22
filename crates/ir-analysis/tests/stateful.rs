use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_analysis::{
    AccessKind, Field, Tag,
    analyze, analyze_with_options, effects::{MemoryRegion, RegionBase, summarize},
    frame::FrameContract, project::Project,
    stride::AddressArithmetic,
};
use ir_core::{ast::{BlockId, RegId, Term, Width}, provenance::Address, text::parse};
use std::{
    collections::{BTreeMap, BTreeSet}, fs, path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};

const fn at(pc: u64) -> Address { Address { context: ARM, pc } }
const TARGET: Address = at(0x0800_1000);
const CALLER: Address = at(0x0800_2000);
const PARENT: Address = at(0x0800_3000);
const GLOBAL: u64 = 0x0200_0300;
const LOCAL: u64 = 0x0200_0200;
const SPEC: &str = "fn @lookup() -> () {
entry:
    %base: bv32 = read_reg[0, bv32]
    %index: bv32 = read_reg[1, bv32]
    %address: bv32 = add %base, 4:bv32
    %relative: bv32 = read_mem[bv32, le, align=4] %address
    %global: bv32 = read_mem[bv32, le, align=4] 33555200:bv32
    %total: bv32 = add %relative, %global
    %selected: bv32 = add %total, %index
    write_reg[0, bv32] %selected
    ret
}";

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn untrusted_project() -> Result<(Scratch, Project), String> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let scratch = loop {
        let path = std::env::temp_dir().join(format!("ir-stateful-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        match fs::create_dir(&path) {
            Ok(()) => break Scratch(path),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e.to_string()),
        }
    };
    let manifest = serde_json::json!({"version":1,"sha1":"0".repeat(40),"isa":"gba","abi":"aapcs",
        "receipt_package":{"format":"custom-ir-receipts-v5","path":"proof"}});
    let package = serde_json::json!({"format":"custom-ir-receipts-v5","encoding":1,"roots":[vec![0;32]],"nodes":[]});
    fs::create_dir(scratch.0.join("proof")).map_err(|e| e.to_string())?;
    for (path, data) in [("manifest.json",manifest), ("proof/manifest.json",package)] {
        fs::write(scratch.0.join(path), data.to_string()).map_err(|e| e.to_string())?;
    }
    let project = Project::load(&scratch.0)?;
    Ok((scratch, project))
}

fn region(base: RegionBase, offset: i64, width: Width) -> MemoryRegion {
    MemoryRegion { base, offset, arithmetic: AddressArithmetic::Native, address_width: Width::B32, width, stride: None }
}

const CALL: &str = "fn @caller() -> () {
entry:
    %base: bv32 = read_reg[2, bv32]
    %arg: bv32 = add %base, 8:bv32
    %local: bv8 = read_mem[bv8, le, align=1] 33554944:bv32
    write_reg[0, bv32] %arg
    write_reg[1, bv32] 3:bv32
    call 0:bv32, 134221824:bv32, done
done:
    ret
}";

#[test]
fn resident_footprint_and_signature_flow_through_resident_callers() -> Result<(), String> {
    let parent = parse("fn @parent() -> () {
    entry:
        %base: bv32 = read_reg[3, bv32]
        %arg: bv32 = add %base, 32:bv32
        write_reg[2, bv32] %arg
        call 0:bv32, 134225920:bv32, done
    done:
        ret
    }")?;
    let caller = parse(CALL)?;
    let fs = BTreeMap::from([(CALLER, caller.clone()), (PARENT, parent), (TARGET, parse(SPEC)?)]);
    let analysis = analyze(&fs, &AAPCS)?;
    assert_eq!(fs[&CALLER], caller);
    assert!(matches!(fs[&CALLER].blocks[0].term, Term::Call { .. }));
    let call = &analysis.calls[&(CALLER, BlockId(0))];
    assert_eq!(call.signature.inputs.keys().copied().collect::<Vec<_>>(), [RegId(0), RegId(1)]);
    assert_eq!(call.signature.outputs.keys().copied().collect::<Vec<_>>(), [RegId(0)]);
    assert_eq!(analysis.widths[&call.signature.outputs[&RegId(0)]], Width::B32);
    let input = &analysis.types[call.signature.inputs[&RegId(0)].0];
    assert!(input.tags.contains(&Tag::Pointer));
    assert!(input.field(&Field { offset: 4, width: Width::B32, access: AccessKind::Load, big_endian: false }).is_some());
    let effects = summarize(&fs, &analysis, &AAPCS)?;
    for (caller, register, offset) in [(CALLER, 2, 12), (PARENT, 3, 44)] {
        let effect = &effects[&caller];
        assert!(!effect.unknown_call && !effect.unknown_memory_read && !effect.unknown_memory_write);
        assert_eq!(effect.register_inputs, BTreeSet::from([RegId(register)]));
        assert!(effect.register_outputs.contains(&RegId(0)));
        assert_eq!(effect.memory_reads, BTreeSet::from([
            region(RegionBase::Register(RegId(register)), offset, Width::B32),
            region(RegionBase::Global(GLOBAL), 0, Width::B32),
            region(RegionBase::Global(LOCAL), 0, Width::B8),
        ]));
        assert!(effect.memory_writes.is_empty());
        assert!(effect.immutable_reads.is_empty());
    }
    Ok(())
}

#[test]
fn a_v3_reference_alone_cannot_narrow_external_effects() -> Result<(), String> {
    let (_scratch, project) = untrusted_project()?;
    assert!(project.receipt_package.is_some());
    for frame in [FrameContract::AbiPrivateLocals, FrameContract::StrictFlatMemory] {
        for input in ["3:bv32", "9:bv32", "%base"] {
            let fs = BTreeMap::from([(CALLER, parse(&CALL.replace("3:bv32", input))?)]);
            let analysis = analyze_with_options(&fs, &AAPCS, 100_000, &BTreeMap::new(), frame)?;
            assert_eq!(analysis.calls[&(CALLER, BlockId(0))].signature.inputs.len(), AAPCS.args.len());
            let effects = summarize(&fs, &analysis, &AAPCS)?;
            let effect = &effects[&CALLER];
            assert!(effect.unknown_call && effect.unknown_memory_read && effect.unknown_memory_write);
            assert_eq!(effect.memory_reads, BTreeSet::from([region(RegionBase::Global(LOCAL), 0, Width::B8)]));
        }
    }
    Ok(())
}

#[test]
fn resident_body_supplies_its_actual_read_width() -> Result<(), String> {
    let resident = parse("fn @resident() -> () {
    entry:
        %read: bv8 = read_mem[bv8, le, align=1] 33555200:bv32
        ret
    }")?;
    let fs = BTreeMap::from([(CALLER, parse(CALL)?), (TARGET, resident)]);
    let analysis = analyze(&fs, &AAPCS)?;
    assert!(analysis.calls[&(CALLER, BlockId(0))].signature.inputs.is_empty());
    let effects = summarize(&fs, &analysis, &AAPCS)?;
    assert_eq!(effects[&CALLER].memory_reads, BTreeSet::from([
        region(RegionBase::Global(LOCAL), 0, Width::B8),
        region(RegionBase::Global(GLOBAL), 0, Width::B8),
    ]));
    assert!(!effects[&CALLER].unknown_call);
    Ok(())
}
