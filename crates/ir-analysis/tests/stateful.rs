use arch_gba::{AAPCS, ARM};
use ir_analysis::{
    AccessKind, Field, Tag,
    effects::{MemoryRegion, RegionBase, Stride, summarize},
    frame::FrameContract,
    l3::{StatefulDisposition, analyze},
    project::{
        BoundSummaries, ByteRange, Project, RegisterBinding, RelativeRange, SummaryBus,
        SummaryContract, SummaryFootprint, SummaryStack, ValueConstraint, ValuePrecondition,
        Verification, VerifiedSummary,
    },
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
const SPEC: &str = "fn @lookup(%base: bv32, %index: bv32) -> (bv32) {
entry:
    %address: bv32 = add %base, 4:bv32
    %relative: bv32 = read_mem[bv32, le, align=4] %address
    %global: bv32 = read_mem[bv32, le, align=4] 33555200:bv32
    %total: bv32 = add %relative, %global
    %selected: bv32 = add %total, %index
    ret %selected
}";

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn fixture() -> Result<BoundSummaries, String> { fixture_on(SummaryBus::Gba) }

fn fixture_on(bus: SummaryBus) -> Result<BoundSummaries, String> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let scratch = loop {
        let path = std::env::temp_dir().join(format!("ir-stateful-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        match fs::create_dir(&path) {
            Ok(()) => break Scratch(path),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e.to_string()),
        }
    };
    // Synthetic identity and evidence exercise matching and L2 transfer, not a
    // claim that these fixture machine bytes implement the specification.
    let image = [0x1e, 0xff, 0x2f, 0xe1];
    let receipt = VerifiedSummary::seal(
        TARGET.into(), &image, &image, "specs/lookup.ir".into(), SPEC,
        SummaryContract {
            domain: "the receipt's bus; r1 in 2..=4; private four-byte stack window".into(),
            test_domain: "synthetic stateful effect transfer fixture".into(),
            parameters: vec![RegisterBinding { register: 0, width: 32 }, RegisterBinding { register: 1, width: 32 }],
            results: vec![RegisterBinding { register: 0, width: 32 }],
            preserved: vec![AAPCS.stack_pointer.0],
            clobbers: vec![3],
            preconditions: vec![ValuePrecondition { register: 1, width: 32, constraint: ValueConstraint::UnsignedRange { min: 2, max: 4 } }],
            stack: SummaryStack::AbiPrivate { below_sp: 4 },
            bus,
        },
        Verification::CraneliftDifferential { cases: 1, seed: 0 },
        SummaryFootprint {
            register_reads: vec![0, 1],
            register_writes: vec![0, 3],
            memory_reads: vec![ByteRange { start: GLOBAL, end: GLOBAL + 4 }],
            relative_reads: vec![RelativeRange { register: 0, start: 4, end: 8 }],
            ..SummaryFootprint::default()
        },
        &AAPCS,
    )?;
    let manifest = serde_json::json!({"version": 1, "sha1": receipt.image_sha1, "isa": "gba", "abi": "aapcs"});
    let encoded = serde_json::to_string(&receipt).map_err(|e| e.to_string())?;
    let write = |name, bytes: &str| fs::write(scratch.0.join(name), bytes).map_err(|e| e.to_string());
    fs::create_dir_all(scratch.0.join("facts/specs")).map_err(|e| e.to_string())?;
    write("manifest.json", &manifest.to_string())?;
    write("facts/summaries.jsonl", &encoded)?;
    write("facts/specs/lookup.ir", SPEC)?;
    Project::load(&scratch.0)?.bind_summaries(&image, "gba", "aapcs", &AAPCS, |address, len| {
        assert_eq!((address, len), (TARGET, 4));
        Ok(&image)
    })
}

fn region(base: RegionBase, offset: i64, envelope: bool) -> MemoryRegion {
    MemoryRegion {
        base, offset, arithmetic: AddressArithmetic::Native, address_width: Width::B32,
        width: Width::B8, stride: envelope.then_some(Stride { step: 1, index_bounds: Some((0, 3)) }),
    }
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
fn admitted_footprint_and_signature_flow_through_resident_callers() -> Result<(), String> {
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
    let fs = BTreeMap::from([(CALLER, caller.clone()), (PARENT, parent)]);
    let analysis = analyze(&fs, &AAPCS, 100_000, &BTreeMap::new(), FrameContract::AbiPrivateLocals, None, &fixture()?)?;
    assert_eq!(fs[&CALLER], caller);
    assert!(matches!(fs[&CALLER].blocks[0].term, Term::Call { .. }));
    assert!(!analysis.signatures.contains_key(&TARGET));
    let key = (CALLER, BlockId(0));
    let call = &analysis.calls[&key];
    let mut considered = analysis.stateful_calls();
    let (site, stateful) = considered.next().expect("external call considered");
    assert!(considered.next().is_none());
    assert_eq!(*site, key);
    assert_eq!(stateful.callee, TARGET);
    assert_eq!(stateful.disposition, StatefulDisposition::Applied);
    assert_eq!(stateful.contract().preconditions[0].register, 1);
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
        assert_eq!(effect.stateful_callees, BTreeSet::from([TARGET]));
        assert_eq!(effect.register_inputs, BTreeSet::from([RegId(register)]));
        assert!(effect.register_outputs.contains(&RegId(0)));
        assert!(effect.register_outputs.contains(&RegId(3)));
        assert_eq!(effect.memory_reads, BTreeSet::from([
            region(RegionBase::Register(RegId(register)), offset, true),
            region(RegionBase::Global(GLOBAL), 0, true),
            region(RegionBase::Global(LOCAL), 0, false),
        ]));
        assert!(effect.memory_writes.is_empty());
        assert!(effect.immutable_reads.is_empty());
    }
    Ok(())
}

#[test]
fn unproved_guard_and_strict_frame_keep_baseline_effects() -> Result<(), String> {
    let out_of_range = at(0x0800_4000);
    let unconstrained = at(0x0800_5000);
    let missing = at(0x0800_6000);
    let fs = BTreeMap::from([
        (out_of_range, parse(&CALL.replace("3:bv32", "9:bv32"))?),
        (unconstrained, parse(&CALL.replace("write_reg[1, bv32] 3:bv32", "write_reg[1, bv32] %base"))?),
        (missing, parse(&CALL.replace("134221824", "134221828"))?),
        (CALLER, parse(&CALL.replace("done:\n    ret", "done:\n    write_reg[1, bv32] 9:bv32\n    call 0:bv32, 134221824:bv32, exit\nexit:\n    ret"))?),
    ]);
    let bound = fixture()?;
    let analysis = analyze(&fs, &AAPCS, 100_000, &BTreeMap::new(), FrameContract::AbiPrivateLocals, None, &bound)?;
    assert_eq!(analysis.stateful_calls().count(), 4);
    let effects = summarize(&fs, &analysis, &AAPCS)?;
    for a in [out_of_range, unconstrained, missing] {
        let call = &analysis.calls[&(a, BlockId(0))];
        if a == missing {
            assert!(call.stateful.is_none());
        } else {
            assert!(matches!(call.stateful.as_ref().map(|record| &record.disposition), Some(StatefulDisposition::Retained { reason }) if reason.contains("r1")));
        }
        assert!(matches!(fs[&a].blocks[0].term, Term::Call { .. }));
        assert_eq!(call.signature.inputs.len(), AAPCS.args.len());
        let effect = &effects[&a];
        assert!(effect.unknown_call && effect.unknown_memory_read && effect.unknown_memory_write);
        assert!(effect.stateful_callees.is_empty());
        assert_eq!(effect.memory_reads, BTreeSet::from([region(RegionBase::Global(LOCAL), 0, false)]));
    }
    let first = &analysis.calls[&(CALLER, BlockId(0))].stateful.as_ref().expect("typed stateful call");
    let second = &analysis.calls[&(CALLER, BlockId(1))].stateful.as_ref().expect("typed stateful call");
    assert_eq!(first.disposition, StatefulDisposition::Applied);
    assert!(matches!(second.disposition, StatefulDisposition::Retained { .. }));
    let mixed = &effects[&CALLER];
    assert_eq!(mixed.stateful_callees, BTreeSet::from([TARGET]));
    assert!(mixed.unknown_call && mixed.unknown_memory_read && mixed.unknown_memory_write);
    assert!(mixed.memory_reads.contains(&region(RegionBase::Global(GLOBAL), 0, true)));
    let fs = BTreeMap::from([(CALLER, parse(CALL)?)]);
    let strict = analyze(&fs, &AAPCS, 100_000, &BTreeMap::new(), FrameContract::StrictFlatMemory, None, &bound)?;
    assert!(matches!(strict.stateful_calls().next().map(|(_, record)| &record.disposition), Some(StatefulDisposition::Retained { reason }) if reason.contains("stack")));
    assert!(summarize(&fs, &strict, &AAPCS)?[&CALLER].unknown_call);
    Ok(())
}

/// The receipt binds to the GBA image, but its proof read flat memory: on
/// the bus its addresses may be device registers or mirrors, so the call
/// keeps the baseline unknown effects even with its guard proved.
#[test]
fn a_receipt_proved_on_another_bus_keeps_baseline_effects() -> Result<(), String> {
    let fs = BTreeMap::from([(CALLER, parse(CALL)?)]);
    let bound = fixture_on(SummaryBus::OrdinaryMemory)?;
    let analysis = analyze(&fs, &AAPCS, 100_000, &BTreeMap::new(), FrameContract::AbiPrivateLocals, None, &bound)?;
    let (_, call) = analysis.stateful_calls().next().expect("external call considered");
    assert!(matches!(&call.disposition, StatefulDisposition::Retained { reason } if reason.contains("bus")), "{:?}", call.disposition);
    let effect = &summarize(&fs, &analysis, &AAPCS)?[&CALLER];
    assert!(effect.unknown_call && effect.unknown_memory_read && effect.unknown_memory_write);
    assert!(effect.stateful_callees.is_empty());
    assert!(!effect.memory_reads.contains(&region(RegionBase::Global(GLOBAL), 0, true)));
    Ok(())
}

#[test]
fn resident_body_takes_precedence_over_a_matching_external_receipt() -> Result<(), String> {
    let resident = parse("fn @resident() -> () {
    entry:
        %read: bv8 = read_mem[bv8, le, align=1] 33555200:bv32
        ret
    }")?;
    let fs = BTreeMap::from([(CALLER, parse(CALL)?), (TARGET, resident)]);
    let analysis = analyze(&fs, &AAPCS, 100_000, &BTreeMap::new(), FrameContract::AbiPrivateLocals, None, &fixture()?)?;
    assert_eq!(analysis.stateful_calls().count(), 0);
    assert!(analysis.calls[&(CALLER, BlockId(0))].signature.inputs.is_empty());
    let effects = summarize(&fs, &analysis, &AAPCS)?;
    assert_eq!(effects[&CALLER].memory_reads, BTreeSet::from([
        region(RegionBase::Global(LOCAL), 0, false),
        region(RegionBase::Global(GLOBAL), 0, false),
    ]));
    assert!(effects[&CALLER].stateful_callees.is_empty());
    assert!(!effects[&CALLER].unknown_call);
    Ok(())
}
