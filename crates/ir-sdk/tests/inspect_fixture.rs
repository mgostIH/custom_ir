use std::collections::BTreeSet;

use arch_common::Abi;
use ir_analysis::{
    AccessKind, Analysis, Tag, analyze_with_readonly,
    discover::{DiagnosticKind, Discovery, Limits, discover},
    frame::{FrameContract, SlotKind, SlotLifetime},
    globals::aggregate,
};
use ir_core::{
    ast::{Operand, Term, Width},
    provenance::Address,
};

use ir_image::fixture::{self, EmbeddedFixture};

#[test]
fn arm() -> Result<(), String> {
    EmbeddedFixture::Arm.visit(|f| inspect("arm", f))
}

#[test]
fn thumb() -> Result<(), String> {
    EmbeddedFixture::Thumb.visit(|f| inspect("thumb", f))
}

#[test]
fn x86() -> Result<(), String> {
    EmbeddedFixture::X86.visit(|f| inspect("x86", f))
}

fn inspect(label: &str, fixture: fixture::Fixture<'_>) -> Result<(), String> {
    let abi = fixture.target.abi();
    let names = &fixture.names;
    let roots = fixture.roots.as_slice();
    let (identity, sp) = if label == "x86" {
        (("x86", "sysv"), "rsp")
    } else {
        (("gba", "aapcs"), "sp")
    };
    assert_eq!(fixture.target.identity(), identity);
    assert_eq!(fixture.target.bank().name(abi.stack_pointer), Some(sp));
    assert!(!fixture.digest.is_empty());
    assert!(!fixture.origin().is_empty());
    let readonly = fixture.readonly.as_slice();
    let decode = |address| fixture.decode(address, fixture.lifter);
    let symbol = |name| {
        names
            .iter()
            .find_map(|(&address, text)| (text == name).then_some(address))
            .unwrap_or_else(|| panic!("{label}: missing {name}"))
    };
    let root = symbol("inspect_fixture");
    let scan = symbol("scan_entries");
    let reuse = symbol("reuse_slot");
    let read = symbol("read_shared");
    let write = symbol("write_shared");
    let dispatch = symbol("dispatch");
    let shared = symbol("inspect_shared");
    let table = symbol("inspect_table");
    assert_eq!(roots, [root]);
    for (start, bytes) in readonly {
        for pc in *start..*start + bytes.len() as u64 {
            assert!(
                decode(Address { pc, ..root })?.is_none(),
                "{label}: decoded data at {pc:#x}"
            );
        }
        assert!(*start + bytes.len() as u64 <= shared.pc || *start >= shared.pc + 8);
    }
    assert!(decode(shared)?.is_none());
    let mut decoded = BTreeSet::new();
    let mut dynamic = BTreeSet::new();
    let result = discover(
        roots,
        abi,
        readonly,
        Limits::default(),
        |address| {
            let unit = decode(address)?;
            if let Some(unit) = &unit {
                decoded.insert(address);
                if unit.function.blocks.iter().any(|block| {
                    matches!(
                        block.term,
                        Term::IndirectJump {
                            target: Operand::Value(_),
                            ..
                        }
                    )
                }) {
                    dynamic.insert(address);
                }
            }
            Ok(unit)
        },
        None,
    )?;
    assert_eq!(
        result.bodies.keys().copied().collect::<BTreeSet<_>>(),
        BTreeSet::from([root, scan, reuse, read, write, dispatch]),
        "{label}: {:#?}",
        result.graph.diagnostics,
    );
    assert!(
        result.graph.diagnostics.iter().all(|d| !matches!(
            d.kind,
            DiagnosticKind::UnsupportedInstruction
                | DiagnosticKind::InvalidLift(_)
                | DiagnosticKind::DecodeFailed(_)
        )),
        "{label}: {:#?}",
        result.graph.diagnostics
    );

    let analysis = analyze_with_readonly(
        &result,
        abi,
        100_000,
        &result,
        FrameContract::default(),
        readonly,
    )?;
    for function in [scan, read] {
        assert!(
            result
                .graph
                .diagnostics
                .iter()
                .any(|d| d.function == function && d.kind == DiagnosticKind::MachineReturn),
            "{label}: {:?}",
            result.graph.diagnostics
        );
        assert!(!analysis.frames[&function].machine_returns.is_empty());
    }
    if label == "thumb" {
        // The compiled scanner pops the saved LR into r1, an AAPCS result register.
        let frame = &analysis.frames[&scan];
        assert!(
            frame
                .machine_returns
                .values()
                .any(|r| r.scratch == Some(abi.results[1]))
        );
        assert!(
            !analysis.signatures[&scan]
                .outputs
                .contains_key(&abi.results[1])
        );
    }
    if abi.pointer_width == Width::B32 {
        assert!(
            !analysis.immutable_literals.is_empty(),
            "{label}: expected literal pools"
        );
    }
    assert!(
        analysis
            .immutable_literals
            .values()
            .all(|literal| { literal.address < shared.pc || literal.address >= shared.pc + 8 }),
        "{label}: mutable shared RAM is not immutable"
    );
    for (offset, width) in [(0, Width::B32), (4, Width::B16)] {
        let access = analysis
            .strided
            .iter()
            .find_map(|(&(function, site), access)| {
                (function == scan
                    && access.stride == 8
                    && access.offset == offset
                    && access.field.width == width
                    && access.field.access == AccessKind::Load)
                    .then_some((site, access))
            })
            .unwrap_or_else(|| {
                panic!(
                    "{label}: missing {width} scan stride at +{offset}: {:?}",
                    analysis.strided
                )
            });
        assert!(result.bodies[&scan].provenance().contains_key(&access.0));
        if offset == 0 {
            assert!(
                analysis.types[access.1.payload.0]
                    .tags
                    .contains(&Tag::Signed)
            );
        }
    }
    assert_reuse(&analysis, abi, reuse, &result);

    let effects = ir_analysis::effects::summarize(&result, &analysis, abi)?;
    assert!(!effects[&read].unresolved_indirect);
    let globals = aggregate(&analysis, &result, &effects);
    let shared_cluster = globals
        .clusters
        .iter()
        .find(|cluster| cluster.direct.contains_key(&(shared.pc, Width::B32)))
        .expect("shared word cluster");
    let owns = |address, width, store, function| {
        let field = &shared_cluster.direct[&(address, width)];
        let accesses = if store { &field.writes } else { &field.reads };
        accesses.keys().any(|&(owner, _)| owner == function)
    };
    assert!(owns(shared.pc, Width::B32, false, read));
    assert!(owns(shared.pc, Width::B16, false, write));
    assert!(owns(shared.pc, Width::B16, true, write));
    assert!(owns(shared.pc + 4, Width::B32, false, read));
    assert!(owns(shared.pc + 4, Width::B32, true, write));

    let cell_size = usize::from(abi.pointer_width.bits() / 8);
    let cases: BTreeSet<_> = readonly
        .iter()
        .find(|(pc, _)| *pc == table.pc)
        .expect("switch table in immutable data")
        .1
        .chunks_exact(cell_size)
        .map(|cell| {
            let mut word = [0; 8];
            word[..cell_size].copy_from_slice(cell);
            Address {
                pc: u64::from_le_bytes(word),
                ..dispatch
            }
        })
        .collect();
    assert_eq!(cases.len(), 6);
    assert_switch(label, dispatch, &cases, &decoded, &dynamic, &result);
    assert!(
        analysis.strided.iter().any(|(&(function, _), access)| {
            function == dispatch
                && access.constant_base == Some(table.pc)
                && access.stride == cell_size as i64
                && access.field.width == abi.pointer_width
                && access.count_bound == Some((0, 5))
        }),
        "{label}: missing bounded control table access: {:?}",
        analysis.strided
    );
    Ok(())
}

fn assert_reuse(analysis: &Analysis, abi: &Abi<'_>, reuse: Address, result: &Discovery) {
    let width = abi.pointer_width;
    let frame = &analysis.frames[&reuse];
    let offset = -i64::from(width.bits() / 8);
    let slot = &frame.slots[&(offset, width)];
    assert_eq!(slot.kind, SlotKind::Local);
    assert_eq!(slot.lifetime, SlotLifetime::NonEscaping);
    assert_eq!(slot.reads.len(), 2);
    assert_eq!(slot.writes.len(), 2);
    let mut webs: Vec<_> = frame
        .scoped
        .iter()
        .filter(|web| (web.offset, web.width) == (offset, width))
        .collect();
    assert_eq!(webs.len(), 2, "{frame:?}");
    let machine_pc = |site| {
        result.bodies[&reuse].provenance()[&site]
            .last()
            .expect("reuse origin")
            .address
            .pc
    };
    for web in &webs {
        assert_eq!(web.reads.len(), 1);
        assert_eq!(web.writes.len(), 1);
        assert!(machine_pc(web.writes[0]) < machine_pc(web.reads[0]));
    }
    webs.sort_unstable_by_key(|web| machine_pc(web.writes[0]));
    let [first, second] = webs.as_slice() else {
        unreachable!()
    };
    assert!(machine_pc(first.reads[0]) < machine_pc(second.writes[0]));
    let nodes = [first, second].map(|web| analysis.scoped_nodes[&(reuse, web.web_id)]);
    assert_ne!(nodes[0], nodes[1]);
    let [pointer, signed] = nodes.map(|node| &analysis.types[node.0].tags);
    assert!(
        pointer.contains(&Tag::Pointer) && !pointer.contains(&Tag::Signed),
        "{pointer:?}"
    );
    assert!(
        signed.contains(&Tag::Signed) && !signed.contains(&Tag::Pointer),
        "{signed:?}"
    );
}

fn assert_switch(
    label: &str,
    dispatch: Address,
    cases: &BTreeSet<Address>,
    decoded: &BTreeSet<Address>,
    dynamic: &BTreeSet<Address>,
    result: &Discovery,
) {
    let missing: Vec<_> = cases.difference(decoded).collect();
    assert!(
        missing.is_empty(),
        "{label}: missing cases {missing:?}; {:#?}",
        result.graph.diagnostics
    );
    let jump = *dynamic
        .range(dispatch..*cases.first().expect("case zero"))
        .next()
        .expect("bounded control switch machine transfer");
    assert!(
        result
            .graph
            .diagnostics
            .iter()
            .all(|item| item.source != jump),
        "{label}: unresolved table transfer at {jump:?}: {:#?}",
        result.graph.diagnostics
    );
    assert!(
        result.bodies[&dispatch]
            .provenance()
            .values()
            .any(|bundle| { bundle.iter().any(|source| source.address == jump) }),
        "{label}: table transfer lost machine provenance"
    );
}
