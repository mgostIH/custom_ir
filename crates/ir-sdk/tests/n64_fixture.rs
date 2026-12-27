use ir_sdk::index::n64::{dossier, fixture};

use std::collections::BTreeSet;

use arch_common::abi::O32;
use arch_common::registers::mips::MIPS_FR1;
use fixture::{CODE, ENTRY, HELPER, RAM, STOP, TABLE, decode, image};
use ir_analysis::{
    AccessKind, Analysis, Field, Tag, analyze_with_readonly,
    discover::{DiagnosticKind, Discovery, Limits, discover},
    effects::{MemoryRegion, RegionBase, Stride, summarize},
    frame::{FrameContract, SlotKind, SlotLifetime},
    globals::{StrideKey, aggregate},
    layout::Layout,
    slice::{MemoryPolicy, Seed, SliceGraph},
    stride::AddressArithmetic,
};
use ir_core::{
    ast::{Access, Endian, Op, RegId, Term, Width},
    provenance::{Address, Provenance, Site},
    verify::verify,
};
use ir_passes::ReadOnlyImage;
use ir_report::dossier::ImageMapping;
use serde_json::{Value, json};

const JAL: Address = at(0x14);
const DISPATCH: Address = at(0x6c);
const CASES: [Address; 3] = [at(0x74), at(0x7c), at(0x84)];
const DEFAULT: Address = at(0x8c);
const A0: RegId = RegId(4);
const V0: RegId = RegId(2);

const fn at(offset: u64) -> Address {
    Address {
        pc: CODE + offset,
        ..ENTRY
    }
}

fn inspect(
    bytes: &[u8],
    readonly: &[(u64, &[u8])],
) -> Result<(Discovery, BTreeSet<Address>), String> {
    let mut decoded = BTreeSet::new();
    let result = discover(
        &[ENTRY],
        &O32,
        readonly,
        Limits::default(),
        |address| {
            assert!(address.pc < TABLE, "non-executable table passed to decoder");
            assert!(decoded.insert(address), "repeated decode at {address:?}");
            decode(bytes, address, None)
        },
        None,
    )?;
    for function in result.bodies.values().map(|b| b.function()) {
        verify(function)?;
    }
    Ok((result, decoded))
}

fn analyzed_fixture() -> Result<(Discovery, Analysis), String> {
    let bytes = image();
    let readonly = [(CODE, bytes.as_slice())];
    let (result, _) = inspect(&bytes, &readonly)?;
    let analysis = analyze_with_readonly(
        &result,
        &O32,
        100_000,
        &result,
        FrameContract::default(),
        &readonly,
    )?;
    Ok((result, analysis))
}

fn sources(provenance: &Provenance, sites: &[Site]) -> BTreeSet<Address> {
    sites
        .iter()
        .flat_map(|site| provenance[site].iter().map(|inst| inst.address))
        .collect()
}

fn mem_site(result: &Discovery, entry: Address, address: Address, op: Op) -> Site {
    let function = result.bodies[&entry].function();
    result.bodies[&entry]
        .provenance()
        .iter()
        .find_map(|(&site, bundle)| {
            let Site::Inst(block, i) = site else {
                return None;
            };
            (bundle.iter().any(|inst| inst.address == address)
                && function.blocks[block.0 as usize].insts[i].op == op)
                .then_some(site)
        })
        .unwrap_or_else(|| panic!("missing memory operation {:?} at {:#x}", op, address.pc))
}

#[test]
fn fixture_bounds_code_and_preserves_jal_slot() -> Result<(), String> {
    let bytes = image();
    for address in [
        at(1),
        at(0xa4),
        at(0xfc),
        at(0x118),
        at(0x200),
        at(0x208),
        Address { pc: RAM, ..ENTRY },
        Address { pc: STOP, ..ENTRY },
        Address {
            context: MIPS_FR1,
            ..ENTRY
        },
    ] {
        assert!(
            decode(&bytes, address, None)?.is_none(),
            "decoded {address:?}"
        );
    }
    assert!(decode(&bytes[..0x18], JAL, None).is_err());

    let lifted = decode(&bytes, JAL, None)?.expect("JAL is in text");
    let call = lifted.exits.direct_call().expect("direct call");
    assert_eq!(
        (lifted.len, call.target, call.resume),
        (8, HELPER, at(0x1c))
    );
    let a0_write = lifted.function.blocks[call.block.0 as usize]
        .insts
        .iter()
        .position(|inst| inst.op == Op::WriteReg(A0, Width::B64))
        .expect("the JAL slot writes its argument");
    let slot = &lifted.provenance[&Site::Inst(call.block, a0_write)][0];
    assert_eq!(slot.address, at(0x18));
    assert_eq!(&*slot.bytes, &[0x66, 0x04, 0x00, 0x04]);
    Ok(())
}

#[test]
fn ir_json_exports_live_exhaustive_switch_targets_without_index()
-> Result<(), Box<dyn std::error::Error>> {
    use ir_sdk::index::n64::{Format, ReportRequest, Source};
    let mut bytes = Vec::new();
    ReportRequest {
        source: Source::LinkedFixture,
        options: &Default::default(),
        project: None,
        view: ir_analysis::view::IrView::Canonical,
        format: Format::IrJson,
    }
    .write(&mut bytes)?;
    let ir: Value = serde_json::from_slice(&bytes)?;
    let root = &ir["functions"][0];
    assert!(root["indexed_indirect_sites"].is_null());
    let dispatch_pc = format!("{:#x}", DISPATCH.pc);
    let to =
        CASES.map(|target| json!({"pc":format!("{:#x}", target.pc),"context":target.context.0}));
    let jump = root["live_indirect_jumps"]
        .as_array()
        .ok_or("no live jump inventory")?
        .iter()
        .find(|jump| jump["source"]["pc"] == dispatch_pc)
        .ok_or("missing switch site")?;
    assert_eq!(jump["exhaustive_targets"], json!(to));
    assert!(jump["canonical_residual_block"].is_null());
    let targets = root["live_indirect_edges"]
        .as_array()
        .ok_or("no live edges")?
        .iter()
        .filter(|edge| edge["source"]["pc"] == dispatch_pc)
        .collect::<Vec<_>>();
    for target in to {
        assert!(
            targets
                .iter()
                .any(|edge| edge["target"] == target && edge["evidence"]["kind"] == "rom_static")
        );
    }
    Ok(())
}

#[test]
fn readonly_bytes_bound_discovered_switch_cases() -> Result<(), String> {
    let bytes = image();
    let readonly = [(CODE, bytes.as_slice())];
    let ro = ReadOnlyImage::new(&readonly)?;
    let word = Access {
        width: Width::B32,
        endian: Endian::Big,
        align: 4,
    };
    for (i, address) in CASES.into_iter().enumerate() {
        let bits = ro
            .read(TABLE + 4 * i as u64, word)
            .expect("aligned table entry");
        assert_eq!(bits.low_u64() as i32 as i64 as u64, address.pc);
    }
    assert!(ro.read(TABLE + 12, word).is_none());

    let (full, decoded) = inspect(&bytes, &readonly)?;
    assert_eq!(
        full.bodies.keys().copied().collect::<Vec<_>>(),
        [ENTRY, HELPER]
    );
    for address in CASES.into_iter().chain([DEFAULT]) {
        assert!(
            decoded.contains(&address),
            "undiscovered case {address:?}: {:?}\n{}",
            full.graph.diagnostics,
            full.bodies[&ENTRY].function()
        );
    }
    let p = full.bodies[&ENTRY].provenance();
    let terms = full.bodies[&ENTRY]
        .function()
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(i, b)| {
            p.get(&Site::Term(ir_core::ast::BlockId(i as u32)))
                .filter(|sources| sources.iter().any(|inst| inst.address == DISPATCH))
                .map(|_| &b.term)
        })
        .collect::<Vec<_>>();
    assert!(
        terms
            .iter()
            .any(|term| matches!(term, Term::BranchIf { .. }))
    );
    assert!(
        !terms
            .iter()
            .any(|term| matches!(term, Term::IndirectJump { .. }))
    );
    assert!(
        !full
            .graph
            .diagnostics
            .iter()
            .any(|diag| diag.source == DISPATCH),
        "{:?}",
        full.graph.diagnostics
    );
    for (function, source) in [(ENTRY, at(0x9c)), (HELPER, at(0x110))] {
        assert!(
            full.graph.diagnostics.iter().any(|d| {
                (d.function, d.source, &d.kind)
                    == (function, source, &DiagnosticKind::MachineReturn)
            }),
            "{:?}",
            full.graph.diagnostics
        );
    }

    let start = (TABLE - CODE) as usize;
    for available in [0, 2] {
        let partial = [(TABLE, &bytes[start..start + 4 * available])];
        let (result, decoded) = inspect(&bytes, &partial)?;
        for (i, address) in CASES.into_iter().enumerate() {
            assert_eq!(decoded.contains(&address), i < available);
        }
        assert!(decoded.contains(&DEFAULT));
        for kind in [
            DiagnosticKind::ReadOnlyBytesUnavailable,
            DiagnosticKind::ResidualIndirect,
        ] {
            assert!(
                result
                    .graph
                    .diagnostics
                    .iter()
                    .any(|d| d.source == DISPATCH && d.kind == kind),
                "{:?}",
                result.graph.diagnostics
            );
        }
    }
    Ok(())
}

#[test]
fn fixture_analysis_recovers_calls_fields_and_private_webs() -> Result<(), String> {
    let (result, a) = analyzed_fixture()?;
    assert_eq!(a.calls.len(), 1);
    let (&(caller, block), call) = a.calls.first_key_value().expect("direct call");
    assert_eq!((caller, call.target), (ENTRY, Some(HELPER)));
    let p = result.bodies[&ENTRY].provenance();
    assert_eq!(sources(p, &[Site::Term(block)]), BTreeSet::from([JAL]));
    assert!(
        a.types[call.signature.inputs[&A0].0]
            .tags
            .contains(&Tag::Pointer)
    );
    assert!(
        a.types[call.signature.outputs[&V0].0]
            .tags
            .contains(&Tag::Integer)
    );

    for (function, fields) in [
        (
            ENTRY,
            [
                (0, Width::B32, at(0x100)),
                (4, Width::B16, at(0x104)),
                (6, Width::B8, at(0x108)),
            ],
        ),
        (
            HELPER,
            [
                (-4, Width::B32, at(0x100)),
                (0, Width::B16, at(0x104)),
                (2, Width::B8, at(0x108)),
            ],
        ),
    ] {
        let ty = &a.types[a.signatures[&function].inputs[&A0].0];
        assert!(ty.tags.contains(&Tag::Pointer));
        for (offset, width, address) in fields {
            let field = Field {
                offset,
                width,
                access: AccessKind::Load,
                big_endian: width != Width::B8,
            };
            assert!(
                ty[&field].iter().any(|&node| {
                    ty.field_origins(field, node)
                        .expect("witnessed field")
                        .iter()
                        .any(|origin| origin.function == HELPER && origin.address == Some(address))
                }),
                "missing provenance for {function:?} {field:?}"
            );
        }
    }
    let object = &a.types[a.signatures[&ENTRY].inputs[&A0].0];
    assert!(
        object
            .field(&Field {
                offset: 8,
                width: Width::B32,
                access: AccessKind::Store,
                big_endian: true,
            })
            .is_some()
    );

    let frame = &a.frames[&ENTRY];
    assert_eq!(frame.slots.len(), 3);
    assert_eq!(frame.scoped.len(), 4);
    assert!(a.frames[&HELPER].slots.is_empty());
    for (offset, read, write) in [(-8, at(0x98), at(0x08)), (-4, at(0x94), at(0x04))] {
        let slot = &frame.slots[&(offset, Width::B32)];
        assert_eq!(
            (slot.kind, slot.lifetime),
            (SlotKind::Local, SlotLifetime::NonEscaping)
        );
        assert_eq!(sources(p, &slot.reads), BTreeSet::from([read]));
        assert_eq!(sources(p, &slot.writes), BTreeSet::from([write]));
    }
    let layout = Layout::build(&a)?;
    let reused: Vec<_> = layout
        .locals(ENTRY)
        .iter()
        .filter(|local| local.slot.offset == -16)
        .collect();
    assert_eq!(reused.len(), 2);
    assert_ne!(reused[0].node, reused[1].node);
    for (read, write) in [(at(0x1c), at(0x10)), (at(0x4c), at(0x20))] {
        let local = reused
            .iter()
            .find(|local| sources(p, &local.slot.reads) == BTreeSet::from([read]))
            .expect("private spill/reload pair");
        assert_eq!(sources(p, &local.slot.writes), BTreeSet::from([write]));
        let scalar = layout.scalar(local.node).expect("typed web");
        assert_eq!(scalar.width, Some(Width::B32));
        assert!(scalar.tags.contains(&Tag::Integer));
    }
    Ok(())
}

#[test]
fn fixture_analysis_recovers_arrays_globals_effects_and_slices() -> Result<(), String> {
    let (result, a) = analyzed_fixture()?;
    let word = Access {
        width: Width::B32,
        endian: Endian::Big,
        align: 4,
    };
    let table = mem_site(&result, ENTRY, at(0x68), Op::ReadMem(word));
    assert!(
        !a.immutable_literals.contains_key(&(ENTRY, table)),
        "indexed ROM table is not one literal"
    );
    let array = mem_site(&result, ENTRY, at(0x3c), Op::ReadMem(word));
    let output = mem_site(&result, ENTRY, at(0x90), Op::WriteMem(word));
    let layout = Layout::build(&a)?;
    for (site, stride, offset, base) in [(array, 8, 20, None), (table, 4, 0, Some(TABLE))] {
        let region = layout
            .regions()
            .iter()
            .find(|region| {
                region.key.function == ENTRY && region.accesses.iter().any(|acc| acc.site == site)
            })
            .expect("indexed layout region");
        assert_eq!(
            (region.key.stride, region.key.constant_base),
            (stride, base)
        );
        let [access] = region.accesses.as_slice() else {
            panic!("one observed field per index")
        };
        assert_eq!(
            access.field,
            Field {
                access: AccessKind::Load,
                offset,
                width: Width::B32,
                big_endian: true,
            }
        );
        assert_eq!(
            access.index_bound,
            Some((0, 2)),
            "{region:?}\n{}",
            result.bodies[&ENTRY].function()
        );
    }
    for (node, ty) in a.types.iter().enumerate() {
        for (field, witnesses) in ty.fields().flat_map(|(&field, targets)| {
            targets
                .iter()
                .filter_map(move |&target| Some((field, ty.field_origins(field, target)?)))
        }) {
            assert!(
                field.offset == 0
                    || !witnesses
                        .iter()
                        .any(|origin| origin.function == ENTRY && origin.site == table),
                "switch table leaked into node {node} as a fixed field {field:?}"
            );
        }
    }

    let effects = summarize(&result, &a, &O32)?;
    let e = &effects[&ENTRY];
    assert_eq!(e.direct_callees, BTreeSet::from([HELPER]));
    assert_eq!(e.transitive_callees, BTreeSet::from([HELPER]));
    assert!(!e.unknown_call);
    assert!(!e.unresolved_indirect); // Both functions return through machine $ra.
    let arg = |offset, width, stride| MemoryRegion {
        base: RegionBase::Register(A0),
        offset,
        arithmetic: AddressArithmetic::Native,
        width,
        address_width: Width::B64,
        stride,
    };
    for (offset, width) in [(0, Width::B32), (4, Width::B16), (6, Width::B8)] {
        assert!(
            e.memory_reads.contains(&arg(offset, width, None)),
            "{:?}",
            e.memory_reads
        );
        assert!(
            effects[&HELPER]
                .memory_reads
                .contains(&arg(offset - 4, width, None))
        );
    }
    assert!(e.memory_reads.contains(&arg(
        20,
        Width::B32,
        Some(Stride {
            step: 8,
            index_bounds: Some((0, 2))
        })
    )));
    assert!(e.memory_writes.contains(&arg(8, Width::B32, None)));
    for outer_offset in [24, 32, 36] {
        let stack = MemoryRegion {
            base: RegionBase::Stack,
            arithmetic: AddressArithmetic::SignExtended {
                word: Width::B32,
                outer_offset,
            },
            ..arg(-40, Width::B32, None)
        };
        assert!(e.memory_reads.contains(&stack), "{:?}", e.memory_reads);
        assert!(e.memory_writes.contains(&stack), "{:?}", e.memory_writes);
    }

    let globals = aggregate(&a, &result, &effects);
    let key = StrideKey {
        base: TABLE,
        stride: 4,
    };
    let global = globals
        .clusters
        .iter()
        .find_map(|cluster| cluster.strided.get(&key))
        .expect("switch table global");
    let cells = &global[&(0, Width::B32)];
    assert!(cells.writes.is_empty());
    assert_eq!(cells.reads.len(), 1);
    assert_eq!(
        cells.reads[&(ENTRY, table)].byte_envelope,
        Some(u128::from(TABLE)..u128::from(TABLE + 12))
    );

    let f = result.bodies[&ENTRY].function();
    let graph = SliceGraph::with_policy(
        f,
        MemoryPolicy::PlainRam {
            frame: Some(&a.frames[&ENTRY]),
        },
    )?;
    let backward = graph.backward(Seed::Site(output))?;
    assert!(backward.memory_reads.contains(&array));
    assert!(backward.memory_reads.contains(&table));
    assert!(backward.input_regs.contains(&A0));
    let write = mem_site(&result, ENTRY, at(0x20), Op::WriteMem(word));
    let read = mem_site(&result, ENTRY, at(0x4c), Op::ReadMem(word));
    assert!(
        graph
            .forward(Seed::Site(write))?
            .memory_reads
            .contains(&read)
    );
    assert!(graph.backward(Seed::Site(read))?.sites.contains(&write));
    Ok(())
}

#[test]
fn fixture_dossier_is_deterministic_and_preserves_exact_witnesses() -> Result<(), String> {
    let bytes = image();
    let ro = [(CODE, bytes.as_slice())];
    let mappings = [ImageMapping {
        guest: ENTRY,
        file_offset: 0,
        len: bytes.len() as u64,
    }];
    let hash = dossier::sha1_hex(arch_common::image_sha1(&bytes));
    let emit = || {
        let (discovery, _) = inspect(&bytes, &ro)?;
        let analysis = analyze_with_readonly(
            &discovery,
            &O32,
            100_000,
            &discovery,
            FrameContract::default(),
            &ro,
        )?;
        let mut output = Vec::new();
        let input = dossier::input(
            &discovery,
            &analysis,
            Limits::default(),
            ir_report::dossier::Image {
                origin: "offline O32 fixture; linked fixture bytes immutable",
                readonly_contract: Default::default(),
                mappings: &mappings,
                readonly: &ro,
                digest: Some(&hash),
                placement: ir_index::ImagePlacement::Unmapped,
            },
        );
        dossier::write(&mut output, input, ENTRY, None)?;
        String::from_utf8(output)
            .map(|output| (output, discovery))
            .map_err(|error| error.to_string())
    };
    let (output, discovery) = emit()?;
    assert_eq!(output, emit()?.0);
    let rows = output
        .lines()
        .map(serde_json::from_str::<Value>)
        .collect::<Result<Vec<_>, _>>()
        .map_err(|error| error.to_string())?;
    assert!(rows.iter().all(Value::is_object));
    assert_eq!(rows[0]["format"], "custom-ir.dossier.v1");
    let kind = |name| rows.iter().filter(move |r| r["kind"] == name);
    let pc = |addr: Address| json!({"context": addr.context.0, "pc": format!("{:#x}", addr.pc)});
    let header = &rows[0];
    assert_eq!(header["kind"], "header");
    assert_eq!(header["isa"], "mips");
    assert_eq!(header["abi"]["name"], "o32");
    assert_eq!(header["image"]["digest"], hash);
    assert_eq!(header["image"]["mappings"][0]["guest_start"], pc(ENTRY));
    assert_eq!(header["image"]["mappings"][0]["file_offset"], "0x0");
    assert_eq!(
        header["image"]["readonly_ranges"][0]["end_exclusive"],
        format!("{:#x}", TABLE + 12)
    );
    assert_eq!(
        header["limits"]["functions"],
        Limits::default().max_functions
    );
    let source = kind("n64_boot").next().expect("boot contract");
    assert_eq!(source["root"], pc(ENTRY));
    assert_eq!(source["readonly_contract"], "linked_image_only");

    let function = kind("function")
        .find(|r| r["function"] == pc(ENTRY))
        .expect("canonical root L1 statistics");
    let counts = &function["l1_ops"];
    let canonical = discovery.bodies[&ENTRY]
        .function()
        .blocks
        .iter()
        .map(|b| b.insts.len())
        .sum::<usize>();
    assert_eq!(counts["canonical"], canonical);
    assert!(counts["unconditional"].is_u64() && counts["guided"].is_u64());
    assert_eq!(source["sat_selection"]["omitted_functions"], 1);
    assert_eq!(
        source["sat_selection"]["samples"],
        kind("sat_sample").count()
    );
    assert!(kind("sat_sample").any(|r| {
        r["function"] == pc(ENTRY)
            && r["projection_exact"] == true
            && r["status"] == "complete"
            && r["queries"].as_u64().is_some_and(|count| count > 0)
            && r["witnesses"]
                .as_array()
                .is_some_and(|witnesses| !witnesses.is_empty())
    }));

    assert!(kind("edge").any(|r| {
        r["source"] == pc(JAL)
            && r["target"] == pc(HELPER)
            && r["transfer"] == "call"
            && r["certainty"] == "static_target"
    }));
    for case in CASES {
        assert!(kind("edge").any(|r| {
            r["source"] == pc(DISPATCH)
                && r["target"] == pc(case)
                && r["transfer"] == "local_indirect_jump"
                && r["scope"] == "resolver_round_residual"
                && r["evidence"] == "rom_static"
                && r["witness"].is_null()
        }));
    }
    for ret in [at(0x9c), at(0x110)] {
        assert!(kind("diagnostic").any(|r| {
            r["source"] == pc(ret)
                && r["code"] == "machine_return"
                && r["certainty"] == "proved_under_abi"
        }));
    }

    let spills = kind("stack_web")
        .filter(|r| r["function"] == pc(ENTRY) && r["offset"] == -16)
        .collect::<Vec<_>>();
    assert_eq!(spills.len(), 2);
    assert_ne!(spills[0]["web_id"], spills[1]["web_id"]);
    let word = Access {
        width: Width::B32,
        endian: Endian::Big,
        align: 4,
    };
    let inst = |site| {
        let Site::Inst(block, inst) = site else {
            panic!("expected instruction site");
        };
        json!({ "kind": "inst", "block": block.0, "inst": inst })
    };
    for (read, write) in [(at(0x1c), at(0x10)), (at(0x4c), at(0x20))] {
        let read_site = inst(mem_site(&discovery, ENTRY, read, Op::ReadMem(word)));
        let write_site = inst(mem_site(&discovery, ENTRY, write, Op::WriteMem(word)));
        assert!(spills.iter().any(|r| {
            r["reads"][0]["site"] == read_site
                && r["reads"][0]["pcs"] == json!([pc(read)])
                && r["writes"][0]["site"] == write_site
                && r["writes"][0]["pcs"] == json!([pc(write)])
                && r["live_blocks"]
                    .as_array()
                    .is_some_and(|blocks| !blocks.is_empty())
        }));
    }

    let focus = kind("focus_slice")
        .next()
        .expect("generic bus backward slice");
    assert_eq!(focus["direction"], "backward");
    assert_eq!(focus["policy"], "generic_shared_bus");
    assert_eq!(focus["status"], "may_dependence");
    let array_read = inst(mem_site(&discovery, ENTRY, at(0x3c), Op::ReadMem(word)));
    assert_eq!(focus["seed"]["site"], array_read);
    assert_eq!(focus["seed"]["pcs"], json!([pc(at(0x3c))]));
    assert!(
        focus["dependence"]["sites"]
            .as_array()
            .is_some_and(|sites| {
                sites.iter().any(|site| {
                    site["witness_site"] == focus["seed"] && site["memory_read"] == true
                })
            })
    );

    let fields = kind("shape")
        .flat_map(|shape| items(&shape["field_groups"]))
        .flat_map(|group| {
            if group["kind"] == "overlap" {
                items(&group["fields"])
            } else {
                std::slice::from_ref(&group["field"])
            }
        })
        .collect::<Vec<_>>();
    let half = Access {
        width: Width::B16,
        endian: Endian::Big,
        align: 2,
    };
    let half_site = inst(mem_site(&discovery, HELPER, at(0x104), Op::ReadMem(half)));
    assert!(fields.iter().any(|f| {
        f["offset_bytes"] == 4
            && f["width_bits"] == 16
            && field_witnesses(f).any(|w| {
                w["function"] == pc(HELPER) && w["pc"] == pc(at(0x104)) && w["site"] == half_site
            })
    }));
    assert!(
        fields.iter().all(|f| {
            f["offset_bytes"] == 0 || field_witnesses(f).all(|w| w["pc"] != pc(at(0x68)))
        }),
        "switch table guest address must not be a fixed field offset"
    );
    let table = kind("strided_region")
        .find(|r| r["constant_base"] == format!("{TABLE:#x}"))
        .expect("strided switch table");
    assert_eq!(table["stride_bytes"], 4);
    assert!(items(&table["accesses"]).iter().any(|access| {
        access["field_offset_bytes"] == 0 && access["location"]["pcs"] == json!([pc(at(0x68))])
    }));
    Ok(())
}

fn field_witnesses(field: &Value) -> impl Iterator<Item = &Value> {
    ["reads", "writes"]
        .into_iter()
        .flat_map(move |direction| items(&field[direction]))
        .flat_map(|payload| items(&payload["witnesses"]))
}

fn items(value: &Value) -> &[Value] {
    value["items"].as_array().expect("counted dossier records")
}
