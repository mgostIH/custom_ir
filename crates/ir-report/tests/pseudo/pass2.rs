use super::*;
use ir_core::observation::{HostBus, ObservationContract};
use ir_report::{
    dossier::ImageMapping,
    pseudo::{
        DecompFunc, DecompVerifier, ExprId, FunctionProofs, PlanDisposition, ProofAuthority,
        ProofCompleteness, ProofRun, decompile_report, render_pseudo_json_compact,
        render_pseudo_json_pretty, render_pseudo_json_to_string,
    },
};
use serde_json::Value;

fn observed(
    source: &str,
    abi: &Abi<'_>,
    contract: &ObservationContract,
    image: Image<'_>,
    opts: &PseudoOptions<'_>,
) -> DecompFunc {
    let verified =
        ir_passes::VerifiedBody::new(parse(source).unwrap(), Provenance::new(), contract).unwrap();
    let owner = ir_analysis::body::CanonicalBody::standalone(ENTRY, verified);
    let discovery = Discovery::single(Arc::new(owner));
    let module = ir_analysis::view::PreparedModule::canonical_entry(&discovery, ENTRY).unwrap();
    let frame = FrameContract::AbiPrivateLocals;
    let analysis = module.analyze(abi, 1000, frame, image.readonly).unwrap();
    let input = Input {
        module: "observed",
        isa: fixture_isa(abi),
        abi_name: abi.name,
        abi,
        image,
        discovery: &discovery,
        view: IrView::Canonical,
        functions: &module,
        provenance: &module,
        analysis: &analysis,
        memory: contract.memory(),
        frame,
        limits: Limits::default(),
        supplements: Supplements {
            reg_names: if abi.name == "aapcs" {
                Some(&|reg| arch_common::Lifter::register(&arch_gba::Gba, reg).map(|d| d.name))
            } else {
                None
            },
            ..Supplements::default()
        },
    };
    let f = decompile_report(&input, ENTRY, opts, None).unwrap();
    DecompVerifier::verify(&f).unwrap();
    f
}

const NUMERIC: ReadonlyContract = ReadonlyContract::Eval {
    relro: false,
    initial_data: false,
};

fn pool_image(readonly_contract: ReadonlyContract) -> Image<'static> {
    const MAPPINGS: &[ImageMapping] = &[ImageMapping {
        guest: address(0x3000),
        file_offset: 0,
        len: 8,
    }];
    Image {
        origin: "loader",
        digest: Some(DIGEST),
        placement: ir_index::ImagePlacement::Pe32Plus {
            load_base: 0x1000,
            loader: ir_index::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
        },
        readonly_contract,
        mappings: MAPPINGS,
        readonly: FIXTURE_READONLY,
    }
}

#[test]
fn unobserved_reads_need_total_aligned_loader_evidence_and_an_observer_exclusion() {
    let source = "fn @pool() -> bv32 {
        entry: %dead: bv32 = read_mem[bv32, le, align=4] 0x3000:bv64
            %live: bv32 = read_mem[bv32, le, align=4] 0x3004:bv64
            %unaligned: bv32 = read_mem[bv32, le, align=1] 0x3001:bv64
            %outside: bv32 = read_mem[bv32, le, align=4] 0x3008:bv64
            %tail: bv64 = read_mem[bv64, le, align=8] 0x3008:bv64
            ret %live
    }";
    for (bus, assume, strict, normal, bound, expected) in [
        (HostBus::GenericBus, false, false, true, true, false),
        (HostBus::GenericBus, true, false, true, true, true),
        (HostBus::PlainRam, false, false, true, true, true),
        (HostBus::GenericBus, true, true, true, true, false),
        (HostBus::GenericBus, true, false, false, true, false),
        (HostBus::GenericBus, true, false, true, false, false),
    ] {
        let memory = if normal {
            MemoryContract::Normal
        } else {
            MemoryContract::PreciseFaults
        };
        let contract = ObservationContract::canonical(memory, bus);
        let image = pool_image(if bound {
            NUMERIC
        } else {
            ReadonlyContract::Supplied
        });
        let opts = PseudoOptions {
            strict,
            assume_unobserved_immutable_reads: assume,
            ..Default::default()
        };
        let f = observed(source, &arch_common::abi::WIN64, &contract, image, &opts);
        let listing = f.render();
        assert_eq!(
            listing.contains("no device, trace or callback observers"),
            assume && !strict,
            "{listing}"
        );
        assert_eq!(
            listing.contains("unused, total immutable"),
            expected,
            "{listing}"
        );
        let doc: Value = serde_json::from_str(&f.to_json().unwrap()).unwrap();
        let body = &doc["functions"][0];
        assert_eq!(
            body["assumptions"]["unobserved_immutable_reads"],
            assume && !strict
        );
        if bus == HostBus::GenericBus && !assume && normal && bound && !strict {
            assert!(listing.lines().any(|line| line.trim_start().starts_with("read32(0x3000:bv64")
                && line.contains("/* le align=4 */; // unused result elided")), "{listing}");
            assert!(body["nodes"].as_array().unwrap().iter().any(|n| n["result_elided"] == true
                && n["operation"]["kind"] == "read_mem" && n.get("discharge").is_none()));
        }
        let discharged: Vec<_> = body["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|n| n["discharge"].is_object())
            .collect();
        assert_eq!(discharged.len(), usize::from(expected), "{listing}");
        if expected {
            assert_eq!(discharged[0]["discharge"]["address"], 0x3000);
            assert_eq!(discharged[0]["discharge"]["word"]["width_bits"], 32);
            assert_eq!(
                discharged[0]["discharge"]["observer_authority"],
                if assume { "assumption" } else { "plain_ram" }
            );
        }
    }
}

#[test]
fn observer_exclusion_cannot_turn_dispatch_or_mutable_bytes_into_rom() {
    let enabled = PseudoOptions {
        assume_unobserved_immutable_reads: true,
        ..Default::default()
    };
    let plain = ObservationContract::canonical(MemoryContract::Normal, HostBus::PlainRam);
    let bus = ObservationContract::canonical(MemoryContract::Normal, HostBus::GenericBus);
    let printed = Some(PlanDisposition::Printed);
    let iat = Image {
        readonly: &[(0x3000, &[0x00, 0x10, 0x00, 0x80, 0x01, 0x00, 0x00, 0x00])],
        ..pool_image(ReadonlyContract::LoadBound)
    };
    for contract in [&plain, &bus] {
        let f = observed(
            "fn @eager_iat() -> () {
            entry: %slot: bv64 = read_mem[bv64, le, align=8] 0x3000:bv64
                ret
        }",
            &arch_common::abi::WIN64,
            contract,
            iat,
            &enabled,
        );
        assert_eq!(
            f.provenance().disposition(inst(0, 0)),
            printed,
            "{}",
            f.render()
        );
    }
    let abi = &arch_common::abi::O32;
    let boot = |memory| {
        observed(
            &format!(
                "fn @boot() -> () {{
        entry: %word: bv32 = read_mem[bv32, be, align=4] 0x3000:{}
            ret
    }}",
                abi.pointer_width
            ),
            abi,
            &plain,
            Image {
                placement: ir_index::ImagePlacement::MappedBoot {
                    entry: ENTRY.pc,
                    memory,
                },
                ..pool_image(ReadonlyContract::Supplied)
            },
            &PseudoOptions::default(),
        )
    };
    let mutable = boot(ir_index::BootMemory::Mutable);
    assert_eq!(
        mutable.provenance().disposition(inst(0, 0)),
        printed,
        "{}",
        mutable.render()
    );
    let immutable = boot(ir_index::BootMemory::ImmutablePayload);
    assert!(
        immutable.render().contains("unused, total immutable"),
        "{}",
        immutable.render()
    );

    for (contract, expected) in [
        (ReadonlyContract::Supplied, false),
        (ReadonlyContract::LoadBound, false),
        (NUMERIC, true),
    ] {
        let image = Image {
            placement: ir_index::ImagePlacement::Cartridge {
                load_base: 0x0800_0000,
            },
            readonly_contract: contract,
            mappings: &[ImageMapping {
                guest: address(0x0800_1000),
                file_offset: 0x1000,
                len: 4,
            }],
            readonly: &[(0x0800_1000, &[0xaa, 0xbb, 0xcc, 0xdd])],
            ..pool_image(contract)
        };
        let f = observed(
            "fn @cartridge() -> () {
            entry: %word: bv32 = read_mem[bv32, le, align=4] 0x08001000:bv32
                ret
        }",
            &arch_common::abi::AAPCS,
            &bus,
            image,
            &enabled,
        );
        assert_eq!(
            f.render().contains("unused, total immutable"),
            expected,
            "{}",
            f.render()
        );
    }
}

#[test]
fn projection_revives_immutable_reads_once_at_the_original_owner() {
    let make = |source| {
        observed(
            source,
            &arch_common::abi::WIN64,
            &ObservationContract::canonical(MemoryContract::Normal, HostBus::PlainRam),
            pool_image(NUMERIC),
            &PseudoOptions::default(),
        )
    };
    let mut f = make(
        "fn @folded() -> bv32 {
        entry: %word: bv32 = read_mem[bv32, le, align=4] 0x3000:bv64
            %zero: bv32 = and 0:bv32, %word
            ret %zero
    }",
    );
    let compact = f.render();
    assert!(
        compact.contains("return 0;") && !compact.contains("%0: bv32 ="),
        "{compact}"
    );
    let folded = ExprId(
        f.expressions()
            .iter()
            .position(|e| e.value() == Some(ValueId(1)))
            .unwrap(),
    );
    f.toggle_expansion(folded).unwrap();
    DecompVerifier::verify(&f).unwrap();
    let expanded = f.render();
    assert_eq!(expanded.matches("%0: bv32 = ").count(), 1, "{expanded}");
    let (definition, ret) = expanded.split_once("return and(").expect(&expanded);
    assert!(
        definition.contains("0x3000") && ret.contains(", %0)"),
        "{expanded}"
    );
    f.toggle_expansion(folded).unwrap();
    assert_eq!(f.render(), compact);

    let edge = make(
        "fn @edge() -> () {
        entry: %word: bv32 = read_mem[bv32, le, align=4] 0x3000:bv64
            jump done(%word)
        done(%unused: bv32): ret
    }",
    );
    assert!(!edge.render().contains("%0: bv32 ="));
    let cut = edge.zoom([BlockId(0)]).unwrap().render();
    let (definition, _) = cut.split_once("goto bb1(%0);").expect(&cut);
    assert_eq!(definition.matches("%0: bv32 = ").count(), 1, "{cut}");
    assert!(definition.contains("0x3000"), "{cut}");
}

#[test]
fn thumb_link_carrier_is_not_the_function_result() {
    for carrier in [1, 3] {
        let source = format!(
            "fn @thumb() -> () {{
            entry: %sp: bv32 = read_reg[13, bv32]
                %lr: bv32 = read_reg[14, bv32]
                %saved: bv32 = sub %sp, 4:bv32
                write_mem[bv32, le, align=4] %saved, %lr
                write_reg[13, bv32] %saved
                write_reg[14, bv32] 0x4000:bv32
                write_reg[0, bv32] 7:bv32
                write_reg[1, bv32] 9:bv32
                %raw: bv32 = read_mem[bv32, le, align=4] %saved
                write_reg[{carrier}, bv32] %raw
                write_reg[13, bv32] %sp
                %bit: bv1 = extract[0, bv1] %raw
                %ctx: bv32 = zext[bv32] %bit
                %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
                %target: bv32 = and %raw, %mask
                write_reg[20, bv1] %bit
                write_reg[15, bv32] %target
                indirect_jump %ctx, %target
        }}"
        );
        let arm = |source: &str, contract: &ObservationContract, strict| {
            observed(
                source,
                &arch_common::abi::AAPCS,
                contract,
                Image {
                    placement: ir_index::ImagePlacement::Unmapped,
                    readonly: &[],
                    mappings: &[],
                    ..pool_image(ReadonlyContract::Supplied)
                },
                &PseudoOptions {
                    strict,
                    ..Default::default()
                },
            )
        };
        let exit = ObservationContract::canonical(MemoryContract::Normal, HostBus::GenericBus);
        // Even a same-block save and reload of a proved-private slot must
        // perform the read when GenericBus can observe the transaction.
        let retained_read = arm(&source, &exit, false);
        let listing = retained_read.render();
        assert_eq!(
            retained_read.provenance().disposition(inst(0, 8)),
            Some(PlanDisposition::Printed),
            "{listing}"
        );
        let ram = ObservationContract::canonical(MemoryContract::Normal, HostBus::PlainRam);
        let private = arm(&source, &ram, false);
        assert!(matches!(
            private.provenance().disposition(inst(0, 8)),
            Some(PlanDisposition::Summarized(_))
        ), "{}", private.render());
        let line = listing
            .lines()
            .find(|line| line.contains("return_state"))
            .unwrap_or_else(|| panic!("{listing}"));
        assert!(
            line.contains("r0: 7") && !line.contains("local_"),
            "{listing}"
        );
        assert_eq!(line.contains("r1: 9"), carrier == 3, "{listing}");
        assert!(
            !listing.contains(&format!("r{carrier} = local_")),
            "{listing}"
        );
        assert!(arm(&source, &exit, true).render().contains("jump_indirect"));
        let commits =
            ObservationContract::observing_terminators(MemoryContract::Normal, HostBus::GenericBus);
        let retained = arm(&source, &commits, false);
        let text = retained.render();
        for site in [inst(0, 8), inst(0, 9)] {
            assert_eq!(
                retained.provenance().disposition(site),
                Some(PlanDisposition::Printed),
                "{text}"
            );
        }
        assert!(text.contains(&format!("r{carrier} = %3;")), "{text}");
        let via_reg = source.replace("%bit: bv1 = extract[0, bv1] %raw",
            &format!("%bx: bv32 = read_reg[{carrier}, bv32]\n                %bit: bv1 = extract[0, bv1] %bx"))
            .replace("and %raw, %mask", "and %bx, %mask");
        let through = arm(&via_reg, &exit, false).render();
        assert!(
            through.contains("return_state") && !through.contains(&format!("r{carrier} = local_")),
            "{through}"
        );
    }
}

#[test]
fn thumb_unchanged_pc_writeback_is_not_a_return_target_witness() {
    let owner = observed(
        "fn @bx() -> () {
        entry: %lr: bv32 = read_reg[14, bv32]
            %bit: bv1 = extract[0, bv1] %lr
            %ctx: bv32 = zext[bv32] %bit
            %mask: bv32 = select %bit, 0xfffffffe:bv32, 0xfffffffc:bv32
            %target: bv32 = and %lr, %mask
            write_reg[20, bv1] %bit
            write_reg[15, bv32] 0x1234:bv32
            %pc: bv32 = read_reg[15, bv32]
            write_reg[15, bv32] %pc
            indirect_jump %ctx, %target
        }",
        &arch_common::abi::AAPCS,
        &ObservationContract::canonical(MemoryContract::Normal, HostBus::GenericBus),
        Image {
            placement: ir_index::ImagePlacement::Unmapped,
            readonly: &[],
            mappings: &[],
            ..pool_image(ReadonlyContract::Supplied)
        },
        &PseudoOptions::default(),
    );
    let text = owner.render();
    assert!(text.contains("return") && !text.contains("jump_indirect"), "{text}");
    assert_eq!(text.matches("pc = 0x1234;").count(), 1, "{text}");
}

#[test]
fn inherited_result_lane_retains_its_proved_width() {
    let fixture = Fixture::new(
        "fn @mixed(%c: bv1) -> () {
        entry: br_if %c, left, right
        left: write_reg[2, bv32] 1:bv32
            jump done
        right: write_reg[2, bv32] 2:bv32
            jump done
        done: %sp: bv64 = read_reg[4, bv64]
            %ra: bv64 = read_mem[bv64, le, align=1] %sp
            %pop: bv64 = add %sp, 8:bv64
            write_reg[0, bv64] 9:bv64
            write_reg[4, bv64] %pop
            indirect_jump 0:bv32, %ra
        }",
    );
    fixture.with_prepared_abi(&arch_common::abi::SYSV, MemoryContract::Normal, None, |input| {
        let f = decompile_report(input, ENTRY, &PseudoOptions::default(), None).unwrap();
        let text = f.render();
        assert!(text.contains("return_state { rax: 9, rdx: rdx:bv32 }"), "{text}");
        let doc: Value = serde_json::from_str(&f.to_json().unwrap()).unwrap();
        let nodes = doc["functions"][0]["nodes"].as_array().unwrap();
        let lanes = nodes.iter().find_map(|node| node["return_state"].as_array()).unwrap();
        assert_eq!(lanes[1]["register"], 2);
        assert_eq!(lanes[1]["width_bits"], 32);
        assert!(lanes[1]["value"].is_null());
    });
}

#[test]
fn literal_comments_and_rom_index_are_not_field_evidence() {
    let fixture = Fixture::new(
        "fn @table(%x: bv64) -> (bv8, bv64) {
        entry: %idx: bv64 = add %x, 0x3000:bv64
            %v: bv8 = read_mem[bv8, le, align=1] %idx
            ret %v, 0x3000:bv64
    }",
    );
    let listing = fixture.show(false);
    assert!(
        listing.contains("load8[0x3000 + %0]") && !listing.contains("field_3000"),
        "{listing}"
    );
    assert!(
        listing.contains("0x3000:bv64 /* readonly: \"immutable text\" */"),
        "{listing}"
    );
}

#[test]
fn dedup_does_not_resurrect_a_dead_sticky_operand() {
    let source = "fn @control(%x: bv32, %bits: bv6) -> bv1 {
        entry: %m: bv32 = read_reg[23, bv32]
            %sticky: bv32 = zext[bv32] %bits
            %updated: bv32 = or %m, %sticky
            write_reg[23, bv32] %updated
            %a: bv32 = or %x, %m
            %both: bv32 = or %a, %updated
            %rc: bv1 = extract[13, bv1] %both
            ret %rc
    }";
    for args in ["%a, %updated", "%updated, %a"] {
        let text = Fixture::new(&source.replace("%a, %updated", args)).show(false);
        assert!(text.contains("MXCSR sticky writes: 1 elided"), "{text}");
        assert!(!text.contains("%3") && !text.contains("zext32"), "{text}");
        assert_eq!(text.matches(" | ").count(), 1, "{text}");
        assert!(text.contains("%0") && text.contains("mxcsr"), "{text}");
    }
}

#[test]
fn dedup_survivor_in_zoom_uses_the_imported_control_capture() {
    let fixture = Fixture::new(
        "fn @control(%bits: bv6) -> bv1 {
        entry: %m: bv32 = read_reg[23, bv32]
            jump next
        next: %sticky: bv32 = zext[bv32] %bits
            %u: bv32 = or %m, %sticky
            write_reg[23, bv32] %u
            %both: bv32 = or %u, %m
            %rc: bv1 = extract[13, bv1] %both
            ret %rc
    }",
    );
    fixture.with_prepared(MemoryContract::Normal, None, |input| {
        let f = decompile_report(input, ENTRY, &PseudoOptions::default(), None).unwrap();
        let zoom = f.zoom([BlockId(1)]).unwrap();
        let cut = zoom.render();
        assert!(cut.contains("(%1)") && !cut.contains("%3"), "{cut}");
        assert!(
            zoom.external_defs()
                .iter()
                .any(|id| f.expression(*id).unwrap().value() == Some(ValueId(1))),
            "{cut}"
        );
    });
}

#[test]
fn dominating_rounding_mode_is_imported_across_zoom_cuts() {
    let fixture = Fixture::new(
        "fn @split(%x: bv32) -> bv32 {
        entry: %m: bv32 = read_reg[23, bv32]
            %a: bv1 = extract[13, bv1] %m
            %b: bv1 = extract[14, bv1] %m
            %c: bv1 = xor %a, %b
            %d: bv2 = concat %c, %b
            %first: bv3 = concat 0:bv1, %d
            %v: bv32, %s: bv5 = fsqrt[f32, ieee] %x, %first
            jump next
        next: %second: bv3 = concat 0:bv1, %d
            %w: bv32, %t: bv5 = fsqrt[f32, ieee] %v, %second
            ret %w
    }",
    );
    fixture.with_prepared(MemoryContract::Normal, None, |input| {
        let f = decompile_report(input, ENTRY, &PseudoOptions::default(), None).unwrap();
        let zoom = f.zoom([BlockId(1)]).unwrap();
        let cut = zoom.render();
        assert!(
            cut.contains("external defs: %6: bv3, %7: bv32") && cut.contains("(%7, %6);")
                && !cut.contains("rm(") && f.render().matches("rm(").count() == 1,
            "{cut}"
        );
        assert!(
            zoom.external_defs()
                .iter()
                .any(|id| f.expression(*id).unwrap().value() == Some(ValueId(6))),
            "{cut}"
        );
        assert_eq!(cut.matches("fsqrt[").count(), 1, "{cut}");
    });
}

#[test]
fn live_edge_modes_share_the_earliest_definition_even_in_reverse_use_order() {
    let fixture = Fixture::new(
        "fn @edge(%take: bv1) -> (bv3, bv3) {
        entry: %m: bv32 = read_reg[23, bv32]
            %a: bv1 = extract[13, bv1] %m
            %b: bv1 = extract[14, bv1] %m
            %c: bv1 = xor %a, %b
            %d: bv2 = concat %c, %b
            %first: bv3 = concat 0:bv1, %d
            %later: bv3 = concat 0:bv1, %d
            br_if %take, done(%later, %first), done(1:bv3, 2:bv3)
        done(%x: bv3, %y: bv3): ret %x, %y
    }",
    );
    fixture.with_prepared(MemoryContract::Normal, None, |input| {
        let mut f = decompile_report(input, ENTRY, &PseudoOptions::default(), None).unwrap();
        let text = f.render();
        assert_eq!(text.matches("rm(").count(), 1, "{text}");
        assert!(
            text.contains("%6: bv3 = rm(") && text.contains("(%6, %6)"),
            "{text}"
        );
        let later = ExprId(
            f.expressions()
                .iter()
                .position(|e| e.value() == Some(ValueId(7)))
                .unwrap(),
        );
        f.toggle_expansion(later).unwrap();
        let expanded = f.render();
        assert!(
            expanded.contains("%7: bv3 = concat") && expanded.contains("(%7, %6)"),
            "{expanded}"
        );
        DecompVerifier::verify(&f).unwrap();
        f.toggle_expansion(later).unwrap();
        assert_eq!(f.render(), text);
    });
}

#[test]
fn expanded_edge_mode_uses_the_mxcsr_capture_before_an_intervening_write() {
    let fixture = Fixture::new(
        "fn @edge(%take: bv1) -> (bv3, bv3) {
        entry: %m: bv32 = read_reg[23, bv32]
            %a: bv1 = extract[13, bv1] %m
            %b: bv1 = extract[14, bv1] %m
            %c: bv1 = xor %a, %b
            %d: bv2 = concat %c, %b
            %first: bv3 = concat 0:bv1, %d
            write_reg[23, bv32] 0x3f80:bv32
            %a2: bv1 = extract[13, bv1] %m
            %b2: bv1 = extract[14, bv1] %m
            %c2: bv1 = xor %a2, %b2
            %d2: bv2 = concat %c2, %b2
            %later: bv3 = concat 0:bv1, %d2
            br_if %take, done(%later, %first), done(1:bv3, 2:bv3)
        done(%x: bv3, %y: bv3): ret %x, %y
    }",
    );
    fixture.with_prepared(MemoryContract::Normal, None, |input| {
        let mut f = decompile_report(input, ENTRY, &PseudoOptions::default(), None).unwrap();
        let text = f.render();
        assert!(
            text.contains("%6: bv3 = rm(mxcsr);") && text.contains("(%6, %6)"),
            "{text}"
        );
        let later = ExprId(
            f.expressions()
                .iter()
                .position(|e| e.value() == Some(ValueId(11)))
                .unwrap(),
        );
        f.toggle_expansion(later).unwrap();
        for expanded in [f.render(), f.zoom([BlockId(0)]).unwrap().render()] {
            let (before, after) = expanded.split_once("mxcsr = 0x3f80;").expect(&expanded);
            assert!(
                before.contains("%1: bv32 = read_reg<bv32>(mxcsr);")
                    && before.contains("%6: bv3 = rm(%1);"),
                "{expanded}"
            );
            assert!(
                !after.contains("mxcsr")
                    && after.contains("extract<13, bv1>(%1)")
                    && after.contains("extract<14, bv1>(%1)")
                    && after.contains("(%11, %6)"),
                "{expanded}"
            );
        }
        DecompVerifier::verify(&f).unwrap();
        f.toggle_expansion(later).unwrap();
        assert_eq!(f.render(), text);
    });
}

#[test]
fn same_block_rounding_capture_is_shared_and_reversible() {
    let fixture = Fixture::new(
        "fn @fma() -> (bv3, bv3) {
        entry: %m: bv32 = read_reg[23, bv32]
            %a: bv1 = extract[13, bv1] %m
            %b: bv1 = extract[14, bv1] %m
            %c: bv1 = xor %a, %b
            %d: bv2 = concat %c, %b
            %rm1: bv3 = concat 0:bv1, %d
            %rm2: bv3 = concat 0:bv1, %d
            ret %rm1, %rm2
    }",
    );
    fixture.with_prepared(MemoryContract::Normal, None, |input| {
        let mut f = decompile_report(input, ENTRY, &PseudoOptions::default(), None).unwrap();
        let listing = f.render();
        assert_eq!(listing.matches("rm(").count(), 1, "{listing}");
        let doc: Value = serde_json::from_str(&f.to_json().unwrap()).unwrap();
        let group = doc["functions"][0]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["fp_bookkeeping"]["kind"] == "rounding_mode")
            .unwrap();
        let id = ir_report::pseudo::ExprId(group["results"][0].as_u64().unwrap() as usize);
        f.toggle_expansion(id).unwrap();
        assert!(f.render().contains("concat"));
        f.toggle_expansion(id).unwrap();
        assert_eq!(f.render(), listing);
    });
}

#[test]
fn default_controls_across_blocks_and_compact_solver_status() {
    let fixture = Fixture::new(
        "fn @caller_mixed_abis() -> () {
        entry: %m: bv32 = read_reg[23, bv32]
            jump test
        test: %controls: bv32 = and %m, 0xffff9fc0:bv32
            %ok: bv1 = eq %controls, 0x1f80:bv32
            br_if %ok, done, bad
        bad: trap_exit[fp_control_state]
        done: ret
    }",
    );
    let (body_id, listing) = fixture.render_with_body_id(
        &PseudoOptions::default(),
        MemoryContract::Normal,
        None,
        None,
    );
    assert!(listing.contains("require_default_mxcsr()"), "{listing}");
    let scope = "canonical; bounded SMT: sites=16, per_site=limited";
    let proofs = BTreeMap::from([(
        ENTRY,
        FunctionProofs {
            subject_entry: Some(ENTRY),
            body_id: Some(body_id),
            authority: ProofAuthority {
                run: Some(ProofRun::Complete),
                ..ProofAuthority::sat_smt(
                    Some(scope.into()),
                    ProofCompleteness::Partial,
                    vec!["default-mxcsr".into()],
                )
            },
            constants: BTreeMap::new(),
            branches: vec![format!(
                "sat-smt pruned: branch @0x1001 unreachable (UNSAT under {scope})"
            )],
            site_receipts: Vec::new(),
        },
    )]);
    let opts = PseudoOptions {
        proofs: Some(&proofs),
        ..Default::default()
    };
    let (_, listing) = fixture.render_with_body_id(&opts, MemoryContract::Normal, None, None);
    assert!(
        listing.contains(
            "SMT: run complete; coverage partial; conditional: default-mxcsr; 1 branch pruned"
        ),
        "{listing}"
    );
    for old in [
        "--pseudo-strict",
        "--verbose",
        "per_site=",
        "proof incomplete:",
    ] {
        assert!(!listing.contains(old), "{listing}");
    }
}

#[test]
fn automatic_strict_fallback_keeps_the_run_but_not_its_facts() {
    let fixture = Fixture::new(
        "fn @open() -> () {
        entry: trap[unimplemented]
            trap_exit[unimplemented]
    }",
    );
    fixture.with_prepared(MemoryContract::Normal, None, |input| {
        let baseline = decompile_report(input, ENTRY, &PseudoOptions::default(), None).unwrap();
        let scope = "skipped: open control flow";
        let mut proofs = BTreeMap::from([(
            ENTRY,
            FunctionProofs {
                subject_entry: Some(ENTRY),
                body_id: input.functions.body_id(&ENTRY),
                authority: ProofAuthority {
                    run: Some(ProofRun::Skipped),
                    ..ProofAuthority::sat_smt(Some(scope.into()), ProofCompleteness::Partial, vec![])
                },
                branches: vec!["must not be applied".into()],
                ..Default::default()
            },
        )]);
        let opts = PseudoOptions {
            proofs: Some(&proofs),
            ..Default::default()
        };
        let f = decompile_report(input, ENTRY, &opts, None).unwrap();
        DecompVerifier::verify(&f).unwrap();
        assert!(f.strict());
        assert_eq!(f.render(), baseline.render());
        assert_eq!(f.proof_status().label(), "Incomplete");
        let default = render_pseudo_json_to_string(input, &opts, None).unwrap();
        let mut pretty = Vec::new();
        render_pseudo_json_pretty(&mut pretty, input, &opts, None).unwrap();
        assert_eq!(default.as_bytes(), pretty);
        assert!(default.lines().count() > 1);
        let mut compact = Vec::new();
        render_pseudo_json_compact(&mut compact, input, &opts, None).unwrap();
        assert_eq!(std::str::from_utf8(&compact).unwrap().lines().count(), 1);
        assert_eq!(
            serde_json::from_slice::<Value>(&compact).unwrap(),
            serde_json::from_str::<Value>(&default).unwrap()
        );
        for projection in [
            default,
            f.to_json().unwrap(),
            f.zoom([BlockId(0)]).unwrap().to_json().unwrap(),
        ] {
            let doc: Value = serde_json::from_str(&projection).unwrap();
            let proof = &doc["functions"][0]["proof"];
            assert_eq!(proof["status"], "Incomplete");
            assert_eq!(proof["run"], "skipped");
            assert_eq!(proof["scope"], scope);
            assert!(!projection.contains("must not be applied"));
        }
        let explicit = PseudoOptions { strict: true, ..opts };
        assert_eq!(
            decompile_report(input, ENTRY, &explicit, None).unwrap().proof_status().label(),
            "Unattempted"
        );
        proofs.get_mut(&ENTRY).unwrap().body_id = None;
        let stale = PseudoOptions { proofs: Some(&proofs), ..Default::default() };
        assert_eq!(
            decompile_report(input, ENTRY, &stale, None).unwrap().proof_status().label(),
            "Unattempted"
        );
    });
}

#[test]
fn report_registers_include_indexed_inputs_with_no_register_instruction() {
    let fixture = Fixture::new(
        "fn @caller() -> () {
        entry: call 0:bv32, 0x2000:bv64, done
        done: ret
        }",
    );
    let mut callee = PublishedSummary::fixture();
    callee.edit_identity().entry = CALLEE.into();
    callee.edit_local().inputs = vec![2];
    callee.edit_local().direct_inputs = vec![2];
    callee.edit_joined().indirect_sites = Some(vec![]);
    let index = observer_index(vec![callee]);
    fixture.with_prepared(MemoryContract::Normal, Some(&index), |input| {
        let doc = render_pseudo_json_to_string(input, &PseudoOptions::default(), None).unwrap();
        let json: Value = serde_json::from_str(&doc).unwrap();
        let f = &json["functions"][0];
        assert!(f["params"].as_array().unwrap().iter().any(|r| r["reg_id"] == 2), "{doc}");
        assert_eq!(f["registers"]["2"], "rdx");
    });
}

#[test]
fn structured_capabilities_and_consistent_big_endian_access() {
    let fixture = Fixture::new(
        "fn @access() -> (bv32, bv64) {
        entry: %p: bv64 = read_reg[1, bv64]
            %n: bv64 = mul %p, 5:bv64
            %w: bv32 = read_mem[bv32, be, align=4] %p
            ret %w, %n
    }",
    );
    fixture.with_prepared(MemoryContract::Normal, None, |input| {
        let mut bytes = Vec::new();
        render_pseudo_json_compact(&mut bytes, input, &PseudoOptions::default(), None).unwrap();
        let doc: Value = serde_json::from_slice(&bytes).unwrap();
        let f = &doc["functions"][0];
        let caps = &f["capabilities"];
        for lane in ["inputs", "outputs"].iter().flat_map(|&key| caps[key].as_array().unwrap()) {
            assert!(f["registers"][lane["register"].to_string()].is_string(), "{lane}");
        }
        assert!(
            caps["inputs"][0]["evidence"].is_array() && caps["inputs"][0]["tags"].is_array(),
            "{caps}"
        );
        assert!(caps.get("rendered").is_none());
        let access = f["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|r| r["access"].is_object())
            .unwrap();
        assert_eq!(access["access"]["endian"], "Big");
        assert_eq!(access["operation"]["endian"], "Big");
        assert!(
            !render_pseudo_to_string(input, &PseudoOptions::default(), None)
                .unwrap()
                .contains("mixed_evidence:")
        );
    });
}
