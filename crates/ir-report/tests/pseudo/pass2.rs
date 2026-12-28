use super::*;
use ir_core::observation::{HostBus, ObservationContract};
use ir_report::{
    dossier::ImageMapping,
    pseudo::{
        DecompVerifier, FunctionProofs, ProofAuthority, ProofCompleteness, decompile_report,
        render_pseudo_json_compact,
    },
};
use serde_json::Value;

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
        let verified =
            ir_passes::VerifiedBody::new(parse(source).unwrap(), Provenance::new(), &contract)
                .unwrap();
        let owner = ir_analysis::body::CanonicalBody::standalone(ENTRY, verified);
        let discovery = Discovery::single(Arc::new(owner));
        let module = ir_analysis::view::PreparedModule::canonical_entry(&discovery, ENTRY).unwrap();
        let abi = &arch_common::abi::WIN64;
        let frame = FrameContract::AbiPrivateLocals;
        let analysis = module.analyze(abi, 1000, frame, FIXTURE_READONLY).unwrap();
        let mappings = [ImageMapping {
            guest: address(0x3000),
            file_offset: 0,
            len: 8,
        }];
        let input = Input {
            module: "pool",
            isa: "x86",
            abi_name: abi.name,
            abi,
            image: Image {
                origin: "loader",
                digest: Some(DIGEST),
                placement: ir_index::ImagePlacement::Pe32Plus {
                    load_base: 0x1000,
                    loader: ir_index::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
                },
                readonly_contract: if bound {
                    ReadonlyContract::LoadBound
                } else {
                    ReadonlyContract::Supplied
                },
                mappings: &mappings,
                readonly: FIXTURE_READONLY,
            },
            discovery: &discovery,
            view: IrView::Canonical,
            functions: &module,
            provenance: &module,
            analysis: &analysis,
            memory,
            frame,
            limits: Limits::default(),
            supplements: Supplements::default(),
        };
        let opts = PseudoOptions {
            strict,
            assume_unobserved_immutable_reads: assume,
            ..Default::default()
        };
        let f = decompile_report(&input, ENTRY, &opts, None).unwrap();
        DecompVerifier::verify(&f).unwrap();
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
        let show = |strict| {
            Fixture::new(&source).render_abi(
                &PseudoOptions {
                    strict,
                    ..Default::default()
                },
                MemoryContract::Normal,
                None,
                None,
                (FrameContract::AbiPrivateLocals, &arch_common::abi::AAPCS),
            )
        };
        let listing = show(false);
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
        assert!(show(true).contains("jump_indirect"));
        let via_reg = source.replace("%bit: bv1 = extract[0, bv1] %raw",
            &format!("%bx: bv32 = read_reg[{carrier}, bv32]\n                %bit: bv1 = extract[0, bv1] %bx"))
            .replace("and %raw, %mask", "and %bx, %mask");
        let through = Fixture::new(&via_reg).render_abi(
            &PseudoOptions::default(),
            MemoryContract::Normal,
            None,
            None,
            (FrameContract::AbiPrivateLocals, &arch_common::abi::AAPCS),
        );
        assert!(
            through.contains("return_state") && !through.contains(&format!("r{carrier} = local_")),
            "{through}"
        );
    }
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
    let scope = "Canonical; bounded SMT: sites=16, per_site=limited; outcome=Complete";
    let proofs = BTreeMap::from([(
        ENTRY,
        FunctionProofs {
            subject_entry: Some(ENTRY),
            body_id: Some(body_id),
            authority: ProofAuthority::sat_smt(
                Some(scope.into()),
                ProofCompleteness::Partial,
                vec!["default-mxcsr".into()],
            ),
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
