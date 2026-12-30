#![forbid(unsafe_code)]

use arch_common::{abi::SYSV, registers::x86};
use ir_analysis::transition::analyze_transitions;
use ir_core::{
    ast::{Function, Width},
    text::parse,
};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    compare::{
        Contract, DisjointIoDomain, IoDifferential, IoFill, IoObservation, IoPlacement,
        IoSearchLimits, Proof, Side, StreamSchedule, Table, Verdict, compare, compare_stream,
    },
    discovery::{AffineFamily, Algebra, CandidateKey, Compatibility, HypothesisFamily, WordWidth},
    equiv::RamLimits,
    receipt::Termination,
};

const RETURN: &str = "
    %sp:bv64 = read_reg[4,bv64]
    %pc:bv64 = read_mem[bv64, le, align=1] %sp
    %next:bv64 = add %sp, 8:bv64
    write_reg[4,bv64] %next
    indirect_jump 0:bv32, %pc";

fn body(code: &str) -> Function {
    parse(&format!(
        "fn @subject() -> () {{ entry:
        %in:bv64 = read_reg[7,bv64]
        %len:bv64 = read_reg[6,bv64]
        %out:bv64 = read_reg[2,bv64]
        {code}
        {RETURN}
    }}"
    ))
    .expect("valid synthetic IR")
}

fn contract(min: u64, max: Option<u64>) -> Contract<'static> {
    Contract {
        disjoint_io: Some(DisjointIoDomain::new(min, max).expect("length interval")),
        ..Default::default()
    }
}

fn placement() -> IoPlacement {
    IoPlacement {
        input: 0x2000,
        output: 0x4000,
        stack_pointer: [0x8008, 0xa008],
        return_pc: [0x1010, 0x1110],
    }
}

#[test]
fn normalized_domain_and_occupied_spans() {
    let d = DisjointIoDomain::new(0, None).expect("all lengths");
    assert_eq!(
        [d.input_pointer(), d.input_length(), d.output_pointer()],
        SYSV.args[..3]
    );
    assert_eq!(d.stack_pointer(), x86::RSP);
    assert_eq!(
        d.observation(),
        IoObservation {
            result: SYSV.results[0],
            output_bytes: 64
        }
    );
    assert_eq!(DisjointIoDomain::TERMINATION, Termination::Total);
    assert!(d.admits_length(1 << 40) && d.max_len().is_none());
    assert!(DisjointIoDomain::new(2, Some(1)).is_err());
    assert!(
        d.with_observation(IoObservation {
            result: SYSV.results[0],
            output_bytes: 65
        })
        .is_err()
    );
    let bounded = DisjointIoDomain::new(2, Some(4)).expect("bounded lengths");
    let sides = Default::default();
    for n in 0..=5 {
        assert_eq!(
            placement().validate(bounded, n, &sides).is_ok(),
            (2..=4).contains(&n)
        );
    }
    let p = placement();
    let empty = IoPlacement {
        input: p.output + 9,
        ..p
    };
    assert!(empty.validate(d, 0, &sides).is_ok());
    assert!(empty.validate(d, 1, &sides).is_err());
    for invalid in [
        IoPlacement {
            input: p.output - 1,
            ..p
        },
        IoPlacement {
            output: p.stack_pointer[1] - 8,
            ..p
        },
        IoPlacement {
            input: u64::MAX,
            ..p
        },
        IoPlacement {
            output: u64::MAX - 16,
            ..p
        },
        IoPlacement {
            input: (1 << 47) - 1,
            ..p
        },
        IoPlacement {
            stack_pointer: [0x8008; 2],
            ..p
        },
        IoPlacement {
            return_pc: [1 << 47, 0],
            ..p
        },
        IoPlacement {
            stack_pointer: [0x8000, 0xa008],
            ..p
        },
    ] {
        assert!(invalid.validate(d, 2, &sides).is_err(), "{invalid:?}");
    }
}

#[test]
fn independent_images_and_private_scratch_with_early_returns() {
    let ranges = [(4096, [3, 5].as_slice())];
    let other = [(4096, [7, 3].as_slice())];
    let a = ReadOnlyImage::new(&ranges).expect("immutable image");
    let b = ReadOnlyImage::new(&other).expect("second image");
    let c = Contract {
        sides: [&a, &b].map(|img| Side {
            image: img.into(),
            table: None,
        }),
        disjoint_io: Some(DisjointIoDomain::new(0, None).expect("all lengths")),
        ..Default::default()
    };
    let subject = |base, depth| {
        body(&format!(
            "
        %empty:bv1 = eq %len, 0:bv64
        br_if %empty, done, nonempty
    nonempty:
        %v:bv8 = read_mem[bv8, le, align=1] {base}:bv64
        %top:bv64 = read_reg[4,bv64]
        %tmp:bv64 = sub %top, {depth}:bv64
        write_mem[bv8, le, align=1] %tmp, %v
        %saved:bv8 = read_mem[bv8, le, align=1] %tmp
        write_mem[bv8, le, align=1] %out, %saved
        jump done
    done:
        write_reg[0,bv64] %len"
        ))
    };
    let left = subject(4096, 1);
    let right = subject(4097, 9);
    let wrong = subject(4096, 9);
    let check = |right| compare(&left, right, &c, RamLimits::default());
    let verdict = check(&right);
    assert!(
        matches!(verdict, Verdict::Equivalent(Proof::Complete)),
        "{verdict:?}"
    );
    let verdict = check(&wrong);
    assert!(
        matches!(&verdict, Verdict::Divergent(d) if d.first == "out[0]" && d.replay.io_placement.is_some()),
        "{verdict:?}"
    );
    let run = IoDifferential::new([&left, &wrong], &c, placement()).expect("comparable bodies");
    assert!(!run.replay(&[], 50).expect("empty run").refutes());
    assert!(run.replay(&[1], 50).expect("nonempty run").robust(3));
    assert!(
        IoDifferential::new(
            [&left, &right],
            &c,
            IoPlacement {
                output: 4096,
                ..placement()
            }
        )
        .is_err()
    );
}

#[test]
fn differential_rejects_mismatched_entry_widths_before_execution() {
    let f = body("");
    let mut c = contract(0, None);
    c.entry_widths.insert(SYSV.args[0], Width::B32);
    assert!(IoDifferential::new([&f; 2], &c, placement()).is_err());
    c.entry_widths.clear();
    // Even an unused entry cell must have its ABI width.
    c.entry_widths.insert(x86::MXCSR, Width::B64);
    assert!(IoDifferential::new([&f; 2], &c, placement()).is_err());
    c.entry_widths.insert(x86::MXCSR, Width::B32);
    let runner = IoDifferential::new([&f; 2], &c, placement()).expect("ABI width");
    assert!(
        runner
            .replay(&[], 50)
            .expect("empty run")
            .trials
            .iter()
            .all(Result::is_ok)
    );
}

#[test]
fn mxcsr_status_is_volatile_but_control_changes_invalidate_both_return_checks() {
    let c = contract(0, Some(0));
    let identity = body("");
    for (mask, valid) in [
        (0x3f, true),
        (0x40, false),
        (0x2000, false),
        (0x8000, false),
    ] {
        let changed = body(&format!(
            "%old:bv32 = read_reg[23,bv32]
             %new:bv32 = xor %old, {mask}:bv32
             write_reg[23,bv32] %new"
        ));
        let verdict = compare(&changed, &identity, &c, RamLimits::default());
        if valid {
            assert!(matches!(verdict, Verdict::Equivalent(_)), "{verdict:?}");
        } else {
            assert!(matches!(verdict, Verdict::Unknown { .. }), "{verdict:?}");
        }
        let runner = IoDifferential::new([&identity, &changed], &c, placement()).expect("I/O pair");
        let replay = runner.replay(&[], 50).expect("valid placement");
        assert!(!replay.refutes());
        for trial in replay.trials {
            assert_eq!(trial.is_ok(), valid, "mask {mask:#x}: {trial:?}");
        }
    }
}

#[test]
fn faults_are_not_premises_and_hidden_output_is_not_observed() {
    let mut c = contract(1, Some(1));
    for code in [
        "write_mem[bv8, le, align=1] %in, 1:bv8",
        "%v:bv16 = read_mem[bv16, le, align=1] %in",
        "%at:bv64 = add %out, 63:bv64\nwrite_mem[bv16, le, align=1] %at, 0:bv16",
        "%at:bv64 = read_reg[4,bv64]\nwrite_mem[bv8, le, align=1] %at, 1:bv8",
        "write_reg[3,bv64] 0:bv64",
        "write_reg[24,bv1] 1:bv1",
    ] {
        let f = body(code);
        let verdict = compare(&f, &f, &c, RamLimits::default());
        assert!(
            matches!(verdict, Verdict::Unknown { .. }),
            "{code}: {verdict:?}"
        );
    }
    let left = body("%at:bv64 = add %out, 63:bv64\nwrite_mem[bv8, le, align=1] %at, 9:bv8");
    let right = body("");
    let verdict = compare(&left, &right, &c, RamLimits::default());
    assert!(
        matches!(&verdict, Verdict::Divergent(d) if d.first == "out[63]"),
        "{verdict:?}"
    );
    c.disjoint_io = Some(
        c.disjoint_io
            .expect("I/O mode")
            .with_observation(IoObservation {
                output_bytes: 63,
                ..Default::default()
            })
            .expect("shorter prefix"),
    );
    let verdict = compare(&left, &right, &c, RamLimits::default());
    assert!(matches!(verdict, Verdict::Equivalent(_)), "{verdict:?}");
    assert!(
        !IoDifferential::new([&left, &right], &c, placement())
            .expect("comparable bodies")
            .replay(&[1], 50)
            .expect("projected output")
            .refutes()
    );
}

#[test]
fn ranked_bulk_and_tail_couple_early_exits_without_a_length_cap() {
    let ranges = [(4096, [10, 11].as_slice())];
    let other = [(4096, [12, 10].as_slice())];
    let a = ReadOnlyImage::new(&ranges).expect("immutable image");
    let b = ReadOnlyImage::new(&other).expect("second image");
    let c = Contract {
        sides: [&a, &b].map(|img| Side {
            image: img.into(),
            table: None,
        }),
        disjoint_io: Some(DisjointIoDomain::new(0, None).expect("all lengths")),
        ..Default::default()
    };
    let subject = |wide| {
        let entry = if wide {
            "%small:bv1 = ult %len, 2:bv64\n br_if %small, tail, bulk"
        } else {
            "jump tail"
        };
        let bulk = if wide {
            "
        bulk:
            %bp:bv64 = read_reg[7,bv64]
            %bn:bv64 = read_reg[6,bv64]
            %pair:bv16 = read_mem[bv16, le, align=1] %bp
            %lo:bv8 = trunc[bv8] %pair
            %hi:bv8 = extract[8,bv8] %pair
            %first:bv1 = eq %lo, 0:bv8
            %second:bv1 = eq %hi, 0:bv8
            %either:bv1 = or %first, %second
            br_if %either, early, advance
        advance:
            %bp2:bv64 = add %bp, 2:bv64
            %bn2:bv64 = sub %bn, 2:bv64
            write_reg[7,bv64] %bp2
            write_reg[6,bv64] %bn2
            %last:bv1 = ult %bn2, 2:bv64
            br_if %last, tail, bulk"
        } else {
            ""
        };
        let address = if wide { 4097 } else { 4096 };
        body(&format!(
            "{entry} {bulk}
        tail:
            %n:bv64 = read_reg[6,bv64]
            %empty:bv1 = eq %n, 0:bv64
            br_if %empty, normal, read
        read:
            %p:bv64 = read_reg[7,bv64]
            %v:bv8 = read_mem[bv8, le, align=1] %p
            %stop:bv1 = eq %v, 0:bv8
            br_if %stop, early, step
        step:
            %p2:bv64 = add %p, 1:bv64
            %n2:bv64 = sub %n, 1:bv64
            write_reg[7,bv64] %p2
            write_reg[6,bv64] %n2
            jump tail
        normal:
            write_reg[0,bv64] 0:bv64
            jump done
        early:
            %dst:bv64 = read_reg[2,bv64]
            %table:bv8 = read_mem[bv8, le, align=1] {address}:bv64
            write_mem[bv8, le, align=1] %dst, %table
            write_reg[0,bv64] 1:bv64
            jump done
        done:"
        ))
    };
    let schedule = StreamSchedule {
        cursor: SYSV.args[0],
        remaining: SYSV.args[1],
        carried: Default::default(),
        width: 2,
    };
    let (verdict, _) = compare_stream(
        &subject(false),
        &subject(true),
        &c,
        &schedule,
        RamLimits::default(),
    );
    assert!(
        matches!(verdict, Verdict::Equivalent(Proof::PhasedLockstep { .. })),
        "{verdict:?}"
    );
}

#[test]
fn checked_effects_cover_every_original_access_and_reject_unmodeled_effects() {
    let ranges = [(4096, [7; 256].as_slice())];
    let image = ReadOnlyImage::new(&ranges).expect("immutable image");
    let side = Side {
        image: (&image).into(),
        table: None,
    };
    let family = || AffineFamily {
        key: CandidateKey(1),
        width: WordWidth::new(8).expect("byte"),
        algebra: Algebra::Gf2,
        region: |_| true,
        evaluate: |x| x,
    };
    let f = |extra: &str| {
        body(&format!(
            "jump header
        header:
            %input:bv8 = read_mem[bv8, le, align=1] %in
            %index:bv64 = zext[bv64] %input
            %address:bv64 = add %index, 4096:bv64
            %value:bv8 = read_mem[bv8, le, align=1] %address
            %stack:bv64 = read_reg[4,bv64]
            %temp:bv64 = sub %stack, 8:bv64
            write_mem[bv8, le, align=1] %temp, %value
            write_mem[bv8, le, align=1] %out, %input
            {extra}
            %end:bv1 = eq %input, 0:bv8
            br_if %end, done, header
        done:"
        ))
    };
    let domain = DisjointIoDomain::new(1, None).expect("nonempty input");
    let valid = f("");
    let analyze = |f: &Function| {
        analyze_transitions(f, None, None)
            .expect("analyzable transition")
            .candidates
            .remove(0)
    };
    let t = analyze(&valid);
    assert_eq!(family().compatible(&t), Compatibility::NonScalarEffects);
    let checked = family()
        .with_io_effects(&t, &valid, domain, &side)
        .expect("authorized accesses");
    assert_eq!(checked.compatible(&t), Compatibility::Compatible);
    assert!(
        family()
            .with_io_effects(&t, &valid, domain, &Side::default())
            .is_err()
    );
    for code in [
        "write_mem[bv8, le, align=1] %in, %value",
        "write_mem[bv8, le, align=1] %address, %input",
        "write_mem[bv8, le, align=1] %len, %input",
        "device_write[2,bv8] %input",
        "%host:bv8 = read_input[1,bv8]",
        "trap[2]",
        "write_reg[2,bv64] %in",
    ] {
        let bad = f(code);
        let t = analyze(&bad);
        assert!(
            family().with_io_effects(&t, &bad, domain, &side).is_err(),
            "{code}"
        );
        assert_ne!(checked.compatible(&t), Compatibility::Compatible);
    }
}

fn checked_loop(prefix: &str, action: &str, domain: DisjointIoDomain) -> Compatibility {
    let function = body(&format!(
        "{prefix}
        jump preheader
    preheader:
        jump head
    head:
        %source:bv64 = read_reg[7,bv64]
        %destination:bv64 = read_reg[2,bv64]
        {action}
        %done:bv1 = eq %len, 0:bv64
        br_if %done, end, head
    end:"
    ));
    let transition = analyze_transitions(&function, None, None)
        .expect("analyzable region")
        .candidates
        .remove(0);
    let family = AffineFamily {
        key: CandidateKey(1),
        width: WordWidth::new(8).expect("byte"),
        algebra: Algebra::Gf2,
        region: |_| true,
        evaluate: |x| x,
    };
    match family.with_io_effects(&transition, &function, domain, &Side::default()) {
        Ok(bound) => bound.compatible(&transition),
        Err(reason) => reason,
    }
}

#[test]
fn effect_bounds_must_hold_at_the_shortest_input() {
    let offset = "%p:bv64 = add %source, 3:bv64\n%v:bv8 = read_mem[bv8, le, align=1] %p";
    let wide = "%v:bv16 = read_mem[bv16, le, align=1] %source";
    for max in [None, Some(4)] {
        let d = DisjointIoDomain::new(1, max).expect("variable length");
        for read in [offset, wide] {
            assert_eq!(checked_loop("", read, d), Compatibility::NonScalarEffects);
        }
        let d = DisjointIoDomain::new(4, max).expect("minimum four");
        assert_eq!(checked_loop("", offset, d), Compatibility::Compatible);
    }
}

#[test]
fn register_roles_do_not_survive_pointer_rebinding_before_or_inside_a_loop() {
    let d = DisjointIoDomain::new(1, None).expect("one byte");
    let store = "write_mem[bv8, le, align=1] %destination, 1:bv8";
    assert_eq!(
        checked_loop("write_reg[0,bv64] %in", store, d),
        Compatibility::Compatible
    );
    for write in [
        "write_reg[2,bv64] %in",
        "write_reg[7,bv64] %out",
        "write_reg[4,bv64] %in",
    ] {
        assert_eq!(
            checked_loop(write, store, d),
            Compatibility::NonScalarEffects
        );
        assert_eq!(
            checked_loop("", &format!("{write}\n{store}"), d),
            Compatibility::NonScalarEffects
        );
    }
}

#[test]
fn implicit_prefix_clobbers_cannot_authorize_an_output_store() {
    let d = DisjointIoDomain::new(1, None).expect("one byte");
    let store = "write_mem[bv8, le, align=1] %destination, 1:bv8";
    for prefix in [
        "barrier[fence]",
        "%v:bv8 = device_read[1,bv8]",
        "device_write[1,bv8] 0:bv8",
        "%v:bv8 = havoc[bv8]",
    ] {
        assert_eq!(
            checked_loop(prefix, store, d),
            Compatibility::NonScalarEffects,
            "{prefix}"
        );
    }
    assert_eq!(
        checked_loop("%flags:bv16 = read_input[0,bv16]", store, d),
        Compatibility::Compatible
    );
}

#[test]
fn only_the_modeled_flag_draw_is_allowed_in_an_effect_checked_loop() {
    let d = DisjointIoDomain::new(1, None).expect("one byte");
    let flags = "%flags:bv16 = read_input[0,bv16]";
    assert_eq!(checked_loop("", flags, d), Compatibility::Compatible);
    for opaque in [
        "%a:bv16 = read_input[1,bv16]",
        "%b:bv8 = read_input[0,bv8]",
        "trap[2]",
        "device_write[1,bv8] 0:bv8",
    ] {
        assert_eq!(
            checked_loop("", &format!("{flags}\n{opaque}"), d),
            Compatibility::OpaqueEffects
        );
    }
}

#[test]
fn masked_missing_store_needs_more_than_one_fill() {
    let store =
        body("%x:bv8 = read_mem[bv8, le, align=1] %in\nwrite_mem[bv8, le, align=1] %out, %x");
    let omitted = body("");
    let c = contract(1, None);
    let run = IoDifferential::new([&store, &omitted], &c, placement()).expect("store pair");
    let replay = run.replay(&[0xa5], 30).expect("masked run");
    assert_eq!(
        replay.divergent_fills().collect::<Vec<_>>(),
        [IoFill::FiveA, IoFill::Ascending]
    );
    assert!(replay.refutes() && replay.robust(2) && !replay.robust(3));
    let only_one = body(
        "%old:bv8 = read_mem[bv8, le, align=1] %out\n%zero:bv1 = eq %old, 0:bv8\n br_if %zero, set, end\nset:\n write_mem[bv8, le, align=1] %out, 1:bv8\n jump end\nend:",
    );
    let replay = IoDifferential::new([&only_one, &omitted], &c, placement())
        .expect("conditional store pair")
        .replay(&[1], 30)
        .expect("conditional run");
    assert!(replay.refutes() && !replay.robust(2));
}

fn limits() -> IoSearchLimits {
    IoSearchLimits {
        max_cases: 32,
        max_input_len: 20,
        steps_per_run: 200,
        max_branch_runs: 20,
    }
}

#[test]
fn solver_flips_a_multibyte_gate_then_replays_from_entry() {
    let left = body("write_reg[0,bv64] 0:bv64");
    let right = body(
        "%x:bv16 = read_mem[bv16, le, align=1] %in
        %y:bv16 = xor %x, 0x5421:bv16
        %gate:bv1 = eq %y, 0x1234:bv16
        br_if %gate, bad, normal
    bad:
        write_reg[0,bv64] 0x100000000:bv64
        jump done
    normal:
        write_reg[0,bv64] 0:bv64
        jump done
    done:",
    );
    let c = contract(2, Some(2));
    let runner = IoDifferential::new([&left, &right], &c, placement()).expect("branch pair");
    let report = runner.falsify(&[vec![1, 2]], limits());
    assert!(report.guided_cases > 0, "{report:?}");
    let witness = report.witness.expect("guided counterexample");
    assert_eq!(witness.input, (0x5421u16 ^ 0x1234).to_le_bytes());
    assert!(witness.replay.robust(3));
    assert!(runner.replay(&witness.input, 40).expect("replay").refutes());
}

#[test]
fn symbolic_lookups_use_each_sides_immutable_image_or_table() {
    let lookup = body(
        "%byte:bv8 = read_mem[bv8, le, align=1] %in
         %idx:bv64 = zext[bv64] %byte
         %addr:bv64 = add %idx, 4096:bv64
         %value:bv8 = read_mem[bv8, le, align=1] %addr
         %hit:bv1 = eq %value, 1:bv8
         br_if %hit, yes, no
     yes:
         write_reg[0,bv64] 1:bv64
         jump done
     no:
         write_reg[0,bv64] 0:bv64
         jump done
     done:",
    );
    for selected in 0..2 {
        let mut bytes = [[0u8; 256]; 2];
        bytes[selected][37] = 1;
        let ranges = [(4096, bytes[0].as_slice())];
        let image = ReadOnlyImage::new(&ranges).expect("image");
        let c = Contract {
            sides: [
                Side {
                    image: (&image).into(),
                    table: None,
                },
                Side {
                    table: Some(Table {
                        base: 4096,
                        bytes: bytes[1].to_vec(),
                    }),
                    ..Default::default()
                },
            ],
            disjoint_io: Some(DisjointIoDomain::new(1, Some(1)).expect("one byte")),
            ..Default::default()
        };
        let runner = IoDifferential::new([&lookup; 2], &c, placement()).expect("table pair");
        let report = runner.falsify(
            &[vec![0]],
            IoSearchLimits {
                max_cases: 2,
                ..limits()
            },
        );
        assert_eq!(report.guided_cases, 1, "{report:?}");
        let witness = report.witness.expect("symbolic table index");
        assert_eq!(witness.input, [37]);
        assert!(witness.replay.robust(3));
    }
}

#[test]
fn guided_proposals_are_bounded_before_queue_admission() {
    let mut code = String::from(
        "%x:bv8 = read_mem[bv8, le, align=1] %in
        %always:bv1 = eq %len, 1:bv64
        br_if %always, check1, done\n",
    );
    for value in 1..=16 {
        code.push_str(&format!(
            "check{value}:\n%gate{value}:bv1 = eq %x, {value}:bv8\nbr_if %gate{value}, done, check{}\n",
            value + 1
        ));
    }
    code.push_str("check17: jump done\ndone:");
    let branches = body(&code);
    let c = contract(1, Some(1));
    let runner = IoDifferential::new([&branches; 2], &c, placement()).expect("branch pair");
    for slots in [0, 1, 3, 16] {
        let report = runner.falsify(
            &[vec![0]],
            IoSearchLimits {
                max_cases: slots + 1,
                max_branch_runs: 1,
                ..limits()
            },
        );
        assert_eq!(report.branch_proposals, slots, "{report:?}");
        assert_eq!(report.guided_cases, slots, "{report:?}");
        assert_eq!(report.cases, slots + 1);
    }
}

#[test]
fn boundary_probes_cover_off_by_one_signedness_and_ignored_tail() {
    let zero = body("write_reg[0,bv64] 0:bv64");
    let c = contract(3, None);
    for (code, len) in [
        ("%wrong:bv1 = eq %len, 4:bv64", 4),
        (
            "%i:bv64 = sub %len, 1:bv64\n%p:bv64 = add %in, %i\n%tail:bv8 = read_mem[bv8, le, align=1] %p\n%wrong:bv1 = slt %tail, 0:bv8",
            3,
        ),
        (
            "%i:bv64 = sub %len, 1:bv64\n%p:bv64 = add %in, %i\n%tail:bv8 = read_mem[bv8, le, align=1] %p\n%wrong:bv1 = ne %tail, 0:bv8",
            3,
        ),
    ] {
        let changed = body(&format!(
            "{code}\n%x:bv64 = zext[bv64] %wrong\nwrite_reg[0,bv64] %x"
        ));
        let report = IoDifferential::new([&zero, &changed], &c, placement())
            .expect("boundary pair")
            .falsify(&[], limits());
        assert_eq!(
            report.witness.expect("boundary counterexample").input.len(),
            len
        );
    }
}

#[test]
fn faults_traps_timeouts_and_invalid_returns_never_become_witnesses() {
    let valid = body("");
    let c = contract(1, Some(1));
    for bad in [
        parse("fn @trap() -> () { entry: trap_exit[2] }").expect("trap"),
        parse("fn @loop() -> () { entry: jump again\nagain: jump again }").expect("loop"),
        parse("fn @bad() -> () { entry: ret }").expect("non-ABI return"),
        body("%x:bv16 = read_mem[bv16, le, align=1] %in"),
        body("write_mem[bv8, le, align=1] %in, 8:bv8"),
        body("write_reg[3,bv64] 9:bv64"),
    ] {
        let runner = IoDifferential::new([&valid, &bad], &c, placement()).expect("fault pair");
        let replay = runner.replay(&[1], 50).expect("valid placement");
        assert!(
            !replay.refutes() && replay.trials.iter().all(Result::is_err),
            "{replay:?}"
        );
        let report = runner.falsify(&[], limits());
        assert!(
            report.witness.is_none()
                && report.invalid_trials == 3 * report.cases
                && report.first_failure.is_some()
        );
    }
}
