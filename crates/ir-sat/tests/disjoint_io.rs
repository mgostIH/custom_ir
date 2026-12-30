#![forbid(unsafe_code)]

use arch_common::{abi::SYSV, registers::x86};
use ir_analysis::transition::analyze_transitions;
use ir_core::{ast::Function, text::parse};
use ir_passes::ReadOnlyImage;
use ir_sat::{
    compare::{
        Contract, DisjointIoDomain, IoDifferential, IoFill, IoObservation, IoPlacement,
        IoSearchLimits, Proof, Side, StreamSchedule, Verdict, compare, compare_stream,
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
