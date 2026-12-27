use ir_sat::spec::{
    Case, Certificate, DifferentialOptions, ExactLimits, HoudiniOptions, Obligation, StepReplay,
    Verdict, differential, differential_with_register_cases, exact, replay, synthesize,
};

use super::*;

fn fixture_case(contract: &Contract) -> Case {
    Case {
        registers: contract
            .registers
            .iter()
            .map(|(&reg, init)| {
                let bits = match init {
                    WordInit::Full(width) => Bits::from_u64(*width, 0),
                    WordInit::Fixed(bits) => bits.clone(),
                    WordInit::Range { lo, .. } => lo.clone(),
                };
                (reg, bits)
            })
            .collect(),
        memory: contract
            .regions
            .iter()
            .map(|region| region.bytes.iter().map(|byte| byte.value).collect())
            .collect(),
    }
}

fn region_at<'a>(case: &'a mut Case, contract: &Contract, base: u64) -> &'a mut [u8] {
    let index = contract
        .regions
        .iter()
        .position(|region| region.absolute_base().ok() == Some(base))
        .expect("region base");
    &mut case.memory[index]
}

#[test]
fn camera_proofs_and_one_bit_mutants_use_ordered_stores() -> Result<(), String> {
    for (name, addresses) in [
        ("GetCameraCoords", [OUT_X, OUT_Y]),
        ("SetCameraCoords", [SAVE, SAVE + 2]),
    ] {
        let Loaded {
            binary: guest,
            spec,
            contract,
            ..
        } = load(name, None, false, false, 4096, false)?;
        assert!(matches!(
            exact(&guest, &spec, &contract, ExactLimits::default())?,
            Verdict::ProvedEquivalent { .. }
        ));
        let mutant = text::parse(&Demo::named(name)?.spec_text(true, None)?)?;
        let Verdict::Counterexample(cex) =
            exact(&guest, &mutant, &contract, ExactLimits::default())?
        else {
            panic!("expected a concrete {name} counterexample");
        };
        let (binary, spec) = replay(&guest, &mutant, &contract, &cex.inputs, 32)?;
        assert_eq!((&binary, &spec), (&cex.binary_outputs, &cex.spec_outputs));
        assert_eq!(binary.stores.len(), 2);
        assert_eq!(spec.stores.len(), 2);
        for (index, ((actual, expected), address)) in binary
            .stores
            .iter()
            .zip(&spec.stores)
            .zip(addresses)
            .enumerate()
        {
            assert_eq!(actual.address, address);
            assert_eq!(expected.address, address);
            assert_eq!(actual.access, expected.access);
            assert_eq!(actual.access.width, Width::B16);
            assert_eq!(
                actual.value.low_u64() ^ expected.value.low_u64(),
                u64::from(index == 0)
            );
        }
        assert_eq!(binary.outputs[0].low_u64() ^ spec.outputs[0].low_u64(), 1);
        assert_eq!(binary.outputs[1], spec.outputs[1]);
    }
    Ok(())
}

#[test]
fn checksum_native_edges_and_off_by_one() -> Result<(), String> {
    let name = "CalculateChecksum";
    let Loaded {
        binary: guest,
        spec,
        contract,
        ..
    } = load(name, None, false, false, 4096, false)?;
    let options = DifferentialOptions {
        cases: 24,
        ..DifferentialOptions::default()
    };
    assert!(matches!(
        differential(&guest, &spec, &contract, options)?,
        Verdict::DifferentialPassed { cases: 24, .. }
    ));
    let mutant = text::parse(&Demo::named(name)?.spec_text(true, None)?)?;
    let Verdict::Counterexample(cex) = differential(&guest, &mutant, &contract, options)? else {
        panic!("expected an off-by-one checksum counterexample");
    };
    let (binary, spec_mutant) = replay(
        &guest,
        &mutant,
        &contract,
        &cex.inputs,
        options.block_budget,
    )?;
    assert_ne!(binary.outputs, spec_mutant.outputs);
    assert_eq!(
        (binary, spec_mutant),
        (cex.binary_outputs, cex.spec_outputs)
    );

    let mut case = fixture_case(&contract);
    for (i, byte) in region_at(&mut case, &contract, BUFFER)
        .iter_mut()
        .enumerate()
    {
        *byte = ((i * 197 + (i >> 3) * 29) % 251) as u8;
    }
    case.registers.insert(RegId(4), word(0xdead_beef));
    for length in [0, 1, 2, 3, 4, 5, 7, 8, 4093, 4094, 4095, 4096] {
        let words = region_at(&mut case, &contract, BUFFER)[..length]
            .as_chunks::<4>()
            .0;
        let sum = words.iter().fold(0u32, |acc, &bytes| {
            acc.wrapping_add(u32::from_le_bytes(bytes))
        });
        let folded = word(u64::from(sum.wrapping_add(sum >> 16) as u16));
        case.registers.insert(RegId(1), word(length as u64));
        let (binary, spec) = replay(&guest, &spec, &contract, &case, options.block_budget)?;
        assert_eq!(binary, spec, "length {length}");
        assert_eq!(binary.outputs, [folded], "length {length}");
        assert!(binary.stores.is_empty(), "private stack is not observed");
        let expected: Vec<_> = contract
            .preserved
            .iter()
            .map(|reg| case.registers[reg].clone())
            .collect();
        assert_eq!(binary.preserved, expected);
    }
    Ok(())
}

#[test]
fn search_aligned_proof_is_not_vacuous_and_odd_lift_has_witness() -> Result<(), String> {
    let name = "GetBackgroundEventAtPosition";
    let Loaded {
        binary: guest,
        spec,
        contract,
        ..
    } = load(name, None, false, true, 4096, false)?;
    assert!(matches!(
        exact(&guest, &spec, &contract, ExactLimits::default())?,
        Verdict::ProvedEquivalent { .. }
    ));
    let mut case = fixture_case(&contract);
    case.registers.insert(X, word(0x1234));
    case.registers.insert(Y, word(0x5678));
    case.registers.insert(ELEVATION, word(7));
    let table = region_at(&mut case, &contract, TABLE);
    table[..5].copy_from_slice(&[0x34, 0x12, 0x78, 0x56, 9]); // X/Y hit, elevation mismatch.
    table[12..17].copy_from_slice(&[0x34, 0x12, 0x78, 0x56, 0]); // Zero elevation matches.
    table[24..29].copy_from_slice(&[0x34, 0x12, 0x78, 0x56, 7]); // A later exact hit must not win.
    for (count, elevation, expected) in [(0, 7, 0), (1, 7, 0), (1, 9, TABLE), (3, 7, TABLE + 12)] {
        region_at(&mut case, &contract, EVENTS)[3] = count;
        case.registers.insert(ELEVATION, word(elevation));
        let (binary, spec) = replay(&guest, &spec, &contract, &case, 64)?;
        assert_eq!(binary, spec);
        assert_eq!(
            binary.outputs,
            [word(expected)],
            "count={count}, elevation={elevation}"
        );
    }

    let Loaded {
        binary: guest,
        spec,
        contract,
        ..
    } = load(name, None, false, false, 4096, false)?;
    let Verdict::Counterexample(cex) = exact(&guest, &spec, &contract, ExactLimits::default())?
    else {
        panic!("expected an odd-address search counterexample");
    };
    let (binary, spec) = replay(&guest, &spec, &contract, &cex.inputs, 64)?;
    assert_eq!(binary.outputs, [word(0)]);
    assert_eq!(spec.outputs, [word(TABLE + 1)]);
    assert_eq!((binary, spec), (cex.binary_outputs, cex.spec_outputs));
    Ok(())
}

#[test]
fn division_helpers_match_native_edges_then_reject_bad_zero_specs() -> Result<(), String> {
    for (name, overflow) in [("__divsi3", 0x8000_0000), ("__udivsi3", 0), ("__modsi3", 0)] {
        let Loaded {
            binary,
            spec,
            contract,
            samples,
            ..
        } = load(name, None, false, false, 4096, false)?;
        let options = DifferentialOptions {
            cases: 192,
            ..DifferentialOptions::default()
        };
        let compare = |spec| {
            differential_with_register_cases(&binary, spec, &contract, options, |i| {
                samples.overrides(i)
            })
        };
        assert!(matches!(
            compare(&spec)?,
            Verdict::DifferentialPassed { cases: 192, .. }
        ));
        assert!((0..options.cases).any(|i| {
            samples
                .overrides(i)
                .eq([(R0, 0x8000_0000), (R1, 0xffff_ffff)])
        }));
        let mut case = fixture_case(&contract);
        case.registers.insert(R0, word(0x8000_0000));
        for (rhs, expected) in [(0, 0), (0xffff_ffff, overflow)] {
            case.registers.insert(R1, word(rhs));
            let (guest, spec) = replay(&binary, &spec, &contract, &case, options.block_budget)?;
            assert_eq!(guest, spec);
            assert_eq!(guest.outputs, [word(expected)]);
        }
        let mutant = text::parse(&Demo::named(name)?.spec_text(true, None)?)?;
        let Verdict::Counterexample(cex) = compare(&mutant)? else {
            panic!("expected zero divisor mismatch for {name}");
        };
        assert_eq!(cex.inputs.registers[&R1], word(0));
        let replayed = replay(
            &binary,
            &mutant,
            &contract,
            &cex.inputs,
            options.block_budget,
        )?;
        assert_eq!(replayed, (cex.binary_outputs, cex.spec_outputs));
    }
    Ok(())
}

#[test]
fn division_extra_receipt_drops_entry_r2_only_for_a_nonzero_divisor() -> Result<(), String> {
    use super::super::EntryRange;

    for (kind, dividend, quotient, magnitude) in [
        (Kind::UnsignedDiv, 39, 13, 13),
        (Kind::SignedDiv, 0xffff_ffd9, 0xffff_fff3, 13),
    ] {
        for (domain, needs_r2) in [
            (None, true),
            (Some((R0, 1, 0xffff_ffff)), true),
            (Some((R1, 0, 7)), true),
            (Some((R1, 1, 0xffff_ffff)), false),
        ] {
            let range = domain.map(|(register, lo, hi)| EntryRange { register, lo, hi });
            let scope = ExtraResults::new(true, range).expect("extra result requested");
            let extra = kind
                .extra_result(true, scope)
                .expect("helper has extra result");
            let spec = text::parse(extra.spec)?;
            assert_eq!(spec.params.len(), if needs_r2 { 3 } else { 2 });
            assert_eq!(extra.entry_input, needs_r2);
            assert_eq!(extra.register, RegId(2));
            // Run the exported scalar spec, including the full-domain r2 passthrough.
            let observe = |divisor| {
                let mut args = vec![word(dividend), word(divisor)];
                if needs_r2 {
                    args.push(word(0xdead_beef));
                }
                let case = Contract {
                    binary_args: args.iter().cloned().map(Source::Constant).collect(),
                    spec_args: args.into_iter().map(Source::Constant).collect(),
                    outputs: vec![
                        (Output::Return(0), Output::Return(0)),
                        (Output::Return(1), Output::Return(1)),
                    ],
                    ..Contract::default()
                };
                let (_, result) = replay(&spec, &spec, &case, &fixture_case(&case), 32)?;
                Ok::<_, String>(result.outputs)
            };
            assert_eq!(observe(3)?, [word(quotient), word(magnitude)]);
            if needs_r2 {
                assert_eq!(observe(0)?, [word(0), word(0xdead_beef)]);
            }
        }
    }
    Ok(())
}

#[test]
fn hold_effect_dispatches_to_sanitizer_and_reads_table() -> Result<(), String> {
    for name in ["SanitizeItemId", "GetItemHoldEffect"] {
        let Loaded {
            binary,
            spec,
            contract,
            samples,
            ..
        } = load(name, None, false, false, 4096, false)?;
        let options = DifferentialOptions {
            cases: 400,
            ..DifferentialOptions::default()
        };
        let compare = |spec| {
            differential_with_register_cases(&binary, spec, &contract, options, |i| {
                samples.overrides(i)
            })
        };
        assert!(matches!(
            compare(&spec)?,
            Verdict::DifferentialPassed { cases: 400, .. }
        ));
        let mutant = load(name, None, true, false, 4096, false)?.spec;
        let Verdict::Counterexample(cex) = compare(&mutant)? else {
            panic!("expected a bad {name} field/bound to fail");
        };
        assert_ne!(cex.binary_outputs.outputs, cex.spec_outputs.outputs);
        let mut case = fixture_case(&contract);
        for (id, index) in [
            (0, 0),
            (1, 1),
            (376, 376),
            (377, 0),
            (0xffff_0001, 1),
            (0xffff_ffff, 0),
        ] {
            case.registers.insert(R0, word(id));
            let (guest, expected) = replay(&binary, &spec, &contract, &case, options.block_budget)?;
            assert_eq!(guest, expected);
            let result = if name == "SanitizeItemId" {
                index
            } else {
                (index * 197 + 19) & 255
            };
            assert_eq!(guest.outputs, [word(result)]);
        }
    }
    Ok(())
}

/// The fixture's restoring-division loop proves inductively (with termination) for all
/// 2^64 inputs, one step per loop count instead of 32 unrolled iterations.
#[test]
fn division_helpers_prove_inductively() -> Result<(), String> {
    for name in ["__udivsi3", "__divsi3", "__modsi3"] {
        let Loaded {
            binary,
            spec,
            mut contract,
            ..
        } = load(name, None, false, false, 4096, false)?;
        contract.loops = loop_annotations(name, None, &binary, Some(Style::Quotient), false)?;
        let verdict = exact(&binary, &spec, &contract, ExactLimits::default())?;
        assert!(
            matches!(&verdict, Verdict::ProvedEquivalent { certificate: Certificate::Inductive(proof) } if proof.termination),
            "{name}: {verdict:?}"
        );
    }
    Ok(())
}

/// Hybrid Houdini: a fixture division loop's remainder and quotient relations alone are
/// not inductive; the clauses synthesized from concrete runs complete them into a
/// terminating proof, including the divisor, count and sign clauses the core leaves out.
#[test]
fn houdini_completes_the_division_core_relation() -> Result<(), String> {
    for (name, wanted) in [
        (
            "__udivsi3",
            &["r1 == r1@entry", "r3 != 0", "r3 <=u 0x20"][..],
        ),
        (
            "__divsi3",
            &[
                "r1 == |r1@entry|",
                "r4 == r0@entry ^ r1@entry",
                "r3 <=u 0x20",
            ],
        ),
    ] {
        let Loaded {
            binary,
            spec,
            mut contract,
            ..
        } = load(name, None, false, false, 4096, false)?;
        contract.loops = loop_annotations(name, None, &binary, Some(Style::Quotient), true)?;
        let core_only = exact(&binary, &spec, &contract, ExactLimits::default())?;
        assert!(
            matches!(core_only, Verdict::InvariantFailed(_)),
            "{name}: {core_only:?}"
        );
        let found = synthesize(
            &binary,
            &spec,
            &contract,
            ExactLimits::default(),
            HoudiniOptions::default(),
        )?;
        assert!(
            matches!(&found.verdict, Verdict::ProvedEquivalent { certificate: Certificate::Inductive(proof) } if proof.termination),
            "{name}: {:?}",
            found.verdict
        );
        let clauses = &found.clauses[&contract.loops[0].header];
        for wanted in wanted {
            assert!(
                clauses.iter().any(|c| c == wanted),
                "{name}: {wanted}: {clauses:?}"
            );
        }
    }
    Ok(())
}

/// Against a mutant spec the inductive mode returns a real counterexample (it replays
/// from the entry). Weakened invariants fail with one-step witnesses the interpreter
/// reproduces, without a contract mismatch: without the remainder clause the last step
/// can exit with a wrong quotient; with the quotient clause only at the last count, the
/// step before it can arrive outside the invariant.
#[test]
fn division_loop_refutations_replay() -> Result<(), String> {
    let name = "__udivsi3";
    let Loaded {
        binary,
        spec,
        mut contract,
        ..
    } = load(name, None, false, false, 4096, false)?;
    contract.loops = loop_annotations(name, None, &binary, Some(Style::Quotient), false)?;
    let mutant = load(name, None, true, false, 4096, false)?.spec;
    let Verdict::Counterexample(item) = exact(&binary, &mutant, &contract, ExactLimits::default())?
    else {
        return Err("the mutant spec is not refuted by a counterexample".into());
    };
    let (binary_outputs, spec_outputs) = replay(&binary, &mutant, &contract, &item.inputs, 8192)?;
    assert_ne!(binary_outputs, spec_outputs);

    let invariant = loops::invariant(Kind::UnsignedDiv);
    for (weakened, obligation) in [
        (invariant.replace("%a4: bv1 = and %a3, %rem_ok", "%a4: bv1 = or %a3, 0:bv1"), Obligation::Postcondition),
        (
            invariant.replace(
                "%quo_ok: bv1 = eq %r0, %want",
                "%exact: bv1 = eq %r0, %want\n    %early: bv1 = ult 1:bv32, %r3\n    %quo_ok: bv1 = or %exact, %early",
            ),
            Obligation::Consecution,
        ),
    ] {
        contract.loops[0].invariant.function = text::parse(&weakened)?;
        let Verdict::InvariantFailed(failure) = exact(&binary, &spec, &contract, ExactLimits::default())? else {
            return Err(format!("the weakened invariant is not refuted by {obligation:?}"));
        };
        assert_eq!(failure.obligation, obligation);
        assert!(failure.from.as_ref().is_some_and(|cut| cut.header == 10) && failure.case.is_some());
        match &failure.replay {
            StepReplay::Exited { binary, spec } => assert_ne!(binary, spec),
            StepReplay::Arrived { header, invariant, .. } => assert!(*header == 10 && !invariant),
            other @ (StepReplay::Failed(_) | StepReplay::SpecFailed { .. } | StepReplay::UncutCycle { .. } | StepReplay::Start { .. }) => {
                return Err(format!("unexpected replay {other:?}"));
            }
        }
    }
    Ok(())
}

/// A pure predicate's verdict in the IR interpreter.
fn predicate_holds(function: &Function, args: &[u64]) -> Result<bool, String> {
    struct Pure;
    impl ir_eval::MachineEnv for Pure {
        fn event(&mut self, _: ir_eval::Event<'_>) -> Result<Option<Bits>, String> {
            Err("predicates are pure".into())
        }
    }
    let bits: Vec<Bits> = args
        .iter()
        .map(|&v| Bits::from_u64(Width::B32, v))
        .collect();
    let executable = ir_eval::Executable::new(function)?;
    match executable.start(&bits)?.run(&mut Pure, 1 << 16)? {
        ir_eval::Exit::Return(values) => Ok(values[0].low_u64() == 1),
        other @ (ir_eval::Exit::IndirectJump(_)
        | ir_eval::Exit::Call(_)
        | ir_eval::Exit::Trap(_)) => Err(format!("predicate exited with {other:?}")),
    }
}

/// Both phase-3 forms accept the division state after the quotient bits above `k`
/// (`k = 31` included, where `k + 1` shifts out everything), and agree on states that
/// break the remainder bound or the identity.
#[test]
fn multiplicative_and_quotient_phase_three_invariants_agree() -> Result<(), String> {
    let quotient = text::parse(&loops::real_relation(
        Kind::UnsignedDiv,
        3,
        Style::Quotient,
        true,
    ))?;
    let multiplicative = text::parse(&loops::real_relation(
        Kind::UnsignedDiv,
        3,
        Style::Multiplicative,
        true,
    ))?;
    let mut seed = 0x1234_5678_9abc_def0_u64;
    let mut next = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let (mut accepted, mut rejected) = (0, 0);
    for round in 0..4000 {
        let k = if round % 8 == 0 {
            31
        } else {
            (next() % 32) as u32
        };
        let n = next() as u32 as u64;
        let d = (next() as u32 as u64 >> k).max(1);
        let k1 = k + 1;
        let t = if k1 == 32 { 0 } else { n >> k1 };
        let low = if k1 == 32 { n } else { n & ((1u64 << k1) - 1) };
        let shifted = |v: u64| if k1 == 32 { 0 } else { (v << k1) & 0xffff_ffff };
        let mut r0 = shifted(t % d) | low;
        let mut r2 = shifted(t / d);
        match round % 4 {
            1 => r0 = next() as u32 as u64,
            2 => r2 = next() as u32 as u64,
            3 => {
                // Same identity, remainder one divisor too large (when that fits).
                r0 = r0.wrapping_add(shifted(d)) & 0xffff_ffff;
                r2 = r2.wrapping_sub(shifted(1)) & 0xffff_ffff;
            }
            _ => {}
        }
        let (e13, sp) = (0x0300_7f00, 0x0300_7efc);
        let args = [
            n,
            d,
            e13,
            r0,
            (d << k) & 0xffff_ffff,
            r2,
            1 << k,
            0x8000_0000,
            0,
            sp,
        ];
        let (q, m) = (
            predicate_holds(&quotient, &args)?,
            predicate_holds(&multiplicative, &args)?,
        );
        assert_eq!(q, m, "k {k}, n {n:#x}, d {d:#x}, r0 {r0:#x}, r2 {r2:#x}");
        if round % 4 == 0 {
            assert!(q, "the defining state must hold: k {k}, n {n:#x}, d {d:#x}");
        }
        if q { accepted += 1 } else { rejected += 1 }
    }
    assert!(
        accepted >= 1000 && rejected >= 1000,
        "{accepted} accepted, {rejected} rejected"
    );
    Ok(())
}

#[test]
fn the_multiplicative_invariant_needs_a_real_quotient_register() -> Result<(), String> {
    let fixture = load("__udivsi3", None, false, false, 4096, false)?;
    let error = loop_annotations(
        "__udivsi3",
        None,
        &fixture.binary,
        Some(Style::Multiplicative),
        false,
    )
    .err()
    .ok_or("fixture accepted")?;
    assert!(error.contains("--real"), "{error}");
    let error = loops::real_division(
        Kind::SignedRem,
        &fixture.binary,
        [0; 3],
        Style::Multiplicative,
        true,
    )
    .err()
    .ok_or("__modsi3 accepted")?;
    assert!(error.contains("quotient register"), "{error}");
    Ok(())
}
