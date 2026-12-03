use ir_sat::spec::{Case, DifferentialOptions, ExactLimits, Verdict, differential, differential_with_register_cases, exact, replay};

use super::*;

fn fixture_case(contract: &Contract) -> Case {
    Case {
        registers: contract.registers.iter().map(|(&reg, init)| {
            let bits = match init {
                WordInit::Fixed(bits) => bits.clone(),
                WordInit::Range { width, lo, .. } => Bits::from_u64(*width, *lo),
            };
            (reg, bits)
        }).collect(),
        memory: contract.regions.iter().map(|region| region.bytes.iter().map(|byte| byte.value).collect()).collect(),
    }
}

fn region_at<'a>(case: &'a mut Case, contract: &Contract, base: u64) -> &'a mut [u8] {
    let index = contract.regions.iter().position(|region| region.base == base).expect("region base");
    &mut case.memory[index]
}

#[test]
fn camera_proofs_and_one_bit_mutants_use_ordered_stores() -> Result<(), String> {
    for (name, addresses) in [
        ("GetCameraCoords", [OUT_X, OUT_Y]), ("SetCameraCoords", [SAVE, SAVE + 2]),
    ] {
        let Loaded { binary: guest, spec, contract, .. } = load(name, None, false, false, 4096, false)?;
        assert!(matches!(exact(&guest, &spec, &contract, ExactLimits::default())?, Verdict::ProvedEquivalent { .. }));
        let mutant = text::parse(&Demo::named(name)?.spec_text(true, None)?)?;
        let Verdict::Counterexample(cex) = exact(&guest, &mutant, &contract, ExactLimits::default())? else {
            panic!("expected a concrete {name} counterexample");
        };
        let (binary, spec) = replay(&guest, &mutant, &contract, &cex.inputs, 32)?;
        assert_eq!((&binary, &spec), (&cex.binary_outputs, &cex.spec_outputs));
        assert_eq!(binary.stores.len(), 2);
        assert_eq!(spec.stores.len(), 2);
        for (index, ((actual, expected), address)) in binary.stores.iter().zip(&spec.stores).zip(addresses).enumerate() {
            assert_eq!(actual.address, address);
            assert_eq!(expected.address, address);
            assert_eq!(actual.access, expected.access);
            assert_eq!(actual.access.width, Width::B16);
            assert_eq!(actual.value.low_u64() ^ expected.value.low_u64(), u64::from(index == 0));
        }
        assert_eq!(binary.outputs[0].low_u64() ^ spec.outputs[0].low_u64(), 1);
        assert_eq!(binary.outputs[1], spec.outputs[1]);
    }
    Ok(())
}

#[test]
fn checksum_native_edges_and_off_by_one() -> Result<(), String> {
    let name = "CalculateChecksum";
    let Loaded { binary: guest, spec, contract, .. } = load(name, None, false, false, 4096, false)?;
    let options = DifferentialOptions { cases: 24, ..DifferentialOptions::default() };
    assert!(matches!(differential(&guest, &spec, &contract, options)?, Verdict::DifferentialPassed { cases: 24, .. }));
    let mutant = text::parse(&Demo::named(name)?.spec_text(true, None)?)?;
    let Verdict::Counterexample(cex) = differential(&guest, &mutant, &contract, options)? else {
        panic!("expected an off-by-one checksum counterexample");
    };
    let (binary, spec_mutant) = replay(&guest, &mutant, &contract, &cex.inputs, options.block_budget)?;
    assert_ne!(binary.outputs, spec_mutant.outputs);
    assert_eq!((binary, spec_mutant), (cex.binary_outputs, cex.spec_outputs));

    let mut case = fixture_case(&contract);
    for (i, byte) in region_at(&mut case, &contract, BUFFER).iter_mut().enumerate() {
        *byte = ((i * 197 + (i >> 3) * 29) % 251) as u8;
    }
    case.registers.insert(RegId(4), word(0xdead_beef));
    for length in [0, 1, 2, 3, 4, 5, 7, 8, 4093, 4094, 4095, 4096] {
        let words = region_at(&mut case, &contract, BUFFER)[..length].as_chunks::<4>().0;
        let sum = words.iter().fold(0u32, |acc, &bytes| acc.wrapping_add(u32::from_le_bytes(bytes)));
        let folded = word(u64::from(sum.wrapping_add(sum >> 16) as u16));
        case.registers.insert(RegId(1), word(length as u64));
        let (binary, spec) = replay(&guest, &spec, &contract, &case, options.block_budget)?;
        assert_eq!(binary, spec, "length {length}");
        assert_eq!(binary.outputs, [folded], "length {length}");
        assert!(binary.stores.is_empty(), "private stack is not observed");
        let expected: Vec<_> = contract.preserved.iter().map(|reg| case.registers[reg].clone()).collect();
        assert_eq!(binary.preserved, expected);
    }
    Ok(())
}

#[test]
fn search_aligned_proof_is_not_vacuous_and_odd_lift_has_witness() -> Result<(), String> {
    let name = "GetBackgroundEventAtPosition";
    let Loaded { binary: guest, spec, contract, .. } = load(name, None, false, true, 4096, false)?;
    assert!(matches!(exact(&guest, &spec, &contract, ExactLimits::default())?, Verdict::ProvedEquivalent { .. }));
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
        assert_eq!(binary.outputs, [word(expected)], "count={count}, elevation={elevation}");
    }

    let Loaded { binary: guest, spec, contract, .. } = load(name, None, false, false, 4096, false)?;
    let Verdict::Counterexample(cex) = exact(&guest, &spec, &contract, ExactLimits::default())? else {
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
        let Loaded { binary, spec, contract, samples, .. } = load(name, None, false, false, 4096, false)?;
        let options = DifferentialOptions { cases: 192, ..DifferentialOptions::default() };
        let compare = |spec| differential_with_register_cases(&binary, spec, &contract, options, |i| samples.overrides(i));
        assert!(matches!(compare(&spec)?, Verdict::DifferentialPassed { cases: 192, .. }));
        assert!((0..options.cases).any(|i| samples.overrides(i).eq([(R0, 0x8000_0000), (R1, 0xffff_ffff)])));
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
        let replayed = replay(&binary, &mutant, &contract, &cex.inputs, options.block_budget)?;
        assert_eq!(replayed, (cex.binary_outputs, cex.spec_outputs));
    }
    Ok(())
}

#[test]
fn hold_effect_dispatches_to_sanitizer_and_reads_table() -> Result<(), String> {
    for name in ["SanitizeItemId", "GetItemHoldEffect"] {
        let Loaded { binary, spec, contract, samples, .. } = load(name, None, false, false, 4096, false)?;
        let options = DifferentialOptions { cases: 400, ..DifferentialOptions::default() };
        let compare = |spec| differential_with_register_cases(&binary, spec, &contract, options, |i| samples.overrides(i));
        assert!(matches!(compare(&spec)?, Verdict::DifferentialPassed { cases: 400, .. }));
        let mutant = load(name, None, true, false, 4096, false)?.spec;
        let Verdict::Counterexample(cex) = compare(&mutant)? else {
            panic!("expected a bad {name} field/bound to fail");
        };
        assert_ne!(cex.binary_outputs.outputs, cex.spec_outputs.outputs);
        let mut case = fixture_case(&contract);
        for (id, index) in [(0, 0), (1, 1), (376, 376), (377, 0), (0xffff_0001, 1), (0xffff_ffff, 0)] {
            case.registers.insert(R0, word(id));
            let (guest, expected) = replay(&binary, &spec, &contract, &case, options.block_budget)?;
            assert_eq!(guest, expected);
            let result = if name == "SanitizeItemId" { index } else { (index * 197 + 19) & 255 };
            assert_eq!(guest.outputs, [word(result)]);
        }
    }
    Ok(())
}
