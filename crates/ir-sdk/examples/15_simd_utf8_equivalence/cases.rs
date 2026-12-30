use crate::{
    Result,
    discovery::Discovery,
    image::{DATA, Image, VECTOR, execute},
    lemmas::Lemmas,
    monitor::{Raw, StrictUtf8Spec},
    stream,
};
use ir_eval::Executable;
use ir_sat::discovery::{
    CoordinatorAction, FrozenDfa, RefinementRequest, VerifiedPairedMismatch, WordArena,
};
use ir_sdk::verify::script::{Body, CheckError, Error, Solver};
use std::{collections::BTreeSet, path::Path};

fn at(offset: usize, code: &[u8]) -> Vec<u8> {
    let mut bytes = vec![b'A'; offset];
    bytes.extend_from_slice(code);
    bytes
}

// Standalone obligations, including the six actual continuations after F0
// at offset 15. A second all-ASCII block forces the fast arm even if the
// first was entered with non-ASCII history.
pub fn traces() -> Vec<Vec<u8>> {
    let mut cases = BTreeSet::from([
        vec![],
        vec![b'A'; 32],
        "a\u{a2}\u{939}\u{10348}z".as_bytes().to_vec(),
    ]);
    let pairs: &[&[u8]] = &[
        &[0xe0, 0x9f, 0x80],
        &[0xe0, 0xa0, 0x80],
        &[0xed, 0xa0, 0x80],
        &[0xed, 0x9f, 0xbf],
        &[0xf0, 0x8f, 0x80, 0x80],
        &[0xf0, 0x8f, 0xbf, 0xbf],
        &[0xf0, 0x90, 0x80, 0x80],
        &[0xf4, 0x90, 0x80, 0x80],
        &[0xf4, 0x8f, 0xbf, 0xbf],
    ];
    for &pair in pairs {
        let short = at(15, pair);
        cases.insert(short.clone());
        let mut full = short;
        full.resize(32, b'A');
        cases.insert(full);
    }
    for &suffix in &[
        &[][..],
        &[0x80],
        &[0x80, 0x80],
        &[0xa0, 0x80],
        &[0x80, 0x80, 0x80],
        &[0x90, 0x80, 0x80],
    ] {
        let mut v = at(15, &[0xf0]);
        v.extend_from_slice(suffix);
        cases.insert(v);
    }
    for offset in 13..=15 {
        cases.insert(at(offset, &[0xc2]));
        cases.insert(at(offset, &[0xc2, 0x80]));
        cases.insert(at(offset, &[0xed, 0x9f, 0xbf]));
        cases.insert(at(offset, &[0xf0, 0x90]));
        let complete = at(offset, &[0xf0, 0x90, 0x80, 0x80]);
        for n in [16, 17, 18, 19, 32] {
            let mut word = complete.clone();
            word.resize(n, b'A');
            cases.insert(word);
        }
        let mut ascii = complete[..16].to_vec();
        ascii.resize(48, b'A');
        cases.insert(ascii);
    }
    cases.into_iter().collect()
}

pub fn replay(scalar: &Body, vector: &Body, dfa: &FrozenDfa, traces: &[Vec<u8>]) -> Result<()> {
    let scalar = Executable::new(scalar.function())?;
    let vector = Executable::new(vector.function())?;
    let mut count = 0;
    let mut check = |word: &[u8], base| -> Result<()> {
        let expected = std::str::from_utf8(word).is_ok();
        assert_eq!(dfa.accepts(word), expected, "DFA {word:02x?}");
        assert_eq!(
            execute(&scalar, word, base)?,
            expected,
            "scalar {word:02x?}"
        );
        assert_eq!(
            execute(&vector, word, base)?,
            expected,
            "vector {word:02x?}"
        );
        count += 1;
        Ok(())
    };
    for word in traces {
        check(word, DATA)?;
    }
    for alignment in 0..16 {
        for tail in 0..16 {
            let mut word = at(12, &[0xf4, 0x8f, 0xbf, 0xbf]);
            word.resize(16 + tail, b'A');
            check(&word, 0x200 + alignment)?;
        }
    }
    for lead in 0xc2..=0xdf {
        // Every legal two-byte sequence. The proof does not depend on these
        // tests; batch complete codepoints to avoid repeated interpreter setup.
        let bytes: Vec<_> = (0x80..=0xbf).flat_map(|x| [lead, x]).collect();
        check(&bytes, DATA)?;
    }
    for lead in 0xe0..=0xf4 {
        for second in [0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf] {
            let mut seq = vec![lead, second, 0xbf];
            if lead >= 0xf0 {
                seq.push(0x80);
            }
            for offset in 13..=15 {
                check(&at(offset, &seq), DATA)?;
            }
        }
    }
    for code in [
        &[0xc0, 0x80][..],
        &[0xc1, 0xbf],
        &[0x80],
        &[0xbf],
        &[0xf5],
        &[0xff],
        &[0xf0, 0x90, 0x80],
        &[0xe1, 0xc2, 0x80],
    ] {
        let mut word = at(15, code);
        check(&word, DATA)?;
        word.resize(64, b'A');
        check(&word, DATA)?;
    }
    println!(
        "ir-eval: {count} paired entry replays vs frozen DFA + std::str, all 1,920 legal two-byte sequences, all 3/4-byte lead classes, overlong/surrogate/range/truncation, 16 alignments x 16 tails, no readable padding"
    );
    Ok(())
}

pub fn negatives(
    dir: &Path,
    scalar: &Body,
    discovery: &Discovery,
    proofs: &Lemmas,
    spec: &StrictUtf8Spec,
    s: &mut Solver,
    r: &mut Raw,
) -> Result<()> {
    let scalar = Executable::new(scalar.function())?;
    let mut ascii = at(15, &[0xc2]);
    ascii.resize(32, b'A');
    let mut arena = WordArena::new(64, 4096);
    let cases = [
        ("WRONG_TABLE", at(15, &[0xed, 0xa0, 0x80])),
        ("WRONG_LOW", vec![0xed, 0xbf, 0xbf]),
        ("WRONG_HIGH", vec![0xe0, 0x80, 0x80]),
        ("WRONG_ALIGNMENT", vec![0xc2, 0x80]),
        ("WRONG_RANGE", at(15, &[0xe0, 0x9f, 0x80])),
        ("WRONG_MOVEMASK", vec![0xf5]),
        ("OMIT_PENDING", vec![0xf0, 0x90]),
        ("WRONG_ASCII", ascii),
        ("WRONG_PADDING", vec![0xc2, 0x80]),
        ("WRONG_HISTORY", at(15, &[0xc2, 0x80])),
    ];
    for (i, (name, input)) in cases.into_iter().enumerate() {
        let image = Image::build(dir, Some(name))?;
        let body = image.lift(VECTOR)?;
        let error = stream::refine(
            s,
            r,
            spec,
            &image,
            &body,
            Some((proofs, &discovery.support)),
        )
        .expect_err("corrupt machine accepted");
        let Some(CheckError::Kernel(Error::Diagnostic(d))) = error.downcast_ref::<CheckError>()
        else {
            return Err(format!("{name} did not refute an obligation: {error}").into());
        };
        assert!(
            matches!(d.clause.as_str(), "stream relation" | "stream observation"),
            "{name}: {d}"
        );
        assert!(!d.values.is_empty());
        // A fresh-cut countermodel is not evidence of a reachable error.
        let mutant = Executable::new(body.function())?;
        let expected = execute(&scalar, &input, DATA)?;
        let actual = execute(&mutant, &input, DATA)?;
        assert_eq!(
            expected,
            discovery.coordinator.reference().frozen().accepts(&input)
        );
        assert_ne!(expected, actual, "{name}");
        let word = arena.intern(&input).ok_or("witness arena exhausted")?;
        let paired = VerifiedPairedMismatch::from_paired_replay(
            i as u64,
            word,
            &arena,
            |bytes| {
                assert_eq!(bytes, input);
                expected
            },
            |bytes| {
                assert_eq!(bytes, input);
                actual
            },
        )
        .map_err(|e| format!("{name}: {e:?}"))?;
        let mut coordinator = discovery.coordinator.clone();
        let action = coordinator.handle_request(
            RefinementRequest::ImplementationMismatch { mismatch: paired },
            &arena,
        );
        assert!(matches!(
            action,
            CoordinatorAction::PublishDiscrepancy { .. }
        ));
        assert_eq!(coordinator.dfa_revisions(), 0);
        println!(
            "{name}: rejected ({}); paired ir-eval {} scalar={expected} mutant={actual}",
            d.clause,
            arch_common::hex_bytes(&input)
        );
    }
    Ok(())
}
