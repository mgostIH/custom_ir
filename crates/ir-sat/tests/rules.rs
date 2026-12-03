use ir_passes::saturate::RULES;
use ir_sat::rules::{Rule, RuleRegistry, RuleValidation};

fn sweep<'a>(rule: &Rule<'_>, bindings: &mut Vec<(&'a str, u16)>, remaining: &[&'a str]) -> usize {
    if let Some((&name, tail)) = remaining.split_first() {
        let mut applicable = 0;
        for value in [0, 1, 2, 3, 5] {
            bindings.push((name, value));
            applicable += sweep(rule, bindings, tail);
            let _ = bindings.pop();
        }
        return applicable;
    }
    match rule.validate(bindings) {
        Ok(RuleValidation::Equivalent) => 1,
        Ok(RuleValidation::NotApplicable) => 0,
        Ok(RuleValidation::Counterexample(model)) => {
            panic!("{} {bindings:?}: {model:?}", rule.name())
        }
        Err(error) => panic!("{} {bindings:?}: {error}", rule.name()),
    }
}

#[test]
fn every_executable_rule_has_unsat_instances() {
    let registry = RuleRegistry::executable().expect("executable registry parses");
    let names: Vec<_> = RULES
        .lines()
        .filter_map(|line| line.trim().strip_prefix("; rule: "))
        .collect();
    assert_eq!(
        registry.rules().iter().map(Rule::name).collect::<Vec<_>>(),
        names
    );
    for rule in registry.rules() {
        let mut bindings = Vec::with_capacity(rule.indices().len());
        assert!(
            sweep(rule, &mut bindings, rule.indices()) > 0,
            "{} had no applicable assignments",
            rule.name()
        );
    }
}

#[test]
fn boundaries_of_guard_and_host_domains() {
    use RuleValidation::{Equivalent, NotApplicable};
    let registry = RuleRegistry::executable().expect("executable registry parses");
    let check = |name, indices: &[(&str, u16)]| {
        registry
            .validate(name, indices)
            .unwrap_or_else(|error| panic!("{error} at {indices:?}"))
    };
    assert_eq!(check("shl-saturates", &[("w", 0), ("k", 1)]), NotApplicable);
    assert_eq!(check("shl-saturates", &[("w", 1), ("k", 2)]), NotApplicable);
    assert_eq!(check("shl-saturates", &[("w", 5), ("k", 4)]), NotApplicable);
    assert_eq!(check("shl-saturates", &[("w", 5), ("k", 5)]), Equivalent);
    assert_eq!(
        check("shl-saturates", &[("w", 15), ("k", u16::MAX)]),
        NotApplicable
    );
    assert_eq!(
        check("shl-saturates", &[("k", u16::MAX), ("w", 16)]),
        Equivalent
    );

    assert_eq!(
        check("rotate-left-shift-pair", &[("w", 5), ("k", 0), ("j", 5)]),
        NotApplicable
    );
    assert_eq!(
        check("rotate-left-shift-pair", &[("w", 5), ("k", 1), ("j", 3)]),
        NotApplicable
    );
    assert_eq!(
        check("rotate-left-shift-pair", &[("w", 5), ("k", 1), ("j", 4)]),
        Equivalent
    );
    assert_eq!(
        check(
            "rotate-left-shift-pair",
            &[("w", 16), ("k", 32776), ("j", 32776)],
        ),
        NotApplicable,
    );
    assert_eq!(
        check("signed-narrow-fits", &[("w", 5), ("n", 0)]),
        NotApplicable
    );
    assert_eq!(
        check("signed-narrow-fits", &[("w", 5), ("n", 5)]),
        NotApplicable
    );
    assert_eq!(
        check("signed-narrow-fits", &[("w", 67), ("n", 65)]),
        Equivalent
    );
    assert_eq!(
        check("narrow-shift-mask", &[("w", 65), ("k", 1)]),
        Equivalent
    );

    assert_eq!(
        check("zext-chain", &[("out", 5), ("mid", 2), ("in", 3)]),
        NotApplicable
    );
    assert_eq!(
        check("zext-chain", &[("out", 5), ("mid", 3), ("in", 2)]),
        Equivalent
    );
    assert_eq!(
        check("sext-after-zext", &[("out", 5), ("mid", 3), ("in", 3)]),
        NotApplicable
    );
    assert_eq!(
        check("low-of-sext", &[("out", 3), ("mid", 5), ("in", 2)]),
        NotApplicable
    );
    assert_eq!(
        check("low-of-sext", &[("out", 2), ("mid", 5), ("in", 2)]),
        Equivalent
    );
    assert_eq!(
        check("extract-shifted-low", &[("out", 2), ("w", 5), ("k", 3)]),
        Equivalent
    );
    assert_eq!(
        check("extract-shifted-low", &[("out", 2), ("w", 5), ("k", 4)]),
        NotApplicable
    );
    assert_eq!(
        check(
            "slice-of-shl-zero",
            &[("out", 2), ("w", 3), ("lo", 2), ("k", 4)]
        ),
        NotApplicable
    );
    assert_eq!(
        check(
            "slice-of-shl-zero",
            &[("out", 2), ("w", 3), ("lo", 1), ("k", 3)]
        ),
        Equivalent
    );
}

#[test]
fn fact_guards_have_satisfiable_matches_only_at_supported_widths() {
    use RuleValidation::{Equivalent, NotApplicable};
    let registry = RuleRegistry::executable().expect("executable registry parses");
    for name in [
        "shl-fact-zero-amount",
        "lshr-fact-zero-amount",
        "ashr-fact-zero-amount",
        "rotl-fact-zero-amount",
        "rotr-fact-zero-amount",
        "and-fact-identity",
        "or-fact-identity",
        "and-fact-disjoint",
    ] {
        for (w, expected) in [
            (0, NotApplicable),
            (1, Equivalent),
            (64, Equivalent),
            (65, NotApplicable),
        ] {
            assert_eq!(
                registry.validate(name, &[("w", w)]),
                Ok(expected),
                "{name} {w}"
            );
        }
    }
    for name in ["zext-fact-roundtrip", "sext-fact-roundtrip"] {
        for (w, k, expected) in [
            (1, 1, NotApplicable),
            (2, 0, NotApplicable),
            (2, 1, Equivalent),
            (64, 63, Equivalent),
            (64, 64, NotApplicable),
            (65, 63, NotApplicable),
        ] {
            assert_eq!(
                registry.validate(name, &[("w", w), ("k", k)]),
                Ok(expected),
                "{name} {w} {k}"
            );
        }
    }
}

#[test]
fn rejects_unsupported_syntax_and_incomplete_assignments() {
    for (from, to) in [
        ("(rewrite (Xor w a b)", "(birewrite (Xor w a b)"),
        ("; rule: xor-commute", "; unlabelled"),
        ("; rule: xor-cancel", "; rule: xor-zero"),
        ("(Shl i64 E E)", "(Shl E E E)"),
        ("(Xor w b a)", "(Unknown w b a)"),
        ("(Xor w b a)", "(Xor w b)"),
        ("(Xor w b a)", "(Xor w b free)"),
        ("(Xor w b a)", "(Xor fresh b a)"),
        ("(Xor w b a)", "(Eq w b a)"),
        ("(Xor w b a)", "(K w 65536)"),
        ("(Xor w b a)", "(Leaf w 0)"),
        ("(<= w k)", "(> w k)"),
        ("(<= w k)", "(<= w free)"),
        ("(+ k j)", "(- k j)"),
        ("(Pow2 w (- n 1))", "(Pow2 w (- n 2))"),
        ("(relation FactZero (i64 E))", "(relation FactZero (E i64))"),
        ("(FactZero w b)", "(FactZero w free)"),
        ("(FactZero w b)", "(FactZero 1 b)"),
        ("(FactAndIdentity w a b)", "(FactAndIdentity w a (Not w b))"),
        ("(FactSignExt w k a)", "(FactSignExt w free a)"),
    ] {
        assert!(
            RULES.contains(from),
            "control no longer changes registry: {from}"
        );
        assert!(
            RuleRegistry::parse(&RULES.replacen(from, to, 1)).is_err(),
            "accepted: {to}"
        );
    }
    let registry = RuleRegistry::executable().expect("executable registry parses");
    for indices in [&[][..], &[("w", 5), ("w", 5)], &[("w", 5), ("x", 0)]] {
        assert!(registry.validate("xor-commute", indices).is_err());
    }
    assert!(registry.validate("not-a-rewrite", &[]).is_err());
}

#[test]
fn an_applicable_match_cannot_hide_an_illegal_rhs() {
    for (name, from, to, indices) in [
        (
            "shl-saturates",
            "(K w 0) :when ((<= w k)))",
            "(K w 32) :when ((<= w k)))",
            &[("w", 5), ("k", 5)][..],
        ),
        (
            "extract-shifted-low",
            "(Slice out w k a)",
            "(Slice out w 65535 a)",
            &[("out", 2), ("w", 5), ("k", 3)],
        ),
        (
            "signed-narrow-fits",
            "(Pow2 w (- n 1))",
            "(Pow2 w (- 0 1))",
            &[("w", 5), ("n", 3)],
        ),
        (
            "zext-chain",
            "(Zext out in a)",
            "(Low out in a)",
            &[("out", 5), ("mid", 3), ("in", 2)],
        ),
    ] {
        assert!(
            RULES.contains(from),
            "control no longer changes registry: {from}"
        );
        let source = RULES.replacen(from, to, 1);
        let registry = RuleRegistry::parse(&source).expect("mutant parses");
        let error = registry
            .validate(name, indices)
            .expect_err("RHS must be defined");
        assert!(
            error.contains("right-hand-side host domain violation"),
            "{error}"
        );
    }
}

#[test]
fn mutated_rule_has_a_replayable_counterexample() {
    let good = "(rewrite (Xor w (Xor w a b) b) a)";
    let bad = "(rewrite (Xor w (Xor w a b) b) b)";
    assert!(RULES.contains(good));
    let source = RULES.replacen(good, bad, 1);
    let registry = RuleRegistry::parse(&source).expect("mutant parses");
    let result = registry
        .validate("xor-cancel", &[("w", 5)])
        .expect("solver result");
    let RuleValidation::Counterexample(model) = result else {
        panic!("expected SAT for the mutant, got {result:?}");
    };
    let a = model.inputs["a"].low_u64();
    let b = model.inputs["b"].low_u64();
    assert_eq!(model.lhs.width().bits(), 5);
    assert_eq!(model.rhs.width().bits(), 5);
    assert_eq!(model.lhs.low_u64(), (a ^ b) ^ b);
    assert_eq!(model.rhs.low_u64(), b);
    assert_ne!(model.lhs, model.rhs);
}

#[test]
fn fact_guard_controls_have_replayable_counterexamples() {
    let mutant = |name, from, to, indices: &[(&str, u16)]| {
        assert!(
            RULES.contains(from),
            "control no longer changes registry: {from}"
        );
        let source = RULES.replacen(from, to, 1);
        let registry = RuleRegistry::parse(&source).expect("mutant parses");
        let result = registry.validate(name, indices).expect("solver result");
        let RuleValidation::Counterexample(model) = result else {
            panic!("expected SAT for {name}, got {result:?}");
        };
        assert_ne!(model.lhs, model.rhs);
        model
    };

    let model = mutant(
        "shl-fact-zero-amount",
        "(Shl w a b) a :when ((FactZero w b))",
        "(Shl w a b) b :when ((FactZero w b))",
        &[("w", 5)],
    );
    assert_eq!(model.inputs["b"].low_u64(), 0);
    assert_eq!(model.lhs, model.inputs["a"]);
    assert_eq!(model.rhs, model.inputs["b"]);

    let model = mutant(
        "and-fact-identity",
        "(FactAndIdentity w a b)",
        "(FactOrIdentity w a b)",
        &[("w", 5)],
    );
    let a = model.inputs["a"].low_u64();
    let b = model.inputs["b"].low_u64();
    assert_eq!(!a & b, 0, "counterexample must satisfy mutated guard");
    assert_eq!(model.lhs.low_u64(), a & b);
    assert_eq!(model.rhs.low_u64(), a);

    let model = mutant(
        "sext-fact-roundtrip",
        "(FactSignExt w k a)",
        "(FactZeroExt w k a)",
        &[("w", 5), ("k", 3)],
    );
    let a = model.inputs["a"].low_u64();
    assert_eq!(a >> 3, 0, "counterexample must satisfy mutated guard");
    let high = if a & 0b00100 == 0 { 0 } else { 0b11000 };
    assert_eq!(model.lhs.low_u64(), (a & 0b00111) | high);
    assert_eq!(model.rhs.low_u64(), a);

    let model = mutant(
        "zext-fact-roundtrip",
        "(FactZeroExt w k a)",
        "(FactSignExt w k a)",
        &[("w", 5), ("k", 3)],
    );
    let a = model.inputs["a"].low_u64();
    assert_eq!(a >> 2, 0b111, "counterexample must satisfy mutated guard");
    assert_eq!(model.lhs.low_u64(), a & 0b00111);
    assert_eq!(model.rhs.low_u64(), a);
}
