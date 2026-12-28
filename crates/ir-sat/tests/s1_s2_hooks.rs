//! Focused telemetry and soundness checks for `sat_solver` S1+S2 hooks wired in `ir-sat`.

use sat_smt::{Config, ForwardConfig, RamDiffFallback, SolveResult, Solver, VisibleDiffFormula};

#[test]
fn model_evaluator_memo_hits_and_matches_direct_eval() {
    let mut s = Solver::new();
    let x = s.declare_bv("x", 32);
    let y = s.declare_bv("y", 32);
    let sum = s.bvadd(x, y);
    let mixed = s.bvxor(sum, x);
    let c1 = s.bv_u64(0x1234, 32);
    let c2 = s.bv_u64(0x5678, 32);
    let p0 = s.bvult(mixed, c1);
    let p1 = s.bvult(c2, mixed);
    let p2 = s.eq(sum, mixed);
    let p3 = s.bvult(sum, c1);
    let or_term = s.or2(p0, p1);
    s.assert(or_term);

    let SolveResult::Sat(model) = s.check_sat() else {
        panic!("expected sat");
    };
    let mut eval = model.evaluator(&s);
    let queries = [p0, p1, p2, p3, p0, p2];
    let got: Vec<_> = queries.iter().map(|&t| eval.eval_bool(t)).collect();
    let expected: Vec<_> = queries.iter().map(|&t| model.eval_bool(&s, t)).collect();
    assert_eq!(got, expected);
    assert_eq!(eval.eval_bv(mixed), model.eval_bv(&s, mixed));
    let visits_before = eval.stats().visits;
    assert_eq!(eval.eval_bool(p0), expected[0]);
    assert_eq!(eval.stats().visits, visits_before, "re-evaluating cached root must add 0 visits");
    assert!(eval.stats().memo_hits > 0, "expected memo reuse across shared DAG: {:?}", eval.stats());
}

#[test]
fn visible_ram_diff_exact_vs_fallback_and_extensional_window() {
    let mut s = Solver::new();
    let base = s.declare_array("m", 64, 8);
    let p = s.declare_bv("p", 64);
    let one = s.bv_u64(1, 64);
    let q = s.bvadd(p, one);
    let v1 = s.declare_bv("v1", 8);
    let v2 = s.declare_bv("v2", 8);
    let a1 = s.store(base, p, v1);
    let a = s.store(a1, q, v2);
    let b1 = s.store(base, q, v2);
    let b = s.store(b1, p, v1);

    let exact = s.visible_ram_diff_or_witness(a, b, "exact_w", &ForwardConfig::default(), |t, _| t.tt());
    assert!(exact.is_exact(), "swapped disjoint stores must produce Exact");
    assert_eq!(s.bool_value(exact.term()), Some(false));
    assert_eq!(s.last_ram_diff_stats().finite_diff_fired, 1);
    assert_eq!(s.last_ram_diff_stats().fallback_count, 0);
    assert_eq!(s.last_ram_diff_stats().support_size, 2);
    assert!(matches!(s.check_sat_assuming(&[exact.term()]), SolveResult::Unsat(_)));
    assert_eq!(s.last_check_telemetry().refinements_array, 0);

    // Genuine extensional private-frame window: visible(k) <=> (k - lo) >=u 16.
    let lo = s.declare_bv("lo", 64);
    let priv_off = s.bv_u64(4, 64);
    let priv_addr = s.bvadd(lo, priv_off);
    let pub_off = s.bv_u64(16, 64);
    let pub_addr = s.bvadd(lo, pub_off);
    let c_aa = s.bv_u64(0xaa, 8);
    let c_55 = s.bv_u64(0x55, 8);
    let only_priv = s.store(base, priv_addr, c_aa);
    let d_priv = s.visible_ram_diff_or_witness(only_priv, base, "priv_w", &ForwardConfig::default(), |t, k| {
        let into = t.bvsub(k, lo);
        let size = t.bv_u64(16, 64);
        t.bvuge(into, size)
    });
    assert!(d_priv.is_exact(), "private-only write must produce Exact");
    assert_eq!(s.last_ram_diff_stats().finite_diff_fired, 1);
    assert_eq!(s.last_ram_diff_stats().fallback_count, 0);
    assert!(matches!(s.check_sat_assuming(&[d_priv.term()]), SolveResult::Unsat(_)));

    let with_pub = s.store(only_priv, pub_addr, c_55);
    let d_pub = s.visible_ram_diff_or_witness(with_pub, base, "pub_w", &ForwardConfig::default(), |t, k| {
        let into = t.bvsub(k, lo);
        let size = t.bv_u64(16, 64);
        t.bvuge(into, size)
    });
    assert!(d_pub.is_exact(), "public write over common tail must produce Exact");
    assert_eq!(s.last_ram_diff_stats().finite_diff_fired, 1);
    assert_eq!(s.last_ram_diff_stats().fallback_count, 0);
    assert!(matches!(s.check_sat_assuming(&[d_pub.term()]), SolveResult::Sat(_)));

    // Forced SupportLimit fallback returns PositiveWitness (only sound in positive polarity).
    let c1 = s.store(base, p, v1);
    let c = s.store(c1, q, v2);
    let capped = ForwardConfig { max_support: 1, ..ForwardConfig::default() };
    let fb = s.visible_ram_diff_or_witness(c, base, "fb_w", &capped, |t, _| t.tt());
    assert!(matches!(fb, VisibleDiffFormula::PositiveWitness { .. }));
    assert_eq!(s.last_ram_diff_stats().fallback_count, 1);
    assert_eq!(s.last_ram_diff_stats().last_fallback, Some(RamDiffFallback::SupportLimit));
    assert!(matches!(s.check_sat_assuming(&[fb.term()]), SolveResult::Sat(_)));
}

#[test]
fn slice_shifts_default_on_fires_for_byte_select_shape_and_matches_full_blast() {
    assert!(Config::default().slice_shifts, "Config::slice_shifts should default to true");

    let build = |slice_shifts: bool| {
        let mut s = Solver::with_config(Config {
            slice_shifts,
            prop_steps: 0,
            exhaustive_limit: 0,
            ..Config::default()
        });
        // Same lowering shape as `crates/ir-sat/src/word.rs::byte_select`.
        // Keep `src` pinned to 32 distinct bytes (0x01..=0x20) while `idx` ranges
        // over two nonzero indices {5, 13} so neither assumption-level folding
        // nor unconstrained source bytes can hide a wrong shift lane.
        let pattern_bytes: [u8; 32] = std::array::from_fn(|i| (i as u8) + 1);
        let pattern = sat_smt::BvVal::from_le_bytes(&pattern_bytes, 256);
        let src = s.declare_bv("src", 256);
        let idx = s.declare_bv("idx", 8);
        let idx_wide = s.zext(idx, 248);
        let three = s.bv_u64(3, 256);
        let sh = s.bvshl(idx_wide, three);
        let moved = s.bvlshr(src, sh);
        let byte = s.extract(moved, 7, 0);
        let pat_term = s.bv(pattern);
        let src_eq = s.eq(src, pat_term);
        let i5 = s.bv_u64(5, 8);
        let i13 = s.bv_u64(13, 8);
        let is_5 = s.eq(idx, i5);
        let is_13 = s.eq(idx, i13);
        let idx_domain = s.or2(is_5, is_13);
        let want_5 = s.bv_u64(u64::from(pattern_bytes[5]), 8);
        let want_13 = s.bv_u64(u64::from(pattern_bytes[13]), 8);
        let expected_byte = s.ite(is_5, want_5, want_13);
        let eq_expected = s.eq(byte, expected_byte);
        let ne_expected = s.not(eq_expected);
        s.assert(src_eq);
        s.assert(idx_domain);
        // Must be UNSAT: for every idx in {5, 13}, extracted byte equals pattern[idx].
        assert!(matches!(s.check_sat_assuming(&[ne_expected]), SolveResult::Unsat(_)));
        // Non-vacuity: selecting pattern[5] yields idx == 5 and byte == pattern[5].
        let eq_5 = s.eq(byte, want_5);
        let SolveResult::Sat(model) = s.check_sat_assuming(&[eq_5]) else {
            panic!("expected Sat when matching pattern[5]");
        };
        assert_eq!(model.eval_bv(&s, idx).map(|v| v.low_u64()), Some(5));
        assert_eq!(model.eval_bv(&s, byte).map(|v| v.low_u64()), Some(u64::from(pattern_bytes[5])));
        (s.stats().sliced_shifts, s.stats().gates)
    };

    let (sliced_count, sliced_gates) = build(true);
    let (full_count, full_gates) = build(false);
    assert!(sliced_count > 0, "expected demand-sliced shift to fire");
    assert_eq!(full_count, 0, "slice_shifts=false must not slice shifts");
    assert!(
        sliced_gates < full_gates,
        "demand-sliced gates ({sliced_gates}) should be strictly fewer than full barrel shifter ({full_gates})"
    );
    eprintln!("[s1_s2_hooks] byte_select 256b: sliced_shifts={sliced_count} gates={sliced_gates} vs full_gates={full_gates}");

    // Cross-check UNSAT equivalence when demanding an out-of-range shift byte is nonzero.
    for slice_shifts in [true, false] {
        let mut s = Solver::with_config(Config {
            slice_shifts,
            prop_steps: 0,
            exhaustive_limit: 0,
            ..Config::default()
        });
        let src = s.declare_bv("src", 256);
        let idx = s.declare_bv("idx", 8);
        let idx_wide = s.zext(idx, 248);
        let three = s.bv_u64(3, 256);
        let sh = s.bvshl(idx_wide, three);
        let moved = s.bvlshr(src, sh);
        let byte = s.extract(moved, 7, 0);
        let oob = s.bv_u64(32, 8);
        let ge = s.bvuge(idx, oob);
        let zero = s.bv_zero(8);
        let eq_zero = s.eq(byte, zero);
        let nz = s.not(eq_zero);
        s.assert(ge);
        s.assert(nz);
        assert!(matches!(s.check_sat(), SolveResult::Unsat(_)));
        if slice_shifts {
            assert!(s.stats().sliced_shifts > 0);
        } else {
            assert_eq!(s.stats().sliced_shifts, 0);
        }
    }
}

#[test]
fn family_reuse_sets_telemetry_and_matches_persistent_results() {
    let setup = |use_family: bool| {
        let mut s = Solver::with_config(Config {
            prop_steps: 0,
            exhaustive_limit: 0,
            ..Config::default()
        });
        let x = s.declare_bv("x", 32);
        let y = s.declare_bv("y", 32);
        let bound = s.bv_u64(100, 32);
        let base = s.bvult(x, bound);
        s.assert(base);
        let eq_xy = s.eq(x, y);
        s.assert(eq_xy);
        if use_family {
            s.begin_family();
        }
        let c50 = s.bv_u64(50, 32);
        let c100 = s.bv_u64(100, 32);
        let probes = [
            s.bvult(y, bound),
            s.bvuge(y, bound),
            s.eq(y, c50),
            s.eq(y, c100),
        ];
        let mut results = Vec::new();
        let mut any_family = false;
        for p in probes {
            let r = match s.check_sat_assuming(&[p]) {
                SolveResult::Sat(_) => true,
                SolveResult::Unsat(_) => false,
                SolveResult::Unknown(reason) => panic!("unexpected Unknown: {reason}"),
            };
            any_family |= s.last_check_telemetry().family_active;
            results.push(r);
        }
        if use_family {
            s.end_family();
        }
        (results, any_family, s.stats().cdcl_ticks)
    };

    let (fam_res, fam_active, fam_ticks) = setup(true);
    let (per_res, per_active, per_ticks) = setup(false);
    assert_eq!(fam_res, vec![true, false, true, false]);
    assert_eq!(fam_res, per_res);
    assert!(fam_active);
    assert!(!per_active);
    eprintln!("[s1_s2_hooks] family_ticks={fam_ticks} vs persistent_ticks={per_ticks}");
}

#[test]
fn published_receipt_embeds_new_solver_pin_and_rejects_old_pin() {
    use ir_core::{
        ast::{ContextId, RegId, Width},
        provenance::Address,
        text::parse,
    };
    use ir_sat::receipt::{
        ExactMethod::ExactSmtUnsat, MachineKind, Program, Refusal, Request, admit, publish, wire,
    };
    use std::{
        fs,
        path::{Path, PathBuf},
        sync::atomic::{AtomicU64, Ordering},
    };

    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let path = std::env::temp_dir().join(format!(
        "custom-ir-s1-s2-pin-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir(&path).expect("create temp receipt dir");
    let dir = TempDir(path);
    let hex = |k: &wire::Digest| k.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let path_for = |root: &Path, group: &str, k: &wire::Digest| {
        root.join(group).join(format!("{}.json", hex(k)))
    };

    let f = parse("fn @id() -> () { entry: ret }").expect("parse ir");
    let entry = Address { context: ContextId(0), pc: 0x1000 };
    let program = Program::supplied(entry, MachineKind::GbaAapcs, &arch_common::abi::AAPCS, f.clone())
        .expect("program");
    let domain = wire::Domain {
        gba: false,
        target: None,
        registers: vec![wire::RegisterDomain { reg: RegId(0), width: Width::B8, init: wire::RegisterInit::Full }],
        regions: vec![],
        requires: None,
    };
    let req = Request::new(program, f, domain, ExactSmtUnsat).expect("request");
    publish(&dir.0, std::slice::from_ref(&req)).expect("publish");
    admit(&dir.0, std::slice::from_ref(&req)).expect("admit new pin");

    let mut manifest: wire::Manifest =
        wire::decode(&fs::read(dir.0.join("manifest.json")).expect("manifest")).expect("decode manifest");
    let old_key = manifest.roots[0];
    let mut proof: wire::ProofRecord =
        wire::decode(&fs::read(path_for(&dir.0, "proofs", &old_key)).expect("proof")).expect("decode proof");
    match &mut proof.evidence {
        wire::EvidenceRecord::Exact(wire::ExactRecord::ExactSmtUnsat { solver_revision, .. }) => {
            assert_eq!(solver_revision, "36870fe1d91927bf34eb8199a2183582aa0cba2b");
            *solver_revision = "fa1e61ef59bfbdd5b737e300ee706c0dc53efa16".into();
        }
        other @ (wire::EvidenceRecord::Exact(_)
        | wire::EvidenceRecord::DeclaredPremise(_)
        | wire::EvidenceRecord::EmpiricalSample(_)) => panic!("unexpected evidence: {other:?}"),
    }
    let stale_key = *proof.key().bytes();
    fs::write(path_for(&dir.0, "proofs", &stale_key), wire::encode(&proof).expect("encode stale proof"))
        .expect("write stale proof");
    manifest.roots[0] = stale_key;
    manifest.nodes.iter_mut().find(|n| n.proof == old_key).expect("root node").proof = stale_key;
    fs::write(dir.0.join("manifest.json"), wire::encode(&manifest).expect("encode manifest"))
        .expect("write manifest");

    let err = admit(&dir.0, std::slice::from_ref(&req)).expect_err("stale solver pin must be refused");
    assert_eq!(err, Refusal::UnavailableProof);
}
