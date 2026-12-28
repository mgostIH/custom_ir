//! Consumer-side proofs: no kernel, workbench or solver-crate imports.
use ir_sdk::verify::script::*;

type Test = Result<(), Box<dyn std::error::Error>>;
const SYSV: MachineKind = MachineKind::X86SysVElf64;

fn ir(pc: u64, source: &str) -> Result<Body, Error> {
    Body::parse(
        SYSV,
        Address {
            context: ContextId(0),
            pc,
        },
        source,
    )
}

fn diagnostic(error: CheckError) -> Box<Diagnostic> {
    let CheckError::Kernel(Error::Diagnostic(d)) = error else {
        panic!("expected a refuted obligation, got {error}");
    };
    d
}

#[test]
fn solver_delta_saturates_and_keeps_latest_reasons() {
    let earlier = SolverStats {
        terms: 30,
        fresh_gates: 12,
        cdcl_calls: 2,
        cdcl_ticks: 100,
        exhaustive_points: u128::MAX,
        gf2_attempts: 9,
        gf2_proofs: 6,
        gf2_packed_attempts: 3,
        gf2_packed_proofs: 1,
        gf2_packed_work: 4,
        gf2_packed_last_decline: Some(Gf2PackedDecline::WordCap),
        linear_work: 10,
        linear_last_fallback: Some(LinearFallback::Open),
    };
    let latest = SolverStats {
        gf2_packed_last_decline: Some(Gf2PackedDecline::NodeCap),
        linear_last_fallback: Some(LinearFallback::Limit(BridgeLimit::Verification)),
        ..SolverStats::default()
    };
    assert_eq!(latest.delta_since(&earlier), latest);
    assert_eq!(earlier.delta_since(&latest), earlier);
    assert_eq!(
        earlier.delta_since(&earlier),
        SolverStats {
            gf2_packed_last_decline: earlier.gf2_packed_last_decline,
            linear_last_fallback: earlier.linear_last_fallback,
            ..SolverStats::default()
        }
    );
}

const COPY: &str = "fn @copy(%0:bv64) -> bv64 {
entry: jump head(0:bv64)
head(%1:bv64):
 %2:bv1 = ult %1, %0
 br_if %2, body, exit
body:
 %3:bv64 = add %1, 4096:bv64
 %4:bv8 = read_mem[bv8, le, align=1] %3
 %5:bv64 = add %1, 8192:bv64
 %6:bv1 = eq %1, 0:bv64
 %7:bv8 = xor %4, 1:bv8
 %8:bv8 = select %6, %4, %4
 write_mem[bv8, le, align=1] %5, %8
 %9:bv64 = add %1, 1:bv64
 jump head(%9)
exit: ret %1
}";

fn copy_plan<'a>(s: &mut Solver, body: &'a Body) -> Result<(ProofPlan<'a>, Term), Error> {
    let mut plan = ProofPlan::new(s, body)?;
    let n = plan.entry().value(ValueId(0))?;
    let from = s.bv_u64(4096, 64);
    let to = s.bv_u64(8192, 64);
    let src = plan.slice(s, from, n)?;
    let dst = plan.slice(s, to, n)?;
    let input: Snapshot = src.snapshot();
    plan.reads(src).modifies(dst);
    let buffers = plan.disjoint(s, &[src, dst])?;
    let stack = plan.sysv_layout(s, 0, &[src, dst])?;
    let eight = s.bv_u64(8, 64);
    let small = s.bvule(n, eight);
    let requested = s.and(&[small, buffers, stack]);

    let mut head = plan.cut(s, BlockId(1))?;
    let i = head.state().value(ValueId(1))?;
    let prefix = bytes_eq(s, "prefix", head.state().ram(), dst, input, i)?;
    let length = Unsigned::word(s, n)?;
    let used = Unsigned::word(s, i)?;
    head.assert("cursor", s.bvule(i, n))?
        .for_all(prefix)?
        .decreases([length.minus(s, used)?]);

    let exit = plan.exit().ram();
    let frame = frame_outside(s, "other bytes", plan.entry().ram(), exit, &[dst])?;
    let count = s.eq(plan.exit().returns()[0], n);
    plan.ensures("length", count)?
        .for_all(bytes_eq(s, "copied", exit, dst, input, n)?)?
        .for_all(frame)?;
    Ok((plan, requested))
}

#[test]
fn copy_theorem_and_replayed_one_byte_mutant() -> Test {
    let mut s = Solver::new();
    let body = ir(16, COPY)?;
    let (plan, domain) = copy_plan(&mut s, &body)?;
    let before = s.stats();
    assert_eq!(before.terms, s.len());
    let live: SealedTheorem = plan.check_with_replay(&mut s, domain, 5, 128)?;
    let delta = s.stats().delta_since(&before);
    let last: &CheckTelemetry = s.last_check_telemetry();
    assert!(last.historical_terms > 0);
    assert!(delta.fresh_gates >= last.fresh_gates);
    assert!(delta.linear_work >= delta.gf2_packed_work);
    live.summary()
        .require(TerminationStatus::Total, Scope::Conditional)?;
    assert_eq!(live.summary().scope(), Scope::Conditional);
    assert_eq!(
        live.summary()
            .require(TerminationStatus::Total, Scope::Closed),
        Err(Error::ConditionalDependency)
    );
    let bytes = live.canonical_json()?;
    assert_eq!(
        plan.recheck(&mut s, domain, 5, &bytes)?.canonical_json()?,
        bytes
    );

    let mutant = ir(16, &COPY.replace("select %6, %4", "select %6, %7"))?;
    let (plan, domain) = copy_plan(&mut s, &mutant)?;
    let d = diagnostic(plan.check(&mut s, domain, 5).expect_err("corrupt prefix"));
    assert_eq!(d.classification, Classification::RefutedCutObligation);
    assert!(d.replay.is_none());
    let d = diagnostic(
        plan.check_with_replay(&mut s, domain, 5, 128)
            .expect_err("corrupt copy"),
    );
    assert_eq!(
        d.classification,
        Classification::EntryReplayedCounterexample,
        "{d}"
    );
    assert_eq!((d.from, d.to), (Origin::Cut(1), 1));
    assert_eq!(d.clause, "prefix");
    assert_eq!(d.index.as_deref(), Some("0x0"));
    assert!(d.values.iter().any(|(name, _)| name == "entry.%0"));
    assert!(d.universals.iter().any(|name| name == "prefix"));
    assert!(d.hints.iter().any(|hint| hint.contains("ReadMem")));
    let replay = d.replay.as_ref().expect("interpreter witness");
    assert_eq!(replay.clause, "copied");
    assert_eq!(replay.index.as_deref(), Some("0x0"));
    let text = d.to_string();
    assert!(text.contains("entry replay") && text.contains("in scope:") && text.contains("j=0x0"));
    let short = diagnostic(
        plan.check_with_replay(&mut s, domain, 5, 1)
            .expect_err("clipped replay"),
    );
    assert_eq!(short.classification, Classification::InconclusiveReplay);
    assert!(short.replay.is_none());
    Ok(())
}

const RUNS: &str = "fn @runs(%0:bv8) -> bv8 {
entry: jump pack(0:bv8)
pack(%1:bv8):
 %2:bv1 = ult %1, %0
 br_if %2, grow, unpack(0:bv8)
grow:
 %3:bv64 = zext[bv64] %1
 %4:bv64 = add %3, 8192:bv64
 write_mem[bv8, le, align=1] %4, 7:bv8
 %5:bv8 = add %1, 1:bv8
 jump pack(%5)
unpack(%6:bv8):
 %7:bv1 = ult %6, %0
 br_if %7, consume, done
consume:
 %8:bv64 = zext[bv64] %6
 %9:bv64 = add %8, 8192:bv64
 %10:bv8 = read_mem[bv8, le, align=1] %9
 %11:bv1 = eq %10, 7:bv8
 %12:bv8 = add %6, 1:bv8
 br_if %11, unpack(%12), bad
done: ret %6
bad: trap_exit[55]
}";

#[derive(Clone, Copy, PartialEq)]
enum Change {
    None,
    WrongRun,
    ShortMap,
    NoHints,
}

fn offsets(s: &mut Terms, name: &str, map: Map, hi: Term) -> Result<Universal, Error> {
    let zero = s.bv_zero(8);
    forall(s, name, zero, hi, |s, j| {
        let at = map.select(s, j)?;
        Ok(s.eq(at, j))
    })
}

fn runs(change: Change) -> Result<Result<SealedTheorem, CheckError>, Error> {
    let body = ir(17, RUNS)?;
    let mut s = Solver::new();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let n = plan.entry().value(ValueId(0))?;
    let zero = s.bv_zero(8);
    let one = s.bv_u64(1, 8);
    let seven = s.bv_u64(7, 8);
    let max = s.bv_ones(8);
    let requested = s.bvult(n, max);
    let len = s.zext(n, 56);
    let base = s.bv_u64(8192, 64);
    let start = s.bv_zero(64);
    let bytes = plan.slice(&mut s, base, len)?;
    plan.reads(bytes)
        .modifies(bytes)
        .ghost_map(&mut s, "P", 8, zero)?
        .ghost(&mut s, "k", zero)?;
    let length = Unsigned::word(&mut s, n)?;

    let mut first = plan.cut(&mut s, BlockId(1))?;
    let i = first.state().value(ValueId(1))?;
    let k = first.state().ghost("k")?;
    let map = first.state().ghosts().map(&s, "P")?;
    let hi = s.bvadd(k, one);
    let written = s.zext(i, 56);
    let filled = all_bytes(
        &mut s,
        "filled",
        first.state().ram(),
        bytes,
        start,
        written,
        seven,
    )?;
    let used = Unsigned::word(&mut s, i)?;
    first
        .assert("k tracks i", s.eq(k, i))?
        .assert("pack bound", s.bvule(i, n))?
        .for_all(offsets(&mut s, "offsets", map, hi)?)?
        .for_all(filled)?
        .decreases([Unsigned::constant(&mut s, 1), length.minus(&mut s, used)?]);

    // Both updates refer to old k. Here each run has length r=1.
    let mut grow = plan.point(&mut s, BlockId(2))?;
    let i = grow.state().value(ValueId(1))?;
    let k = grow.state().ghost("k")?;
    let map = grow.state().ghosts().map(&s, "P")?;
    let next = s.bvadd(k, one);
    let end = if change == Change::ShortMap {
        next
    } else {
        s.bvadd(next, one)
    };
    let r = if change == Change::WrongRun {
        zero
    } else {
        one
    };
    let value = s.bvadd(i, r);
    let post = offsets(&mut s, "append", map, end)?;
    grow.update(0, "k", next)?
        .split_store(&mut s, 0, "P", next, value, post)?;

    let mut second = plan.cut(&mut s, BlockId(3))?;
    let i = second.state().value(ValueId(6))?;
    let k = second.state().ghost("k")?;
    let map = second.state().ghosts().map(&s, "P")?;
    let end = s.bvadd(n, one);
    let full = all_bytes(
        &mut s,
        "runs",
        second.state().ram(),
        bytes,
        start,
        len,
        seven,
    )?;
    let used = Unsigned::word(&mut s, i)?;
    second
        .assert("frozen count", s.eq(k, n))?
        .assert("unpack bound", s.bvule(i, n))?
        .for_all(offsets(&mut s, "complete", map, end)?)?
        .for_all(full)?
        .decreases([Unsigned::constant(&mut s, 0), length.minus(&mut s, used)?]);

    // The block parameter i and the actual bv64 ReadMem are native triggers.
    // Neither gives the logical bv8 index i+1 needed by this scalar goal.
    let mut consume = plan.point(&mut s, BlockId(4))?;
    let i = consume.state().value(ValueId(6))?;
    let next = s.bvadd(i, one);
    let map = consume.state().ghosts().map(&s, "P")?;
    let at = map.select(&mut s, next)?;
    consume.assert("next offset", s.eq(at, next))?;
    if change != Change::NoHints {
        consume.auto_instantiate(&mut s, &[])?;
    }
    let map = plan.exit().ghosts().map(&s, "P")?;
    let returned = s.eq(plan.exit().returns()[0], n);
    plan.ensures("decoded length", returned)?
        .for_all(offsets(&mut s, "final P", map, end)?)?;
    Ok(plan.check(&mut s, requested, 16))
}

#[test]
fn two_loops_split_the_store_and_instantiate_cursor_and_actual_read() -> Test {
    let proof = runs(Change::None)??;
    assert_eq!(proof.summary().termination(), TerminationStatus::Total);
    for (change, label) in [
        (Change::WrongRun, "append: j == key"),
        (Change::ShortMap, "append: lo <= key < hi"),
        (Change::NoHints, "next offset"),
    ] {
        let d = diagnostic(runs(change)?.expect_err("invalid offset proof"));
        assert_eq!(d.clause, label, "{d}");
        assert_eq!(d.classification, Classification::OneStepCutWitness);
    }
    Ok(())
}

#[test]
fn store_split_covers_both_untouched_sides_and_rejects_bad_sorts() -> Test {
    let body = ir(18, "fn @store() -> () { entry: ret }")?;
    for (bad, label) in [(0, "store: j < key"), (2, "store: j > key")] {
        let mut s = Solver::new();
        let mut plan = ProofPlan::new(&mut s, &body)?;
        let zero = s.bv_zero(8);
        let key = s.bv_u64(1, 8);
        let hi = s.bv_u64(3, 8);
        let wrong = s.bv_u64(bad, 8);
        plan.ghost_map(&mut s, "P", 8, zero)?;
        let mut p = plan.point(&mut s, BlockId(0))?;
        let map = p.state().ghosts().map(&s, "P")?;
        let post = forall(&mut s, "store", zero, hi, |s, j| {
            let at = map.select(s, j)?;
            let changed = s.eq(j, key);
            let extra = s.eq(j, wrong);
            let nonzero = s.or2(changed, extra);
            let expected = s.ite(nonzero, key, zero);
            Ok(s.eq(at, expected))
        })?;
        let ill_typed = s.bv_zero(16);
        assert!(matches!(
            p.split_store(&mut s, 0, "P", key, ill_typed, post.clone()),
            Err(Error::InvalidTerm)
        ));
        p.split_store(&mut s, 0, "P", key, key, post)?;
        let all = s.tt();
        let d = diagnostic(plan.check(&mut s, all, 1).expect_err("untouched side"));
        assert_eq!(d.clause, label);
        assert_eq!(d.index, Some(format!("{bad:#x}")));
    }
    Ok(())
}

#[test]
fn split_store_proves_the_new_map_dependent_interval() -> Test {
    let body = ir(24, "fn @grow() -> () { entry: ret }")?;
    for (change_lo, label) in [(false, "grow: j > key"), (true, "grow: lo <= key < hi")] {
        let mut s = Solver::new();
        let mut plan = ProofPlan::new(&mut s, &body)?;
        let zero = s.bv_zero(8);
        let one = s.bv_u64(1, 8);
        let two = s.bv_u64(2, 8);
        plan.ghost_map(&mut s, "P", 8, one)?;
        let mut p = plan.point(&mut s, BlockId(0))?;
        let map = p.state().ghosts().map(&s, "P")?;
        let count = map.select(&mut s, zero)?;
        // P[0] changes from 1 to 2. Either j=1 becomes a new obligation,
        // or the lower bound advances past the key.
        let lo = if change_lo { s.bvsub(count, one) } else { zero };
        let post = forall(&mut s, "grow", lo, count, |s, j| {
            let at = map.select(s, j)?;
            Ok(s.eq(at, two))
        })?
        .relative_to(&s, count)?;
        p.split_store(&mut s, 0, "P", zero, two, post)?;
        let all = s.tt();
        let d = diagnostic(plan.check(&mut s, all, 1).expect_err("post-store interval"));
        assert_eq!(d.clause, label);
        if !change_lo {
            assert_eq!(d.index.as_deref(), Some("0x1"));
        }
    }
    Ok(())
}

#[test]
fn split_store_rejects_cut_aliases_and_capture_without_poisoning_retry() -> Test {
    let body = ir(25, "fn @update() -> () { entry: jump apply\napply: ret }")?;
    let mut s = Solver::new();
    let zero = s.bv_zero(8);
    let one = s.bv_u64(1, 8);
    let block = BlockId(1);
    let mut plan = ProofPlan::new(&mut s, &body)?;
    plan.ghost_map(&mut s, "P", 8, zero)?;
    let mut cut = plan.cut(&mut s, block)?;
    let map = cut.state().ghosts().map(&s, "P")?;
    let post = offsets(&mut s, "cut", map, one)?;
    assert!(matches!(
        cut.split_store(&mut s, 0, "P", zero, zero, post.clone()),
        Err(Error::InvalidCut(1))
    ));
    let mut alias = plan.point(&mut s, block)?;
    assert!(matches!(
        alias.split_store(&mut s, 0, "P", zero, zero, post),
        Err(Error::InvalidCut(1))
    ));

    let mut plan = ProofPlan::new(&mut s, &body)?;
    plan.ghost_map(&mut s, "P", 8, zero)?;
    let mut p = plan.point(&mut s, block)?;
    let map = p.state().ghosts().map(&s, "P")?;
    let post = forall(&mut s, "write", zero, one, |s, j| {
        let at = map.select(s, j)?;
        Ok(s.eq(at, one))
    })?;
    let captured = s.bvadd(post.binder(), one);
    assert!(matches!(
        p.split_store(&mut s, 0, "P", zero, captured, post.clone()),
        Err(Error::IndexCapture)
    ));
    p.split_store(&mut s, 0, "P", zero, one, post)?;
    assert!(matches!(plan.cut(&mut s, block), Err(Error::InvalidCut(1))));
    let map = plan.exit().ghosts().map(&s, "P")?;
    let written = map.select(&mut s, zero)?;
    plan.ensures("retried update", s.eq(written, one))?;
    let all = s.tt();
    plan.check(&mut s, all, 2)?;
    Ok(())
}

#[test]
fn affine_projection_is_only_a_candidate_until_checked_on_the_original() -> Test {
    let v = |n| BvVal::from_u64(n, 2);
    let swap = LinearMap::new(vec![v(2), v(1)])?;
    let manual = AffineMap::new(swap.then(&swap)?, v(2))?;
    let fitted = solve_gf2_linear(&[(v(0), v(2)), (v(1), v(3)), (v(3), v(1))])?;
    assert_eq!(manual, fitted);
    assert!(solve_gf2_linear(&[(v(0), v(1)), (v(0), v(2))]).is_err());
    assert_eq!(solve_gf2_linear(&[]), Err(Error::InvalidTerm));
    assert_eq!(
        AffineMap::new(swap, BvVal::zero(3)),
        Err(Error::InvalidTerm)
    );
    let body = ir(
        19,
        "fn @step(%0:bv2) -> bv2 { entry:\n %1:bv2 = xor %0, 3:bv2\n ret %1 }",
    )?;
    let mut s = Solver::new();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let x = plan.entry().value(ValueId(0))?;
    let y = plan.exit().returns()[0];
    let wide = s.declare_bv("wrong width", 3);
    let before = s.len();
    assert_eq!(
        fitted.apply_with_init(&mut s, wide, &BvVal::from_u64(5, 3)),
        Err(Error::InvalidTerm)
    );
    assert_eq!(s.len(), before, "invalid initialization allocated terms");
    let seeded = fitted.apply_with_init(&mut s, x, &v(1))?;
    let projected = manual.linear().apply(&mut s, x)?;
    let xorout = s.bv(v(3));
    let after = s.bvxor(projected, xorout);
    plan.ensures("affine", s.eq(y, seeded))?
        .ensures("manual", s.eq(y, after))?;
    let all = s.tt();
    plan.check(&mut s, all, 1)?;
    let unseeded = fitted.apply(&mut s, x)?;
    plan.ensures("missing init", s.eq(y, unseeded))?;
    let d = diagnostic(
        plan.check(&mut s, all, 1)
            .expect_err("candidate not a fact"),
    );
    assert_eq!(d.clause, "missing init");
    Ok(())
}

#[test]
fn multiword_fit_keeps_low_bit_first_columns_and_high_output_rows() -> Test {
    let constant = 0xa5bc_6677;
    let mut samples = vec![(BvVal::zero(128), BvVal::from_u64(constant, 32))];
    let mut columns = Vec::new();
    for i in 0..128 {
        let column = 1u64 << (i % 32);
        samples.push((
            BvVal::from_u128(1u128 << i, 128),
            BvVal::from_u64(column ^ constant, 32),
        ));
        columns.push(BvVal::from_u64(column, 32));
    }
    let fitted = solve_gf2_linear(&samples)?;
    assert_eq!(fitted.constant().low_u64(), constant);
    assert_eq!(fitted.linear().columns(), columns);
    Ok(())
}

#[test]
fn dense_512_to_32_fit_recovers_all_columns_and_offset() -> Test {
    let word = |x: u32| BvVal::from_u64(u64::from(x), 32);
    let columns: Vec<_> = (0..512u32)
        .map(|i| (i + 17).wrapping_mul(0x9e37_79b9).rotate_left(i % 32))
        .collect();
    let offset = 0xa5bc_6677;
    let full = columns.iter().fold(offset, |acc, &column| acc ^ column);
    let mut samples = Vec::with_capacity(513);
    samples.push((BvVal::ones(512), word(full)));
    for (i, &column) in columns.iter().enumerate() {
        let mut input = [u64::MAX; 8];
        input[i / 64] ^= 1 << (i % 64);
        samples.push((BvVal::from_limbs(512, &input), word(full ^ column)));
    }
    let fitted = solve_gf2_linear(&samples)?;
    assert_eq!(fitted.constant(), &word(offset));
    assert!(
        fitted
            .linear()
            .columns()
            .iter()
            .map(BvVal::low_u64)
            .eq(columns.into_iter().map(u64::from))
    );
    Ok(())
}

#[test]
fn packed_fit_keeps_free_columns_zero_and_detects_conflicting_high_bits() -> Test {
    let zero = BvVal::zero(3);
    let one = BvVal::from_u64(1, 3);
    let high = BvVal::from_limbs(65, &[5, 1]);
    let samples = [(zero.clone(), high.clone()), (one, BvVal::zero(65))];
    let fitted = solve_gf2_linear(&samples)?;
    assert_eq!(fitted.constant(), &high);
    assert_eq!(
        fitted.linear().columns(),
        &[high.clone(), BvVal::zero(65), BvVal::zero(65)]
    );
    let conflict = [(zero.clone(), high), (zero, BvVal::from_u64(5, 65))];
    assert!(matches!(
        solve_gf2_linear(&conflict),
        Err(Error::Unsupported(_))
    ));
    Ok(())
}

#[test]
fn exact_domain_reserved_names_and_canonical_live_recheck() -> Test {
    let body = ir(20, "fn @id(%0:bv8) -> bv8 { entry: ret %0 }")?;
    let mut s = Solver::new();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let x = plan.entry().value(ValueId(0))?;
    let zero = s.bv_zero(8);
    let empty = s.ff();
    let all = s.tt();
    assert_eq!(
        plan.check(&mut s, empty, 1).expect_err("vacuous"),
        CheckError::Kernel(Error::EmptyDomain(Origin::Entry))
    );
    assert!(matches!(
        plan.ensures(Universal::FRAME_LABEL, all),
        Err(Error::DuplicateLabel(_))
    ));
    let name = Universal::call_label(BlockId(3), "private");
    assert!(matches!(
        forall(&mut s, name, zero, zero, |s, _| Ok(s.tt())),
        Err(Error::DuplicateLabel(_))
    ));
    let reserved = Universal::new(&mut s, "@proof/other", zero, zero, |s, _| Ok(s.tt()))?;
    assert!(matches!(
        plan.for_all(reserved),
        Err(Error::DuplicateLabel(_))
    ));
    let uf = s.declare_fun("not-abv", &[Sort::BitVec(8)], Sort::Bool);
    assert!(matches!(
        forall(&mut s, "uf", zero, x, |s, j| Ok(s.apply(uf, &[j]))),
        Err(Error::InvalidTerm)
    ));
    plan.for_all(forall(&mut s, "empty", x, zero, |s, _| Ok(s.ff()))?)?;
    let id = s.eq(x, plan.exit().returns()[0]);
    plan.ensures("identity", id)?;
    let checked = plan.check(&mut s, all, 1)?;
    let bytes = checked.canonical_json()?;
    let mut dto: Certificate = serde_json::from_slice(&bytes)?;
    assert_eq!(dto.profile, THEOREM_CERT_PROFILE);
    assert_eq!(dto.version, THEOREM_CERT_VERSION);
    dto.subjects
        .get_mut(&dto.root)
        .expect("root")
        .environment
        .clear();
    assert_eq!(
        plan.recheck(&mut s, all, 1, &dto.canonical_json()?)
            .expect_err("tampered"),
        CheckError::Mismatch
    );
    let padded = [bytes.as_slice(), b"\n"].concat();
    assert_eq!(
        plan.recheck(&mut s, all, 1, &padded)
            .expect_err("noncanonical"),
        CheckError::Mismatch
    );
    let narrow = s.eq(x, zero);
    plan.requires(&mut s, narrow)?;
    for error in [
        plan.check(&mut s, all, 1).expect_err("narrow"),
        plan.check_with_replay(&mut s, all, 1, 10)
            .expect_err("narrow replay"),
        plan.recheck(&mut s, all, 1, &bytes)
            .expect_err("must run live plan"),
    ] {
        assert_eq!(error, CheckError::Kernel(Error::NarrowedDomain));
    }
    Ok(())
}

#[test]
fn repeated_call_labels_are_scoped_and_partial_cannot_discharge_total() -> Test {
    let child = ir(
        32,
        "fn @inc() -> () { entry:
 %0:bv64 = read_reg[0, bv64]
 %1:bv64 = add %0, 1:bv64
 write_reg[0, bv64] %1
 ret }",
    )?;
    let parent = ir(
        48,
        "fn @twice() -> bv64 {
entry: call 0:bv32, 32:bv64, again
again: call 0:bv32, 32:bv64, exit
exit:
 %0:bv64 = read_reg[0, bv64]
 ret %0 }",
    )?;
    let mut s = Solver::new();
    let all = s.tt();
    let zero = s.bv_zero(64);
    let one = s.bv_u64(1, 64);
    let two = s.bv_u64(2, 64);
    let rax = X86Reg::RAX.id();
    let mut sub = ProofPlan::new(&mut s, &child)?;
    let lo = sub.entry().reg(rax)?;
    let hi = s.bvadd(lo, one);
    let result = sub.exit().reg(rax)?;
    sub.for_all(forall(&mut s, "step", lo, hi, |s, j| {
        let plus = s.bvadd(j, one);
        Ok(s.eq(result, plus))
    })?)?;
    let total = sub.check_with_replay(&mut s, all, 1, 16)?;
    let rechecked = sub.recheck(&mut s, all, 1, &total.canonical_json()?)?;
    let partial = sub.partial().check(&mut s, all, 1)?;
    let mut other = Solver::new();
    let mut foreign = ProofPlan::new(&mut other, &parent)?;
    assert!(matches!(
        foreign.call_summary(BlockId(0), &total),
        Err(Error::InvalidTerm)
    ));
    assert_eq!(
        partial
            .summary()
            .require(TerminationStatus::Total, Scope::Conditional),
        Err(Error::PartialDependency)
    );
    let mut compose = |proof: &SealedTheorem, index| -> Result<_, Error> {
        let mut plan = ProofPlan::new(&mut s, &parent)?;
        let requested = s.eq(plan.entry().reg(rax)?, zero);
        plan.call_summary(BlockId(0), proof)?
            .call_summary(BlockId(1), proof)?;
        plan.point(&mut s, BlockId(2))?
            .instantiate(Universal::call_label(BlockId(0), "step"), zero)
            .instantiate(Universal::call_label(BlockId(1), "step"), index);
        let twice = s.eq(plan.exit().returns()[0], two);
        plan.ensures("twice", twice)?;
        Ok(plan.check(&mut s, requested, 3))
    };
    let twice = compose(&total, one)??;
    assert_eq!(twice.summary().children().len(), 1);
    let d = diagnostic(compose(&rechecked, zero)?.expect_err("second lower bound"));
    assert_eq!(d.clause, "@proof/call/1/step: lo <= index < hi");
    assert_eq!(
        compose(&partial, one)?.expect_err("partial child"),
        CheckError::Kernel(Error::PartialDependency)
    );
    Ok(())
}

#[test]
fn both_memory_permissions_and_extensional_last_byte_are_checked() -> Test {
    let body = ir(
        21,
        "fn @lane() -> () { entry:
 %0:bv16 = read_mem[bv16, le, align=1] 128:bv64
 write_mem[bv16, le, align=1] 128:bv64, %0
 ret }",
    )?;
    let mut s = Solver::new();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let base = s.bv_u64(128, 64);
    let one = s.bv_u64(1, 64);
    let two = s.bv_u64(2, 64);
    let short = plan.slice(&mut s, base, one)?;
    let full = plan.slice(&mut s, base, two)?;
    plan.reads(short).modifies(short);
    let all = s.tt();
    let d = diagnostic(plan.check(&mut s, all, 1).expect_err("short read"));
    assert_eq!(d.clause, "reads byte +1");
    plan.reads(full);
    let d = diagnostic(plan.check(&mut s, all, 1).expect_err("short store"));
    assert_eq!(d.clause, "modifies byte +1");
    plan.modifies(full);
    let guarded = bytes_eq(
        &mut s,
        "short snapshot",
        plan.exit().ram(),
        full,
        short.snapshot(),
        two,
    )?;
    plan.for_all(guarded)?;
    let d = diagnostic(plan.check(&mut s, all, 1).expect_err("out of snapshot"));
    assert_eq!(d.clause, "short snapshot");
    assert_eq!(d.index.as_deref(), Some("0x1"));

    let body = ir(
        22,
        "fn @last() -> () { entry:
 write_mem[bv8, le, align=1] 18446744073709551615:bv64, 1:bv8
 ret }",
    )?;
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let top = s.bv_ones(64);
    let last = plan.slice(&mut s, top, one)?;
    plan.modifies(last);
    let unchanged = frame_outside(
        &mut s,
        "nothing changed",
        plan.entry().ram(),
        plan.exit().ram(),
        &[],
    )?;
    plan.for_all(unchanged)?;
    let d = diagnostic(plan.check(&mut s, all, 1).expect_err("last byte changed"));
    assert_eq!(d.clause, "nothing changed");
    assert_eq!(d.index.as_deref(), Some("0xffffffffffffffff"));
    Ok(())
}

#[test]
fn discovered_relative_read_only_fires_inside_both_bounds() -> Test {
    let body = ir(
        23,
        "fn @byte(%0:bv64) -> () { entry:
 write_mem[bv8, le, align=1] 4097:bv64, 23:bv8
 jump cut
cut: ret }",
    )?;
    let mut s = Solver::new();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let offset = plan.entry().value(ValueId(0))?;
    let base = s.bv_u64(4096, 64);
    let lo = s.bv_u64(1, 64);
    let hi = s.bv_u64(2, 64);
    let len = s.bv_u64(3, 64);
    let value = s.bv_u64(23, 8);
    let span = plan.slice(&mut s, base, len)?;
    plan.modifies(span);
    let at = s.bvadd(base, offset);
    let mut cut = plan.cut(&mut s, BlockId(1))?;
    let ram = cut.state().ram();
    let read = s.select(ram, at);
    cut.for_all(all_bytes(&mut s, "written", ram, span, lo, hi, value)?)?
        .auto_instantiate(&mut s, &[read])?;
    let result = s.select(plan.exit().ram(), at);
    plan.ensures("chosen byte", s.eq(result, value))?;
    let hit = s.eq(offset, lo);
    plan.check(&mut s, hit, 2)?;
    let zero = s.bv_zero(64);
    for miss in [zero, hi] {
        let domain = s.eq(offset, miss);
        let d = diagnostic(plan.check(&mut s, domain, 2).expect_err("invalid trigger"));
        assert_eq!(d.clause, "chosen byte");
    }
    Ok(())
}

#[test]
fn downstream_gba_read_uses_the_full_physical_delta_for_a_bv32_cut() -> Test {
    let body = Body::parse(
        MachineKind::GbaAapcs,
        Address {
            context: ContextId(0),
            pc: 0x0800_0000,
        },
        "fn @probe(%0:bv64) -> () { entry:
 write_mem[bv8, le, align=1] 4097:bv32, 23:bv8
 jump cut
cut: jump resume
resume: ret }",
    )?;
    let mut s = Solver::new();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    let address = plan.entry().value(ValueId(0))?;
    let base = s.bv_u64(4096, 32);
    let lo = s.bv_u64(1, 32);
    let hi = s.bv_u64(2, 32);
    let len = s.bv_u64(3, 32);
    let value = s.bv_u64(23, 8);
    let span = plan.slice(&mut s, base, len)?;
    plan.modifies(span);
    let mut cut = plan.cut(&mut s, BlockId(1))?;
    let ram = cut.state().ram();
    cut.for_all(all_bytes(&mut s, "written", ram, span, lo, hi, value)?)?;

    let mut resume = plan.point(&mut s, BlockId(2))?;
    let read = s.select(resume.state().ram(), address);
    resume.auto_instantiate(&mut s, &[read])?;
    // Only the hint uses the full address. An unchecked truncation would
    // prove the same low-byte goal for both 4097 and 2^32 + 4097.
    let low = s.extract(address, 31, 0);
    let physical = s.zext(low, 32);
    let byte = s.select(plan.exit().ram(), physical);
    plan.ensures("low byte", s.eq(byte, value))?;
    let hit = s.bv_u64(4097, 64);
    let domain = s.eq(address, hit);
    plan.check(&mut s, domain, 3)?;
    for miss in [(1u64 << 32) + 4097, 4095, 4096, 4098] {
        let key = s.bv_u64(miss, 64);
        let domain = s.eq(address, key);
        let d = diagnostic(plan.check(&mut s, domain, 3).expect_err("invalid offset"));
        assert_eq!(d.from, Origin::Cut(1));
        assert_eq!(d.clause, "low byte");
    }
    Ok(())
}

#[test]
fn scanned_store_chains_dispatch_both_absolute_and_relative_cut_facts() -> Test {
    let body = ir(
        26,
        "fn @keys(%0:bv64) -> () { entry:
 write_mem[bv8, le, align=1] 4097:bv64, 23:bv8
 write_mem[bv8, le, align=1] 4098:bv64, 41:bv8
 jump cut
cut: jump resume
resume: ret }",
    )?;
    for hint_block in [BlockId(1), BlockId(2)] {
        for scan_store in [false, true] {
            let mut s = Solver::new();
            let mut plan = ProofPlan::new(&mut s, &body)?;
            let unknown = plan.entry().value(ValueId(0))?;
            let base = s.bv_u64(4096, 64);
            let one = s.bv_u64(1, 64);
            let two = s.bv_u64(2, 64);
            let three = s.bv_u64(3, 64);
            let first = s.bvadd(base, one);
            let second = s.bvadd(base, two);
            let end = s.bvadd(base, three);
            let a = s.bv_u64(23, 8);
            let b = s.bv_u64(41, 8);
            let span = plan.slice(&mut s, base, three)?;
            plan.modifies(span);
            let mut cut = plan.cut(&mut s, BlockId(1))?;
            let ram = cut.state().ram();
            cut.for_all(all_bytes(&mut s, "relative", ram, span, one, two, a)?)?;
            cut.for_all(forall(&mut s, "absolute", second, end, |s, j| {
                let read = s.select(ram, j);
                Ok(s.eq(read, b))
            })?)?;

            let mut hints = plan.point(&mut s, hint_block)?;
            let ram = hints.state().ram();
            let overlay = s.store(ram, unknown, b);
            let key = if scan_store {
                s.store(overlay, first, a)
            } else {
                s.select(overlay, first)
            };
            let absolute = s.select(ram, second);
            hints.auto_instantiate(&mut s, &[key, absolute])?;
            let left = s.select(plan.exit().ram(), first);
            let right = s.select(plan.exit().ram(), second);
            plan.ensures("relative byte", s.eq(left, a))?
                .ensures("absolute byte", s.eq(right, b))?;
            let all = s.tt();
            plan.check(&mut s, all, 3)?;
        }
    }
    Ok(())
}

#[test]
fn callee_frame_justifies_last_byte_by_native_load_or_scanned_read() -> Test {
    let child = ir(
        64,
        "fn @set() -> () { entry:
 write_mem[bv8, le, align=1] 4097:bv64, 23:bv8
 ret }",
    )?;
    let mut s = Solver::new();
    let all = s.tt();
    let one = s.bv_u64(1, 64);
    let two = s.bv_u64(2, 64);
    let base = s.bv_u64(4096, 64);
    let addr = s.bvadd(base, one);
    let top = s.bv_ones(64);
    let value = s.bv_u64(23, 8);
    let mut sub = ProofPlan::new(&mut s, &child)?;
    let span = sub.slice(&mut s, base, two)?;
    let last = sub.slice(&mut s, top, one)?;
    // The automatic frame permits clobbering the last byte.
    sub.modifies(span).modifies(last);
    let before = sub.entry().ram();
    let after = sub.exit().ram();
    sub.for_all(frame_outside(&mut s, "strict", before, after, &[span])?)?
        .for_all(all_bytes(&mut s, "written", after, span, one, two, value)?)?;
    let proof = sub.check(&mut s, all, 1)?;

    for native in [true, false] {
        let caller = if native {
            ir(
                80,
                "fn @load() -> bv8 { entry: call 0:bv32, 64:bv64, resume
resume:
 %0:bv8 = read_mem[bv8, le, align=1] 18446744073709551615:bv64
 ret %0 }",
            )?
        } else {
            ir(
                80,
                "fn @hint() -> () { entry: call 0:bv32, 64:bv64, resume
resume: ret }",
            )?
        };
        let mut plan = ProofPlan::new(&mut s, &caller)?;
        let span = plan.slice(&mut s, base, two)?;
        let last = plan.slice(&mut s, top, one)?;
        plan.modifies(span)
            .modifies(last)
            .reads(last)
            .call_summary(BlockId(0), &proof)?;
        let mut resume = plan.point(&mut s, BlockId(1))?;
        let ram = resume.state().ram();
        let written = s.select(ram, addr);
        resume.assert("relative call fact", s.eq(written, value))?;
        if native {
            resume.auto_instantiate(&mut s, &[])?;
        } else {
            let read = s.select(ram, top);
            resume.auto_instantiate(&mut s, &[read])?;
        }
        let original = s.select(plan.entry().ram(), top);
        let result = if native {
            plan.exit().returns()[0]
        } else {
            s.select(plan.exit().ram(), top)
        };
        plan.ensures("last byte", s.eq(result, original))?;
        plan.check(&mut s, all, 2)?;
    }
    Ok(())
}

#[test]
fn layouts_reject_nonentry_buffers_before_mutating_the_plan() -> Test {
    for kind in [SYSV, MachineKind::X86Win64Pe32Plus] {
        let body = Body::parse(
            kind,
            Address {
                context: ContextId(0),
                pc: 96,
            },
            "fn @store() -> () { entry:
 write_mem[bv8, le, align=1] 128:bv64, 7:bv8
 jump cut
cut: ret }",
        )?;
        let mut s = Solver::new();
        let mut plan = ProofPlan::new(&mut s, &body)?;
        let base = s.bv_u64(128, 64);
        let other = s.bv_u64(256, 64);
        let one = s.bv_u64(1, 64);
        let buf = plan.slice(&mut s, base, one)?;
        let next = plan.slice(&mut s, other, one)?;
        let cut = plan.cut(&mut s, BlockId(1))?.state().ram();
        for ram in [cut, plan.exit().ram()] {
            let wrong = buf.at(&s, ram)?;
            assert_eq!(plan.disjoint(&mut s, &[wrong]), Err(Error::InvalidTerm));
            assert_eq!(
                plan.disjoint(&mut s, &[buf, next, wrong]),
                Err(Error::InvalidTerm)
            );
            let layout = if kind == SYSV {
                plan.sysv_layout(&mut s, 16, &[buf, wrong])
            } else {
                plan.win64_layout(&mut s, 16, &[buf, wrong])
            };
            assert_eq!(layout, Err(Error::InvalidTerm));
        }
        let layout = plan.layout();
        assert!(
            layout.reads.is_empty() && layout.modifies.is_empty() && layout.disjoint.is_empty()
        );
        plan.modifies(buf);
        let all = s.tt();
        plan.check(&mut s, all, 2)?;
    }
    Ok(())
}

#[test]
fn machine_entries_match_whole_instructions_not_flow_blocks() -> Test {
    // NOP; CMP RAX,RDX; RET. NOP can be term-only; RET has guard blocks.
    let body = Body::x86_bytes(SYSV, 0x1000, &[0x90, 0x48, 0x39, 0xd0, 0xc3], 0x1000, 3)?;
    assert_eq!(body.block_at(0x1000)?, BlockId(0));
    assert_eq!(body.unique_instruction_block(&[0x90])?, BlockId(0));
    assert_eq!(
        body.unique_instruction_block(&[0x48, 0x39, 0xd0])?,
        body.block_at(0x1001)?
    );
    assert_eq!(
        body.unique_instruction_block(&[0xc3])?,
        body.block_at(0x1004)?
    );
    assert!(matches!(body.block_at(0x1002), Err(Error::Unsupported(m))
        if m.contains("no matching") && m.contains("0x1002")));
    assert!(
        matches!(body.unique_instruction_block(&[]), Err(Error::Unsupported(m))
        if m.contains("no matching") && m.contains("[]"))
    );
    assert!(
        matches!(body.unique_instruction_block(&[0x48, 0x39]), Err(Error::Unsupported(m))
        if m.contains("no matching") && m.contains("[48, 39]"))
    );
    Ok(())
}

#[test]
fn repeated_instruction_bytes_report_pcs_in_address_order() -> Test {
    // Start at the higher NOP and jump back to the lower one.
    let body = Body::x86_bytes(SYSV, 0x1000, &[0x90, 0xc3, 0x90, 0xeb, 0xfb], 0x1002, 4)?;
    let Err(Error::Unsupported(message)) = body.unique_instruction_block(&[0x90]) else {
        panic!("two NOPs must not select a block");
    };
    assert!(message.contains("ambiguous"));
    assert!(
        message
            .split_once("0x1000")
            .is_some_and(|(_, rest)| rest.contains("0x1002"))
    );
    Ok(())
}

#[test]
fn linked_call_lookup_uses_the_transfer_not_setup_or_resume() -> Test {
    // Direct call to 0x1020, then CALL RAX and RET.
    let bytes = [0xe8, 0x1b, 0, 0, 0, 0xff, 0xd0, 0xc3];
    let body = Body::x86_bytes(SYSV, 0x1000, &bytes, 0x1000, 3)?;
    let site = body.call_site_to(0x1020)?;
    assert!(matches!(
        body.function().blocks[site.0 as usize].term,
        ast::Term::Call { .. }
    ));
    assert_eq!(body.unique_instruction_block(&bytes[..5])?, BlockId(0));
    assert!(
        matches!(body.call_site_to(0x1005), Err(Error::Unsupported(m))
        if m.contains("no matching") && m.contains("0x1005"))
    );

    // A second direct call to 0x1020 precedes the first in traversal order.
    let bytes = [0xe8, 0x1b, 0, 0, 0, 0xc3, 0xe8, 0x15, 0, 0, 0, 0xeb, 0xf3];
    let body = Body::x86_bytes(SYSV, 0x1000, &bytes, 0x1006, 4)?;
    let Err(Error::Unsupported(message)) = body.call_site_to(0x1020) else {
        panic!("two calls must not select a site");
    };
    assert!(message.contains("ambiguous") && message.contains("0x1020"));
    assert!(
        message
            .split_once("0x1000")
            .is_some_and(|(_, rest)| rest.contains("0x1006"))
    );
    Ok(())
}

#[test]
fn supplied_ir_has_no_machine_locations() -> Test {
    let body = ir(0x1000, "fn @empty() -> () { entry: ret }")?;
    assert_eq!(body.block_at(0x1000), Err(Error::AbiMismatch));
    assert_eq!(
        body.unique_instruction_block(&[0xc3]),
        Err(Error::AbiMismatch)
    );
    assert_eq!(body.call_site_to(0x1000), Err(Error::AbiMismatch));
    Ok(())
}

#[test]
fn lossless_ret_abi_geometry_and_frozen_authority() -> Test {
    let win = MachineKind::X86Win64Pe32Plus;
    for (kind, frame, address, valid) in [
        (SYSV, 0, 0x3008, true),
        (SYSV, 0, 0x3000, false),
        (SYSV, 16, 8, false),
        (SYSV, 0, u64::MAX - 7, false),
        (SYSV, 0, u64::MAX - 23, true),
        (win, 0, u64::MAX - 23, false),
        (win, 0, u64::MAX - 39, true),
    ] {
        let body = Body::x86_bytes(kind, 0x1000, &[0xc3], 0x1000, 4)?;
        let mut s = Solver::new();
        let mut plan = ProofPlan::new(&mut s, &body)?;
        let sp = plan.entry().reg(X86Reg::RSP.id())?;
        let fixed = s.bv_u64(address, 64);
        let at = s.eq(sp, fixed);
        let canonical = plan.canonical_return_token(&mut s)?;
        let requested = s.and2(at, canonical);
        if kind == SYSV {
            plan.sysv_layout(&mut s, frame, &[])?;
        } else {
            plan.win64_layout(&mut s, frame, &[])?;
        }
        plan.ensure_stack_return(&mut s)?;
        let result = plan.check(&mut s, requested, 16);
        if valid {
            let live = result?;
            assert!(
                live.certificate().subjects[&live.certificate().root]
                    .image
                    .is_some()
            );
        } else {
            assert_eq!(
                result.expect_err("invalid ABI reservation"),
                CheckError::Kernel(Error::NarrowedDomain)
            );
        }
    }
    let frozen = ir_sdk::FrozenCode::<ir_sdk::Elf64>::from_bytes(0x1000, [0xc3])?;
    let body = Body::frozen_ir(frozen.entry_function()?)?;
    assert!(body.program().machine_body().is_none());
    let mut s = Solver::new();
    let mut plan = ProofPlan::new(&mut s, &body)?;
    assert_eq!(plan.canonical_return_token(&mut s), Err(Error::AbiMismatch));
    assert!(matches!(
        plan.ensure_stack_return(&mut s),
        Err(Error::AbiMismatch)
    ));
    Ok(())
}
