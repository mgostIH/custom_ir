//! W3-C: producer on this side, independent verifier in an offline process.
//! No checker dependency, shared Rust types, solver callbacks or in-process
//! verification. The expected DAG is captured before asking for evidence.
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, Weak};

use sat_smt::gf2_linear::Gf2Vector;
use sat_smt::proof::*;
use sat_smt::{BvVal, Config, Kind, SolveResult, Solver, Sort, Term, Terms};

struct Checker(PathBuf);

impl Drop for Checker {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).expect("remove isolated checker build");
    }
}

fn checker() -> Arc<Checker> {
    // Share a build between concurrent tests without leaving a static owner
    // (and consequently a temporary directory) after the last test exits.
    static BUILD: Mutex<Weak<Checker>> = Mutex::new(Weak::new());
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let mut slot = BUILD.lock().expect("build lock");
    if let Some(ready) = slot.upgrade() {
        return ready;
    }
    let dir = Path::new("/tmp").join(format!(
        "ir-cert-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).expect("new temporary directory");
    let checker = Arc::new(Checker(dir));
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-cert-check");
    // Direct rustc has no dependency resolution or network access. The only
    // extern passed to the executable is the just-built std-only library.
    for (file, args) in [
        (
            "src/lib.rs",
            &["--crate-name=ir_cert_check", "--crate-type=rlib"][..],
        ),
        (
            "tests/bridge/check.rs",
            &[
                "--extern",
                "ir_cert_check=libir_cert_check.rlib",
                "-o",
                "verify",
            ][..],
        ),
    ] {
        let output = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
            .current_dir(&checker.0)
            .env("CARGO_NET_OFFLINE", "true")
            .env("TMPDIR", &checker.0)
            .arg("--edition=2024")
            .args(args)
            .arg(source.join(file))
            .output()
            .expect("rustc");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
    *slot = Arc::downgrade(&checker);
    checker
}

impl Checker {
    fn check(&self, expected: &ProofQuery, proof: &Refutation, status: i32) {
        self.frames(
            [encode(expected, None), encode(proof.query(), Some(proof))],
            status,
        );
    }
    fn frames(&self, frames: [Vec<u8>; 2], status: i32) {
        let mut child = Command::new(self.0.join("verify"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("standalone checker");
        let mut input = child.stdin.take().expect("pipe");
        for frame in frames {
            let len = u32::try_from(frame.len()).expect("frame length");
            input.write_all(&len.to_le_bytes()).expect("frame header");
            input.write_all(&frame).expect("frame data");
        }
        drop(input);
        let result = child.wait_with_output().expect("checker exit");
        assert_eq!(
            result.status.code(),
            Some(status),
            "{}{}",
            String::from_utf8_lossy(&result.stdout),
            String::from_utf8_lossy(&result.stderr)
        );
        if status == 0 {
            println!("{}", String::from_utf8_lossy(&result.stdout).trim());
        }
    }
}

// A second, producer-side implementation of the CIRTCERT encoding. All IDs
// below are ProofQuery ordinals, not solver handles or declaration names.
#[derive(Default)]
struct Wire(Vec<u8>);

impl Wire {
    fn tag(&mut self, value: u8) {
        self.0.push(value);
    }
    fn uint(&mut self, mut value: u32) {
        while value >= 128 {
            self.tag(128 | (value as u8 & 127));
            value >>= 7;
        }
        self.tag(value as u8);
    }
    fn count(&mut self, value: usize) {
        self.uint(u32::try_from(value).expect("wire u32"));
    }
    fn id(&mut self, value: OriginExprId) {
        self.count(value.index());
    }
    fn section(&mut self, n: usize, emit: impl FnOnce(&mut Wire)) {
        let mut payload = Wire::default();
        payload.count(n);
        emit(&mut payload);
        let len = u32::try_from(payload.0.len()).expect("section length");
        self.0.extend_from_slice(&len.to_le_bytes());
        self.0.extend_from_slice(&payload.0);
    }
    fn sort(&mut self, sort: Sort) {
        match sort {
            Sort::Bool => self.tag(0),
            Sort::BitVec(w) => {
                self.tag(1);
                self.uint(w);
            }
            Sort::Array { .. } | Sort::Fp(_) | Sort::RoundingMode => {
                panic!("non-scalar algebraic fixture")
            }
        }
    }
    fn value(&mut self, value: &BvVal) {
        let bytes = (value.width() as usize).div_ceil(8);
        self.0.extend(
            value
                .limbs()
                .iter()
                .flat_map(|x| x.to_le_bytes())
                .take(bytes),
        );
    }
    fn values(&mut self, values: &[BvVal], width: u32) {
        self.count(values.len());
        for v in values {
            assert_eq!(v.width(), width);
            self.value(v);
        }
    }
    fn builtin(&mut self, op: Kind) {
        use Kind::*;
        let code = match op {
            Bool(false) => 0,
            Bool(true) => 1,
            Not => 4,
            And => 5,
            Or => 6,
            Xor => 7,
            Eq => 9,
            Ite => 10,
            BvNot => 11,
            BvNeg => 12,
            BvAnd => 13,
            BvOr => 14,
            BvXor => 15,
            BvAdd => 16,
            BvSub => 17,
            BvMul => 18,
            BvUdiv => 19,
            BvUrem => 20,
            BvSdiv => 21,
            BvSrem => 22,
            BvShl => 23,
            BvLshr => 24,
            BvAshr => 25,
            BvUlt => 26,
            BvSlt => 28,
            Concat => 30,
            Extract { hi, lo } => {
                self.tag(31);
                self.uint(hi);
                self.uint(lo);
                return;
            }
            SignExt(extra) => {
                self.tag(33);
                self.uint(extra);
                return;
            }
            Const(_)
            | Var(_)
            | BvSmod
            | BvRol
            | BvRor
            | Select
            | Store
            | ConstArray
            | RomArray { .. }
            | Apply(_)
            | RomRead { .. }
            | Fp(_) => panic!("unsupported fixture operation {op:?}"),
        };
        self.tag(code);
    }
    fn arena(&mut self, q: &ProofQuery) -> usize {
        self.section(q.declarations().len(), |s| {
            for (i, d) in q.declarations().iter().enumerate() {
                let Declaration::Variable {
                    name,
                    sort,
                    occurrence,
                } = d
                else {
                    panic!("variable")
                };
                s.count(i);
                s.tag(0); // immutable formal
                s.sort(*sort);
                let label = format!("{occurrence}:{name:?}");
                s.count(label.len());
                s.0.extend_from_slice(label.as_bytes());
            }
        });
        // Requested outputs are not assumptions. Preserve all operand IDs by
        // appending the conjunction of the active roots after the source DAG.
        let mut roots = q.assertions().iter().chain(q.assumptions()).copied();
        let mut formula = roots.next().expect("nonempty query").index();
        self.section(
            q.expressions().len() + q.assertions().len() + q.assumptions().len() - 1,
            |s| {
                for (i, e) in q.expressions().iter().enumerate() {
                    s.count(i);
                    s.sort(e.sort);
                    match &e.op {
                        OriginOp::Variable(id) => {
                            s.tag(3);
                            s.count(id.index());
                        }
                        OriginOp::Constant(v) => {
                            s.tag(2);
                            s.value(v);
                        }
                        OriginOp::Builtin(k) => s.builtin(*k),
                        OriginOp::Apply(_)
                        | OriginOp::RomArray { .. }
                        | OriginOp::RomRead { .. } => panic!("unexpected fixture origin"),
                    }
                    s.count(e.args.len());
                    for &id in &e.args {
                        s.id(id);
                    }
                }
                for (i, root) in roots.enumerate() {
                    let id = q.expressions().len() + i;
                    s.count(id);
                    s.sort(Sort::Bool);
                    s.tag(5);
                    s.count(2);
                    s.count(formula);
                    s.id(root);
                    formula = id;
                }
            },
        );
        formula
    }
    fn root(&mut self) {
        self.section(1, |s| {
            s.count(0);
            s.tag(0);
        });
    }
    fn origin(&mut self, origin: RowOrigin) {
        match origin {
            RowOrigin::Input { expr, bit } => {
                self.tag(0);
                self.id(expr);
                self.uint(bit);
            }
            RowOrigin::Exchange { id, bit } => {
                self.tag(1);
                self.count(id.0);
                self.uint(bit);
            }
        }
    }
    fn packed(&mut self, v: &Gf2Vector) {
        self.count(v.width());
        for x in v.words() {
            self.0.extend_from_slice(&x.to_le_bytes());
        }
    }
    fn atoms(&mut self, items: &[AtomOrigin]) {
        self.count(items.len());
        for a in items {
            self.id(a.expr);
            self.uint(a.bit);
        }
    }
    fn gf(&mut self, p: &Gf2ExtractionEvidence) {
        assert_eq!(p.normalization_profile, AffineProfile::BitwiseV1);
        self.count(p.round);
        self.atoms(&p.columns);
        self.count(p.rows.len());
        for r in &p.rows {
            self.origin(r.origin);
            self.tag(match r.rule {
                Gf2Rule::PositiveWordEquality => 0,
                Gf2Rule::Boolean { positive: true } => 1,
                Gf2Rule::Boolean { positive: false } => 2,
                Gf2Rule::LowPrefix => 3,
            });
            self.packed(&r.coefficients);
            self.tag(r.rhs.into());
        }
    }
    fn modular(&mut self, p: &ModExtractionEvidence, lambda: &[BvVal]) {
        self.count(p.round);
        self.uint(p.width);
        self.count(p.columns.len());
        for c in &p.columns {
            self.id(c.expr);
            self.uint(c.source_width);
            self.uint(c.matrix_width);
            self.tag(match c.resize {
                ResizeRule::Exact => 0,
                ResizeRule::ZeroExtend => 1,
                ResizeRule::LowBits => 2,
            });
        }
        self.count(p.rows.len());
        for r in &p.rows {
            self.origin(r.origin);
            self.count(r.steps.len());
            for step in &r.steps {
                self.id(step.expr);
                assert_eq!(step.scale.width(), p.width);
                self.value(&step.scale);
                self.tag(step.carry_sum.is_some().into());
                if let Some([a, b]) = step.carry_sum {
                    self.id(a);
                    self.id(b);
                }
            }
            self.values(&r.coefficients, p.width);
            assert_eq!(r.rhs.width(), p.width);
            self.value(&r.rhs);
        }
        self.values(lambda, p.width);
    }
    fn exchange(&mut self, e: &ProvenExchange) {
        assert_eq!(e.proof.0, e.id.0 as u64 + 1);
        self.count(e.id.0);
        match &e.fact {
            WordFact::Constant { term, value } => {
                self.tag(0);
                self.id(*term);
                self.uint(value.width());
                self.value(value);
            }
            WordFact::Equal { left, right, bits } => {
                self.tag(1);
                self.id(*left);
                self.id(*right);
                self.uint(*bits);
            }
        }
        match &e.derivation {
            ExchangeDerivation::Modular { source, lambda } => {
                self.tag(1);
                self.modular(source, lambda);
            }
            ExchangeDerivation::Gf2 {
                source,
                width,
                lambdas,
            } => {
                self.tag(0);
                self.uint(*width);
                self.gf(source);
                self.count(lambdas.len());
                for v in lambdas {
                    self.packed(v);
                }
            }
        }
        self.count(e.dependencies.len());
        for dep in &e.dependencies {
            self.count(dep.0);
        }
    }
    fn gf_end(&mut self, p: &Gf2ContradictionEvidence) {
        self.tag(0);
        self.gf(&p.extraction);
        self.packed(&p.lambda);
    }
    fn mod_end(&mut self, p: &ModContradictionEvidence) {
        self.tag(1);
        self.modular(&p.extraction, &p.lambda);
        self.uint(p.valuation);
    }
    fn proof(&mut self, proof: &Refutation) {
        match proof {
            Refutation::AffineEquality(p) => {
                assert_eq!(p.normalization_profile, AffineProfile::BitwiseV1);
                self.tag(23);
                self.tag(1);
                self.id(p.assertion);
                self.id(p.left);
                self.id(p.right);
                match p.conclusion {
                    AffineConclusion::Equal => self.tag(0),
                    AffineConclusion::Different { bit } => {
                        self.tag(1);
                        self.uint(bit);
                    }
                }
                self.count(p.demanded_roots.len());
                for r in &p.demanded_roots {
                    self.id(r.expr);
                    self.uint(r.bit);
                }
                self.atoms(&p.shared_atoms);
            }
            Refutation::Gf2(p) => {
                self.tag(24);
                self.count(0);
                self.gf_end(p);
            }
            Refutation::Modular(p) => {
                self.tag(24);
                self.count(0);
                self.mod_end(p);
            }
            Refutation::Mixed(p) => {
                self.tag(24);
                self.count(p.exchanges.len());
                for e in &p.exchanges {
                    self.exchange(e);
                }
                match &p.contradiction {
                    LinearContradiction::Gf2(c) => self.gf_end(c),
                    LinearContradiction::Modular(c) => self.mod_end(c),
                }
            }
            Refutation::Boolean(_) => panic!("not algebraic evidence"),
        }
    }
}

fn encode(q: &ProofQuery, proof: Option<&Refutation>) -> Vec<u8> {
    let mut out = Wire(b"CIRTCERT\x02\0\x01\0\0\0\0\0".to_vec());
    let formula = out.arena(q);
    out.root();
    out.section(1, |s| {
        s.count(0);
        s.tag(6); // Refutation
        s.count(formula);
        match proof {
            Some(p) => s.proof(p),
            // The statement frame is decoded for tables and judgment only.
            // Its rule carries no data and is never submitted for acceptance.
            None => s.tag(20),
        }
    });
    out.0
}

// Pin the two sides from the pre-solve assertion, independently of the
// proposed affine demand/atom table. This is a mathematical equation, not
// a claim that the solver's captured DAG is a lifted machine program.
fn affine_equation(q: &ProofQuery, proof: &AffineEqualityEvidence) -> [Vec<u8>; 2] {
    let mut statement = Wire(vec![0, 0]); // RupOnly, no machine namespaces
    let root = statement.arena(q);
    let neg = &q.expressions()[root];
    assert!(matches!(neg.op, OriginOp::Builtin(Kind::Not)));
    let eq = node(q, neg.args[0]);
    assert!(matches!(eq.op, OriginOp::Builtin(Kind::Eq)));
    statement.count(0);
    statement.tag(0); // Goal::Equation
    statement.id(eq.args[0]);
    statement.id(eq.args[1]);
    statement.count(0);
    statement.count(0); // symbolic contracts
    let mut packet = Wire(b"custom-ir-symbolic-theorem-cert-v3r3".to_vec());
    packet.count(statement.0.len());
    packet.0.extend_from_slice(&statement.0);
    packet.section(0, |_| {});
    packet.count(0);
    packet.root();
    packet.section(1, |s| {
        s.count(0);
        s.tag(6);
        s.count(root);
        s.proof(&Refutation::AffineEquality(proof.clone()));
    });
    packet.0.extend([0, 0, 0, 0, 1, 0]); // faults, derivations, product, inductions, equation proof
    [statement.0, packet.0]
}

struct Sink;
impl ProofSink for Sink {
    fn begin_query(&mut self, _: &ProofQuery) -> Result<QueryId, ProofError> {
        Ok(QueryId(1))
    }
    fn expression(&mut self, e: ExpressionEvent<'_>) -> Result<OriginExprId, ProofError> {
        Ok(e.id)
    }
    fn derive(&mut self, _: DerivationEvent<'_>) -> Result<ProofNodeId, ProofError> {
        Ok(ProofNodeId(1))
    }
    fn finish_query(&mut self, result: ProofResult) -> Result<(), ProofError> {
        assert!(
            matches!(result, ProofResult::Refutation { .. }),
            "{result:?}"
        );
        Ok(())
    }
}

fn produce(
    checker: &Checker,
    solver: &mut Solver,
    roots: &[Term],
) -> (ProofQuery, CertifiedQueryResult) {
    let profile = ProofProfile::default();
    let expected = solver
        .proof_query(roots, &[], profile)
        .expect("pre-solve query");
    let result = solver.check_sat_with_proof(roots, &[], profile, Some(&mut Sink));
    assert!(matches!(result.solve(), SolveResult::Unsat(_)));
    let EvidenceResult::Complete(p) = result.evidence() else {
        panic!("{:?}", result.evidence())
    };
    assert_eq!(p.query(), &expected);
    checker.check(&expected, p, 0);
    (expected, result)
}

fn pin(s: &mut Solver, x: Term, value: u64) -> Term {
    let width = s.width(x);
    let k = s.bv_u64(value, width);
    s.eq(x, k)
}

fn node(q: &ProofQuery, id: OriginExprId) -> &OriginExpr {
    &q.expressions()[id.index()]
}

// R94's four-lane reflected CRC32C Barrett calculation. Build the reference
// independently by stepping the reflected LFSR for every input basis column.
fn product(t: &mut Terms, x: Term, mut k: u64) -> Term {
    let wide = t.zext(x, 128 - t.width(x));
    let mut result = t.bv_zero(128);
    while k != 0 {
        let shift = t.bv_u64(u64::from(k.trailing_zeros()), 128);
        let column = t.bvshl(wide, shift);
        result = t.bvxor(result, column);
        k &= k - 1;
    }
    result
}

fn barrett(t: &mut Terms, input: Term) -> Term {
    let mut acc = t.extract(input, 127, 0);
    for base in [128, 256, 384] {
        let lane = t.extract(input, base + 127, base);
        let lo = t.extract(acc, 63, 0);
        let hi = t.extract(acc, 127, 64);
        let a = product(t, lo, 0xf20c_0dfe);
        let b = product(t, hi, 0x1_4cd0_0bd6);
        let folded = t.bvxor(a, b);
        acc = t.bvxor(folded, lane);
    }
    for (width, factor) in [(64, 0x1_4cd0_0bd6), (32, 0xdd45_aab8)] {
        let shift = t.bv_u64(width, 128);
        let hi = t.bvlshr(acc, shift);
        let lo = t.extract(acc, width as u32 - 1, 0);
        let reduced = product(t, lo, factor);
        acc = t.bvxor(hi, reduced);
    }
    let r = t.extract(acc, 63, 0);
    let quotient = product(t, r, 0xdea7_13f1);
    let q = t.extract(quotient, 31, 0);
    let correction = product(t, q, 0x1_05ec_76f1);
    let answer = t.bvxor(acc, correction);
    t.extract(answer, 63, 32)
}

#[test]
fn real_512_to_32_barrett_identity_replays_as_packed_affine_evidence() {
    let checker = checker();
    let mut s = Solver::with_config(Config {
        gate_limit: 0,
        tick_limit: Some(8_000_000_000),
        ..Config::default()
    });
    let input = s.declare_bv("input", 512);
    let left = barrett(&mut s, input);
    let mut columns = [0u32; 512];
    let mut lfsr = 1u32;
    for column in columns.iter_mut().rev() {
        lfsr = (lfsr >> 1) ^ (0x82f6_3b78 & 0u32.wrapping_sub(lfsr & 1));
        *column = lfsr;
    }
    let one = s.bv_u64(1, 1);
    let zero = s.bv_zero(32);
    let mut right = zero;
    for (i, column) in columns.into_iter().enumerate() {
        let bit = s.extract(input, i as u32, i as u32);
        let guard = s.eq(bit, one);
        let value = s.bv_u64(u64::from(column), 32);
        let term = s.ite(guard, value, zero);
        right = s.bvxor(right, term);
    }
    let eq = s.eq(left, right);
    let bad = s.not(eq);
    let (q, result) = produce(&checker, &mut s, &[bad]);
    let EvidenceResult::Complete(Refutation::AffineEquality(p)) = result.evidence() else {
        panic!("packed equality")
    };
    assert_eq!(p.conclusion, AffineConclusion::Equal);
    assert_eq!((p.demanded_roots.len(), p.shared_atoms.len()), (64, 512));
    checker.frames(affine_equation(&q, p), 0);
    let mut wrong = p.clone();
    wrong.shared_atoms.swap(0, 257);
    checker.frames(affine_equation(&q, &wrong), 2);
    checker.check(&q, &Refutation::AffineEquality(wrong), 2);
}

fn selector(nonlinear: bool) -> (Solver, Term) {
    let mut s = Solver::new();
    let x = s.declare_bv("x", 5);
    let y = s.declare_bv("y", 5);
    let mask = s.bv_u64(21, 5);
    let zero = s.bv_zero(5);
    let guard = s.bvslt(x, zero);
    let changed = s.bvxor(if nonlinear { y } else { x }, mask);
    let left = s.ite(guard, changed, x);
    let selected = s.ite(guard, mask, zero);
    let right = s.bvxor(x, selected);
    let eq = s.eq(left, right);
    let bad = s.not(eq);
    (s, bad)
}

#[test]
fn only_coincident_ite_coefficients_allow_the_affine_selector() {
    let checker = checker();
    let (mut s, bad) = selector(false);
    let (q, result) = produce(&checker, &mut s, &[bad]);
    let EvidenceResult::Complete(Refutation::AffineEquality(p)) = result.evidence() else {
        panic!()
    };
    assert_eq!(p.shared_atoms.len(), 5);
    let mut wrong = p.clone();
    wrong.demanded_roots[0].bit ^= 1;
    checker.check(&q, &Refutation::AffineEquality(wrong), 2);
    let (mut other, bad) = selector(true);
    let actual = other
        .proof_query(&[bad], &[], ProofProfile::default())
        .expect("nonlinear query");
    assert!(matches!(
        other.check_sat_assuming(&[bad]),
        SolveResult::Sat(_)
    ));
    let mut forged = p.clone();
    forged.query = actual.clone();
    forged.assertion = actual.assumptions()[0];
    let eq = node(&actual, forged.assertion).args[0];
    let args = &node(&actual, eq).args;
    for r in &mut forged.demanded_roots {
        r.expr = if r.expr == p.left { args[0] } else { args[1] };
    }
    forged.left = args[0];
    forged.right = args[1];
    let ite = node(&actual, forged.demanded_roots[0].expr);
    assert_eq!(ite.op, OriginOp::Builtin(Kind::Ite));
    let x = ite.args[2];
    let y = node(&actual, ite.args[1])
        .args
        .iter()
        .copied()
        .find(|&id| matches!(node(&actual, id).op, OriginOp::Variable(_)))
        .expect("y branch");
    // Then y_i, else x_i; the guard reuses x_4. Omit only the ITE atoms.
    forged.shared_atoms = (0..5)
        .rev()
        .flat_map(|bit| [y, x].map(|expr| AtomOrigin { expr, bit }))
        .collect();
    checker.check(&actual, &Refutation::AffineEquality(forged), 2);
}

#[test]
fn gf_original_rows_atom_origins_essential_lambda_and_expected_query() {
    let checker = checker();
    let mut s = Solver::new();
    let x = s.declare_bv("x", 5);
    let y = s.declare_bv("x", 5);
    let xor = s.bvxor(x, y);
    let roots = [pin(&mut s, x, 3), pin(&mut s, y, 7), pin(&mut s, xor, 12)];
    let (q, result) = produce(&checker, &mut s, &roots);
    let EvidenceResult::Complete(Refutation::Gf2(p)) = result.evidence() else {
        panic!()
    };
    assert_eq!((p.extraction.columns.len(), p.lambda.weight()), (10, 3));
    let mut wrong = p.clone();
    wrong.lambda = Gf2Vector::from_indices(p.lambda.width(), p.lambda.ones().skip(1));
    checker.check(&q, &Refutation::Gf2(wrong), 2);
    let mut wrong = p.clone();
    Arc::make_mut(&mut wrong.extraction).columns.swap(0, 5);
    checker.check(&q, &Refutation::Gf2(wrong), 2);
    let mut wrong = p.clone();
    for i in p.lambda.ones().take(2) {
        Arc::make_mut(&mut wrong.extraction).rows[i].rhs ^= true;
    }
    // Two changes cancel in lambda^T b. Only checking extraction catches it.
    checker.check(&q, &Refutation::Gf2(wrong), 2);
    let another = s
        .proof_query(&roots[..2], &[], ProofProfile::default())
        .expect("different statement");
    checker.check(&another, &Refutation::Gf2(p.clone()), 4);
}

#[test]
fn nonunit_modular_combination_rejects_bad_valuation_resize_and_multiplier() {
    let checker = checker();
    let mut s = Solver::new();
    let x = s.declare_bv("x", 5);
    let y = s.declare_bv("y", 5);
    let three = s.bv_u64(3, 5);
    let tx = s.bvmul(x, three);
    let ty = s.bvmul(y, three);
    let a = s.bvadd(tx, y);
    let b = s.bvadd(x, ty);
    let first = pin(&mut s, a, 0);
    s.assert(first);
    let bad = pin(&mut s, b, 2);
    let (q, result) = produce(&checker, &mut s, &[bad]);
    let EvidenceResult::Complete(Refutation::Modular(p)) = result.evidence() else {
        panic!()
    };
    assert_eq!(p.valuation, 3); // determinant 8, RHS not divisible by 8
    let mut wrong = p.clone();
    wrong.valuation = 1;
    checker.check(&q, &Refutation::Modular(wrong), 2);
    let mut wrong = p.clone();
    Arc::make_mut(&mut wrong.extraction).columns[0].resize = ResizeRule::ZeroExtend;
    checker.check(&q, &Refutation::Modular(wrong), 2);
    let mut wrong = p.clone();
    wrong.lambda[0] = BvVal::zero(5);
    checker.check(&q, &Refutation::Modular(wrong), 2);
}

#[test]
fn narrow_arithmetic_needs_a_scale_and_sign_extension_stays_opaque() {
    let checker = checker();
    for scaled in [false, true] {
        let mut s = Solver::new();
        let a = s.declare_bv("a", 3);
        let b = s.declare_bv("b", 3);
        let sum = s.bvadd(a, b);
        let low = s.bv_zero(2);
        let extended = if scaled {
            s.concat(sum, low)
        } else {
            s.zext(sum, 2)
        };
        let z = s.declare_bv("z", 5);
        let lhs = s.bvadd(extended, z);
        let roots = [pin(&mut s, lhs, 1), pin(&mut s, lhs, 3)];
        let (q, result) = produce(&checker, &mut s, &roots);
        let EvidenceResult::Complete(Refutation::Modular(p)) = result.evidence() else {
            panic!()
        };
        let mut wrong = p.clone();
        let system = Arc::make_mut(&mut wrong.extraction);
        if scaled {
            let step = system.rows[0]
                .steps
                .iter_mut()
                .find(|step| {
                    let n = node(&q, step.expr);
                    n.op == OriginOp::Builtin(Kind::BvAdd) && n.sort.width() == 3
                })
                .expect("scaled sum");
            assert_eq!(step.scale.to_u64(), Some(4));
            step.scale = BvVal::from_u64(1, 5);
        } else {
            let i = system
                .columns
                .iter()
                .position(|c| c.resize == ResizeRule::ZeroExtend)
                .expect("narrow atom");
            let narrow = system.columns[i];
            let add = node(&q, narrow.expr);
            assert_eq!(add.op, OriginOp::Builtin(Kind::BvAdd));
            let mut columns = system.columns.to_vec();
            columns[i].expr = add.args[0];
            columns.push(ModAtom {
                expr: add.args[1],
                ..narrow
            });
            system.columns = columns.into_boxed_slice();
            for row in &mut system.rows {
                let mut steps = row.steps.to_vec();
                for &expr in &add.args {
                    steps.push(ModStep {
                        expr,
                        scale: row.coefficients[i].clone(),
                        carry_sum: None,
                    });
                }
                row.steps = steps.into_boxed_slice();
                let mut coefficients = row.coefficients.to_vec();
                coefficients.push(coefficients[i].clone());
                row.coefficients = coefficients.into_boxed_slice();
            }
        }
        checker.check(&q, &Refutation::Modular(wrong), 2);
    }
    let mut s = Solver::new();
    let a = s.declare_bv("a", 3);
    let b = s.declare_bv("b", 5);
    let signed = s.sext(a, 2);
    let sum = s.bvadd(signed, b);
    let roots = [pin(&mut s, sum, 1), pin(&mut s, sum, 3)];
    let (q, result) = produce(&checker, &mut s, &roots);
    let EvidenceResult::Complete(Refutation::Modular(p)) = result.evidence() else {
        panic!()
    };
    assert!(
        p.extraction
            .columns
            .iter()
            .any(|c| c.resize == ResizeRule::Exact
                && node(&q, c.expr).op == OriginOp::Builtin(Kind::SignExt(2)))
    );
}

#[test]
fn doubled_and_shifted_carry_require_the_syntactic_pair_not_a_cached_low_product() {
    let checker = checker();
    for mode in 0..3 {
        let mut s = Solver::new();
        let u = s.declare_bv("u", 5);
        let y = s.declare_bv("y", 5);
        let three = s.bv_u64(3, 5);
        let x = if mode == 2 { s.bvmul(u, three) } else { u };
        let parity = s.bvxor(x, y);
        let both = s.bvand(x, y);
        let two = s.bv_u64(2, 5);
        let carry = if mode == 0 {
            s.bvadd(both, both)
        } else {
            s.bvmul(both, two)
        };
        let mba = s.bvadd(parity, carry);
        let sum = if mode == 2 { mba } else { s.bvadd(x, y) };
        let roots = [pin(&mut s, mba, 5), pin(&mut s, sum, 9)];
        let (q, result) = produce(&checker, &mut s, &roots);
        let EvidenceResult::Complete(Refutation::Modular(p)) = result.evidence() else {
            panic!()
        };
        let mut wrong = p.clone();
        let system = Arc::make_mut(&mut wrong.extraction);
        let bv = |v| BvVal::from_u64(v, 5);
        let step = |expr, k| ModStep {
            expr,
            scale: bv(k),
            carry_sum: None,
        };
        if mode == 2 {
            // Pretend the distributed low product was a literal slice of
            // x=3*u. Under that rewrite both pins have the same row [3,1].
            let sum = node(&q, q.assumptions()[0]).args[0];
            let xor = node(&q, sum)
                .args
                .iter()
                .map(|&id| node(&q, id))
                .find(|n| n.op == OriginOp::Builtin(Kind::BvXor))
                .expect("xor");
            let (x, y) = if node(&q, xor.args[0]).op == OriginOp::Builtin(Kind::BvMul) {
                (xor.args[0], xor.args[1])
            } else {
                (xor.args[1], xor.args[0])
            };
            let u = node(&q, x)
                .args
                .iter()
                .copied()
                .find(|&id| matches!(node(&q, id).op, OriginOp::Variable(_)))
                .expect("u factor");
            system.columns = [u, y]
                .map(|expr| ModAtom {
                    expr,
                    source_width: 5,
                    matrix_width: 5,
                    resize: ResizeRule::Exact,
                })
                .into();
            for row in &mut system.rows {
                assert!(row.steps.iter().all(|step| step.carry_sum.is_none()));
                let RowOrigin::Input { expr, .. } = row.origin else {
                    panic!()
                };
                let eq = node(&q, expr);
                assert_eq!(eq.args[0], sum);
                row.steps = Box::new([
                    ModStep {
                        carry_sum: Some([x, y]),
                        ..step(sum, 1)
                    },
                    step(x, 1),
                    step(u, 3),
                    step(y, 1),
                    step(eq.args[1], 31),
                ]);
                row.coefficients = Box::new([bv(3), bv(1)]);
            }
            wrong.lambda = Box::new([bv(1), bv(31)]);
            wrong.valuation = 5;
        } else {
            // Claim x+x instead of x+y. The first pin alone then derives
            // 2*x = 5, a contradiction modulo 2.
            let row = &mut system.rows[0];
            let pair = row
                .steps
                .iter_mut()
                .find_map(|s| s.carry_sum.as_mut())
                .expect("carry");
            let [x, y] = *pair;
            pair[1] = x;
            row.steps = row.steps.iter().filter(|s| s.expr != y).cloned().collect();
            row.steps
                .iter_mut()
                .find(|s| s.expr == x)
                .expect("x step")
                .scale = bv(2);
            row.coefficients = system
                .columns
                .iter()
                .map(|c| bv(if c.expr == x { 2 } else { 0 }))
                .collect();
            wrong.lambda = Box::new([bv(1), bv(0)]);
            wrong.valuation = 1;
        }
        checker.check(&q, &Refutation::Modular(wrong), 2);
    }
}

#[test]
fn mod_gf_mod_chain_rejects_future_same_round_missing_and_unproved_imports() {
    let checker = checker();
    let mut s = Solver::with_config(Config {
        exhaustive_limit: 0,
        prop_steps: 0,
        ..Config::default()
    });
    let [x, y, z] = ["x", "y", "z"].map(|name| s.declare_bv(name, 5));
    let three = s.bv_u64(3, 5);
    let tx = s.bvmul(x, three);
    let ty = s.bvmul(y, three);
    let xy = s.bvxor(x, y);
    let xz = s.bvxor(x, z);
    let sum = s.bvadd(ty, z);
    for (t, v) in [(tx, 9), (xy, 5), (xz, 4)] {
        let root = pin(&mut s, t, v);
        s.assert(root);
    }
    let bad = pin(&mut s, sum, 27);
    let (q, result) = produce(&checker, &mut s, &[bad]);
    let EvidenceResult::Complete(Refutation::Mixed(p)) = result.evidence() else {
        panic!()
    };
    let LinearContradiction::Modular(last) = &p.contradiction else {
        panic!()
    };
    assert_eq!(last.extraction.round, 3);

    // Copy an input-only modular export, appending a real terminal row
    // with multiplier zero. No dependency names the round-two GF import.
    let mut extended = p.clone();
    let mut exchanges = extended.exchanges.to_vec();
    let mut export = exchanges
        .iter()
        .find(|e| {
            matches!(&e.derivation,
        ExchangeDerivation::Modular { source, .. } if source.round == 1)
        })
        .expect("first-round export")
        .clone();
    export.id = ExchangeId(exchanges.len());
    export.proof = ProofNodeId(export.id.0 as u64 + 1);
    let ExchangeDerivation::Modular { source, lambda } = &mut export.derivation else {
        panic!()
    };
    assert_eq!(source.columns, last.extraction.columns);
    let unused = last
        .extraction
        .rows
        .iter()
        .find(|row| {
            matches!(row.origin,
        RowOrigin::Exchange { id, .. } if exchanges[id.0].round() == 2)
        })
        .expect("round-two GF import");
    let source = Arc::make_mut(source);
    let mut rows = source.rows.to_vec();
    rows.push(unused.clone());
    source.rows = rows.into();
    let mut weights = lambda.to_vec();
    weights.push(BvVal::zero(source.width));
    *lambda = weights.into();
    source.round = 3;
    exchanges.push(export);
    extended.exchanges = exchanges.into();
    let LinearContradiction::Modular(end) = &mut extended.contradiction else {
        panic!()
    };
    Arc::make_mut(&mut end.extraction).round = 4;
    checker.check(&q, &Refutation::Mixed(extended.clone()), 0);
    let ExchangeDerivation::Modular { source, .. } =
        &mut extended.exchanges.last_mut().expect("copy").derivation
    else {
        panic!()
    };
    Arc::make_mut(source).round = 2;
    checker.check(&q, &Refutation::Mixed(extended), 2);

    let i = p
        .exchanges
        .iter()
        .position(|e| {
            !e.dependencies.is_empty() && matches!(e.derivation, ExchangeDerivation::Gf2 { .. })
        })
        .expect("second-round exchange");
    for case in 0..5 {
        let mut wrong = p.clone();
        let e = &mut wrong.exchanges[i];
        let ExchangeDerivation::Gf2 {
            source, lambdas, ..
        } = &mut e.derivation
        else {
            panic!()
        };
        let mut status = 2;
        match case {
            0 => {
                let row = Arc::make_mut(source)
                    .rows
                    .iter_mut()
                    .find(|r| matches!(r.origin, RowOrigin::Exchange { .. }))
                    .expect("import");
                row.origin = RowOrigin::Exchange {
                    id: ExchangeId(i + 1),
                    bit: 0,
                };
                status = 3;
            }
            1 => {
                // Move all round-two GF consumers together, so no decreasing
                // ordinal can mask a missing strict import-round check.
                for exchange in &mut wrong.exchanges {
                    if let ExchangeDerivation::Gf2 { source, .. } = &mut exchange.derivation {
                        Arc::make_mut(source).round = 1;
                    }
                }
            }
            2 => {
                *lambdas = lambdas[1..].into();
                status = 3;
            }
            3 => e.dependencies = Box::default(),
            _ => {
                lambdas[0] = Gf2Vector::zero(source.rows.len());
            }
        }
        checker.check(&q, &Refutation::Mixed(wrong), status);
    }
}

#[test]
fn nonunit_prefix_cannot_leak_one_high_bit_or_import_a_reflexive_equality() {
    let checker = checker();
    let mut s = Solver::new();
    let x = s.declare_bv("x", 5);
    let y = s.declare_bv("y", 5);
    let xx = s.bvadd(x, x);
    let yy = s.bvadd(y, y);
    let same_low = s.eq(xx, yy);
    let xor = s.bvxor(x, y);
    let good = pin(&mut s, xor, 16);
    assert!(matches!(
        s.check_sat_assuming(&[same_low, good]),
        SolveResult::Sat(_)
    ));
    let bad = pin(&mut s, xor, 4);
    let (q, result) = produce(&checker, &mut s, &[same_low, bad]);
    let EvidenceResult::Complete(Refutation::Mixed(p)) = result.evidence() else {
        panic!()
    };
    assert!(matches!(p.contradiction, LinearContradiction::Gf2(_)));
    for high in [true, false] {
        let mut wrong = p.clone();
        let e = wrong
            .exchanges
            .iter_mut()
            .find(|e| matches!(e.fact, WordFact::Equal { bits: 4, .. }))
            .expect("four bits");
        let WordFact::Equal { left, right, bits } = &mut e.fact else {
            panic!()
        };
        if high {
            *bits = 5;
        } else {
            *right = *left;
        }
        checker.check(&q, &Refutation::Mixed(wrong), 2);
    }
}
