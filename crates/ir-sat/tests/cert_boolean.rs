//! Wave 2 (`R98D`, `C7–C11`): end-to-end producer (`sat-smt` + `sat-proof-elab`
//! `SLR1`) → isolated `rustc`-compiled `std`-only `ir-cert-check` (`CIRTCERT`
//! v2 profile 1, tags 25 & 26). Zero shared Rust types or in-process linking.
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, Weak};

use sat_smt::proof::{
    BooleanProofMode, BooleanProofOutcome, Declaration, ElaborationLimits, LratArtifact, LratStep,
    OriginOp, ProofProfile, ProofQuery,
};
use sat_smt::{BvVal, Kind, Solver, Sort, Term};

struct Checker(PathBuf);

impl Drop for Checker {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const CNF_DUMP_SRC: &str = r#"
use std::io::{self, Read};
use std::process::ExitCode;
use ir_cert_check::circuit::encode_roots;
use ir_cert_check::{CheckerBudget, CheckerLimits, ErrorLocation, ExprId, Section, TypedDag, wire};

fn frame(input: &mut impl Read, max: usize) -> io::Result<Vec<u8>> {
    let mut size = [0; 4];
    input.read_exact(&mut size)?;
    let n = u32::from_le_bytes(size) as usize;
    if n > max { return Err(io::Error::other("oversized frame")); }
    let mut bytes = vec![0; n];
    input.read_exact(&mut bytes)?;
    Ok(bytes)
}

fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 { msg.push(0); }
    msg.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4*i], chunk[4*i+1], chunk[4*i+2], chunk[4*i+3]]);
        }
        for i in 16..64 {
            let s0 = w[i-15].rotate_right(7) ^ w[i-15].rotate_right(18) ^ (w[i-15] >> 3);
            let s1 = w[i-2].rotate_right(17) ^ w[i-2].rotate_right(19) ^ (w[i-2] >> 10);
            w[i] = w[i-16].wrapping_add(s0).wrapping_add(w[i-7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        for (slot, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *slot = slot.wrapping_add(delta);
        }
    }
    let mut out = [0u8; 32];
    for (i, v) in h.iter().enumerate() {
        out[4*i..4*i+4].copy_from_slice(&v.to_be_bytes());
    }
    out
}

fn main() -> Result<ExitCode, Box<dyn std::error::Error>> {
    let limits = CheckerLimits::default();
    let mut input = io::stdin().lock();
    let cert_bytes = frame(&mut input, limits.max_certificate_bytes)?;
    let root_bytes = frame(&mut input, 1 << 20)?;
    let mut roots = Vec::new();
    for chunk in root_bytes.chunks_exact(4) {
        roots.push(ExprId(u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]])));
    }
    let mut budget = CheckerBudget::new(limits);
    let cert = wire::decode(&cert_bytes, &mut budget)?;
    let dag = TypedDag::check(&cert.declarations, &cert.expressions, &mut budget)?;
    let at = ErrorLocation { section: Section::Expressions, node: None, step: None, byte_offset: None };
    let cnf = encode_roots(&dag, &roots, &mut budget, at)?;
    let mut dimacs = format!("p cnf {} {}\n", cnf.num_vars, cnf.clauses.len());
    for cl in &cnf.clauses {
        for &l in cl { dimacs.push_str(&format!("{l} ")); }
        dimacs.push_str("0\n");
    }
    let digest = sha256(dimacs.as_bytes());
    let mut hex = String::with_capacity(64);
    for b in digest { hex.push_str(&format!("{b:02x}")); }
    println!("{} {} {}", cnf.num_vars, cnf.clauses.len(), hex);
    Ok(ExitCode::SUCCESS)
}
"#;

fn checker() -> Arc<Checker> {
    static BUILD: Mutex<Weak<Checker>> = Mutex::new(Weak::new());
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let mut slot = BUILD.lock().expect("build lock");
    if let Some(ready) = slot.upgrade() {
        return ready;
    }
    let dir = Path::new("/tmp").join(format!(
        "ir-cert-bool-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).expect("temp dir");
    fs::write(dir.join("cnf_dump.rs"), CNF_DUMP_SRC).expect("write cnf_dump.rs");
    let checker = Arc::new(Checker(dir));
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-cert-check");
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    for (file, args) in [
        (
            source.join("src/lib.rs"),
            &["--crate-name=ir_cert_check", "--crate-type=rlib"][..],
        ),
        (
            source.join("tests/bridge/check.rs"),
            &["--extern", "ir_cert_check=libir_cert_check.rlib", "-o", "verify"][..],
        ),
        (
            checker.0.join("cnf_dump.rs"),
            &["--extern", "ir_cert_check=libir_cert_check.rlib", "-o", "cnf_dump"][..],
        ),
    ] {
        let output = Command::new(&rustc)
            .current_dir(&checker.0)
            .env("CARGO_NET_OFFLINE", "true")
            .env("TMPDIR", &checker.0)
            .arg("--edition=2024")
            .args(args)
            .arg(file)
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
    fn verify_frames(&self, statement: &[u8], certificate: &[u8], expect_status: i32) -> String {
        let mut child = Command::new(self.0.join("verify"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("standalone checker");
        let mut input = child.stdin.take().expect("stdin");
        for frame in [statement, certificate] {
            let len = u32::try_from(frame.len()).expect("frame len");
            input.write_all(&len.to_le_bytes()).expect("len");
            input.write_all(frame).expect("data");
        }
        drop(input);
        let result = child.wait_with_output().expect("wait");
        let stdout = String::from_utf8_lossy(&result.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&result.stderr).into_owned();
        assert_eq!(result.status.code(), Some(expect_status), "stdout={stdout}\nstderr={stderr}");
        stdout
    }

    fn dump_cnf(&self, cert: &[u8], roots: &[u32]) -> (u32, usize, String) {
        let mut child = Command::new(self.0.join("cnf_dump"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("cnf_dump");
        let mut input = child.stdin.take().expect("stdin");
        let len = u32::try_from(cert.len()).expect("cert len");
        input.write_all(&len.to_le_bytes()).expect("len");
        input.write_all(cert).expect("cert");
        let rlen = u32::try_from(roots.len() * 4).expect("roots len");
        input.write_all(&rlen.to_le_bytes()).expect("rlen");
        for &r in roots {
            input.write_all(&r.to_le_bytes()).expect("root");
        }
        drop(input);
        let result = child.wait_with_output().expect("wait");
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        let line = String::from_utf8_lossy(&result.stdout);
        let mut parts = line.split_whitespace();
        let vars: u32 = parts.next().expect("vars").parse().expect("u32");
        let clauses: usize = parts.next().expect("clauses").parse().expect("usize");
        let sha = parts.next().expect("sha").to_owned();
        (vars, clauses, sha)
    }
}

/// Independent producer-side `CIRTCERT` v2 profile 1 writer (zero shared code).
#[derive(Default)]
struct Wire(Vec<u8>);

impl Wire {
    fn tag(&mut self, v: u8) {
        self.0.push(v);
    }
    fn uint(&mut self, mut v: u32) {
        while v >= 128 {
            self.tag(128 | (v as u8 & 127));
            v >>= 7;
        }
        self.tag(v as u8);
    }
    fn count(&mut self, n: usize) {
        self.uint(u32::try_from(n).expect("u32"));
    }
    fn fields(&mut self, tag: u8, ids: &[u32]) {
        self.tag(tag);
        for &id in ids {
            self.uint(id);
        }
    }
    fn header(&mut self) {
        self.0.extend_from_slice(b"CIRTCERT");
        self.0.extend_from_slice(&2u16.to_le_bytes());
        self.0.extend_from_slice(&1u16.to_le_bytes());
        self.0.extend_from_slice(&[0; 4]);
    }
    fn section(&mut self, n: usize, emit: impl FnOnce(&mut Wire)) {
        let mut payload = Wire::default();
        payload.count(n);
        emit(&mut payload);
        let len = u32::try_from(payload.0.len()).expect("section len");
        self.0.extend_from_slice(&len.to_le_bytes());
        self.0.extend_from_slice(&payload.0);
    }
    fn sort_bv(&mut self, w: u16) {
        self.tag(1);
        self.uint(w.into());
    }
    fn sort_arr(&mut self, idx: u16, val: u16) {
        self.tag(2);
        self.uint(idx.into());
        self.uint(val.into());
    }
    fn sat_sort(&mut self, s: Sort) {
        match s {
            Sort::Bool => self.tag(0),
            Sort::BitVec(w) => self.sort_bv(u16::try_from(w).expect("u16")),
            Sort::Array { index, value } => {
                self.sort_arr(u16::try_from(index).expect("u16"), u16::try_from(value).expect("u16"))
            }
            Sort::Fp(_) | Sort::RoundingMode => panic!("unsupported FP sort"),
        }
    }
    fn decl(&mut self, id: u32, own: u8, sort: impl FnOnce(&mut Wire), name: &str) {
        self.uint(id);
        self.tag(own);
        sort(self);
        self.count(name.len());
        self.0.extend_from_slice(name.as_bytes());
    }
    fn expr(&mut self, id: u32, sort: impl FnOnce(&mut Wire), op: impl FnOnce(&mut Wire), args: &[u32]) {
        self.uint(id);
        sort(self);
        op(self);
        self.count(args.len());
        for &a in args {
            self.uint(a);
        }
    }
    fn ctx_root(&mut self) {
        self.section(1, |s| {
            s.uint(0);
            s.tag(0);
        });
    }
    fn proof_refutation(&mut self, id: u32, formula: u32, emit_rule: impl FnOnce(&mut Wire)) {
        self.uint(id);
        self.fields(6, &[formula]);
        emit_rule(self);
    }
    fn proof_bool_refute(&mut self, num_vars: u32, lrat: &LratArtifact) {
        self.tag(26);
        self.uint(num_vars);
        self.count(lrat.steps.len());
        for step in &lrat.steps {
            match step {
                LratStep::Delete { id } => {
                    self.tag(0);
                    self.count(1);
                    self.uint(u32::try_from(*id).expect("del id"));
                }
                LratStep::Rup { id, clause, hints } => {
                    self.tag(1);
                    self.uint(u32::try_from(*id).expect("rup id"));
                    self.count(clause.len());
                    for lit in clause {
                        self.0.extend_from_slice(&lit.to_dimacs().to_le_bytes());
                    }
                    self.count(hints.len());
                    for &h in hints {
                        self.uint(u32::try_from(h).expect("hint id"));
                    }
                }
                LratStep::Rat { id, clause, blocks } => {
                    self.tag(2);
                    self.uint(u32::try_from(*id).expect("rat id"));
                    let pivot = clause.first().expect("pivot").to_dimacs();
                    self.0.extend_from_slice(&pivot.to_le_bytes());
                    self.count(clause.len());
                    for lit in clause {
                        self.0.extend_from_slice(&lit.to_dimacs().to_le_bytes());
                    }
                    self.count(0); // rup_hints
                    self.count(blocks.len());
                    for b in blocks {
                        self.uint(u32::try_from(b.opposite).expect("opp id"));
                        self.count(b.hints.len());
                        for &h in &b.hints {
                            self.uint(u32::try_from(h).expect("hint id"));
                        }
                    }
                }
            }
        }
    }
}

fn sat_value_bytes(w: &mut Wire, value: &BvVal) {
    let n = (value.width() as usize).div_ceil(8);
    w.0.extend(value.limbs().iter().flat_map(|x| x.to_le_bytes()).take(n));
}

fn sat_kind(w: &mut Wire, k: &Kind) {
    use Kind::*;
    match *k {
        Bool(false) => w.tag(0),
        Bool(true) => w.tag(1),
        Not => w.tag(4),
        And => w.tag(5),
        Or => w.tag(6),
        Xor => w.tag(7),
        Eq => w.tag(9),
        Ite => w.tag(10),
        BvNot => w.tag(11),
        BvNeg => w.tag(12),
        BvAnd => w.tag(13),
        BvOr => w.tag(14),
        BvXor => w.tag(15),
        BvAdd => w.tag(16),
        BvSub => w.tag(17),
        BvMul => w.tag(18),
        BvShl => w.tag(23),
        BvLshr => w.tag(24),
        BvAshr => w.tag(25),
        BvUlt => w.tag(26),
        BvSlt => w.tag(28),
        Concat => w.tag(30),
        Extract { hi, lo } => w.fields(31, &[hi, lo]),
        SignExt(k) => w.fields(33, &[k]),
        Select => w.tag(34),
        Store => w.tag(35),
        ConstArray => w.tag(36),
        other @ (Const(_)
        | Var(_)
        | BvUdiv
        | BvUrem
        | BvSdiv
        | BvSrem
        | BvSmod
        | BvRol
        | BvRor
        | RomArray { .. }
        | Apply(_)
        | RomRead { .. }
        | Fp(_)) => panic!("unexpected kind {other:?}"),
    }
}

/// Encodes a `ProofQuery`'s constraint prefix (binary `And`/`Or` only) into
/// `CIRTCERT` v2, plus optional `BooleanRefutation` proof attached to `root`.
fn encode_query_cert(q: &ProofQuery, proof: Option<(u32, &LratArtifact)>) -> (Vec<u8>, Vec<u32>) {
    let mut w = Wire::default();
    w.header();
    w.section(q.declarations().len(), |s| {
        for (i, d) in q.declarations().iter().enumerate() {
            let Declaration::Variable { name, sort, occurrence } = d else {
                panic!("expected variable declaration");
            };
            let label = format!("{occurrence}:{name:?}");
            s.decl(i as u32, 0, |x| x.sat_sort(*sort), &label);
        }
    });
    let nodes = q.expressions();
    w.section(nodes.len(), |s| {
        for (i, e) in nodes.iter().enumerate() {
            let args: Vec<u32> = e.args.iter().map(|id| id.index() as u32).collect();
            s.expr(
                i as u32,
                |x| x.sat_sort(e.sort),
                |x| match &e.op {
                    OriginOp::Variable(d) => x.fields(3, &[d.index() as u32]),
                    OriginOp::Constant(v) => {
                        x.tag(2);
                        sat_value_bytes(x, v);
                    }
                    OriginOp::Builtin(k) => sat_kind(x, k),
                    other @ (OriginOp::Apply(_)
                    | OriginOp::RomArray { .. }
                    | OriginOp::RomRead { .. }) => panic!("unexpected origin op {other:?}"),
                },
                &args,
            );
        }
    });
    w.ctx_root();
    let roots: Vec<u32> = q
        .assertions()
        .iter()
        .chain(q.assumptions())
        .map(|id| id.index() as u32)
        .collect();
    let formula = roots[0];
    w.section(1, |s| {
        s.proof_refutation(0, formula, |r| {
            if let Some((num_vars, lrat)) = proof {
                r.proof_bool_refute(num_vars, lrat);
            } else {
                r.tag(20); // RefuteFalse (statement placeholder)
            }
        });
    });
    (w.0, roots)
}

fn hex_digest(bytes: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn fold_and(s: &mut Solver, terms: &[Term]) -> Term {
    let mut acc = terms[0];
    for &t in &terms[1..] {
        acc = s.and(&[acc, t]);
    }
    acc
}

fn fold_or(s: &mut Solver, terms: &[Term]) -> Term {
    let mut acc = terms[0];
    for &t in &terms[1..] {
        acc = s.or(&[acc, t]);
    }
    acc
}

fn pigeonhole_query(pigeons: usize, holes: usize) -> ProofQuery {
    let mut s = Solver::new();
    let mut x = Vec::with_capacity(pigeons);
    for p in 0..pigeons {
        let mut row = Vec::with_capacity(holes);
        for h in 0..holes {
            row.push(s.declare_bool(&format!("p{p}_h{h}")));
        }
        x.push(row);
    }
    let mut clauses = Vec::new();
    for row in &x {
        clauses.push(fold_or(&mut s, row));
    }
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                let n1 = s.not(x[p1][h]);
                let n2 = s.not(x[p2][h]);
                clauses.push(s.or(&[n1, n2]));
            }
        }
    }
    let root = fold_and(&mut s, &clauses);
    s.assert(root);
    s.proof_query(&[], &[], ProofProfile::default()).expect("proof query")
}

#[test]
fn c8_canonical_cnf_sha256_parity_and_pure_bv_refutation() {
    let checker = checker();
    let mut s = Solver::new();
    let a = s.declare_bv("a", 4);
    let b = s.declare_bv("b", 4);
    let c = s.declare_bool("c");
    let three = s.bv_u64(3, 4);
    let add = s.bvadd(a, b);
    let sub = s.bvsub(add, three);
    let neg = s.bvneg(sub);
    let mul = s.bvmul(neg, three);
    let shl = s.bvshl(mul, a);
    let lshr = s.bvlshr(shl, b);
    let ashr = s.bvashr(lshr, three);
    let cat = s.concat(ashr, a);
    let ext = s.extract(cat, 5, 2);
    let sext = s.sext(ext, 4);
    let narrow = s.extract(sext, 3, 0);
    let not_sext = s.bvnot(narrow);
    let xored = s.bvxor(not_sext, a);
    let ored = s.bvor(xored, b);
    let bw = s.bvand(ored, three);
    let mux = s.ite(c, bw, add);
    let ult = s.bvult(mux, a);
    let slt = s.bvslt(a, mux);
    let eq = s.eq(mux, add);
    let x_cmp = s.xor(ult, slt);
    let n_eq = s.not(eq);
    let cond = s.or(&[x_cmp, n_eq]);
    let conj = s.and(&[cond, c]);
    s.assert(conj);

    let q = s.proof_query(&[], &[], ProofProfile::default()).expect("query");
    let prod = q.canonical_cnf().expect("canonical cnf");
    let (stmt_bytes, roots) = encode_query_cert(&q, None);
    let (vars, clauses, sha) = checker.dump_cnf(&stmt_bytes, &roots);
    assert_eq!(vars, prod.cnf().num_vars());
    assert_eq!(clauses, prod.cnf().num_clauses());
    assert_eq!(sha, hex_digest(&prod.original().sha256));

    // Prove a real nontrivial BV arithmetic contradiction surviving `Terms` capture:
    //   8-bit (x + y == 5) && (y + z == 7) && (x + z == 11)
    //   (2 * (x + y + z) == 23 mod 256 is impossible; `BvAdd` gates stay in DAG!)
    let mut s2 = Solver::new();
    let x = s2.declare_bv("x", 8);
    let y = s2.declare_bv("y", 8);
    let z = s2.declare_bv("z", 8);
    let xy = s2.bvadd(x, y);
    let yz = s2.bvadd(y, z);
    let xz = s2.bvadd(x, z);
    let c5 = s2.bv_u64(5, 8);
    let c7 = s2.bv_u64(7, 8);
    let c11 = s2.bv_u64(11, 8);
    let e1 = s2.eq(xy, c5);
    let e2 = s2.eq(yz, c7);
    let e3 = s2.eq(xz, c11);
    let e12 = s2.and(&[e1, e2]);
    let root2 = s2.and(&[e12, e3]);
    s2.assert(root2);
    let q2 = s2.proof_query(&[], &[], ProofProfile::default()).expect("q2");
    assert!(
        q2.expressions()
            .iter()
            .any(|e| matches!(e.op, OriginOp::Builtin(Kind::BvAdd))),
        "C8 refutation DAG must retain BvAdd gates"
    );
    let BooleanProofOutcome::Unsat(bp) =
        q2.prove_boolean(BooleanProofMode::RupOriented, ElaborationLimits::default())
    else {
        panic!("expected UNSAT Boolean proof");
    };
    assert!(
        bp.canonical.cnf().num_clauses() > 10,
        "C8 must exercise nontrivial arithmetic CNF clauses"
    );
    assert!(
        bp.lrat.steps.iter().all(|st| !matches!(st, LratStep::Rat { .. })),
        "RupOriented must emit zero RAT steps"
    );
    let (stmt, _) = encode_query_cert(&q2, None);
    let (cert, _) = encode_query_cert(&q2, Some((bp.canonical.cnf().num_vars(), &bp.lrat)));
    checker.verify_frames(&stmt, &cert, 0);
}

#[test]
fn c9_rup_oriented_and_c10_general_rat_refutations_and_lrat_mutations() {
    let checker = checker();

    // C9: 4 pigeons / 3 holes in RupOriented mode -> zero RAT steps, exit 0.
    let q_rup = pigeonhole_query(4, 3);
    let BooleanProofOutcome::Unsat(bp_rup) =
        q_rup.prove_boolean(BooleanProofMode::RupOriented, ElaborationLimits::default())
    else {
        panic!("expected 4/3 UNSAT");
    };
    assert!(bp_rup.lrat.steps.iter().all(|st| !matches!(st, LratStep::Rat { .. })));
    let (stmt_rup, _) = encode_query_cert(&q_rup, None);
    let (cert_rup, _) =
        encode_query_cert(&q_rup, Some((bp_rup.canonical.cnf().num_vars(), &bp_rup.lrat)));
    checker.verify_frames(&stmt_rup, &cert_rup, 0);

    // LRAT mutation: drop essential conflict-completing hint in first RUP step -> exit 2.
    if let Some((idx, LratStep::Rup { hints, .. })) = bp_rup
        .lrat
        .steps
        .iter()
        .enumerate()
        .find(|(_, st)| matches!(st, LratStep::Rup { hints, .. } if !hints.is_empty()))
    {
        let mut bad_lrat = bp_rup.lrat.clone();
        if let LratStep::Rup { hints: h, .. } = &mut bad_lrat.steps[idx] {
            let _ = h.pop();
        }
        let (bad_cert, _) =
            encode_query_cert(&q_rup, Some((bp_rup.canonical.cnf().num_vars(), &bad_lrat)));
        assert!(!hints.is_empty());
        assert_ne!(bad_cert, cert_rup);
        checker.verify_frames(&stmt_rup, &bad_cert, 2);
    }

    // LRAT mutation: omit essential root unit hint from final empty clause -> exit 2.
    let mut no_root = bp_rup.lrat.clone();
    if let Some(LratStep::Rup { hints, .. }) = no_root.steps.last_mut() {
        let _ = hints.pop();
    }
    let (no_root_cert, _) =
        encode_query_cert(&q_rup, Some((bp_rup.canonical.cnf().num_vars(), &no_root)));
    checker.verify_frames(&stmt_rup, &no_root_cert, 2);

    // LRAT mutation: reference a deleted clause ID -> exit 2.
    let mut del_ref = bp_rup.lrat.clone();
    if let Some(pos) = del_ref.steps.iter().position(|st| {
        matches!(st, LratStep::Rup { hints, .. } if !hints.is_empty())
    }) && let LratStep::Rup { hints, .. } = &del_ref.steps[pos]
    {
        let victim = hints[0];
        del_ref.steps.insert(pos, LratStep::Delete { id: victim });
    }
    let (del_cert, _) =
        encode_query_cert(&q_rup, Some((bp_rup.canonical.cnf().num_vars(), &del_ref)));
    checker.verify_frames(&stmt_rup, &del_cert, 2);

    // C10: 5 pigeons / 4 holes in General mode -> real RAT factoring step verified!
    let q_rat = pigeonhole_query(5, 4);
    let BooleanProofOutcome::Unsat(bp_rat) =
        q_rat.prove_boolean(BooleanProofMode::General, ElaborationLimits::default())
    else {
        panic!("expected 5/4 UNSAT");
    };
    let rat_idx = bp_rat
        .lrat
        .steps
        .iter()
        .position(|st| matches!(st, LratStep::Rat { blocks, .. } if blocks.len() > 1))
        .expect("General mode on 5/4 pigeonhole should emit a multi-block RAT step");
    let (stmt_rat, _) = encode_query_cert(&q_rat, None);
    let max_lrat_var = |base: u32, lrat: &LratArtifact| -> u32 {
        let mut m = base;
        for st in &lrat.steps {
            let clause = match st {
                LratStep::Delete { .. } => continue,
                LratStep::Rup { clause, .. } | LratStep::Rat { clause, .. } => clause,
            };
            for lit in clause {
                m = m.max(lit.var().index() as u32 + 1);
            }
        }
        m
    };
    let (cert_rat, _) = encode_query_cert(
        &q_rat,
        Some((max_lrat_var(bp_rat.canonical.cnf().num_vars(), &bp_rat.lrat), &bp_rat.lrat)),
    );
    checker.verify_frames(&stmt_rat, &cert_rat, 0);

    // LRAT mutation: omit required RAT coverage block -> exit 2.
    let mut bad_rat = bp_rat.lrat.clone();
    if let LratStep::Rat { blocks, .. } = &mut bad_rat.steps[rat_idx] {
        blocks.pop();
    }
    let (bad_rat_cert, _) = encode_query_cert(
        &q_rat,
        Some((max_lrat_var(bp_rat.canonical.cnf().num_vars(), &bad_rat), &bad_rat)),
    );
    checker.verify_frames(&stmt_rat, &bad_rat_cert, 2);
}

#[test]
fn c7_c11_array_and_mixed_arith_memory_end_to_end() {
    let checker = checker();

    // First verify sat-smt's own one-sided array reduction produces non-empty theory
    // evidence and valid SLR1 proof on a guarded memory contradiction:
    //   (i == j) && (select(store(A, i, x + y), j) != (y + x))
    let mut s = Solver::new();
    let arr_a = s.declare_array("A", 8, 8);
    let i = s.declare_bv("i", 8);
    let j = s.declare_bv("j", 8);
    let x = s.declare_bv("x", 8);
    let y = s.declare_bv("y", 8);
    let xy = s.bvadd(x, y);
    let yx = s.bvadd(y, x);
    let st = s.store(arr_a, i, xy);
    let rd = s.select(st, j);
    let eq_ij = s.eq(i, j);
    let eq_rd = s.eq(rd, yx);
    let neq_v = s.not(eq_rd);
    let vc = s.and(&[eq_ij, neq_v]);
    s.assert(vc);
    let q_arr = s.proof_query(&[], &[], ProofProfile::default()).expect("q_arr");
    let BooleanProofOutcome::Unsat(bp_arr) =
        q_arr.prove_boolean(BooleanProofMode::RupOriented, ElaborationLimits::default())
    else {
        panic!("expected guarded array+arith UNSAT");
    };
    assert!(!bp_arr.canonical.theory().lemmas.is_empty());

    // Now build the abstracted pure-BV obligation corresponding to
    //   from: !( !(i == j) || (select(store(A, i, x + y), j) == (y + x)) )
    //   retained: ReadOverWriteUncond (select(store(A,i,x+y),j) == ite(i==j, x+y, select(A,j)))
    //   to: !( !(i == j) || (r_rd == (y + x)) ) && (r_rd == ite(i == j, x + y, r_base))
    // Using `Not(Or(...))` for `from` prevents `sat-smt` from flattening `to` into a 3-arg `And`.
    // Prove `to` UNSAT via fresh sat-smt `prove_boolean`, then compose inside
    // standalone `ir-cert-check`: OneSidedAbstraction + BooleanRefutation + Refute!
    let mut sb = Solver::new();
    let si = sb.declare_bv("i", 8);
    let sj = sb.declare_bv("j", 8);
    let sx = sb.declare_bv("x", 8);
    let sy = sb.declare_bv("y", 8);
    let r_rd = sb.declare_bv("r_rd", 8);
    let r_base = sb.declare_bv("r_base", 8);
    let sxy = sb.bvadd(sx, sy);
    let syx = sb.bvadd(sy, sx);
    let seq_ij = sb.eq(si, sj);
    let snot_eq_ij = sb.not(seq_ij);
    let eq_rrd = sb.eq(r_rd, syx);
    let sor = sb.or(&[snot_eq_ij, eq_rrd]);
    let sleft = sb.not(sor);
    let site = sb.ite(seq_ij, sxy, r_base);
    let slemma = sb.eq(r_rd, site);
    let sto = sb.and(&[sleft, slemma]);
    sb.assert(sto);
    let q_bv = sb.proof_query(&[], &[], ProofProfile::default()).expect("q_bv");
    let BooleanProofOutcome::Unsat(bp_bv) =
        q_bv.prove_boolean(BooleanProofMode::RupOriented, ElaborationLimits::default())
    else {
        panic!("expected abstracted pure-BV UNSAT");
    };

    // Build exact C11 certificate whose `to` sub-DAG matches `q_bv`'s postorder variable order:
    // Use `q_bv` directly inside the expression table, prepend A/store/select nodes for `from`!
    let bv_nodes = q_bv.expressions();
    let bv_base = 10u32; // offset where `bv_nodes` starts
    let bv_root = bv_base + (q_bv.assertions()[0].index() as u32);
    let make_c11 = |mutate_reverse_sat: bool, mutate_alias_no_guard: bool, mutate_nonfresh_aux: bool| -> (Vec<u8>, Vec<u8>) {
        // Map `q_bv`'s 6 declarations onto DeclIds 1..=6 (A is 0).
        let mut map_decl = [0u32; 6];
        for (i, d) in q_bv.declarations().iter().enumerate() {
            let Declaration::Variable { name, .. } = d else { panic!() };
            let target = match name.as_deref().unwrap_or("") {
                "i" => 1,
                "j" => 2,
                "x" => 3,
                "y" => 4,
                "r_rd" => 5,
                "r_base" => 6,
                other => panic!("unexpected decl {other}"),
            };
            map_decl[i] = target;
        }
        let mut expr_for_decl = [0u32; 7];
        for (i, e) in bv_nodes.iter().enumerate() {
            if let OriginOp::Variable(d) = e.op {
                expr_for_decl[map_decl[d.index()] as usize] = bv_base + i as u32;
            }
        }
        // Prefix exprs 0..10 (only referencing decls, never forward-referencing bv_nodes!).
        // To avoid any forward ref, put `bv_nodes` FIRST (0..bv_len), then `from` nodes after!
        let bv_len = bv_nodes.len() as u32;
        let find_bv = |pred: &dyn Fn(&sat_smt::proof::OriginExpr) -> bool| -> u32 {
            bv_nodes.iter().position(pred).expect("node") as u32
        };
        let e_i = find_bv(&|e| matches!(e.op, OriginOp::Variable(d) if map_decl[d.index()] == 1));
        let e_j = find_bv(&|e| matches!(e.op, OriginOp::Variable(d) if map_decl[d.index()] == 2));
        let e_x = find_bv(&|e| matches!(e.op, OriginOp::Variable(d) if map_decl[d.index()] == 3));
        let e_y = find_bv(&|e| matches!(e.op, OriginOp::Variable(d) if map_decl[d.index()] == 4));
        let e_xy = find_bv(&|e| {
            matches!(e.op, OriginOp::Builtin(Kind::BvAdd))
                && ((e.args[0].index() as u32 == e_x && e.args[1].index() as u32 == e_y)
                    || (e.args[0].index() as u32 == e_y && e.args[1].index() as u32 == e_x))
        });
        let e_yx = e_xy;
        let e_eq_ij = find_bv(&|e| {
            matches!(e.op, OriginOp::Builtin(Kind::Eq))
                && ((e.args[0].index() as u32 == e_i && e.args[1].index() as u32 == e_j)
                    || (e.args[0].index() as u32 == e_j && e.args[1].index() as u32 == e_i))
        });
        let e_not_eq_ij = find_bv(&|e| {
            matches!(e.op, OriginOp::Builtin(Kind::Not)) && e.args[0].index() as u32 == e_eq_ij
        });
        let e_to = q_bv.assertions()[0].index() as u32;
        let _ = (expr_for_decl, bv_root);

        let e_a = bv_len;
        let e_st = bv_len + 1;
        let e_rd = bv_len + 2;
        let e_aj = bv_len + 3;
        let e_ite = bv_len + 4;
        let e_eq_rd = bv_len + 5;
        let e_or_rd = bv_len + 6;
        let e_from = bv_len + 7;
        let total_exprs = bv_len + 8;

        let build = |with_proof: bool| -> Vec<u8> {
            let mut w = Wire::default();
            w.header();
            w.section(7, |d| {
                d.decl(0, 0, |x| x.sort_arr(8, 8), "A");
                d.decl(1, 0, |x| x.sort_bv(8), "i");
                d.decl(2, 0, |x| x.sort_bv(8), "j");
                d.decl(3, 0, |x| x.sort_bv(8), "x");
                d.decl(4, 0, |x| x.sort_bv(8), "y");
                d.decl(5, 4, |x| x.sort_bv(8), "r_rd");
                d.decl(6, 4, |x| x.sort_bv(8), "r_base");
            });
            w.section(total_exprs as usize, |s| {
                for (i, e) in bv_nodes.iter().enumerate() {
                    let args: Vec<u32> = e.args.iter().map(|id| id.index() as u32).collect();
                    s.expr(
                        i as u32,
                        |x| x.sat_sort(e.sort),
                        |x| match &e.op {
                            OriginOp::Variable(d) => x.fields(3, &[map_decl[d.index()]]),
                            OriginOp::Constant(v) => {
                                x.tag(2);
                                sat_value_bytes(x, v);
                            }
                            OriginOp::Builtin(k) => sat_kind(x, k),
                            other @ (OriginOp::Apply(_)
                            | OriginOp::RomArray { .. }
                            | OriginOp::RomRead { .. }) => panic!("unexpected {other:?}"),
                        },
                        &args,
                    );
                }
                s.expr(e_a, |x| x.sort_arr(8, 8), |o| o.fields(3, &[0]), &[]);
                s.expr(e_st, |x| x.sort_arr(8, 8), |o| o.tag(35), &[e_a, e_i, e_xy]);
                s.expr(e_rd, |x| x.sort_bv(8), |o| o.tag(34), &[e_st, e_j]);
                s.expr(e_aj, |x| x.sort_bv(8), |o| o.tag(34), &[e_a, e_j]);
                s.expr(e_ite, |x| x.sort_bv(8), |o| o.tag(10), &[e_eq_ij, e_xy, e_aj]);
                s.expr(e_eq_rd, |x| x.tag(0), |o| o.tag(9), &[e_rd, e_yx]);
                let abs_or_node = bv_nodes.iter().position(|e| {
                    matches!(e.op, OriginOp::Builtin(Kind::Or))
                }).expect("or node");
                let abs_or_lhs_is_not_eq = bv_nodes[abs_or_node].args[0].index() as u32 == e_not_eq_ij;
                let or_args = if abs_or_lhs_is_not_eq {
                    [e_not_eq_ij, e_eq_rd]
                } else {
                    [e_eq_rd, e_not_eq_ij]
                };
                s.expr(e_or_rd, |x| x.tag(0), |o| o.tag(6), &or_args);
                s.expr(e_from, |x| x.tag(0), |o| o.tag(4), &[e_or_rd]);
            });
            w.ctx_root();
            let root_steps = if with_proof { 4 } else { 1 };
            w.section(root_steps, |s| {
                if !with_proof {
                    s.proof_refutation(0, e_from, |r| r.tag(20));
                    return;
                }
                // 0: TermEq(ROOT, e_rd, e_ite) via ReadOverWriteUncond (or missing guard mutant!)
                let row_rhs = if mutate_alias_no_guard { e_aj } else { e_ite };
                s.uint(0);
                s.fields(0, &[0, e_rd, row_rhs]);
                s.fields(25, &[0]); // ArrayRule::ReadOverWriteUncond
                // 1: SatPreserving(from, to) via OneSidedAbstraction (or reversed mutant!)
                let (abs_from, abs_to) = if mutate_reverse_sat {
                    (e_to, e_from)
                } else {
                    (e_from, e_to)
                };
                s.uint(1);
                s.fields(5, &[abs_from, abs_to]);
                s.tag(25);
                s.tag(6); // OneSidedAbstraction
                s.count(2);
                let rd_decl = if mutate_nonfresh_aux { 3 } else { 5 };
                s.uint(e_rd);
                s.uint(rd_decl);
                s.uint(e_aj);
                s.uint(6);
                s.count(1);
                s.uint(0); // retained = [ProofId(0)]
                // 2: Refutation(to) via BooleanRefutation (from real sat-smt + sat-proof-elab SLR1!)
                s.proof_refutation(2, e_to, |r| {
                    r.proof_bool_refute(bp_bv.canonical.cnf().num_vars(), &bp_bv.lrat);
                });
                // 3: Refutation(from) via Refute(1, 2)
                s.proof_refutation(3, e_from, |r| r.fields(22, &[1, 2]));
            });
            w.0
        };
        (build(false), build(true))
    };

    let (stmt, cert) = make_c11(false, false, false);
    checker.verify_frames(&stmt, &cert, 0);

    // Mutations: reverse SatPreserving direction, drop alias guard, nonfresh replacement aux.
    let (s1, c1) = make_c11(true, false, false);
    checker.verify_frames(&s1, &c1, 2);
    let (s2, c2) = make_c11(false, true, false);
    checker.verify_frames(&s2, &c2, 2);
    let (s3, c3) = make_c11(false, false, true);
    checker.verify_frames(&s3, &c3, 2);
}

#[test]
fn statement_context_term_and_reduction_negation_mutations() {
    let checker = checker();
    let frame = |decl_own: u8, root_is_false: bool, under_neg: bool, sibling_reuse: bool, bad_extract: bool| -> (Vec<u8>, Vec<u8>) {
        let build = |is_stmt: bool| -> Vec<u8> {
            let mut w = Wire::default();
            w.header();
            w.section(1, |d| d.decl(0, if is_stmt { 0 } else { decl_own }, |x| x.sort_bv(4), "x"));
            w.section(5, |s| {
                s.expr(0, |x| x.sort_bv(4), |o| o.fields(3, &[0]), &[]); // x
                let hi = if bad_extract && !is_stmt { 2 } else { 1 };
                let ow = if bad_extract && !is_stmt { 3 } else { 2 };
                s.expr(1, |x| x.sort_bv(ow), |o| o.fields(31, &[hi, 0]), &[0]); // extract
                s.expr(2, |x| x.tag(0), |o| o.tag(0), &[]); // false
                s.expr(3, |x| x.tag(0), |o| o.tag(1), &[]); // true
                s.expr(4, |x| x.tag(0), |o| o.tag(4), &[2]); // !false
            });
            w.section(if sibling_reuse { 3 } else { 1 }, |c| {
                c.uint(0);
                c.tag(0);
                if sibling_reuse {
                    c.uint(1);
                    c.fields(1, &[0, 2]); // Assume(ROOT, false)
                    c.uint(2);
                    c.fields(1, &[0, 3]); // Assume(ROOT, true)
                }
            });
            if is_stmt {
                w.section(1, |p| {
                    if sibling_reuse {
                        p.uint(0);
                        p.fields(0, &[2, 2, 3]);
                        p.fields(0, &[2]);
                    } else if under_neg {
                        p.uint(0);
                        p.fields(0, &[0, 2, 2]);
                        p.tag(2); // Refl placeholder
                    } else {
                        let f = if root_is_false { 2 } else { 4 };
                        p.proof_refutation(0, f, |r| r.tag(20));
                    }
                });
            } else if under_neg {
                w.section(1, |p| {
                    p.uint(0);
                    p.fields(0, &[0, 2, 2]); // TermEq instead of SatPreserving!
                    p.fields(25, &[6]);
                    p.count(0);
                    p.count(0);
                });
            } else if sibling_reuse {
                w.section(2, |p| {
                    p.uint(0);
                    p.fields(0, &[1, 2, 3]); // TermEq(ctx 1, false, true) by Assumption(1)
                    p.fields(0, &[1]);
                    p.uint(1);
                    p.fields(0, &[2, 2, 3]); // Reuse Assumption(1) inside sibling ctx 2!
                    p.fields(0, &[1]);
                });
            } else {
                w.section(1, |p| {
                    let f = if root_is_false { 2 } else { 3 };
                    p.proof_refutation(0, f, |r| r.tag(20));
                });
            }
            w.0
        };
        (build(true), build(false))
    };

    // Change requested domain (ownership ImmutableFormal -> Mutable) => ExpectedMismatch (exit 4).
    let (s, c) = frame(1, true, false, false, false);
    checker.verify_frames(&s, &c, 4);
    // Change observed output (root formula false -> true) => ExpectedMismatch (exit 4).
    let (s, c) = frame(0, false, false, false, false);
    checker.verify_frames(&s, &c, 4);
    // Directed reduction misused as TermEq (under negation) => InvalidRule (exit 2).
    let (s, c) = frame(0, true, true, false, false);
    checker.verify_frames(&s, &c, 2);
    // Reuse branch assumption in sibling context => InvalidRule (exit 2).
    let (s, c) = frame(0, true, false, true, false);
    checker.verify_frames(&s, &c, 2);
    // Change extraction index / width => ExpectedMismatch (exit 4).
    let (s, c) = frame(0, true, false, false, true);
    checker.verify_frames(&s, &c, 4);
}
