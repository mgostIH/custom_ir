//! Wave 2 (`R98D`, `C7–C11`): end-to-end producer (`sat-smt` + `sat-proof-elab`
//! `SLR1`) → isolated `rustc`-compiled `std`-only `ir-cert-check` (`CIRTCERT`
//! v2 profile 1, tags 25 & 26). Zero shared Rust types or in-process linking.
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, Weak};

use ir_sat::proof::{
    Error, RawExprArena, RawOp, RawSort,
    array_bridge::{ArrayRule, Statement},
    vector::VectorEquation,
    w6_sequence::Reduction,
};
use sat_smt::proof::{
    BooleanProofMode, BooleanProofOutcome, Declaration, ElaborationLimits, LratArtifact, LratStep,
    OriginOp, ProofProfile, ProofQuery,
};
use sat_smt::proof::{LratProfile, ProofOrigin};
use sat_smt::{BvVal, Kind, Solver, Sort, Term};
use std::num::NonZeroU16;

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
            &[
                "--extern",
                "ir_cert_check=libir_cert_check.rlib",
                "-o",
                "verify",
            ][..],
        ),
        (
            checker.0.join("cnf_dump.rs"),
            &[
                "--extern",
                "ir_cert_check=libir_cert_check.rlib",
                "-o",
                "cnf_dump",
            ][..],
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
        assert_eq!(
            result.status.code(),
            Some(expect_status),
            "stdout={stdout}\nstderr={stderr}"
        );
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
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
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
            Sort::Array { index, value } => self.sort_arr(
                u16::try_from(index).expect("u16"),
                u16::try_from(value).expect("u16"),
            ),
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
    fn expr(
        &mut self,
        id: u32,
        sort: impl FnOnce(&mut Wire),
        op: impl FnOnce(&mut Wire),
        args: &[u32],
    ) {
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
            let Declaration::Variable {
                name,
                sort,
                occurrence,
            } = d
            else {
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
    s.proof_query(&[], &[], ProofProfile::default())
        .expect("proof query")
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

    let q = s
        .proof_query(&[], &[], ProofProfile::default())
        .expect("query");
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
    let q2 = s2
        .proof_query(&[], &[], ProofProfile::default())
        .expect("q2");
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
        bp.lrat
            .steps
            .iter()
            .all(|st| !matches!(st, LratStep::Rat { .. })),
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
    assert!(
        bp_rup
            .lrat
            .steps
            .iter()
            .all(|st| !matches!(st, LratStep::Rat { .. }))
    );
    let (stmt_rup, _) = encode_query_cert(&q_rup, None);
    let (cert_rup, _) = encode_query_cert(
        &q_rup,
        Some((bp_rup.canonical.cnf().num_vars(), &bp_rup.lrat)),
    );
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
    if let Some(pos) = del_ref
        .steps
        .iter()
        .position(|st| matches!(st, LratStep::Rup { hints, .. } if !hints.is_empty()))
        && let LratStep::Rup { hints, .. } = &del_ref.steps[pos]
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
        Some((
            max_lrat_var(bp_rat.canonical.cnf().num_vars(), &bp_rat.lrat),
            &bp_rat.lrat,
        )),
    );
    checker.verify_frames(&stmt_rat, &cert_rat, 0);

    // LRAT mutation: omit required RAT coverage block -> exit 2.
    let mut bad_rat = bp_rat.lrat.clone();
    if let LratStep::Rat { blocks, .. } = &mut bad_rat.steps[rat_idx] {
        blocks.pop();
    }
    let (bad_rat_cert, _) = encode_query_cert(
        &q_rat,
        Some((
            max_lrat_var(bp_rat.canonical.cnf().num_vars(), &bad_rat),
            &bad_rat,
        )),
    );
    checker.verify_frames(&stmt_rat, &bad_rat_cert, 2);
}

#[test]
fn c7_c11_array_and_mixed_arith_memory_end_to_end() -> Result<(), Error> {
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
    let q_arr = s
        .proof_query(&[], &[], ProofProfile::default())
        .expect("q_arr");
    let BooleanProofOutcome::Unsat(bp_arr) =
        q_arr.prove_boolean(BooleanProofMode::RupOriented, ElaborationLimits::default())
    else {
        panic!("expected guarded array+arith UNSAT");
    };
    assert!(!bp_arr.canonical.theory().lemmas.is_empty());

    // The portable proof starts with the unoptimized VC, not q_arr's
    // captured Terms. Freeze the statement before any solving or extension.
    let mut raw = RawExprArena::new();
    let a = raw.declare("A", array(8)?).expr();
    let [i, j, x, y] =
        ["i", "j", "x", "y"].map(|name| raw.declare(name, RawSort::bv(8).expect("byte")).expr());
    let xy = raw.apply(RawOp::Add, &[x, y])?;
    let yx = raw.apply(RawOp::Add, &[y, x])?;
    let store = raw.apply(RawOp::Store, &[a, i, xy])?;
    let rd = raw.apply(RawOp::Select, &[store, j])?;
    let alias = raw.apply(RawOp::Eq, &[i, j])?;
    let same = raw.apply(RawOp::Eq, &[rd, yx])?;
    let different = raw.apply(RawOp::Not, &[same])?;
    let vc = raw.apply(RawOp::And, &[alias, different])?;
    let source = Statement::refutation(raw, vc, LratProfile::RupOnly)?;
    let expected = source.expected();
    let query = source.query()?;
    assert_eq!(query.origin(), ProofOrigin::RawTerms);
    let canonical = query.canonical_cnf().expect("raw theory evidence");
    assert!(!canonical.theory().lemmas.is_empty());
    let mut proof = source.prove(Some(&canonical))?;
    assert_eq!(&proof.slr1[..4], b"SLR1");
    assert!(proof.split_top_and);
    assert_eq!(proof.lemmas[0].rule, ArrayRule::ReadOverWrite);
    checker.verify_frames(&expected, &proof.encode(), 0);

    // Reversing the one-sided reduction, dropping the alias guard, or
    // recycling a source declaration must each fail on the SAME statement.
    let abs = proof.abstraction.as_mut().expect("array reduction");
    std::mem::swap(&mut abs.from, &mut abs.to);
    checker.verify_frames(&expected, &proof.encode(), 2);
    let abs = proof.abstraction.as_mut().expect("array reduction");
    std::mem::swap(&mut abs.from, &mut abs.to);
    let rhs = std::mem::replace(&mut proof.lemmas[0].right, xy);
    checker.verify_frames(&expected, &proof.encode(), 2);
    proof.lemmas[0].right = rhs;
    let abs = proof.abstraction.as_mut().expect("array reduction");
    let original = std::mem::replace(&mut abs.replacements[0].1, x);
    checker.verify_frames(&expected, &proof.encode(), 2);
    let abs = proof.abstraction.as_mut().expect("array reduction");
    abs.replacements[0].1 = abs.replacements[1].1;
    checker.verify_frames(&expected, &proof.encode(), 2);
    proof
        .abstraction
        .as_mut()
        .expect("array reduction")
        .replacements[0]
        .1 = original;
    proof.split_top_and = false;
    checker.verify_frames(&expected, &proof.encode(), 2);
    proof.split_top_and = true;
    proof.slr1[4] ^= 1;
    checker.verify_frames(&expected, &proof.encode(), 2);
    Ok(())
}

fn array(bits: u16) -> Result<RawSort, Error> {
    Ok(RawSort::Array {
        index: NonZeroU16::new(bits).expect("index").try_into()?,
        value: NonZeroU16::new(8).expect("byte"),
    })
}

#[test]
fn path1_extensional_equality_conditional_and_const_array() -> Result<(), Error> {
    let checker = checker();
    let mut raw = RawExprArena::new();
    let ram = array(64)?;
    let RawSort::Array { index, .. } = ram else {
        unreachable!()
    };
    let a = raw.declare("$path1.0", ram).expr();
    let b = raw.declare("other", ram).expr();
    let i = raw.declare("i", RawSort::bv(64)?).expr();
    let g = raw.declare("g", RawSort::Bool).expr();
    let byte = raw.declare("byte", RawSort::bv(8)?).expr();
    let constant = raw.apply(RawOp::ConstArray(index), &[byte])?;
    let read = raw.apply(RawOp::Select, &[constant, i])?;
    let store = raw.apply(RawOp::Store, &[a, i, read])?;
    let same = raw.apply(RawOp::Store, &[b, i, byte])?;
    let branch = raw.apply(RawOp::Ite, &[g, store, same])?;
    let premise = raw.apply(RawOp::Eq, &[a, b])?;
    let goal = raw.apply(RawOp::Eq, &[branch, same])?;
    let bad = raw.apply(RawOp::Not, &[goal])?;
    let vc = raw.apply(RawOp::And, &[premise, bad])?;
    let source = Statement::refutation(raw, vc, LratProfile::RupOnly)?;
    let expected = source.expected();
    let canonical = source.query()?.canonical_cnf().expect("typed hints");
    let mut proof = source.prove(Some(&canonical))?;
    assert_eq!(
        proof.witnesses.len(),
        1,
        "only the negative equality needs a private index"
    );
    for rule in [
        ArrayRule::Constant,
        ArrayRule::Conditional,
        ArrayRule::ReadOverWrite,
        ArrayRule::EqInstantiation,
    ] {
        assert!(proof.lemmas.iter().any(|l| l.rule == rule));
    }
    checker.verify_frames(&expected, &proof.encode(), 0);
    let k = std::mem::replace(&mut proof.witnesses[0].fresh, i);
    checker.verify_frames(&expected, &proof.encode(), 2);
    proof.witnesses[0].fresh = k;
    let abs = proof.abstraction.as_mut().expect("abstraction");
    let slot = abs
        .replacements
        .iter_mut()
        .find(|(orig, _)| *orig == goal)
        .expect("array equality");
    slot.1 = g;
    checker.verify_frames(&expected, &proof.encode(), 2);
    Ok(())
}

#[test]
fn path1_refines_only_colliding_reads_and_never_promotes_a_sat_residual() -> Result<(), Error> {
    let checker = checker();
    let mut raw = RawExprArena::new();
    let a = raw.declare("ram", array(64)?).expr();
    let mut terms = Vec::new();
    let mut indices = Vec::new();
    for n in 0..12 {
        let i = raw.declare(format!("i{n}"), RawSort::bv(64)?).expr();
        indices.push(i);
        terms.push(raw.apply(RawOp::Select, &[a, i])?);
    }
    let alias = raw.apply(RawOp::Eq, &[indices[0], indices[11]])?;
    let same = raw.apply(RawOp::Eq, &[terms[0], terms[11]])?;
    let bad = raw.apply(RawOp::Not, &[same])?;
    let mut vc = raw.apply(RawOp::And, &[alias, bad])?;
    for &read in &terms[1..11] {
        let observed = raw.apply(RawOp::Eq, &[read, read])?;
        vc = raw.apply(RawOp::And, &[vc, observed])?;
    }
    let source = Statement::refutation(raw, vc, LratProfile::RupRat)?;
    let expected = source.expected();
    let proof = source.prove(None)?;
    assert!(
        proof
            .lemmas
            .iter()
            .all(|l| l.rule == ArrayRule::ReadConsistency)
    );
    assert!(proof.lemmas.len() < 66, "not all index pairs");
    checker.verify_frames(&expected, &proof.encode(), 0);

    let mut raw = RawExprArena::new();
    let a = raw.declare("A", array(64)?).expr();
    let b = raw.declare("B", array(64)?).expr();
    let source = Statement::equation(raw, a, b, LratProfile::RupOnly)?;
    assert!(
        source.prove(None).is_err(),
        "an arbitrary pair need not agree"
    );
    Ok(())
}

#[test]
fn path1_refutes_unobserved_positive_constant_array_equalities() -> Result<(), Error> {
    let checker = checker();
    for width in [1, 17, 64] {
        let mut raw = RawExprArena::new();
        let RawSort::Array { index, .. } = array(width)? else {
            unreachable!()
        };
        let zero = raw.bv(BvVal::zero(8));
        let one = raw.bv(BvVal::from_u64(1, 8));
        let a = raw.apply(RawOp::ConstArray(index), &[zero])?;
        let b = raw.apply(RawOp::ConstArray(index), &[one])?;
        let vc = raw.apply(RawOp::Eq, &[a, b])?;
        let statement = Statement::refutation(raw, vc, LratProfile::RupOnly)?;
        let expected = statement.expected();
        let proof = statement.prove(None)?;
        assert!(proof.witnesses.is_empty());
        assert_eq!(
            proof
                .lemmas
                .iter()
                .filter(|l| l.rule == ArrayRule::EqInstantiation)
                .count(),
            1
        );
        assert_eq!(
            proof
                .lemmas
                .iter()
                .filter(|l| l.rule == ArrayRule::Constant)
                .count(),
            2
        );
        checker.verify_frames(&expected, &proof.encode(), 0);
    }
    Ok(())
}

#[test]
fn path1_positive_equality_observes_inner_store_at_the_final_array() -> Result<(), Error> {
    let checker = checker();
    let mut raw = RawExprArena::new();
    let a = raw.declare("ram", array(64)?).expr();
    let i = raw.declare("i", RawSort::bv(64)?).expr();
    let j = raw.declare("j", RawSort::bv(64)?).expr();
    let x = raw.bv(BvVal::from_u64(1, 8));
    let y = raw.bv(BvVal::from_u64(2, 8));
    let first = raw.apply(RawOp::Store, &[a, i, x])?;
    let second = raw.apply(RawOp::Store, &[a, i, y])?;
    let left = raw.apply(RawOp::Store, &[first, j, x])?;
    let right = raw.apply(RawOp::Store, &[second, j, x])?;
    let equal = raw.apply(RawOp::Eq, &[left, right])?;
    let alias = raw.apply(RawOp::Eq, &[i, j])?;
    let different = raw.apply(RawOp::Not, &[alias])?;
    let vc = raw.apply(RawOp::And, &[equal, different])?;
    let source = Statement::refutation(raw, vc, LratProfile::RupOnly)?;
    let expected = source.expected();
    let proof = source.prove(None)?;
    assert!(proof.witnesses.is_empty());
    assert!(
        proof
            .lemmas
            .iter()
            .any(|l| l.rule == ArrayRule::EqInstantiation)
    );
    checker.verify_frames(&expected, &proof.encode(), 0);
    Ok(())
}

#[test]
fn utf8_vector_and_w6_open_equations_replay_as_rup_only_slr1() -> Result<(), Error> {
    let checker = checker();
    let verify = |raw: RawExprArena, lemma: ir_sat::proof::LemmaStatement| -> Result<(), Error> {
        assert!(lemma.premises.is_empty());
        let source = Statement::equation(raw, lemma.lhs, lemma.rhs, LratProfile::RupOnly)?;
        let expected = source.expected();
        let mut proof = source.prove(None)?;
        assert!(proof.abstraction.is_none());
        assert_eq!(&proof.slr1[..4], b"SLR1");
        checker.verify_frames(&expected, &proof.encode(), 0);
        // An extension variable absent from all original clauses has zero
        // opposite occurrences. Tag 2 must still be rejected by RupOnly.
        let vars = u32::from_le_bytes(proof.slr1[36..40].try_into().expect("variables"));
        let last = u64::from_le_bytes(proof.slr1[40..48].try_into().expect("clauses"));
        let mut rat = vec![2];
        rat.extend((last + 1).to_le_bytes());
        rat.extend(1u64.to_le_bytes());
        rat.extend((vars + 1).to_le_bytes());
        rat.extend(0u64.to_le_bytes());
        proof.slr1.splice(48..48, rat);
        checker.verify_frames(&expected, &proof.encode(), 2);
        Ok(())
    };
    for law in [
        VectorEquation::HighNibbles,
        VectorEquation::Pshufb {
            table: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 12],
            lane: 15,
        },
        VectorEquation::NonzeroMask,
        VectorEquation::History { distance: 3 },
    ] {
        let mut arena = RawExprArena::new();
        let lemma = law.statement(&mut arena)?;
        verify(arena, lemma)?;
    }
    for op in [Reduction::Sum32, Reduction::Xor32, Reduction::Saturating8] {
        let mut arena = RawExprArena::new();
        let lemma = op.associativity(&mut arena)?;
        verify(arena, lemma)?;
    }
    Ok(())
}

#[test]
fn statement_context_term_and_reduction_negation_mutations() {
    let checker = checker();
    let frame = |decl_own: u8,
                 root_is_false: bool,
                 under_neg: bool,
                 sibling_reuse: bool,
                 bad_extract: bool|
     -> (Vec<u8>, Vec<u8>) {
        let build = |is_stmt: bool| -> Vec<u8> {
            let mut w = Wire::default();
            w.header();
            w.section(1, |d| {
                d.decl(0, if is_stmt { 0 } else { decl_own }, |x| x.sort_bv(4), "x")
            });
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
