//! Producer-side primitive spelling of the two operations outside v2's
//! concrete vocabulary. Keep the original CFG, all memory/flag operations,
//! instruction order and final SSA IDs. The standalone checker trusts lifting
//! (including this expansion); the symbolic proof uses the unmodified L0.
use crate::{
    Result,
    image::{DATA, Image, RETURN, SCALAR, SP, VECTOR},
};
use arch_common::{hex_bytes, registers::x86, sha256};
use ir_core::ast::*;
use ir_sat::{
    discovery::FrozenDfa,
    proof::export_v2::{self, Byte, Observation, Request, State},
};
use ir_sdk::verify::script::{Body, Register, X86Reg};
use std::{
    collections::BTreeMap,
    fs,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

fn literal(w: Width, n: u64) -> Operand {
    Operand::Imm(Bits::from_u64(w, n))
}

struct Primitive<'a> {
    out: &'a mut Vec<Inst>,
    next: &'a mut u32,
}
impl Primitive<'_> {
    fn emit(&mut self, op: Op, width: Width, args: Vec<Operand>) -> Operand {
        let id = ValueId(*self.next);
        *self.next += 1;
        self.out.push(Inst {
            op,
            args,
            results: vec![Binding { id, width }],
        });
        Operand::Value(id)
    }
    fn select(&mut self, i: Inst) -> Result<()> {
        let w = i.results[0].width;
        assert_eq!(w.bits(), 128);
        let mut packed = None;
        for j in 0..16 {
            let index = self.emit(
                Op::Extract {
                    lo: 8 * j,
                    width: Width::B8,
                },
                Width::B8,
                vec![i.args[1].clone()],
            );
            // Zero-extend *before* multiplying by 8. Out-of-range byte
            // indices produce the zero result of a logical overshift.
            let index = self.emit(Op::ZExt(w), w, vec![index]);
            let count = self.emit(Op::Binary(Binary::Shl), w, vec![index, literal(w, 3)]);
            let src = self.emit(Op::Binary(Binary::LShr), w, vec![i.args[0].clone(), count]);
            let b = self.emit(Op::Trunc(Width::B8), Width::B8, vec![src]);
            packed = Some(if let Some(p) = packed {
                self.emit(Op::Concat, Width::try_from((j + 1) * 8)?, vec![b, p])
            } else {
                b
            });
        }
        self.out.last_mut().ok_or("missing packed lanes")?.results = i.results;
        Ok(())
    }
    fn align(&mut self, pair: Inst, shift: Inst, extract: Inst) -> Result<()> {
        let [Operand::Value(v), Operand::Imm(n)] = &*shift.args else {
            return Err("nonliteral alignment".into());
        };
        let x = Width::try_from(128)?;
        let wide = Width::try_from(256)?;
        if pair.op != Op::Concat
            || shift.op != Op::Binary(Binary::LShr)
            || *v != pair.results[0].id
            || shift.results[0].width != wide
            || extract.op != (Op::Extract { lo: 0, width: x })
            || extract.args != [Operand::Value(shift.results[0].id)]
            || n.width() != wide
            || *n != Bits::from_u64(wide, n.low_u64())
            || !(1..128).contains(&n.low_u64())
        {
            return Err("unsupported wide expression".into());
        }
        let cut = n.low_u64() as u16;
        let high = Width::try_from(cut)?;
        let low = Width::try_from(128 - cut)?;
        let a = self.emit(
            Op::Extract { lo: 0, width: high },
            high,
            vec![pair.args[0].clone()],
        );
        let b = self.emit(
            Op::Extract {
                lo: cut,
                width: low,
            },
            low,
            vec![pair.args[1].clone()],
        );
        self.out.push(Inst {
            op: Op::Concat,
            args: vec![a, b],
            results: extract.results,
        });
        Ok(())
    }
}

fn primitives(body: &Body) -> Result<Function> {
    let mut f = body.function().clone();
    let mut next = f
        .blocks
        .iter()
        .flat_map(|b| {
            b.params
                .iter()
                .chain(b.insts.iter().flat_map(|i| &i.results))
        })
        .chain(&f.params)
        .map(|p| p.id.0)
        .max()
        .ok_or("missing SSA")?
        + 1;
    for block in &mut f.blocks {
        if !block
            .insts
            .iter()
            .any(|i| i.op == Op::ByteSelect || i.results.iter().any(|b| b.width.bits() > 128))
        {
            continue;
        }
        let mut source = std::mem::take(&mut block.insts).into_iter();
        let mut p = Primitive {
            out: &mut block.insts,
            next: &mut next,
        };
        while let Some(inst) = source.next() {
            if inst.op == Op::ByteSelect {
                p.select(inst)?;
            } else if inst.results.first().is_some_and(|b| b.width.bits() == 256) {
                let shift = source.next().ok_or("missing wide shift")?;
                let extract = source.next().ok_or("missing wide extract")?;
                p.align(inst, shift, extract)?;
            } else {
                p.out.push(inst);
            }
        }
    }
    ir_core::verify::verify(&f)?;
    Ok(f)
}

fn rustc(dir: &Path) -> Command {
    let mut cmd = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    cmd.current_dir(dir)
        .env("TMPDIR", dir)
        .args(["--edition=2024", "-Dwarnings"]);
    cmd
}
fn checker(dir: &Path) -> Result<PathBuf> {
    let sdk = Path::new(env!("CARGO_MANIFEST_DIR"));
    let binary = dir.join("ir-cert-check");
    for cmd in [
        rustc(dir)
            .args(["--crate-name=ir_cert_check", "--crate-type=rlib"])
            .arg(sdk.join("../ir-cert-check/src/lib.rs")),
        rustc(dir)
            .args(["--extern", "ir_cert_check=libir_cert_check.rlib"])
            .arg(sdk.join("examples/15_simd_utf8_equivalence/checker.rs"))
            .arg("-o")
            .arg(&binary),
    ] {
        let status = cmd.status()?;
        if !status.success() {
            return Err(format!("standalone rustc: {status}").into());
        }
    }
    Ok(binary)
}
fn map(state: &mut State, base: u64, bytes: &[u8]) {
    state
        .memory
        .extend(bytes.iter().enumerate().map(|(i, &value)| {
            (
                base + i as u64,
                Byte {
                    value,
                    read: true,
                    write: false,
                },
            )
        }));
}
fn frame(out: &mut impl Write, bytes: &[u8]) -> Result<()> {
    out.write_all(&u32::try_from(bytes.len())?.to_le_bytes())?;
    out.write_all(bytes)?;
    Ok(())
}
fn hash(path: &Path) -> Result<String> {
    let mut digest = sha256::DigestReader::new(fs::File::open(path)?);
    std::io::copy(&mut digest, &mut std::io::sink())?;
    Ok(hex_bytes(&digest.finish()))
}

/// The finite packets below remain independent regression fixtures. The
/// unbounded result is one ranked, two-projection monitor theorem.
pub fn symbolic(
    image: &Image,
    s: &ir_sat::proof::Terms,
    raw: &ir_sat::proof::RawExprArena,
    theorem: &ir_sat::proof::CheckedEquivalence<'_>,
    prove: std::time::Duration,
) -> Result<()> {
    use ir_sat::proof::export_v2::symbolic::{LratProfile, Standalone, simulation};
    let checker = Standalone::build()?;
    checker.gate("utf8_scalar == utf8_ssse3", prove, || {
        simulation(s, raw, theorem, [&image.text; 2], LratProfile::RupOnly)
    })?;
    Ok(())
}

pub fn verify(
    image: &Image,
    scalar: &Body,
    vector: &Body,
    dfa: &FrozenDfa,
    traces: &[Vec<u8>],
    scratch: &Path,
) -> Result<()> {
    let root = match std::env::var_os("UTF8_CERT_DIR") {
        Some(dir) => PathBuf::from(dir),
        None => std::env::current_exe()?.with_file_name("15_simd_utf8_equivalence.certs"),
    };
    fs::create_dir_all(&root)?;
    let stamp = SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos();
    let dir = root.join(format!("run-{}-{stamp}", std::process::id()));
    // Exclusive creation: never reuse another run's files, even on a name collision.
    fs::create_dir(&dir)?;
    let binary = checker(scratch)?;
    println!(
        "{}: finite instances only; std-only rustc checker, trust image/lossless lift incl. producer ByteSelect and wide PALIGNR expansion; fixed fetch + SysV linkage",
        export_v2::PROFILE
    );
    let mut index = BufWriter::new(fs::File::create(dir.join("traces.tsv"))?);
    writeln!(
        index,
        "body\tframe\tbase\tbytes\tresult\tcertificate_bytes\tsha256"
    )?;
    for (name, body) in [(SCALAR, scalar), (VECTOR, vector)] {
        let root = body.program().entry().pc;
        let original = primitives(body)?;
        let mut req = Request {
            root,
            bodies: BTreeMap::from([(
                root,
                export_v2::Body {
                    original,
                    resumes: BTreeMap::new(),
                },
            )]),
            entry: State {
                registers: x86::BANK
                    .physical()
                    .map(|(reg, w)| (reg, Bits::from_u64(w, 0)))
                    .collect(),
                ..State::default()
            },
            image: Some((image.base, image.text.clone())),
            observation: Observation::default(),
            max_blocks: 10_000,
        };
        let problem = dir.join(format!("{name}.problems"));
        let certificate = dir.join(format!("{name}.cert-v2"));
        let mut expected = BufWriter::new(fs::File::create(&problem)?);
        let mut proofs = BufWriter::new(fs::File::create(&certificate)?);
        let mut total = 0;
        for (i, input) in traces.iter().enumerate() {
            let base = DATA + (i % 16) as u64;
            req.entry.memory.clear();
            map(&mut req.entry, SP, &RETURN.to_le_bytes());
            map(&mut req.entry, base, input);
            for (reg, n) in [
                (x86::RSP, SP),
                (X86Reg::RDI.id(), base),
                (X86Reg::RSI.id(), input.len() as u64),
            ] {
                req.entry
                    .registers
                    .insert(reg, Bits::from_u64(Width::B64, n));
            }
            // Expected RAX is from the frozen language, never the machine run.
            let accepts = dfa.accepts(input);
            req.observation
                .registers
                .insert(X86Reg::RAX.id(), Bits::from_u64(Width::B64, accepts.into()));
            let prepared = export_v2::prepare(&req)?;
            frame(&mut expected, prepared.statement())?;
            let proof = prepared.export()?;
            frame(&mut proofs, &proof)?;
            total += proof.len();
            writeln!(
                index,
                "{name}\t{i}\t{base:#x}\t{}\t{accepts}\t{}\t{}",
                hex_bytes(input),
                proof.len(),
                hex_bytes(&sha256::digest(&proof))
            )?;
        }
        expected.flush()?;
        proofs.flush()?;
        let output = Command::new(&binary)
            .arg(&problem)
            .arg(&certificate)
            .output()?;
        if !output.status.success() {
            return Err(format!(
                "{name} v2 checker: {}",
                String::from_utf8_lossy(&output.stderr)
            )
            .into());
        }
        let verified = String::from_utf8(output.stdout)?;
        assert_eq!(verified.trim(), format!("{} LiftedIr Ranked", traces.len()));
        println!(
            "  {name}: {} standalone verified, {total} certificate bytes; u32-LE framed bundle {} bytes SHA-256={}",
            verified.trim(),
            fs::metadata(&certificate)?.len(),
            hash(&certificate)?
        );
    }
    index.flush()?;
    println!(
        "  verified traces: {} (problems, cert-v2 bundles and per-certificate sizes and SHA-256 in traces.tsv); index SHA-256={}",
        dir.display(),
        hash(&dir.join("traces.tsv"))?
    );
    Ok(())
}
