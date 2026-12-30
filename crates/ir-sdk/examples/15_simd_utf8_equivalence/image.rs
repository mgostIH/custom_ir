use crate::Result;
use arch_common::{Lifter, Window, registers::x86};
use arch_x86::{
    UNDEFINED_FLAGS, X86,
    feature::{self, FeatureReq, InstructionClass},
};
use ir_core::{
    ast::{Bits, BlockId, Op, Operand, Width},
    provenance::{Address, Site, SiteOrigin},
};
use ir_eval::{Executable, Exit, Step, memory::Ram};
use ir_sdk::verify::script::{Body, MachineKind, Register, X86Reg};
use object::{Object, ObjectSection, ObjectSymbol};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

pub const SP: u64 = 0x108;
pub const DATA: u64 = 0x203;
pub const RETURN: u64 = 0x401000;
pub const SCALAR: &str = "utf8_scalar";
pub const VECTOR: &str = "utf8_ssse3";

pub struct Scratch(pub PathBuf);
impl Scratch {
    pub fn new() -> Result<Self> {
        let path = std::env::temp_dir().join(format!("ir-utf8-{}", std::process::id()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&path)?;
        Ok(Self(path))
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub struct Image {
    pub base: u64,
    pub text: Vec<u8>,
    symbols: BTreeMap<String, u64>,
}

impl Image {
    pub fn build(dir: &Path, mutation: Option<&str>) -> Result<Self> {
        let file = dir.join("guest");
        let mut cc = Command::new(
            std::env::var_os("CC")
                .filter(|cc| !cc.is_empty())
                .unwrap_or_else(|| "cc".into()),
        );
        if let Some(flag) = mutation {
            cc.arg(format!("-D{flag}"));
        }
        let status = cc
            .env("TMPDIR", dir)
            .args([
                "-O2",
                "-std=c11",
                "-march=x86-64",
                "-mssse3",
                "-mno-sse4.1",
                "-mno-avx",
                "-fcf-protection=none",
                "-ffreestanding",
                "-fno-stack-protector",
                "-nostdlib",
                "-static",
                "-fno-pie",
                "-no-pie",
                "-Wl,--build-id=none,-e,utf8_ssse3",
            ])
            .arg(
                Path::new(env!("CARGO_MANIFEST_DIR"))
                    .join("examples/15_simd_utf8_equivalence/strict_utf8.c"),
            )
            .arg("-o")
            .arg(&file)
            .status()?;
        if !status.success() {
            return Err(format!("ELF build: {status}").into());
        }
        let bytes = fs::read(file)?;
        let elf = object::File::parse(&*bytes)?;
        let section = elf.section_by_name(".text").ok_or("ELF .text missing")?;
        Ok(Self {
            base: section.address(),
            text: section.data()?.to_vec(),
            symbols: elf
                .symbols()
                .filter_map(|s| Some((s.name().ok()?.to_owned(), s.address())))
                .collect(),
        })
    }

    pub fn pc(&self, name: &str) -> Result<u64> {
        self.symbols
            .get(name)
            .copied()
            .ok_or_else(|| format!("missing {name}").into())
    }
    pub fn block(&self, body: &Body, name: &str) -> Result<BlockId> {
        Ok(body.block_at(self.pc(name)?)?)
    }
    pub fn lift(&self, name: &str) -> Result<Body> {
        Ok(Body::x86_bytes(
            MachineKind::X86SysVElf64,
            self.base,
            &self.text,
            self.pc(name)?,
            1024,
        )?)
    }

    // Only linked original instruction entries count. No source parsing or
    // inventory of unreachable padding, trailing UD2 or adjacent functions.
    pub fn audit(&self, body: &Body, vector: bool) -> Result<()> {
        let machine = body
            .program()
            .machine_body()
            .ok_or("missing lossless lift")?;
        let mut counts = BTreeMap::new();
        for &block in body.program().original().reverse_postorder() {
            let SiteOrigin::Original(site) = machine.provenance.origin(Site::Term(block)) else {
                return Err("non-original block".into());
            };
            if site.original_local_site != Site::Term(BlockId(0)) {
                continue;
            }
            let address = site.window_address;
            let w = Window {
                address,
                bytes: &self.text[(address.pc - self.base) as usize..],
            };
            let (_, asm) = X86.format_instruction(w).ok_or("undecodable instruction")?;
            let (_, class) = feature::classify(w)?;
            assert!(
                class == InstructionClass::BaselineSafe
                    || (vector && class == InstructionClass::Guarded(FeatureReq::Ssse3)),
                "{asm}: {class:?}"
            );
            assert!(
                !asm.contains("ymm") && !asm.contains("zmm") && (vector || !asm.contains("xmm"))
            );
            let mnemonic = asm.split_whitespace().next().ok_or("missing opcode")?;
            *counts.entry(mnemonic.to_owned()).or_insert(0usize) += 1;
        }
        if vector {
            assert_eq!(counts["pshufb"], 3);
            for name in [
                "psrlw", "psubusb", "palignr", "pcmpeqb", "pcmpgtb", "pmovmskb", "pandn",
            ] {
                assert!(counts.contains_key(name), "missing {name}");
            }
        }
        println!(
            "{}: {} linked x86-64 instructions, {}",
            if vector { VECTOR } else { SCALAR },
            counts.values().sum::<usize>(),
            if vector {
                "baseline + legacy XMM SSSE3"
            } else {
                "scalar baseline"
            }
        );
        Ok(())
    }
}

// One reverse-postorder pass: SSA definitions precede uses, and we reject
// tainted terminator operands (including edge arguments). The only allowed
// tainted effect is writing AF, which no instruction reads.
pub fn dead_af(body: &Body) -> usize {
    let mut dirty = BTreeSet::new();
    let mut sites = 0;
    for &id in body.program().original().reverse_postorder() {
        let block = &body.function().blocks[id.0 as usize];
        for inst in &block.insts {
            assert!(!matches!(inst.op, Op::ReadReg(x86::AF, _)));
            if let Op::ReadInput(source, width) = inst.op {
                assert_eq!((source, width), (UNDEFINED_FLAGS, Width::B16));
                sites += 1;
            } else if !inst
                .args
                .iter()
                .any(|a| matches!(a, Operand::Value(v) if dirty.contains(v)))
            {
                continue;
            } else if !inst.op.is_total_pure() {
                assert_eq!(inst.op, Op::WriteReg(x86::AF, Width::B1));
            }
            dirty.extend(inst.results.iter().map(|b| b.id));
        }
        block
            .term
            .visit_operands(|a| assert!(!matches!(a, Operand::Value(v) if dirty.contains(v))));
    }
    sites
}

fn ram(bytes: &[u8], base: u64) -> Ram {
    let mut ram = Ram {
        bytes: vec![0; base as usize],
        ..Ram::default()
    };
    ram.bytes[SP as usize..SP as usize + 8].copy_from_slice(&RETURN.to_le_bytes());
    ram.bytes.extend_from_slice(bytes);
    ram.regs
        .extend(x86::BANK.physical().map(|(r, w)| (r, Bits::from_u64(w, 0))));
    for (r, v) in [
        (x86::RSP, SP),
        (X86Reg::RDI.id(), base),
        (X86Reg::RSI.id(), bytes.len() as u64),
    ] {
        ram.regs.insert(r, Bits::from_u64(Width::B64, v));
    }
    ram
}

pub fn execute(code: &Executable<'_>, bytes: &[u8], base: u64) -> Result<bool> {
    let mut ram = ram(bytes, base);
    let exit = code.start(&[])?.run(&mut ram, 1_000_000)?;
    assert_eq!(
        exit,
        Exit::IndirectJump(Address {
            context: x86::LONG,
            pc: RETURN
        })
    );
    assert_eq!(ram.regs[&x86::RSP].low_u64(), SP + 8);
    let result = ram.regs[&X86Reg::RAX.id()].low_u64();
    assert!(result <= 1);
    Ok(result != 0)
}

// Capture only at actual recurrent instruction entries, before executing the
// header. Two consecutive samples from this run give a real ICE edge.
pub fn trajectory(code: &Executable<'_>, cut: BlockId, bytes: &[u8]) -> Result<Vec<Ram>> {
    let mut ram = ram(bytes, DATA);
    let mut run = code.start(&[])?;
    let mut samples = Vec::new();
    for _ in 0..200_000 {
        if run.site() == Some(Site::Inst(cut, 0)) {
            samples.push(Ram {
                regs: ram.regs.clone(),
                ..Ram::default()
            });
        }
        if let Step::Exit(_) = run.step(&mut ram)? {
            return Ok(samples);
        }
    }
    Err("entry replay fuel exhausted".into())
}
