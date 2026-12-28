use super::Result;
use ir_eval::{Executable, Exit, memory::Ram};
use ir_sdk::{Elf64, Program, verify::script::*};
use object::{Object, ObjectSymbol};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};
#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt;

struct WorkDir(PathBuf);
impl Drop for WorkDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) struct Image {
    program: Program<Elf64>,
    symbols: BTreeMap<String, u64>,
}

impl Image {
    pub fn build(mutation: Option<&str>) -> Result<Self> {
        let dir = std::env::current_exe()?.with_file_name(format!("crc32c-{}", std::process::id()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        builder.create(&dir)?;
        let dir = WorkDir(dir);
        let bin = dir.0.join("crc32c");
        let source = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("examples/12_industrial_crc32_proof/crc32c.S");
        let cc = std::env::var_os("CC").unwrap_or_else(|| "cc".into());
        let mut command = Command::new(cc);
        if let Some(name) = mutation {
            command.arg(format!("-D{name}"));
        }
        let status = command
            .env("TMPDIR", &dir.0)
            .args([
                "-nostdlib",
                "-static",
                "-no-pie",
                "-mpclmul",
                "-msse4.2",
                "-Wl,--build-id=none,-e,crc32c_fold",
            ])
            .arg(source)
            .arg("-o")
            .arg(&bin)
            .status()?;
        if !status.success() {
            return Err(format!("x86-64 ELF assembly failed: {status}").into());
        }
        let bytes = fs::read(bin)?;
        let symbols = object::File::parse(&*bytes)?
            .symbols()
            .filter_map(|symbol| Some((symbol.name().ok()?.to_owned(), symbol.address())))
            .collect();
        Ok(Self {
            program: Program::from_elf_bytes(bytes)?,
            symbols,
        })
    }

    pub fn lift(&self, name: &str) -> Result<Body> {
        Ok(Body::lift(
            self.program.function_by_name(name)?,
            MxcsrPolicy::Checked,
        )?)
    }

    // All annotation labels designate single-block instructions. Resolve the
    // actual PCs through lossless provenance, never through guessed CFG IDs.
    pub fn block(&self, body: &Body, name: &str) -> Result<BlockId> {
        let pc = *self
            .symbols
            .get(name)
            .ok_or_else(|| format!("missing {name}"))?;
        let machine = body
            .program()
            .machine_body()
            .ok_or("not machine evidence")?;
        let mut blocks = machine.provenance.iter().filter_map(|(&site, bundle)| {
            if let Site::Term(block) = site
                && bundle.first()?.address.pc == pc
            {
                Some(block)
            } else {
                None
            }
        });
        let block = blocks.next().ok_or_else(|| format!("no block at {name}"))?;
        if blocks.next().is_some() {
            return Err(format!("ambiguous instruction at {name}").into());
        }
        Ok(block)
    }
}

// Concrete cross-checks only. Run the exact admitted function in the reference
// interpreter, never a native instruction on a host without the required ISA.
pub(super) fn execute(body: &Body, args: [u64; 4], bytes: &[u8]) -> Result<u32> {
    const SP: u64 = 8;
    const RETURN: u64 = 0x401000;
    let mut ram = Ram {
        bytes: vec![0; DATA as usize],
        ..Ram::default()
    };
    ram.bytes[8..16].copy_from_slice(&RETURN.to_le_bytes());
    ram.bytes.extend_from_slice(bytes);
    for (reg, value) in [
        (X86Reg::RSP, SP),
        (X86Reg::RDI, args[0]),
        (X86Reg::RSI, args[1]),
        (X86Reg::RDX, args[2]),
        (X86Reg::RCX, args[3]),
    ] {
        ram.regs
            .insert(reg.id(), ast::Bits::from_u64(ast::Width::B64, value));
    }
    let code = Executable::new(body.function())?;
    let exit = code.start(&[])?.run(&mut ram, 1_000_000)?;
    assert_eq!(
        exit,
        Exit::IndirectJump(Address {
            context: body.program().entry().context,
            pc: RETURN
        })
    );
    assert_eq!(ram.regs[&X86Reg::RSP.id()].low_u64(), SP + 8);
    Ok(ram.regs[&X86Reg::RAX.id()].low_u64().try_into()?)
}

// Deliberately unaligned, with the input ending at the last mapped RAM byte.
pub(super) const DATA: u64 = 19;
