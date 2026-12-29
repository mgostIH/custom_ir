use super::Result;
use ir_sdk::verify::script::{BlockId, Body, MachineKind};
use object::{Object, ObjectSection, ObjectSymbol};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{self, Command},
};

struct WorkDir(PathBuf);
impl Drop for WorkDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub(super) fn compile() -> Result<Vec<u8>> {
    let cc = env::var_os("CC").unwrap_or_else(|| "cc".into());
    let path = env::current_exe()?.with_file_name(format!("ir-sdk-move-{}", process::id()));
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder.create(&path)?;
    let dir = WorkDir(path);
    let elf = dir.0.join("move.elf");
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/14_overlapping_memmove/move.S");
    let status = Command::new(&cc)
        .args(["-nostdlib", "-static", "-Wl,--build-id=none,-e,copy_bytes"])
        .arg(src)
        .arg("-o")
        .arg(&elf)
        .status()?;
    if !status.success() {
        return Err(format!("{cc:?} failed with {status} (requires x86-64 ELF assembler)").into());
    }
    Ok(fs::read(elf)?)
}

pub(super) struct Fixture<'a> {
    obj: &'a object::File<'a>,
    pub name: &'static str,
    pub body: Body,
}

impl<'a> Fixture<'a> {
    pub fn lift(obj: &'a object::File<'a>, name: &'static str) -> Result<Self> {
        let text = obj.section_by_name(".text").ok_or("missing .text")?;
        let entry = obj
            .symbol_by_name(name)
            .ok_or_else(|| format!("missing {name}"))?;
        if entry.section_index() != Some(text.index()) {
            return Err(format!("{name} outside .text").into());
        }
        let body = Body::x86_bytes(
            MachineKind::X86SysVElf64,
            text.address(),
            text.data()?,
            entry.address(),
            128,
        )?;
        Ok(Self { obj, name, body })
    }

    pub fn head(&self, direction: &str, phase: &str) -> Result<BlockId> {
        let name = format!("{}_{direction}_{phase}", self.name);
        let pc = self
            .obj
            .symbol_by_name(&name)
            .ok_or_else(|| format!("missing {name}"))?
            .address();
        Ok(self.body.block_at(pc)?)
    }
}
