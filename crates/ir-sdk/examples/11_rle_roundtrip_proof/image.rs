use super::Result;
use ir_sdk::verify::script::{Body, MachineKind};
use object::{Object, ObjectSection, ObjectSymbol};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{self, Command},
};

// GCC's ordinary xor-zero and test instructions leave AF undefined; the
// lossless lifter must model that with ReadInput. Keep the two loop headers
// and the two real call sites, without introducing those instructions.
const FLAGS: &[&str] = &[
    "-std=c11",
    "-O2",
    "-ffreestanding",
    "-fno-builtin",
    "-fno-stack-protector",
    "-fno-asynchronous-unwind-tables",
    "-fno-pie",
    "-no-pie",
    "-mno-red-zone",
    "-fno-inline",
    "-fno-optimize-sibling-calls",
    "-fno-ipa-stack-alignment",
    "-fno-peephole2",
    "-fno-tree-ch",
    "-fno-tree-vectorize",
    "-fno-tree-loop-distribute-patterns",
    "-fno-tree-loop-optimize",
    "-fno-reorder-blocks",
    "-fno-reorder-blocks-and-partition",
    "-fno-crossjumping",
    "-nostdlib",
    "-static",
    "-Wl,--build-id=none,-e,rle_roundtrip",
];

struct WorkDir(PathBuf);
impl Drop for WorkDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub struct Image(Vec<u8>);

impl Image {
    pub fn compile(mutation: Option<&str>) -> Result<Self> {
        let cc = env::var_os("CC").unwrap_or_else(|| "cc".into());
        let path = env::current_exe()?.with_file_name(format!("ir-sdk-rle-{}", process::id()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        builder.create(&path)?;
        let dir = WorkDir(path);
        let elf = dir.0.join("codec.elf");
        let source =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("examples/11_rle_roundtrip_proof/codec.c");
        let mut cmd = Command::new(&cc);
        cmd.args(FLAGS);
        if let Some(name) = mutation {
            cmd.arg(format!("-D{name}"));
        } else {
            let version = Command::new(&cc)
                .arg("--version")
                .output()
                .map_err(|e| format!("x86-64 ELF GCC {cc:?} (set CC): {e}"))?;
            println!(
                "compiler: {} (-O2)",
                String::from_utf8_lossy(&version.stdout)
                    .lines()
                    .next()
                    .ok_or("no compiler version")?
            );
        }
        let status = cmd.arg(source).arg("-o").arg(&elf).status()?;
        if !status.success() {
            return Err(format!("{cc:?} failed with {status} (requires x86-64 ELF GCC)").into());
        }
        Ok(Self(fs::read(elf)?))
    }

    pub fn text(&self) -> Result<&[u8]> {
        Ok(object::File::parse(&self.0[..])?
            .section_by_name(".text")
            .ok_or("missing .text")?
            .data()?)
    }

    pub fn body(&self, name: &str) -> Result<Body> {
        let obj = object::File::parse(&self.0[..])?;
        let text = obj.section_by_name(".text").ok_or("missing .text")?;
        let symbol = obj
            .symbol_by_name(name)
            .ok_or_else(|| format!("missing {name}"))?;
        if symbol.section_index() != Some(text.index()) {
            return Err(format!("{name} outside .text").into());
        }
        Ok(Body::x86_bytes(
            MachineKind::X86SysVElf64,
            text.address(),
            text.data()?,
            symbol.address(),
            256,
        )?)
    }
}
