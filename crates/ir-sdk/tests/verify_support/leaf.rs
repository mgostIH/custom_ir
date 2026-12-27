use ir_core::ast::Width;
use ir_sat::spec::{BinaryExit, Bus, Contract as SpecContract, Output, WordInit};
use ir_sdk::{Register, X86Reg};
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

pub const TEXT_BASE: u64 = 0x401000;
const RO_BASE: u64 = 0x402000;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub struct PrivateTempDir(PathBuf);

impl PrivateTempDir {
    pub fn new(tag: &str) -> Self {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!(
                "custom_ir_sdk_verify_{tag}_{}_{id}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            if builder.create(&path).is_ok() {
                return Self(path);
            }
        }
        panic!("failed to allocate unique private temp dir");
    }

    pub fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

fn u64_at(buf: &mut [u8], at: usize, value: u64) {
    buf[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

pub fn build_elf(functions: &[(u64, &str, &[u8])]) -> Vec<u8> {
    let text_file = 0x1000usize;
    let text_size = 0x400usize;
    let ro_file = 0x2000usize;
    let ro_size = 0x200usize;
    let shoff = ro_file + ro_size + 0x100;
    let symtab_off = shoff + 6 * 64 + 0x40;
    let strtab_off = symtab_off + 0x400;
    let shstrtab_off = strtab_off + 0x400;
    let total_len = shstrtab_off + 0x100;
    let mut image = vec![0u8; total_len];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEXT_BASE);
    u64_at(&mut image, 32, 64);
    u64_at(&mut image, 40, shoff as u64);
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 2, 0, 64, 0, 6, 0, 5, 0]);

    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEXT_BASE);
    u64_at(&mut image, 88, TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);

    let p2 = 64 + 56;
    u32_at(&mut image, p2, 1);
    u32_at(&mut image, p2 + 4, 4);
    u64_at(&mut image, p2 + 8, ro_file as u64);
    u64_at(&mut image, p2 + 16, RO_BASE);
    u64_at(&mut image, p2 + 24, RO_BASE);
    u64_at(&mut image, p2 + 32, ro_size as u64);
    u64_at(&mut image, p2 + 40, ro_size as u64);
    u64_at(&mut image, p2 + 48, 0x1000);

    let mut strings = vec![0u8];
    let mut symbols = vec![0u8; 24];
    for &(pc, name, bytes) in functions {
        let off = text_file + usize::try_from(pc - TEXT_BASE).expect("code offset");
        image[off..off + bytes.len()].copy_from_slice(bytes);
        symbols.extend_from_slice(&(strings.len() as u32).to_le_bytes());
        symbols.extend_from_slice(&[0x12, 0, 1, 0]);
        symbols.extend_from_slice(&pc.to_le_bytes());
        symbols.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    image[symtab_off..symtab_off + symbols.len()].copy_from_slice(&symbols);
    image[strtab_off..strtab_off + strings.len()].copy_from_slice(&strings);
    let shstrtab = b"\0.text\0.rodata\0.symtab\0.strtab\0.shstrtab\0";
    image[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);

    let s1 = shoff + 64;
    u32_at(&mut image, s1, 1);
    u32_at(&mut image, s1 + 4, 1);
    u64_at(&mut image, s1 + 8, 6);
    u64_at(&mut image, s1 + 16, TEXT_BASE);
    u64_at(&mut image, s1 + 24, text_file as u64);
    u64_at(&mut image, s1 + 32, text_size as u64);
    u64_at(&mut image, s1 + 48, 16);

    let s2 = shoff + 2 * 64;
    u32_at(&mut image, s2, 7);
    u32_at(&mut image, s2 + 4, 1);
    u64_at(&mut image, s2 + 8, 2);
    u64_at(&mut image, s2 + 16, RO_BASE);
    u64_at(&mut image, s2 + 24, ro_file as u64);
    u64_at(&mut image, s2 + 32, ro_size as u64);
    u64_at(&mut image, s2 + 48, 8);

    let s3 = shoff + 3 * 64;
    u32_at(&mut image, s3, 15);
    u32_at(&mut image, s3 + 4, 2);
    u64_at(&mut image, s3 + 24, symtab_off as u64);
    u64_at(&mut image, s3 + 32, symbols.len() as u64);
    u32_at(&mut image, s3 + 40, 4);
    u32_at(&mut image, s3 + 44, 1);
    u64_at(&mut image, s3 + 48, 8);
    u64_at(&mut image, s3 + 56, 24);

    let s4 = shoff + 4 * 64;
    u32_at(&mut image, s4, 23);
    u32_at(&mut image, s4 + 4, 3);
    u64_at(&mut image, s4 + 24, strtab_off as u64);
    u64_at(&mut image, s4 + 32, strings.len() as u64);
    u64_at(&mut image, s4 + 48, 1);

    let s5 = shoff + 5 * 64;
    u32_at(&mut image, s5, 31);
    u32_at(&mut image, s5 + 4, 3);
    u64_at(&mut image, s5 + 24, shstrtab_off as u64);
    u64_at(&mut image, s5 + 32, shstrtab.len() as u64);
    u64_at(&mut image, s5 + 48, 1);
    image
}

pub fn leaf_interface() -> (ir_core::ast::Function, SpecContract) {
    let spec = ir_core::text::parse(
        "fn @leaf_add(%edi: bv64) -> bv64 {
           entry:
             %lo: bv32 = trunc[bv32] %edi
             %sum: bv32 = add %lo, 7:bv32
             %out: bv64 = zext[bv64] %sum
             ret %out
         }",
    )
    .expect("parse spec");
    let contract = SpecContract {
        registers: [(X86Reg::RDI.id(), WordInit::Full(Width::B64))]
            .into_iter()
            .collect(),
        spec_args: vec![ir_sat::spec::Source::Register(X86Reg::RDI.id())],
        outputs: vec![(Output::Register(X86Reg::RAX.id()), Output::Return(0))],
        binary_exit: BinaryExit::MachineReturn,
        binary_bus: Bus::Flat,
        spec_bus: Bus::Flat,
        ..SpecContract::default()
    };
    (spec, contract)
}
