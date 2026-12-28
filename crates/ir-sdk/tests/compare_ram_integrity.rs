#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
use ir_sdk::{
    ByteLen, Elf64, GuestSpan, LeanModuleFormat, Program, StackLayout, X86Reg,
    compare::CompareVerdict,
    lean::{LeanExportOptions, export_lean_pair},
};
use object::{Object, ObjectSymbol};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};
type Test = Result<(), Box<dyn std::error::Error>>;
fn span(start: u64, len: usize) -> GuestSpan {
    GuestSpan::new(start, ByteLen(len))
}
fn replay(out: CompareVerdict) {
    let CompareVerdict::Divergent(d) = out else {
        panic!("expected a concrete difference: {out:?}")
    };
    assert_eq!(d.scope(), "original_body_replay");
    assert_ne!(
        d.binary_output_values().expect("left replay"),
        d.spec_output_values().expect("right replay")
    );
}
static NEXT: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "r76-{tag}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&p).expect("create tempdir");
        Self(p)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_elf(dir: &Path, name: &str, asm_src: &str) -> PathBuf {
    let asm = dir.join(format!("{name}.s"));
    let obj = dir.join(format!("{name}.o"));
    let elf = dir.join(format!("{name}.elf"));
    fs::write(&asm, asm_src).expect("write asm");
    let st = Command::new("cc")
        .args([
            "-c",
            "-x",
            "assembler",
            asm.to_str().expect("fixture"),
            "-o",
            obj.to_str().expect("fixture"),
        ])
        .status()
        .expect("cc assemble");
    assert!(st.success(), "assemble {name} failed");
    let st = Command::new("cc")
        .args([
            "-nostdlib",
            "-no-pie",
            "-Wl,-e,main_entry",
            obj.to_str().expect("fixture"),
            "-o",
            elf.to_str().expect("fixture"),
        ])
        .status()
        .expect("cc link");
    assert!(st.success(), "link {name} failed");
    elf
}

fn elf_symbol(image: &Path, name: &str) -> u64 {
    let bytes = fs::read(image).expect("read elf");
    object::File::parse(&*bytes)
        .expect("parse elf")
        .symbols()
        .find(|s| s.name() == Ok(name))
        .unwrap_or_else(|| panic!("missing symbol {name}"))
        .address()
}

fn compile_c(dir: &Path, name: &str, src: &str, extra_flags: &[&str]) -> PathBuf {
    let c_path = dir.join(format!("{name}.c"));
    let bin_path = dir.join(format!("{name}.elf"));
    fs::write(&c_path, src).expect("write c source");
    let mut cmd = Command::new("gcc");
    cmd.args(["-O1", "-no-pie"])
        .args(extra_flags)
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path);
    assert!(cmd.status().expect("gcc").success());
    bin_path
}
#[test]
fn standalone_compare_ram_and_export_lean() -> Test {
    let dir = TempDir::new("ram_lean");
    let src = r#"
.text
.globl main_entry
main_entry:
    ret
.globl xor_add_scalar
.type xor_add_scalar, @function
xor_add_scalar:
    xor %ecx, %ecx
.Lloop:
    movl (%rsi, %rcx, 4), %eax
    xorl %edx, %eax
    addl %edx, %eax
    movl %eax, (%rdi, %rcx, 4)
    inc %rcx
    cmp $8, %rcx
    jne .Lloop
    ret
.size xor_add_scalar, .-xor_add_scalar

.globl xor_add_avx2
.type xor_add_avx2, @function
xor_add_avx2:
    vmovd %edx, %xmm0
    vpbroadcastd %xmm0, %ymm0
    vmovdqu (%rsi), %ymm1
    vpxor %ymm0, %ymm1, %ymm1
    vpaddd %ymm0, %ymm1, %ymm1
    vmovdqu %ymm1, (%rdi)
    vzeroupper
    ret
.size xor_add_avx2, .-xor_add_avx2

.globl xor_add_buggy
.type xor_add_buggy, @function
xor_add_buggy:
    vmovd %edx, %xmm0
    vpbroadcastd %xmm0, %ymm0
    vmovdqu (%rsi), %ymm1
    vpxor %ymm0, %ymm1, %ymm1
    vmovdqu %ymm1, (%rdi)
    vzeroupper
    ret
.size xor_add_buggy, .-xor_add_buggy
"#;
    let elf = compile_elf(dir.path(), "ram", src);
    let p = Program::<Elf64>::open_elf(elf)?;
    let scalar = p.function_by_name("xor_add_scalar")?;
    let avx = p.function_by_name("xor_add_avx2")?;
    let compare = |rhs| {
        scalar
            .compare_pinned(rhs)
            .init_reg(X86Reg::RDI, 0x100000)
            .init_reg(X86Reg::RSI, 0x200000)
            .ram(span(0x100000, 32))
            .ram(span(0x200000, 32))
            .observe_mapped_ram()
            .run()
    };
    assert!(matches!(
        compare(avx)?.verdict(),
        CompareVerdict::Conditional(_)
    ));
    replay(compare(p.function_by_name("xor_add_buggy")?)?.into_verdict());
    let pair = export_lean_pair(
        scalar,
        "scalarFn",
        avx,
        "avx2Fn",
        LeanExportOptions {
            format: LeanModuleFormat::WithSemantics,
            ..Default::default()
        },
    )?;
    let cli_lean = pair.source();
    assert!(
        cli_lean.contains("def scalarFn : Function") && cli_lean.contains("def avx2Fn : Function")
    );
    assert!(cli_lean.contains("def runFunction"));
    assert!(export_lean_pair(scalar, "dup", avx, "dup", Default::default()).is_err());
    Ok(())
}
#[test]
fn standalone_compare_ram_errata_and_export_lean_safety() -> Test {
    let dir = TempDir::new("ram_errata");
    let src = r#"
.text
.globl main_entry
main_entry:
    ret
.globl one_byte_ok
.type one_byte_ok, @function
one_byte_ok:
    movl (%rsi), %eax
    movl %eax, (%rdi)
    xor %eax, %eax
    ret
.size one_byte_ok, .-one_byte_ok

.globl one_byte_bad
.type one_byte_bad, @function
one_byte_bad:
    movl (%rsi), %eax
    xorl $0x01000000, %eax
    movl %eax, (%rdi)
    xor %eax, %eax
    ret
.size one_byte_bad, .-one_byte_bad

.globl copy_fwd_scalar
.type copy_fwd_scalar, @function
copy_fwd_scalar:
    xor %ecx, %ecx
.Lcf:
    movzbl (%rsi, %rcx, 1), %eax
    movb %al, (%rdi, %rcx, 1)
    inc %rcx
    cmp $8, %rcx
    jne .Lcf
    xor %eax, %eax
    ret
.size copy_fwd_scalar, .-copy_fwd_scalar

.globl copy_qword
.type copy_qword, @function
copy_qword:
    movq (%rsi), %rax
    movq %rax, (%rdi)
    xor %eax, %eax
    ret
.size copy_qword, .-copy_qword
"#;
    let elf = compile_elf(dir.path(), "errata", src);
    let p = Program::<Elf64>::open_elf(elf)?;
    let a = p.function_by_name("one_byte_ok")?;
    let b = p.function_by_name("one_byte_bad")?;
    let compare = || a.compare_pinned(a);
    replay(
        a.compare_pinned(b)
            .init_reg(X86Reg::RDI, 0x100000)
            .init_reg(X86Reg::RSI, 0x200000)
            .ram(span(0x100000, 4))
            .ram(span(0x200000, 4))
            .observe_mapped_ram()
            .run()?
            .into_verdict(),
    );
    replay(
        p.function_by_name("copy_fwd_scalar")?
            .compare_pinned(p.function_by_name("copy_qword")?)
            .init_reg(X86Reg::RSI, 0x100000)
            .init_reg(X86Reg::RDI, 0x100004)
            .ram(span(0x100000, 12))
            .observe_mapped_ram()
            .run()?
            .into_verdict(),
    );
    for q in [
        compare().ram(span(0x100000, 0)),
        compare().init_reg(X86Reg::RDI, 1).init_reg(X86Reg::RDI, 2),
        compare().ram(span(0x100000, 16)).ram(span(0x100008, 16)),
        compare()
            .init_reg(X86Reg::RDI, 0x100000)
            .observe_mapped_ram(),
        compare().ram(span(a.address().pc, 16)),
        compare()
            .ram(span(0x100000, 4))
            .assume_default_mxcsr()
            .init_reg(X86Reg::MXCSR, 0),
        compare().ram(span(0x100000, 4)).assume_default_mxcsr(),
    ] {
        assert!(q.prepare().is_err());
    }
    Ok(())
}
#[test]
fn qa_fixes_compare_ram_unsimplified_read_regs() -> Test {
    let dir = TempDir::new("qa_fixes");
    let src = r#"
.text
.globl vpxor_zero
.type vpxor_zero, @function
vpxor_zero:
    vpxor %ymm1, %ymm1, %ymm1
    vmovdqu %ymm1, (%rdi)
    vzeroupper
    ret
.size vpxor_zero, .-vpxor_zero

.globl scalar_zero
.type scalar_zero, @function
scalar_zero:
    xor %eax, %eax
    mov %rax, (%rdi)
    mov %rax, 8(%rdi)
    mov %rax, 16(%rdi)
    mov %rax, 24(%rdi)
    ret
.size scalar_zero, .-scalar_zero

.globl vpcmpeqd_ones
.type vpcmpeqd_ones, @function
vpcmpeqd_ones:
    vpcmpeqd %ymm1, %ymm1, %ymm1
    vmovdqu %ymm1, (%rdi)
    vzeroupper
    ret
.size vpcmpeqd_ones, .-vpcmpeqd_ones

.globl scalar_ones
.type scalar_ones, @function
scalar_ones:
    mov $-1, %rax
    mov %rax, (%rdi)
    mov %rax, 8(%rdi)
    mov %rax, 16(%rdi)
    mov %rax, 24(%rdi)
    ret
.size scalar_ones, .-scalar_ones

.globl store_ymm0
.type store_ymm0, @function
store_ymm0:
    vmovdqu %ymm0, (%rdi)
    ret
.size store_ymm0, .-store_ymm0

.globl xor_r10_zero
.type xor_r10_zero, @function
xor_r10_zero:
    xor %r10d, %r10d
    mov %r10, (%rdi)
    mov %r10, 8(%rdi)
    mov %r10, 16(%rdi)
    mov %r10, 24(%rdi)
    ret
.size xor_r10_zero, .-xor_r10_zero
"#;
    let elf = compile_elf(dir.path(), "simd_idioms", src);
    let p = Program::<Elf64>::open_elf(elf)?;
    let compare = |left, right| {
        p.function_by_name(left)?
            .compare_pinned(p.function_by_name(right)?)
            .init_reg(X86Reg::RDI, 0x500000)
            .init_reg(X86Reg::MXCSR, 0x1f80)
            .ram(span(0x500000, 32))
            .observe_mapped_ram()
            .assume_default_mxcsr()
            .run()
    };
    for (left, right) in [
        ("vpxor_zero", "scalar_zero"),
        ("vpcmpeqd_ones", "scalar_ones"),
        ("xor_r10_zero", "scalar_zero"),
    ] {
        assert_eq!(compare(left, right)?.verdict().exit_code(), 0);
    }
    replay(compare("store_ymm0", "vpxor_zero")?.into_verdict());
    Ok(())
}
#[test]
fn compare_axioms_private_stack_and_ram_bounded_matrix() -> Test {
    let dir = TempDir::new("cmp-stack");
    let elf = compile_c(
        dir.path(),
        "cmp",
        r#"
__attribute__((noinline)) int helper(int x) { return x ^ 0x55; }
__attribute__((noinline)) int caller(int x) { return helper(x) + 1; }
int main(void) { return caller(1); }
"#,
        &[],
    );
    let helper_pc = elf_symbol(&elf, "helper");
    let axioms = dir.path().join("axioms.json");
    fs::write(
        &axioms,
        format!(
            r#"{{
                "axioms": [{{
                    "kind": "pure",
                    "label": "helper_pure",
                    "domain": 1,
                    "id": 1,
                    "args": [64],
                    "results": [64]
                }}],
                "sites": [{{
                    "target": {{"addr": "0x{helper_pc:x}", "context": 0}},
                    "axiom": "helper_pure",
                    "arg_regs": [7],
                    "result_regs": [0]
                }}]
            }}"#
        ),
    )?;
    let bytes = fs::read(&elf)?;
    let p = Program::<Elf64>::from_elf_bytes(bytes.clone())?;
    let f = p.function_by_name("caller")?;
    let ir_image::ImageBytes::Elf(image) = p.image().bytes() else {
        panic!("ELF")
    };
    let lift =
        |entry| ir_workbench::claim::receipts::x86_program(image, &bytes, entry, ir_sdk::MxcsrPolicy::Checked, 4096);
    let program = lift(f.address())?;
    let (axioms, _) = ir_sdk::verify::proof::load_site_axioms(&axioms, &program, image, lift)?;
    let compare = || {
        f.compare_pinned(f)
            .left_axioms(axioms.clone())
            .right_axioms(axioms.clone())
    };
    for (frame, alignment) in [(16, 16), (17, 16), (32, 32), (65520, 16)] {
        let out = compare()
            .private_stack(X86Reg::RSP, StackLayout::new(frame, alignment, 8))
            .run()?;
        assert!(matches!(out.verdict(), CompareVerdict::Conditional(_)));
    }
    for (frame, alignment) in [
        (0, 16),
        (15, 16),
        (65536, 16),
        (65537, 16),
        (u64::MAX, 16),
        (u64::MAX - 7, 16),
        (32, 64),
        (256, 1 << 60),
    ] {
        assert!(
            compare()
                .private_stack(X86Reg::RSP, StackLayout::new(frame, alignment, 8))
                .prepare()
                .is_err(),
            "{frame} {alignment}"
        );
    }
    assert!(
        compare()
            .ram(span(0x60000000, 40000))
            .ram(span(0x60020000, 40000))
            .prepare()
            .is_err()
    );
    Ok(())
}
