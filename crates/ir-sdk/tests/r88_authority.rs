//! Round 88 Phase 88A SDK authority, receipt policy, pinned comparison,
//! image-backed IR admission, batch call-site verification, and index option
//! compatibility regression tests.

use std::{
    collections::BTreeMap,
    fs,
    path::PathBuf,
    sync::{
        Arc,
        atomic::{AtomicU64, Ordering},
    },
};

use arch_common::registers::x86::LONG;
use ir_analysis::Pc;
use ir_core::{
    ast::{Bits, RegId, Width},
    provenance::Address,
};
use ir_image::AdmissionPolicy;
use ir_sat::{
    receipt::{self, ExactMethod, Request},
    spec::{BinaryExit, Bus, Contract as SpecContract, Output, SiteAxiomPlan, WordInit},
};
use ir_sdk::{
    compare::CompareVerdict,
    eval::{
        BatchCallSite, BatchOptions, BatchSiteOutcome, EvalStop, EvidenceProvenance,
        GuestEvalSpec, eval_image_ir, evaluate_call_sites,
    },
    index::{IndexBuildOptions, build_index},
    options::{ByteLen, GuestSpan, MxcsrPolicy, StackLayout},
    prelude::*,
    target::{Elf64, Gba, N64, Pe64, X86Reg},
    verify::ReceiptSession,
};

const TEXT_BASE: u64 = 0x401000;
const RO_BASE: u64 = 0x402000;
const STACK_LAYOUT: StackLayout = StackLayout::new(256, 16, 8);
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct PrivateTempDir(PathBuf);

impl PrivateTempDir {
    fn new(tag: &str) -> Self {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("custom_ir_sdk_r88_{tag}_{}_{id}", std::process::id()));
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

    fn path(&self) -> &std::path::Path {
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

fn build_elf(functions: &[(u64, &str, &[u8])]) -> Vec<u8> {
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

fn build_minimal_pe64() -> Vec<u8> {
    let file_align = 0x200usize;
    let nt = 0x80usize;
    let coff = nt + 4;
    let opt = coff + 20;
    let opt_size = 0xf0usize;
    let sec_table = opt + opt_size;
    let header_len = (sec_table + 40).div_ceil(file_align) * file_align;
    let mut pe = vec![0u8; header_len + file_align];
    pe[0..2].copy_from_slice(b"MZ");
    pe[0x3c..0x40].copy_from_slice(&(nt as u32).to_le_bytes());
    pe[nt..nt + 4].copy_from_slice(b"PE\0\0");
    pe[coff..coff + 2].copy_from_slice(&0x8664u16.to_le_bytes());
    pe[coff + 2..coff + 4].copy_from_slice(&1u16.to_le_bytes());
    pe[coff + 16..coff + 18].copy_from_slice(&(opt_size as u16).to_le_bytes());
    pe[coff + 18..coff + 20].copy_from_slice(&0x0022u16.to_le_bytes());
    pe[opt..opt + 2].copy_from_slice(&0x020bu16.to_le_bytes());
    pe[opt + 16..opt + 20].copy_from_slice(&0x1000u32.to_le_bytes());
    pe[opt + 24..opt + 32].copy_from_slice(&0x1_4000_0000u64.to_le_bytes());
    pe[opt + 32..opt + 36].copy_from_slice(&0x1000u32.to_le_bytes());
    pe[opt + 36..opt + 40].copy_from_slice(&(file_align as u32).to_le_bytes());
    pe[opt + 56..opt + 60].copy_from_slice(&0x2000u32.to_le_bytes());
    pe[opt + 60..opt + 64].copy_from_slice(&(header_len as u32).to_le_bytes());
    pe[opt + 68..opt + 70].copy_from_slice(&3u16.to_le_bytes());
    pe[opt + 108..opt + 112].copy_from_slice(&16u32.to_le_bytes());
    pe[sec_table..sec_table + 8].copy_from_slice(b".text\0\0\0");
    pe[sec_table + 8..sec_table + 12].copy_from_slice(&0x100u32.to_le_bytes());
    pe[sec_table + 12..sec_table + 16].copy_from_slice(&0x1000u32.to_le_bytes());
    pe[sec_table + 16..sec_table + 20].copy_from_slice(&(file_align as u32).to_le_bytes());
    pe[sec_table + 20..sec_table + 24].copy_from_slice(&(header_len as u32).to_le_bytes());
    pe[sec_table + 36..sec_table + 40].copy_from_slice(&0x6000_0020u32.to_le_bytes());
    pe[header_len] = 0xc3;
    pe
}

fn build_minimal_n64() -> Vec<u8> {
    let mut rom = vec![0u8; 0x2000];
    rom[0..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    rom[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    // jr $ra; nop
    rom[0x1000..0x1008].copy_from_slice(&[0x03, 0xe0, 0x00, 0x08, 0x00, 0x00, 0x00, 0x00]);
    rom
}

fn publish_leaf_receipt(dir: &std::path::Path, elf_bytes: &[u8], leaf_pc: u64, mxcsr: bool) {
    let exe = ir_image::elf::Executable::load(elf_bytes, None).expect("load elf");
    let leaf_prog = ir_workbench::claim::receipts::x86_program(
        &exe,
        elf_bytes,
        Address {
            context: LONG,
            pc: leaf_pc,
        },
        mxcsr,
        ir_sdk::verify::DEFAULT_LIFT_BUDGET,
    )
    .expect("lift leaf");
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
    let mut contract = SpecContract {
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
    receipt::bind_machine(&leaf_prog, &mut contract, 64).expect("bind machine");
    let req = Request::verification(leaf_prog, spec, contract, ExactMethod::ExactSmtUnsat)
        .expect("request");
    receipt::publish_with_options(dir, &[req], false).expect("publish");
}

#[test]
fn receipt_mxcsr_policy_and_check_builder_order_independent_conflicts() {
    let elf = build_elf(&[(TEXT_BASE, "leaf_add", &[0x8d, 0x47, 0x07, 0xc3])]);
    let program = Program::<Elf64>::from_elf_bytes(elf.clone()).expect("admit elf");
    let dir = PrivateTempDir::new("mxcsr_policy");
    publish_leaf_receipt(dir.path(), &elf, TEXT_BASE, false);

    // Matching MxcsrPolicy loads cleanly.
    let checked = ReceiptSession::load_program(dir.path(), &program, MxcsrPolicy::Checked)
        .expect("matching Checked MXCSR policy");
    assert!(!checked.assumes_default_mxcsr());

    // Mismatched MxcsrPolicy is rejected when checking under default MXCSR.
    let err_mxcsr = match program
        .function(TEXT_BASE)
        .expect("func")
        .check()
        .assume_default_mxcsr()
        .with_receipts(&checked)
        .reach("bb0")
        .run()
    {
        Ok(_) => panic!("mismatched MxcsrPolicy must be rejected"),
        Err(err) => err,
    };
    assert!(
        err_mxcsr.to_string().to_lowercase().contains("mxcsr"),
        "{err_mxcsr}"
    );

    // Explicit without_ordinary_ram / without_private_stack conflict with
    // with_receipts regardless of builder call order.
    let f = program.function(TEXT_BASE).expect("func");
    assert!(
        f.check()
            .without_ordinary_ram()
            .with_receipts(&checked)
            .reach("bb0")
            .run()
            .is_err()
    );
    assert!(
        f.check()
            .with_receipts(&checked)
            .without_ordinary_ram()
            .reach("bb0")
            .run()
            .is_err()
    );
    assert!(
        f.check()
            .without_private_stack()
            .with_receipts(&checked)
            .reach("bb0")
            .run()
            .is_err()
    );
    assert!(
        f.check()
            .with_receipts(&checked)
            .without_private_stack()
            .reach("bb0")
            .run()
            .is_err()
    );
}

#[test]
fn pinned_compare_ram_only_vs_rax_and_expected_contract_checks() {
    // left: mov dword ptr [rdi], 0x42; mov eax, 1; ret
    let left_bytes: &[u8] = &[0xc7, 0x07, 0x42, 0x00, 0x00, 0x00, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
    // right: mov dword ptr [rdi], 0x42; mov eax, 2; ret
    let right_bytes: &[u8] = &[0xc7, 0x07, 0x42, 0x00, 0x00, 0x00, 0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3];
    let elf = build_elf(&[
        (TEXT_BASE, "left_fn", left_bytes),
        (TEXT_BASE + 0x20, "right_fn", right_bytes),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf).expect("admit elf");
    let left = program.function(TEXT_BASE).expect("left");
    let right = program.function(TEXT_BASE + 0x20).expect("right");
    let span = GuestSpan::new(0x500000, ByteLen::new(8));

    // Empty SiteAxiomPlan rejected before admission on left, right, and both.
    let empty = Arc::new(SiteAxiomPlan::default());
    assert!(left.compare_pinned(right).left_axioms(empty.clone()).prepare().is_err());
    assert!(left.compare_pinned(right).right_axioms(empty.clone()).prepare().is_err());
    assert!(
        left.compare_pinned(right)
            .left_axioms(empty.clone())
            .right_axioms(empty)
            .prepare()
            .is_err()
    );

    // Invalid nonempty SiteAxiomPlan (bad call site / missing resume) must fail during prepare().
    let mut forged = SiteAxiomPlan::default();
    let ax = ir_sat::receipt::Axiom::Pure(ir_sat::receipt::PureSymbol {
        id: ir_sat::receipt::SymbolId::new(1, 2),
        arguments: Box::new([]),
        results: Box::new([Width::B64]),
    });
    let premise = ir_sat::receipt::PremiseId::declaration(&ax);
    forged.premises.insert(premise, ax);
    forged.sites.insert(
        (None, ir_core::ast::BlockId(0)),
        ir_sat::spec::SiteAxiom::Pure {
            premise,
            site: Address {
                context: LONG,
                pc: TEXT_BASE + 0x99,
            },
            arg_regs: Box::new([]),
            result_regs: Box::new([X86Reg::RAX.id()]),
            preserved: Box::new([]),
            stack_pointer: Some(X86Reg::RSP.id()),
            stack_adjust: 8,
        },
    );
    let forged_err = match left
        .compare_pinned(right)
        .private_stack(X86Reg::RSP, STACK_LAYOUT)
        .left_axioms(Arc::new(forged))
        .prepare()
    {
        Ok(_) => panic!("invalid nonempty SiteAxiomPlan must fail during prepare()"),
        Err(err) => err,
    };
    assert!(
        forged_err.to_string().contains("failed authentication"),
        "{forged_err}"
    );

    // RAM-only equivalence does NOT implicitly observe rax, so it succeeds.
    let ram_only = left
        .compare_pinned(right)
        .private_stack(X86Reg::RSP, STACK_LAYOUT)
        .init_reg(X86Reg::RDI, 0x500000)
        .ram(span)
        .observe_mapped_ram()
        .prepare()
        .expect("prepare ram_only");
    let expected = ram_only.expected_contract().clone();
    assert!(!expected.registers.contains(&X86Reg::RAX.id()));
    let ram_out = ram_only.run().expect("run ram_only");
    assert!(
        matches!(ram_out.verdict(), CompareVerdict::Equivalent(_) | CompareVerdict::Conditional(_)),
        "expected RAM-only equivalence, got {:?}",
        ram_out.verdict()
    );
    ram_out
        .verdict()
        .require_under(&expected)
        .expect("exact expected contract matches");

    // Mutating observation, register, placement, MXCSR, or span must be rejected by require_under.
    let mut bad_obs = expected.clone();
    bad_obs.observe = ir_sdk::compare::Observe::Ram;
    assert_ne!(expected.observe, bad_obs.observe);
    assert!(ram_out.verdict().require_under(&bad_obs).is_err());
    let mut bad_reg = expected.clone();
    bad_reg.registers.insert(X86Reg::RAX.id());
    assert!(ram_out.verdict().require_under(&bad_reg).is_err());
    let mut bad_place = expected.clone();
    assert!(bad_place.subject_ids[0].contains(":elf:0x0:"));
    bad_place.subject_ids[0] = bad_place.subject_ids[0].replace(":elf:0x0:", ":elf:0x200000:");
    assert_ne!(bad_place.subject_ids[0], expected.subject_ids[0]);
    assert!(ram_out.verdict().require_under(&bad_place).is_err());
    let mut bad_mxcsr = expected.clone();
    bad_mxcsr.assume_default_mxcsr = true;
    assert!(ram_out.verdict().require_under(&bad_mxcsr).is_err());
    let mut bad_span = expected.clone();
    bad_span.ram_spans.insert((0x600000, 8));
    assert!(ram_out.verdict().require_under(&bad_span).is_err());

    // Adding explicit X86Reg::RAX alongside observe_mapped_ram detects divergence.
    let with_rax = left
        .compare_pinned(right)
        .private_stack(X86Reg::RSP, STACK_LAYOUT)
        .init_reg(X86Reg::RDI, 0x500000)
        .ram(span)
        .observe_mapped_ram()
        .register(X86Reg::RAX)
        .prepare()
        .expect("prepare with_rax");
    assert!(with_rax.expected_contract().registers.contains(&X86Reg::RAX.id()));
    let rax_out = with_rax.run().expect("run with_rax");
    assert!(
        matches!(rax_out.verdict(), CompareVerdict::Divergent(_)),
        "expected divergence when RAX is observed, got {:?}",
        rax_out.verdict()
    );
}

#[test]
fn eval_image_ir_validates_registers_inputs_call_sites_and_tails() {
    // 0x401000 caller: call 0x401010; ret
    let caller: &[u8] = &[0xe8, 0x0b, 0x00, 0x00, 0x00, 0xc3];
    // 0x401010 callee: mov eax, 42; ret
    let callee: &[u8] = &[0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3];
    let elf = build_elf(&[
        (TEXT_BASE, "caller", caller),
        (TEXT_BASE + 0x10, "callee", callee),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf).expect("admit elf");
    let spec = GuestEvalSpec {
        entry: Address {
            context: LONG,
            pc: TEXT_BASE,
        },
        ..GuestEvalSpec::default()
    };

    // Valid exported machine IR succeeds and marks inline_ir = true.
    let valid_ir = "fn @ok() -> () {
      entry:
        write_reg[0, bv64] 42:bv64
        ret
    }";
    let ok = eval_image_ir(program.image(), spec.clone(), valid_ir, BTreeMap::new())
        .expect("valid image IR");
    assert_eq!(ok.stop, EvalStop::Returned);
    assert!(ok.contract.inline_ir);
    assert_eq!(ok.register(X86Reg::RAX).map(Bits::low_u64), Some(42));

    // Wrong register width rejected.
    let bad_width = "fn @bad_w() -> () {
      entry:
        write_reg[0, bv16] 1:bv16
        ret
    }";
    assert!(eval_image_ir(program.image(), spec.clone(), bad_width, BTreeMap::new()).is_err());

    // Unknown register rejected.
    let unknown_reg = "fn @bad_r() -> () {
      entry:
        write_reg[999, bv64] 1:bv64
        ret
    }";
    assert!(eval_image_ir(program.image(), spec.clone(), unknown_reg, BTreeMap::new()).is_err());

    // Inconsistent read_input widths rejected.
    let bad_input_widths = "fn @bad_in() -> () {
      entry:
        %a: bv16 = read_input[0, bv16]
        %b: bv32 = read_input[0, bv32]
        ret
    }";
    assert!(eval_image_ir(program.image(), spec.clone(), bad_input_widths, BTreeMap::new()).is_err());

    // Extra/unknown input binding rejected.
    assert!(
        eval_image_ir(
            program.image(),
            spec.clone(),
            valid_ir,
            BTreeMap::from([(7, Bits::from_u64(Width::B32, 0))])
        )
        .is_err()
    );

    // Invalid entry coordinate (noncanonical PC and invalid x86 context) rejected.
    let noncanon_spec = GuestEvalSpec {
        entry: Address {
            context: LONG,
            pc: 0x0001_0000_0000_0000,
        },
        ..GuestEvalSpec::default()
    };
    let noncanon_err = eval_image_ir(program.image(), noncanon_spec, valid_ir, BTreeMap::new())
        .expect_err("noncanonical entry PC must be rejected");
    assert!(noncanon_err.to_string().contains("invalid entry coordinate"), "{noncanon_err}");
    let bad_ctx_spec = GuestEvalSpec {
        entry: Address {
            context: ir_core::ast::ContextId(9),
            pc: TEXT_BASE,
        },
        ..GuestEvalSpec::default()
    };
    let bad_ctx_err = eval_image_ir(program.image(), bad_ctx_spec, valid_ir, BTreeMap::new())
        .expect_err("invalid entry context must be rejected");
    assert!(bad_ctx_err.to_string().contains("invalid entry coordinate"), "{bad_ctx_err}");

    // Missing read_input binding when actually executed must NOT return Returned with 0.
    let executed_input = "fn @need_in() -> () {
      entry:
        %a: bv32 = read_input[0, bv32]
        %b: bv64 = zext[bv64] %a
        write_reg[0, bv64] %b
        ret
    }";
    let missing_res = eval_image_ir(program.image(), spec.clone(), executed_input, BTreeMap::new());
    match missing_res {
        Ok(res) => assert!(
            matches!(res.stop, EvalStop::UnmodeledEvent { .. }),
            "expected UnmodeledEvent for missing executed read_input, got {:?}",
            res.stop
        ),
        Err(err) => assert!(
            err.to_string().to_lowercase().contains("input"),
            "unexpected error for missing executed read_input: {err}"
        ),
    }

    // Missing // call-site metadata rejected with the exact metadata diagnostic.
    let no_call_site = "fn @no_meta() -> () {
      entry:
        call 0:bv32, 0x401010:bv64, cont
      cont:
        ret
    }";
    let no_meta_err = eval_image_ir(program.image(), spec.clone(), no_call_site, BTreeMap::new())
        .expect_err("missing call-site metadata must fail");
    assert!(
        no_meta_err.to_string().contains("missing call-site metadata"),
        "{no_meta_err}"
    );

    // Mismatched tail target against a real decoded tail jump (`jmp 0x401010`).
    let tail_elf = build_elf(&[
        (TEXT_BASE, "tail_caller", &[0xe9, 0x0b, 0x00, 0x00, 0x00]), // jmp 0x401010
        (TEXT_BASE + 0x10, "callee", callee),
    ]);
    let tail_prog = Program::<Elf64>::from_elf_bytes(tail_elf).expect("admit tail elf");
    let bad_tail = "// call-site bb0 0x401000/ctx0
    fn @bad_tail() -> () {
      entry:
        call 0:bv32, 0x401020:bv64, cont
      cont:
        ret
    }";
    let bad_tail_err = eval_image_ir(tail_prog.image(), spec, bad_tail, BTreeMap::new())
        .expect_err("mismatched tail target must fail");
    assert!(
        bad_tail_err
            .to_string()
            .contains("neither a machine call nor a matching tail jump"),
        "{bad_tail_err}"
    );
}

#[test]
fn evaluate_call_sites_verifies_call_pc_and_target_even_for_no_arg_sites() {
    // 0x401000 caller: call callee; call other; call callee; ret
    let caller: &[u8] = &[
        0xe8, 0x1b, 0x00, 0x00, 0x00, // 0x401000 -> 0x401020 (callee)
        0xe8, 0x26, 0x00, 0x00, 0x00, // 0x401005 -> 0x401030 (other)
        0xe8, 0x11, 0x00, 0x00, 0x00, // 0x40100a -> 0x401020 (callee)
        0xc3,
    ];
    let callee: &[u8] = &[0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3];
    let other: &[u8] = &[0xb8, 0x09, 0x00, 0x00, 0x00, 0xc3];
    let elf = build_elf(&[
        (TEXT_BASE, "caller", caller),
        (TEXT_BASE + 0x20, "callee", callee),
        (TEXT_BASE + 0x30, "other", other),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf).expect("admit elf");
    let make_site = |call_pc: u64| BatchCallSite {
        caller: Pc(LONG.0, TEXT_BASE),
        caller_name: "caller".to_owned(),
        call_pc: Pc(LONG.0, call_pc),
        args: Vec::new(),
        call_args_truncated: false,
        caller_provenance: EvidenceProvenance {
            declared: false,
            proved_receipt: false,
            linked_library: false,
        },
    };
    let target = Address {
        context: LONG,
        pc: TEXT_BASE + 0x20,
    };

    // Valid no-arg call site succeeds; fabricated call_pc and wrong-target call are skipped.
    let report = evaluate_call_sites(
        program.image(),
        target,
        None,
        vec![
            make_site(TEXT_BASE),      // valid call -> callee
            make_site(TEXT_BASE + 5),  // real call -> wrong target (other)
            make_site(TEXT_BASE + 15), // fabricated call_pc (ret)
        ],
        &BatchOptions::default(),
    )
    .expect("batch eval");
    assert_eq!(report.rows.len(), 3);
    assert!(matches!(report.rows[0].outcome, BatchSiteOutcome::Evaluated(_)));
    assert!(matches!(report.rows[1].outcome, BatchSiteOutcome::Skipped { .. }));
    assert!(matches!(report.rows[2].outcome, BatchSiteOutcome::Skipped { .. }));

    // Multi-site caller honors max_sites and reports omitted count.
    let capped = evaluate_call_sites(
        program.image(),
        target,
        None,
        vec![make_site(TEXT_BASE), make_site(TEXT_BASE + 0x0a)],
        &BatchOptions {
            max_sites: 1,
            ..BatchOptions::default()
        },
    )
    .expect("capped batch eval");
    assert_eq!(capped.rows.len(), 1);
    assert_eq!(capped.omitted, 1);
}

#[test]
fn index_build_options_matrix_rejects_incompatible_targets() {
    let elf_prog = Program::<Elf64>::from_elf_bytes(build_elf(&[(TEXT_BASE, "f", &[0xc3])]))
        .expect("elf");
    let pe_prog = Program::<Pe64>::from_pe_bytes(build_minimal_pe64()).expect("pe");
    let gba_prog = Program::<Gba>::from_gba_bytes(
        vec![0u8; 0x200],
        None,
        AdmissionPolicy::AllowRawCartridge,
    )
    .expect("gba");
    let n64_prog = Program::<N64>::from_n64_bytes(build_minimal_n64()).expect("n64");

    // assume_default_mxcsr rejected on GBA and N64.
    let mxcsr_opts = IndexBuildOptions {
        assume_default_mxcsr: true,
        ..IndexBuildOptions::default()
    };
    let gba_mxcsr = build_index(&gba_prog, &mxcsr_opts).expect_err("gba mxcsr");
    assert!(gba_mxcsr.to_string().contains("assume_default_mxcsr"), "{gba_mxcsr}");
    let n64_mxcsr = build_index(&n64_prog, &mxcsr_opts).expect_err("n64 mxcsr");
    assert!(n64_mxcsr.to_string().contains("assume_default_mxcsr"), "{n64_mxcsr}");

    // assume_aligned_loads rejected on ELF64, PE64, and GBA.
    let aligned_opts = IndexBuildOptions {
        assume_aligned_loads: true,
        ..IndexBuildOptions::default()
    };
    let elf_align = build_index(&elf_prog, &aligned_opts).expect_err("elf align");
    assert!(elf_align.to_string().contains("assume_aligned_loads"), "{elf_align}");
    let pe_align = build_index(&pe_prog, &aligned_opts).expect_err("pe align");
    assert!(pe_align.to_string().contains("assume_aligned_loads"), "{pe_align}");
    let gba_align = build_index(&gba_prog, &aligned_opts).expect_err("gba align");
    assert!(gba_align.to_string().contains("assume_aligned_loads"), "{gba_align}");

    // n64_immutable_rodata rejected on ELF64, PE64, and GBA.
    let rodata_opts = IndexBuildOptions {
        n64_immutable_rodata: vec![std::ops::Range { start: 0x402000, end: 0x402010 }],
        ..IndexBuildOptions::default()
    };
    let elf_ro = build_index(&elf_prog, &rodata_opts).expect_err("elf rodata");
    assert!(elf_ro.to_string().contains("n64_immutable_rodata"), "{elf_ro}");
    let pe_ro = build_index(&pe_prog, &rodata_opts).expect_err("pe rodata");
    assert!(pe_ro.to_string().contains("n64_immutable_rodata"), "{pe_ro}");
    let gba_ro = build_index(&gba_prog, &rodata_opts).expect_err("gba rodata");
    assert!(gba_ro.to_string().contains("n64_immutable_rodata"), "{gba_ro}");

    // index_exports rejected on GBA and N64.
    let exports_opts = IndexBuildOptions {
        index_exports: true,
        ..IndexBuildOptions::default()
    };
    let gba_exp = build_index(&gba_prog, &exports_opts).expect_err("gba exports");
    assert!(gba_exp.to_string().contains("index_exports"), "{gba_exp}");
    let n64_exp = build_index(&n64_prog, &exports_opts).expect_err("n64 exports");
    assert!(n64_exp.to_string().contains("index_exports"), "{n64_exp}");

    let _ = RegId(0);
}
