//! Example 02: Win64 PE noclip patch-impact scenario with honest widening.
//!
//! In default CI this example synthesizes a self-contained PE32+ DLL in memory
//! and verifies:
//! - empty [`PatchSet`] rejection on [`Program::apply_patch`],
//! - [`PatchImpact::ExactUnderIndex`] for an isolated in-scope edit,
//! - [`PatchImpact::Widened`] (`locally_admitted_root`) when a patch transfers
//!   into another admitted root, and
//! - [`PatchImpact::Widened`] (`unbounded_discovery_projection`) when an index
//!   carries `linked_exports`.
//!
//! Optional real-binary inspection is enabled when `CUSTOM_IR_GD_EXE` and/or
//! `CUSTOM_IR_GD_COCOS` environment variables are set (or `--gd-exe` /
//! `--gd-cocos` CLI flags are passed).
//!
//! Run with:
//! ```sh
//! cargo run --offline -p ir-sdk --example 02_gd_noclip_and_patch_impact
//! ```

#![forbid(unsafe_code)]

use std::path::PathBuf;

use ir_image::{PatchEdit, PatchSet};
use ir_sdk::{
    index::{build_index, IndexBuildOptions},
    patch::analyze_patch_impact,
    prelude::*,
};

const PE_BASE: u64 = 0x1_8000_0000;
const TEXT_RVA: u32 = 0x1000;
const NOCLIP_RVA: u32 = 0x1000;
const SIBLING_RVA: u32 = 0x1040;
const RDATA_RVA: u32 = 0x2000;
const PDATA_RVA: u32 = 0x3000;
const RELOC_RVA: u32 = 0x4000;

const SECTION_ALIGN: usize = 0x1000;
const FILE_ALIGN: usize = 0x200;

/// Summary values verified by the automated integration test.
#[derive(Debug)]
pub struct SyntheticSummary {
    pub empty_rejected: bool,
    pub exact_is_exact: bool,
    pub root_cross_widened_reason: String,
    pub linked_export_widened_reason: String,
}

fn put_u16(buf: &mut [u8], at: usize, val: u16) {
    buf[at..at + 2].copy_from_slice(&val.to_le_bytes());
}

fn put_u32(buf: &mut [u8], at: usize, val: u32) {
    buf[at..at + 4].copy_from_slice(&val.to_le_bytes());
}

fn put_u64(buf: &mut [u8], at: usize, val: u64) {
    buf[at..at + 8].copy_from_slice(&val.to_le_bytes());
}

fn align_up(value: usize, align: usize) -> usize {
    value.div_ceil(align) * align
}

/// Build a minimal valid Win64 PE32+ DLL containing two `.pdata`-registered
/// functions (`noclip_check` at `0x1000`, `sibling_helper` at `0x1040`).
pub fn build_synthetic_pe_dll() -> Vec<u8> {
    let mut text = vec![0xcc_u8; FILE_ALIGN];
    // Isolated leaves end with `jmp .` (eb fe) rather than `ret` because `ir-index`
    // honestly records `ret`'s `[rsp]` load in `unlisted.frame[0]` (widening reads).
    // noclip_check: mov eax, 1 (b8 01 00 00 00); jmp . (eb fe)
    let noclip_bytes = [0xb8_u8, 0x01, 0x00, 0x00, 0x00, 0xeb, 0xfe];
    text[..noclip_bytes.len()].copy_from_slice(&noclip_bytes);
    // sibling_helper: mov eax, 2; jmp .
    let sib_off = (SIBLING_RVA - TEXT_RVA) as usize;
    text[sib_off..sib_off + 7].copy_from_slice(&[0xb8, 0x02, 0x00, 0x00, 0x00, 0xeb, 0xfe]);

    // .rdata: unwind infos + export directory exporting noclip_check and sibling_helper.
    let mut rdata = vec![0_u8; FILE_ALIGN];
    let unwind_off = 0x00;
    rdata[unwind_off..unwind_off + 4].copy_from_slice(&[1, 0, 0, 0]); // UNWIND_INFO v1, no codes
    let unwind_rva = RDATA_RVA + unwind_off as u32;

    let exp_off = 0x40;
    let exp_dir_rva = RDATA_RVA + exp_off as u32;
    let eat_off = 0x80;
    let npt_off = 0x90;
    let ord_off = 0xa0;
    let mod_name_off = 0xb0;
    let fn1_name_off = 0xc8;
    let fn2_name_off = 0xe0;

    rdata[mod_name_off..mod_name_off + 11].copy_from_slice(b"fixture.dll");
    rdata[fn1_name_off..fn1_name_off + 12].copy_from_slice(b"noclip_check");
    rdata[fn2_name_off..fn2_name_off + 14].copy_from_slice(b"sibling_helper");

    put_u32(&mut rdata, exp_off + 12, RDATA_RVA + mod_name_off as u32);
    put_u32(&mut rdata, exp_off + 16, 1); // Base ordinal
    put_u32(&mut rdata, exp_off + 20, 2); // NumberOfFunctions
    put_u32(&mut rdata, exp_off + 24, 2); // NumberOfNames
    put_u32(&mut rdata, exp_off + 28, RDATA_RVA + eat_off as u32);
    put_u32(&mut rdata, exp_off + 32, RDATA_RVA + npt_off as u32);
    put_u32(&mut rdata, exp_off + 36, RDATA_RVA + ord_off as u32);

    put_u32(&mut rdata, eat_off, NOCLIP_RVA);
    put_u32(&mut rdata, eat_off + 4, SIBLING_RVA);
    put_u32(&mut rdata, npt_off, RDATA_RVA + fn1_name_off as u32);
    put_u32(&mut rdata, npt_off + 4, RDATA_RVA + fn2_name_off as u32);
    put_u16(&mut rdata, ord_off, 0);
    put_u16(&mut rdata, ord_off + 2, 1);

    // .pdata: two RUNTIME_FUNCTION records covering the exact 7-byte bodies.
    let mut pdata = vec![0_u8; FILE_ALIGN];
    put_u32(&mut pdata, 0, NOCLIP_RVA);
    put_u32(&mut pdata, 4, NOCLIP_RVA + 7);
    put_u32(&mut pdata, 8, unwind_rva);
    put_u32(&mut pdata, 12, SIBLING_RVA);
    put_u32(&mut pdata, 16, SIBLING_RVA + 7);
    put_u32(&mut pdata, 20, unwind_rva);

    // Empty .reloc block so relocation directory is valid.
    let mut reloc = vec![0_u8; FILE_ALIGN];
    put_u32(&mut reloc, 0, TEXT_RVA);
    put_u32(&mut reloc, 4, 8);

    let nt = 0x80;
    let coff = nt + 4;
    let opt = coff + 20;
    let opt_size = 0xf0;
    let sec_table = opt + opt_size;
    let header_raw_len = align_up(sec_table + 4 * 40, FILE_ALIGN);
    let total_size = header_raw_len + 4 * FILE_ALIGN;

    let mut pe = vec![0_u8; total_size];
    pe[0..2].copy_from_slice(b"MZ");
    put_u32(&mut pe, 0x3c, nt as u32);
    pe[nt..nt + 4].copy_from_slice(b"PE\0\0");
    put_u16(&mut pe, coff, 0x8664); // AMD64
    put_u16(&mut pe, coff + 2, 4); // 4 sections
    put_u16(&mut pe, coff + 16, opt_size as u16);
    put_u16(&mut pe, coff + 18, 0x2022); // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE | DLL

    put_u16(&mut pe, opt, 0x020b); // PE32+
    put_u32(&mut pe, opt + 16, NOCLIP_RVA);
    put_u64(&mut pe, opt + 24, PE_BASE);
    put_u32(&mut pe, opt + 32, SECTION_ALIGN as u32);
    put_u32(&mut pe, opt + 36, FILE_ALIGN as u32);
    put_u32(&mut pe, opt + 56, RELOC_RVA + SECTION_ALIGN as u32);
    put_u32(&mut pe, opt + 60, header_raw_len as u32);
    put_u16(&mut pe, opt + 68, 3); // CONSOLE
    put_u32(&mut pe, opt + 108, 16); // NumberOfRvaAndSizes

    // Data directory 0: Exports (covers header, tables, and strings in .rdata)
    put_u32(&mut pe, opt + 112, exp_dir_rva);
    put_u32(&mut pe, opt + 112 + 4, 0xc0);
    // Data directory 3: Exceptions (.pdata)
    put_u32(&mut pe, opt + 112 + 3 * 8, PDATA_RVA);
    put_u32(&mut pe, opt + 112 + 3 * 8 + 4, 24);
    // Data directory 5: BaseReloc (.reloc)
    put_u32(&mut pe, opt + 112 + 5 * 8, RELOC_RVA);
    put_u32(&mut pe, opt + 112 + 5 * 8 + 4, 8);

    struct SectionSpec<'a> {
        name: &'a [u8],
        rva: u32,
        vsize: u32,
        flags: u32,
        data: &'a [u8],
    }
    let sections = [
        SectionSpec { name: b".text\0\0\0", rva: TEXT_RVA, vsize: 0x100, flags: 0x6000_0020, data: &text },
        SectionSpec { name: b".rdata\0\0", rva: RDATA_RVA, vsize: 0x200, flags: 0x4000_0040, data: &rdata },
        SectionSpec { name: b".pdata\0\0", rva: PDATA_RVA, vsize: 24, flags: 0x4000_0040, data: &pdata },
        SectionSpec { name: b".reloc\0\0", rva: RELOC_RVA, vsize: 8, flags: 0x4200_0040, data: &reloc },
    ];
    for (idx, sec) in sections.into_iter().enumerate() {
        let entry = sec_table + idx * 40;
        let file_off = header_raw_len + idx * FILE_ALIGN;
        pe[entry..entry + 8].copy_from_slice(sec.name);
        put_u32(&mut pe, entry + 8, sec.vsize);
        put_u32(&mut pe, entry + 12, sec.rva);
        put_u32(&mut pe, entry + 16, FILE_ALIGN as u32);
        put_u32(&mut pe, entry + 20, file_off as u32);
        put_u32(&mut pe, entry + 36, sec.flags);
        pe[file_off..file_off + FILE_ALIGN].copy_from_slice(sec.data);
    }
    pe
}

/// Run the synthetic noclip patch-impact scenario (safe for CI without external binaries).
pub fn run_synthetic_scenario() -> Result<SyntheticSummary> {
    let pe_bytes = build_synthetic_pe_dll();
    let program = Program::<Pe64>::from_pe_bytes(pe_bytes)?;
    let noclip_addr = PE_BASE + u64::from(NOCLIP_RVA);

    // 1. Empty PatchSet must be rejected before creating a Revision<Pe64>.
    let empty_rejected = program.apply_patch(PatchSet::default()).is_err();

    let index = build_index(&program, &IndexBuildOptions::default())?;

    // 2. Isolated in-place noclip edit (`mov eax, 1; jmp .` -> `xor eax, eax; nop; nop; nop; jmp .`).
    let clean_edit = PatchEdit::new(
        noclip_addr,
        vec![0xb8, 0x01, 0x00, 0x00, 0x00, 0xeb, 0xfe],
        vec![0x31, 0xc0, 0x90, 0x90, 0x90, 0xeb, 0xfe],
        Some("noclip return 0".to_owned()),
    )?;
    let clean_rev = program.apply_patch(PatchSet::from_edits(vec![clean_edit])?)?;
    let clean_impact = analyze_patch_impact(&index, &clean_rev)?;
    let exact_is_exact = match &clean_impact {
        PatchImpact::ExactUnderIndex(exact) => {
            exact.widening().is_empty() && clean_impact.is_exact_under_index()
        }
        PatchImpact::Widened { reasons, .. } => {
            return Err(SdkError::analysis(format!(
                "expected ExactUnderIndex for isolated noclip edit, got widened: {:?}",
                reasons.as_slice()
            )));
        }
    };

    // 3. Patch jumping to `sibling_helper` (a known `.pdata` root) becomes a tracked tail call.
    let rel = (SIBLING_RVA as i32) - (NOCLIP_RVA as i32 + 5);
    let mut jmp_bytes = vec![0xe9_u8];
    jmp_bytes.extend_from_slice(&rel.to_le_bytes());
    jmp_bytes.extend_from_slice(&[0x90, 0x90]);
    let cross_edit = PatchEdit::new(
        noclip_addr,
        vec![0xb8, 0x01, 0x00, 0x00, 0x00, 0xeb, 0xfe],
        jmp_bytes,
        Some("tail-jump to sibling root".to_owned()),
    )?;
    let cross_rev = program.apply_patch(PatchSet::from_edits(vec![cross_edit])?)?;
    let cross_impact = analyze_patch_impact(&index, &cross_rev)?;
    if !cross_impact.is_exact_under_index() {
        return Err(SdkError::analysis(format!(
            "expected tail-jump to known .pdata root to stay ExactUnderIndex, got widened: {:?}",
            cross_impact.widening()
        )));
    }
    if cross_impact.report().added_calls_count() == 0 {
        return Err(SdkError::analysis(
            "expected tail-jump patch to record a new call to sibling_helper",
        ));
    }

    // 4. An index built with an interior root (`noclip_addr + 5` in `extra_roots`) triggers `locally_admitted_root`.
    let interior_root_opts = IndexBuildOptions {
        roots: vec![
            ir_core::provenance::Address {
                context: arch_common::registers::x86::LONG,
                pc: noclip_addr,
            },
            ir_core::provenance::Address {
                context: arch_common::registers::x86::LONG,
                pc: noclip_addr + 5,
            },
            ir_core::provenance::Address {
                context: arch_common::registers::x86::LONG,
                pc: PE_BASE + u64::from(SIBLING_RVA),
            },
        ],
        ..IndexBuildOptions::default()
    };
    let interior_root_index = build_index(&program, &interior_root_opts)?;
    let root_cross_impact = analyze_patch_impact(&interior_root_index, &clean_rev)?;
    let root_cross_widened_reason = match root_cross_impact {
        PatchImpact::Widened { reasons, .. } => reasons.first().reason.to_owned(),
        PatchImpact::ExactUnderIndex(_) => {
            return Err(SdkError::analysis(
                "expected Widened (locally_admitted_root) when patch crosses an extra index root",
            ));
        }
    };

    // 5. Index carrying linked DLL exports widens via `unbounded_discovery_projection`.
    let mut linked_index = index.clone();
    linked_index
        .header
        .semantic_contract
        .linked_exports
        .push(ir_index::whole::LinkedLibrary {
            name: "libcocos2d.dll".to_owned(),
            sha1: "0".repeat(40),
            exports_sha256: "0".repeat(64),
            declared: false,
            bound: 1,
            placement: ir_analysis::effects::Placement {
                start: 0x1_0000_0000,
                end: 0x1_0010_0000,
                window: 0x7e00_0000_0000,
            },
        });
    let linked_impact = analyze_patch_impact(&linked_index, &clean_rev)?;
    let linked_export_widened_reason = match linked_impact {
        PatchImpact::Widened { reasons, .. } => reasons.first().reason.to_owned(),
        PatchImpact::ExactUnderIndex(_) => {
            return Err(SdkError::analysis(
                "expected Widened when index declares linked_exports",
            ));
        }
    };

    Ok(SyntheticSummary {
        empty_rejected,
        exact_is_exact,
        root_cross_widened_reason,
        linked_export_widened_reason,
    })
}

fn opt_in_real_gd() -> Result<()> {
    let mut args = std::env::args().skip(1);
    let mut exe = std::env::var_os("CUSTOM_IR_GD_EXE").map(PathBuf::from);
    let mut cocos = std::env::var_os("CUSTOM_IR_GD_COCOS").map(PathBuf::from);
    while let Some(flag) = args.next() {
        match flag.as_str() {
            "--gd-exe" => {
                let val = args
                    .next()
                    .filter(|s| !s.is_empty() && !s.starts_with("--"))
                    .ok_or_else(|| SdkError::invalid_argument("--gd-exe requires a path argument"))?;
                exe = Some(PathBuf::from(val));
            }
            "--gd-cocos" => {
                let val = args
                    .next()
                    .filter(|s| !s.is_empty() && !s.starts_with("--"))
                    .ok_or_else(|| SdkError::invalid_argument("--gd-cocos requires a path argument"))?;
                cocos = Some(PathBuf::from(val));
            }
            other => {
                return Err(SdkError::invalid_argument(format!(
                    "unknown argument {other:?}; expected --gd-exe PATH or --gd-cocos PATH"
                )));
            }
        }
    }
    if let Some(path) = exe {
        let gd = Program::<Pe64>::open_pe(&path)?;
        println!(
            "opt-in GD exe admitted: sha1={} exports={}",
            gd.digest(),
            gd.image().symbols().functions().len()
        );
    }
    if let Some(path) = cocos {
        let dll = Program::<Pe64>::open_pe(&path)?;
        println!(
            "opt-in libcocos2d admitted: sha1={} exports={}",
            dll.digest(),
            dll.image().symbols().functions().len()
        );
    }
    Ok(())
}

fn main() -> Result<()> {
    let summary = run_synthetic_scenario()?;
    println!("02_gd_noclip_and_patch_impact OK: {summary:?}");
    opt_in_real_gd()
}
