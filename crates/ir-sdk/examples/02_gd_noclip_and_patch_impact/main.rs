//! Example 02: Win64 PE noclip patch-impact scenario with real DLL/EXE linking.
//!
//! In default CI this example synthesizes two portable Win64 PE32+ binaries in
//! memory — `fixture.dll` (exporting `noclip_check` and `sibling_helper`) and
//! `host.exe` (importing `noclip_check` from `fixture.dll` through a real PE
//! import directory / IAT) — and verifies:
//! - empty [`PatchSet`] rejection on [`Program::apply_patch`],
//! - equal-length return-zero patching (`xor eax, eax; ret; nop*3`, never a
//!   self-loop),
//! - [`PatchImpact::Widened`] (`locally_admitted_root`) when a patch crosses an
//!   interior root admitted in the index, and
//! - genuine linked-library indexing via [`build_linked_index`] with real SHA-1,
//!   real export fingerprint, bound import count, and honest
//!   [`PatchImpact::Widened`] (`unbounded_discovery_projection`) reporting.
//!
//! Optional real-binary inspection requires both `CUSTOM_IR_GD_EXE` and
//! `CUSTOM_IR_GD_COCOS` (or `--gd-exe` and `--gd-cocos`) together and routes
//! them through the exact same [`build_linked_index`] path.
//!
//! Run with:
//! ```sh
//! cargo run --offline -p ir-sdk --example 02_gd_noclip_and_patch_impact
//! ```

#![forbid(unsafe_code)]

use std::{
    fs,
    io,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ir_image::{PatchEdit, PatchSet};
use ir_sdk::{
    index::{IndexBuildOptions, build_index, build_linked_index},
    patch::analyze_patch_impact,
    prelude::*,
};

const DLL_BASE: u64 = 0x1_8000_0000;
const EXE_BASE: u64 = 0x1_4000_0000;
const TEXT_RVA: u32 = 0x1000;
const NOCLIP_RVA: u32 = 0x1000;
const SIBLING_RVA: u32 = 0x1040;
const EXE_ENTRY_RVA: u32 = 0x1000;
const EXE_HELPER_RVA: u32 = 0x1040;
const RDATA_RVA: u32 = 0x2000;
const PDATA_RVA: u32 = 0x3000;
const RELOC_RVA: u32 = 0x4000;

const SECTION_ALIGN: usize = 0x1000;
const FILE_ALIGN: usize = 0x200;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Original `noclip_check` body: `mov eax, 1; ret`.
pub const NOCLIP_ORIG: [u8; 6] = [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3];
/// Equal-length return-zero patch: `xor eax, eax; ret; nop; nop; nop`.
pub const NOCLIP_PATCH_RET0: [u8; 6] = [0x31, 0xc0, 0xc3, 0x90, 0x90, 0x90];

/// Exclusive `0o700` RAII temporary directory removed on drop.
struct PrivateTempDir(PathBuf);

impl PrivateTempDir {
    fn new(tag: &str) -> io::Result<Self> {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let path = base.join(format!(
                "custom_ir_ex02_{tag}_{}_{seq}_{nanos:x}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(err) if err.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(err) => return Err(err),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "failed to allocate unique private temp dir",
        ))
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Summary values verified by the automated integration test.
#[derive(Debug)]
pub struct SyntheticSummary {
    pub empty_rejected: bool,
    pub ret_patch_widened_reason: String,
    pub tail_jump_added_calls: usize,
    pub root_cross_widened_reason: String,
    pub linked_export_name: String,
    pub linked_export_sha1_matches_dll: bool,
    pub linked_export_bound_imports: usize,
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

struct SectionSpec<'a> {
    name: &'a [u8; 8],
    rva: u32,
    vsize: u32,
    flags: u32,
    data: &'a [u8],
}

fn assemble_pe(
    base: u64,
    entry_rva: u32,
    characteristics: u16,
    dirs: &[(usize, u32, u32)],
    sections: &[SectionSpec<'_>],
) -> Vec<u8> {
    let nt = 0x80;
    let coff = nt + 4;
    let opt = coff + 20;
    let opt_size = 0xf0;
    let sec_table = opt + opt_size;
    let header_raw_len = align_up(sec_table + sections.len() * 40, FILE_ALIGN);
    let total_size = header_raw_len + sections.len() * FILE_ALIGN;

    let mut pe = vec![0_u8; total_size];
    pe[0..2].copy_from_slice(b"MZ");
    put_u32(&mut pe, 0x3c, nt as u32);
    pe[nt..nt + 4].copy_from_slice(b"PE\0\0");
    put_u16(&mut pe, coff, 0x8664); // AMD64
    put_u16(&mut pe, coff + 2, sections.len() as u16);
    put_u16(&mut pe, coff + 16, opt_size as u16);
    put_u16(&mut pe, coff + 18, characteristics);

    put_u16(&mut pe, opt, 0x020b); // PE32+
    put_u32(&mut pe, opt + 16, entry_rva);
    put_u64(&mut pe, opt + 24, base);
    put_u32(&mut pe, opt + 32, SECTION_ALIGN as u32);
    put_u32(&mut pe, opt + 36, FILE_ALIGN as u32);
    put_u32(&mut pe, opt + 56, RELOC_RVA + SECTION_ALIGN as u32);
    put_u32(&mut pe, opt + 60, header_raw_len as u32);
    put_u16(&mut pe, opt + 68, 3); // CONSOLE
    put_u32(&mut pe, opt + 108, 16); // NumberOfRvaAndSizes

    for &(idx, rva, size) in dirs {
        put_u32(&mut pe, opt + 112 + idx * 8, rva);
        put_u32(&mut pe, opt + 112 + idx * 8 + 4, size);
    }

    for (idx, sec) in sections.iter().enumerate() {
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

/// Build a minimal valid Win64 PE32+ DLL (`fixture.dll`) exporting two
/// `.pdata`-registered functions (`noclip_check` at `0x1000`, `sibling_helper` at `0x1040`).
pub fn build_synthetic_pe_dll() -> Vec<u8> {
    let mut text = vec![0xcc_u8; FILE_ALIGN];
    // noclip_check: mov eax, 1; ret
    text[..NOCLIP_ORIG.len()].copy_from_slice(&NOCLIP_ORIG);
    // sibling_helper: mov eax, 2; ret
    let sib_off = (SIBLING_RVA - TEXT_RVA) as usize;
    text[sib_off..sib_off + 6].copy_from_slice(&[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]);

    // .rdata: unwind infos + export directory exporting noclip_check and sibling_helper.
    let mut rdata = vec![0_u8; FILE_ALIGN];
    let unwind_rva = RDATA_RVA;
    rdata[..4].copy_from_slice(&[1, 0, 0, 0]); // UNWIND_INFO v1, no codes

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

    // .pdata: two RUNTIME_FUNCTION records covering the exact 6-byte bodies.
    let mut pdata = vec![0_u8; FILE_ALIGN];
    put_u32(&mut pdata, 0, NOCLIP_RVA);
    put_u32(&mut pdata, 4, NOCLIP_RVA + 6);
    put_u32(&mut pdata, 8, unwind_rva);
    put_u32(&mut pdata, 12, SIBLING_RVA);
    put_u32(&mut pdata, 16, SIBLING_RVA + 6);
    put_u32(&mut pdata, 20, unwind_rva);

    let mut reloc = vec![0_u8; FILE_ALIGN];
    put_u32(&mut reloc, 0, TEXT_RVA);
    put_u32(&mut reloc, 4, 8);

    assemble_pe(
        DLL_BASE,
        NOCLIP_RVA,
        0x2022, // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE | DLL
        &[
            (0, exp_dir_rva, 0xc0), // Export directory
            (3, PDATA_RVA, 24),     // Exception directory (.pdata)
            (5, RELOC_RVA, 8),      // BaseReloc directory (.reloc)
        ],
        &[
            SectionSpec { name: b".text\0\0\0", rva: TEXT_RVA, vsize: 0x100, flags: 0x6000_0020, data: &text },
            SectionSpec { name: b".rdata\0\0", rva: RDATA_RVA, vsize: 0x200, flags: 0x4000_0040, data: &rdata },
            SectionSpec { name: b".pdata\0\0", rva: PDATA_RVA, vsize: 24, flags: 0x4000_0040, data: &pdata },
            SectionSpec { name: b".reloc\0\0", rva: RELOC_RVA, vsize: 8, flags: 0x4200_0040, data: &reloc },
        ],
    )
}

/// Build a minimal valid Win64 PE32+ EXE (`host.exe`) importing `noclip_check`
/// from `fixture.dll` via a real import directory and IAT slot.
pub fn build_synthetic_pe_exe() -> Vec<u8> {
    let idt_off = 0x40_usize;
    let ilt_off = 0x80_usize;
    let iat_off = 0x100_usize;
    let dll_name_off = 0x120_usize;
    let hint_name_off = 0x140_usize;

    let iat_rva = RDATA_RVA + iat_off as u32;
    let mut text = vec![0xcc_u8; FILE_ALIGN];
    // entry: sub rsp, 0x28; call qword ptr [rip + disp32]; add rsp, 0x28; ret
    let next_rip_rva = EXE_ENTRY_RVA + 10;
    let disp = (iat_rva as i32) - (next_rip_rva as i32);
    text[..4].copy_from_slice(&[0x48, 0x83, 0xec, 0x28]);
    text[4..6].copy_from_slice(&[0xff, 0x15]);
    text[6..10].copy_from_slice(&disp.to_le_bytes());
    text[10..15].copy_from_slice(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);

    // exe_helper: mov eax, 1; ret (clean patch target inside the linked consumer)
    let helper_off = (EXE_HELPER_RVA - TEXT_RVA) as usize;
    text[helper_off..helper_off + NOCLIP_ORIG.len()].copy_from_slice(&NOCLIP_ORIG);

    let mut rdata = vec![0_u8; FILE_ALIGN];
    let unwind_rva = RDATA_RVA;
    rdata[..4].copy_from_slice(&[1, 0, 0, 0]);

    // IMAGE_IMPORT_DESCRIPTOR for fixture.dll + null terminator.
    put_u32(&mut rdata, idt_off, RDATA_RVA + ilt_off as u32);
    put_u32(&mut rdata, idt_off + 12, RDATA_RVA + dll_name_off as u32);
    put_u32(&mut rdata, idt_off + 16, iat_rva);
    // ILT and IAT entries point to IMAGE_IMPORT_BY_NAME("noclip_check").
    put_u64(&mut rdata, ilt_off, u64::from(RDATA_RVA + hint_name_off as u32));
    put_u64(&mut rdata, iat_off, u64::from(RDATA_RVA + hint_name_off as u32));
    rdata[dll_name_off..dll_name_off + 12].copy_from_slice(b"fixture.dll\0");
    // 2-byte hint = 0 followed by NUL-terminated symbol name.
    rdata[hint_name_off + 2..hint_name_off + 15].copy_from_slice(b"noclip_check\0");

    let mut pdata = vec![0_u8; FILE_ALIGN];
    put_u32(&mut pdata, 0, EXE_ENTRY_RVA);
    put_u32(&mut pdata, 4, EXE_ENTRY_RVA + 15);
    put_u32(&mut pdata, 8, unwind_rva);
    put_u32(&mut pdata, 12, EXE_HELPER_RVA);
    put_u32(&mut pdata, 16, EXE_HELPER_RVA + 6);
    put_u32(&mut pdata, 20, unwind_rva);

    let mut reloc = vec![0_u8; FILE_ALIGN];
    put_u32(&mut reloc, 0, TEXT_RVA);
    put_u32(&mut reloc, 4, 8);

    assemble_pe(
        EXE_BASE,
        EXE_ENTRY_RVA,
        0x0022, // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE
        &[
            (1, RDATA_RVA + idt_off as u32, 40), // Import directory (1 entry + null)
            (3, PDATA_RVA, 24),                  // Exception directory (.pdata)
            (5, RELOC_RVA, 8),                   // BaseReloc directory (.reloc)
            (12, iat_rva, 16),                   // Import Address Table
        ],
        &[
            SectionSpec { name: b".text\0\0\0", rva: TEXT_RVA, vsize: 0x100, flags: 0x6000_0020, data: &text },
            SectionSpec { name: b".rdata\0\0", rva: RDATA_RVA, vsize: 0x200, flags: 0x4000_0040, data: &rdata },
            SectionSpec { name: b".pdata\0\0", rva: PDATA_RVA, vsize: 24, flags: 0x4000_0040, data: &pdata },
            SectionSpec { name: b".reloc\0\0", rva: RELOC_RVA, vsize: 8, flags: 0x4200_0040, data: &reloc },
        ],
    )
}

/// Run the synthetic noclip patch-impact and linked PE/DLL scenario.
pub fn run_synthetic_scenario() -> Result<SyntheticSummary> {
    let dll_program = Program::<Pe64>::from_pe_bytes(build_synthetic_pe_dll())?;
    let exe_program = Program::<Pe64>::from_pe_bytes(build_synthetic_pe_exe())?;
    let noclip_addr = DLL_BASE + u64::from(NOCLIP_RVA);
    let exe_helper_addr = EXE_BASE + u64::from(EXE_HELPER_RVA);

    // 1. Empty PatchSet must be rejected before creating a Revision<Pe64>.
    let empty_rejected = dll_program.apply_patch(PatchSet::default()).is_err();

    // Build real DLL index with export summaries enabled for downstream linking.
    let dll_index = build_index(
        &dll_program,
        &IndexBuildOptions {
            index_exports: true,
            ..IndexBuildOptions::default()
        },
    )?;

    // 2. Real equal-length return-zero patch (`mov eax, 1; ret` -> `xor eax, eax; ret; nop*3`).
    //    Because `ret` loads the return address from `[rsp]`, `ir-index` honestly
    //    widens impact analysis with `unknown_read` instead of claiming exactness.
    let clean_edit = PatchEdit::new(
        noclip_addr,
        NOCLIP_ORIG.to_vec(),
        NOCLIP_PATCH_RET0.to_vec(),
        Some("noclip return 0".to_owned()),
    )?;
    let clean_rev = dll_program.apply_patch(PatchSet::from_edits(vec![clean_edit])?)?;
    let clean_impact = analyze_patch_impact(&dll_index, &clean_rev)?;
    let ret_patch_widened_reason = match &clean_impact {
        PatchImpact::Widened(widened) => widened.first_reason().reason.to_owned(),
        PatchImpact::ExactUnderIndex(_) => {
            return Err(SdkError::analysis(
                "expected ret-bearing noclip patch to widen honestly via unknown_read",
            ));
        }
    };

    // 3. Patch tail-jumping to `sibling_helper` (a known `.pdata` root).
    let rel = (SIBLING_RVA as i32) - (NOCLIP_RVA as i32 + 5);
    let mut jmp_bytes = vec![0xe9_u8];
    jmp_bytes.extend_from_slice(&rel.to_le_bytes());
    jmp_bytes.push(0x90);
    let cross_edit = PatchEdit::new(
        noclip_addr,
        NOCLIP_ORIG.to_vec(),
        jmp_bytes,
        Some("tail-jump to sibling root".to_owned()),
    )?;
    let cross_rev = dll_program.apply_patch(PatchSet::from_edits(vec![cross_edit])?)?;
    let cross_impact = analyze_patch_impact(&dll_index, &cross_rev)?;
    let tail_jump_added_calls = cross_impact.report().added_calls_count();
    if tail_jump_added_calls == 0 {
        return Err(SdkError::analysis(
            "expected tail-jump patch to record a new call to sibling_helper",
        ));
    }

    // 4. An index built with an interior root (`noclip_addr + 2` = `ret` in the patch) widens via `locally_admitted_root`.
    let interior_root_opts = IndexBuildOptions {
        roots: vec![
            ir_core::provenance::Address {
                context: arch_common::registers::x86::LONG,
                pc: noclip_addr,
            },
            ir_core::provenance::Address {
                context: arch_common::registers::x86::LONG,
                pc: noclip_addr + 2,
            },
            ir_core::provenance::Address {
                context: arch_common::registers::x86::LONG,
                pc: DLL_BASE + u64::from(SIBLING_RVA),
            },
        ],
        ..IndexBuildOptions::default()
    };
    let interior_root_index = build_index(&dll_program, &interior_root_opts)?;
    let root_cross_impact = analyze_patch_impact(&interior_root_index, &clean_rev)?;
    let root_cross_widened_reason = match root_cross_impact {
        PatchImpact::Widened(widened) => widened
            .reasons()
            .iter()
            .find(|r| r.reason == "locally_admitted_root")
            .map(|r| r.reason.to_owned())
            .ok_or_else(|| {
                SdkError::analysis(format!(
                    "expected locally_admitted_root in widening reasons, got {:?}",
                    widened.reasons()
                ))
            })?,
        PatchImpact::ExactUnderIndex(_) => {
            return Err(SdkError::analysis(
                "expected Widened (locally_admitted_root) when patch crosses an extra index root",
            ));
        }
    };

    // 5. Real linked PE/DLL indexing via `build_linked_index` (no synthetic zero-hash entries).
    let tmp = PrivateTempDir::new("dll_idx").map_err(|e| SdkError::io("ex02 tempdir", e))?;
    let dll_idx_path = tmp.0.join("fixture.dll.index");
    let mut encoded = Vec::new();
    dll_index.write(&mut encoded).map_err(SdkError::analysis)?;
    fs::write(&dll_idx_path, encoded).map_err(|e| SdkError::io("write fixture.dll.index", e))?;

    let linked_index = build_linked_index(
        &exe_program,
        &[("fixture.dll".to_owned(), dll_idx_path)],
        &IndexBuildOptions::default(),
    )?;
    let [linked_lib] = linked_index.header.semantic_contract.linked_exports.as_slice() else {
        return Err(SdkError::analysis(format!(
            "expected exactly 1 linked library in host.exe index, got {}",
            linked_index.header.semantic_contract.linked_exports.len()
        )));
    };
    let linked_export_name = linked_lib.name.clone();
    let linked_export_sha1_matches_dll = linked_lib.sha1.eq_ignore_ascii_case(dll_program.digest());
    if !linked_export_sha1_matches_dll
        || linked_lib.exports_sha256 == "0".repeat(64)
        || linked_lib.bound == 0
    {
        return Err(SdkError::analysis(format!(
            "expected genuine linked library binding, got {linked_lib:?}"
        )));
    }
    let exe_edit = PatchEdit::new(
        exe_helper_addr,
        NOCLIP_ORIG.to_vec(),
        NOCLIP_PATCH_RET0.to_vec(),
        Some("patch host helper returning 0".to_owned()),
    )?;
    let exe_rev = exe_program.apply_patch(PatchSet::from_edits(vec![exe_edit])?)?;
    let linked_impact = analyze_patch_impact(&linked_index, &exe_rev)?;
    let linked_export_widened_reason = match linked_impact {
        PatchImpact::Widened(widened) => widened
            .reasons()
            .iter()
            .find(|r| r.reason == "unbounded_discovery_projection")
            .map(|r| r.reason.to_owned())
            .ok_or_else(|| {
                SdkError::analysis(format!(
                    "expected unbounded_discovery_projection in linked impact reasons, got {:?}",
                    widened.reasons()
                ))
            })?,
        PatchImpact::ExactUnderIndex(_) => {
            return Err(SdkError::analysis(
                "expected Widened when index carries real linked_exports",
            ));
        }
    };

    Ok(SyntheticSummary {
        empty_rejected,
        ret_patch_widened_reason,
        tail_jump_added_calls,
        root_cross_widened_reason,
        linked_export_name,
        linked_export_sha1_matches_dll,
        linked_export_bound_imports: linked_lib.bound,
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
    match (exe, cocos) {
        (None, None) => Ok(()),
        (Some(_), None) | (None, Some(_)) => Err(SdkError::invalid_argument(
            "real GD analysis requires both --gd-exe/CUSTOM_IR_GD_EXE and --gd-cocos/CUSTOM_IR_GD_COCOS so the EXE links the DLL index",
        )),
        (Some(exe_path), Some(cocos_path)) => {
            let dll = Program::<Pe64>::open_pe(&cocos_path)?;
            let gd = Program::<Pe64>::open_pe(&exe_path)?;
            let dll_name = cocos_path
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("libcocos2d.dll")
                .to_owned();
            let dll_index = build_index(
                &dll,
                &IndexBuildOptions {
                    index_exports: true,
                    ..IndexBuildOptions::default()
                },
            )?;
            let tmp = PrivateTempDir::new("gd_link").map_err(|e| SdkError::io("gd tempdir", e))?;
            let dll_idx_path = tmp.0.join(format!("{dll_name}.index"));
            let mut encoded = Vec::new();
            dll_index.write(&mut encoded).map_err(SdkError::analysis)?;
            fs::write(&dll_idx_path, encoded).map_err(|e| SdkError::io("write cocos index", e))?;

            let linked = build_linked_index(
                &gd,
                &[(dll_name, dll_idx_path)],
                &IndexBuildOptions::default(),
            )?;
            println!(
                "opt-in linked GD index built: exe_sha1={} dll_sha1={} linked_libs={}",
                gd.digest(),
                dll.digest(),
                linked.header.semantic_contract.linked_exports.len()
            );
            Ok(())
        }
    }
}

fn main() -> Result<()> {
    let summary = run_synthetic_scenario()?;
    if !summary.empty_rejected
        || summary.ret_patch_widened_reason != "unknown_read"
        || summary.tail_jump_added_calls < 1
        || summary.root_cross_widened_reason != "locally_admitted_root"
        || summary.linked_export_name != "fixture.dll"
        || !summary.linked_export_sha1_matches_dll
        || summary.linked_export_bound_imports != 1
        || summary.linked_export_widened_reason != "unbounded_discovery_projection"
    {
        return Err(SdkError::analysis(format!(
            "02_gd_noclip_and_patch_impact predicate failed: {summary:?}"
        )));
    }
    println!("02_gd_noclip_and_patch_impact OK: {summary:?}");
    opt_in_real_gd()
}
