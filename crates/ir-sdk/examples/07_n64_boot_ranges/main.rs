//! Example 07: N64 `.z64`/`.v64` normalization, FR0/FR1 context preservation,
//! and verified immutable boot ranges.
//!
//! Run with:
//! ```sh
//! cargo run --offline -p ir-sdk --example 07_n64_boot_ranges
//! ```

#![forbid(unsafe_code)]

use ir_core::ast::ContextId;
use ir_image::n64::ByteOrder;
use ir_sdk::{
    index::{IndexBuildOptions, build_index, n64_boot_info, verify_boot_ranges},
    prelude::*,
    workspace::{EditOp, OverlayProvenance},
};

const BOOT_START: usize = ir_image::n64::BOOT_START;
const ENTRY_PC: u32 = 0x8000_1000;
const RODATA_OFFSET: usize = 16;

/// Summary values verified by the automated integration test.
#[derive(Debug)]
pub struct N64Summary {
    pub z64_order: ByteOrder,
    pub v64_order: ByteOrder,
    pub normalized_sha1_match: bool,
    pub fr0_context: u32,
    pub fr1_context: u32,
    pub delay_slot_marked: bool,
    pub verified_spans: usize,
    pub workspace_digest_match: bool,
    pub unmapped_range_rejected: bool,
    pub tampered_digest_rejected: bool,
    pub different_rom_rejected: bool,
    pub mismatched_ranges_sha1_rejected: bool,
    pub mutable_with_rodata_rejected: bool,
}

pub fn synthesize_z64() -> Vec<u8> {
    let mut rom = vec![0_u8; BOOT_START + 0x20];
    rom[0..4].copy_from_slice(&0x8037_1240_u32.to_be_bytes());
    rom[8..12].copy_from_slice(&ENTRY_PC.to_be_bytes());
    let title = b"IR SDK SYNTH N64";
    rom[0x20..0x20 + title.len()].copy_from_slice(title);
    let words: [u32; 5] = [
        0x2402_0007, // addiu v0, zero, 7
        0x03e0_0008, // jr ra
        0x2442_0001, // addiu v0, v0, 1 (delay slot)
        0x0000_0000, // nop
        0x1234_5678, // synthetic boot constant at +0x10
    ];
    for (idx, word) in words.into_iter().enumerate() {
        let off = BOOT_START + idx * 4;
        rom[off..off + 4].copy_from_slice(&word.to_be_bytes());
    }
    rom
}

fn to_v64(z64: &[u8]) -> Vec<u8> {
    let mut out = z64.to_vec();
    for pair in out.as_chunks_mut::<2>().0 {
        pair.swap(0, 1);
    }
    out
}

/// Run the synthetic N64 byte-order, FR0/FR1, and boot-range verification scenario.
pub fn run_scenario() -> Result<N64Summary> {
    let z64_bytes = synthesize_z64();
    let v64_bytes = to_v64(&z64_bytes);

    let z64 = Program::<N64>::from_n64_bytes(z64_bytes)?;
    let v64 = Program::<N64>::from_n64_bytes(v64_bytes)?;
    let z_info = n64_boot_info(&z64);
    let v_info = n64_boot_info(&v64);
    let normalized_sha1_match = z_info.normalized_sha1 == v_info.normalized_sha1
        && z64.digest() == v64.digest()
        && z64.source_bytes() == v64.source_bytes();

    // Verify FR0 vs FR1 context preservation.
    let fr0 = z64.fr0_function(z_info.effective_entry.pc)?;
    let fr1 = z64.fr1_function(z_info.effective_entry.pc)?;
    if fr0.address().context != ContextId(0) || fr1.address().context != ContextId(1) {
        return Err(SdkError::target("FR0/FR1 context metadata was not preserved"));
    }

    // Disassemble boot entry and verify delay slot tagging.
    let listing = fr0.disasm().before(0).after(4).max_bytes(64).run()?;
    let delay_slot_marked = listing.instructions.iter().any(|i| i.delay_slot);

    // Build an index with one explicit immutable boot subrange.
    let ro_start = z_info.kernel_start + RODATA_OFFSET as u64;
    let ro_end = ro_start + 4;
    let opts = IndexBuildOptions {
        n64_immutable_rodata: vec![std::ops::Range { start: ro_start, end: ro_end }],
        ..IndexBuildOptions::default()
    };
    let index = build_index(&z64, &opts)?;
    let verified = verify_boot_ranges(&z64, &index.header)?;
    let verified_spans = verified.len();

    // Workspace opened on the `.v64` program still sees the normalized `.z64` SHA-1
    // and binds function annotations to the owning normalized image.
    let workspace_digest_match = v64.with_workspace(WorkspaceOptions::default(), |ws| {
        let v_entry = v64.fr0_function(v_info.effective_entry.pc)?;
        let op = ws.function_annotation(v_entry, "boot_entry", None, OverlayProvenance::Analyst)?;
        // `ir_index::overlay::pc_key` omits `/ctx0` for context 0 and appends `/ctxN` for non-zero contexts (e.g. Thumb/FR1).
        let expected_key = format!("{:#x}", v_info.effective_entry.pc);
        let keyed_ok = matches!(&op, EditOp::SetFunction { key, .. } if key == &expected_key);
        let gen_ok = ws.id().get() > 0 && ws.project().is_none();
        Ok(keyed_ok && gen_ok && v64.digest() == index.header.semantic_contract.sha1)
    })?;

    // Negative control 1: unmapped boot range outside payload.
    let mut bad_range = index.header.clone();
    bad_range
        .semantic_contract
        .boot_rodata
        .push((z_info.kernel_end + 0x100, z_info.kernel_end + 0x104));
    let unmapped_range_rejected = verify_boot_ranges(&z64, &bad_range).is_err();

    // Negative control 2: corrupted admission digest.
    let mut bad_digest = index.header.clone();
    bad_digest.semantic_contract.admission.readonly_sha256 = Some([0xaa; 32]);
    let tampered_digest_rejected = verify_boot_ranges(&z64, &bad_digest).is_err();

    // Negative control 3: different N64 ROM passed against the first ROM's header.
    let mut other_bytes = synthesize_z64();
    other_bytes[BOOT_START + RODATA_OFFSET] ^= 0xff;
    let other_rom = Program::<N64>::from_n64_bytes(other_bytes)?;
    let different_rom_rejected = verify_boot_ranges(&other_rom, &index.header).is_err();

    // Negative control 4: mismatched BootMemory::ImmutableRanges geometry SHA-1.
    let mut bad_ranges_sha1 = index.header.clone();
    bad_ranges_sha1.semantic_contract.placement = ir_index::ImagePlacement::MappedBoot {
        entry: z_info.effective_entry.pc,
        memory: ir_index::BootMemory::ImmutableRanges {
            ranges_sha1: [0x55; 20],
        },
    };
    let mismatched_ranges_sha1_rejected = verify_boot_ranges(&z64, &bad_ranges_sha1).is_err();

    // Negative control 5: BootMemory::Mutable carrying non-empty boot_rodata.
    let mut mutable_rodata = index.header.clone();
    mutable_rodata.semantic_contract.placement = ir_index::ImagePlacement::MappedBoot {
        entry: z_info.effective_entry.pc,
        memory: ir_index::BootMemory::Mutable,
    };
    let mutable_with_rodata_rejected = verify_boot_ranges(&z64, &mutable_rodata).is_err();

    Ok(N64Summary {
        z64_order: z_info.byte_order,
        v64_order: v_info.byte_order,
        normalized_sha1_match,
        fr0_context: fr0.address().context.0,
        fr1_context: fr1.address().context.0,
        delay_slot_marked,
        verified_spans,
        workspace_digest_match,
        unmapped_range_rejected,
        tampered_digest_rejected,
        different_rom_rejected,
        mismatched_ranges_sha1_rejected,
        mutable_with_rodata_rejected,
    })
}

fn main() -> Result<()> {
    let summary = run_scenario()?;
    if summary.z64_order != ByteOrder::Z64
        || summary.v64_order != ByteOrder::V64
        || !summary.normalized_sha1_match
        || summary.fr0_context != 0
        || summary.fr1_context != 1
        || !summary.delay_slot_marked
        || summary.verified_spans != 1
        || !summary.workspace_digest_match
        || !summary.unmapped_range_rejected
        || !summary.tampered_digest_rejected
        || !summary.different_rom_rejected
        || !summary.mismatched_ranges_sha1_rejected
        || !summary.mutable_with_rodata_rejected
    {
        return Err(SdkError::analysis(format!(
            "07_n64_boot_ranges predicate failed: {summary:?}"
        )));
    }
    println!("07_n64_boot_ranges OK: {summary:?}");
    Ok(())
}
