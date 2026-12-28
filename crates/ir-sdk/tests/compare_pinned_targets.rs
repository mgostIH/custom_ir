//! Real loader views and return conventions, not supplied IR or mocked receipts.
#[path = "../../ir-image/tests/support/cartridge.rs"]
mod cartridge;
#[allow(dead_code)]
#[path = "verify_support/leaf.rs"]
mod leaf;
#[allow(dead_code)]
#[path = "index_support/n64.rs"]
mod n64;
#[allow(dead_code)]
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe;

use ir_image::{AdmissionPolicy, PatchEdit, PatchSet};
use ir_sdk::{
    ByteLen, CompareVerdict, Elf64, Gba, GbaReg, GuestSpan, MipsReg, MxcsrPolicy, N64, Pe64,
    PreparedPinned, Program, Register, StackLayout, X86Reg,
    compare::{AxiomSubject, PinnedComparisonOptions, build_pinned_comparison},
};

type Test = Result<(), Box<dyn std::error::Error>>;

fn ram(base: u64) -> GuestSpan {
    GuestSpan::new(base, ByteLen(8))
}

fn patch(at: u64, old: &[u8], new: &[u8]) -> PatchSet {
    PatchSet::from_edits(vec![
        PatchEdit::new(at, old.to_vec(), new.to_vec(), None).expect("same-length patch"),
    ])
    .expect("one patch")
}

fn no_machine_authority(subject: &AxiomSubject) {
    use ir_sat::{receipt, spec};
    let program = subject.program();
    assert!(matches!(program.origin(), receipt::Origin::SuppliedIr { .. }));
    assert!(program.machine_original().is_none());
    assert!(program.boundary().is_none());
    let mut contract = spec::Contract {
        binary_exit: spec::BinaryExit::MachineReturn,
        ..Default::default()
    };
    assert!(receipt::bind_machine(program, &mut contract, 1024).is_err());
}

fn equivalent(prepared: PreparedPinned) {
    let expected = prepared.expected_contract().clone();
    assert!(expected.site_axioms.is_empty());
    assert!(expected.receipt_premises.is_empty());
    assert!(!expected.aligned_loads);
    let out = prepared.run().expect("solve the prepared machine pair");
    let verdict = out.verdict();
    assert!(
        matches!(verdict, CompareVerdict::Conditional(_)),
        "{verdict:?}"
    );
    verdict.require_under(&expected).expect("sealed contract");
    assert!(verdict.require_closed().is_err());
}

fn replay(verdict: CompareVerdict) {
    let CompareVerdict::Divergent(difference) = verdict else {
        panic!("expected a replayed difference: {verdict:?}");
    };
    assert_eq!(difference.scope(), "original_body_replay");
    assert_ne!(
        difference.binary_output_values().expect("left replay"),
        difference.spec_output_values().expect("right replay")
    );
}

fn win64(value: u8, clobber: bool) -> Program<Pe64> {
    // mov eax,imm; mov [rcx],eax; mov [rsp+32],eax (last Win64 home slot)
    let mut body = vec![0xb8, value, 0, 0, 0, 0x89, 0x01, 0x89, 0x44, 0x24, 0x20];
    if clobber {
        body.extend([0xbe, 0x55, 0, 0, 0]); // mov esi,85; RSI is nonvolatile on Win64 only.
    }
    body.push(0xc3);
    let mut image = pe::PeBuilder::new(true);
    image.entry = pe::ENTRY_RVA;
    image.section(".text", pe::ENTRY_RVA, 0x200, pe::CODE, body);
    Program::from_pe_bytes(image.build()).expect("admit PE")
}

#[test]
fn win64_home_area_nonvolatile_registers_and_mxcsr() -> Test {
    let pc = pe::IMAGE_BASE + u64::from(pe::ENTRY_RVA);
    let base = win64(7, false);
    let clobber = win64(7, true);
    let revised = base.apply_patch(patch(pc + 1, &[7], &[8]))?;
    let entry = base.function(pc)?;
    let other = clobber.function(pc)?;
    let q = || {
        entry
            .compare_pinned(other)
            .init_reg(X86Reg::RCX, 0x500000)
            .ram(ram(0x500000))
    };
    let prepared = q()
        .observe_mapped_ram()
        .assume_default_mxcsr()
        .init_reg(X86Reg::MXCSR, 0x1f80)
        .prepare()?;
    assert_eq!(prepared.metadata().stack_size, 256 + 8 + 32);
    assert_eq!(prepared.metadata().sp_entry % 16, 8);
    assert!(prepared.expected_contract().assume_default_mxcsr);
    assert!(prepared.expected_contract().registers.is_empty());
    equivalent(prepared);
    let saved = q().observe_callee_saved_gprs().prepare()?;
    let observed = &saved.expected_contract().registers;
    for r in [X86Reg::RAX, X86Reg::RSI, X86Reg::RDI, X86Reg::RSP] {
        assert!(observed.contains(&r.id()));
    }
    assert!(!observed.contains(&X86Reg::XMM6.id()));
    replay(saved.run()?.into_verdict());
    replay(
        entry
            .compare_pinned(revised.function(pc)?)
            .init_reg(X86Reg::RCX, 0x500000)
            .ram(ram(0x500000))
            .observe_mapped_ram()
            .run()?
            .into_verdict(),
    );
    assert!(q().assume_default_mxcsr().prepare().is_err());
    assert!(
        q().assume_default_mxcsr()
            .init_reg(X86Reg::MXCSR, 0)
            .prepare()
            .is_err()
    );
    assert!(
        q().private_stack(X86Reg::RSP, StackLayout::new(32, 16, 0))
            .prepare()
            .is_err()
    );
    assert!(q().init_reg(X86Reg::RSP, 0x10).prepare().is_err());
    assert!(q().max_bytes(ByteLen(256 + 8 + 8)).prepare().is_err());
    Ok(())
}

#[test]
fn gba_matched_arm_and_thumb_interwork_and_physical_bus() -> Test {
    let start = gba_image::FOLDABLE_START;
    let ptr = 0x0200_0100;
    for thumb in [false, true] {
        // mov(s) r0,#7; str r0,[r1]; bx lr
        let code: &[u8] = if thumb {
            &[7, 0x20, 8, 0x60, 0x70, 0x47]
        } else {
            &[7, 0, 0xa0, 0xe3, 0, 0, 0x81, 0xe5, 0x1e, 0xff, 0x2f, 0xe1]
        };
        let mode = if thumb { "$t" } else { "$a" };
        let (elf, rom) = cartridge::cartridge(
            code,
            &[
                (mode, start as u32, 0, 0),
                (
                    "store",
                    start as u32 | u32::from(thumb),
                    code.len() as u32,
                    0x12,
                ),
            ],
        );
        let raw =
            Program::<Gba>::from_gba_bytes(rom.clone(), None, AdmissionPolicy::AllowRawCartridge)?;
        let base = Program::<Gba>::from_gba_bytes(
            rom,
            Some(elf),
            AdmissionPolicy::RequireMatchedCartridge,
        )?;
        let entry = base.function_by_name("store")?;
        let other = raw.function_at(entry.entry())?;
        let revised = base.apply_patch(patch(start, &[7], &[6]))?;
        no_machine_authority(&AxiomSubject::pinned(
            revised.image(),
            None,
            entry.address(),
            MxcsrPolicy::Checked,
        )?);
        let q = || {
            entry
                .compare_pinned(other)
                .init_reg(GbaReg::R1, ptr)
                .ram(ram(ptr))
        };
        let prepared = q()
            .observe_callee_saved_gprs()
            .observe_mapped_ram()
            .prepare()?;
        let meta = prepared.metadata();
        assert_eq!(meta.link_register, Some("lr"));
        assert_eq!(meta.token, meta.exit.pc | u64::from(thumb));
        assert_eq!(meta.exit.context.0, u32::from(thumb));
        assert!(meta.to_contract_json().get("return_slot").is_none());
        assert!((0x0300_0000..0x0300_8000).contains(&meta.sp_entry));
        let c = prepared.expected_contract();
        for r in [GbaReg::R0, GbaReg::R4, GbaReg::R11, GbaReg::SP] {
            assert!(c.registers.contains(&r.id()));
        }
        assert!(!c.registers.contains(&GbaReg::R12.id()));
        assert!(c.spec_constraints.contains("address_rule:GbaPhysical"));
        equivalent(prepared);
        replay(
            revised
                .function_at(entry.entry())?
                .compare_pinned(entry)
                .init_reg(GbaReg::R1, ptr)
                .ram(ram(ptr))
                .observe_mapped_ram()
                .run()?
                .into_verdict(),
        );
        for bad in [
            q().init_reg(GbaReg::LR, 1),
            q().init_reg(GbaReg::SP, 0),
            q().init_reg(GbaReg::T, 0),
            q().init_reg(GbaReg::R2, 1 << 32),
            q().ram(ram(0x0204_0000)),
            q().ram(ram(start)),
            q().private_stack(GbaReg::R4, StackLayout::new(64, 8, 0)),
        ] {
            assert!(bad.prepare().is_err());
        }
        assert!(
            AxiomSubject::pinned(
                base.image(),
                None,
                entry.address(),
                MxcsrPolicy::DefaultControlsAtOpSites
            )
            .is_err()
        );
    }
    Ok(())
}

fn o32(header: u32, ori: bool) -> Program<N64> {
    let mut rom = n64::rom(header, 0x2000);
    // addiu/ori v0,zero,7; sw v0,0(a0); jr ra; sw v0,12(sp) in the delay slot.
    let op = if ori { 0x3402_0007 } else { 0x2402_0007 };
    for (i, word) in [op, 0xac82_0000, 0x03e0_0008, 0xafa2_000c]
        .into_iter()
        .enumerate()
    {
        n64::word(&mut rom, n64::BOOT + 4 * i, word);
    }
    Program::from_n64_bytes(rom).expect("admit N64")
}

#[test]
fn o32_writable_windows_exclude_both_lifts_and_their_delay_slots() -> Test {
    let base = o32(n64::HEADER_PC, false);
    let relocated = o32(n64::HEADER_PC + 0x100, true);
    let pc = n64::ENTRY + 0x100;
    let revised = relocated.apply_patch(patch(pc + 3, &[7], &[6]))?;
    let left = base.fr0_function(n64::ENTRY)?;
    let right = revised.fr0_function(pc)?;
    let pair = || left.compare_pinned(right);
    for (span, side) in [
        (ram(n64::ENTRY), "left"),
        (GuestSpan::new(u64::from(n64::HEADER_PC) + 15, ByteLen(1)), "left"),
        (ram(0xa000_420c), "left"),
        (ram(pc), "right"),
        (GuestSpan::new(pc + 15, ByteLen(1)), "right"),
        (ram(0xffff_ffff_a000_430c), "right"),
    ] {
        assert!(matches!(pair().ram(span).prepare(), Err(e)
            if e.to_string().contains(&format!("overlaps {side} decoded code"))));
    }
    // Adjacent boot RAM is data, not a blanket immutable executable span.
    pair().ram(ram(n64::ENTRY + 16)).ram(ram(pc + 16)).prepare()?;
    pair().ram(ram(0xa000_4210)).prepare()?;
    // Only the delay slot overlaps the default private stack, directly or via KSEG1.
    for header in [0x802f_fff4, 0xa02f_fff4] {
        let on_stack = o32(header, false);
        let entry = on_stack.fr0_function(0xffff_ffff_0000_0000 | u64::from(header))?;
        let overlap = left.compare_pinned(entry).prepare();
        assert!(matches!(overlap, Err(e) if e.to_string().contains("overlaps right decoded code")));
    }
    // The final four writable bytes are in KSEG1 at physical offset zero.
    let low = o32(0x8000_0000, false);
    let entry = low.fr0_function(0xffff_ffff_8000_0000)?;
    let overlap = left.compare_pinned(entry).ram(ram(0x9fff_fffc)).prepare();
    assert!(matches!(overlap, Err(e) if e.to_string().contains("overlaps right decoded code")));
    Ok(())
}

#[test]
fn o32_prepared_mmio_cannot_shadow_decoded_code() -> Test {
    use ir_sat::spec::{Byte, Region, RegionKind};
    use ir_sdk::compare::compare_prepared_pinned;

    let image = o32(n64::HEADER_PC, false);
    let entry = image.fr0_function(n64::ENTRY)?;
    let subject = AxiomSubject::pinned(image.image(), None, entry.address(), MxcsrPolicy::Checked)?;
    let mut prepared = build_pinned_comparison(&subject, &subject, None, None, &Default::default())?;
    prepared.contract.regions.push(Region::absolute(
        n64::ENTRY + 12,
        vec![Byte::fixed(0); 4],
        RegionKind::MmioWrite,
    )?);
    assert!(matches!(compare_prepared_pinned(&subject, &subject, &prepared, None),
        Err(e) if e.contains("overlaps left decoded code")));
    Ok(())
}

#[test]
fn o32_signed_pointers_delay_slot_and_fr_mode() -> Test {
    let base = o32(n64::HEADER_PC, false);
    let other = o32(n64::HEADER_PC, true);
    let revised = base.apply_patch(patch(n64::ENTRY + 3, &[7], &[6]))?;
    let ptr = 0xffff_ffff_8020_0000;
    let left = base.fr0_function(n64::ENTRY)?;
    let right = other.fr0_function(n64::ENTRY)?;
    no_machine_authority(&AxiomSubject::pinned(
        revised.image(),
        None,
        left.address(),
        MxcsrPolicy::Checked,
    )?);
    let patched_left = revised.fr0_function(n64::ENTRY)?
        .compare_pinned(left)
        .init_reg(MipsReg::A0, ptr)
        .ram(ram(ptr))
        .observe_mapped_ram()
        .prepare()?;
    assert!(patched_left.expected_contract().spec_constraints.contains("address_rule:MipsSignExtended32"));
    replay(patched_left.run()?.into_verdict());
    let q = || {
        left.compare_pinned(right)
            .init_reg(MipsReg::A0, ptr)
            .ram(ram(0x8020_0000))
    };
    let prepared = q()
        .observe_mapped_ram()
        .observe_callee_saved_gprs()
        .prepare()?;
    let meta = prepared.metadata();
    assert_eq!(meta.link_register, Some("$ra"));
    assert_eq!(meta.stack_size, 256 + 16);
    assert_eq!(meta.sp_entry % 8, 0);
    assert_eq!(meta.ram_spans, [(ptr, 8)]);
    let c = prepared.expected_contract();
    assert!(
        c.spec_constraints
            .contains("address_rule:MipsSignExtended32")
    );
    for r in [
        MipsReg::V0,
        MipsReg::S0,
        MipsReg::S7,
        MipsReg::FP,
        MipsReg::SP,
    ] {
        assert!(c.registers.contains(&r.id()));
    }
    assert!(!c.registers.contains(&MipsReg::GP.id()));
    equivalent(prepared);
    replay(
        left.compare_pinned(revised.fr0_function(n64::ENTRY)?)
            .init_reg(MipsReg::A0, ptr)
            .ram(ram(ptr))
            .observe_mapped_ram()
            .run()?
            .into_verdict(),
    );
    // The boot image's executable ranges admit FR0, not arbitrary ISA modes.
    let denied = base.fr1_function(n64::ENTRY)?
        .compare_pinned(other.fr1_function(n64::ENTRY)?)
        .init_reg(MipsReg::A0, ptr)
        .ram(ram(ptr))
        .prepare();
    assert!(matches!(denied, Err(err) if err.to_string().contains("FR0 only")));
    assert!(
        left.compare_pinned(other.fr1_function(n64::ENTRY)?)
            .prepare()
            .is_err()
    );
    for bad in [
        q().init_reg(MipsReg::RA, 0),
        q().init_reg(MipsReg::SP, 0),
        q().init_reg(MipsReg::ZERO, 1),
        q().ram(ram(0x7fff_fffc)),
        q().ram(ram(ptr)),
        q().ram(ram(0x1_8000_0000)),
    ] {
        assert!(bad.prepare().is_err());
    }
    Ok(())
}

#[test]
fn patched_digest_and_source_authority_are_not_interchangeable() -> Test {
    let pc = leaf::TEXT_BASE;
    let original = [0xb8, 7, 0, 0, 0]; // mov eax,7
    let base =
        Program::<Elf64>::from_elf_bytes(leaf::build_elf(&[(pc, "f", &[0xb8, 7, 0, 0, 0, 0xc3])]))?;
    let same = base.apply_patch(patch(pc, &original, &[0x8d, 0x47, 1, 0x90, 0x90]))?; // lea eax,[rdi+1]
    let bad = base.apply_patch(patch(pc + 1, &[7], &[9]))?;
    let f = base.function(pc)?;
    let g = same.function(pc)?;
    let prepared = f
        .compare_pinned(g)
        .init_reg(X86Reg::RDI, 6)
        .observe_callee_saved_gprs()
        .prepare()?;
    let expected = prepared.expected_contract();
    assert!(expected.subject_ids[0].contains(base.digest()));
    assert!(expected.subject_ids[1].contains(same.effective_digest()));
    let base_only = f
        .compare_pinned(f)
        .init_reg(X86Reg::RDI, 6)
        .observe_callee_saved_gprs()
        .prepare()?;
    let out = prepared.run()?;
    assert!(matches!(out.verdict(), CompareVerdict::Conditional(_)));
    assert!(
        out.verdict()
            .require_under(base_only.expected_contract())
            .is_err()
    );
    replay(
        g.compare_pinned(bad.function(pc)?)
            .init_reg(X86Reg::RDI, 6)
            .run()?
            .into_verdict(),
    );
    replay(bad.function(pc)?.compare_pinned(f).run()?.into_verdict());
    let policy = MxcsrPolicy::Checked;
    assert!(
        AxiomSubject::pinned(same.image(), Some(base.source_bytes()), g.address(), policy).is_err()
    );
    let mut forged = base.source_bytes().to_vec();
    forged[0x1001] ^= 1;
    assert!(AxiomSubject::pinned(base.image(), Some(&forged), f.address(), policy).is_err());
    let patched = AxiomSubject::pinned(same.image(), None, g.address(), policy)?;
    assert!(patched.program().machine_body().is_none());
    let win = win64(7, false);
    let win_entry = win.function(pe::IMAGE_BASE + u64::from(pe::ENTRY_RVA))?;
    let pe = AxiomSubject::pinned(
        win.image(),
        Some(win.source_bytes()),
        win_entry.address(),
        policy,
    )?;
    let opts = PinnedComparisonOptions::default();
    assert!(build_pinned_comparison(&patched, &pe, None, None, &opts).is_err());
    assert!(matches!(
        build_pinned_comparison(&patched, &patched, Some(Default::default()), None, &opts),
        Err(err) if err.contains("authenticated base ELF")
    ));
    assert!(
        AxiomSubject::pinned(
            win.image(),
            Some(base.source_bytes()),
            win_entry.address(),
            policy
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn n64_physical_alias_ram_and_edited_x86_contract_are_rejected() -> Test {
    use ir_sat::spec::{Byte, Region, RegionKind};
    use ir_sdk::compare::compare_prepared_pinned;

    // KSEG0/KSEG1 RAM-vs-RAM aliases must be rejected during preparation and sealing.
    let n64_img = o32(n64::HEADER_PC, false);
    let n64_fn = n64_img.fr0_function(n64::ENTRY)?;
    assert!(matches!(
        n64_fn
            .compare_pinned(n64_fn)
            .ram(ram(0x8020_0000))
            .ram(ram(0xa020_0000))
            .prepare(),
        Err(e) if e.to_string().contains("overlaps another --ram span")
    ));
    let n64_subject =
        AxiomSubject::pinned(n64_img.image(), None, n64_fn.address(), MxcsrPolicy::Checked)?;
    let mut n64_prepared =
        build_pinned_comparison(&n64_subject, &n64_subject, None, None, &Default::default())?;
    n64_prepared.contract.regions.push(Region::absolute(
        0xffff_ffff_8020_0000,
        vec![Byte::fixed(0); 4],
        RegionKind::Ram,
    )?);
    n64_prepared.contract.regions.push(Region::absolute(
        0xffff_ffff_a020_0000,
        vec![Byte::fixed(0); 4],
        RegionKind::Ram,
    )?);
    assert!(matches!(
        compare_prepared_pinned(&n64_subject, &n64_subject, &n64_prepared, None),
        Err(e) if e.contains("overlap physically")
    ));

    // Edited PE64 prepared contracts must still revalidate writable-code exclusion.
    let pe_img = win64(7, false);
    let pe_pc = pe::IMAGE_BASE + u64::from(pe::ENTRY_RVA);
    let pe_fn = pe_img.function(pe_pc)?;
    let pe_subject = AxiomSubject::pinned(
        pe_img.image(),
        Some(pe_img.source_bytes()),
        pe_fn.address(),
        MxcsrPolicy::Checked,
    )?;
    let mut pe_prepared =
        build_pinned_comparison(&pe_subject, &pe_subject, None, None, &Default::default())?;
    pe_prepared.contract.regions.push(Region::absolute(
        pe_pc,
        vec![Byte::fixed(0); 4],
        RegionKind::Ram,
    )?);
    assert!(matches!(
        compare_prepared_pinned(&pe_subject, &pe_subject, &pe_prepared, None),
        Err(e) if e.contains("overlaps left decoded code")
    ));
    Ok(())
}
