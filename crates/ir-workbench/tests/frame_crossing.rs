//! End-to-end checked frame-crossing matrix executed through `ir-workbench::frames`.

#[path = "support/frame_crossing.rs"]
mod machine;

use ir_analysis::{codeptr::flow::{self, Blocker}, frame::FrameContract};
use ir_core::ast::{BlockId, RegId};
use ir_index::{Completeness, whole::LeafVtables};
use ir_sat::receipt::{Refusal, frame::PreservationRefusal as Reject};
use ir_workbench::frames::{FrameDestination, resolve_frames};
use std::collections::{BTreeMap, BTreeSet};

// Two page-aligned sections, independently file aligned. No directory slots.
fn frame_image(f: &machine::Fixture, flags: u32, extent: u32) -> Vec<u8> {
    let mut file = vec![0; 0x600];
    file[..2].copy_from_slice(b"MZ");
    file[60] = 0x80;
    file[0x80..0x84].copy_from_slice(b"PE\0\0");
    for (offset, value) in [(0x84, 0x8664u16), (0x86, 2), (0x94, 0xf0), (0x96, 2), (0x98, 0x20b)] {
        file[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
    }
    file[0xb0..0xb8].copy_from_slice(&machine::IMAGE.to_le_bytes());
    for (offset, value) in [(0xb8, 4096u32), (0xbc, 512), (0xd0, 0x4000), (0xd4, 512)] {
        file[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
    }
    for (at, rva, size, raw, access) in [
        (0x188, 0x1000u32, 512, 512u32, 0x60000020),
        (0x1b0, 0x3000, extent, 1024, flags),
    ] {
        for (off, value) in [(8, size), (12, rva), (16, 512), (20, raw), (36, access)] {
            file[at + off..at + off + 4].copy_from_slice(&value.to_le_bytes());
        }
    }
    file[512..1024].copy_from_slice(&f.text);
    file
}

struct Scratch(std::path::PathBuf);
impl Scratch {
    fn new() -> std::io::Result<Self> {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("ir-wb-frame-{}-{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p)?;
        Ok(Self(p))
    }
    fn path(&self) -> &std::path::Path { &self.0 }
}
impl Drop for Scratch {
    fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
}

#[test]
fn checked_installed_return_matrix() -> Result<(), Box<dyn std::error::Error>> {
    use machine::{Fixture, HELPER, METHOD, OWNER, TABLE, Variant, at};
    let plain = Variant::default();
    let cases = [
        ("disjoint", plain, None),
        ("one byte overlap", Variant { earlier: true, ..plain }, Some(Reject::Overlap)),
        ("symbolic offset", Variant { symbolic: true, ..plain }, Some(Reject::UnknownActual)),
        ("unknown generation", Variant { unknown: true, ..plain }, Some(Reject::UnknownGeneration)),
        ("provider sp", Variant { bad_provider_sp: true, ..plain }, Some(Reject::UnknownGeneration)),
        ("factory sp", Variant { bad_factory_sp: true, ..plain }, Some(Reject::UnknownGeneration)),
        ("stack overlaps code", Variant { stack_in_image: true, ..plain }, Some(Reject::Stack)),
        ("short section", plain, Some(Reject::Extent)),
        ("read only", plain, Some(Reject::Extent)),
        ("executable data", plain, Some(Reject::Extent)),
        ("wrong actual", Variant { other_arg: true, ..plain }, Some(Reject::UnknownActual)),
        ("overwrite and restore", Variant { restore: true, ..plain }, Some(Reject::Overlap)),
        ("publication", Variant { publish: true, ..plain }, Some(Reject::Capture)),
        ("retirement", Variant { retire: true, ..plain }, Some(Reject::Retirement)),
        ("second call", Variant { second: true, ..plain }, Some(Reject::UnavailableProof)),
        ("wrong subject", plain, Some(Reject::UnavailableProof)),
        ("missing prefix", Variant { missing_prefix: true, ..plain }, None),
        ("conditional", Variant { conditional: true, ..plain }, Some(Reject::UnavailableProof)),
    ];
    for (name, v, rejection) in cases {
        let f = Fixture::new(v);
        let flags = match name {
            "read only" => 0x40000040,
            "executable data" => 0xe0000040,
            _ => 0xc0000040,
        };
        let mut file = frame_image(&f, flags, if name == "short section" { 8 } else { 16 });
        let mut programs = f.programs(&file, 512)?;
        let dir = Scratch::new()?;
        let plan = f.plan(dir.path(), &programs[&at(HELPER)])?;
        if name == "wrong subject" {
            file[512 + (HELPER - OWNER) as usize + 20] = 44;
            programs = f.programs(&file, 512)?;
        }
        if v.restore {
            // Final equality does not license a smaller trace footprint.
            let narrow = Fixture::new(plain).bound();
            assert_eq!(
                plan.byte_frame(at(HELPER), narrow)
                    .expect_err("temporary overwrite"),
                Refusal::Overlap
            );
        }
        let issue = plan.checked_frames(programs.values().cloned(), [(at(HELPER), f.bound())]);
        let frames = if name == "wrong subject" || v.conditional {
            assert_eq!(
                issue.err(),
                Some(if v.conditional {
                    Refusal::UnavailableProof
                } else {
                    Refusal::ImageMismatch
                })
            );
            plan.checked_frames(programs.values().cloned(), [])?
        } else {
            issue?
        };
        drop(dir); // Neither collection nor the read recheck can consult the package.
        let word = |pc: u64| {
            let n = usize::try_from(pc.checked_sub(TABLE)?).ok()?;
            Some(at(u64::from_le_bytes(*f.table.get(n..)?.first_chunk()?)))
        };
        let loader = LeafVtables {
            word: &word,
            leaf_end: &|_| None,
        };
        let retired = if v.retire {
            BTreeSet::from([at(HELPER)])
        } else {
            BTreeSet::new()
        };
        let basis = frames.pe_basis(&file)?;
        if name == "disjoint" {
            let forged = frame_image(&f, flags, 32);
            assert_eq!(frames.pe_basis(&forged).err(), Some(Refusal::ImageMismatch));
        }
        let resolve = |mode| resolve_frames(&basis, &[(TABLE, &f.table)], Some(loader), &retired, mode);
        assert!(
            resolve(FrameDestination::Persist)
                .expect_err("unsupported persistence")
                .contains("cannot represent checked crossing evidence")
        );
        let rows = resolve(FrameDestination::Transient)?;
        let row = rows
            .iter()
            .find(|r| r.owner == at(OWNER) && r.site == Some(at(f.dispatch).into()))
            .unwrap_or_else(|| panic!("{name}: no paired dispatch: {rows:?}"));
        eprintln!(
            "{name}: {:?} -> {:?}; {:?}",
            row.initial.blocker,
            row.remaining.as_ref().map(|l| l.blocker),
            row.metrics
        );
        if v.bad_factory_sp {
            // Recovery itself refuses this factory. Bypass nomination and
            // propose its exact coordinates to the kernel independently.
            use ir_sat::receipt::frame::{
                ActualBindings, ObjectIdentity, PreservationRequest, PreservationResult,
                ProtectedCell,
            };
            assert_eq!(row.initial.blocker, Blocker::UnresolvedReceiver);
            assert_eq!(row.metrics.examined, 0);
            let calls = |pc| {
                let p = &programs[&at(pc)];
                flow::collect(
                    p.original().function(),
                    &arch_common::abi::WIN64,
                    FrameContract::AbiPrivateLocals,
                    &p.machine_body().expect("mapped").provenance,
                    &|_, _| None,
                )
                .expect("machine flow")
            };
            let call = |body: &flow::Body, target| {
                BlockId(
                    body.blocks
                        .iter()
                        .position(|b| b.callee == Some(at(target)))
                        .expect("direct call") as u32,
                )
            };
            let owner = calls(OWNER);
            let factory = calls(machine::FACTORY);
            let generation = call(&factory, machine::ALLOC);
            let root = ObjectIdentity {
                owner: at(OWNER),
                definition: call(&owner, machine::FACTORY),
                register: RegId(0),
                factory: at(machine::FACTORY),
                generation,
                source: factory.blocks[generation.0 as usize]
                    .call_source
                    .expect("provider call"),
            };
            let site = call(&owner, HELPER);
            let helper = &owner.blocks[site.0 as usize];
            let result = frames.preserves(PreservationRequest {
                basis: &basis,
                protected: &[ProtectedCell {
                    root,
                    displacement: 0,
                    bytes: std::num::NonZeroU64::new(8).expect("word"),
                }],
                bindings: ActualBindings {
                    site,
                    source: helper.call_source.expect("helper call"),
                    target: at(HELPER),
                    arguments: &helper.arguments,
                },
            });
            assert!(
                matches!(result, PreservationResult::Refused(Reject::UnknownGeneration)),
                "{result:?}"
            );
        } else {
            assert_eq!(
                row.initial.blocker,
                Blocker::InterveningCallClobber,
                "{name}: {row:?}"
            );
        }
        if v.bad_factory_sp {
            assert_eq!(
                row.remaining.as_ref().map(|l| l.blocker),
                Some(Blocker::UnresolvedReceiver)
            );
        } else if let Some(reason) = rejection {
            assert_eq!(row.metrics.rejected, BTreeMap::from([(reason, 1)]), "{name}: {row:?}");
            assert_eq!(row.metrics.examined, 1 + usize::from(v.second));
            assert_eq!(row.metrics.discharged, usize::from(v.second));
            assert_eq!(
                row.remaining.as_ref().map(|l| l.blocker),
                Some(row.initial.blocker)
            );
        } else {
            assert_eq!((row.metrics.examined, row.metrics.discharged), (1, 1), "{name}: {row:?}");
        }
        if name == "disjoint" {
            assert_eq!(row.metrics.unlocked, 1, "{row:?}");
            assert_eq!(row.completeness, Completeness::Corroborated);
            let actual = f.execute(&programs)?;
            assert_eq!(actual, at(METHOD));
            assert!(row.targets.contains(&actual.into()));
            assert!(
                !row.provider
                    .as_ref()
                    .expect("installed provider")
                    .conditions
                    .observed_vptr_stability
            );
            assert!(row.remaining.is_none());
        } else {
            assert_eq!(row.metrics.unlocked, 0);
            assert!(row.targets.is_empty() && row.provider.is_none());
            assert_eq!(row.completeness, Completeness::Open);
            if v.missing_prefix {
                assert_eq!(
                    row.remaining.as_ref().map(|l| l.blocker),
                    Some(Blocker::UnvalidatedTablePrefix)
                );
            }
        }
    }
    Ok(())
}

fn synthetic_elf_image(
    kind: u16,
    segs: &[(u32, u32, u64, u64, u64, u64)],
    text: &[u8],
    text_off: usize,
    rw_off: usize,
    rw_data: &[u8],
    xnum_sh_info: Option<u32>,
) -> Vec<u8> {
    let min_len = (text_off + text.len()).max(rw_off + rw_data.len()).max(64 + segs.len() * 56 + 0x100);
    let mut file = vec![0u8; min_len];
    file[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    file[16..18].copy_from_slice(&kind.to_le_bytes());
    file[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    file[20..24].copy_from_slice(&1u32.to_le_bytes());
    file[24..32].copy_from_slice(&machine::OWNER.to_le_bytes());
    file[32..40].copy_from_slice(&64u64.to_le_bytes());
    file[52..54].copy_from_slice(&64u16.to_le_bytes());
    file[54..56].copy_from_slice(&56u16.to_le_bytes());
    let phnum = if xnum_sh_info.is_some() { ir_analysis::elf::PN_XNUM } else { segs.len() as u16 };
    file[56..58].copy_from_slice(&phnum.to_le_bytes());
    for (i, &(ty, flags, off, vaddr, filesz, memsz)) in segs.iter().enumerate() {
        let p = 64 + i * 56;
        file[p..p + 4].copy_from_slice(&ty.to_le_bytes());
        file[p + 4..p + 8].copy_from_slice(&flags.to_le_bytes());
        file[p + 8..p + 16].copy_from_slice(&off.to_le_bytes());
        file[p + 16..p + 24].copy_from_slice(&vaddr.to_le_bytes());
        file[p + 32..p + 40].copy_from_slice(&filesz.to_le_bytes());
        file[p + 40..p + 48].copy_from_slice(&memsz.to_le_bytes());
    }
    file[text_off..text_off + text.len()].copy_from_slice(text);
    if !rw_data.is_empty() {
        file[rw_off..rw_off + rw_data.len()].copy_from_slice(rw_data);
    }
    if let Some(sh_info) = xnum_sh_info {
        let shoff = file.len();
        file.resize(shoff + 136, 0);
        file[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
        file[58..60].copy_from_slice(&64u16.to_le_bytes());
        file[60..62].copy_from_slice(&2u16.to_le_bytes()); // sh0 + .shstrtab
        file[62..64].copy_from_slice(&1u16.to_le_bytes()); // e_shstrndx = 1
        file[shoff + 44..shoff + 48].copy_from_slice(&sh_info.to_le_bytes());
        let sh1 = shoff + 64;
        file[sh1 + 4..sh1 + 8].copy_from_slice(&3u32.to_le_bytes()); // SHT_STRTAB
        file[sh1 + 24..sh1 + 32].copy_from_slice(&((shoff + 128) as u64).to_le_bytes());
        file[sh1 + 32..sh1 + 40].copy_from_slice(&1u64.to_le_bytes());
    }
    file
}

#[test]
fn elf_basis_enforces_shared_geometry_and_strict_refusals() -> Result<(), Box<dyn std::error::Error>> {
    use ir_analysis::elf::{ET_DYN, ET_EXEC, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_RELRO, PT_LOAD};
    use ir_sat::receipt::{MachineKind, Program};

    let f = machine::Fixture::new(machine::Variant::default());
    let text_off = 0x1000usize;
    let rw_off = 0x2000usize;
    let rw_bytes = [0x11u8; 16];
    let make_frames = |file: &[u8], base: u64| -> Result<ir_sat::receipt::frame::CheckedFrames, Box<dyn std::error::Error>> {
        let pe_file = frame_image(&f, 0xc0000040, 16);
        let pe_programs = f.programs(&pe_file, 512)?;
        let dir = Scratch::new()?;
        let plan = f.plan(dir.path(), &pe_programs[&machine::at(machine::HELPER)])?;
        let code = &file[text_off..text_off + f.text.len()];
        let len = f.ranges[&machine::HELPER];
        let start_pc = machine::HELPER;
        let slice = &code[(start_pc - machine::OWNER) as usize..(start_pc - machine::OWNER) as usize + len];
        let windows: Vec<_> = arch_x86::instruction_starts(slice, start_pc).map(machine::at).collect();
        let prog = Program::mapped(
            MachineKind::X86SysVElf64,
            &arch_common::abi::SYSV,
            &arch_x86::assume_canonical_memory_and_control_targets(),
            start_pc,
            (file, base, slice),
            machine::at(start_pc),
            &windows,
        )?;
        Ok(plan.checked_frames([prog], [])?)
    };
    let make_frames_at_offset = |file: &[u8], base: u64, fake_file_off: usize| -> Result<ir_sat::receipt::frame::CheckedFrames, Box<dyn std::error::Error>> {
        let pe_file = frame_image(&f, 0xc0000040, 16);
        let pe_programs = f.programs(&pe_file, 512)?;
        let dir = Scratch::new()?;
        let plan = f.plan(dir.path(), &pe_programs[&machine::at(machine::HELPER)])?;
        let len = f.ranges[&machine::HELPER];
        let start_pc = machine::HELPER;
        let slice = &file[fake_file_off..fake_file_off + len];
        let windows: Vec<_> = arch_x86::instruction_starts(slice, start_pc).map(machine::at).collect();
        let prog = Program::mapped(
            MachineKind::X86SysVElf64,
            &arch_common::abi::SYSV,
            &arch_x86::assume_canonical_memory_and_control_targets(),
            start_pc,
            (file, base, slice),
            machine::at(start_pc),
            &windows,
        )?;
        Ok(plan.checked_frames([prog], [])?)
    };

    let base_segs = [
        (PT_LOAD, PF_R | PF_X, text_off as u64, machine::OWNER, f.text.len() as u64, f.text.len() as u64),
        (PT_LOAD, PF_R | PF_W, rw_off as u64, machine::OBJECT, 16, 16),
    ];
    let good = synthetic_elf_image(ET_EXEC, &base_segs, &f.text, text_off, rw_off, &rw_bytes, None);
    let frames = make_frames(&good, 0)?;
    let basis = frames.elf_basis(&good)?;
    let parsed = ir_analysis::elf::layout(&good, 0)?;
    let loaded = ir_image::elf::Executable::load(&good, None)?;
    assert_eq!(loaded.image(), (parsed.image_start, parsed.image_end));
    assert_eq!(basis.writable(), &[(machine::OBJECT, &rw_bytes[..])]);

    // Forged image bytes refused.
    let mut forged = good.clone();
    forged[rw_off] ^= 0xff;
    assert_eq!(frames.elf_basis(&forged).err(), Some(Refusal::ImageMismatch));

    // Forged file offset (helper slice placed at OWNER's file offset instead of HELPER's).
    let wrong_off = make_frames_at_offset(&good, 0, text_off)?;
    assert_eq!(wrong_off.elf_basis(&good).err(), Some(Refusal::MappingMismatch));

    // Writable executable segment (PF_R | PF_W | PF_X) refused as proof backing.
    let rwx_segs = [
        (PT_LOAD, PF_R | PF_W | PF_X, text_off as u64, machine::OWNER, f.text.len() as u64, f.text.len() as u64),
        (PT_LOAD, PF_R | PF_W, rw_off as u64, machine::OBJECT, 16, 16),
    ];
    let rwx = synthetic_elf_image(ET_EXEC, &rwx_segs, &f.text, text_off, rw_off, &rw_bytes, None);
    assert_eq!(make_frames(&rwx, 0)?.elf_basis(&rwx).err(), Some(Refusal::MappingMismatch));

    // BSS-only executable segment refused.
    let bss_segs = [
        (PT_LOAD, PF_R | PF_X, text_off as u64, machine::OWNER, 0, f.text.len() as u64),
        (PT_LOAD, PF_R | PF_W, rw_off as u64, machine::OBJECT, 16, 16),
    ];
    let bss = synthetic_elf_image(ET_EXEC, &bss_segs, &f.text, text_off, rw_off, &rw_bytes, None);
    assert_eq!(make_frames(&bss, 0)?.elf_basis(&bss).err(), Some(Refusal::MappingMismatch));

    // Sub-page PT_GNU_RELRO overlapping writable segment by 1 byte excludes writable via declared_relro.
    let subpage_relro_segs = [
        (PT_LOAD, PF_R | PF_X, text_off as u64, machine::OWNER, f.text.len() as u64, f.text.len() as u64),
        (PT_LOAD, PF_R | PF_W, rw_off as u64, machine::OBJECT, 16, 16),
        (PT_GNU_RELRO, PF_R, rw_off as u64, machine::OBJECT + 15, 1, 1),
    ];
    let subpage_relro = synthetic_elf_image(ET_EXEC, &subpage_relro_segs, &f.text, text_off, rw_off, &rw_bytes, None);
    let sub_layout = ir_analysis::elf::layout(&subpage_relro, 0)?;
    assert!(sub_layout.declared_relro.is_some() && sub_layout.relro.is_none());
    let sub_frames = make_frames(&subpage_relro, 0)?;
    let sub_basis = sub_frames.elf_basis(&subpage_relro)?;
    assert!(sub_basis.writable().is_empty(), "declared_relro overlap must exclude writable segment");

    // Same-page neighbor of PT_GNU_RELRO: unrounded declared_relro [OBJECT+16, OBJECT+0x1000)
    // does not touch [OBJECT, OBJECT+16), but relro_full_pages covers [OBJECT, OBJECT+0x1000).
    let same_page_relro_segs = [
        (PT_LOAD, PF_R | PF_X, text_off as u64, machine::OWNER, f.text.len() as u64, f.text.len() as u64),
        (PT_LOAD, PF_R | PF_W, rw_off as u64, machine::OBJECT, 16, 16),
        (PT_GNU_RELRO, PF_R, rw_off as u64, machine::OBJECT + 16, 0, 0x1000 - 16),
    ];
    let same_page_relro = synthetic_elf_image(ET_EXEC, &same_page_relro_segs, &f.text, text_off, rw_off, &rw_bytes, None);
    let sp_layout = ir_analysis::elf::layout(&same_page_relro, 0)?;
    assert!(
        sp_layout.declared_relro.is_some_and(|r| !r.overlaps(sp_layout.loads[1].geometry.virtual_span())),
        "fixture must not overlap unrounded declared_relro"
    );
    let sp_frames = make_frames(&same_page_relro, 0)?;
    let sp_basis = sp_frames.elf_basis(&same_page_relro)?;
    assert!(sp_basis.writable().is_empty(), "relro_full_pages overlap must exclude same-page neighbor");

    // Duplicate PT_GNU_RELRO refused.
    let dup_relro_segs = [
        (PT_LOAD, PF_R | PF_X, text_off as u64, machine::OWNER, f.text.len() as u64, f.text.len() as u64),
        (PT_LOAD, PF_R | PF_W, rw_off as u64, machine::OBJECT, 16, 16),
        (PT_GNU_RELRO, PF_R, rw_off as u64, machine::OBJECT, 8, 8),
        (PT_GNU_RELRO, PF_R, rw_off as u64 + 8, machine::OBJECT + 8, 8, 8),
    ];
    let dup_relro = synthetic_elf_image(ET_EXEC, &dup_relro_segs, &f.text, text_off, rw_off, &rw_bytes, None);
    assert_eq!(make_frames(&dup_relro, 0)?.elf_basis(&dup_relro).err(), Some(Refusal::MappingMismatch));

    // PT_DYNAMIC (even with zero memsz) suppresses trusted writable bytes.
    let dyn_segs = [
        (PT_LOAD, PF_R | PF_X, text_off as u64, machine::OWNER, f.text.len() as u64, f.text.len() as u64),
        (PT_LOAD, PF_R | PF_W, rw_off as u64, machine::OBJECT, 16, 16),
        (PT_DYNAMIC, PF_R | PF_W, rw_off as u64, machine::OBJECT, 0, 0),
    ];
    let dyn_elf = synthetic_elf_image(ET_EXEC, &dyn_segs, &f.text, text_off, rw_off, &rw_bytes, None);
    assert!(make_frames(&dyn_elf, 0)?.elf_basis(&dyn_elf)?.writable().is_empty());

    // PN_XNUM consistency: missing sh0 refused, valid sh0 accepted.
    let mut bad_xnum = good.clone();
    bad_xnum[56..58].copy_from_slice(&ir_analysis::elf::PN_XNUM.to_le_bytes());
    assert_eq!(make_frames(&bad_xnum, 0)?.elf_basis(&bad_xnum).err(), Some(Refusal::MappingMismatch));
    let good_xnum = synthetic_elf_image(ET_EXEC, &base_segs, &f.text, text_off, rw_off, &rw_bytes, Some(2));
    assert_eq!(make_frames(&good_xnum, 0)?.elf_basis(&good_xnum)?.writable(), &[(machine::OBJECT, &rw_bytes[..])]);

    // Valid-base PIE positive control plus unaligned and non-canonical PIE base refusals.
    let pie_segs = [
        (PT_LOAD, PF_R | PF_X, text_off as u64, 0x1000, f.text.len() as u64, f.text.len() as u64),
        (PT_LOAD, PF_R | PF_W, rw_off as u64, 0x3000, 16, 16),
    ];
    let pie = synthetic_elf_image(ET_DYN, &pie_segs, &f.text, text_off, rw_off, &rw_bytes, None);
    let helper_off = machine::HELPER - machine::OWNER;
    let helper_len = f.ranges[&machine::HELPER];
    let helper_slice = &pie[text_off + helper_off as usize..text_off + helper_off as usize + helper_len];
    let make_pie_frames = |pie_base: u64, start_pc: u64| -> Result<ir_sat::receipt::frame::CheckedFrames, Box<dyn std::error::Error>> {
        let windows: Vec<_> = arch_x86::instruction_starts(helper_slice, start_pc).map(machine::at).collect();
        let pe_file = frame_image(&f, 0xc0000040, 16);
        let pe_programs = f.programs(&pe_file, 512)?;
        let dir = Scratch::new()?;
        let plan = f.plan(dir.path(), &pe_programs[&machine::at(machine::HELPER)])?;
        let prog = Program::mapped(
            MachineKind::X86SysVElf64,
            &arch_common::abi::SYSV,
            &arch_x86::assume_canonical_memory_and_control_targets(),
            start_pc,
            (&pie, pie_base, helper_slice),
            machine::at(start_pc),
            &windows,
        )?;
        Ok(plan.checked_frames([prog], [])?)
    };
    let good_pie_base = 0x5555_5555_4000u64;
    let good_pie_frames = make_pie_frames(good_pie_base, good_pie_base + 0x1000 + helper_off)?;
    let good_pie_basis = good_pie_frames.elf_basis(&pie)?;
    assert_eq!(good_pie_basis.writable(), &[(good_pie_base + 0x3000, &rw_bytes[..])]);

    let unaligned_base = 0x5555_5555_4001u64;
    assert_eq!(
        make_pie_frames(unaligned_base, unaligned_base + 0x1000 + helper_off)?.elf_basis(&pie).err(),
        Some(Refusal::MappingMismatch)
    );
    let noncanon_base = 0xffff_7fff_ffff_f000u64;
    assert_eq!(
        make_pie_frames(noncanon_base, noncanon_base.wrapping_add(0x1000) + helper_off)?
            .elf_basis(&pie)
            .err(),
        Some(Refusal::MappingMismatch)
    );

    Ok(())
}
