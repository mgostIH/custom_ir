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
