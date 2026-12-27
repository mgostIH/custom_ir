//! End-to-end PE32+ indexing and inspection through the typed SDK.
#[path = "index_support/mod.rs"]
mod support;
use support::Build;

use ir_sdk::{
    ByteLen, Pe64, Program,
    index::{
        PlacementRequest,
        audit::{self, ArithmeticRequest, Audit},
        open_index, query,
    },
};
fn report(index: &str, request: Audit<'_>, limit: usize) -> Value {
    let mut session = open_index(index).expect("index");
    let report = audit::audit(&mut session, request, limit).expect("audit");
    let mut output = Vec::new();
    ir_index::display::write_address_json(&mut output, &report).expect("address JSON");
    serde_json::from_slice(&output).expect("report")
}

#[path = "../../ir-workbench/tests/support/frame_crossing.rs"]
mod frame_crossing;
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

#[test]
fn win64_bounded_writer_crossing() -> Result<(), Box<dyn Error>> {
    use frame_crossing::*;
    use ir_analysis::codeptr::flow::Blocker;
    use ir_core::ast::RegId;
    use ir_sat::receipt::{ByteSpan, frame::PreservationRefusal};
    use pe_fixture::{CODE, PeBuilder, READ_WRITE, RuntimeFunction, Unwind, file_offset};
    for earlier in [false, true] {
        let f = Fixture::new(Variant {
            earlier,
            ..Default::default()
        });
        let mut pe = PeBuilder::new(false);
        pe.base = IMAGE;
        pe.entry = ENTRY_RVA;
        pe.section(".text", 0x1000, 0x1000, CODE, f.text.clone());
        pe.section(".data", 0x3000, 16, READ_WRITE, vec![0; 16]);
        pe.dir64.extend([0x2000, 0x2008]);
        for (&pc, &len) in &f.ranges {
            let rva = (pc - IMAGE) as u32;
            pe.runtime_functions.push(RuntimeFunction {
                code: rva..rva + len as u32,
                unwind: Unwind::Info(&[1, 0, 0, 0]),
            });
        }
        let mut raw = pe.build();
        // PeBuilder reserves this .rdata prefix for optional loader metadata.
        let table = file_offset(&raw, 0x2000);
        raw[table..table + 16].copy_from_slice(&f.table);
        let programs = f.programs(&raw, file_offset(&raw, ENTRY_RVA))?;
        let dir = Scratch::new()?;
        let plan = f.plan(&dir.0, &programs[&at(HELPER)])?;
        let start = file_offset(&raw, (HELPER - IMAGE) as u32);
        let code = &raw[start..start + f.ranges[&HELPER]];
        let starts: Vec<_> = arch_x86::instruction_starts(code, HELPER).map(at).collect();
        let sysv = ir_sat::receipt::Program::mapped(
            ir_sat::receipt::MachineKind::X86SysVElf64,
            &arch_common::abi::SYSV,
            &arch_x86::assume_canonical_memory_and_control_targets(),
            HELPER,
            (&raw, IMAGE, code),
            at(HELPER),
            &starts,
        )?;
        assert_eq!(
            plan.checked_frames([sysv], [(at(HELPER), f.bound())]).err(),
            Some(ir_sat::receipt::Refusal::AbiMismatch)
        );
        let frames = plan.checked_frames(programs.values().cloned(), [(at(HELPER), f.bound())])?;
        drop(dir);
        let rows = ir_sdk::verify::resolve_pe_frames(&raw, &frames)?;
        let row = rows
            .iter()
            .find(|r| r.site == Some(at(f.dispatch).into()))
            .unwrap_or_else(|| panic!("{rows:?}"));
        assert_eq!(row.initial.blocker, Blocker::InterveningCallClobber);
        assert_eq!(row.metrics.examined, 1, "{row:?}");
        if earlier {
            assert_eq!(
                row.metrics.rejected.get(&PreservationRefusal::Overlap),
                Some(&1)
            );
            assert!(row.targets.is_empty());
            assert_eq!(
                row.remaining.as_ref().expect("overlap blocker").blocker,
                row.initial.blocker
            );
        } else {
            assert_eq!(row.metrics.unlocked, 1, "{row:?}");
            assert_eq!(row.completeness, ir_index::Completeness::Corroborated);
            let proof = &row.proofs[0];
            assert_eq!(proof.protected(), &[ByteSpan::absolute(OBJECT, 8)?]);
            let crossing = proof.crossing().expect("static machine crossing");
            assert_eq!(
                (crossing.source, crossing.key.entry, crossing.resume),
                (at(f.resume - 5), at(HELPER), at(f.resume))
            );
            assert_eq!(&*crossing.bindings, &[(RegId(1), 8)]);
            assert_eq!(crossing.writes.len(), 1);
            assert_eq!(
                crossing.writes[0],
                i128::from(OBJECT + 8)..i128::from(OBJECT + 16)
            );
            assert_eq!(
                (crossing.stack.displacement, crossing.stack.len.get()),
                (-48, 40)
            );
            assert_eq!(crossing.dependencies.len(), 1);
            assert_eq!(row.targets, vec![at(METHOD).into()]);
            assert!(row.targets.contains(&f.execute(&programs)?.into()));
            let provider = row.provider.as_ref().expect("installed provider");
            assert!(provider.installed.is_some() && !provider.conditions.observed_vptr_stability);
            assert!(row.remaining.is_none());
            eprintln!(
                "PE {:#x} call {:#x}->{:#x} resume {:#x}, dispatch {:#x}->{:#x}: {:?} -> {:?}; {:?}; {:?}",
                OWNER,
                crossing.source.pc,
                HELPER,
                crossing.resume.pc,
                f.dispatch,
                METHOD,
                row.initial.blocker,
                row.completeness,
                row.metrics,
                provider.conditions
            );
        }
    }
    Ok(())
}

use ir_index::IndirectReason;
use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

use ir_index::{EdgeKind, Index};
use pe_fixture::{ENTRY_RVA, FRAGMENT_RVA, IMAGE_BASE, PRIMARY_RVA, RELOC_RVA, fixture};
use serde_json::{Value, json};

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("custom-ir-pe-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => return Err(error),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn path_arg(path: &Path) -> &str {
    path.to_str().expect("UTF-8 test path")
}

fn transfer_index(
    dir: &Scratch,
    mut bytes: Vec<u8>,
    setup: &[u8],
    cell: u32,
    tail: bool,
) -> Result<Index, Box<dyn Error>> {
    let (image, index) = (dir.0.join("transfer.exe"), dir.0.join("transfer.index"));
    let at = pe_fixture::file_offset(&bytes, ENTRY_RVA);
    let mut code = setup.to_vec();
    code.extend([0xff, if tail { 0x25 } else { 0x15 }]);
    code.extend((cell - ENTRY_RVA - code.len() as u32 - 4).to_le_bytes());
    code.push(0xc3);
    bytes[at..at + code.len()].copy_from_slice(&code);
    fs::write(&image, bytes)?;
    Build::pe(path_arg(&image), path_arg(&index)).run();
    Ok(Index::read(fs::read(index)?.as_slice())?)
}

#[test]
fn guard_dispatch_is_a_loader_premise_not_a_direct_transfer() -> Result<(), Box<dyn Error>> {
    use ir_index::{Completeness, SiteKind};
    use pe_fixture::{CFG_SLOT_RVA, THUNK_RVA, file_offset};
    let dir = Scratch::new()?;
    for (flag, stub, target) in [
        (0x100u32, 0xe0, THUNK_RVA),
        (0, 0xe0, THUNK_RVA),
        (0x100, 0xe1, THUNK_RVA),
        (0x100, 0xe0, 0x9000),
    ] {
        let mut bytes = fixture(false);
        let flags = file_offset(&bytes, 0x2200 + 144);
        bytes[flags..flags + 4].copy_from_slice(&flag.to_le_bytes());
        let cell = file_offset(&bytes, CFG_SLOT_RVA);
        bytes[cell..cell + 8].copy_from_slice(&(IMAGE_BASE + u64::from(target)).to_le_bytes());
        let at = file_offset(&bytes, THUNK_RVA);
        bytes[at..at + 2].copy_from_slice(&[0xff, stub]);
        let valid = flag != 0 && stub == 0xe0 && target == THUNK_RVA;
        // Staging the same SSA word in R9 must not leave the loader cell
        // as the frontier. RAX still carries the payload (the incoming RCX).
        if valid {
            let mut setup = [
                0x48, 0x89, 0xc8, 0x4c, 0x8b, 0x0d, 0, 0, 0, 0, 0x41, 0xff, 0xd1,
            ];
            setup[6..10].copy_from_slice(&(CFG_SLOT_RVA - ENTRY_RVA - 10).to_le_bytes());
            let index = transfer_index(&dir, bytes.clone(), &setup, CFG_SLOT_RVA, true)?;
            let row = index
                .functions
                .iter()
                .find(|f| f.name == "entry_probe")
                .expect("entry");
            let loss = row
                .joined()
                .flow_losses
                .iter()
                .find(|l| l.source.is_some_and(|p| p.1 == row.entry.1 + 10))
                .expect("R9 call");
            assert_eq!(
                loss.receiver,
                Some(ir_index::LossReceiver::Entry(1)),
                "{loss:?}"
            );
            assert_ne!(loss.coordinate, Some(IMAGE_BASE + u64::from(CFG_SLOT_RVA)));
        }
        for tail in [false, true] {
            for dynamic in [false, true] {
                let setup = if dynamic {
                    vec![0x48, 0x89, 0xc8]
                } else {
                    let mut code = vec![0x48, 0x8d, 0x05];
                    code.extend((PRIMARY_RVA - ENTRY_RVA - 7).to_le_bytes());
                    code
                };
                let index = transfer_index(&dir, bytes.clone(), &setup, CFG_SLOT_RVA, tail)?;
                let row = index
                    .functions
                    .iter()
                    .find(|f| f.name == "entry_probe")
                    .expect("entry");
                let site = row
                    .joined()
                    .indirect_sites
                    .iter()
                    .flatten()
                    .find(|s| {
                        s.source.is_some_and(|p| {
                            p.1 == IMAGE_BASE + u64::from(ENTRY_RVA) + setup.len() as u64
                        })
                    })
                    .expect("guard transfer");
                assert_eq!(
                    site.kind,
                    if tail {
                        SiteKind::IndirectJump
                    } else {
                        SiteKind::ComputedCall
                    }
                );
                assert_eq!(
                    index
                        .header
                        .contracts
                        .iter()
                        .any(|c| c.contains("CFG dispatch slot 0x140002000")),
                    valid
                );
                if valid && !dynamic {
                    assert_eq!(site.completeness, Completeness::Corroborated, "{site:?}");
                    assert_eq!(
                        site.targets,
                        [ir_analysis::Pc(0, IMAGE_BASE + u64::from(PRIMARY_RVA))]
                    );
                    assert!(site.evidence.conditions.open_call_preservation);
                    if tail {
                        assert_eq!(
                            site.reason,
                            Some(IndirectReason::GuardDispatchRegisterForwarding)
                        );
                        let (image, cold, warm) = (
                            dir.0.join("transfer.exe"),
                            dir.0.join("cold.index"),
                            dir.0.join("warm.index"),
                        );
                        Build::pe(path_arg(&image), path_arg(&cold)).record().run();
                        Build::pe(path_arg(&image), path_arg(&warm))
                            .record()
                            .replay(path_arg(&cold))
                            .run();
                        assert!(
                            fs::read(cold)? == fs::read(warm)?,
                            "replay lost guard provenance"
                        );
                    }
                } else {
                    assert_eq!(site.completeness, Completeness::Open, "{site:?}");
                    if valid {
                        let loss = row
                            .joined()
                            .flow_losses
                            .iter()
                            .find(|l| l.source == site.source)
                            .expect("register frontier");
                        assert_eq!(
                            loss.receiver,
                            Some(ir_index::LossReceiver::Entry(1)),
                            "{loss:?}"
                        );
                        assert_ne!(loss.coordinate, Some(IMAGE_BASE + u64::from(CFG_SLOT_RVA)));
                    } else {
                        assert_eq!(site.location, Some(IMAGE_BASE + u64::from(CFG_SLOT_RVA)));
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn mutable_callback_initializer_requires_an_exact_eager_import_thunk() -> Result<(), Box<dyn Error>>
{
    use ir_index::Completeness;
    use pe_fixture::{
        DELAY_IAT_RVA, ORDINAL_IAT_RVA, RELOCATED_POINTER_RVA, THUNK_RVA, file_offset,
    };
    let dir = Scratch::new()?;
    for (word, opcode, slot) in [
        (THUNK_RVA, 0x25, ORDINAL_IAT_RVA),
        (0, 0x25, ORDINAL_IAT_RVA),
        (THUNK_RVA, 0x15, ORDINAL_IAT_RVA),
        (THUNK_RVA, 0x25, DELAY_IAT_RVA),
        (THUNK_RVA, 0x25, 0x2080),
    ] {
        let mut bytes = fixture(true);
        let at = file_offset(&bytes, RELOCATED_POINTER_RVA);
        let initial = if word == 0 {
            0
        } else {
            IMAGE_BASE + u64::from(word)
        };
        bytes[at..at + 8].copy_from_slice(&initial.to_le_bytes());
        let stub = file_offset(&bytes, THUNK_RVA);
        bytes[stub + 1] = opcode;
        bytes[stub + 2..stub + 6].copy_from_slice(&(slot - THUNK_RVA - 6).to_le_bytes());
        // The last variant writes R8 to [RCX+RDX*8]. An unresolved
        // registration can override the word, not erase its initial value.
        for (tail, setup) in [
            (false, &[][..]),
            (true, &[]),
            (false, &[0x4c, 0x89, 0x04, 0xd1]),
        ] {
            let index = transfer_index(&dir, bytes.clone(), setup, RELOCATED_POINTER_RVA, tail)?;
            let row = index
                .functions
                .iter()
                .find(|f| f.name == "entry_probe")
                .expect("entry");
            let site = row
                .joined()
                .indirect_sites
                .iter()
                .flatten()
                .find(|s| s.source == Some(ir_analysis::Pc(0, row.entry.1 + setup.len() as u64)))
                .expect("callback");
            if word != 0 && opcode == 0x25 && slot == ORDINAL_IAT_RVA {
                let binding = index
                    .objects
                    .iter()
                    .find(|o| o.name == "fixture-b.dll!#17")
                    .expect("binding");
                assert_eq!(site.targets, [ir_analysis::Pc(0, binding.base)], "{site:?}");
                assert_eq!(site.completeness, Completeness::Corroborated);
                assert!(site.evidence.conditions.initial_data_section);
                assert!(site.evidence.writer_accounting.is_none());
                assert!(
                    row.joined()
                        .calls
                        .iter()
                        .any(|c| c.target.1 == binding.base
                            && c.kind == EdgeKind::IndirectInitialData)
                );
            } else {
                assert_eq!(site.completeness, Completeness::Open, "{site:?}");
                assert!(site.targets.is_empty());
            }
        }
    }
    Ok(())
}

#[test]
fn branch_proof_does_not_assume_synthetic_import_alignment() -> Result<(), Box<dyn Error>> {
    let scratch = Scratch::new()?;
    let image = scratch.0.join("conditional.exe");
    let index = scratch.0.join("conditional.index");
    let mut bytes = fixture(false);
    let at = pe_fixture::file_offset(&bytes, ENTRY_RVA);
    // Load the imported pointer; return 0 or 1 according to its low bit.
    let mut body = [
        0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xa8, 1, 0x74, 6, 0xb8, 1, 0, 0, 0, 0xc3, 0x31, 0xc0, 0xc3,
    ];
    body[3..7].copy_from_slice(&(pe_fixture::NAMED_IAT_RVA - ENTRY_RVA - 7).to_le_bytes());
    bytes[at..at + body.len()].copy_from_slice(&body);
    fs::write(&image, bytes)?;
    let (image, index) = (path_arg(&image), path_arg(&index));
    Build::pe(image, index).run();
    let p = Program::<Pe64>::open_pe(image)?;
    let r = report(
        index,
        Audit::Arithmetic {
            image: p.image(),
            request: ArithmeticRequest {
                functions: &["entry_probe".into()],
                max_ticks: None,
                per_function_ticks: None,
                max_functions: None,
                divisions_only: false,
                include_trap_guards: false,
            },
        },
        100,
    );
    assert_eq!(r["checked_branches"], 1, "{r}");
    assert_eq!(r["dead_edges"], json!([]), "{r}");
    Ok(())
}

#[test]
fn pe_indexes_direct_and_thunk_iat_calls_and_callee_free_argument_writes()
-> Result<(), Box<dyn Error>> {
    let scratch = Scratch::new()?;
    let image = scratch.0.join("fixture.exe");
    let first = scratch.0.join("first.index");
    let second = scratch.0.join("second.index");
    fs::write(&image, fixture(true))?;
    let image = path_arg(&image);
    let first = path_arg(&first);
    Build::pe(image, first).run();
    Build::pe(image, &second).jobs(2).run();
    let bytes = fs::read(first)?;
    assert_eq!(
        bytes,
        fs::read(second)?,
        "parallel and serial PE index must be byte-identical"
    );

    let index = Index::read(bytes.as_slice())?;
    assert_eq!(index.header.semantic_contract.isa, "x86");
    assert_eq!(index.header.semantic_contract.abi, "win64");
    let entry = index
        .functions
        .iter()
        .find(|row| row.name == "entry_probe")
        .expect("named entry row");
    assert_eq!(entry.entry.1, IMAGE_BASE + u64::from(ENTRY_RVA));
    assert!(entry.failure().is_none(), "{entry:?}");
    assert_eq!(entry.joined().calls.len(), 2, "{entry:?}");
    let query = support::query(first, "--callees", Some("entry_probe"));
    let targets =
        [("fixture-a.dll!Acquire", 8), ("fixture-b.dll!#17", 14)].map(|(name, offset)| {
            let label = index
                .objects
                .iter()
                .find(|label| label.name == name)
                .expect("import label");
            assert_eq!(label.size, 0);
            assert!(label.base >= IMAGE_BASE + u64::from(RELOC_RVA) + 0x1000);
            assert!(!index.functions.iter().any(|row| row.entry.1 == label.base));
            let edge = entry
                .joined()
                .calls
                .iter()
                .find(|edge| edge.source.1 == entry.entry.1 + offset)
                .expect("call at the instruction PC");
            assert_eq!(edge.kind, EdgeKind::DirectExternal);
            assert_eq!(edge.target.1, label.base);
            assert!(
                query.contains(&format!(
                    "direct external (proved target, unavailable body) -> {name}@"
                )),
                "{query}"
            );
            edge.target
        });
    assert_ne!(targets[0], targets[1]);
    let runtime = scratch.0.join("thunk.trace");
    fs::write(&runtime, json!({"trace_version":2,"image_sha1":index.header.semantic_contract.sha1,"module_base":IMAGE_BASE,
        "records":[{"kind":"call_sample","site_rva":ENTRY_RVA+14,"callee_rva":pe_fixture::THUNK_RVA,"regs":{"rcx":0}}]}).to_string())?;
    let audit = support::audit(first, &runtime);
    assert_eq!(audit["counts"]["matched_closed"], 1, "{audit}");
    assert_eq!(audit["counts"]["discrepancies"], 0);

    // The ordinal-only export jumps to its own chained fragment, where it
    // writes to the first Win64 argument and returns without any callee.
    let writer = index
        .functions
        .iter()
        .find(|row| row.entry.1 == IMAGE_BASE + u64::from(PRIMARY_RVA))
        .expect("ordinal export row");
    assert!(
        writer.failure().is_none() && !writer.machine().effects.unknown_call,
        "{writer:?}"
    );
    assert!(
        !writer
            .joined()
            .calls
            .iter()
            .any(|edge| matches!(edge.kind, EdgeKind::Direct | EdgeKind::DirectExternal))
    );
    assert!(
        !index
            .functions
            .iter()
            .any(|row| row.entry.1 == IMAGE_BASE + u64::from(FRAGMENT_RVA))
    );
    assert_eq!(writer.local().unlisted.entry, [0, 1], "{writer:?}");
    let rcx = arch_common::abi::WIN64.args[0].0;
    let field = writer
        .out_writes()
        .iter()
        .find(|field| (field.register, field.offset, field.bits) == (rcx, 8, 8))
        .expect("byte write through the first Win64 argument");
    let value = field.value.as_ref().expect("known field payload");
    assert_eq!(value.unsigned, (42, 42));
    Ok(())
}

#[test]
fn pe_declared_imports_model_effects_and_stop_noreturn_continuations() -> Result<(), Box<dyn Error>>
{
    use pe_fixture::{
        CODE, ImportModule, ImportSymbol, NAMED_IAT_RVA, PeBuilder, READ_WRITE,
        RELOCATED_POINTER_RVA,
    };

    let scratch = Scratch::new()?;
    let image = scratch.0.join("call.exe");
    let mut fixture = PeBuilder::new(false);
    fixture.entry = ENTRY_RVA;
    fixture.imports = vec![ImportModule {
        name: "Fixture.DLL",
        symbols: &[ImportSymbol::Name("Acquire")],
    }];
    let caller = [
        0x48, 0x83, 0xec, 0x28, // sub rsp, 40
        0xff, 0x15, 0xf6, 0x10, 0, 0, // call qword [rip+0x10f6] (IAT)
        0xc6, 0x05, 0xef, 0x1f, 0, 0, 0x2a, // mov byte [rip+0x1fef], 42 (data)
        0x48, 0x83, 0xc4, 0x28, // add rsp, 40
        0xc3, // ret
    ];
    assert_eq!(ENTRY_RVA + 10 + 0x10f6, NAMED_IAT_RVA);
    assert_eq!(ENTRY_RVA + 17 + 0x1fef, RELOCATED_POINTER_RVA);
    fixture.section(".text", ENTRY_RVA, 0x200, CODE, caller.to_vec());
    fixture.section(".data", RELOCATED_POINTER_RVA, 0x200, READ_WRITE, vec![0]);
    fs::write(&image, fixture.build())?;

    let file = scratch.0.join("call.index");
    let index = |project: Option<&Path>| {
        let b = Build::pe(&image, &file);
        if let Some(path) = project {
            b.project(path).run()
        } else {
            b.run()
        }
    };
    let entry = IMAGE_BASE + u64::from(ENTRY_RVA);
    let data = IMAGE_BASE + u64::from(RELOCATED_POINTER_RVA);
    let caller = |index: &Index| {
        index
            .functions
            .iter()
            .find(|row| row.entry.1 == entry)
            .expect("caller row")
            .clone()
    };
    let touches_data = |row: &ir_index::PublishedSummary| {
        row.local()
            .accesses
            .iter()
            .any(|access| access.base == data && access.write)
    };
    let baseline = index(None);
    let row = caller(&baseline);
    assert!(
        row.failure().is_none() && !row.machine().declared,
        "{row:?}"
    );
    assert!(
        row.machine().effects.unknown_call
            && row.machine().effects.unknown_read
            && row.machine().effects.unknown_write,
        "{row:?}"
    );
    let import = baseline
        .objects
        .iter()
        .find(|obj| obj.name == "fixture.dll!Acquire")
        .expect("import label");
    assert_eq!(import.size, 0);

    let project = scratch.0.join("project");
    fs::create_dir_all(project.join("facts"))?;
    fs::write(project.join("manifest.json"), json!({
        "version": 1, "sha1": baseline.header.semantic_contract.sha1, "isa": baseline.header.semantic_contract.isa, "abi": baseline.header.semantic_contract.abi,
        "load_base": baseline.header.semantic_contract.placement.load_base(), "contracts": ["declared-callee-contracts"],
    }).to_string())?;
    for noreturn in [false, true] {
        fs::write(project.join("facts/contracts.jsonl"), json!({
            "address": [0, import.base], "evidence": "test assumes no memory access, and return iff stated",
            "reads": [], "writes": if noreturn { vec![] } else { vec![0] },
            "must_write": if noreturn { vec![] } else { vec![0] },
            "memory_reads": "none", "memory_writes": "none", "noreturn": noreturn,
        }).to_string())?;
        let declared = index(Some(&project));
        let row = caller(&declared);
        assert!(
            row.failure().is_none() && row.machine().declared && !row.joined().declared_here,
            "{row:?}"
        );
        assert!(
            !row.machine().effects.unknown_call
                && !row.machine().effects.unknown_read
                && !row.machine().effects.unknown_write,
            "{row:?}"
        );
        assert_eq!(touches_data(&row), !noreturn, "{row:?}");
        assert!(
            declared
                .functions
                .iter()
                .any(|callee| callee.entry.1 == import.base && callee.joined().declared_here)
        );
    }
    let query = support::query(&file, "--function", Some(&format!("{entry:#x}")));
    assert!(query.contains("declared-contract"), "{query}");
    Ok(())
}

#[test]
fn pe_relocation_rejects_an_absolute_project_before_symbol_resolution() -> Result<(), Box<dyn Error>>
{
    let scratch = Scratch::new()?;
    let image = scratch.0.join("relocated.exe");
    let bytes = fixture(false);
    let sha = ir_image::hex_digest(arch_common::image_sha1(&bytes));
    fs::write(&image, bytes)?;
    fs::write(
        scratch.0.join("manifest.json"),
        json!({"version":1,"sha1":sha,"isa":"x86","abi":"win64",
        "load_base":IMAGE_BASE,"contracts":["declared-callee-contracts"]})
        .to_string(),
    )?;
    Build::pe(&image, scratch.0.join("ok.index"))
        .project(&scratch.0)
        .run();
    Build::pe(&image, scratch.0.join("wrong.index"))
        .project(&scratch.0)
        .base(0x180000000)
        .refused("placement mismatch");
    Ok(())
}

#[test]
fn pe_check_and_inspect_share_the_loader_and_reject_mismatched_index_contracts()
-> Result<(), Box<dyn Error>> {
    let scratch = Scratch::new()?;
    let image = scratch.0.join("fixture.exe");
    let index = scratch.0.join("fixture.index");
    fs::write(&image, fixture(false))?;
    let image = path_arg(&image);
    let index = path_arg(&index);
    let b = Build::pe(image, index).run();
    let p = Program::<Pe64>::open_pe(image)?;
    let contract = &b.header.semantic_contract;
    let identity = ir_workbench::workspace::Identity::image(p.image());
    identity.check_executable(contract, ir_sdk::MxcsrPolicy::Checked)?;
    assert!(
        identity
            .check_executable(contract, ir_sdk::MxcsrPolicy::DefaultControlsAtOpSites)
            .expect_err("invalid mxcsr")
            .contains("assume_default_mxcsr")
    );
    let base = 0x180000000;
    let r = Program::<Pe64>::from_pe_bytes_at(fs::read(image)?, PlacementRequest::at(base))?;
    let error = ir_workbench::workspace::Identity::image(r.image())
        .check_executable(contract, ir_sdk::MxcsrPolicy::Checked)
        .expect_err("stale");
    assert!(
        error.contains("load_base:") && error.contains("0x180000000"),
        "{error}"
    );
    assert_eq!(p.digest(), r.digest());
    assert_eq!(
        r.function_by_name("entry_probe")?.pc(),
        base + u64::from(ENTRY_RVA)
    );
    assert_ne!(
        p.function_by_name("entry_probe")?.pc(),
        r.function_by_name("entry_probe")?.pc()
    );
    Ok(())
}

#[test]
fn stripped_win64_vtables_require_stores_leaf_bodies_and_matching_receivers()
-> Result<(), Box<dyn Error>> {
    use ir_index::Completeness;
    use pe_fixture::{CODE, PeBuilder, READ_ONLY, RELOCATED_POINTER_RVA, RuntimeFunction, Unwind};

    const TABLE: u32 = RELOCATED_POINTER_RVA;
    const MEMBERS: [u32; 4] = [0x1100, 0x1120, 0x1140, 0x1160];
    const OTHER_MEMBER: u32 = 0x1180;
    const LOCAL: u32 = 0x11a0;
    const FORWARDER: u32 = 0x11d0;
    const HELPER: u32 = 0x11e0;
    const ZERO: u32 = 0x1200;
    const GETTER: u32 = 0x1220;
    const TAIL: u32 = 0x1240;
    const OTHER: u32 = 0x1260;
    const UNSTORED: u32 = 0x1280;
    const MID: u32 = 0x12a2;
    const BAD: u32 = 0x12c0;
    const STACK: u32 = 0x12e0;
    const NONVOLATILE: u32 = 0x1300;
    const BEYOND_BAD: u32 = 0x1320;
    const CALLBACK: u32 = 0x1340;
    const MERGED: u32 = 0x1360;
    const MUTATING: u32 = 0x13a0;
    const MUTATING_HELPER: u32 = 0x13c0;
    const CATALOG_CALLER: u32 = 0x13e0;
    const OFFSET_HELPER: u32 = 0x1420;
    const INTERIOR_EXPORT: u32 = OTHER_MEMBER + 5;
    const DATA: u32 = TABLE + 0x300;
    let va = |rva| IMAGE_BASE + u64::from(rva);
    let mut image = PeBuilder::new(false);
    image.entry = ENTRY_RVA;
    let mut text = vec![0xcc; 0x440];
    let mut put = |at: u32, body: &[u8]| {
        let start = (at - ENTRY_RVA) as usize;
        text[start..start + body.len()].copy_from_slice(body);
        at + body.len() as u32
    };
    let mut data = vec![0; 0x400];
    let mut table = |n, words: &[u32], relocated| {
        let base = TABLE + n * 0x40;
        for (i, &word) in words.iter().enumerate() {
            let rva = base + 8 * i as u32;
            let start = (rva - TABLE) as usize;
            data[start..start + 8].copy_from_slice(&va(word).to_le_bytes());
            if relocated {
                image.dir64.push(rva);
            }
        }
        base
    };
    let main = table(
        0,
        &[
            MEMBERS[0], MEMBERS[1], MEMBERS[2], ZERO, GETTER, TAIL, FORWARDER,
        ],
        true,
    );
    let other = table(
        1,
        &[
            OTHER_MEMBER,
            MEMBERS[3],
            OTHER_MEMBER,
            OTHER,
            MERGED,
            MUTATING,
        ],
        true,
    );
    let conflicting = table(2, &[INTERIOR_EXPORT, MEMBERS[3], OTHER_MEMBER, ZERO], true);
    table(3, &[OTHER_MEMBER, UNSTORED], true);
    let invalid = [DATA, MID, BAD, STACK, NONVOLATILE].map(|rva| [OTHER_MEMBER, rva, BEYOND_BAD]);
    let invalid = invalid
        .iter()
        .enumerate()
        .map(|(i, words)| table(4 + i as u32, words, true))
        .collect::<Vec<_>>();
    let no_relocations = table(9, &[OTHER_MEMBER, UNSTORED], false);
    // This store at +8 cannot corroborate a member dispatching through +0.
    let callbacks = table(10, &[OFFSET_HELPER, CALLBACK], true);
    data[(DATA - TABLE) as usize..(DATA - TABLE) as usize + 3].copy_from_slice(&[0x33, 0xc0, 0xc3]);
    let store = |at: u32, destination: u32, displacement: u8| {
        let offset = (i64::from(destination) - i64::from(at + 7)) as i32;
        let mut body = vec![0x48, 0x8d, 0x05]; // lea rax,[rip+table]
        body.extend(offset.to_le_bytes());
        body.extend([0x48, 0x89, 0x41, displacement]); // mov [rcx+disp],rax
        body
    };
    let mut pdata = |start, end, unwind| {
        image.runtime_functions.push(RuntimeFunction {
            code: start..end,
            unwind: Unwind::Info(unwind),
        })
    };
    for (n, base) in [main, other, conflicting, no_relocations, callbacks]
        .into_iter()
        .chain(invalid)
        .enumerate()
    {
        let at = ENTRY_RVA + 16 * n as u32;
        let mut body = store(at, base, if base == callbacks { 8 } else { 0 });
        body.push(0xc3);
        pdata(at, put(at, &body), &[1, 0, 0, 0]);
    }
    let dispatch = |offset| [0x48, 0x8b, 0x01, 0xff, 0x50, offset]; // mov rax,[rcx]; call [rax+slot]
    for (&at, offset) in MEMBERS.iter().zip([24, 32, 40, 24]) {
        let mut body = vec![0x48, 0x83, 0xec, 0x28];
        if at == MEMBERS[1] {
            // Both paths retain the incoming receiver; distinct register
            // writes keep the join present in the canonical body.
            body.extend([
                0x85, 0xd2, 0x74, 5, 0x41, 0xff, 0xc0, 0xeb, 3, 0x41, 0xff, 0xc1,
            ]);
        }
        body.extend(dispatch(offset));
        body.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]);
        pdata(at, put(at, &body), &[1, 4, 1, 0, 4, 0x42, 0, 0]);
    }
    // This function is not itself a member; it calls through the vptr just
    // installed at the adjusted subobject receiver.
    let mut body = vec![0x48, 0x83, 0xec, 0x28];
    body.extend(store(LOCAL + 4, main, 8));
    body.extend([0x48, 0x83, 0xc1, 8]);
    body.extend(dispatch(24));
    body.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]);
    pdata(LOCAL, put(LOCAL, &body), &[1, 4, 1, 0, 4, 0x42, 0, 0]);
    pdata(
        OTHER_MEMBER,
        put(OTHER_MEMBER, &[0x89, 0xc8, 0x90, 0x90, 0x90, 0xc3]),
        &[1, 0, 0, 0],
    ); // eax = ecx
    image.exports.push(pe_fixture::Export {
        name: Some("inside"),
        ordinal: 1,
        target: pe_fixture::ExportTarget::Code(INTERIOR_EXPORT),
    });
    let direct = |at, callee, mut body: Vec<u8>| {
        let next = at + body.len() as u32 + 5;
        body.push(0xe8);
        body.extend((callee as i32 - next as i32).to_le_bytes());
        body.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]);
        body
    };
    let prologue = [0x48, 0x83, 0xec, 0x28];
    let unwind = [1, 4, 1, 0, 4, 0x42, 0, 0];
    let forwarder = direct(FORWARDER, HELPER, prologue.to_vec());
    pdata(FORWARDER, put(FORWARDER, &forwarder), &unwind);
    let mut helper = vec![0x48, 0x83, 0xec, 0x28];
    helper.extend(dispatch(24));
    helper.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]);
    pdata(HELPER, put(HELPER, &helper), &[1, 4, 1, 0, 4, 0x42, 0, 0]);
    pdata(OFFSET_HELPER, put(OFFSET_HELPER, &helper), &unwind);

    // The incoming RCX survives, but neither branch leaves its incoming vptr.
    let mut merged = vec![0x48, 0x83, 0xec, 0x28, 0x85, 0xd2, 0x74, 13]; // sub rsp,40; test edx,edx; jz
    merged.extend(store(MERGED + 8, main, 0));
    merged.extend([0xeb, 11]);
    merged.extend(store(MERGED + 21, conflicting, 0));
    merged.extend(dispatch(24));
    merged.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]);
    pdata(MERGED, put(MERGED, &merged), &[1, 4, 1, 0, 4, 0x42, 0, 0]);

    // A real vptr write before a call is not mistaken for its return push.
    let mut mutating = prologue.to_vec();
    mutating.extend(store(MUTATING + 4, main, 0));
    let mutating = direct(MUTATING, MUTATING_HELPER, mutating);
    pdata(MUTATING, put(MUTATING, &mutating), &unwind);
    pdata(
        MUTATING_HELPER,
        put(MUTATING_HELPER, &helper),
        &[1, 4, 1, 0, 4, 0x42, 0, 0],
    );

    // This catalog caller discards the result; the separate leaf tail does not.
    let mut caller = vec![0x48, 0x83, 0xec, 0x28, 0xb9, 7, 0, 0, 0, 0xe8]; // ecx = 7
    caller.extend((OTHER_MEMBER as i32 - (CATALOG_CALLER + 14) as i32).to_le_bytes());
    caller.extend([0x31, 0xc0, 0x48, 0x83, 0xc4, 0x28, 0xc3]);
    pdata(
        CATALOG_CALLER,
        put(CATALOG_CALLER, &caller),
        &[1, 4, 1, 0, 4, 0x42, 0, 0],
    );
    put(ZERO, &[0x33, 0xc0, 0xc3]);
    put(GETTER, &[0x8b, 0x41, 8, 0xc3]);
    let mut tail = vec![0xe9];
    tail.extend(((i64::from(OTHER_MEMBER) - i64::from(TAIL + 5)) as i32).to_le_bytes());
    put(TAIL, &tail);
    // An absolute out-of-map read in a structural leaf must use the same
    // loader admission as its primary catalog, even on a warm build.
    put(OTHER, &[0x8b, 0x04, 0x25, 0x00, 0x10, 0x00, 0x00, 0xc3]);
    for rva in [UNSTORED, BEYOND_BAD, CALLBACK] {
        put(rva, &[0xb0, 1, 0xc3]);
    }
    put(MID - 2, &[0xb8, 0, 0x33, 0xc0, 0xc3, 0xc3]); // interior decodes as xor eax,eax; ret
    put(BAD, &[0x0f, 0x0b]); // UD2
    put(
        STACK,
        &[0x48, 0x83, 0xec, 0x28, 0x48, 0x83, 0xc4, 0x28, 0xc3],
    );
    put(NONVOLATILE, &[0x31, 0xdb, 0xc3]); // xor ebx,ebx; ret
    image.section(".text", ENTRY_RVA, text.len() as u32, CODE, text);
    image.section(".vtbl", TABLE, data.len() as u32, READ_ONLY, data);

    let scratch = Scratch::new()?;
    let exe = scratch.0.join("leaf.exe");
    fs::write(&exe, image.build())?;
    let profile = scratch.0.join("profile.json");
    let run = |jobs: &str| {
        let output = scratch.0.join(format!("j{jobs}.index"));
        Build::pe(&exe, &output)
            .jobs(jobs.parse().expect("jobs"))
            .profile(&profile)
            .run();
        fs::read(output)
    };
    let bytes = run("1")?;
    for jobs in ["4", "8", "12"] {
        assert_eq!(bytes, run(jobs)?, "index j1 != j{jobs}");
    }
    let index = Index::read(bytes.as_slice())?;
    let row = |rva| index.functions.iter().find(|f| f.entry.1 == va(rva));
    assert!(
        row(OTHER)
            .expect("structural leaf")
            .joined()
            .direct_globals
            .reads
            .contains(&ir_index::GlobalSpan::UnknownGlobal)
    );
    for (rva, extent) in [(ZERO, 3), (GETTER, 4), (TAIL, 5), (OTHER, 8)] {
        let leaf = row(rva).expect("recovered independent leaf row");
        assert!(
            leaf.failure().is_none() && !leaf.local().unmodeled,
            "{leaf:?}"
        );
        assert!(
            leaf.diagnostics()
                .iter()
                .any(|d| d.starts_with("pe-leaf-vtable:")
                    && d.ends_with(&format!("body-end={:#x}", va(rva + extent))))
        );
    }
    for rva in [
        UNSTORED,
        DATA,
        MID,
        BAD,
        STACK,
        NONVOLATILE,
        BEYOND_BAD,
        CALLBACK,
    ] {
        assert!(row(rva).is_none(), "must not admit {rva:#x}");
    }
    for (owner, target, slot) in [
        (MEMBERS[0], ZERO, 24),
        (MEMBERS[1], GETTER, 32),
        (MEMBERS[2], TAIL, 40),
        (LOCAL, ZERO, 24),
        (HELPER, ZERO, 24),
    ] {
        let caller = row(owner).expect("pdata caller");
        assert!(
            !caller
                .diagnostics()
                .iter()
                .any(|d| d.starts_with("pe-leaf-vtable:"))
        );
        let dispatch = caller
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .find(|s| s.evidence.slot.is_some())
            .expect("dispatch site");
        assert_eq!(
            dispatch.completeness,
            Completeness::Corroborated,
            "{dispatch:?}"
        );
        assert_eq!(
            dispatch.targets.iter().map(|pc| pc.1).collect::<Vec<_>>(),
            [va(target)]
        );
        assert_eq!(dispatch.evidence.writers[0].base, va(main + slot));
    }
    assert!(
        row(HELPER)
            .expect("direct helper")
            .diagnostics()
            .iter()
            .any(|d| d.starts_with("pe-vtable-receiver-forward:")
                && d.ends_with(&format!(
                    "member={:#x} call={:#x}",
                    va(FORWARDER),
                    va(FORWARDER + 4)
                )))
    );
    assert!(
        row(INTERIOR_EXPORT).is_some_and(|r| r.failure().is_none()),
        "interior catalog export missing"
    );
    let ambiguous = row(MEMBERS[3]).expect("shared caller");
    let site = ambiguous
        .joined()
        .indirect_sites
        .iter()
        .flatten()
        .find(|s| s.evidence.slot.is_some())
        .expect("dispatch site");
    // Both validated tables contain this method. Their distinct targets are
    // positive witnesses, not a closed receiver family.
    assert_eq!(site.completeness, Completeness::Corroborated, "{site:?}");
    assert_eq!(
        site.targets.iter().map(|pc| pc.1).collect::<Vec<_>>(),
        [va(ZERO), va(OTHER)]
    );
    let trace = scratch.0.join("alternate.json");
    fs::write(
        &trace,
        serde_json::to_vec(&serde_json::json!({
            "trace_version": 1, "image_sha1": index.header.semantic_contract.sha1, "module_base": IMAGE_BASE,
            "records": [{"kind":"edge", "src_rva": site.source.expect("dispatch source").1 - IMAGE_BASE,
                         "dst_rva": GETTER, "edge_kind":"indirect_call", "count":1}]
        }))?,
    )?;
    let audit = support::audit(scratch.0.join("j1.index"), &trace);
    assert_eq!(audit["counts"]["newly_witnessed_open"], 1);
    assert_eq!(audit["counts"]["discrepancies"], 0);
    // Both branches install a table selecting ZERO. The forwarding caller
    // also replaces its incoming vptr: OTHER must not leak through either.
    for rva in [MERGED, MUTATING_HELPER] {
        let owner = row(rva).expect("catalog dispatch");
        let slot = owner
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .find(|s| s.evidence.slot.is_some())
            .expect("indirect slot");
        assert_eq!(slot.completeness, Completeness::Corroborated, "{slot:?}");
        assert_eq!(
            slot.targets.iter().map(|pc| pc.1).collect::<Vec<_>>(),
            [va(ZERO)]
        );
    }

    let (catalog, catalog_profile) = (
        scratch.0.join("catalog.index"),
        scratch.0.join("catalog-profile.json"),
    );
    Build::pe(path_arg(&exe), path_arg(&catalog))
        .cap(100)
        .profile(path_arg(&catalog_profile))
        .run();
    let catalog = Index::read(fs::read(catalog)?.as_slice())?;
    for limited in &catalog.functions {
        if let Some(full) = index.functions.iter().find(|f| f.entry == limited.entry) {
            assert_eq!(
                limited.joined().method_slots,
                full.joined().method_slots,
                "admission changed at {}",
                limited.entry
            );
        }
    }
    let project = scratch.0.join("restricted");
    fs::create_dir(&project)?;
    fs::write(
        project.join("manifest.json"),
        serde_json::to_vec(&serde_json::json!({
            "version":1, "sha1":index.header.semantic_contract.sha1,"isa":"x86","abi":"win64","load_base":IMAGE_BASE,
            "memory":[{"kind":"immutable","start":va(ENTRY_RVA),"end":va(ENTRY_RVA)+16}]
        }))?,
    )?;
    let restricted = scratch.0.join("restricted.index");
    Build::pe(path_arg(&exe), path_arg(&restricted))
        .project(path_arg(&project))
        .run();
    let restricted = Index::read(fs::read(restricted)?.as_slice())?;
    assert!(
        restricted
            .functions
            .iter()
            .all(|f| f.joined().method_slots.is_empty())
    );
    let callee = catalog
        .functions
        .iter()
        .find(|f| f.entry.1 == va(OTHER_MEMBER))
        .expect("catalog callee");
    assert!(callee.joined().caller_dead.contains(&0), "{callee:?}");
    assert!(
        callee
            .joined()
            .caller_ranges
            .as_ref()
            .is_some_and(|r| r.sites == 1 && r.registers.iter().any(|f| f.unsigned == (7, 7)))
    );
    let merged = row(OTHER_MEMBER).expect("merged callee");
    assert!(merged.joined().caller_dead.is_empty() && merged.joined().caller_arguments_incomplete);
    assert!(
        merged
            .joined()
            .caller_arguments
            .iter()
            .any(|a| a.sites == 2 && a.constants == [7] && a.value.is_none())
    );
    let cold = scratch.0.join("cold.index");
    let warm = scratch.0.join("warm.index");
    Build::pe(path_arg(&exe), path_arg(&cold)).record().run();
    Build::pe(path_arg(&exe), path_arg(&warm))
        .record()
        .replay(path_arg(&cold))
        .jobs(12)
        .run();
    let cold = fs::read(cold)?;
    let warm = fs::read(warm)?;
    assert_eq!(cold, warm);
    for bytes in [&cold, &warm] {
        assert_eq!(
            Index::read(bytes.as_slice())?
                .functions
                .iter()
                .find(|f| f.entry == merged.entry),
            Some(merged)
        );
    }
    let callers = support::query(
        scratch.0.join("j1.index"),
        "--callers",
        Some(&format!("{:#x}", va(OTHER_MEMBER))),
    );
    assert!(
        callers.contains(&format!("{:#x}/ctx0 via", va(TAIL)))
            && !callers.contains("caller-dead outputs"),
        "{callers}"
    );

    let profile: Value = serde_json::from_slice(&fs::read(profile)?)?;
    let run = &profile["run"];
    let catalog_profile: Value = serde_json::from_slice(&fs::read(catalog_profile)?)?;
    let catalog_sccs = catalog_profile["run"]["reanalyzed_sccs"]
        .as_u64()
        .expect("catalog SCCs");
    let leaves = index.functions.len() - catalog.functions.len();
    assert_eq!(run["reanalyzed_sccs"], catalog_sccs + leaves as u64);
    let failed = index
        .functions
        .iter()
        .filter(|row| row.failure().is_some())
        .count();
    assert_eq!(run["analyzed_functions"], index.functions.len() - failed);
    assert_eq!(run["failed_functions"], failed);
    assert_eq!(
        run["functions"].as_array().expect("profile rows").len(),
        index.functions.len()
    );
    Ok(())
}

#[test]
fn v19_pe_names_references_previews_and_paired_calls_survive_parallel_and_reuse()
-> Result<(), Box<dyn Error>> {
    use pe_fixture::{
        CODE, Export, ExportTarget, ImportModule, ImportSymbol, NAMED_IAT_RVA, PeBuilder,
        READ_ONLY, READ_WRITE,
    };

    const DLL: &str = "synthetic.dll";
    const MANGLED: &str = "?create@Sprite@Ui@@SAPEAV12@XZ";
    const TABLE_PAGE: u32 = 0x6000;
    const TABLE: u32 = TABLE_PAGE + 8;
    const LOCATOR: u32 = TABLE_PAGE + 64;
    const DATA: u32 = 0x3000;
    let va = |rva| IMAGE_BASE + u64::from(rva);
    let address = |rva| format!("{:#x}", va(rva));
    let scratch = Scratch::new()?;
    let source = scratch.0.join("client.exe");
    let mut image = PeBuilder::new(false);
    image.entry = ENTRY_RVA;
    image.exports.push(Export {
        ordinal: 1,
        name: Some("constructor"),
        target: ExportTarget::Code(ENTRY_RVA),
    });
    image.imports.push(ImportModule {
        name: DLL,
        symbols: &[ImportSymbol::Name(MANGLED)],
    });
    image.dir64.extend([TABLE - 8, TABLE]);
    let mut caller = vec![0x48, 0x83, 0xec, 0x28]; // sub rsp, 40
    let rip_op = |prefix: &[u8], target: u32, caller: &mut Vec<u8>| {
        caller.extend_from_slice(prefix);
        let next = ENTRY_RVA + caller.len() as u32 + 4;
        caller.extend_from_slice(&target.wrapping_sub(next).to_le_bytes());
    };
    rip_op(&[0x48, 0x8d, 0x0d], TABLE, &mut caller); // lea rcx, [rip + table]
    caller.extend_from_slice(&[0xba, 7, 0, 0, 0]); // mov edx, 7
    rip_op(&[0xff, 0x15], NAMED_IAT_RVA, &mut caller);
    rip_op(&[0x48, 0x8d, 0x0d], DATA + 0x20, &mut caller);
    caller.extend_from_slice(&[0xba, 9, 0, 0, 0]);
    rip_op(&[0xff, 0x15], NAMED_IAT_RVA, &mut caller);
    rip_op(&[0xf3, 0x0f, 0x58, 0x05], DATA + 0x60, &mut caller); // addss xmm0, [rip + data]
    rip_op(&[0x48, 0x8d, 0x05], DATA + 0x60, &mut caller); // distinct address materialization
    caller.extend_from_slice(&[0x48, 0x83, 0xc4, 0x28, 0xc3]); // add rsp, 40; ret
    image.section(".text", ENTRY_RVA, 0x200, CODE, caller);
    let mut table = vec![0; 0x110];
    table[..8].copy_from_slice(&va(LOCATOR).to_le_bytes());
    table[8..16].copy_from_slice(&va(ENTRY_RVA).to_le_bytes());
    table[64..68].copy_from_slice(&1u32.to_le_bytes());
    table[76..80].copy_from_slice(&DATA.to_le_bytes());
    table[80..84].copy_from_slice(&(TABLE_PAGE + 96).to_le_bytes());
    table[84..88].copy_from_slice(&LOCATOR.to_le_bytes());
    for (off, word) in [
        (104, 1u32),
        (108, TABLE_PAGE + 112),
        (112, TABLE_PAGE + 120),
        (120, DATA),
    ] {
        table[off..off + 4].copy_from_slice(&word.to_le_bytes());
    }
    table[0x100..0x106].copy_from_slice(b"hello\0");
    image.section(".vtbl", TABLE_PAGE, 0x200, READ_ONLY, table);
    let mut data = vec![0; 0x64];
    data[16..32].copy_from_slice(b".?AVPlayLayer@@\0");
    data[0x20..0x26].copy_from_slice(&[b'H', 0, 0xe9, 0, 0, 0]);
    data[0x60..0x64].copy_from_slice(&1.5f32.to_le_bytes());
    image.section(".data", DATA, 0x200, READ_WRITE, data);
    fs::write(&source, image.build())?;

    let library = scratch.0.join(DLL);
    let library_index = scratch.0.join("library.index");
    let mut dll = PeBuilder::new(true);
    dll.module_name = DLL;
    dll.exports.push(Export {
        ordinal: 1,
        name: Some(MANGLED),
        target: ExportTarget::Code(ENTRY_RVA),
    });
    dll.section(
        ".text",
        ENTRY_RVA,
        0x200,
        CODE,
        vec![0x48, 0x89, 0xc8, 0xc3],
    ); // mov rax, rcx; ret
    fs::write(&library, dll.build())?;
    Build::pe(path_arg(&library), path_arg(&library_index))
        .exports()
        .mxcsr()
        .run();
    let link = format!("{DLL}={}", path_arg(&library_index));
    let build = |path: &Path| Build::pe(&source, path).mxcsr().record();
    let serial = scratch.0.join("serial.index");
    build(&serial).jobs(1).run();
    let bytes = fs::read(&serial)?;
    for jobs in [4, 8, 12] {
        let path = scratch.0.join(format!("jobs-{jobs}.index"));
        build(&path).jobs(jobs).run();
        assert_eq!(fs::read(path)?, bytes, "jobs {jobs}");
    }
    let reused = scratch.0.join("reused.index");
    let profile = scratch.0.join("reused-profile.json");
    build(&reused)
        .replay(&serial)
        .jobs(8)
        .profile(&profile)
        .run();
    assert_eq!(fs::read(&reused)?, bytes);
    let replay: Value = serde_json::from_slice(&fs::read(profile)?)?;
    assert!(
        replay["run"]["reused_sccs"]
            .as_u64()
            .is_some_and(|count| count > 0)
    );
    let linked = scratch.0.join("linked.index");
    build(&linked).link(&link).run();

    let raw = format!("{DLL}!{MANGLED}");
    let read = Index::read(bytes.as_slice())?;
    let row = read
        .functions
        .iter()
        .find(|row| row.name == "constructor")
        .expect("constructor row");
    assert!(
        row.local()
            .accesses
            .iter()
            .any(|access| access.base.wrapping_add_signed(access.offset) == va(DATA + 0x60))
    );
    let distinct: Vec<_> = row
        .local()
        .data_refs
        .iter()
        .filter(|reference| reference.addr == va(DATA + 0x60))
        .map(|reference| reference.source.map(|pc| pc.1))
        .collect();
    assert!(
        !distinct.is_empty() && !distinct.contains(&Some(va(ENTRY_RVA + 40))),
        "{distinct:x?}"
    );
    let p = Program::<Pe64>::open_pe(&source)?;
    for index in [&serial, &linked] {
        let load_bound = index == &linked;
        let index = path_arg(index);
        let run = |flag: &str, selector: Option<&str>| support::query(index, flag, selector);
        let query_json = |flag: &str, selector: &str| {
            let mut session = open_index(index).expect("index");
            let mut out = Vec::new();
            session
                .query_json(flag, Some(selector), &mut out)
                .expect("query");
            String::from_utf8(out).expect("json")
        };
        let find = run("--find", Some("Sprite::create"));
        assert!(
            find.contains(&raw) && find.contains("[PE]") && !find.contains("[ELF]"),
            "{find}"
        );
        let found: Value = serde_json::from_str(&query_json("--find", "Sprite::create"))?;
        assert_eq!(found["objects"][0]["id"], raw);
        assert_eq!(found["objects"][0]["display"], "Ui::Sprite::create");
        assert_eq!(found["objects"][0]["provenance"], "pe_import");
        for flag in ["--callers", "--who-touches"] {
            let demangled = run(flag, Some("Sprite::create"));
            assert_eq!(run(flag, Some(&raw)), demangled);
            assert!(demangled.contains("constructor"), "{demangled}");
        }
        let rtti: Value = serde_json::from_str(&query_json("--find", "PlayLayer"))?;
        assert_eq!(rtti["objects"][0]["base"], va(TABLE));
        assert_eq!(rtti["objects"][0]["provenance"], "rtti");
        assert!(run("--find", Some("PlayLayer")).contains("[RTTI]"));
        assert!(run("--who-touches", Some("PlayLayer")).contains("constructor"));
        let refs: Value = serde_json::from_str(&query_json("--xrefs", "PlayLayer"))?;
        let refs = refs["references"].as_array().expect("references");
        assert!(
            refs.iter()
                .any(|r| r["kind"] == "operand" && r["function_name"] == "constructor")
        );
        assert_eq!(
            refs.iter()
                .any(|r| r["kind"] == "call_argument_value" && r["function_name"] == "constructor"),
            !load_bound
        );
        let scalar: Value = serde_json::from_str(&query_json("--xrefs", "7"))?;
        assert_eq!(scalar["references"], json!([]));
        let witnesses: Value = serde_json::from_str(&query_json("--xrefs", &address(DATA + 0x60)))?;
        let witnesses = witnesses["references"].as_array().expect("references");
        assert!(witnesses.iter().any(|r| r["kind"] == "read"
            && r["source"] == json!([arch_common::registers::x86::LONG.0, va(ENTRY_RVA + 40)])));
        assert!(witnesses.iter().any(|r| r["kind"] == "operand"
            && r["source"] != json!([arch_common::registers::x86::LONG.0, va(ENTRY_RVA + 40)])));
        let from: Value = serde_json::from_str(&query_json("--refs-from", "constructor"))?;
        let data = from["references"].as_array().expect("referenced data");
        assert!(data.iter().any(|r| r["address"] == va(TABLE)
            && r["label"].as_str().is_some_and(|s| s.contains("PlayLayer"))));
        assert!(!data.iter().any(|r| r["address"] == 7 || r["address"] == 9));
        let calls: Value = serde_json::from_str(&query_json("--call-sites", "Sprite::create"))?;
        let calls = calls["call_sites"].as_array().expect("call sites");
        assert_eq!(calls.len(), 2);
        for (row, (rva, arg, call_pc)) in calls.iter().zip([(TABLE, 7, 16), (DATA + 0x20, 9, 34)]) {
            assert_eq!(
                row["call_pc"],
                json!([arch_common::registers::x86::LONG.0, va(ENTRY_RVA + call_pc)])
            );
            let args = row["args"].as_array().expect("call arguments");
            // Binding a summary changes the concrete transfer. Keep both
            // static sites but publish no scalar facts about their arguments.
            if load_bound {
                assert!(args.is_empty(), "{row}");
                continue;
            }
            let constant = |reg| {
                args.iter()
                    .find(|arg| arg["register"] == reg)
                    .expect("argument register")["value"]["v"]
                    .clone()
            };
            assert_eq!(constant(arch_common::abi::WIN64.args[0].0), va(rva));
            assert_eq!(constant(arch_common::abi::WIN64.args[1].0), arg);
        }
        let field = format!("{}..{}", address(DATA + 0x60), address(DATA + 0x64));
        let mut session = open_index(index)?;
        let mut out = Vec::new();
        query::execute(
            &mut session,
            query::QueryRequest::GlobalStruct {
                selector: field,
                offset: None,
                reads_only: false,
                writes_only: false,
                include_possible: false,
                selector_breakdown: false,
                witness_limit: None,
            },
            query::Resources {
                image: Some(p.image()),
                format: query::Format::Json,
                ..Default::default()
            },
            &mut out,
        )?;
        let layout: Value = serde_json::from_slice(&out)?;
        assert_eq!(layout["initial-image-bytes"]["immutable"], false);
        assert_eq!(layout["initial-image-bytes"]["section"], ".data");
        assert_eq!(layout["initial-image-bytes"]["hex"], "0000c03f");
        assert_eq!(layout["fields"][0]["type_hints"], json!(["f32"]));
        assert_eq!(run("--top-globals", None), run("--top-globals", Some("20")));
    }
    for (rva, length, section, encoding, content, immutable) in [
        (TABLE_PAGE + 0x100, "6", ".vtbl", "utf8", "hello", true),
        (DATA + 0x20, "6", ".data", "utf16le", "Hé", false),
    ] {
        let preview =
            serde_json::to_value(p.read_bytes_at(va(rva), ByteLen::new(length.parse()?))?)?;
        assert_eq!(preview["section"], section);
        assert_eq!(preview[encoding], content);
        assert_eq!(preview["immutable"], immutable);
    }
    for (rva, length) in [
        (0x8000, "64"),
        (TABLE_PAGE + 0x1ff, "2"),
        (DATA, "4097"),
        (DATA, "0"),
    ] {
        assert!(
            p.read_bytes_at(va(rva), ByteLen::new(length.parse()?))
                .is_err()
        );
    }
    Ok(())
}

#[test]
fn pe_store_slice_reports_the_lifted_store() -> Result<(), Box<dyn Error>> {
    let scratch = Scratch::new()?;
    let image = scratch.0.join("fixture.exe");
    fs::write(&image, fixture(true))?;
    let p = Program::<Pe64>::open_pe(&image)?;
    let entry = IMAGE_BASE + u64::from(PRIMARY_RVA);
    let f = p.function(entry)?.lift(ir_sdk::LiftDiscipline::Numeric)?;
    let body = f.function()?;
    let (b, i) = body
        .blocks
        .iter()
        .enumerate()
        .find_map(|(b, bb)| {
            bb.insts
                .iter()
                .position(|op| matches!(op.op, ir_core::ast::Op::WriteMem { .. }))
                .map(|i| (b, i))
        })
        .ok_or("missing store")?;
    let slice = f.slice(ir_sdk::SliceDirection::Backward, &format!("site:bb{b}:{i}"))?;
    assert!(slice.sites.contains(&format!("bb{b}:{i}")));
    assert!(f.ir_listing()?.text.contains("42:bv8"));
    assert_eq!(f.entry().pc, entry);
    Ok(())
}

#[test]
fn pe_program_covers_chained_pdata_leaves_and_refuses_foreign_jumps() -> Result<(), Box<dyn Error>>
{
    use pe_fixture::{CODE, Export, ExportTarget, PeBuilder, RuntimeFunction, Unwind};
    let scratch = Scratch::new()?;

    // 1. Chained .pdata primary proves cleanly; chained fragment root is refused.
    let chained = scratch.0.join("chained.exe");
    let raw_chained = fixture(true);
    fs::write(&chained, &raw_chained)?;
    use ir_core::ast::{Bits, Endian, RegId, Width};
    use ir_sat::spec::{
        BinaryExit, Byte, ByteSpan, Contract, MemoryWord, Output, Region, RegionKind, Source,
        WordInit,
    };
    let mut next = 0u32;
    let mut check =
        |p: &Program<Pe64>, addr: u64, spec: &str, c: Contract| -> Result<(), Box<dyn Error>> {
            next += 1;
            let f = p.function(addr)?;
            let checked = f
                .verification(ir_core::text::parse(spec).map_err(|e| e.to_string())?, c)
                .publish(&scratch.0.join(format!("proof-{next}")))
                .map_err(|e| e.to_string())?;
            assert!(checked.scope().is_closed_total());
            Ok(())
        };
    let word = |a| Bits::from_u64(Width::B64, a);
    let id = Contract {
        registers: [(
            RegId(1),
            WordInit::Range {
                lo: word(0),
                hi: word(0xffffffff),
            },
        )]
        .into(),
        spec_args: vec![Source::Register(RegId(1))],
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
        binary_exit: BinaryExit::MachineReturn,
        ..Default::default()
    };
    let id_spec = "fn @id(%x:bv64) -> bv64 {entry: ret %x}";
    let writer = Contract {
        registers: [
            (RegId(1), WordInit::Fixed(word(0x9000))),
            (RegId(4), WordInit::Fixed(word(0x7ff8))),
        ]
        .into(),
        regions: vec![
            Region::absolute(0x7ff8, vec![Byte::ANY; 8], RegionKind::Ram)?,
            Region::absolute(0x9000, vec![Byte::ANY; 16], RegionKind::Ram)?,
        ],
        outputs: vec![(
            Output::Memory(MemoryWord {
                span: ByteSpan::absolute(0x9008, 1)?,
                endian: Endian::Little,
            }),
            Output::Return(0),
        )],
        binary_exit: BinaryExit::MachineReturn,
        ..Default::default()
    };
    let write_spec = "fn @write42() -> bv8 {entry: ret 42:bv8}";
    let p = Program::<Pe64>::open_pe(&chained)?;
    check(
        &p,
        IMAGE_BASE + u64::from(PRIMARY_RVA),
        write_spec,
        writer.clone(),
    )?;
    let error = check(&p, IMAGE_BASE + u64::from(FRAGMENT_RVA), write_spec, writer)
        .expect_err("fragment")
        .to_string();
    assert!(error.contains("chained .pdata fragment"), "{error}");

    // 2. .pdata-less exported leaf succeeds identically via --entry and --symbol;
    //    foreign tail jump into another .pdata owner is refused cleanly.
    let mut builder = PeBuilder::new(true);
    builder.entry = 0x1000;
    // 0x1000: mov eax, ecx; ret (no .pdata entry)
    // 0x1010: jmp 0x1020 (owned by 0x1010, jumps into foreign .pdata owner 0x1020)
    // 0x1020: mov eax, 7; ret (owned by 0x1020)
    let mut text = vec![0xcc; 0x30];
    text[0x00..0x03].copy_from_slice(&[0x89, 0xc8, 0xc3]);
    text[0x10..0x12].copy_from_slice(&[0xeb, 0x0e]);
    text[0x20..0x26].copy_from_slice(&[0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]);
    builder.section(".text", 0x1000, 0x1000, CODE, text);
    builder.exports.push(Export {
        name: Some("leaf_id"),
        ordinal: 1,
        target: ExportTarget::Code(0x1000),
    });
    builder.runtime_functions.push(RuntimeFunction {
        code: 0x1010..0x1012,
        unwind: Unwind::Info(&[1, 0, 0, 0]),
    });
    builder.runtime_functions.push(RuntimeFunction {
        code: 0x1020..0x1026,
        unwind: Unwind::Info(&[1, 0, 0, 0]),
    });
    let leaf_pe = scratch.0.join("leaf.dll");
    fs::write(&leaf_pe, builder.build())?;
    let p = Program::<Pe64>::open_pe(&leaf_pe)?;
    let entry = IMAGE_BASE + 0x1000;
    check(&p, entry, id_spec, id.clone())?;
    let name = p.function_by_name("leaf_id")?.pc();
    assert_eq!(entry, name);
    check(&p, name, id_spec, id.clone())?;
    let tail_err = check(&p, IMAGE_BASE + 0x1010, id_spec, id.clone())
        .expect_err("foreign tail")
        .to_string();
    assert!(
        tail_err.contains(".pdata owner")
            && tail_err.contains(&format!("{:#x}", IMAGE_BASE + 0x1020)),
        "{tail_err}"
    );

    // 3. Import-slot guard: an eager IAT slot inside an executable section is allowed
    //    to load, must not break unrelated leaf functions in the same section, and must
    //    reject an instruction overlapping the slot via decode_admitted.
    let mut iat_builder = PeBuilder::new(true);
    iat_builder.imports.push(pe_fixture::ImportModule {
        name: "external.dll",
        symbols: &[pe_fixture::ImportSymbol::Name("visit")],
    });
    let mut iat_text = vec![0xcc; 0x40];
    iat_text[0x00..0x03].copy_from_slice(&[0x89, 0xc8, 0xc3]); // unrelated leaf: mov eax, ecx; ret
    iat_text[0x1e..0x20].copy_from_slice(&[0x48, 0xb8]); // mov rax, imm64 overlapping IAT at 0x20
    iat_text[0x20..0x30].fill(0); // eager IAT slot + terminator
    iat_builder.section(".text", ENTRY_RVA, iat_text.len() as u32, CODE, iat_text);
    let mut iat_raw = iat_builder.build();
    const DIRECTORIES: usize = 0x98 + 112;
    const IMPORT_DIR: usize = 1;
    const IAT_DIR: usize = 12;
    let import_rva = u32::from_le_bytes(
        iat_raw[DIRECTORIES + IMPORT_DIR * 8..DIRECTORIES + IMPORT_DIR * 8 + 4].try_into()?,
    );
    let descriptor = pe_fixture::file_offset(&iat_raw, import_rva);
    let slot_rva = ENTRY_RVA + 0x20;
    for off in [descriptor + 16, DIRECTORIES + IAT_DIR * 8] {
        iat_raw[off..off + 4].copy_from_slice(&slot_rva.to_le_bytes());
    }
    let iat_pe = scratch.0.join("exec_iat.exe");
    fs::write(&iat_pe, &iat_raw)?;
    let p = Program::<Pe64>::open_pe(&iat_pe)?;
    check(&p, IMAGE_BASE + u64::from(ENTRY_RVA), id_spec, id.clone())?;
    let iat_err = check(&p, IMAGE_BASE + u64::from(ENTRY_RVA + 0x1e), id_spec, id)
        .expect_err("IAT fabricated target")
        .to_string();
    assert!(iat_err.contains("unverified loader bytes"), "{iat_err}");
    Ok(())
}
