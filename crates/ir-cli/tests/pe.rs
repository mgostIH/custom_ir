//! End-to-end PE32+ indexing and inspection through the real CLI.

#[path = "support/pe_fixture.rs"]
mod pe_fixture;

use std::{error::Error, fs, path::{Path, PathBuf}, process::{Command, Output}, sync::atomic::{AtomicUsize, Ordering}};

use ir_index::{EdgeKind, Index};
use pe_fixture::{ENTRY_RVA, FRAGMENT_RVA, IMAGE_BASE, PRIMARY_RVA, RELOC_RVA, fixture};
use serde_json::{Value, json};

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("custom-ir-pe-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => return Err(error),
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn path_arg(path: &Path) -> &str { path.to_str().expect("UTF-8 test path") }

fn invoke(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(args).env_remove("POKEEMERALD_DIR").output().expect("custom-ir runs")
}

fn custom_ir(args: &[&str]) -> String {
    let output = invoke(args);
    assert!(output.status.success(), "{args:?}\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).expect("UTF-8 output")
}

#[test]
fn pe_indexes_direct_and_thunk_iat_calls_and_callee_free_argument_writes() -> Result<(), Box<dyn Error>> {
    let scratch = Scratch::new()?;
    let image = scratch.0.join("fixture.exe");
    let first = scratch.0.join("first.index");
    let second = scratch.0.join("second.index");
    fs::write(&image, fixture(true))?;
    let image = path_arg(&image);
    let first = path_arg(&first);
    custom_ir(&["pe", image, "--index-all", "--index-out", first]);
    custom_ir(&["inspect", "--pe", image, "--index-all", "--index-out", path_arg(&second)]);
    let bytes = fs::read(first)?;
    assert_eq!(bytes, fs::read(second)?, "the alias and explicit PE index must be byte-identical");

    let index = Index::read(bytes.as_slice())?;
    assert_eq!(index.header.isa, "x86");
    assert_eq!(index.header.abi, "win64");
    let entry = index.functions.iter().find(|row| row.name == "entry_probe").expect("named entry row");
    assert_eq!(entry.entry.1, IMAGE_BASE + u64::from(ENTRY_RVA));
    assert!(entry.failure.is_none(), "{entry:?}");
    assert_eq!(entry.calls.len(), 2, "{entry:?}");
    let query = custom_ir(&["query", first, "--callees", "entry_probe"]);
    let targets = [("fixture-a.dll!Acquire", 8), ("fixture-b.dll!#17", 14)].map(|(name, offset)| {
        let label = index.objects.iter().find(|label| label.name == name).expect("import label");
        assert_eq!(label.size, 0);
        assert!(label.base >= IMAGE_BASE + u64::from(RELOC_RVA) + 0x1000);
        assert!(!index.functions.iter().any(|row| row.entry.1 == label.base));
        let edge = entry.calls.iter().find(|edge| edge.source.1 == entry.entry.1 + offset).expect("call at the instruction PC");
        assert_eq!(edge.kind, EdgeKind::DirectExternal);
        assert_eq!(edge.target.1, label.base);
        assert!(query.contains(&format!("direct external (proved target, unavailable body) -> {name}@")), "{query}");
        edge.target
    });
    assert_ne!(targets[0], targets[1]);

    // The ordinal-only export jumps to its own chained fragment, where it
    // writes to the first Win64 argument and returns without any callee.
    let writer = index.functions.iter().find(|row| row.entry.1 == IMAGE_BASE + u64::from(PRIMARY_RVA))
        .expect("ordinal export row");
    assert!(writer.failure.is_none() && !writer.effects.unknown_call, "{writer:?}");
    assert!(!writer.calls.iter().any(|edge| matches!(edge.kind, EdgeKind::Direct | EdgeKind::DirectExternal)));
    assert!(!index.functions.iter().any(|row| row.entry.1 == IMAGE_BASE + u64::from(FRAGMENT_RVA)));
    assert_eq!(writer.unlisted.entry, [0, 1], "{writer:?}");
    let rcx = arch_x86::WIN64.args[0].0;
    let field = writer.out_writes.iter().find(|field| (field.register, field.offset, field.bits) == (rcx, 8, 8))
        .expect("byte write through the first Win64 argument");
    let value = field.value.as_ref().expect("known field payload");
    assert_eq!(value.unsigned, (42, 42));
    Ok(())
}

#[test]
fn pe_declared_imports_model_effects_and_stop_noreturn_continuations() -> Result<(), Box<dyn Error>> {
    use pe_fixture::{CODE, ImportModule, ImportSymbol, NAMED_IAT_RVA, PeBuilder, READ_WRITE, RELOCATED_POINTER_RVA};

    let scratch = Scratch::new()?;
    let image = scratch.0.join("call.exe");
    let mut fixture = PeBuilder::new(false);
    fixture.entry = ENTRY_RVA;
    fixture.imports = vec![ImportModule { name: "Fixture.DLL", symbols: &[ImportSymbol::Name("Acquire")] }];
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
    let index = |extra: &[&str]| {
        let args = ["pe", path_arg(&image), "--index-all", "--index-out", path_arg(&file)];
        custom_ir(&[args.as_slice(), extra].concat());
        Index::read(fs::read(&file).expect("index file").as_slice()).expect("readable index")
    };
    let entry = IMAGE_BASE + u64::from(ENTRY_RVA);
    let data = IMAGE_BASE + u64::from(RELOCATED_POINTER_RVA);
    let caller = |index: &Index| {
        index.functions.iter().find(|row| row.entry.1 == entry).expect("caller row").clone()
    };
    let touches_data = |row: &ir_index::FunctionSummary| {
        row.accesses.iter().any(|access| access.base == data && access.write)
    };
    let baseline = index(&[]);
    let row = caller(&baseline);
    assert!(row.failure.is_none() && !row.declared, "{row:?}");
    assert!(row.effects.unknown_call && row.effects.unknown_read && row.effects.unknown_write, "{row:?}");
    let import = baseline.objects.iter().find(|obj| obj.name == "fixture.dll!Acquire").expect("import label");
    assert_eq!(import.size, 0);

    let project = scratch.0.join("project");
    fs::create_dir_all(project.join("facts"))?;
    fs::write(project.join("manifest.json"), json!({
        "version": 1, "sha1": baseline.header.sha1, "isa": baseline.header.isa, "abi": baseline.header.abi,
        "contracts": ["declared-callee-contracts"],
    }).to_string())?;
    for noreturn in [false, true] {
        fs::write(project.join("facts/contracts.jsonl"), json!({
            "address": [0, import.base], "evidence": "test assumes no memory access, and return iff stated",
            "reads": [], "writes": if noreturn { vec![] } else { vec![0] },
            "must_write": if noreturn { vec![] } else { vec![0] },
            "memory_reads": "none", "memory_writes": "none", "noreturn": noreturn,
        }).to_string())?;
        let declared = index(&["--project", path_arg(&project)]);
        let row = caller(&declared);
        assert!(row.failure.is_none() && row.declared && !row.declared_here, "{row:?}");
        assert!(!row.effects.unknown_call && !row.effects.unknown_read && !row.effects.unknown_write, "{row:?}");
        assert_eq!(touches_data(&row), !noreturn, "{row:?}");
        assert!(declared.functions.iter().any(|callee| callee.entry.1 == import.base && callee.declared_here));
    }
    let query = custom_ir(&["query", path_arg(&file), "--function", &format!("{entry:#x}")]);
    assert!(query.contains("declared-contract"), "{query}");
    Ok(())
}

#[test]
fn pe_check_and_inspect_share_the_loader_and_reject_mismatched_index_contracts() -> Result<(), Box<dyn Error>> {
    let scratch = Scratch::new()?;
    let image = scratch.0.join("fixture.exe");
    let index = scratch.0.join("fixture.index");
    fs::write(&image, fixture(false))?;
    let image = path_arg(&image);
    let index = path_arg(&index);
    custom_ir(&["pe", image, "--index-all", "--index-out", index]);
    let live = ["inspect", "--pe", image, "--symbol", "entry_probe", "--format", "brief", "--index", index];
    let reused = custom_ir(&live);
    assert!(reused.contains("entry_probe"), "{reused}");

    let new_base = 0x1_8000_0000u64;
    let base_arg = format!("{new_base:#x}");
    for extra in [&["--base", &base_arg][..], &["--assume-default-mxcsr"]] {
        let output = invoke(&[live.as_slice(), extra].concat());
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && stderr.contains("another loader model"), "{extra:?}: {stderr}");
    }

    let relocated_entry = new_base + u64::from(ENTRY_RVA);
    let entry_arg = format!("{relocated_entry:#x}");
    for (entry, extra, assume) in [
        (json!("entry_probe"), &["--symbol", "entry_probe"][..], false),
        (json!(relocated_entry), &["--entry", &entry_arg, "--base", &base_arg, "--assume-default-mxcsr"][..], true),
    ] {
        let args = [&["check", "--pe", image, "--format", "json", "--emit-ir"][..], extra].concat();
        let report: Value = serde_json::from_str(&custom_ir(&args))?;
        assert_eq!(report["subject"]["source"]["pe"], image);
        assert_eq!(report["subject"]["isa"], "x86");
        assert_eq!(report["subject"]["entry"], entry);
        assert_eq!(report["contract"]["readonly_tables"], true);
        assert_eq!(report["contract"]["assume_default_mxcsr"], assume);
    }
    Ok(())
}

#[test]
fn stripped_win64_vtables_require_stores_leaf_bodies_and_matching_receivers() -> Result<(), Box<dyn Error>> {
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
            if relocated { image.dir64.push(rva); }
        }
        base
    };
    let main = table(0, &[MEMBERS[0], MEMBERS[1], MEMBERS[2], ZERO, GETTER, TAIL, FORWARDER], true);
    let other = table(1, &[OTHER_MEMBER, MEMBERS[3], OTHER_MEMBER, OTHER, MERGED, MUTATING], true);
    let conflicting = table(2, &[INTERIOR_EXPORT, MEMBERS[3], OTHER_MEMBER, ZERO], true);
    table(3, &[OTHER_MEMBER, UNSTORED], true);
    let invalid = [DATA, MID, BAD, STACK, NONVOLATILE].map(|rva| [OTHER_MEMBER, rva, BEYOND_BAD]);
    let invalid = invalid.iter().enumerate().map(|(i, words)| table(4 + i as u32, words, true)).collect::<Vec<_>>();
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
    let mut pdata = |start, end, unwind| image.runtime_functions.push(RuntimeFunction { code: start..end, unwind: Unwind::Info(unwind) });
    for (n, base) in [main, other, conflicting, no_relocations, callbacks].into_iter().chain(invalid).enumerate() {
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
            body.extend([0x85, 0xd2, 0x74, 5, 0x41, 0xff, 0xc0, 0xeb, 3, 0x41, 0xff, 0xc1]);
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
    pdata(OTHER_MEMBER, put(OTHER_MEMBER, &[0xb8, 7, 0, 0, 0, 0xc3]), &[1, 0, 0, 0]); // eax = 7
    image.exports.push(pe_fixture::Export { name: Some("inside"), ordinal: 1, target: pe_fixture::ExportTarget::Code(INTERIOR_EXPORT) });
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
    pdata(MUTATING_HELPER, put(MUTATING_HELPER, &helper), &[1, 4, 1, 0, 4, 0x42, 0, 0]);

    // This catalog caller discards the result; the separate leaf tail does not.
    let mut caller = vec![0x48, 0x83, 0xec, 0x28, 0xe8];
    caller.extend((OTHER_MEMBER as i32 - (CATALOG_CALLER + 9) as i32).to_le_bytes());
    caller.extend([0x31, 0xc0, 0x48, 0x83, 0xc4, 0x28, 0xc3]);
    pdata(CATALOG_CALLER, put(CATALOG_CALLER, &caller), &[1, 4, 1, 0, 4, 0x42, 0, 0]);
    put(ZERO, &[0x33, 0xc0, 0xc3]);
    put(GETTER, &[0x8b, 0x41, 8, 0xc3]);
    let mut tail = vec![0xe9];
    tail.extend(((i64::from(OTHER_MEMBER) - i64::from(TAIL + 5)) as i32).to_le_bytes());
    put(TAIL, &tail);
    for rva in [OTHER, UNSTORED, BEYOND_BAD, CALLBACK] { put(rva, &[0xb0, 1, 0xc3]); }
    put(MID - 2, &[0xb8, 0, 0x33, 0xc0, 0xc3, 0xc3]); // interior decodes as xor eax,eax; ret
    put(BAD, &[0x0f, 0x0b]); // UD2
    put(STACK, &[0x48, 0x83, 0xec, 0x28, 0x48, 0x83, 0xc4, 0x28, 0xc3]);
    put(NONVOLATILE, &[0x31, 0xdb, 0xc3]); // xor ebx,ebx; ret
    image.section(".text", ENTRY_RVA, text.len() as u32, CODE, text);
    image.section(".vtbl", TABLE, data.len() as u32, READ_ONLY, data);

    let scratch = Scratch::new()?;
    let exe = scratch.0.join("leaf.exe");
    fs::write(&exe, image.build())?;
    let profile = scratch.0.join("profile.json");
    let run = |jobs| {
        let output = scratch.0.join(format!("j{jobs}.index"));
        custom_ir(&["pe", path_arg(&exe), "--index-all", "--index-out", path_arg(&output), "--jobs", jobs, "--profile-out", path_arg(&profile)]);
        fs::read(output)
    };
    let bytes = run("1")?;
    for jobs in ["4", "8", "12"] { assert_eq!(bytes, run(jobs)?, "index j1 != j{jobs}"); }
    let index = Index::read(bytes.as_slice())?;
    let row = |rva| index.functions.iter().find(|f| f.entry.1 == va(rva));
    for (rva, extent) in [(ZERO, 3), (GETTER, 4), (TAIL, 5), (OTHER, 3)] {
        let leaf = row(rva).expect("recovered independent leaf row");
        assert!(leaf.failure.is_none() && !leaf.unmodeled, "{leaf:?}");
        assert!(leaf.diagnostics.iter().any(|d| d.starts_with("pe-leaf-vtable:") && d.ends_with(&format!("body-end={:#x}", va(rva + extent)))));
    }
    for rva in [UNSTORED, DATA, MID, BAD, STACK, NONVOLATILE, BEYOND_BAD, CALLBACK] {
        assert!(row(rva).is_none(), "must not admit {rva:#x}");
    }
    for (owner, target, slot) in [(MEMBERS[0], ZERO, 24), (MEMBERS[1], GETTER, 32), (MEMBERS[2], TAIL, 40), (LOCAL, ZERO, 24), (HELPER, ZERO, 24)] {
        let caller = row(owner).expect("pdata caller");
        assert!(!caller.diagnostics.iter().any(|d| d.starts_with("pe-leaf-vtable:")));
        let dispatch = caller.indirect_sites.iter().flatten().find(|s| s.evidence.slot.is_some()).expect("dispatch site");
        assert_eq!(dispatch.completeness, Completeness::Corroborated, "{dispatch:?}");
        assert_eq!(dispatch.targets.iter().map(|pc| pc.1).collect::<Vec<_>>(), [va(target)]);
        assert_eq!(dispatch.evidence.writers[0].base, va(main + slot));
    }
    assert!(row(HELPER).expect("direct helper").diagnostics.iter().any(|d| d.starts_with("pe-vtable-receiver-forward:")
        && d.ends_with(&format!("member={:#x} call={:#x}", va(FORWARDER), va(FORWARDER + 4)))));
    assert!(row(INTERIOR_EXPORT).is_some_and(|r| r.failure.is_none()), "interior catalog export missing");
    let ambiguous = row(MEMBERS[3]).expect("shared caller");
    let site = ambiguous.indirect_sites.iter().flatten().find(|s| s.evidence.slot.is_some()).expect("dispatch site");
    assert_eq!(site.completeness, Completeness::Open, "{site:?}");
    for rva in [MERGED, MUTATING_HELPER] {
        let owner = row(rva).expect("catalog dispatch");
        let slot = owner.indirect_sites.iter().flatten().find(|s| s.evidence.slot.is_some()).expect("indirect slot");
        assert_eq!(slot.completeness, Completeness::Open, "{slot:?}");
    }

    let (catalog, catalog_profile) = (scratch.0.join("catalog.index"), scratch.0.join("catalog-profile.json"));
    custom_ir(&["pe", path_arg(&exe), "--index-all", "--index-out", path_arg(&catalog), "--max-functions", "100",
        "--profile-out", path_arg(&catalog_profile)]);
    let catalog = Index::read(fs::read(catalog)?.as_slice())?;
    let callee = catalog.functions.iter().find(|f| f.entry.1 == va(OTHER_MEMBER)).expect("catalog callee");
    assert!(callee.caller_dead.contains(&0), "{callee:?}");
    assert!(row(OTHER_MEMBER).expect("merged callee").caller_dead.is_empty());
    let callers = custom_ir(&["query", path_arg(&scratch.0.join("j1.index")), "--callers", &format!("{:#x}", va(OTHER_MEMBER))]);
    assert!(callers.contains(&format!("{:#x}/ctx0 via", va(TAIL))) && !callers.contains("caller-dead outputs"), "{callers}");

    let profile: Value = serde_json::from_slice(&fs::read(profile)?)?;
    let run = &profile["run"];
    let catalog_profile: Value = serde_json::from_slice(&fs::read(catalog_profile)?)?;
    let catalog_sccs = catalog_profile["run"]["reanalyzed_sccs"].as_u64().expect("catalog SCCs");
    let leaves = index.functions.len() - catalog.functions.len();
    assert_eq!(run["reanalyzed_sccs"], catalog_sccs + leaves as u64);
    let failed = index.functions.iter().filter(|row| row.failure.is_some()).count();
    assert_eq!(run["analyzed_functions"], index.functions.len() - failed);
    assert_eq!(run["failed_functions"], failed);
    assert_eq!(run["functions"].as_array().expect("profile rows").len(), index.functions.len());
    Ok(())
}
