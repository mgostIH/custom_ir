//! Linking a host index to library indexes' export summaries, end to end
//! via the SDK, for an ELF executable and shared object (checked-in
//! fixtures, see `fixtures/link/regenerate.sh`) and a synthetic PE pair.

#[allow(dead_code)] // The loader tests use the rest of the shared builder.
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

use ir_index::IndirectReason;
use std::{
    error::Error,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

use ir_index::{Index, MemoryBusPolicy, PublishedSummary};
use pe_fixture::{
    CODE, Export, ExportTarget, ImportModule, ImportSymbol, PeBuilder, READ_ONLY, READ_WRITE,
    RuntimeFunction, Unwind,
};

type Result<T, E = Box<dyn Error>> = std::result::Result<T, E>;

struct Scratch(PathBuf);

impl Scratch {
    fn new() -> std::io::Result<Self> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("r24-t2-link-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => return Err(error),
            }
        }
    }

    fn path(&self, name: &str) -> String {
        self.0
            .join(name)
            .to_str()
            .expect("UTF-8 test path")
            .to_owned()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[path = "index_support/mod.rs"]
mod support;
use support::Build;
fn read(path: &str) -> Result<Index> {
    Ok(Index::read(fs::read(path)?.as_slice())?)
}

fn row<'a>(index: &'a Index, name: &str) -> &'a PublishedSummary {
    index
        .functions
        .iter()
        .find(|row| row.name == name)
        .unwrap_or_else(|| panic!("row {name}"))
}

fn unknown(row: &PublishedSummary) -> bool {
    row.machine().effects.unknown_call
        || row.machine().effects.unknown_read
        || row.machine().effects.unknown_write
}

fn linked_lines(index: &Index) -> Vec<&str> {
    index
        .header
        .contracts
        .iter()
        .filter_map(|line| line.strip_prefix("linked library "))
        .collect()
}

fn fixture(name: &str) -> String {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/link")
        .join(name)
        .to_str()
        .expect("UTF-8 fixture path")
        .to_owned()
}

#[test]
fn elf_host_binds_shared_object_exports_by_name_and_keeps_callbacks_unknown() -> Result<()> {
    let scratch = Scratch::new()?;
    let (library, host) = (fixture("libfill.so"), fixture("host.elf"));
    let lib_index = scratch.path("libfill.index");
    Build::elf(&library, &lib_index).exports().run();
    let exports = read(&lib_index)?.exports.expect("export table");
    let names: Vec<_> = exports
        .symbols
        .iter()
        .map(|export| (export.name.as_deref(), export.summary.is_some()))
        .collect();
    assert_eq!(
        names,
        [
            (Some("fill"), true),
            (Some("peek"), true),
            (Some("visit"), true)
        ]
    );

    let alone = scratch.path("alone.index");
    Build::elf(&host, &alone).run();
    let alone = read(&alone)?;
    for name in ["host_fill", "host_peek", "host_visit"] {
        assert!(
            unknown(row(&alone, name)) && !row(&alone, name).local().linked_library,
            "{name} alone"
        );
        assert!(
            row(&alone, name).machine().effects.host_observer,
            "{name} alone"
        );
    }

    let link = format!("libfill.so={lib_index}");
    let linked_path = scratch.path("linked.index");
    Build::elf(&host, &linked_path).link(&link).run();
    let again = scratch.path("again.index");
    Build::elf(&host, &again).link(&link).run();
    assert_eq!(
        fs::read(&linked_path)?,
        fs::read(&again)?,
        "linked builds must be byte-identical"
    );
    let linked = read(&linked_path)?;
    let peek = row(&linked, "host_peek");
    assert!(
        !unknown(peek) && peek.local().linked_library && !peek.machine().effects.host_observer,
        "{peek:?}"
    );
    // fill reads the preemptible fill_count through a static-only GLOB_DAT.
    // The name still binds, but cannot provide a closed semantic interface.
    let fill = row(&linked, "host_fill");
    assert!(
        unknown(fill) && fill.local().linked_library && fill.machine().effects.host_observer,
        "{fill:?}"
    );
    // The library calls whatever the host passes: nothing about it is known.
    let visit = row(&linked, "host_visit");
    assert!(
        visit.machine().effects.unknown_call
            && visit.machine().effects.unknown_write
            && visit.local().linked_library,
        "{visit:?}"
    );
    assert!(visit.machine().effects.host_observer, "{visit:?}");
    assert!(!row(&linked, "bump").local().linked_library);
    let lines = linked_lines(&linked);
    assert_eq!(lines.len(), 1, "{lines:?}");
    assert!(
        lines[0].starts_with("libfill.so: SHA-1 ")
            && lines[0].contains(" (3 imports bound) at 0x7e0000000000 from "),
        "{}",
        lines[0]
    );
    let window = linked
        .objects
        .iter()
        .find(|label| label.name == "libfill.so")
        .expect("window label");
    assert_eq!(
        (window.base, window.size),
        (0x7e00_0000_0000, exports.image.1 - exports.image.0)
    );
    // The addresses a host binds its imports to belong to its export range,
    // so a value naming one moves with the image in an importer.
    let host_exports = scratch.path("host-exports.index");
    Build::elf(&host, &host_exports).exports().run();
    let host_index = read(&host_exports)?;
    let range = host_index
        .exports
        .as_ref()
        .expect("host export table")
        .image;
    let tokens: Vec<u64> = host_index
        .objects
        .iter()
        .filter(|label| label.size == 0)
        .map(|label| label.base)
        .collect();
    assert!(
        !tokens.is_empty()
            && tokens
                .iter()
                .all(|&token| (range.0..range.1).contains(&token)),
        "{range:x?} {tokens:x?}"
    );

    // A project naming the library links it the same way.
    let project = scratch.0.join("project");
    fs::create_dir(&project)?;
    fs::copy(&lib_index, project.join("libfill.index"))?;
    fs::write(
        project.join("manifest.json"),
        format!(
            r#"{{"version":1,"sha1":"{}","isa":"x86","abi":"sysv","linked_libraries":[{{"name":"libfill.so","index":"libfill.index"}}]}}"#,
            linked.header.semantic_contract.sha1
        ),
    )?;
    let by_project = scratch.path("project.index");
    Build::elf(&host, &by_project)
        .project(project.to_str().expect("UTF-8 path"))
        .run();
    assert_eq!(
        fs::read(&by_project)?,
        fs::read(&linked_path)?,
        "project and --link builds must be byte-identical"
    );
    Ok(())
}

#[test]
fn linking_refuses_incompatible_duplicate_or_ambiguous_libraries() -> Result<()> {
    let scratch = Scratch::new()?;
    let (library, host) = (fixture("libfill.so"), fixture("host.elf"));
    let lib_index = scratch.path("libfill.index");
    Build::elf(&library, &lib_index).exports().run();
    let link = format!("libfill.so={lib_index}");
    let host_index = scratch.path("host.index");
    let refuse = |links: &[&str], why: &str| {
        links
            .iter()
            .fold(Build::elf(&host, &host_index), |build, link| {
                build.link(link)
            })
            .refused(why)
    };

    let plain = scratch.path("plain.index");
    Build::elf(&library, &plain).run();
    let table = read(&plain)?.exports.expect("dynamic export names");
    assert!(!table.summaries_included && table.tables.is_empty());
    assert!(
        table
            .symbols
            .iter()
            .any(|e| e.name.as_deref() == Some("fill") && e.summary.is_none())
    );
    refuse(&[&format!("libfill.so={plain}")], "--index-exports");
    refuse(&[&link, &format!("same.so={plain}")], "--index-exports");
    refuse(
        &[
            &link,
            &format!("again.so={lib_index}"),
            &format!("plain.so={plain}"),
        ],
        "--index-exports",
    );
    let mxcsr = scratch.path("mxcsr.index");
    Build::elf(&library, &mxcsr).mxcsr().exports().run();
    refuse(
        &[&format!("libfill.so={mxcsr}")],
        "other frame, private-stack or MXCSR contracts",
    );
    let private = scratch.path("private.index");
    Build::elf(&library, &private).private().exports().run();
    refuse(
        &[&format!("libfill.so={private}")],
        "other frame, private-stack or MXCSR contracts",
    );
    let other_bus = scratch.path("other-bus.index");
    let mut index = read(&lib_index)?;
    index.header.semantic_contract.assumptions.memory_bus = MemoryBusPolicy::GenericBus;
    index.write(fs::File::create(&other_bus)?)?;
    refuse(
        &[&format!("libfill.so={other_bus}")],
        "different memory bus policy",
    );
    refuse(&[&link, &format!("again.so={lib_index}")], "linked twice");

    // The same exports from an image with another digest: an ELF import by
    // name would bind in either, so the build refuses.
    let copy = scratch.path("libfill-copy.so");
    let mut bytes = fs::read(&library)?;
    bytes.push(0);
    fs::write(&copy, bytes)?;
    let copy_index = scratch.path("copy.index");
    Build::elf(&copy, &copy_index).exports().run();
    refuse(
        &[&link, &format!("copy.so={copy_index}")],
        "defined by more than one linked library",
    );

    // A Win64 library never links into a SysV host.
    let dll = scratch.path("fill.dll");
    fs::write(&dll, library_dll())?;
    let dll_index = scratch.path("dll.index");
    Build::pe(&dll, &dll_index).exports().run();
    refuse(
        &[&format!("fill.dll={dll_index}")],
        "indexed for x86/win64, not x86/sysv",
    );
    Ok(())
}

const LIBRARY_BASE: u64 = 0x1_8000_0000;

#[test]
fn folded_pe_exports_are_searchable_but_not_linkable_by_default() -> Result<()> {
    let scratch = Scratch::new()?;
    let (dll, archive, cache) = (
        scratch.path("fold.dll"),
        scratch.path("fold.index"),
        scratch.path("fold.qidx"),
    );
    let mut image = PeBuilder::new(true);
    image.base = LIBRARY_BASE;
    image.exports = vec![
        Export {
            name: Some("first"),
            ordinal: 1,
            target: ExportTarget::Code(0x1000),
        },
        Export {
            name: Some("second"),
            ordinal: 2,
            target: ExportTarget::Code(0x1000),
        },
        Export {
            name: Some("second_data"),
            ordinal: 3,
            target: ExportTarget::Code(0x3000),
        },
    ];
    image.section(".text", 0x1000, 0x200, CODE, vec![0xc3]);
    image.section(".data", 0x3000, 0x200, READ_WRITE, vec![1, 2, 3, 4]);
    fs::write(&dll, image.build())?;
    Build::pe(&dll, &archive).run();
    let index = read(&archive)?;
    assert_eq!(row(&index, "first").entry.1, LIBRARY_BASE + 0x1000);
    let table = index.exports.expect("PE names");
    assert!(!table.summaries_included && table.tables.is_empty());
    assert!(table.symbols.iter().all(|e| e.summary.is_none()));
    let data = table
        .symbols
        .iter()
        .find(|e| e.name.as_deref() == Some("second_data"))
        .expect("data export");
    assert_eq!((data.ordinal, data.entry), (Some(3), None));
    ir_index::WorkspaceSession::write_query_cache(&archive, &cache)?;
    assert!(
        ir_sdk::Program::<ir_sdk::Pe64>::open_pe(&dll)?
            .function_by_name("second_data")
            .is_err()
    );
    for mut session in [
        ir_sdk::index::open_index(&archive)?,
        ir_sdk::index::open_index_with_cache(&archive, &cache)?,
    ] {
        assert!(
            session
                .query("--function", Some("second_data"), Vec::new())
                .expect_err("nonfunction")
                .contains("no indexed function")
        );
    }
    for (flag, name) in [("--find", "econd"), ("--function", "second")] {
        let plain = support::query(&archive, flag, Some(name));
        assert_eq!(plain, support::cached(&archive, &cache, flag, name));
        assert!(plain.contains("0x180001000"), "{plain}");
    }
    let exe = scratch.path("host.exe");
    fs::write(&exe, host_exe())?;
    Build::pe(&exe, scratch.path("host.index"))
        .link(&format!("fill.dll={archive}"))
        .refused("--index-exports");
    Ok(())
}

/// `fill(p)` stores 42 to `p[8]` and 1 to a global of the DLL's own;
/// ordinal-only export 2 stores its second argument to `*p`.
fn library_dll() -> Vec<u8> {
    library_dll_at(LIBRARY_BASE)
}

fn library_dll_at(base: u64) -> Vec<u8> {
    let mut image = PeBuilder::new(true);
    image.base = base;
    image.module_name = "fill.dll";
    image.exports = vec![
        Export {
            name: Some("fill"),
            ordinal: 1,
            target: ExportTarget::Code(0x1000),
        },
        Export {
            name: None,
            ordinal: 2,
            target: ExportTarget::Code(0x1010),
        },
    ];
    image.runtime_functions = vec![
        RuntimeFunction {
            code: 0x1000..0x100c,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        },
        RuntimeFunction {
            code: 0x1010..0x1013,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        },
    ];
    let mut text = vec![0xcc; 0x20];
    text[..12].copy_from_slice(&[
        0xc6, 0x41, 0x08, 0x2a, // mov byte [rcx+8], 42
        0xc6, 0x05, 0xf5, 0x1f, 0x00, 0x00, 0x01, // mov byte [rip+0x1ff5], 1 (RVA 0x3000)
        0xc3, // ret
    ]);
    text[0x10..0x13].copy_from_slice(&[0x89, 0x11, 0xc3]); // mov [rcx], edx; ret
    image.section(".text", 0x1000, 0x200, CODE, text);
    image.section(".data", 0x3000, 0x800, READ_WRITE, vec![0; 16]);
    image.build()
}

/// Three exported callers: of `fill.dll!fill`, of `fill.dll!#2` and of
/// `other.dll!fill`, each passing a global of the host's own.
fn host_exe() -> Vec<u8> {
    let mut image = PeBuilder::new(false);
    image.entry = 0x1000;
    image.module_name = "host.exe";
    image.imports = vec![
        ImportModule {
            name: "FILL.dll",
            symbols: &[ImportSymbol::Name("fill"), ImportSymbol::Ordinal(2)],
        },
        ImportModule {
            name: "other.dll",
            symbols: &[ImportSymbol::Name("fill")],
        },
    ];
    image.exports = vec![
        Export {
            name: Some("call_fill"),
            ordinal: 1,
            target: ExportTarget::Code(0x1000),
        },
        Export {
            name: Some("call_put"),
            ordinal: 2,
            target: ExportTarget::Code(0x1020),
        },
        Export {
            name: Some("call_other"),
            ordinal: 3,
            target: ExportTarget::Code(0x1040),
        },
    ];
    let frame: &[u8] = &[1, 4, 1, 0, 4, 0x42, 0, 0]; // sub rsp, 40
    image.runtime_functions = vec![
        RuntimeFunction {
            code: 0x1000..0x1016,
            unwind: Unwind::Info(frame),
        },
        RuntimeFunction {
            code: 0x1020..0x103b,
            unwind: Unwind::Info(frame),
        },
        RuntimeFunction {
            code: 0x1040..0x104f,
            unwind: Unwind::Info(frame),
        },
    ];
    let mut text = vec![0xcc; 0x50];
    text[..0x16].copy_from_slice(&[
        0x48, 0x83, 0xec, 0x28, // sub rsp, 40
        0x48, 0x8d, 0x0d, 0xf5, 0x1f, 0x00, 0x00, // lea rcx, [rip+0x1ff5] (RVA 0x3000)
        0xff, 0x15, 0xef, 0x10, 0x00, 0x00, // call [rip+0x10ef] (IAT 0x2100: fill)
        0x48, 0x83, 0xc4, 0x28, // add rsp, 40
        0xc3,
    ]);
    text[0x20..0x3b].copy_from_slice(&[
        0x48, 0x83, 0xec, 0x28, 0x48, 0x8d, 0x0d, 0xd5, 0x1f, 0x00,
        0x00, // lea rcx, [rip+0x1fd5] (RVA 0x3000)
        0xba, 0x07, 0x00, 0x00, 0x00, // mov edx, 7
        0xff, 0x15, 0xd2, 0x10, 0x00, 0x00, // call [rip+0x10d2] (IAT 0x2108: #2)
        0x48, 0x83, 0xc4, 0x28, 0xc3,
    ]);
    text[0x40..0x4f].copy_from_slice(&[
        0x48, 0x83, 0xec, 0x28, 0xff, 0x15, 0xce, 0x10, 0x00,
        0x00, // call [rip+0x10ce] (IAT 0x2118: other.dll!fill)
        0x48, 0x83, 0xc4, 0x28, 0xc3,
    ]);
    image.section(".text", 0x1000, 0x200, CODE, text);
    image.section(".data", 0x3000, 0x800, READ_WRITE, vec![0; 16]);
    image.build()
}

#[test]
fn pe_host_binds_dll_exports_by_name_and_ordinal_only_in_the_named_dll() -> Result<()> {
    let scratch = Scratch::new()?;
    let (dll, exe) = (scratch.path("fill.dll"), scratch.path("host.exe"));
    fs::write(&dll, library_dll())?;
    fs::write(&exe, host_exe())?;
    let dll_index = scratch.path("fill.index");
    Build::pe(&dll, &dll_index).exports().run();
    let exports = read(&dll_index)?.exports.expect("export table");
    assert_eq!(exports.image.0, LIBRARY_BASE);
    assert!(
        exports
            .symbols
            .iter()
            .all(|export| export.summary.is_some()),
        "{exports:?}"
    );

    let alone = scratch.path("alone.index");
    Build::pe(&exe, &alone).run();
    let alone = read(&alone)?;
    assert!(
        ["call_fill", "call_put", "call_other"]
            .iter()
            .all(|name| unknown(row(&alone, name)))
    );

    let linked_path = scratch.path("linked.index");
    Build::pe(&exe, &linked_path)
        .link(&format!("fill.dll={dll_index}"))
        .run();
    let linked = read(&linked_path)?;
    for name in ["call_fill", "call_put"] {
        let row = row(&linked, name);
        assert!(
            !unknown(row) && row.local().linked_library,
            "{name}: {row:?}"
        );
    }
    // The same symbol imported from a DLL nobody linked stays unknown.
    let other = row(&linked, "call_other");
    assert!(
        other.machine().effects.unknown_call && !other.local().linked_library,
        "{other:?}"
    );
    let lines = linked_lines(&linked);
    assert!(
        lines.len() == 1
            && lines[0].starts_with("fill.dll: SHA-1 ")
            && lines[0].contains(" (2 imports bound) at 0x7e0000000000 from 0x180000000.."),
        "{lines:?}"
    );

    // A literal call into the import namespace performs no immutable load,
    // but applying the linked callee still needs the loader binding.
    let mut host = host_exe();
    let at = pe_fixture::file_offset(&host, 0x100b);
    let target = row(&alone, "call_fill").joined().calls[0].target.1;
    let displacement = i32::try_from(target - (pe_fixture::IMAGE_BASE + 0x1010))?;
    host[at] = 0xe8;
    host[at + 1..at + 5].copy_from_slice(&displacement.to_le_bytes());
    host[at + 5] = 0x90;
    fs::write(&exe, host)?;
    Build::pe(&exe, &linked_path)
        .link(&format!("fill.dll={dll_index}"))
        .run();
    let literal = read(&linked_path)?;
    let caller = row(&literal, "call_fill");
    assert!(
        caller.local().linked_library
            && caller.authority().is_restricted()
            && caller.transfers().return_range.is_none(),
        "{caller:?}"
    );

    // Restrict both views to code. The byte hashes now coincide but the
    // literal call still applies the import binding under the loader model.
    let project = scratch.0.join("restricted");
    fs::create_dir(&project)?;
    let contract = &literal.header.semantic_contract;
    fs::write(
        project.join("manifest.json"),
        serde_json::to_vec(&serde_json::json!({
            "version":1, "sha1":contract.sha1, "isa":contract.isa, "abi":contract.abi,
            "load_base":pe_fixture::IMAGE_BASE, "memory":[{"kind":"immutable",
                "start":pe_fixture::IMAGE_BASE + 0x1000,"end":pe_fixture::IMAGE_BASE + 0x1200}]
        }))?,
    )?;
    Build::pe(&exe, &linked_path)
        .link(&format!("fill.dll={dll_index}"))
        .project(project.to_str().expect("UTF-8 path"))
        .run();
    let restricted = read(&linked_path)?;
    let a = restricted.header.semantic_contract.admission;
    assert_eq!(a.readonly_sha256, a.eval_readonly_sha256);
    assert!(a.readonly_sha256.is_some() && a.split_views_sha256.is_some());
    let caller = row(&restricted, "call_fill");
    assert!(
        caller.local().linked_library
            && caller.authority().is_restricted()
            && caller.transfers().return_range.is_none(),
        "{caller:?}"
    );
    Ok(())
}

#[test]
fn scoped_declared_remainders_survive_elf_and_pe_linking() -> Result<()> {
    use ir_analysis::{
        project::contracts::{
            CalleeContract, DECLARED_CALLEE_CONTRACTS, DeclaredMemory, DeclaredReturn,
        },
        value::{RemainderTransport, RemainderTrust},
    };
    let scratch = Scratch::new()?;
    let (dll, exe) = (scratch.path("fill.dll"), scratch.path("host.exe"));
    fs::write(&dll, library_dll())?;
    fs::write(&exe, host_exe())?;
    for (format, library, host, module, export, caller, abi) in [
        (
            "elf",
            fixture("libfill.so"),
            fixture("host.elf"),
            "libfill.so",
            "peek",
            "host_peek",
            &arch_common::abi::SYSV,
        ),
        (
            "pe",
            dll,
            exe,
            "fill.dll",
            "fill",
            "call_fill",
            &arch_common::abi::WIN64,
        ),
    ] {
        let layout = scratch.path(&format!("layout-{format}.index"));
        let build = |source: &str, index: &str| {
            if format == "elf" {
                Build::elf(source, index)
            } else {
                Build::pe(source, index)
            }
        };
        build(&library, &layout).exports().run();
        let bare = read(&layout)?;
        let entry = bare
            .exports
            .as_ref()
            .and_then(|table| {
                table
                    .symbols
                    .iter()
                    .find(|row| row.name.as_deref() == Some(export))
            })
            .and_then(|row| row.entry)
            .expect("export entry");
        let project = scratch.0.join(format!("project-{format}"));
        fs::create_dir_all(project.join("facts"))?;
        fs::write(
            project.join("manifest.json"),
            serde_json::to_vec(&serde_json::json!({
                "version": 1, "sha1": bare.header.semantic_contract.sha1, "isa": bare.header.semantic_contract.isa, "abi": bare.header.semantic_contract.abi,
                "load_base": bare.header.semantic_contract.placement.load_base(), "contracts": [DECLARED_CALLEE_CONTRACTS],
            }))?,
        )?;
        let (result, divisor) = (abi.results[0].0, abi.args[0].0);
        // The replacement is a project assumption, never a proof of the fixture instructions.
        fs::write(
            project.join("facts/contracts.jsonl"),
            serde_json::to_string(&CalleeContract {
                allocator: None,
                address: entry,
                evidence: "synthetic linked contract".into(),
                reads: vec![divisor],
                writes: vec![result],
                must_write: vec![result],
                memory_reads: DeclaredMemory::Unknown,
                memory_writes: DeclaredMemory::Unknown,
                returns: vec![DeclaredReturn {
                    register: result,
                    max: None,
                    remainder_by: Some(divisor),
                }],
                noreturn: false,
            })?,
        )?;
        let export_index = scratch.path(&format!("declared-{format}.index"));
        build(&library, &export_index)
            .project(project.to_str().expect("UTF-8 path"))
            .exports()
            .run();
        let declared = read(&export_index)?;
        let leaf = declared
            .functions
            .iter()
            .find(|row| row.entry == entry)
            .expect("declared function");
        let [local] = leaf.transfers().return_remainders.as_slice() else {
            panic!("no local claim in {leaf:?}")
        };
        let scoped = local.scoped.as_ref().expect("scoped local claim");
        assert_eq!(scoped.basis.trust, RemainderTrust::DeclaredContract);
        assert_eq!(scoped.basis.transport, RemainderTransport::Local);
        let host_index = scratch.path(&format!("linked-{format}.index"));
        build(&host, &host_index)
            .link(&format!("{module}={export_index}"))
            .run();
        let mut linked = read(&host_index)?;
        if format == "elf" {
            // The lazy PLT reads from the static-only view, so its callers
            // cannot discharge a numeric obligation. Call the same binding
            // directly as the positive control for ELF claim transport.
            let via_plt = row(&linked, caller);
            assert!(
                via_plt.local().linked_library
                    && via_plt.machine().declared
                    && via_plt.transfers().remainder_uses.is_empty()
            );
            let site = via_plt.joined().calls[0].source.1;
            let target = row(&linked, "peek@plt").joined().calls[0].target.1;
            let offset =
                usize::try_from(site - linked.header.semantic_contract.placement.load_base())?;
            let mut image = fs::read(&host)?;
            assert_eq!(image[offset], 0xe8);
            image[offset + 1..offset + 5]
                .copy_from_slice(&i32::try_from(target - (site + 5))?.to_le_bytes());
            let direct = scratch.path("direct.elf");
            fs::write(&direct, image)?;
            build(&direct, &host_index)
                .link(&format!("{module}={export_index}"))
                .run();
            linked = read(&host_index)?;
        }
        let row = row(&linked, caller);
        if format == "pe" {
            assert!(
                row.local().linked_library
                    && row.machine().declared
                    && row.authority().is_restricted()
            );
            assert!(
                row.transfers().remainder_uses.is_empty() && row.transfers().return_range.is_none()
            );
            continue;
        }
        let [site] = row.transfers().remainder_uses.as_slice() else {
            panic!("no linked discharge in {row:?}")
        };
        assert_eq!(
            (
                site.claim.register,
                site.claim.divisor,
                site.claim.scoped.bits
            ),
            (result, divisor, 64)
        );
        assert_eq!(
            site.claim.scoped.basis.trust,
            RemainderTrust::DeclaredContract
        );
        assert_eq!(
            site.claim.scoped.basis.transport,
            RemainderTransport::Linked {
                image_sha1: bare.header.semantic_contract.sha1.into()
            }
        );
        assert!(row.machine().declared && row.local().linked_library);
        assert!(
            unknown(row),
            "the declaration must not publish the source body's unscoped effects: {row:?}"
        );
    }
    Ok(())
}

#[test]
fn linked_declared_sink_cuts_the_host_continuation() -> Result<()> {
    use ir_analysis::project::contracts::{
        CalleeContract, DECLARED_CALLEE_CONTRACTS, DeclaredMemory,
    };
    let scratch = Scratch::new()?;
    let (library, host, bare, exported, linked) = (
        scratch.path("fill.dll"),
        scratch.path("host.exe"),
        scratch.path("bare.index"),
        scratch.path("declared.index"),
        scratch.path("linked.index"),
    );
    fs::write(&library, library_dll())?;
    let mut image = PeBuilder::new(false);
    let image_base = image.base;
    image.entry = 0x1000;
    image.imports = vec![ImportModule {
        name: "fill.dll",
        symbols: &[ImportSymbol::Name("fill")],
    }];
    image.exports = vec![Export {
        name: Some("caller"),
        ordinal: 1,
        target: ExportTarget::Code(0x1000),
    }];
    image.runtime_functions.push(RuntimeFunction {
        code: 0x1000..0x1016,
        unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]),
    });
    image.section(
        ".text",
        0x1000,
        0x200,
        CODE,
        vec![
            0x48, 0x83, 0xec, 0x28, // sub rsp, 40
            0xff, 0x15, 0xf6, 0x10, 0, 0, // call [fill]
            0xc6, 0x05, 0xef, 0x1f, 0, 0, 1, // mov byte [rip+0x1fef], 1 (RVA 0x3000)
            0x48, 0x83, 0xc4, 0x28, 0xc3,
        ],
    );
    image.section(".data", 0x3000, 0x800, READ_WRITE, vec![0; 16]);
    fs::write(&host, image.build())?;

    Build::pe(&library, &bare).exports().run();
    let library_index = read(&bare)?;
    let entry = row(&library_index, "fill").entry;
    let project = scratch.0.join("project");
    fs::create_dir_all(project.join("facts"))?;
    fs::write(
        project.join("manifest.json"),
        serde_json::to_vec(&serde_json::json!({
            "version": 1, "sha1": library_index.header.semantic_contract.sha1, "isa": "x86", "abi": "win64",
            "load_base": library_index.header.semantic_contract.placement.load_base(), "contracts": [DECLARED_CALLEE_CONTRACTS],
        }))?,
    )?;
    fs::write(
        project.join("facts/contracts.jsonl"),
        serde_json::to_string(&CalleeContract {
            address: entry,
            evidence: "synthetic termination contract".into(),
            reads: vec![],
            writes: vec![],
            must_write: vec![],
            returns: vec![],
            allocator: None,
            noreturn: true,
            memory_reads: DeclaredMemory::Unknown,
            memory_writes: DeclaredMemory::Unknown,
        })?,
    )?;
    Build::pe(&library, &exported)
        .project(project.to_str().expect("UTF-8 path"))
        .exports()
        .run();
    let lib = read(&exported)?;
    let summary = lib
        .exports
        .as_ref()
        .and_then(|table| table.symbols.iter().find(|sym| sym.entry == Some(entry)))
        .and_then(|sym| sym.summary.as_ref())
        .expect("declared sink export");
    let (effects, scheme) = summary.import(&[])?;
    assert!(effects.declared_noreturn && effects.declared && effects.linked && !effects.can_return);
    assert!(scheme.return_values().never());

    let alone = scratch.path("alone.index");
    Build::pe(&host, &alone).run();
    let writes_after_call = |row: &PublishedSummary| {
        row.local()
            .accesses
            .iter()
            .any(|a| a.base == image_base + 0x3000)
    };
    assert!(writes_after_call(row(&read(&alone)?, "caller")));
    Build::pe(&host, &linked)
        .link(&format!("fill.dll={exported}"))
        .run();
    let linked = read(&linked)?;
    let caller = row(&linked, "caller");
    assert!(
        caller.machine().declared && caller.local().linked_library && !writes_after_call(caller),
        "{caller:?}"
    );
    Ok(())
}

/// `--reuse-index` replays the components whose inputs digest the same and
/// writes the index a build without it writes: unchanged, and after the
/// linked library changes one export.
#[test]
fn reuse_index_matches_cold_builds_across_a_library_swap() -> Result<()> {
    let scratch = Scratch::new()?;
    let host = fixture("host.elf");
    let mut links = Vec::new();
    // Keep an untainted v1 for the known-to-unknown transition: return
    // after slot[2] = 42, before the GOT load of fill_count.
    let mut image = fs::read(fixture("libfill.so"))?;
    image[0x1007] = 0xc3;
    let direct = scratch.path("direct.so");
    fs::write(&direct, image)?;
    for (name, library) in [("v1", direct), ("v2", fixture("libfill2.so"))] {
        let index = scratch.path(&format!("{name}.lib.index"));
        Build::elf(&library, &index).exports().run();
        links.push(format!("libfill.so={index}"));
    }
    let build = |link: &str, out: &str, reuse: Option<&str>| -> Result<serde_json::Value> {
        let profile = format!("{out}.profile.json");
        let build = Build::elf(host.as_str(), out).link(link).profile(&profile);
        if let Some(old) = reuse {
            build.replay(old).run();
        } else {
            build.record().run();
        }
        Ok(serde_json::from_slice::<serde_json::Value>(&fs::read(&profile)?)?["run"].take())
    };
    let counts = |run: &serde_json::Value| {
        (
            run["reused_sccs"].as_u64(),
            run["reanalyzed_sccs"].as_u64(),
            run["reuse_fallback"].as_bool(),
        )
    };
    let (cold1, cold2, warm1, warm2) = (
        scratch.path("cold1.index"),
        scratch.path("cold2.index"),
        scratch.path("warm1.index"),
        scratch.path("warm2.index"),
    );
    assert_eq!(
        counts(&build(&links[0], &cold1, None)?),
        (Some(0), Some(8), Some(false))
    );
    build(&links[1], &cold2, None)?;
    assert_eq!(
        counts(&build(&links[0], &warm1, Some(&cold1))?),
        (Some(8), Some(0), Some(false))
    );
    assert_eq!(
        fs::read(&warm1)?,
        fs::read(&cold1)?,
        "an unchanged build must replay to the same bytes"
    );
    // fill now calls a hook: host_fill and _start, which calls it, change;
    // _start's other callees are analyzed again with it.
    assert_eq!(
        counts(&build(&links[1], &warm2, Some(&cold1))?),
        (Some(1), Some(7), Some(false))
    );
    assert_eq!(
        fs::read(&warm2)?,
        fs::read(&cold2)?,
        "a swapped library must give the cold build's bytes"
    );
    assert!(
        unknown(row(&read(&warm2)?, "host_fill")) && !unknown(row(&read(&warm1)?, "host_fill"))
    );

    let plain = scratch.path("plain.index");
    Build::elf(&host, &plain).run();
    Build::elf(&host, scratch.path("x.index"))
        .replay(&plain)
        .refused("holds no reuse records");
    Ok(())
}

/// A library two linked libraries link takes one window, and an image never
/// links itself.
#[test]
fn a_library_reached_twice_takes_one_window_and_an_image_never_links_itself() -> Result<()> {
    let scratch = Scratch::new()?;
    let exe = scratch.path("host.exe");
    fs::write(&exe, host_exe())?;
    let mut indexes = Vec::new();
    for (n, base) in [0x1_8000_0000u64, 0x1_9000_0000, 0x1_a000_0000]
        .into_iter()
        .enumerate()
    {
        let dll = scratch.path(&format!("lib{n}.dll"));
        fs::write(&dll, library_dll_at(base))?;
        let index = scratch.path(&format!("lib{n}.index"));
        let mut build = Build::pe(&dll, &index).exports();
        if n == 2 {
            build = build.link(&format!("middle.dll={}", indexes[1]));
        }
        if n != 0 {
            build = build.link(&format!("first.dll={}", indexes[0]));
        }
        build.run();
        indexes.push(index);
    }
    let first = read(&indexes[0])?.header.semantic_contract.sha1;
    let linked = scratch.path("linked.index");
    let build = |earlier: &str, importer: &str, why: Option<&str>| {
        let direct = format!("fill.dll={earlier}");
        let other = format!("other.dll={importer}");
        let build = Build::pe(&exe, &linked).link(&direct).link(&other);
        if let Some(why) = why {
            build.refused(why);
        } else {
            build.run();
        }
    };
    let importer = read(&indexes[2])?;
    let dependency = importer
        .header
        .semantic_contract
        .linked_exports
        .iter()
        .position(|library| library.sha1 == first)
        .expect("shared dependency");
    assert_ne!(
        read(&indexes[1])?.header.semantic_contract.linked_exports[0]
            .placement
            .window,
        importer.header.semantic_contract.linked_exports[dependency]
            .placement
            .window,
    );
    for earlier in &indexes[..2] {
        // The same image may come in directly or through the other importer.
        build(earlier, &indexes[2], None);
        let index = read(&linked)?;
        let lines = linked_lines(&index);
        assert_eq!(lines.len(), 3, "{lines:?}");
        assert_eq!(
            lines.iter().filter(|line| line.contains(&first)).count(),
            1,
            "{lines:?}"
        );
    }

    let incompatible = scratch.path("incompatible.index");
    for wrong_exports in [true, false] {
        let mut changed = importer.clone();
        let dependency = &mut changed.header.semantic_contract.linked_exports[dependency];
        let why = if wrong_exports {
            let digit = if dependency.exports_sha256.starts_with('0') {
                "1"
            } else {
                "0"
            };
            dependency.exports_sha256.replace_range(..1, digit);
            "different export fingerprints"
        } else {
            // Keep the length and the importing window, but move the source.
            dependency.placement.start += 0x1000;
            dependency.placement.end += 0x1000;
            "different source address ranges"
        };
        changed.write(fs::File::create(&incompatible)?)?;
        for earlier in &indexes[..2] {
            build(earlier, &incompatible, Some(why));
        }
    }

    let own = scratch.path("own.index");
    Build::pe(&exe, &own).exports().run();
    Build::pe(&exe, scratch.path("x.index"))
        .link(&format!("fill.dll={own}"))
        .refused("is this image");
    Ok(())
}

/// A shared object's constructor installs a read-only ops table in its
/// object's first word (`shape.c`): inside the library its dispatcher's slot
/// is corroborated by that table alone; across the link the host's callers of
/// its exports take their structural parameters, the constructor's field
/// writes and the dispatcher's observed callback slot. Builds are
/// byte-identical across `--jobs` and against a warm `--reuse-index` build.
#[test]
fn elf_ops_table_library_lends_slots_structure_and_out_writes() -> Result<()> {
    let scratch = Scratch::new()?;
    let (library, host) = (fixture("libshape.so"), fixture("shape_host.elf"));
    let lib_index = scratch.path("libshape.index");
    Build::elf(&library, &lib_index).exports().run();
    let lib = read(&lib_index)?;
    let exports = lib.exports.as_ref().expect("export table");
    let names: Vec<_> = exports
        .symbols
        .iter()
        .map(|export| (export.name.as_deref(), export.summary.is_some()))
        .collect();
    assert_eq!(
        names,
        [
            (Some("shape_area"), true),
            (Some("shape_height"), true),
            (Some("shape_init"), true)
        ]
    );
    // `*(*(s + 0) + 0)`: the one table stored at `[s + 0]` corroborates its first entry.
    let rect_area = row(&lib, "rect_area").entry;
    let sites = row(&lib, "shape_area")
        .joined()
        .indirect_sites
        .as_ref()
        .expect("indirect sites");
    assert_eq!(sites.len(), 1, "{sites:?}");
    assert_eq!(sites[0].targets, [rect_area], "{sites:?}");
    assert_eq!(sites[0].completeness, ir_index::Completeness::Corroborated);
    assert_eq!(
        sites[0].reason,
        Some(IndirectReason::SlotOfReadonlyTablesStoredAtTheVptrOffset)
    );
    assert_eq!(
        sites[0].evidence.slot,
        Some(ir_index::DispatchSlot {
            offset: 0,
            vptr: Some(0)
        })
    );
    let rdi = arch_common::abi::SYSV.args[0].0;
    let init = row(&lib, "shape_init");
    let ops = init
        .out_writes()
        .iter()
        .find(|write| write.register == rdi && write.offset == 0)
        .expect("ops out-write");
    assert_eq!(ops.bits, 64);
    assert!(ops.value.is_some(), "{ops:?}");

    let alone = scratch.path("alone.index");
    Build::elf(&host, &alone).run();
    let alone = read(&alone)?;
    let link = format!("libshape.so={lib_index}");
    let linked_path = scratch.path("linked.index");
    Build::elf(&host, &linked_path)
        .link(&link)
        .jobs(3)
        .record()
        .run();
    let serial = scratch.path("serial.index");
    Build::elf(&host, &serial)
        .link(&link)
        .jobs(1)
        .record()
        .run();
    assert_eq!(
        fs::read(&linked_path)?,
        fs::read(&serial)?,
        "--jobs must not change the index"
    );
    let warm = scratch.path("warm.index");
    Build::elf(&host, &warm)
        .link(&link)
        .replay(&linked_path)
        .run();
    assert_eq!(
        fs::read(&linked_path)?,
        fs::read(&warm)?,
        "a warm build must equal the cold one"
    );
    let linked = read(&linked_path)?;
    // The host bodies only pass the pointer on: its shape comes from the library's scheme.
    for (name, field) in [("host_height", "+12 bv32 R"), ("host_make", "+8 bv32 W")] {
        assert!(
            !alone
                .functions
                .iter()
                .find(|f| f.name == name)
                .expect("alone row")
                .local()
                .input_types
                .get(&rdi)
                .is_some_and(|ty| ty.is_pointer())
        );
        let row = row(&linked, name);
        assert!(
            row.local().linked_library
                && row
                    .local()
                    .input_types
                    .get(&rdi)
                    .is_some_and(|ty| ty.is_pointer()),
            "{name}: {row:?}"
        );
        assert!(
            row.local().shapes.iter().enumerate().any(|(i, shape)| shape
                .display(ir_index::ShapeRef(i as u32))
                .to_string()
                .contains(field)),
            "{name}: {:?}",
            row.local().shapes
        );
    }
    // The constructor's writes reach the host caller's object.
    let make = row(&linked, "host_make");
    assert!(!unknown(make), "{make:?}");
    // The dispatcher's callback slot shows through: a code pointer at +0 of the ops table at +0.
    let area = row(&linked, "host_area");
    assert!(
        area.local().shapes.iter().enumerate().any(|(i, shape)| {
            let text = shape.display(ir_index::ShapeRef(i as u32)).to_string();
            text.contains("+0 bv64 R:code") && text.contains("linked(")
        }),
        "{:?}",
        area.local().shapes
    );
    Ok(())
}

fn dispatch_dll() -> Vec<u8> {
    let mut image = PeBuilder::new(true);
    image.base = LIBRARY_BASE;
    image.module_name = "dispatch.dll";
    let mut code = vec![0xcc; 0x80];
    for (n, name, table) in [
        (0, "init", 0x4000),
        (1, "init_other", 0x4010),
        (2, "init_mutable", 0x6000),
        (3, "init_boundary", 0x4ff8),
        (4, "init_code", 0x5008),
    ] {
        let rva = 0x1000 + n * 0x10;
        image.exports.push(Export {
            name: Some(name),
            ordinal: n + 1,
            target: ExportTarget::Code(rva),
        });
        let at = (rva - 0x1000) as usize;
        code[at..at + 3].copy_from_slice(&[0x48, 0x8d, 0x05]); // lea rax,[rip+table]
        code[at + 3..at + 7].copy_from_slice(&(table - (rva as i32 + 7)).to_le_bytes());
        code[at + 7..at + 11].copy_from_slice(&[0x48, 0x89, 0x01, 0xc3]); // mov [rcx],rax; ret
    }
    for (method, rva) in [("method", 0x1060), ("other_method", 0x1070)] {
        image.exports.push(Export {
            name: Some(method),
            ordinal: rva / 0x10,
            target: ExportTarget::Code(rva),
        });
        let at = (rva - 0x1000) as usize;
        code[at..at + 6].copy_from_slice(&[0xb8, at as u8, 0, 0, 0, 0xc3]); // mov eax,imm; ret
    }
    let mut tables = Vec::new();
    for pc in [LIBRARY_BASE + 0x1060, 0, LIBRARY_BASE + 0x1070, 0] {
        tables.extend(pc.to_le_bytes());
    }
    tables.resize(0x1000 - 8, 0);
    tables.extend((LIBRARY_BASE + 0x1060).to_le_bytes());
    image.section(".text", 0x1000, 0x200, CODE, code);
    image.section(".rdata", 0x4000, 0x1000, READ_ONLY, tables);
    image.section(
        ".text2",
        0x5000,
        0x100,
        CODE,
        (LIBRARY_BASE + 0x1070).to_le_bytes().repeat(2),
    );
    image.section(
        ".data",
        0x6000,
        0x100,
        READ_WRITE,
        (LIBRARY_BASE + 0x1060).to_le_bytes().to_vec(),
    );
    image.build()
}

#[test]
fn restricted_pe_layout_still_requires_relocated_words() -> Result<()> {
    let scratch = Scratch::new()?;
    let (dll, archive) = (
        scratch.path("dispatch.dll"),
        scratch.path("restricted.index"),
    );
    let mut bytes = dispatch_dll();
    let head = [LIBRARY_BASE + 0x1060, 0, LIBRARY_BASE + 0x1070]
        .map(u64::to_le_bytes)
        .concat();
    let table = bytes
        .windows(head.len())
        .position(|w| w == head)
        .expect("rdata table");
    bytes[table + 8..table + 16].copy_from_slice(&(LIBRARY_BASE + 0x1070).to_le_bytes());
    fs::write(&dll, bytes)?;
    Build::pe(&dll, &archive).cap(64).run();
    let index = read(&archive)?;
    for rva in [0x1000, 0x1060, 0x1070] {
        let f = index
            .functions
            .iter()
            .find(|f| f.entry.1 == LIBRARY_BASE + rva)
            .expect("catalogued");
        assert!(f.failure().is_none());
        assert!(f.joined().receiver_stamps.is_empty() && f.joined().method_slots.is_empty());
    }
    Ok(())
}

fn dispatch_host() -> Vec<u8> {
    fn rip(code: &mut Vec<u8>, start: i32, opcode: &[u8], target: i32) {
        code.extend(opcode);
        code.extend((target - (start + code.len() as i32 + 4)).to_le_bytes());
    }
    let mut image = PeBuilder::new(false);
    image.module_name = "dispatch-host.exe";
    image.imports = vec![ImportModule {
        name: "dispatch.dll",
        symbols: &[
            ImportSymbol::Name("init"),
            ImportSymbol::Name("init_other"),
            ImportSymbol::Name("init_mutable"),
        ],
    }];
    let mut text = vec![0xcc; 0x240];
    for (n, name, init, slot) in [
        (0, "virtual_call", 0x2100, 0),
        (1, "out_of_bounds", 0x2100, 8),
        (2, "mutable", 0x2110, 0),
        (3, "conflict", 0x2100, 0),
        (4, "overwritten", 0x2100, 0),
        (5, "reload", 0x2100, 0),
        (7, "stack_call", 0x2100, 0),
        (8, "virtual_tail", 0x2100, 0),
    ] {
        let start = 0x1000 + n * 0x40;
        image.exports.push(Export {
            name: Some(name),
            ordinal: n as u32 + 1,
            target: ExportTarget::Code(start as u32),
        });
        let (frame, mut code): (&[u8], _) = if name == "stack_call" {
            // push rbx; sub rsp,48; lea rbx,[rsp+32]. Keep the private
            // object's address in a nonvolatile register across the import.
            (
                &[1, 5, 2, 0, 5, 0x52, 1, 0x30],
                vec![0x53, 0x48, 0x83, 0xec, 0x30, 0x48, 0x8d, 0x5c, 0x24, 0x20],
            )
        } else {
            (&[1, 4, 1, 0, 4, 0x42, 0, 0], vec![0x48, 0x83, 0xec, 0x28])
        };
        // Reloaded pointer-cell origins are not receiver identities.
        let address = if name == "reload" { 0x8b } else { 0x8d };
        let receiver = |code: &mut Vec<u8>| {
            if name == "stack_call" {
                code.extend([0x48, 0x89, 0xd9]); // mov rcx,rbx
            } else {
                rip(code, start, &[0x48, address, 0x0d], 0x3000);
            }
        };
        receiver(&mut code);
        if name == "conflict" {
            code.extend([0x85, 0xd2, 0x74, 0x08]); // test edx,edx; jz other
        }
        rip(&mut code, start, &[0xff, 0x15], init); // call [iat]
        if name == "conflict" {
            code.extend([0xeb, 0x06]); // jmp join
            rip(&mut code, start, &[0xff, 0x15], 0x2108);
        }
        receiver(&mut code);
        if name == "overwritten" {
            code.extend([0xc6, 0x01, 0]); // mov byte [rcx],0
        }
        code.extend([0x48, 0x8b, 0x01]); // mov rax,[rcx]
        if name == "virtual_tail" {
            code.extend([0x48, 0x83, 0xc4, 0x28, 0xff, 0x20]); // add rsp,40; jmp [rax]
        } else if name == "stack_call" {
            code.extend([0xff, 0x50, slot, 0x48, 0x83, 0xc4, 0x30, 0x5b, 0xc3]); // call [rax+slot]; add rsp,48; pop rbx; ret
        } else {
            code.extend([0xff, 0x50, slot, 0x48, 0x83, 0xc4, 0x28, 0xc3]); // call [rax+slot]; add rsp,40; ret
        }
        image.runtime_functions.push(RuntimeFunction {
            code: start as u32..start as u32 + code.len() as u32,
            unwind: Unwind::Info(frame),
        });
        let offset = (start - 0x1000) as usize;
        text[offset..offset + code.len()].copy_from_slice(&code);
    }
    image.exports.push(Export {
        name: Some("numeric_collision"),
        ordinal: 7,
        target: ExportTarget::Code(0x1180),
    });
    let code = [0x48, 0xb8]
        .into_iter()
        .chain(0x7e00_0000_4000u64.to_le_bytes())
        .chain([0x48, 0x89, 0x01, 0xc3])
        .collect::<Vec<_>>();
    text[0x180..0x180 + code.len()].copy_from_slice(&code);
    image.section(".text", 0x1000, 0x300, CODE, text);
    image.section(".data", 0x3000, 0x100, READ_WRITE, vec![0; 8]);
    image.build()
}

#[test]
fn pe_link_relocates_exact_immutable_dispatch_writes_without_closing_calls() -> Result<()> {
    let scratch = Scratch::new()?;
    let (library, host) = (
        scratch.path("dispatch.dll"),
        scratch.path("dispatch-host.exe"),
    );
    fs::write(&library, dispatch_dll())?;
    fs::write(&host, dispatch_host())?;
    let lib_index = scratch.path("dispatch.index");
    Build::pe(&library, &lib_index).exports().run();
    let lib = read(&lib_index)?;
    let tables = &lib.exports.as_ref().expect("exports").tables;
    let method = row(&lib, "method").entry;
    assert_eq!(
        tables
            .iter()
            .map(|t| (t.base, t.targets.as_slice()))
            .collect::<Vec<_>>(),
        [
            (LIBRARY_BASE + 0x4000, [method].as_slice()),
            (
                LIBRARY_BASE + 0x4010,
                [row(&lib, "other_method").entry].as_slice()
            ),
            (LIBRARY_BASE + 0x4ff8, [method].as_slice())
        ]
    );
    let mut wire = Vec::new();
    lib.write(&mut wire)?;
    let wire = String::from_utf8(wire)?;
    let table = format!("\"dispatch_table\":{}", tables[0].base);
    let tampered = wire.replacen(&table, "\"dispatch_table\":0", 1);
    assert_ne!(
        tampered, wire,
        "constructor did not export a relocated out-write"
    );
    assert!(
        Index::read(tampered.as_bytes())
            .expect_err("dangling table pointer")
            .contains("invalid relocated dispatch out-write")
    );
    let mut omitted_footprint = lib.clone();
    let init = omitted_footprint
        .exports
        .as_mut()
        .expect("exports")
        .symbols
        .iter_mut()
        .find(|symbol| symbol.name.as_deref() == Some("init"))
        .expect("constructor export");
    let mut summary = serde_json::to_value(init.summary.as_ref().expect("constructor summary"))?;
    summary["effects"]["memory_writes"] = serde_json::json!([]);
    init.summary = Some(serde_json::from_value(summary)?);
    assert!(
        omitted_footprint
            .write(Vec::new())
            .expect_err("missing dispatch footprint")
            .contains("invalid relocated dispatch out-write")
    );
    let binding = format!("dispatch.dll={lib_index}");
    let serial = scratch.path("serial.index");
    let parallel = scratch.path("parallel.index");
    for (jobs, path) in [("1", &serial), ("4", &parallel)] {
        Build::pe(&host, path)
            .exports()
            .link(&binding)
            .jobs((jobs).parse().expect("count"))
            .run();
    }
    assert_eq!(fs::read(&serial)?, fs::read(&parallel)?);
    let linked = read(&serial)?;
    let dependency = &linked.header.semantic_contract.linked_exports[0];
    let relocate = |address| dependency.placement.window + (address - dependency.placement.start);
    assert_eq!(relocate(tables[0].base), 0x7e00_0000_4000);
    let exports = linked.exports.as_ref().expect("host exports");
    let numeric = exports
        .symbols
        .iter()
        .find(|symbol| symbol.name.as_deref() == Some("numeric_collision"))
        .and_then(|symbol| symbol.summary.as_ref())
        .expect("numeric store export");
    assert!(
        numeric
            .dispatch_candidates()
            .any(|(address, _, _, relocated)| address == relocate(tables[0].base) && !relocated)
    );
    assert!(
        exports
            .tables
            .iter()
            .all(|table| table.base != relocate(tables[0].base))
    );
    let virtual_site = |caller: &PublishedSummary| {
        let sites: Vec<_> = caller
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .filter(|site| site.evidence.slot.is_some())
            .cloned()
            .collect();
        let [site]: [_; 1] = sites
            .try_into()
            .unwrap_or_else(|sites| panic!("{}: {sites:?}", caller.name));
        site
    };
    let caller = row(&linked, "virtual_call");
    let [init] = caller.local().linked_initializers.as_slice() else {
        panic!("{caller:?}")
    };
    assert_eq!(
        (init.register, init.offset, init.table),
        (
            arch_common::abi::WIN64.args[0].0,
            0,
            relocate(tables[0].base)
        )
    );
    assert!(init.placed, "{init:?}");
    let site = virtual_site(caller);
    assert_eq!(
        site.targets,
        [ir_analysis::Pc(method.0, relocate(method.1))]
    );
    assert_eq!(site.evidence.linked_table, Some(init.table));
    let pc = format!("{:#x}", site.source.expect("linked call").1);
    let why: serde_json::Value =
        serde_json::from_str(&support::why(&serial, &pc, ir_sdk::ReportFormat::Json))?;
    let evidence = &why["observations"][0]["linked_table"];
    assert_eq!(evidence["library"], dependency.name);
    assert_eq!(evidence["table"], format!("{:#x}", tables[0].base));
    assert!(evidence.get("store").is_none() && evidence.get("export").is_none());
    assert_eq!(
        why["observations"][0]["site"]["targets"],
        serde_json::json!(site.targets)
    );
    let native = format!("dispatch.dll+0x1060 ({:#x})", method.1);
    let placed = format!("{:#x}", site.targets[0].1);
    for output in [
        support::why(&serial, &pc, ir_sdk::ReportFormat::Text),
        support::query(&serial, "--indirect-sites", Some("virtual_call")),
        support::query(&serial, "--function", Some("virtual_call")),
        support::query(&serial, "--function", Some(&placed)),
    ] {
        assert!(
            output.contains(&native) && !output.contains(&placed),
            "{output}"
        );
    }
    assert_eq!(site.completeness, ir_index::Completeness::Corroborated);
    assert!(site.evidence.conditions.linked_library && !site.evidence.conditions.proved_receipt);
    assert!(
        caller.machine().effects.unknown_call,
        "a structural candidate must not discharge an unknown call"
    );
    let incoming = format!("{:#x}", site.targets[0].1);
    for (flag, selector) in [
        ("--callees", "virtual_call"),
        ("--callers", incoming.as_str()),
    ] {
        let mut output = Vec::new();
        linked.query(flag, Some(selector), &mut output)?;
        let output = String::from_utf8(output)?;
        assert!(
            output.contains("linked-library corroboration")
                && output.contains(&native)
                && !output.contains(&placed),
            "{output}"
        );
    }
    for (name, kind, stack) in [
        ("stack_call", ir_index::SiteKind::ComputedCall, true),
        ("virtual_tail", ir_index::SiteKind::IndirectJump, false),
    ] {
        let owner = row(&linked, name);
        let dispatch = virtual_site(owner);
        assert_eq!(
            (dispatch.kind, dispatch.targets.as_slice()),
            (kind, site.targets.as_slice()),
            "{name}: {owner:?}"
        );
        assert_eq!(
            dispatch.evidence.conditions.stack_frame, stack,
            "{dispatch:?}"
        );
        for (flag, selector) in [("--callees", name), ("--callers", incoming.as_str())] {
            let mut output = Vec::new();
            linked.query(flag, Some(selector), &mut output)?;
            let output = String::from_utf8(output)?;
            assert!(
                output.contains(&native) && !output.contains(&placed),
                "{output}"
            );
            let edge = output
                .lines()
                .find(|line| {
                    line.contains("linked-library corroboration")
                        && (flag == "--callees" || line.contains(name))
                })
                .expect(&output);
            assert_eq!(
                edge.contains("ABI-conditional (stack frame)"),
                stack,
                "{edge}"
            );
        }
    }

    let mut reexport = linked.clone();
    reexport
        .exports
        .as_mut()
        .expect("exports")
        .tables
        .clone_from(&reexport.linked_dispatch);
    reexport.write(Vec::new())?;
    reexport.exports.as_mut().expect("exports").tables[0].targets[0].1 += 1;
    assert!(
        reexport
            .write(Vec::new())
            .expect_err("unknown dependency code entry")
            .contains("exported dispatch layout")
    );
    let linked_site = |index: &mut Index| {
        let row = index
            .functions
            .iter_mut()
            .find(|row| row.name == "virtual_call")
            .expect("virtual caller");
        row.edit_joined()
            .indirect_sites
            .iter_mut()
            .flatten()
            .position(|site| site.evidence.linked_table.is_some())
            .expect("linked slot")
    };
    for (offset, wrong_target) in [(1, false), (128 * 8, false), (0, true)] {
        let mut invalid = linked.clone();
        let site = linked_site(&mut invalid);
        let caller = invalid
            .functions
            .iter_mut()
            .find(|row| row.name == "virtual_call")
            .expect("virtual caller");
        let site = &mut caller.edit_joined().indirect_sites.as_mut().expect("sites")[site];
        site.evidence.slot.as_mut().expect("slot").offset = offset;
        if wrong_target {
            site.targets[0].1 += 1;
        }
        assert!(
            invalid
                .write(Vec::new())
                .expect_err("incorrect linked slot")
                .contains("invalid linked dispatch evidence")
        );
    }
    for over_cap in [false, true] {
        let mut invalid = linked.clone();
        let caller = invalid
            .functions
            .iter_mut()
            .find(|row| row.name == "virtual_call")
            .expect("virtual caller");
        if over_cap {
            caller.edit_local().linked_initializers.extend(
                (1..=ir_analysis::effects::MAX_OUT_WRITES as i64)
                    .map(|offset| ir_analysis::effects::LinkedInitializer { offset, ..*init }),
            );
        } else {
            caller.edit_local().linked_initializers.insert(
                0,
                ir_analysis::effects::LinkedInitializer {
                    placed: false,
                    ..*init
                },
            );
        }
        assert!(
            invalid
                .write(Vec::new())
                .expect_err("incorrect initializers")
                .contains("invalid linked object initializer")
        );
    }
    for name in [
        "mutable",
        "out_of_bounds",
        "conflict",
        "overwritten",
        "reload",
    ] {
        let caller = row(&linked, name);
        let site = virtual_site(caller);
        assert_eq!(
            site.completeness,
            ir_index::Completeness::Open,
            "{name}: {site:?}"
        );
        assert!(
            site.targets.is_empty() && site.evidence.linked_table.is_none(),
            "{name}: {site:?}"
        );
    }
    assert!(!row(&linked, "reload").local().linked_initializers[0].placed);

    // A discovery candidate may fall inside the placement window without
    // being the dependency's validated slot target.
    let mut mixed = linked;
    let slot = linked_site(&mut mixed);
    let caller = mixed
        .functions
        .iter_mut()
        .find(|row| row.name == "virtual_call")
        .expect("virtual caller");
    let joined = caller.edit_joined();
    let site = &mut joined.indirect_sites.as_mut().expect("sites")[slot];
    let local = ir_analysis::Pc(0, site.targets[0].1 + 1);
    site.targets.push(local);
    site.evidence.linked_table = None;
    joined.calls.push(ir_index::CallEdge {
        target: local,
        source: site.source.expect("source"),
        kind: ir_index::EdgeKind::StaticCall,
        location: None,
        reads: None,
        args: vec![],
    });
    let path = scratch.path("mixed.index");
    mixed.write(fs::File::create(&path)?)?;
    let cache = scratch.path("mixed.qidx");
    ir_index::WorkspaceSession::write_query_cache(&path, &cache)?;
    let raw = format!("{:#x}", local.1);
    for output in [
        support::why(&path, &pc, ir_sdk::ReportFormat::Text),
        support::query(&path, "--indirect-sites", Some("virtual_call")),
        support::query(&path, "--callees", Some("virtual_call")),
    ] {
        assert!(
            output.contains(&native)
                && output.contains(&raw)
                && !output.contains("dispatch.dll+0x1061"),
            "{output}"
        );
    }
    for option in ["--callers", "--function"] {
        let local = support::query(&path, option, Some(&raw));
        assert!(
            local.contains(&raw) && !local.contains("dispatch.dll+0x1061"),
            "{local}"
        );
        let placed_text = support::query(&path, option, Some(&placed));
        assert!(placed_text.contains(&native), "{placed_text}");
        assert_eq!(local, support::cached(&path, &cache, option, &raw));
        assert_eq!(placed_text, support::cached(&path, &cache, option, &placed));
    }

    // Even when a mixed row drops linked_table and no retained dispatch table
    // survives, the IndirectLinked edge still identifies the linked target.
    mixed.linked_dispatch.clear();
    mixed.linked_dispatch_entries.clear();
    for f in &mut mixed.functions {
        for site in f.edit_joined().indirect_sites.iter_mut().flatten() {
            site.evidence.linked_table = None;
            site.evidence.linked_exports.clear();
        }
    }
    let edge_path = scratch.path("mixed-edge-only.index");
    mixed.write(fs::File::create(&edge_path)?)?;
    let edge_cache = scratch.path("mixed-edge-only.qidx");
    ir_index::WorkspaceSession::write_query_cache(&edge_path, &edge_cache)?;
    for option in ["--callers", "--function"] {
        let local_text = support::query(&edge_path, option, Some(&raw));
        assert!(
            local_text.contains(&raw) && !local_text.contains("dispatch.dll+0x1061"),
            "{local_text}"
        );
        let placed_text = support::query(&edge_path, option, Some(&placed));
        assert!(placed_text.contains(&native), "{placed_text}");
        assert_eq!(
            local_text,
            support::cached(&edge_path, &edge_cache, option, &raw)
        );
        assert_eq!(
            placed_text,
            support::cached(&edge_path, &edge_cache, option, &placed)
        );
    }
    Ok(())
}

fn factory_dll(confined: bool) -> Vec<u8> {
    let mut image = PeBuilder::new(true);
    image.base = LIBRARY_BASE;
    image.module_name = "factory.dll";
    image.imports = vec![ImportModule {
        name: "heap.dll",
        symbols: &[ImportSymbol::Name("alloc"), ImportSymbol::Name("release")],
    }];
    image.exports = vec![
        Export {
            name: Some("make"),
            ordinal: 1,
            target: ExportTarget::Code(0x1000),
        },
        Export {
            name: Some("method"),
            ordinal: 2,
            target: ExportTarget::Code(0x1070),
        },
    ];
    let mut code = vec![0x53, 0x48, 0x83, 0xec, 0x20]; // push rbx; sub rsp,32
    let relative = |code: &mut Vec<u8>, opcode: &[u8], target: i32| {
        code.extend(opcode);
        code.extend((target - (0x1000 + code.len() as i32 + 4)).to_le_bytes());
    };
    code.extend([0xb9, 16, 0, 0, 0]); // mov ecx,16
    relative(&mut code, &[0xff, 0x15], 0x2100); // call [alloc]
    code.extend([0x48, 0x85, 0xc0, 0x74, 0]); // test rax,rax; jz null
    let null_edge = code.len() - 1;
    code.extend([0x48, 0x89, 0xc3, 0x48, 0x89, 0xc1]); // mov rbx,rax; mov rcx,rax
    let ctor = if confined { 0x1050 } else { 0x1060 };
    relative(&mut code, &[0xe8], ctor); // call ctor
    code.extend([0x85, 0xf6, 0x74, 0x09]); // test esi,esi; jz release
    code.extend([0x48, 0x89, 0xd8, 0x48, 0x83, 0xc4, 0x20, 0x5b, 0xc3]); // return rbx
    code.extend([0x48, 0x89, 0xd9]); // mov rcx,rbx
    relative(&mut code, &[0xff, 0x15], 0x2108); // call [release]
    code[null_edge] = (code.len() - null_edge - 1) as u8;
    code.extend([0x31, 0xc0, 0x48, 0x83, 0xc4, 0x20, 0x5b, 0xc3]); // return null
    image.runtime_functions = vec![
        RuntimeFunction {
            code: 0x1000..0x1000 + code.len() as u32,
            unwind: Unwind::Info(&[1, 5, 2, 0, 5, 0x32, 1, 0x30]),
        },
        RuntimeFunction {
            code: ctor as u32..ctor as u32 + if confined { 18 } else { 11 },
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        },
    ];
    code.resize(ctor as usize - 0x1000, 0xcc);
    relative(&mut code, &[0x48, 0x8d, 0x05], 0x6000); // lea rax,[table]
    code.extend([0x48, 0x89, 0x01]); // mov [rcx],rax
    if confined {
        relative(&mut code, &[0x48, 0x89, 0x0d], 0x7000);
    }
    // Keep the import binding window identical for both contract fixtures.
    image.section(".data", 0x7000, 0x100, READ_WRITE, vec![0; 8]);
    code.push(0xc3);
    code.resize(0x70, 0xcc);
    code.extend([0xb8, 42, 0, 0, 0, 0xc3]); // method
    image.section(".text", 0x1000, 0x200, CODE, code);
    image.dir64.push(0x6000);
    image.section(
        ".rdata",
        0x6000,
        0x100,
        READ_ONLY,
        (LIBRARY_BASE + 0x1070).to_le_bytes().to_vec(),
    );
    image.build()
}

fn factory_host(checked: bool, overwrite: bool) -> Vec<u8> {
    let mut image = PeBuilder::new(false);
    image.entry = 0x1000;
    image.imports = vec![ImportModule {
        name: "factory.dll",
        symbols: &[ImportSymbol::Name("make")],
    }];
    image.exports = vec![Export {
        name: Some("use_object"),
        ordinal: 1,
        target: ExportTarget::Code(0x1000),
    }];
    let mut code = vec![0x48, 0x83, 0xec, 0x28, 0xff, 0x15, 0xf6, 0x10, 0, 0]; // call [factory]
    if checked {
        code.extend([0x48, 0x85, 0xc0, 0x74, if overwrite { 12 } else { 9 }]); // test rax,rax; jz done
    }
    if overwrite {
        code.extend([0xc6, 0x00, 0]);
    } // partial overwrite [rax]
    code.extend([0x48, 0x89, 0xc1, 0x48, 0x8b, 0x00, 0xff, 0x50, 0]); // mov rcx,rax; mov rax,[rax]; call [rax+0]
    code.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]);
    image.runtime_functions.push(RuntimeFunction {
        code: 0x1000..0x1000 + code.len() as u32,
        unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]),
    });
    image.section(".text", 0x1000, 0x200, CODE, code);
    image.build()
}

// Keep the factory result in a nonvolatile register. The unrelated leaf
// neither reads the register nor observes any copy of the object.
// Its global write can alias a bare returned stamp, but not a proven
// unescaped allocation. A no-op would preserve both kinds of result.
fn intervening_host(escape: bool) -> Vec<u8> {
    let mut image = PeBuilder::new(false);
    image.entry = 0x1000;
    image.imports = vec![ImportModule {
        name: "factory.dll",
        symbols: &[ImportSymbol::Name("make")],
    }];
    image.exports = vec![Export {
        name: Some("use_object"),
        ordinal: 1,
        target: ExportTarget::Code(0x1000),
    }];
    let mut code = vec![
        0x53, 0x48, 0x83, 0xec, 0x20, 0xff, 0x15, 0xf5, 0x10, 0, 0, 0x48, 0x85, 0xc0, 0x74, 0,
        0x48, 0x89, 0xc3, 0x31, 0xc9,
    ];
    if escape {
        code.extend([0x48, 0x89, 0x1d]);
        code.extend((0x5000 - code.len() as i32 - 4).to_le_bytes());
    }
    code.push(0xe8);
    code.extend((0x60 - code.len() as i32 - 4).to_le_bytes());
    code.extend([0x48, 0x89, 0xd9, 0x48, 0x8b, 0x03, 0xff, 0x50, 0]);
    code[15] = (code.len() - 16) as u8;
    code.extend([0x48, 0x83, 0xc4, 0x20, 0x5b, 0xc3]);
    image.runtime_functions = vec![
        RuntimeFunction {
            code: 0x1000..0x1000 + code.len() as u32,
            unwind: Unwind::Info(&[1, 5, 2, 0, 5, 0x32, 1, 0x30]),
        },
        RuntimeFunction {
            code: 0x1060..0x1068,
            unwind: Unwind::Info(&[1, 0, 0, 0]),
        },
    ];
    code.resize(0x60, 0xcc);
    code.extend([0x48, 0x89, 0x0d]);
    code.extend((0x5008 - code.len() as i32 - 4).to_le_bytes());
    code.push(0xc3);
    image.section(".text", 0x1000, 0x200, CODE, code);
    image.section(".data", 0x6000, 0x100, READ_WRITE, vec![0; 16]);
    image.build()
}

fn why_fresh(index: &str, pc: u64) -> Result<()> {
    let selector = format!("{pc:#x}");
    for format in ["text", "json"] {
        let cli = support::why(
            index,
            &selector,
            if format == "text" {
                ir_sdk::ReportFormat::Text
            } else {
                ir_sdk::ReportFormat::Json
            },
        );
        assert!(
            cli.contains("declared-contract")
                && cli.contains("factory_depth")
                && cli.contains("non_escape")
                && cli.contains("fresh_unaliased")
                && cli.contains("unrelated addresses"),
            "{cli}"
        );
        if format == "text" {
            assert!(
                cli.contains("targets: [factory.dll+0x")
                    && cli.contains("writer=factory.dll+0x")
                    && cli.contains("table=factory.dll+0x6000")
                    && !cli.contains("0x7e0000"),
                "{cli}"
            );
        }
    }
    Ok(())
}

#[test]
fn nullable_factory_returns_a_declared_linked_dispatch_field() -> Result<()> {
    use ir_analysis::project::contracts::{
        Allocation, CalleeContract, DECLARED_CALLEE_CONTRACTS, DeclaredMemory, DeclaredRange,
        DeclaredWalk,
    };
    let scratch = Scratch::new()?;
    let (library, host, bare_path, index, reused) = (
        scratch.path("factory.dll"),
        scratch.path("host.exe"),
        scratch.path("bare.index"),
        scratch.path("factory.index"),
        scratch.path("reuse.index"),
    );
    fs::write(&library, factory_dll(false))?;
    Build::pe(&library, &bare_path).exports().run();
    let bare = read(&bare_path)?;
    assert!(row(&bare, "make").out_writes().is_empty() && !row(&bare, "make").machine().declared);
    for overwrite in [false, true] {
        fs::write(&host, factory_host(true, overwrite))?;
        Build::pe(&host, &index)
            .link(&format!("factory.dll={bare_path}"))
            .run();
        let linked = read(&index)?;
        let site = row(&linked, "use_object")
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .find(|s| s.evidence.slot.is_some())
            .expect("indirect dispatch");
        assert_eq!(
            site.completeness == ir_index::Completeness::Corroborated,
            !overwrite,
            "{site:?}"
        );
        assert_eq!(site.evidence.linked_exports.len(), usize::from(!overwrite));
        if !overwrite {
            let witness = site.evidence.linked_exports[0];
            assert!(witness.stamp.returned && site.evidence.conditions.linked_library);
            assert_eq!(witness.stamp.store.1 - witness.entry.1, 0x67);
            assert_eq!(site.targets[0].1 - witness.entry.1, 0x70);
        }
    }
    let project = scratch.0.join("project");
    fs::create_dir_all(project.join("facts"))?;
    fs::write(
        project.join("manifest.json"),
        serde_json::to_vec(&serde_json::json!({
            "version":1,"isa":"x86","abi":"win64","sha1":bare.header.semantic_contract.sha1,"load_base":LIBRARY_BASE,
            "contracts":[DECLARED_CALLEE_CONTRACTS]
        }))?,
    )?;
    let arg = arch_common::abi::WIN64.args[0].0;
    let reg = arch_common::abi::WIN64.results[0].0;
    let walk = DeclaredMemory::Ranges(vec![DeclaredRange::Walk(DeclaredWalk { walk: arg })]);
    let mut facts = String::new();
    for (name, allocator, mem, allocates) in [
        (
            "heap.dll!alloc",
            Allocation::Allocate {
                bytes: arg,
                count: None,
                result: reg,
                nullable: true,
                zeroed: false,
                exclusive: true,
            },
            DeclaredMemory::None,
            true,
        ),
        (
            "heap.dll!release",
            Allocation::Release {
                pointer: arg,
                null_noop: true,
            },
            walk,
            false,
        ),
    ] {
        let address = bare
            .objects
            .iter()
            .find(|object| object.name == name)
            .expect("bound import")
            .base;
        facts.push_str(&serde_json::to_string(&CalleeContract {
            address: ir_analysis::Pc(0, address),
            evidence: "synthetic allocator".into(),
            reads: vec![arg],
            writes: vec![reg],
            must_write: if allocates { vec![reg] } else { vec![] },
            returns: vec![],
            allocator: Some(allocator),
            noreturn: false,
            memory_reads: mem.clone(),
            memory_writes: mem,
        })?);
        facts.push('\n');
    }
    fs::write(project.join("facts/contracts.jsonl"), facts)?;
    let p = project.to_str().expect("UTF-8 path");
    Build::pe(&library, &index)
        .base(support::num(&format!("{:#x}", LIBRARY_BASE + 0x10000)))
        .project(p)
        .refused("loader placement mismatch");
    let parallel = scratch.path("parallel.index");
    let profile = scratch.path("warm.json");
    Build::pe(&library, &index)
        .project(p)
        .exports()
        .record()
        .jobs(1)
        .run();
    Build::pe(&library, &parallel)
        .project(p)
        .exports()
        .record()
        .jobs(12)
        .run();
    Build::pe(&library, &reused)
        .project(p)
        .exports()
        .replay(&parallel)
        .jobs(12)
        .profile(&profile)
        .run();
    assert_eq!(fs::read(&index)?, fs::read(&parallel)?);
    assert_eq!(fs::read(&parallel)?, fs::read(&reused)?);
    let run = serde_json::from_slice::<serde_json::Value>(&fs::read(&profile)?)?["run"].take();
    assert!(run["reused_sccs"].as_u64().is_some_and(|n| n > 0));
    assert_eq!(run["reanalyzed_sccs"], 0);
    assert_eq!(run["reuse_fallback"], false);
    assert!(
        run["reuse_misses"]
            .as_object()
            .is_some_and(|m| !m.is_empty() && m.values().all(|n| n == 0))
    );
    let made = read(&index)?;
    let factory = row(&made, "make");
    assert!(
        factory.machine().declared
            && factory.authority().is_restricted()
            && factory.out_writes().is_empty(),
        "{factory:?}"
    );
    let exports = made.exports.as_ref().expect("exports");
    assert_eq!(
        exports.tables.iter().map(|t| t.base).collect::<Vec<_>>(),
        [LIBRARY_BASE + 0x6000]
    );
    let flow = exports
        .symbols
        .iter()
        .find(|e| e.name.as_deref() == Some("make"))
        .and_then(|e| e.summary.as_ref()?.flow.as_ref())
        .expect("fresh export");
    let origin = flow.fresh.as_ref().expect("declared provenance");
    assert_eq!(
        (origin.min_bytes, origin.depth, origin.nullable),
        (16, 1, true)
    );
    assert!(
        flow.extents.is_empty()
            && flow
                .stamps
                .iter()
                .any(|s| s.returned && s.register == reg && s.offset == 0)
    );
    assert!(
        origin.fresh_unaliased
            && flow.stamps[0].stack_frame
            && flow.stamps[0].open_call_preservation
    );
    let mut invalid = read(&index)?;
    let release = invalid
        .header
        .semantic_contract
        .allocators
        .iter()
        .find(|(_, op)| matches!(op, Allocation::Release { .. }))
        .expect("release")
        .0;
    invalid
        .exports
        .as_mut()
        .expect("exports")
        .symbols
        .iter_mut()
        .find_map(|e| e.summary.as_mut()?.flow.as_mut()?.fresh.as_mut())
        .expect("certificate")
        .allocator = release;
    assert!(invalid.write(Vec::new()).is_err());
    for (bits, depth, min_bytes) in [(32, 1, 16), (64, 0, 16), (64, 1, 7)] {
        let mut malformed = read(&index)?;
        let flow = malformed
            .exports
            .as_mut()
            .expect("exports")
            .symbols
            .iter_mut()
            .find_map(|e| e.summary.as_mut()?.flow.as_mut()?.fresh.as_mut())
            .expect("certificate");
        flow.bits = bits;
        flow.depth = depth;
        flow.min_bytes = min_bytes;
        assert!(malformed.write(Vec::new()).is_err());
    }
    for (export, escaped, expect) in [
        (&bare_path, false, false),
        (&index, false, true),
        (&index, true, false),
    ] {
        fs::write(&host, intervening_host(escaped))?;
        let path = scratch.path("intervening.index");
        Build::pe(&host, &path)
            .link(&format!("factory.dll={export}"))
            .run();
        let linked = read(&path)?;
        let site = row(&linked, "use_object")
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .find(|s| s.evidence.slot.is_some())
            .expect("slot");
        if expect {
            assert_eq!(
                site.completeness,
                ir_index::Completeness::Corroborated,
                "{site:?}"
            );
            assert_eq!(
                site.evidence.fresh.as_ref().expect("fresh witness").depth,
                1
            );
            assert_eq!(
                site.targets[0].1 - site.evidence.linked_exports[0].entry.1,
                0x70
            );
            why_fresh(&path, site.source.expect("source").1)?;
            let text = support::query(&path, "--function", Some("use_object"));
            let witness = text
                .lines()
                .find(|line| line.trim_start().starts_with("value-flow "))
                .expect(&text);
            assert!(
                witness.contains(" -> factory.dll+")
                    && witness.contains("table=factory.dll+0x6000")
                    && witness.contains("slot=factory.dll+")
                    && !witness.contains("0x7e0000"),
                "{witness}"
            );
            assert!(
                site.evidence.conditions.fresh_unaliased && site.evidence.conditions.stack_frame
            );
            let mut wrong_width = read(&path)?;
            let table = site.evidence.linked_exports[0].stamp.table;
            wrong_width
                .linked_dispatch
                .iter_mut()
                .find(|t| t.base == table)
                .expect("placed table")
                .bits = 32;
            assert!(wrong_width.write(Vec::new()).is_err());
        } else {
            assert_eq!(site.completeness, ir_index::Completeness::Open, "{site:?}");
            assert!(site.evidence.fresh.is_none() && site.targets.is_empty());
        }
    }
    for (checked, overwrite, name) in [
        (true, false, "linked"),
        (false, false, "unchecked"),
        (true, true, "overwrite"),
    ] {
        fs::write(&host, factory_host(checked, overwrite))?;
        let linked = scratch.path(&format!("{name}.index"));
        Build::pe(&host, &linked)
            .link(&format!("factory.dll={index}"))
            .run();
        let linked = read(&linked)?;
        let f = row(&linked, "use_object");
        assert!(f.machine().declared && f.local().linked_library);
        let dispatched = f
            .joined()
            .indirect_sites
            .iter()
            .flatten()
            .find(|s| s.evidence.slot.is_some())
            .expect("virtual slot");
        let corroborated = checked && !overwrite;
        // The declared import is a load-bound dispatch premise, not a
        // scalar out-write summary. Require the exact returned stamp.
        assert!(f.authority().is_restricted() && f.transfers().return_range.is_none());
        assert_eq!(
            dispatched.evidence.linked_exports.len(),
            usize::from(corroborated),
            "{dispatched:?}"
        );
        if corroborated {
            let binding = dispatched.evidence.linked_exports[0];
            assert!(binding.stamp.returned && binding.stamp.table - binding.entry.1 == 0x5000);
            assert_eq!(dispatched.targets[0].1 - binding.entry.1, 0x70);
        }
        assert_eq!(
            dispatched.completeness == ir_index::Completeness::Corroborated,
            corroborated,
            "{dispatched:?}"
        );
        if corroborated {
            assert!(
                dispatched.evidence.conditions.declared_body
                    && dispatched.evidence.conditions.linked_library
            );
        }
    }
    fs::write(&library, factory_dll(true))?;
    Build::pe(&library, &bare_path).run();
    let mut manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(project.join("manifest.json"))?)?;
    manifest["sha1"] = read(&bare_path)?.header.semantic_contract.sha1.into();
    fs::write(
        project.join("manifest.json"),
        serde_json::to_vec(&manifest)?,
    )?;
    Build::pe(&library, &index).exports().project(p).run();
    let confined = read(&index)?;
    let cert = confined
        .exports
        .as_ref()
        .expect("exports")
        .symbols
        .iter()
        .find_map(|e| {
            e.summary
                .as_ref()?
                .flow
                .as_ref()?
                .fresh
                .as_ref()?
                .fresh_except_escaped_to
                .as_ref()
        })
        .expect("confined");
    assert_eq!(cert.publications[0].cell, LIBRARY_BASE + 0x7000);
    assert!(cert.derived_access_only_through_load);
    assert_eq!(cert.publications[0].bits, 64);
    assert_eq!(cert.publications[0].store.1, LIBRARY_BASE + 0x105a);
    fs::write(&host, intervening_host(false))?;
    let link = format!("factory.dll={index}");
    let serial = scratch.path("serial.idx");
    for (jobs, out) in [("1", &serial), ("4", &parallel), ("12", &parallel)] {
        Build::pe(&host, out)
            .link(&link)
            .jobs((jobs).parse().expect("count"))
            .record()
            .run();
        assert_eq!(fs::read(&serial)?, fs::read(out)?);
    }
    Build::pe(&host, &reused)
        .link(&link)
        .jobs(12)
        .replay(&parallel)
        .profile(&profile)
        .run();
    assert_eq!(fs::read(&serial)?, fs::read(&reused)?);
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&fs::read(&profile)?)?["run"]["reanalyzed_sccs"],
        0
    );
    let linked = read(&serial)?;
    let site = row(&linked, "use_object")
        .joined()
        .indirect_sites
        .iter()
        .flatten()
        .find(|s| s.evidence.fresh.is_some())
        .unwrap_or_else(|| {
            panic!(
                "missing dispatch: {:?}",
                linked
                    .functions
                    .iter()
                    .map(|r| (
                        r.entry,
                        &r.joined().transitive_globals,
                        &r.joined().indirect_sites
                    ))
                    .collect::<Vec<_>>()
            )
        });
    assert_eq!(site.completeness, ir_index::Completeness::Corroborated);
    let placed = site
        .evidence
        .fresh
        .as_ref()
        .expect("factory")
        .fresh_except_escaped_to
        .as_ref()
        .expect("placed escape");
    assert_eq!(
        placed.publications[0].cell,
        site.evidence.linked_exports[0].entry.1 + 0x6000
    );
    assert_eq!(placed.calls.len(), 1);
    assert!(placed.derived_access_only_through_load);
    assert_eq!(
        placed.calls[0].source.1,
        site.source.expect("transfer").1 - 11
    );
    why_fresh(&serial, site.source.expect("source").1)?;
    Ok(())
}

#[test]
fn copied_callbacks_replay_and_parallelize_without_closing_mutable_cells() -> Result<()> {
    let scratch = Scratch::new()?;
    let guest = scratch.path("callback.exe");
    let mut image = PeBuilder::new(false);
    let base = image.base;
    image.entry = 0x1000;
    let mut text = vec![0xcc; 0x100];
    let rip = |start: i32, body: &mut Vec<u8>, opcode: &[u8], destination: i32| {
        body.extend(opcode);
        body.extend((destination - start - body.len() as i32 - 4).to_le_bytes());
    };
    let mut copy = Vec::new();
    rip(0x1000, &mut copy, &[0x0f, 0x10, 0x05], 0x7000); // movups xmm0,[source]
    rip(0x1000, &mut copy, &[0x0f, 0x11, 0x05], 0x6000); // movups [dest],xmm0
    copy.push(0xc3);
    text[..copy.len()].copy_from_slice(&copy);
    for (i, start, name) in [
        (0, 0x1040, "use_first"),
        (1, 0x1060, "use_second"),
        (2, 0x1080, "use_adjacent"),
    ] {
        let mut caller = vec![0x48, 0x83, 0xec, 0x28];
        rip(start, &mut caller, &[0xff, 0x15], 0x6000 + 8 * i);
        caller.extend([0x48, 0x83, 0xc4, 0x28, 0xc3]);
        let at = (start - 0x1000) as usize;
        text[at..at + caller.len()].copy_from_slice(&caller);
        image.exports.push(Export {
            name: Some(name),
            ordinal: i as u32 + 1,
            target: ExportTarget::Code(start as u32),
        });
        image.runtime_functions.push(RuntimeFunction {
            code: start as u32..start as u32 + caller.len() as u32,
            unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]),
        });
    }
    for (i, (at, name)) in [(0x10a0, "first_callback"), (0x10b0, "second_callback")]
        .into_iter()
        .enumerate()
    {
        text[(at - 0x1000) as usize] = 0xc3;
        image.exports.push(Export {
            name: Some(name),
            ordinal: i as u32 + 4,
            target: ExportTarget::Code(at),
        });
    }
    image.section(".text", 0x1000, 0x100, CODE, text);
    image.section(".data", 0x6000, 0x100, READ_WRITE, vec![0; 24]);
    image.section(
        ".const",
        0x7000,
        0x100,
        READ_ONLY,
        [0x10a0, 0x10b0]
            .into_iter()
            .flat_map(|at| (base + at).to_le_bytes())
            .collect(),
    );
    fs::write(&guest, image.build())?;

    let (serial, parallel, replay) = (
        scratch.path("serial.index"),
        scratch.path("parallel.index"),
        scratch.path("replay.index"),
    );
    Build::pe(&guest, &serial).jobs(1).record().run();
    Build::pe(&guest, &parallel).jobs(12).record().run();
    Build::pe(&guest, &replay).jobs(12).replay(&serial).run();
    let expected = fs::read(&serial)?;
    assert_eq!(fs::read(&parallel)?, expected);
    assert_eq!(fs::read(&replay)?, expected);
    let index = read(&serial)?;
    assert!(
        index
            .functions
            .iter()
            .all(|f| f.joined().entry_coverage.is_none())
    );
    for (caller, target) in [
        ("use_first", "first_callback"),
        ("use_second", "second_callback"),
    ] {
        let [site] = row(&index, caller)
            .joined()
            .indirect_sites
            .as_deref()
            .unwrap_or(&[])
        else {
            panic!("expected one site in {caller}")
        };
        assert_eq!(site.completeness, ir_index::Completeness::Corroborated);
        assert_eq!(site.targets, [row(&index, target).entry]);
        assert_eq!(
            site.evidence.writers[0].source,
            Some(ir_analysis::Pc(0, base + 0x1007))
        );
        assert_eq!(
            site.reason,
            Some(IndirectReason::SingletonGlobalAssumingNoExternalRuntimeRegistrationOverride)
        );
    }
    let adjacent = row(&index, "use_adjacent")
        .joined()
        .indirect_sites
        .as_deref()
        .unwrap_or(&[]);
    assert_eq!(adjacent[0].completeness, ir_index::Completeness::Open);
    let selected = scratch.path("selected.index");
    Build::pe(&guest, &selected)
        .entry(support::num(&format!("{:#x}", base + 0x1000)))
        .symbol("use_first")
        .symbol("first_callback")
        .symbol("second_callback")
        .run();
    let selected = read(&selected)?;
    assert_eq!(
        row(&selected, "use_first")
            .joined()
            .indirect_sites
            .as_ref()
            .expect("call")[0]
            .completeness,
        ir_index::Completeness::Open
    );
    Ok(())
}

#[test]
fn aligned_out_proves_the_lifted_call_push_but_not_publication_of_the_cell() -> Result<()> {
    let scratch = Scratch::new()?;
    for (extra_store, expected) in [(false, true), (true, false)] {
        let mut image = PeBuilder::new(true);
        image.base = LIBRARY_BASE;
        image.module_name = "out.dll";
        image.imports = vec![ImportModule {
            name: "heap.dll",
            symbols: &[ImportSymbol::Name("aligned")],
        }];
        image.exports = vec![
            Export {
                name: Some("make"),
                ordinal: 1,
                target: ExportTarget::Code(0x1000),
            },
            Export {
                name: Some("method"),
                ordinal: 2,
                target: ExportTarget::Code(0x1070),
            },
        ];
        // Reserve home space and a separate, naturally aligned pointer cell.
        let mut code = vec![
            0x48, 0x83, 0xec, 0x38, 0x41, 0xb8, 16, 0, 0, 0, 0xba, 8, 0, 0, 0, 0x48, 0x8d, 0x4c,
            0x24, 0x20,
        ];
        if extra_store {
            code.extend([0x48, 0x89, 0x4c, 0x24, 0x28]);
        } // publish the cell address
        code.extend([0xff, 0x15]);
        code.extend((0x1100 - code.len() as i32 - 4).to_le_bytes());
        code.extend([0x85, 0xc0, 0x75, 0]); // test eax,eax; jne failure
        let failure = code.len() - 1;
        code.extend([
            0x48, 0x8b, 0x44, 0x24, 0x20, 0x48, 0xc7, 0x44, 0x24, 0x20, 0, 0, 0, 0,
        ]);
        code.extend([0x48, 0x8d, 0x0d]);
        code.extend((0x5000 - code.len() as i32 - 4).to_le_bytes());
        code.extend([0x48, 0x89, 0x08, 0x48, 0x83, 0xc4, 0x38, 0xc3]);
        code[failure] = (code.len() - failure - 1) as u8;
        code.extend([0x31, 0xc0, 0x48, 0x83, 0xc4, 0x38, 0xc3]);
        image.runtime_functions = vec![RuntimeFunction {
            code: 0x1000..0x1000 + code.len() as u32,
            unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x62, 0, 0]),
        }];
        code.resize(0x70, 0xcc);
        code.extend([0xb8, 42, 0, 0, 0, 0xc3]);
        image.section(".text", 0x1000, 0x200, CODE, code);
        image.dir64.push(0x6000);
        image.section(
            ".rdata",
            0x6000,
            0x100,
            READ_ONLY,
            (LIBRARY_BASE + 0x1070).to_le_bytes().to_vec(),
        );
        let library = scratch.path("out.dll");
        let index = scratch.path("out.index");
        fs::write(&library, image.build())?;
        Build::pe(&library, &index).run();
        let bare = read(&index)?;
        let address = bare
            .objects
            .iter()
            .find(|o| o.name == "heap.dll!aligned")
            .expect("out import")
            .base;
        let project = scratch.0.join("project");
        fs::create_dir_all(project.join("facts"))?;
        let mut manifest = serde_json::json!({"version":1,"isa":"x86","abi":"win64",
            "sha1":bare.header.semantic_contract.sha1,"contracts":["declared-callee-contracts"]});
        let mut contract = serde_json::json!({"address":[0,address],"evidence":"synthetic aligned allocation",
            "reads":[1,2,8],"writes":[0,1,2,8],"must_write":[0],"memory_reads":"none",
            "memory_writes":{"ranges":[{"register":1,"start":0,"end":8}]},
            "allocator":{"op":"aligned_out","slot":1,"alignment":2,"bytes":8,"status":0,"status_bits":32,"exclusive":true}});
        let path = project.join("facts/contracts.jsonl");
        let build = || Build::pe(&library, &index).exports().project(&project);
        fs::write(&path, serde_json::to_vec(&contract)?)?;
        fs::write(
            project.join("manifest.json"),
            serde_json::to_vec(&manifest)?,
        )?;
        build().refused("require load_base");
        manifest["load_base"] = LIBRARY_BASE.into();
        fs::write(
            project.join("manifest.json"),
            serde_json::to_vec(&manifest)?,
        )?;
        build().run();
        let made = read(&index)?;
        let found = made
            .exports
            .as_ref()
            .expect("exports")
            .symbols
            .iter()
            .find_map(|e| e.summary.as_ref()?.flow.as_ref()?.fresh.as_ref());
        assert_eq!(found.is_some(), expected, "{:?}", row(&made, "make"));
        contract["memory_writes"] = serde_json::json!("unknown");
        fs::write(path, serde_json::to_vec(&contract)?)?;
        build().refused("exclusive allocation");
    }
    Ok(())
}
