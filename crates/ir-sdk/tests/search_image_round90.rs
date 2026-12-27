use EncodingChoice::{All, Utf8, Utf16Be, Utf16Le};
use ScopeChoice::{Initial, Readonly};
use ir_index::{
    QueryPresentation, WorkspaceSession,
    overlay::{GlobalNote, Overlay, OverlayProvenance, Stamped},
};
use ir_sdk::{
    ByteLen, Elf64, Gba, N64, Pe64, Program,
    ReportFormat::{self, Json, Text},
    Target,
    index::{self, IndexBuildRequest, IndexOutput},
    inspect::*,
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};
type Test<T = ()> = Result<T, Box<dyn std::error::Error>>;
fn request(mode: SearchMode, scope: ScopeChoice) -> SearchRequest {
    SearchRequest {
        mode,
        scope,
        referenced_only: false,
        limit: None,
        result_offset: 0,
    }
}
fn text(pattern: &str, encoding: EncodingChoice) -> SearchRequest {
    request(
        SearchMode::Text {
            pattern: pattern.into(),
            encoding,
            ignore_case: false,
        },
        Readonly,
    )
}
fn insensitive(pattern: &str, encoding: EncodingChoice) -> SearchRequest {
    request(
        SearchMode::Text {
            pattern: pattern.into(),
            encoding,
            ignore_case: true,
        },
        Readonly,
    )
}
fn ptr(address: u64, scope: ScopeChoice) -> SearchRequest {
    request(SearchMode::Pointer { address }, scope)
}
fn bytes(hex: &str) -> SearchRequest {
    request(SearchMode::Bytes { hex: hex.into() }, Readonly)
}
fn output(
    program: &Program<impl Target>,
    session: Option<&mut WorkspaceSession>,
    req: SearchRequest,
    format: ReportFormat,
) -> Test<Vec<u8>> {
    let mut out = Vec::new();
    search_bound(program.image(), session, req, format, &mut out)?;
    Ok(out)
}
fn run(
    program: &Program<impl Target>,
    session: Option<&mut WorkspaceSession>,
    req: SearchRequest,
) -> Test<Value> {
    Ok(serde_json::from_slice(&output(
        program, session, req, Json,
    )?)?)
}
fn indexed(program: &Program<impl Target>, path: &Path) -> Test<WorkspaceSession> {
    let mut build = IndexBuildRequest::new(program);
    build.output = Some(IndexOutput::new(path));
    build.build()?;
    Ok(index::open_index(path)?)
}
fn paired(program: &Program<Elf64>, dir: &TempDir) -> Test<(WorkspaceSession, WorkspaceSession)> {
    let file = dir.join("source.index");
    let cache = dir.join("cached.qidx");
    let source = indexed(program, &file)?;
    index::write_query_cache(&file, &cache)?;
    Ok((source, index::open_index_with_cache(&file, &cache)?))
}
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code, reason = "only fixture builders and RVA constants are used")]
mod pe_fixture;

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        for n in 0.. {
            let path =
                std::env::temp_dir().join(format!("custom-ir-{tag}-{}-{n}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(e) => panic!("temp dir: {e}"),
            }
        }
        unreachable!()
    }
    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn u32_at(buf: &mut [u8], at: usize, v: u32) {
    buf[at..at + 4].copy_from_slice(&v.to_le_bytes());
}
fn u64_at(buf: &mut [u8], at: usize, v: u64) {
    buf[at..at + 8].copy_from_slice(&v.to_le_bytes());
}

/// Synthetic x86-64 ELF with:
/// - `.text` at 0x401000: `lea rax, [rip -> 0x402006]` (interior reference inside "theme.ogg"),
///   `lea rcx, [rip -> 0x402040]` (reference to "menu.ogg"), `ret`.
/// - `.rodata` at 0x402000: UTF-8 "theme.ogg\0", UTF-16LE "Wide.ogg\0", UTF-16BE "BeOk\0",
///   UTF-8 "unreferenced.ogg\0", UTF-8 "menu.ogg\0", control-tainted "bad\x1bogg\0",
///   8-byte pointer word pointing to 0x401000 at 0x402080, non-terminated tail "tail.ogg".
/// - `.data` at 0x403000: writable "mut.ogg\0".
fn elf_search_fixture() -> Vec<u8> {
    const TEXT: u64 = 0x401000;
    const RODATA: u64 = 0x402000;
    const DATA: u64 = 0x403000;
    let mut img = vec![0u8; 0x3100];
    img[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    img[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut img, 20, 1);
    u64_at(&mut img, 24, TEXT);
    u64_at(&mut img, 32, 64);
    img[52..58].copy_from_slice(&[64, 0, 56, 0, 3, 0]);
    for (i, (off, va, flags, size)) in [
        (0x1000u64, TEXT, 5u32, 0x20u64),
        (0x2000, RODATA, 4, 0x98),
        (0x3000, DATA, 6, 0x20),
    ]
    .into_iter()
    .enumerate()
    {
        let at = 64 + i * 56;
        u32_at(&mut img, at, 1);
        u32_at(&mut img, at + 4, flags);
        for (field, val) in [
            (8, off),
            (16, va),
            (24, va),
            (32, size),
            (40, size),
            (48, 0x1000),
        ] {
            u64_at(&mut img, at + field, val);
        }
    }
    // lea rax, [rip + disp -> 0x402006] (interior of "theme.ogg")
    let disp1 = ((RODATA + 6) as i64 - (TEXT + 7) as i64) as i32;
    img[0x1000..0x1003].copy_from_slice(&[0x48, 0x8d, 0x05]);
    img[0x1003..0x1007].copy_from_slice(&disp1.to_le_bytes());
    // lea rcx, [rip + disp -> 0x402040] ("menu.ogg")
    let disp2 = ((RODATA + 0x40) as i64 - (TEXT + 14) as i64) as i32;
    img[0x1007..0x100a].copy_from_slice(&[0x48, 0x8d, 0x0d]);
    img[0x100a..0x100e].copy_from_slice(&disp2.to_le_bytes());
    img[0x100e] = 0xc3;

    // 0x402000: "theme.ogg\0"
    img[0x2000..0x200a].copy_from_slice(b"theme.ogg\0");
    // 0x402010: UTF-16LE "Wide.ogg\0"
    let wide_le: Vec<u8> = "Wide.ogg\0"
        .encode_utf16()
        .flat_map(u16::to_le_bytes)
        .collect();
    img[0x2010..0x2010 + wide_le.len()].copy_from_slice(&wide_le);
    // 0x402026: UTF-16BE "BeOk\0"
    let wide_be: Vec<u8> = "BeOk\0".encode_utf16().flat_map(u16::to_be_bytes).collect();
    img[0x2026..0x2026 + wide_be.len()].copy_from_slice(&wide_be);
    // 0x402030: "menu2" -> skip; 0x402040: "menu.ogg\0"
    img[0x2040..0x2049].copy_from_slice(b"menu.ogg\0");
    // 0x402050: "unreferenced.ogg\0"
    img[0x2050..0x2061].copy_from_slice(b"unreferenced.ogg\0");
    // 0x402068: "bad\x1b.ogg\0" (control byte makes decoded text None)
    img[0x2068..0x2071].copy_from_slice(b"bad\x1b.ogg\0");
    // 0x402080: raw 64-bit LE pointer to 0x401000
    u64_at(&mut img, 0x2080, TEXT);
    // 0x402090..0x402098: unterminated "tail.ogg" right at span end
    img[0x2090..0x2098].copy_from_slice(b"tail.ogg");
    // 0x403000: writable "mut.ogg\0"
    img[0x3000..0x3008].copy_from_slice(b"mut.ogg\0");
    img
}

#[test]
fn search_image_text_encodings_suffix_expansion_scope_bytes_and_pointers() -> Test {
    let dir = TempDir::new("search-img");
    let elf = Program::<Elf64>::from_elf_bytes(elf_search_fixture())?;
    let (mut index, mut cache) = paired(&elf, &dir)?;
    let ro = run(&elf, None, insensitive(".OGG", All))?;
    assert_eq!(ro["scope"], "concrete_readonly");
    assert_eq!(ro["index_bound"], false);
    let lits = ro["literals"].as_array().expect("literals");
    let theme = lits
        .iter()
        .find(|h| h["literal_start"] == 0x402000)
        .expect("theme.ogg");
    assert_eq!(theme["text"], "theme.ogg");
    assert_eq!(theme["match_offset"], 5);
    assert_eq!(theme["terminated"], true);
    assert_eq!(theme["encoding"], "utf8");
    let wide = lits
        .iter()
        .find(|h| h["literal_start"] == 0x402010)
        .expect("Wide.ogg");
    assert_eq!(wide["text"], "Wide.ogg");
    assert_eq!(wide["encoding"], "utf16le");
    assert_eq!(wide["match_offset"], 8);
    let bad = lits
        .iter()
        .find(|h| h["literal_start"] == 0x402068)
        .expect("bad\\x1bogg");
    assert!(
        bad.get("text").is_none(),
        "control-tainted literal must not emit text: {bad}"
    );
    let tail = lits
        .iter()
        .find(|h| h["literal_start"] == 0x402090)
        .expect("tail.ogg");
    assert_eq!(tail["terminated"], false);
    assert!(
        !lits.iter().any(|h| h["literal_start"] == 0x403000),
        "writable .data must be excluded in readonly"
    );

    // Initial scope includes writable .data marked initial_only.
    let init = run(
        &elf,
        None,
        SearchRequest {
            scope: Initial,
            ..text("mut.ogg", All)
        },
    )?;
    assert_eq!(init["total_matches"], 1);
    assert_eq!(init["literals"][0]["initial_only"], true);
    assert_eq!(init["literals"][0]["immutable"], false);

    // UTF-16BE decoding.
    let be = run(&elf, None, text("BeOk", Utf16Be))?;
    assert_eq!(be["total_matches"], 1);
    assert_eq!(be["literals"][0]["literal_start"], 0x402026);
    assert_eq!(be["literals"][0]["text"], "BeOk");

    // Raw bytes search.
    let raw = run(&elf, None, bytes("74 68 65 6d 65"))?;
    assert_eq!(raw["total_matches"], 1);
    assert_eq!(raw["literals"][0]["literal_start"], 0x402000);
    assert_eq!(raw["literals"][0]["encoding"], "bytes");

    // Joined query --literals (Archive + QIDX) including interior reference and phrasing invariant.
    let joined = run(&elf, Some(&mut index), text(".ogg", Utf8))?;
    let joined_qidx = run(&elf, Some(&mut cache), text(".ogg", Utf8))?;
    assert_eq!(joined, joined_qidx);
    let jl = joined["literals"].as_array().expect("joined literals");
    let j_theme = jl
        .iter()
        .find(|h| h["literal_start"] == 0x402000)
        .expect("joined theme");
    assert_eq!(
        j_theme["reference_count"], 1,
        "interior reference at 0x402006 must join: {j_theme}"
    );
    assert_eq!(j_theme["reference_status"], "recorded references");
    let j_unres = jl
        .iter()
        .find(|h| h["literal_start"] == 0x402050)
        .expect("unreferenced");
    assert_eq!(j_unres["reference_count"], 0);
    assert_eq!(j_unres["reference_status"], "no recorded references");
    for lit in jl {
        assert_ne!(lit["reference_status"], "definitely unreferenced", "{lit}");
    }

    let only_ref = run(
        &elf,
        Some(&mut index),
        SearchRequest {
            referenced_only: true,
            ..text(".ogg", Utf8)
        },
    )?;
    assert_eq!(only_ref["total_matches"], 2, "{only_ref}");

    // Pagination invariant: limit=0 reports next_offset: None and truncated_presentation: true.
    let zero = run(
        &elf,
        Some(&mut index),
        SearchRequest {
            limit: Some(0),
            ..text(".ogg", All)
        },
    )?;
    assert!(zero.get("literals").is_none(), "{zero}");
    assert!(zero.get("next_offset").is_none());
    assert_eq!(zero["truncated_presentation"], true);

    // Pointer search with index classifies matching code pointer cleanly.
    let ptr = run(&elf, Some(&mut index), ptr(0x401000, Readonly))?;
    assert_eq!(ptr["total_matches"], 1);
    assert_eq!(ptr["pointers"][0]["address"], 0x402080);
    assert_eq!(
        ptr["pointers"][0]["classification"],
        "image_word_matching_code_pointer"
    );
    Ok(())
}
#[test]
fn search_image_handles_pe_import_holes_gba_arm_thumb_and_n64_o32_wide_pointers() -> Test {
    let pe = Program::<Pe64>::from_pe_bytes(pe_fixture::fixture(true))?;
    let pe_base = pe_fixture::IMAGE_BASE;
    let target = pe_base + u64::from(pe_fixture::ENTRY_RVA);
    let pe_ptr = run(&pe, None, ptr(target, Initial))?;
    assert!(
        pe_ptr["pointers"]
            .as_array()
            .expect("ptrs")
            .iter()
            .any(
                |p| p["address"] == pe_base + u64::from(pe_fixture::RELOCATED_POINTER_RVA)
                    && p["initial_only"] == true
            )
    );
    let pe_ro_ptr = run(&pe, None, ptr(target, Readonly))?;
    assert_eq!(
        pe_ro_ptr["total_matches"], 0,
        "writable .data pointer must not appear in readonly"
    );

    // 2) GBA ARM/Thumb interworking candidate context.
    let mut gba = vec![0u8; 0x140];
    gba[0x100..0x104].copy_from_slice(&0x0800_0200u32.to_le_bytes());
    gba[0x104..0x108].copy_from_slice(&0x0800_0201u32.to_le_bytes());
    let cart =
        Program::<Gba>::from_gba_bytes(gba, None, ir_image::AdmissionPolicy::AllowRawCartridge)?;
    let gba_res = run(&cart, None, ptr(0x08000201, Readonly))?;
    let gba_ptrs = gba_res["pointers"].as_array().expect("gba ptrs");
    assert_eq!(gba_ptrs.len(), 2, "{gba_res}");
    assert_eq!(gba_ptrs[0]["candidate_context"], "arm_or_even_word");
    assert_eq!(gba_ptrs[1]["candidate_context"], "thumb_interwork_bit0");

    // 3) N64 O32 big-endian 32-bit sign-extended pointers + wide-address JSON + readonly empty.
    let mut n64 = vec![0u8; 0x1020];
    n64[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    n64[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    n64[0x1000..0x1004].copy_from_slice(&0x8000_0410u32.to_be_bytes());
    let rom = Program::<N64>::from_n64_bytes(n64)?;
    let n64_ro = run(&rom, None, ptr(0xffffffff80000410, Readonly))?;
    assert_eq!(n64_ro["total_matches"], 0);
    let n64_init = run(&rom, None, ptr(0xffffffff80000410, Initial))?;
    assert_eq!(n64_init["total_matches"], 1, "{n64_init}");
    assert_eq!(n64_init["pointers"][0]["address"], "0xffffffff80000400");
    assert_eq!(n64_init["pointers"][0]["target"], "0xffffffff80000410");
    assert_eq!(n64_init["pointers"][0]["big_endian"], true);
    assert_eq!(n64_init["pointers"][0]["initial_only"], true);
    Ok(())
}
#[test]
fn archive_and_cache_share_search_preview_and_structural_xrefs() -> Test {
    let elf = Program::<Elf64>::from_elf_bytes(elf_search_fixture())?;
    let dir = TempDir::new("parity");
    let (mut archive, mut cached) = paired(&elf, &dir)?;
    let reader = |address, length| exact_preview(elf.image(), address, ByteLen::new(length));
    for format in [Text, Json] {
        let search = output(&elf, Some(&mut archive), text(".ogg", All), format)?;
        assert_eq!(
            search,
            output(&elf, Some(&mut cached), text(".ogg", All), format)?
        );
        for (flag, name) in [
            ("--refs-from", "0x401000"),
            ("--xrefs", "0x401000"),
            ("--who-touches", "0x402040"),
        ] {
            if format == Json && flag == "--who-touches" {
                continue;
            }
            let query = |index: &mut WorkspaceSession| -> Test<String> {
                let mut out = Vec::new();
                index.query_with_presentation(
                    flag,
                    Some(name),
                    &mut out,
                    QueryPresentation {
                        image: Some(&reader),
                        json: format == Json,
                        ..Default::default()
                    },
                )?;
                Ok(String::from_utf8(out)?)
            };
            let plain = query(&mut archive)?;
            assert_eq!(plain, query(&mut cached)?);
            assert!(!plain.is_empty());
            if flag == "--who-touches" {
                assert!(plain.contains("menu.ogg"), "{plain}");
            }
        }
        let refs = index::query_xrefs(&mut archive, "0x401000", None)?;
        assert!(
            refs.rows.is_empty(),
            "raw words must not become semantic references"
        );
        let join = archive.literal_join_index()?;
        let (pointers, _, _, scope) =
            pointer_matches_for_xref(elf.image(), Some(&join), refs.address, None, 10);
        assert_eq!(scope, "concrete_readonly");
        assert_eq!(pointers[0].address, 0x402080);
    }
    Ok(())
}
#[test]
fn search_image_helium_b_regressions_utf16_truncation_flags_and_overlay_xref_header() -> Test {
    let dir = TempDir::new("search-ckptb");
    let index = dir.join("reg.index");
    // ELF with:
    // - odd-offset UTF-16LE "Odd.ogg\0" at 0x402003 (after "ab\0")
    // - U+6100 ("愀") at 0x402020 (must NOT match U+4100 "䄀" under --ignore-case)
    // - 600 'a' bytes + "end\0" starting at 0x402040 (left-truncated yet right-terminated)
    // - raw pointer to 0x401000 at 0x402300
    const TEXT: u64 = 0x401000;
    const RODATA: u64 = 0x402000;
    let mut img = vec![0u8; 0x2400];
    img[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    img[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut img, 20, 1);
    u64_at(&mut img, 24, TEXT);
    u64_at(&mut img, 32, 64);
    img[52..58].copy_from_slice(&[64, 0, 56, 0, 2, 0]);
    for (i, (off, va, flags, size)) in
        [(0x1000u64, TEXT, 5u32, 0x10u64), (0x2000, RODATA, 4, 0x320)]
            .into_iter()
            .enumerate()
    {
        let at = 64 + i * 56;
        u32_at(&mut img, at, 1);
        u32_at(&mut img, at + 4, flags);
        for (field, val) in [
            (8, off),
            (16, va),
            (24, va),
            (32, size),
            (40, size),
            (48, 0x1000),
        ] {
            u64_at(&mut img, at + field, val);
        }
    }
    img[0x1000] = 0xc3;
    img[0x2000..0x2003].copy_from_slice(b"ab\0");
    let odd_wide: Vec<u8> = "Odd.ogg\0"
        .encode_utf16()
        .flat_map(u16::to_le_bytes)
        .collect();
    img[0x2003..0x2003 + odd_wide.len()].copy_from_slice(&odd_wide);
    let non_ascii: Vec<u8> = "\u{6100}\0"
        .encode_utf16()
        .flat_map(u16::to_le_bytes)
        .collect();
    img[0x2020..0x2020 + non_ascii.len()].copy_from_slice(&non_ascii);
    img[0x2040..0x2040 + 600].fill(b'a');
    img[0x2040 + 600..0x2040 + 604].copy_from_slice(b"end\0");
    u64_at(&mut img, 0x2300, TEXT);
    let elf = Program::<Elf64>::from_elf_bytes(img)?;
    let mut idx = indexed(&elf, &index)?;
    let odd = run(&elf, None, text("Odd.ogg", Utf16Le))?;
    assert_eq!(odd["total_matches"], 1, "{odd}");
    assert_eq!(odd["literals"][0]["match_address"], 0x402003);
    assert_eq!(odd["literals"][0]["literal_start"], 0x402001);
    assert_eq!(odd["literals"][0]["text"], "bOdd.ogg");

    // 2) UTF-16 --ignore-case does not fold non-ASCII bytes across code-unit boundaries.
    let false_fold = run(&elf, None, insensitive("\u{4100}", Utf16Le))?;
    assert_eq!(false_fold["total_matches"], 0, "{false_fold}");

    // 3) Left-truncated literal with right-hand NUL still reports truncated=true.
    let long = run(&elf, None, text("end", Utf8))?;
    assert_eq!(long["total_matches"], 1, "{long}");
    assert_eq!(long["literals"][0]["terminated"], true);
    assert_eq!(
        long["literals"][0]["truncated"], true,
        "left-truncation must stay visible: {long}"
    );

    // 4) Overlay global name containing " (0xdeadbeef)" cannot hijack text-mode --xrefs pointer lookup.
    let mut overlay = Overlay::new(elf.image().digest())?;
    overlay.globals.insert(
        "0x401000".into(),
        GlobalNote {
            name: Some(Stamped::new(
                "sneaky (0xdeadbeef)".into(),
                OverlayProvenance::Analyst,
            )),
            ..Default::default()
        },
    );
    let mut header = Vec::new();
    idx.query_with_overlay(
        "--xrefs",
        Some("0x401000"),
        &mut header,
        false,
        Some(&overlay),
    )?;
    assert!(String::from_utf8(header)?.contains("sneaky (0xdeadbeef)"));
    let refs = index::query_xrefs(&mut idx, "0x401000", Some(&overlay))?;
    assert_eq!(refs.address, 0x401000);
    let (pointers, _, _, _) = pointer_matches_for_xref(elf.image(), None, refs.address, None, 10);
    assert_eq!(pointers[0].address, 0x402300);
    assert!(
        run(
            &elf,
            None,
            SearchRequest {
                referenced_only: true,
                ..ptr(0x401000, Readonly)
            }
        )
        .is_err()
    );
    assert!(
        run(
            &elf,
            None,
            SearchRequest {
                referenced_only: true,
                ..text("abc", All)
            }
        )
        .is_err()
    );
    Ok(())
}
#[test]
fn query_order_needle_limits_scan_cap_and_o32_isolation() -> Test {
    let dir = TempDir::new("order");
    let elf = Program::<Elf64>::from_elf_bytes(elf_search_fixture())?;
    let (mut archive, mut cached) = paired(&elf, &dir)?;
    let lit = run(&elf, Some(&mut archive), text(".ogg", Utf8))?;
    for session in [&mut archive, &mut cached] {
        for flags in [["--stats", "--xrefs"], ["--xrefs", "--stats"]] {
            let mut docs = Vec::new();
            for flag in flags {
                session.query_json(flag, (flag == "--xrefs").then_some("0x401000"), &mut docs)?;
            }
            let rows = serde_json::Deserializer::from_slice(&docs)
                .into_iter::<Value>()
                .collect::<Result<Vec<_>, _>>()?;
            assert_eq!(rows.len(), 2);
            assert!(rows.iter().any(|row| row["references"].is_array()));
            assert_eq!(lit, run(&elf, Some(session), text(".ogg", Utf8))?);
        }
    }
    assert!(run(&elf, None, text(&"a".repeat(513), All)).is_err());
    assert!(run(&elf, None, bytes(&"aa".repeat(513))).is_err());
    let mut z = vec![0u8; 0x6200];
    z[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    z[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut z, 20, 1);
    u64_at(&mut z, 24, 0x401000);
    u64_at(&mut z, 32, 64);
    z[52..58].copy_from_slice(&[64, 0, 56, 0, 2, 0]);
    for (i, (off, va, flags, size)) in [
        (0x1000u64, 0x401000u64, 5u32, 0x10u64),
        (0x2000, 0x402000, 4, 0x4100),
    ]
    .into_iter()
    .enumerate()
    {
        let at = 64 + i * 56;
        u32_at(&mut z, at, 1);
        u32_at(&mut z, at + 4, flags);
        for (field, val) in [
            (8, off),
            (16, va),
            (24, va),
            (32, size),
            (40, size),
            (48, 0x1000),
        ] {
            u64_at(&mut z, at + field, val);
        }
    }
    z[0x1000] = 0xc3;
    let zero = Program::<Elf64>::from_elf_bytes(z)?;
    let capped_txt = String::from_utf8(output(&zero, None, bytes("00"), Text)?)?;
    assert_eq!(run(&zero, None, bytes("00"))?["scan_capped"], true);
    assert!(
        capped_txt.contains("at least 4096 match(es)")
            && capped_txt.contains("scan stopped at 4096"),
        "{capped_txt}"
    );

    // 5) Indexed N64 short and extended O32 pointer selectors classify identically.
    let n64_idx = dir.join("o32.index");
    let mut n64 = vec![0u8; 0x1020];
    n64[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    n64[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    for (i, op) in [0x03e0_0008u32, 0, 0x8000_0400u32].into_iter().enumerate() {
        n64[0x1000 + i * 4..0x1004 + i * 4].copy_from_slice(&op.to_be_bytes());
    }
    let rom = Program::<N64>::from_n64_bytes(n64)?;
    let mut n64 = indexed(&rom, &n64_idx)?;
    let short_p = run(&rom, Some(&mut n64), ptr(0x80000400, Initial))?;
    let ext_p = run(&rom, Some(&mut n64), ptr(0xffffffff80000400, Initial))?;
    assert_eq!(short_p, ext_p);
    assert_eq!(
        short_p["pointers"][0]["classification"],
        "image_word_matching_code_pointer"
    );
    let mut other = elf_search_fixture();
    other[0x2040..0x2048].copy_from_slice(b"LEAKED!\0");
    let other = Program::<Elf64>::from_elf_bytes(other)?;
    for session in [&mut archive, &mut cached] {
        assert!(index::check_index_binding(other.image(), session.header()).is_err());
        assert!(
            run(
                &other,
                Some(session),
                SearchRequest {
                    referenced_only: true,
                    ..text("LEAKED!", All)
                }
            )
            .is_err()
        );
    }
    let local = run(&other, None, text("LEAKED!", All))?;
    assert_eq!(local["total_matches"], 1);
    let result = other.function(0x401000)?.eval().run()?;
    assert_eq!(result.image_sha1.as_deref(), Some(other.image().digest()));
    assert_ne!(result.image_sha1.as_deref(), Some(elf.image().digest()));
    assert_eq!(
        run(&elf, Some(&mut archive), text("--batch", All))?["total_matches"],
        0
    );
    Ok(())
}
