use std::{
    fs,
    io::{BufRead, BufReader, Write},
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Output, Stdio},
};

use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
mod eval_elf;

#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code, reason = "only fixture builders and RVA constants are used")]
mod pe_fixture;

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        for n in 0.. {
            let path = std::env::temp_dir().join(format!("custom-ir-{tag}-{}-{n}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(e) => panic!("temp dir: {e}"),
            }
        }
        unreachable!()
    }
    fn join(&self, name: &str) -> PathBuf { self.0.join(name) }
}

impl Drop for TempDir {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn path_str(path: &Path) -> &str { path.to_str().expect("UTF-8 path") }

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output().expect("run custom-ir")
}

fn ok_bytes(args: &[&str]) -> Vec<u8> {
    let out = run(args);
    assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
    out.stdout
}

fn ok_json(args: &[&str]) -> Value {
    serde_json::from_slice(&ok_bytes(args)).expect("JSON output")
}

struct Mcp {
    child: Child,
    stdin: Option<ChildStdin>,
    stdout: BufReader<ChildStdout>,
}

impl Mcp {
    fn start(args: &[&str]) -> Self {
        let mut child = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .arg("mcp")
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .expect("spawn mcp");
        let stdin = child.stdin.take();
        let stdout = BufReader::new(child.stdout.take().expect("stdout"));
        let mut client = Self { child, stdin, stdout };
        let init = client.request("initialize", json!({
            "protocolVersion": "2024-11-05",
            "capabilities": {},
            "clientInfo": {"name": "search-image-test", "version": "1"}
        }));
        assert_eq!(init["result"]["protocolVersion"], "2024-11-05");
        client.send(&json!({"jsonrpc": "2.0", "method": "notifications/initialized"}));
        client
    }

    fn send(&mut self, value: &Value) {
        let input = self.stdin.as_mut().expect("stdin");
        writeln!(input, "{value}").expect("write jsonrpc");
    }

    fn request(&mut self, method: &str, params: Value) -> Value {
        self.send(&json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}));
        let mut line = String::new();
        assert_ne!(self.stdout.read_line(&mut line).expect("read jsonrpc"), 0, "unexpected EOF");
        serde_json::from_str(&line).expect("jsonrpc response")
    }

    fn tool_text(&mut self, name: &str, arguments: Value, is_error: bool) -> String {
        let resp = self.request("tools/call", json!({"name": name, "arguments": arguments}));
        let result = &resp["result"];
        assert_eq!(result["isError"], is_error, "{resp}");
        let env: Value = serde_json::from_str(result["content"][0]["text"].as_str().expect("tool text"))
            .expect("MCP tool envelope JSON");
        env["output"].as_str().expect("MCP tool output string").to_owned()
    }

    fn finish(mut self) {
        drop(self.stdin.take());
        assert!(self.child.wait().expect("wait mcp").success());
    }
}

fn u32_at(buf: &mut [u8], at: usize, v: u32) { buf[at..at + 4].copy_from_slice(&v.to_le_bytes()); }
fn u64_at(buf: &mut [u8], at: usize, v: u64) { buf[at..at + 8].copy_from_slice(&v.to_le_bytes()); }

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
        for (field, val) in [(8, off), (16, va), (24, va), (32, size), (40, size), (48, 0x1000)] {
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
    let wide_le: Vec<u8> = "Wide.ogg\0".encode_utf16().flat_map(u16::to_le_bytes).collect();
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
fn search_image_text_encodings_suffix_expansion_scope_bytes_and_pointers() {
    let dir = TempDir::new("search-img");
    let elf = dir.join("search.elf");
    let index = dir.join("search.index");
    let cache = dir.join("search.qidx");
    fs::write(&elf, elf_search_fixture()).expect("write elf");
    let (elf_s, idx_s, cache_s) = (path_str(&elf), path_str(&index), path_str(&cache));
    eval_elf::build_index(elf_s, idx_s);
    ok_bytes(&["query", idx_s, "--write-query-cache", cache_s]);

    // Suffix expansion across UTF-8 & UTF-16LE, case-insensitive, control rejection, unterminated boundary.
    let ro = ok_json(&["search-image", "--elf", elf_s, "--text", ".OGG", "--ignore-case", "--format", "json"]);
    assert_eq!(ro["scope"], "concrete_readonly");
    assert_eq!(ro["index_bound"], false);
    let lits = ro["literals"].as_array().expect("literals");
    let theme = lits.iter().find(|h| h["literal_start"] == 0x402000).expect("theme.ogg");
    assert_eq!(theme["text"], "theme.ogg");
    assert_eq!(theme["match_offset"], 5);
    assert_eq!(theme["terminated"], true);
    assert_eq!(theme["encoding"], "utf8");
    let wide = lits.iter().find(|h| h["literal_start"] == 0x402010).expect("Wide.ogg");
    assert_eq!(wide["text"], "Wide.ogg");
    assert_eq!(wide["encoding"], "utf16le");
    assert_eq!(wide["match_offset"], 8);
    let bad = lits.iter().find(|h| h["literal_start"] == 0x402068).expect("bad\\x1bogg");
    assert!(bad.get("text").is_none(), "control-tainted literal must not emit text: {bad}");
    let tail = lits.iter().find(|h| h["literal_start"] == 0x402090).expect("tail.ogg");
    assert_eq!(tail["terminated"], false);
    assert!(!lits.iter().any(|h| h["literal_start"] == 0x403000), "writable .data must be excluded in readonly");

    // Initial scope includes writable .data marked initial_only.
    let init = ok_json(&["search-image", "--elf", elf_s, "--text", "mut.ogg", "--scope", "initial", "--format", "json"]);
    assert_eq!(init["total_matches"], 1);
    assert_eq!(init["literals"][0]["initial_only"], true);
    assert_eq!(init["literals"][0]["immutable"], false);

    // UTF-16BE decoding.
    let be = ok_json(&["search-image", "--elf", elf_s, "--text", "BeOk", "--encoding", "utf16be", "--format", "json"]);
    assert_eq!(be["total_matches"], 1);
    assert_eq!(be["literals"][0]["literal_start"], 0x402026);
    assert_eq!(be["literals"][0]["text"], "BeOk");

    // Raw bytes search.
    let raw = ok_json(&["search-image", "--elf", elf_s, "--bytes", "74 68 65 6d 65", "--format", "json"]);
    assert_eq!(raw["total_matches"], 1);
    assert_eq!(raw["literals"][0]["literal_start"], 0x402000);
    assert_eq!(raw["literals"][0]["encoding"], "bytes");

    // Joined query --literals (Archive + QIDX) including interior reference and phrasing invariant.
    let joined = ok_json(&["query", idx_s, "--elf", elf_s, "--literals", ".ogg", "--encoding", "utf8", "--format", "json"]);
    let joined_qidx = ok_json(&["query", idx_s, "--cache", cache_s, "--elf", elf_s, "--literals", ".ogg", "--encoding", "utf8", "--format", "json"]);
    assert_eq!(joined, joined_qidx);
    let jl = joined["literals"].as_array().expect("joined literals");
    let j_theme = jl.iter().find(|h| h["literal_start"] == 0x402000).expect("joined theme");
    assert_eq!(j_theme["reference_count"], 1, "interior reference at 0x402006 must join: {j_theme}");
    assert_eq!(j_theme["reference_status"], "recorded references");
    let j_unres = jl.iter().find(|h| h["literal_start"] == 0x402050).expect("unreferenced");
    assert_eq!(j_unres["reference_count"], 0);
    assert_eq!(j_unres["reference_status"], "no recorded references");
    for lit in jl {
        assert_ne!(lit["reference_status"], "definitely unreferenced", "{lit}");
    }

    let only_ref = ok_json(&["query", idx_s, "--elf", elf_s, "--literals", ".ogg", "--encoding", "utf8", "--referenced", "--format", "json"]);
    assert_eq!(only_ref["total_matches"], 2, "{only_ref}");

    // Pagination invariant: limit=0 reports next_offset: None and truncated_presentation: true.
    let zero = ok_json(&["query", idx_s, "--elf", elf_s, "--literals", ".ogg", "--limit", "0", "--format", "json"]);
    assert!(zero.get("literals").is_none(), "{zero}");
    assert!(zero.get("next_offset").is_none());
    assert_eq!(zero["truncated_presentation"], true);

    // Pointer search with index classifies matching code pointer cleanly.
    let ptr = ok_json(&["search-image", "--elf", elf_s, "--index", idx_s, "--pointer", "0x401000", "--format", "json"]);
    assert_eq!(ptr["total_matches"], 1);
    assert_eq!(ptr["pointers"][0]["address"], 0x402080);
    assert_eq!(ptr["pointers"][0]["classification"], "image_word_matching_code_pointer");
}

#[test]
fn search_image_handles_pe_import_holes_gba_arm_thumb_and_n64_o32_wide_pointers() {
    let dir = TempDir::new("search-arch");
    // 1) PE import hole bytes are excluded even when searching raw bytes or pointers.
    let pe_path = dir.join("fixture.pe");
    let pe_bytes = pe_fixture::fixture(true);
    fs::write(&pe_path, &pe_bytes).expect("pe");
    let pe_s = path_str(&pe_path);
    let pe_base = pe_fixture::IMAGE_BASE;
    let pe_ptr = ok_json(&["search-image", "--pe", pe_s, "--pointer", &format!("{:#x}", pe_base + u64::from(pe_fixture::ENTRY_RVA)), "--scope", "initial", "--format", "json"]);
    assert!(pe_ptr["pointers"].as_array().expect("ptrs").iter().any(|p| p["address"] == pe_base + u64::from(pe_fixture::RELOCATED_POINTER_RVA) && p["initial_only"] == true));
    let pe_ro_ptr = ok_json(&["search-image", "--pe", pe_s, "--pointer", &format!("{:#x}", pe_base + u64::from(pe_fixture::ENTRY_RVA)), "--format", "json"]);
    assert_eq!(pe_ro_ptr["total_matches"], 0, "writable .data pointer must not appear in readonly");

    // 2) GBA ARM/Thumb interworking candidate context.
    let gba_path = dir.join("cart.gba");
    let mut gba = vec![0u8; 0x140];
    gba[0x100..0x104].copy_from_slice(&0x0800_0200u32.to_le_bytes());
    gba[0x104..0x108].copy_from_slice(&0x0800_0201u32.to_le_bytes());
    fs::write(&gba_path, gba).expect("gba");
    let gba_res = ok_json(&["search-image", "--real", path_str(&gba_path), "--pointer", "0x08000201", "--format", "json"]);
    let gba_ptrs = gba_res["pointers"].as_array().expect("gba ptrs");
    assert_eq!(gba_ptrs.len(), 2, "{gba_res}");
    assert_eq!(gba_ptrs[0]["candidate_context"], "arm_or_even_word");
    assert_eq!(gba_ptrs[1]["candidate_context"], "thumb_interwork_bit0");

    // 3) N64 O32 big-endian 32-bit sign-extended pointers + wide-address JSON + readonly empty.
    let n64_path = dir.join("boot.z64");
    let mut n64 = vec![0u8; 0x1020];
    n64[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    n64[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    n64[0x1000..0x1004].copy_from_slice(&0x8000_0410u32.to_be_bytes());
    fs::write(&n64_path, n64).expect("n64");
    let n64_s = path_str(&n64_path);
    let n64_ro = ok_json(&["search-image", "--n64", n64_s, "--pointer", "0xffffffff80000410", "--format", "json"]);
    assert_eq!(n64_ro["total_matches"], 0);
    let n64_init = ok_json(&["search-image", "--n64", n64_s, "--pointer", "0xffffffff80000410", "--scope", "initial", "--format", "json"]);
    assert_eq!(n64_init["total_matches"], 1, "{n64_init}");
    assert_eq!(n64_init["pointers"][0]["address"], "0xffffffff80000400");
    assert_eq!(n64_init["pointers"][0]["target"], "0xffffffff80000410");
    assert_eq!(n64_init["pointers"][0]["big_endian"], true);
    assert_eq!(n64_init["pointers"][0]["initial_only"], true);
}

#[test]
fn cli_and_mcp_share_byte_identical_search_preview_and_xref_pointers() {
    let dir = TempDir::new("search-mcp");
    let elf = dir.join("search.elf");
    let index = dir.join("search.index");
    let cache = dir.join("search.qidx");
    fs::write(&elf, elf_search_fixture()).expect("elf");
    let (elf_s, idx_s, cache_s) = (path_str(&elf), path_str(&index), path_str(&cache));
    eval_elf::build_index(elf_s, idx_s);
    ok_bytes(&["query", idx_s, "--write-query-cache", cache_s]);

    for cache_args in [&[][..], &["--cache", cache_s][..]] {
        let mut mcp = Mcp::start(&[&["--elf", elf_s, "--index", idx_s][..], cache_args].concat());
        for format in ["text", "json"] {
            // read_image search parity
            let cli_s = String::from_utf8(ok_bytes(&["search-image", "--elf", elf_s, "--index", idx_s, "--text", ".ogg", "--format", format])).expect("utf8");
            let mcp_s = mcp.tool_text("read_image", json!({"mode": "search", "text": ".ogg", "format": format}), false);
            assert_eq!(mcp_s, cli_s, "read_image search format={format}");

            // --refs-from --preview parity
            let cli_r = String::from_utf8(ok_bytes(&["query", idx_s, "--elf", elf_s, "--refs-from", "0x401000", "--preview", "--format", format])).expect("utf8");
            let mcp_r = mcp.tool_text("query_index", json!({"option": "--refs-from", "arg": "0x401000", "preview": true, "format": format}), false);
            assert_eq!(mcp_r, cli_r, "refs-from --preview format={format}");

            // --xrefs image_preview + separated image_pointer_matches parity
            let cli_x = String::from_utf8(ok_bytes(&["query", idx_s, "--elf", elf_s, "--xrefs", "0x401000", "--format", format])).expect("utf8");
            let mcp_x = mcp.tool_text("query_index", json!({"option": "--xrefs", "arg": "0x401000", "format": format}), false);
            assert_eq!(mcp_x, cli_x, "xrefs format={format}");
            if format == "json" {
                let doc: Value = serde_json::from_str(&cli_x).expect("xrefs json");
                assert_eq!(doc["image_pointer_scope"], "concrete_readonly");
                assert_eq!(doc["image_pointer_matches"][0]["address"], 0x402080);
                assert_eq!(doc["references"].as_array().expect("refs").len(), 0, "raw pointer must never enter references");
            } else {
                assert!(cli_x.contains("Raw image pointer candidates"));
                assert!(cli_x.contains("NOT added to call graph"));
            }

            // --who-touches initial-image-bytes preview parity (text mode; --who-touches JSON requires --selector-breakdown).
            if format == "text" {
                let cli_w = String::from_utf8(ok_bytes(&["query", idx_s, "--elf", elf_s, "--who-touches", "0x402040"])).expect("utf8");
                let mcp_w = mcp.tool_text("query_index", json!({"option": "--who-touches", "arg": "0x402040"}), false);
                assert_eq!(mcp_w, cli_w, "who-touches text");
                assert!(cli_w.contains("menu.ogg"), "{cli_w}");
            }
        }
        // Reject request-supplied image or index paths.
        for bad in [
            json!({"text": ".ogg", "image": elf_s}),
            json!({"text": ".ogg", "index": idx_s}),
        ] {
            let resp = mcp.request("tools/call", json!({"name": "read_image", "arguments": bad}));
            assert_eq!(resp["error"]["code"], -32602, "{resp}");
        }
        mcp.finish();
    }

    // --refs-from --preview without a bound image fails cleanly.
    let no_img = run(&["query", idx_s, "--refs-from", "0x401000", "--preview"]);
    assert!(!no_img.status.success());
    assert!(String::from_utf8_lossy(&no_img.stderr).contains("--preview requires a matching guest image"));
}

#[test]
fn eval_call_sites_groups_results_and_overlay_search_finds_evaluated_strings() {
    let dir = TempDir::new("eval-overlay-search");
    let elf = dir.join("eval.elf");
    let index = dir.join("eval.index");
    let overlay = dir.join("overlay.json");
    fs::write(&elf, eval_elf::image()).expect("eval elf");
    let (elf_s, idx_s, ov_s) = (path_str(&elf), path_str(&index), path_str(&overlay));
    eval_elf::build_index(elf_s, idx_s);

    let grouped_json = ok_json(&[
        "eval", "--elf", elf_s, "--index", idx_s, "--eval-call-sites", "decrypt",
        "--write-overlay", ov_s, "--format", "json",
    ]);
    let groups = grouped_json["grouped_results"].as_array().expect("grouped_results");
    assert!(!groups.is_empty(), "{grouped_json}");
    assert!(groups.iter().any(|g| g["decoded"] == "Alpha"), "{groups:?}");

    let grouped_text = String::from_utf8(ok_bytes(&[
        "eval", "--elf", elf_s, "--index", idx_s, "--eval-call-sites", "decrypt", "--format", "text",
    ])).expect("utf8");
    assert!(grouped_text.contains("Grouped results"), "{grouped_text}");
    assert!(grouped_text.contains("Alpha"), "{grouped_text}");

    // overlay search finds decoded_string under kebab-case, snake_case, and PascalCase provenance filters.
    for prov in ["evaluated-constant", "evaluated_constant", "EvaluatedConstant"] {
        let found = ok_json(&[
            "overlay", "search", "--overlay", ov_s, "--pattern", "alpha",
            "--provenance", prov, "--kind", "site", "--format", "json",
        ]);
        assert!(found["total_matches"].as_u64().expect("total") >= 1, "prov={prov}: {found}");
        assert_eq!(found["matches"][0]["provenance"], "evaluated-constant");
        assert_eq!(found["matches"][0]["field"], "decoded_string");
    }
    let text_out = String::from_utf8(ok_bytes(&[
        "overlay", "search", "--overlay", ov_s, "--pattern", "Alpha", "--kind", "site",
    ])).expect("utf8");
    assert!(text_out.contains("evaluated-constant"), "{text_out}");
    assert!(text_out.contains("presentation-only"), "{text_out}");
    let bad_prov = run(&["overlay", "search", "--overlay", ov_s, "--provenance", "bogus"]);
    assert!(!bad_prov.status.success());
    assert!(String::from_utf8_lossy(&bad_prov.stderr).contains("--provenance"), "{}", String::from_utf8_lossy(&bad_prov.stderr));
}

#[test]
fn search_image_helium_b_regressions_utf16_truncation_flags_and_overlay_xref_header() {
    let dir = TempDir::new("search-ckptb");
    let elf = dir.join("reg.elf");
    let index = dir.join("reg.index");
    let overlay = dir.join("overlay.json");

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
    for (i, (off, va, flags, size)) in [(0x1000u64, TEXT, 5u32, 0x10u64), (0x2000, RODATA, 4, 0x320)].into_iter().enumerate() {
        let at = 64 + i * 56;
        u32_at(&mut img, at, 1);
        u32_at(&mut img, at + 4, flags);
        for (field, val) in [(8, off), (16, va), (24, va), (32, size), (40, size), (48, 0x1000)] {
            u64_at(&mut img, at + field, val);
        }
    }
    img[0x1000] = 0xc3;
    img[0x2000..0x2003].copy_from_slice(b"ab\0");
    let odd_wide: Vec<u8> = "Odd.ogg\0".encode_utf16().flat_map(u16::to_le_bytes).collect();
    img[0x2003..0x2003 + odd_wide.len()].copy_from_slice(&odd_wide);
    let non_ascii: Vec<u8> = "\u{6100}\0".encode_utf16().flat_map(u16::to_le_bytes).collect();
    img[0x2020..0x2020 + non_ascii.len()].copy_from_slice(&non_ascii);
    img[0x2040..0x2040 + 600].fill(b'a');
    img[0x2040 + 600..0x2040 + 604].copy_from_slice(b"end\0");
    u64_at(&mut img, 0x2300, TEXT);
    fs::write(&elf, &img).expect("elf");
    let (elf_s, idx_s, ov_s) = (path_str(&elf), path_str(&index), path_str(&overlay));
    eval_elf::build_index(elf_s, idx_s);

    // 1) Odd-offset UTF-16LE literal is found; trailing "b\0" legitimately decodes as UTF-16LE 'b'.
    let odd = ok_json(&["search-image", "--elf", elf_s, "--text", "Odd.ogg", "--encoding", "utf16le", "--format", "json"]);
    assert_eq!(odd["total_matches"], 1, "{odd}");
    assert_eq!(odd["literals"][0]["match_address"], 0x402003);
    assert_eq!(odd["literals"][0]["literal_start"], 0x402001);
    assert_eq!(odd["literals"][0]["text"], "bOdd.ogg");

    // 2) UTF-16 --ignore-case does not fold non-ASCII bytes across code-unit boundaries.
    let false_fold = ok_json(&["search-image", "--elf", elf_s, "--text", "\u{4100}", "--encoding", "utf16le", "--ignore-case", "--format", "json"]);
    assert_eq!(false_fold["total_matches"], 0, "{false_fold}");

    // 3) Left-truncated literal with right-hand NUL still reports truncated=true.
    let long = ok_json(&["search-image", "--elf", elf_s, "--text", "end", "--encoding", "utf8", "--format", "json"]);
    assert_eq!(long["total_matches"], 1, "{long}");
    assert_eq!(long["literals"][0]["terminated"], true);
    assert_eq!(long["literals"][0]["truncated"], true, "left-truncation must stay visible: {long}");

    // 4) Overlay global name containing " (0xdeadbeef)" cannot hijack text-mode --xrefs pointer lookup.
    ok_bytes(&["overlay", "init", "--output", ov_s, "--elf", elf_s]);
    ok_bytes(&["overlay", "set-global", "--overlay", ov_s, "--addr", "0x401000", "--name", "sneaky (0xdeadbeef)"]);
    let xtext = String::from_utf8(ok_bytes(&[
        "query", idx_s, "--elf", elf_s, "--overlay", ov_s, "--xrefs", "0x401000",
    ])).expect("utf8");
    assert!(xtext.contains("0x402300"), "structural target_addr must ignore overlay text: {xtext}");
    assert!(xtext.contains("sneaky (0xdeadbeef)"), "{xtext}");

    // 5) Incompatible/repeated flags are rejected cleanly on CLI and MCP.
    for bad in [
        &["search-image", "--elf", elf_s, "--pointer", "0x401000", "--encoding", "utf8"][..],
        &["search-image", "--elf", elf_s, "--pointer", "0x401000", "--ignore-case"][..],
        &["search-image", "--elf", elf_s, "--index", idx_s, "--pointer", "0x401000", "--referenced"][..],
        &["search-image", "--elf", elf_s, "--bytes", "00", "--encoding", "utf8"][..],
        &["search-image", "--elf", elf_s, "--text", "end", "--format", "text", "--format", "json"][..],
        &["query", idx_s, "--elf", elf_s, "--literals", "end", "--overlay", ov_s][..],
        &["query", idx_s, "--elf", elf_s, "--literals", "end", "--limit", "1", "--limit", "2"][..],
    ] {
        assert!(!run(bad).status.success(), "expected error for {bad:?}");
    }
    let mut mcp = Mcp::start(&["--elf", elf_s, "--index", idx_s]);
    for bad in [
        json!({"pointer": "0x401000", "encoding": "utf8"}),
        json!({"pointer": "0x401000", "ignore_case": true}),
        json!({"pointer": "0x401000", "referenced": true}),
        json!({"bytes": "00", "encoding": "utf8"}),
    ] {
        let resp = mcp.request("tools/call", json!({"name": "read_image", "arguments": bad}));
        assert_eq!(resp["error"]["code"], -32602, "{resp}");
    }
    mcp.finish();
}

#[test]
fn search_image_astra_sol_regressions_multiquery_batch_cap_o32_bidi_and_isolation() {
    let dir = TempDir::new("search-as");
    let elf = dir.join("search.elf");
    let index = dir.join("search.index");
    let overlay = dir.join("ov.json");
    fs::write(&elf, elf_search_fixture()).expect("elf");
    let (elf_s, idx_s, ov_s) = (path_str(&elf), path_str(&index), path_str(&overlay));
    eval_elf::build_index(elf_s, idx_s);

    // 1) Multi-query --xrefs enrichment works in every order without breaking JSON.
    for args in [
        &["query", idx_s, "--elf", elf_s, "--xrefs", "0x401000", "--stats", "--format", "json"][..],
        &["query", idx_s, "--elf", elf_s, "--stats", "--xrefs", "0x401000", "--format", "json"][..],
        &["query", idx_s, "--elf", elf_s, "--xrefs", "0x401000", "--xrefs", "0x402040", "--format", "json"][..],
    ] {
        let raw = String::from_utf8(ok_bytes(args)).expect("utf8");
        let docs: Vec<Value> = serde_json::Deserializer::from_str(&raw)
            .into_iter::<Value>()
            .map(|r| r.expect("valid JSON stream"))
            .collect();
        assert_eq!(docs.len(), 2, "{args:?}: {raw}");
        assert!(
            docs.iter().any(|d| d["image_pointer_matches"][0]["address"] == 0x402080),
            "{args:?}: {raw}"
        );
    }

    // 2) --batch supports --literals lines using the bound image and index.
    let single_lit = ok_json(&["query", idx_s, "--elf", elf_s, "--literals", ".ogg", "--encoding", "utf8", "--format", "json"]);
    let mut child = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["query", idx_s, "--elf", elf_s, "--batch", "--batch-format", "jsonl"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn batch");
    writeln!(child.stdin.as_mut().expect("stdin"), "[\"--literals\",\".ogg\",\"--encoding\",\"utf8\",\"--format\",\"json\"]").expect("write");
    drop(child.stdin.take());
    let batch_out = child.wait_with_output().expect("batch wait");
    assert!(batch_out.status.success(), "{}", String::from_utf8_lossy(&batch_out.stderr));
    let row: Value = serde_json::from_slice(&batch_out.stdout).expect("jsonl");
    assert_eq!(row["ok"], true, "{row}");
    let batch_lit: Value = serde_json::from_str(row["output"].as_str().expect("output")).expect("lit json");
    assert_eq!(batch_lit, single_lit);

    // 3) Over-limit text and byte needles are rejected cleanly before scanning.
    let long_pat = "a".repeat(513);
    assert!(!run(&["search-image", "--elf", elf_s, "--text", &long_pat]).status.success());
    let long_hex = "aa".repeat(513);
    assert!(!run(&["search-image", "--elf", elf_s, "--bytes", &long_hex]).status.success());

    // 4) scan_capped is visible in text and JSON (lower-bound phrasing).
    let zero_elf = dir.join("zero.elf");
    let mut z = vec![0u8; 0x6200];
    z[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    z[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut z, 20, 1);
    u64_at(&mut z, 24, 0x401000);
    u64_at(&mut z, 32, 64);
    z[52..58].copy_from_slice(&[64, 0, 56, 0, 2, 0]);
    for (i, (off, va, flags, size)) in [(0x1000u64, 0x401000u64, 5u32, 0x10u64), (0x2000, 0x402000, 4, 0x4100)].into_iter().enumerate() {
        let at = 64 + i * 56;
        u32_at(&mut z, at, 1);
        u32_at(&mut z, at + 4, flags);
        for (field, val) in [(8, off), (16, va), (24, va), (32, size), (40, size), (48, 0x1000)] {
            u64_at(&mut z, at + field, val);
        }
    }
    z[0x1000] = 0xc3;
    fs::write(&zero_elf, &z).expect("zero elf");
    let capped_txt = String::from_utf8(ok_bytes(&["search-image", "--elf", path_str(&zero_elf), "--bytes", "00"])).expect("utf8");
    assert!(capped_txt.contains("at least 4096 match(es)") && capped_txt.contains("scan stopped at 4096"), "{capped_txt}");

    // 5) Indexed N64 short and extended O32 pointer selectors classify identically.
    let n64_path = dir.join("o32.z64");
    let n64_idx = dir.join("o32.index");
    let mut n64 = vec![0u8; 0x1020];
    n64[..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    n64[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    for (i, op) in [0x03e0_0008u32, 0, 0x8000_0400u32].into_iter().enumerate() {
        n64[0x1000 + i * 4..0x1004 + i * 4].copy_from_slice(&op.to_be_bytes());
    }
    fs::write(&n64_path, &n64).expect("n64");
    ok_bytes(&["n64", "--n64", path_str(&n64_path), "--index-all", "--index-out", path_str(&n64_idx)]);
    let short_p = ok_json(&["search-image", "--n64", path_str(&n64_path), "--index", path_str(&n64_idx), "--scope", "initial", "--pointer", "0x80000400", "--format", "json"]);
    let ext_p = ok_json(&["search-image", "--n64", path_str(&n64_path), "--index", path_str(&n64_idx), "--scope", "initial", "--pointer", "0xffffffff80000400", "--format", "json"]);
    assert_eq!(short_p, ext_p);
    assert_eq!(short_p["pointers"][0]["classification"], "image_word_matching_code_pointer");

    // 6) Unstamped overlay enum name does not borrow member provenance, and bidi U+202E is escaped.
    ok_bytes(&["overlay", "init", "--output", ov_s, "--elf", elf_s]);
    ok_bytes(&["overlay", "set-enum", "--overlay", ov_s, "--name", "State", "--width", "32", "--member", "0=OK"]);
    let ov_enum = ok_json(&["overlay", "search", "--overlay", ov_s, "--kind", "enum", "--pattern", "State", "--provenance", "analyst", "--format", "json"]);
    assert_eq!(ov_enum["total_matches"], 0, "unstamped enum name must not inherit member provenance: {ov_enum}");
    let ov_un = ok_json(&["overlay", "search", "--overlay", ov_s, "--kind", "enum", "--pattern", "State", "--format", "json"]);
    assert_eq!(ov_un["matches"][0]["provenance"], "unstamped");
    ok_bytes(&["overlay", "set-site-note", "--overlay", ov_s, "--entry", "0x401000/ctx0", "--pc", "0x401000/ctx0", "--comment", "a\u{202e}b"]);
    let bidi_txt = String::from_utf8(ok_bytes(&["overlay", "search", "--overlay", ov_s, "--kind", "site", "--pattern", "a"])).expect("utf8");
    assert!(!bidi_txt.contains('\u{202e}') && bidi_txt.contains("\\u{202e}"), "{bidi_txt:?}");

    // 7) MCP Archive::Independent beside unrelated image B never leaks B's bytes into archive A queries.
    let other_elf = dir.join("other.elf");
    let mut other = elf_search_fixture();
    other[0x2040..0x2048].copy_from_slice(b"LEAKED!\0");
    fs::write(&other_elf, &other).expect("other elf");
    let mut mcp = Mcp::start(&["--elf", path_str(&other_elf), "--index", idx_s]);
    let prev_err = mcp.tool_text("query_index", json!({"option": "--refs-from", "arg": "0x401000", "preview": true}), true);
    assert!(prev_err.contains("--preview requires a matching guest image"), "{prev_err}");
    let xref_ind = mcp.tool_text("query_index", json!({"option": "--xrefs", "arg": "0x402040", "format": "json"}), false);
    assert!(!xref_ind.contains("LEAKED!") && !xref_ind.contains("image_preview"), "{xref_ind}");
    let wt_ind = mcp.tool_text("query_index", json!({"option": "--who-touches", "arg": "0x402040"}), false);
    assert!(!wt_ind.contains("LEAKED!"), "{wt_ind}");
    // Image-only read_image search, eval, and explain_why still work beside an independent archive without leaking foreign metadata; mixed/index-dependent queries reject cleanly.
    let img_only = mcp.tool_text("read_image", json!({"mode": "search", "text": "LEAKED!", "format": "json"}), false);
    assert!(img_only.contains("\"total_matches\":1"), "{img_only}");
    let eval_resp = mcp.request("tools/call", json!({"name": "eval", "arguments": {"entry": "0x401000"}}));
    assert_eq!(eval_resp["result"]["isError"], false, "{eval_resp}");
    let eval_env: Value = serde_json::from_str(eval_resp["result"]["content"][0]["text"].as_str().expect("eval env")).expect("json");
    assert!(eval_env["metadata"].is_null(), "independent archive metadata must not leak into eval: {eval_env}");
    let why_resp = mcp.request("tools/call", json!({"name": "explain_why", "arguments": {"target": "0x401000", "kind": "smt_proof", "format": "json"}}));
    assert_eq!(why_resp["result"]["isError"], false, "{why_resp}");
    let why_env: Value = serde_json::from_str(why_resp["result"]["content"][0]["text"].as_str().expect("why env")).expect("json");
    assert!(why_env["metadata"].is_null(), "independent archive metadata must not leak into explain_why: {why_env}");
    let why_ind = mcp.tool_text("explain_why", json!({"target": "0x401000", "kind": "indirect_site", "site": "0x401000"}), true);
    assert!(why_ind.contains("independent query-only archive"), "{why_ind}");
    let foreign_stats = mcp.request("tools/call", json!({"name": "query_index", "arguments": {"option": "stats"}}));
    assert_eq!(foreign_stats["result"]["isError"], false, "{foreign_stats}");
    let foreign_env: Value = serde_json::from_str(foreign_stats["result"]["content"][0]["text"].as_str().expect("stats env")).expect("json");
    let foreign_sha = foreign_env["metadata"]["sha1"]
        .as_str()
        .expect("foreign archive sha1 in query_index(stats) metadata")
        .to_owned();
    assert_eq!(foreign_sha.len(), 40, "{foreign_env}");
    // INDEPENDENT_REJECT and early-error envelopes on explain_why, inspect, check, and eval must never leak foreign archive metadata or SHA-1 in output.
    for (tool_name, args) in [
        ("explain_why", json!({"target": "0x401000", "kind": "indirect_site", "site": "0x401000"})),
        ("inspect", json!({"target": "0x401000"})),
        ("inspect", json!({"target": "0x401000", "revision_id": "deadbeef"})),
        ("eval", json!({"entry": "0x401000", "revision_id": "deadbeef"})),
        ("check", json!({"kind": "reach", "target": "0x401000", "query": "return", "use_caller_ranges": true})),
        ("check", json!({"kind": "reach", "target": "0x401000", "query": "not-a-valid-block::"})),
    ] {
        let resp = mcp.request("tools/call", json!({"name": tool_name, "arguments": args}));
        assert_eq!(resp["result"]["isError"], true, "{tool_name}: {resp}");
        let env: Value = serde_json::from_str(resp["result"]["content"][0]["text"].as_str().expect("env")).expect("json");
        assert!(env["metadata"].is_null(), "foreign metadata leaked on {tool_name}: {env}");
        let out_str = env["output"].as_str().unwrap_or_default();
        assert!(!out_str.contains(&foreign_sha), "foreign archive SHA-1 leaked in output of {tool_name}: {out_str}");
    }
    // Image-only check (isa_safety and reach without use_caller_ranges) suppresses foreign metadata and SHA-1.
    let isa_resp = mcp.request("tools/call", json!({"name": "check", "arguments": {"kind": "isa_safety", "target": "0x401000"}}));
    let isa_env: Value = serde_json::from_str(isa_resp["result"]["content"][0]["text"].as_str().expect("isa env")).expect("json");
    assert!(isa_env["metadata"].is_null(), "foreign metadata leaked on isa_safety: {isa_env}");
    assert!(!isa_env["output"].as_str().unwrap_or_default().contains(&foreign_sha), "foreign SHA-1 leaked in isa_safety: {isa_env}");
    let reach_resp = mcp.request("tools/call", json!({"name": "check", "arguments": {"kind": "reach", "target": "0x401000", "query": "return"}}));
    let reach_env: Value = serde_json::from_str(reach_resp["result"]["content"][0]["text"].as_str().expect("reach env")).expect("json");
    assert!(reach_env["metadata"].is_null(), "foreign metadata leaked on image-only check: {reach_env}");
    assert!(!reach_env["output"].as_str().unwrap_or_default().contains(&foreign_sha), "foreign SHA-1 leaked in image-only check: {reach_env}");
    // Patch create/inspect under Archive::Independent must not emit the foreign archive SHA-1 in patch.index_joins.
    let patch_resp = mcp.request("tools/call", json!({
        "name": "patch",
        "arguments": {
            "action": "create",
            "edits": [{"addr": "0x40100e", "original_hex": "c3", "replacement_hex": "90", "label": "nop"}]
        }
    }));
    assert_eq!(patch_resp["result"]["isError"], false, "{patch_resp}");
    let patch_env: Value = serde_json::from_str(patch_resp["result"]["content"][0]["text"].as_str().expect("patch env")).expect("json");
    assert!(patch_env["metadata"].is_null(), "foreign metadata leaked on patch: {patch_env}");
    let patch_out: Value = serde_json::from_str(patch_env["output"].as_str().expect("patch output")).expect("patch json");
    assert!(
        patch_out.get("index_joins").is_none() && !patch_out.to_string().contains(&foreign_sha),
        "foreign archive SHA-1 leaked into patch response: {patch_out}"
    );
    let rev_id = patch_out["revision_id"].as_str().expect("revision_id").to_owned();
    let patch_insp_resp = mcp.request("tools/call", json!({
        "name": "patch",
        "arguments": {"action": "inspect", "revision_id": rev_id}
    }));
    assert_eq!(patch_insp_resp["result"]["isError"], false, "{patch_insp_resp}");
    let patch_insp_env: Value = serde_json::from_str(patch_insp_resp["result"]["content"][0]["text"].as_str().expect("patch inspect env")).expect("json");
    let patch_insp_out: Value = serde_json::from_str(patch_insp_env["output"].as_str().expect("patch inspect output")).expect("patch inspect json");
    assert!(
        !patch_insp_out.to_string().contains(&foreign_sha),
        "foreign archive SHA-1 leaked into patch inspect: {patch_insp_out}"
    );
    let ref_err = mcp.tool_text("read_image", json!({"mode": "search", "text": "LEAKED!", "referenced": true}), true);
    assert!(ref_err.contains("referenced requires a matching index"), "{ref_err}");
    // Embedded NUL in text pattern is rejected cleanly.
    let nul_err = mcp.tool_text("read_image", json!({"mode": "search", "text": "A\u{0000}B"}), true);
    assert!(nul_err.contains("NUL"), "{nul_err}");
    mcp.finish();

    // --literals "--batch" consumes the needle before parsing workspace flags.
    let lit_batch_flag = ok_json(&["query", idx_s, "--elf", elf_s, "--literals", "--batch", "--format", "json"]);
    assert_eq!(lit_batch_flag["total_matches"], 0, "{lit_batch_flag}");
}
