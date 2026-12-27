//! Round 68 (Stage B) — 10-scenario adversarial integration suite covering
//! `PatchSet` / `ImageRevision`, structural loader & view guards, matched GBA
//! authentication, local CLI re-analysis, `compare --base-vs-patch`, stale-index
//! disclosure, `Overlay v2` re-binding, GDB revision attestation, and `apply_revision`.
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{Read, Write},
    net::TcpListener,
    path::{Path, PathBuf},
    process::Command,
    sync::{Arc, Mutex},
    thread,
    time::Duration,
};

use arch_common::{image_sha1, registers::gba::THUMB};
use ir_image::{
    AdmissionPolicy, ImageBytes, ImageSource, LoadedExecutable, PatchEdit, PatchError, PatchSet,
    PlacementRequest, admit, hex_digest,
};
use ir_index::overlay::{
    FunctionNote, Overlay, OverlayProvenance, PcSelector, SiteNote, Stamped, StructDef, StructField,
};
use ir_workbench::workspace::patches::{
    PATCHED_OVERLAY_MARKER, PatchSetFile, read_patch_file, rebind_overlay_for_revision,
    write_patch_file,
};
use serde_json::{Value, json};

#[allow(dead_code)]
#[path = "support/eval_elf.rs"]
mod eval_elf;
#[path = "../../ir-image/tests/support/cartridge.rs"]
mod cartridge;
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let base = std::env::temp_dir();
        for n in 0.. {
            let p = base.join(format!("custom-ir-r68-{tag}-{}-{n}", std::process::id()));
            match fs::create_dir(&p) {
                Ok(()) => return Self(p),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create temp dir: {e}"),
            }
        }
        unreachable!()
    }
    fn join(&self, name: &str) -> PathBuf { self.0.join(name) }
}

impl Drop for TempDir {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

fn path_str(p: &Path) -> &str { p.to_str().expect("utf-8 path") }

fn sha1_hex(bytes: &[u8]) -> String { hex_digest(image_sha1(bytes)) }

fn run_cli(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(args).output().expect("run custom-ir")
}

#[path = "support/mcp_client.rs"]
mod mcp_client;
use mcp_client::McpClient;

fn hex_enc(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        use std::fmt::Write as _;
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn hex_dec(s: &str) -> Vec<u8> {
    let b = s.as_bytes();
    let mut out = Vec::with_capacity(b.len() / 2);
    for pair in b.as_chunks::<2>().0 {
        let hi = (pair[0] as char).to_digit(16).expect("hi") as u8;
        let lo = (pair[1] as char).to_digit(16).expect("lo") as u8;
        out.push((hi << 4) | lo);
    }
    out
}

fn rsp_frame(payload: &[u8]) -> Vec<u8> {
    let sum = payload.iter().fold(0u8, |a, &b| a.wrapping_add(b));
    let mut out = Vec::with_capacity(payload.len() + 4);
    out.push(b'$');
    out.extend_from_slice(payload);
    out.extend_from_slice(format!("#{sum:02x}").as_bytes());
    out
}

#[derive(Default)]
struct StubState {
    mem: BTreeMap<u64, u8>,
    regs: Vec<u8>,
    no_ack: bool,
    events: Vec<String>,
    breakpoints: BTreeSet<(u8, u64, u32)>,
}

fn spawn_rsp_stub(state: Arc<Mutex<StubState>>) -> (String, thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind stub");
    let addr = listener.local_addr().expect("addr").to_string();
    let h = thread::spawn(move || {
        let Ok((mut stream, _)) = listener.accept() else { return };
        let _ = stream.set_read_timeout(Some(Duration::from_secs(5)));
        let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));
        loop {
            let mut b = [0u8; 1];
            loop {
                match stream.read_exact(&mut b) {
                    Ok(()) if b[0] == b'$' => break,
                    Ok(()) => continue,
                    Err(_) => return,
                }
            }
            let mut pkt = Vec::new();
            loop {
                if stream.read_exact(&mut b).is_err() { return; }
                if b[0] == b'#' { break; }
                pkt.push(b[0]);
            }
            let mut csum = [0u8; 2];
            if stream.read_exact(&mut csum).is_err() { return; }
            let no_ack = state.lock().expect("lock").no_ack;
            if !no_ack && (stream.write_all(b"+").is_err() || stream.flush().is_err()) {
                return;
            }
            let cmd = String::from_utf8_lossy(&pkt).into_owned();
            if cmd == "D" || cmd == "k" {
                if cmd == "D" {
                    let _ = stream.write_all(&rsp_frame(b"OK"));
                    let _ = stream.flush();
                }
                break;
            }
            let mut st = state.lock().expect("lock");
            let reply = if cmd.starts_with("qSupported") {
                "PacketSize=400;swbreak+;hwbreak+;QStartNoAckMode+".into()
            } else if cmd == "QStartNoAckMode" {
                st.no_ack = true;
                "OK".into()
            } else if cmd == "qC" {
                "QC1".into()
            } else if cmd == "qfThreadInfo" {
                "m1".into()
            } else if cmd == "qsThreadInfo" {
                "l".into()
            } else if cmd.starts_with("Hg") {
                "OK".into()
            } else if cmd == "g" {
                hex_enc(&st.regs)
            } else if let Some(rest) = cmd.strip_prefix('m') {
                let (a_s, l_s) = rest.split_once(',').unwrap_or(("0", "0"));
                let a = u64::from_str_radix(a_s, 16).unwrap_or(0);
                let l = usize::from_str_radix(l_s, 16).unwrap_or(0);
                let mut out = Vec::with_capacity(l);
                let mut ok = true;
                for i in 0..l {
                    if let Some(&byte) = st.mem.get(&(a + i as u64)) {
                        out.push(byte);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok { hex_enc(&out) } else { "E0e".into() }
            } else if let Some(rest) = cmd.strip_prefix('M') {
                let (hdr, data_hex) = rest.split_once(':').unwrap_or(("", ""));
                let (a_s, _) = hdr.split_once(',').unwrap_or(("0", "0"));
                let a = u64::from_str_radix(a_s, 16).unwrap_or(0);
                let bytes = hex_dec(data_hex);
                st.events.push(format!("M:{a:#x}:{}", hex_enc(&bytes)));
                for (i, byte) in bytes.into_iter().enumerate() {
                    st.mem.insert(a + i as u64, byte);
                }
                "OK".into()
            } else if let Some(rest) = cmd.strip_prefix('Z') {
                let mut it = rest.split(',');
                let ty = it.next().and_then(|s| s.parse::<u8>().ok()).unwrap_or(0);
                let a = it.next().and_then(|s| u64::from_str_radix(s, 16).ok()).unwrap_or(0);
                let k = it.next().and_then(|s| u32::from_str_radix(s, 16).ok()).unwrap_or(0);
                st.events.push(format!("Z{ty}:{a:#x}"));
                st.breakpoints.insert((ty, a, k));
                "OK".into()
            } else if let Some(rest) = cmd.strip_prefix('z') {
                let mut it = rest.split(',');
                let ty = it.next().and_then(|s| s.parse::<u8>().ok()).unwrap_or(0);
                let a = it.next().and_then(|s| u64::from_str_radix(s, 16).ok()).unwrap_or(0);
                let k = it.next().and_then(|s| u32::from_str_radix(s, 16).ok()).unwrap_or(0);
                st.events.push(format!("z{ty}:{a:#x}"));
                st.breakpoints.remove(&(ty, a, k));
                "OK".into()
            } else if cmd == "c" || cmd == "vCont;c" || cmd.starts_with("vCont;c:") {
                if st.breakpoints.iter().any(|&(ty, a, _)| ty == 0 && a == 0x0800_0100)
                    && st.regs.len() >= 168
                {
                    st.regs[60..64].copy_from_slice(&0x0800_0100u32.to_le_bytes());
                    st.regs[164..168].copy_from_slice(&0x20u32.to_le_bytes());
                    "T05thread:1;swbreak:;".into()
                } else {
                    "S05".into()
                }
            } else {
                String::new()
            };
            drop(st);
            if stream.write_all(&rsp_frame(reply.as_bytes())).is_err() || stream.flush().is_err() {
                return;
            }
        }
    });
    (addr, h)
}

/// Scenario 1: Overlapping, unsorted, empty, length-mismatched, no-op, and original-mismatch edits rejected.
#[test]
fn scenario01_patch_set_validation_rejects_malformed_and_mismatched_edits() {
    assert_eq!(PatchEdit::new(0x401000, vec![], vec![], None), Err(PatchError::EmptyEdit { addr: 0x401000 }));
    assert_eq!(
        PatchEdit::new(0x401000, vec![0x90], vec![0x90, 0x90], None),
        Err(PatchError::LengthMismatch { addr: 0x401000, original_len: 1, replacement_len: 2 })
    );
    assert_eq!(PatchEdit::new(0x401000, vec![0x90], vec![0x90], None), Err(PatchError::NoOpEdit { addr: 0x401000 }));

    let e1 = PatchEdit::new(0x40115a, vec![0xb8, 0x2a], vec![0xb8, 0x2b], None).expect("e1");
    let e2 = PatchEdit::new(0x40115b, vec![0x2a], vec![0x2c], None).expect("e2");
    let e3 = PatchEdit::new(0x401150, vec![0x8d], vec![0x90], None).expect("e3");
    assert!(matches!(PatchSet::from_edits(vec![e1.clone(), e2]), Err(PatchError::UnsortedOrOverlapping { .. })));
    assert!(matches!(PatchSet::from_edits(vec![e1.clone(), e3]), Err(PatchError::UnsortedOrOverlapping { .. })));

    let elf = eval_elf::image();
    let base = admit(ImageSource::Elf(&elf), PlacementRequest::default(), AdmissionPolicy::default()).expect("admit elf");
    // Byte at 0x40115a is 0xb8 0x2a 0x00 0x00 0x00; pass wrong original byte.
    let wrong = PatchEdit::new(0x40115a, vec![0xb8, 0xff], vec![0xb8, 0x2b], None).expect("wrong");
    assert!(matches!(
        base.with_patch_set(PatchSet::from_edits(vec![wrong]).expect("ps")),
        Err(PatchError::OriginalMismatch { addr: 0x40115a, offset: 1, expected: 0xff, actual: 0x2a })
    ));
}

/// Scenario 2 & Scenario 3: Structural loader/MMIO edits rejected across ELF/PE/GBA/N64,
/// and StaticDispatchView vs NumericView separation + synthetic import refusal stay intact.
#[test]
fn scenario02_03_structural_guards_and_view_separation() {
    // ELF header/phdr refusal.
    let elf = eval_elf::image();
    let base_elf = admit(ImageSource::Elf(&elf), PlacementRequest::default(), AdmissionPolicy::default()).expect("elf");
    for bad_va in [0x400000u64, 0x400040u64] {
        let e = PatchEdit::new(bad_va, vec![0x00], vec![0x01], None).expect("e");
        assert!(matches!(
            base_elf.with_patch_set(PatchSet::from_edits(vec![e]).expect("ps")),
            Err(PatchError::StructuralRegion { .. } | PatchError::UnmappedAddress { .. })
        ));
    }

    // PE header, IAT, pdata, CFG slot structural guards + StaticDispatchView vs NumericView separation.
    let pe_bytes = pe_fixture::fixture(true);
    let base_pe = admit(ImageSource::Pe(&pe_bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("pe");
    for rva in [pe_fixture::NAMED_IAT_RVA, pe_fixture::CFG_SLOT_RVA, pe_fixture::PDATA_RVA] {
        let va = pe_fixture::IMAGE_BASE + u64::from(rva);
        let edit = PatchEdit::new(va, vec![0x00], vec![0x01], None).expect("edit");
        let err = base_pe.with_patch_set(PatchSet::from_edits(vec![edit]).expect("ps")).err().expect("must reject");
        assert!(
            matches!(err, PatchError::StructuralRegion { .. } | PatchError::SyntheticImport { .. } | PatchError::OriginalMismatch { .. } | PatchError::UnmappedAddress { .. }),
            "unexpected error at RVA {rva:#x}: {err:?}"
        );
        assert!(
            !matches!(err, PatchError::OriginalMismatch { .. }),
            "structural/import guard must fire before original byte check at RVA {rva:#x}"
        );
    }
    let entry_va = pe_fixture::IMAGE_BASE + u64::from(pe_fixture::ENTRY_RVA);
    let orig_byte = base_pe.locate(entry_va).expect("entry byte").1.bytes[0];
    let repl_byte = orig_byte ^ 0x01;
    let rev_pe = base_pe
        .with_patch_set(PatchSet::from_edits(vec![PatchEdit::new(entry_va, vec![orig_byte], vec![repl_byte], None).expect("e")]).expect("ps"))
        .expect("patch PE code");
    let patched_pe = rev_pe.admitted_image();
    let covers = |spans: &[(u64, &[u8])], rva: u32| {
        spans.iter().any(|&(at, bytes)| (at..at + bytes.len() as u64).contains(&(pe_fixture::IMAGE_BASE + u64::from(rva))))
    };
    assert!(covers(patched_pe.static_dispatch().spans(), pe_fixture::NAMED_IAT_RVA));
    assert!(!covers(patched_pe.numeric().spans(), pe_fixture::NAMED_IAT_RVA));
    let ImageBytes::Pe(pe_inner) = patched_pe.bytes() else { panic!("PE") };
    let loaded = LoadedExecutable::Pe(pe_inner);
    assert!(!loaded.admits_numeric(patched_pe.executable().ranges(), patched_pe.static_dispatch().spans()));
    assert!(loaded.admits_numeric(patched_pe.executable().ranges(), patched_pe.numeric().spans()));

    // GBA header + GPIO MMIO window 0x0800_0000..0x0800_0100 refusal.
    let mut rom = vec![0u8; 0x200];
    rom[0x100..0x102].copy_from_slice(&[0x70, 0x47]);
    let base_gba = admit(ImageSource::Gba { rom: &rom, symbols: None }, PlacementRequest::default(), AdmissionPolicy::AllowRawCartridge).expect("gba");
    for bad in [0x0800_0000u64, 0x0800_00c4u64, 0x0800_00ffu64] {
        let e = PatchEdit::new(bad, vec![0x00], vec![0x01], None).expect("e");
        assert!(matches!(
            base_gba.with_patch_set(PatchSet::from_edits(vec![e]).expect("ps")),
            Err(PatchError::StructuralRegion { .. })
        ));
    }

    // N64 boot header + SP DMEM alias + cart header alias refusal.
    let mut n64 = vec![0u8; ir_image::n64::BOOT_START + 8];
    n64[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    n64[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    n64[ir_image::n64::BOOT_START..ir_image::n64::BOOT_START + 4].copy_from_slice(&0x03e0_0008u32.to_be_bytes());
    let base_n64 = admit(ImageSource::N64(n64), PlacementRequest::default(), AdmissionPolicy::default()).expect("n64");
    for bad in [0x0u64, 0x40u64, 0xffff_ffff_a400_0040u64, 0xffff_ffff_b000_0000u64] {
        let e = PatchEdit::new(bad, vec![0x00], vec![0x01], None).expect("e");
        assert!(matches!(
            base_n64.with_patch_set(PatchSet::from_edits(vec![e]).expect("ps")),
            Err(PatchError::StructuralRegion { .. })
        ), "N64 must reject {bad:#x}");
    }
}

/// Scenario 4: Matched GBA (ROM, ELF) rejects mismatch before patching, marks patched symbols stale,
/// and works through inspect/eval/compare without widening numeric view.
#[test]
fn scenario04_matched_gba_mismatch_and_staleness() {
    let dir = TempDir::new("gba");
    let start = gba_image::FOLDABLE_START as u32;
    // movs r0, #1; bx lr (0x2001, 0x4770 in Thumb LE)
    let code = [0x01u8, 0x20, 0x70, 0x47];
    let (elf_bytes, mut rom_bytes) = cartridge::cartridge(&code, &[
        ("$t", start, 0, 0),
        ("entry", start | 1, 4, 0x12),
    ]);
    let mut bad_rom = rom_bytes.clone();
    bad_rom[0x100] ^= 0xff;
    assert!(admit(ImageSource::Gba { rom: &bad_rom, symbols: Some(&elf_bytes) }, PlacementRequest::default(), AdmissionPolicy::RequireMatchedCartridge).is_err());

    // Pad ROM tail past ELF .text so we can check numeric() does not widen to trailing ROM bytes.
    rom_bytes.resize(0x200, 0xaa);
    let base = admit(ImageSource::Gba { rom: &rom_bytes, symbols: Some(&elf_bytes) }, PlacementRequest::default(), AdmissionPolicy::RequireMatchedCartridge).expect("matched gba");
    let edit = PatchEdit::new(u64::from(start), vec![0x01, 0x20], vec![0x02, 0x20], Some("ret_2".into())).expect("edit");
    let ps = PatchSet::from_edits(vec![edit]).expect("ps");
    let rev = base.with_patch_set(ps.clone()).expect("rev");
    assert!(rev.is_symbol_patched(u64::from(start), 4));
    assert!(!rev.is_symbol_patched(u64::from(start) + 0x20, 4));
    // Patched matched GBA static_dispatch view must remain strictly bounded to ELF-verified spans (4B),
    // never widened to the 0x100B trailing ROM tail; numeric() stays identical in geometry to base.
    let sd_len: usize = rev.admitted_image().static_dispatch().spans().iter().map(|(_, s)| s.len()).sum();
    let base_num_len: usize = base.numeric().spans().iter().map(|(_, s)| s.len()).sum();
    let num_len: usize = rev.admitted_image().numeric().spans().iter().map(|(_, s)| s.len()).sum();
    assert_eq!(sd_len, 4, "patched matched GBA static_dispatch view must stay ELF-bounded");
    assert_eq!(num_len, base_num_len, "patched matched GBA numeric view must preserve base geometry");

    let elf_p = dir.join("gba.elf");
    let rom_p = dir.join("gba.gba");
    let patch_p = dir.join("ret2.json");
    fs::write(&elf_p, &elf_bytes).expect("write elf");
    fs::write(&rom_p, &rom_bytes).expect("write rom");
    let file = PatchSetFile::from_patch_set(Some("ret2".into()), &base, &ps);
    write_patch_file(&patch_p, &file).expect("write patch");

    let cmp = run_cli(&[
        "compare", "--base-vs-patch", "--patch", path_str(&patch_p),
        "--gba-elf", path_str(&elf_p), "--gba-rom", path_str(&rom_p),
        "--symbol", "entry", "--mode", "thumb", "--format", "json",
    ]);
    assert_eq!(cmp.status.code(), Some(1), "1 != 2 must refute: {}", String::from_utf8_lossy(&cmp.stderr));

    // Odd Thumb-tagged entry address normalizes bit 0 instead of failing alignment.
    let cmp_odd = run_cli(&[
        "compare", "--base-vs-patch", "--patch", path_str(&patch_p),
        "--gba-elf", path_str(&elf_p), "--gba-rom", path_str(&rom_p),
        "--entry", &format!("{:#x}", start | 1), "--format", "json",
    ]);
    assert_eq!(cmp_odd.status.code(), Some(1), "odd Thumb entry must normalize and refute: {}", String::from_utf8_lossy(&cmp_odd.stderr));
}

/// Scenario 5, 6, 7: Sub-second local CLI re-analysis, compare --base-vs-patch prove & refute
/// (incl. callee-saved rbx clobber), and stale-index Unavailable honesty across CLI & MCP.
#[test]
fn scenario05_06_07_local_reanalysis_compare_and_stale_index_guard() {
    let dir = TempDir::new("cli");
    let elf_bytes = eval_elf::image();
    let orig_sha1 = sha1_hex(&elf_bytes);
    let elf_p = dir.join("fixture.elf");
    let idx_p = dir.join("fixture.index");
    fs::write(&elf_p, &elf_bytes).expect("write elf");
    let mk_idx = run_cli(&["inspect", "--elf", path_str(&elf_p), "--index-all", "--index-out", path_str(&idx_p)]);
    assert!(mk_idx.status.success(), "{}", String::from_utf8_lossy(&mk_idx.stderr));

    let base = admit(ImageSource::Elf(&elf_bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("base");
    // opaque @ 0x401150:
    //   8d 47 01 0f af c7 a8 01 75 06 b8 2a 00 00 00 c3 b8 63 00 00 00 c3
    // 1) Equivalent patch: rewrite unreachable odd branch at 0x401160 (mov eax, 99 -> mov eax, 42).
    // Lifted IR differs on disk/in memory, yet SMT proves identical semantics across all 2^64 inputs.
    let equiv_ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            0x401160,
            vec![0xb8, 0x63, 0x00, 0x00, 0x00],
            vec![0xb8, 0x2a, 0x00, 0x00, 0x00],
            Some("equiv_opaque".into()),
        ).expect("equiv"),
    ]).expect("ps");
    let equiv_p = dir.join("equiv.json");
    write_patch_file(&equiv_p, &PatchSetFile::from_patch_set(Some("equiv".into()), &base, &equiv_ps)).expect("write");

    let cmp_eq = run_cli(&[
        "compare", "--base-vs-patch", "--patch", path_str(&equiv_p),
        "--elf", path_str(&elf_p), "--entry", "0x401150",
        "--private-stack", "rsp:64:16", "--format", "json",
    ]);
    assert!(cmp_eq.status.success(), "equiv must prove: stdout={} stderr={}", String::from_utf8_lossy(&cmp_eq.stdout), String::from_utf8_lossy(&cmp_eq.stderr));

    // 2) Value-changing patch: mov eax, 42 -> mov eax, 43.
    let val_ps = PatchSet::from_edits(vec![
        PatchEdit::new(0x40115a, vec![0xb8, 0x2a, 0x00, 0x00, 0x00], vec![0xb8, 0x2b, 0x00, 0x00, 0x00], Some("ret_43".into())).expect("val"),
    ]).expect("ps");
    let val_p = dir.join("ret43.json");
    write_patch_file(&val_p, &PatchSetFile::from_patch_set(Some("ret43".into()), &base, &val_ps)).expect("write");

    let ev_base = run_cli(&["eval", "--elf", path_str(&elf_p), "--entry", "0x401150", "--reg", "rdi=5", "--format", "json"]);
    let ev_patch = run_cli(&["eval", "--elf", path_str(&elf_p), "--entry", "0x401150", "--reg", "rdi=5", "--patch", path_str(&val_p), "--index", path_str(&idx_p), "--format", "json"]);
    assert!(ev_base.status.success() && ev_patch.status.success());
    let j_base: Value = serde_json::from_slice(&ev_base.stdout).expect("eval base");
    let j_patch: Value = serde_json::from_slice(&ev_patch.stdout).expect("eval patch");
    assert_eq!(j_base["final_regs"]["rax"], "0x2a", "{j_base}");
    assert_eq!(j_patch["final_regs"]["rax"], "0x2b", "{j_patch}");
    assert!(j_patch["patch"]["index_joins"].as_str().is_some_and(|s| s.contains("Unavailable")), "{j_patch}");

    // Stale-index disclosure in text pseudo AND clean JSON stdout (comment goes to stderr!) in pseudo-json.
    let ins_text = run_cli(&["inspect", "--elf", path_str(&elf_p), "--entry", "0x401150", "--format", "pseudo", "--patch", path_str(&val_p), "--index", path_str(&idx_p)]);
    assert!(ins_text.status.success(), "{}", String::from_utf8_lossy(&ins_text.stderr));
    assert!(String::from_utf8_lossy(&ins_text.stdout).contains("# index_joins: Unavailable"), "{}", String::from_utf8_lossy(&ins_text.stdout));

    let ins_json = run_cli(&["inspect", "--elf", path_str(&elf_p), "--entry", "0x401150", "--format", "pseudo-json", "--patch", path_str(&val_p), "--index", path_str(&idx_p)]);
    assert!(ins_json.status.success(), "{}", String::from_utf8_lossy(&ins_json.stderr));
    let _parsed: Value = serde_json::from_slice(&ins_json.stdout).expect("pseudo-json stdout must remain valid JSON");
    assert!(String::from_utf8_lossy(&ins_json.stderr).contains("index_joins: Unavailable"), "{}", String::from_utf8_lossy(&ins_json.stderr));

    // check --patch --index must refuse stale base index explicitly (not via missing --use-caller-ranges).
    let chk = run_cli(&[
        "check", "--elf", path_str(&elf_p), "--entry", "0x401150", "--reach", "return",
        "--patch", path_str(&val_p), "--index", path_str(&idx_p), "--use-caller-ranges",
    ]);
    assert!(!chk.status.success());
    let chk_err = String::from_utf8_lossy(&chk.stderr);
    assert!(
        chk_err.contains("Unavailable") || chk_err.contains("base index"),
        "expected explicit stale-index refusal, got: {chk_err}"
    );

    // inspect --patch --format brief must remain supported.
    let ins_brief = run_cli(&["inspect", "--elf", path_str(&elf_p), "--entry", "0x401150", "--format", "brief", "--patch", path_str(&val_p)]);
    assert!(ins_brief.status.success(), "{}", String::from_utf8_lossy(&ins_brief.stderr));
    assert!(!ins_brief.stdout.is_empty(), "brief output must be non-empty");

    // patch init must refuse overwriting the input binary.
    let init_overwrite = run_cli(&["patch", "init", "--elf", path_str(&elf_p), "--file", path_str(&elf_p)]);
    assert!(!init_overwrite.status.success(), "patch init must refuse overwriting input binary");

    // check --ir --patch must reject patch selectors on standalone IR.
    let dummy_ir = dir.join("dummy.ir");
    fs::write(&dummy_ir, "").expect("dummy ir");
    let chk_ir = run_cli(&["check", "--ir", path_str(&dummy_ir), "--reach", "return", "--patch", path_str(&dir.join("missing.json"))]);
    assert!(!chk_ir.status.success());
    assert!(String::from_utf8_lossy(&chk_ir.stderr).contains("--patch"), "{}", String::from_utf8_lossy(&chk_ir.stderr));

    // 3) Callee-saved clobber patch: keep rax=42, clobber rbx (xor ebx, ebx).
    let clob_ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            0x401150,
            vec![0x8d, 0x47, 0x01, 0x0f, 0xaf, 0xc7],
            vec![0x31, 0xdb, 0x31, 0xc0, 0x90, 0x90],
            Some("clobber_rbx".into()),
        ).expect("clobber"),
    ]).expect("ps");
    let clob_p = dir.join("clobber.json");
    write_patch_file(&clob_p, &PatchSetFile::from_patch_set(Some("clobber".into()), &base, &clob_ps)).expect("write");
    let cmp_clob = run_cli(&[
        "compare", "--base-vs-patch", "--patch", path_str(&clob_p),
        "--elf", path_str(&elf_p), "--entry", "0x401150",
        "--register", "rax", "--register", "rbx", "--format", "json",
    ]);
    assert_eq!(cmp_clob.status.code(), Some(1), "clobbering rbx must refute: stdout={} stderr={}", String::from_utf8_lossy(&cmp_clob.stdout), String::from_utf8_lossy(&cmp_clob.stderr));

    // Original binary untouched on disk.
    assert_eq!(sha1_hex(&fs::read(&elf_p).expect("re-read")), orig_sha1);

    // MCP stale-index disclosure + round-trip.
    let mut mcp = McpClient::start(&["--elf", path_str(&elf_p), "--index", path_str(&idx_p)]);
    let created = mcp.tool("patch", json!({
        "action": "create",
        "edits": [{"addr": "0x40115a", "original_hex": "b82a000000", "replacement_hex": "b82b000000", "label": "ret43"}]
    }), false);
    let cr_val: Value = serde_json::from_str(created["output"].as_str().expect("out")).expect("json");
    let rev_id = cr_val["revision_id"].as_str().expect("rev_id");
    assert!(cr_val["index_joins"].as_str().is_some_and(|s| s.contains("Unavailable")), "{cr_val}");
    let dec = mcp.tool("inspect", json!({"target": "0x401150", "revision_id": rev_id}), false);
    assert!(dec["metadata"].is_null(), "patched inspect must not attach base index metadata: {dec}");
    assert!(dec["patch"]["index_joins"].as_str().is_some_and(|s| s.contains("Unavailable")), "{dec}");
    assert!(dec["output"].as_str().expect("pseudo").contains("0x2b"), "{dec}");
    let ev_mcp = mcp.tool("eval", json!({"entry": "0x401150", "regs": {"rdi": 5}, "revision_id": rev_id}), false);
    assert!(ev_mcp["metadata"].is_null(), "{ev_mcp}");
    assert!(ev_mcp["patch"]["index_joins"].as_str().is_some_and(|s| s.contains("Unavailable")), "{ev_mcp}");
    let inspected_patch = mcp.tool("patch", json!({"action": "inspect", "revision_id": rev_id, "compare_revision_id": "base"}), false);
    let ip_val: Value = serde_json::from_str(inspected_patch["output"].as_str().expect("out")).expect("json");
    assert!(ip_val["diff"].as_array().is_some_and(|d| !d.is_empty()), "expected base-vs-rev diff: {ip_val}");
    mcp.finish();
}

/// Scenario 8: Overlay v2 names/structs carry over to ImageRevision, and notes on patched sites
/// (including <entry>@<source> and interior multi-byte edits) carry the dirty-site marker while
/// overlay.json stays untouched on disk.
#[test]
fn scenario08_overlay_v2_rebinds_and_marks_dirty_sites_without_mutating_disk() {
    let dir = TempDir::new("overlay");
    let elf_bytes = eval_elf::image();
    let base = admit(ImageSource::Elf(&elf_bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("base");
    let mut ov = Overlay::new(base.digest()).expect("overlay");
    ov.image_base = Some(base.load_base());
    ov.functions.insert(
        "0x401150".into(),
        FunctionNote {
            name: Some(Stamped::new("opaque_fn".into(), OverlayProvenance::Analyst)),
            comment: Some(Stamped::new("base fn".into(), OverlayProvenance::Analyst)),
            ..Default::default()
        },
    );
    ov.structs.insert(
        "Actor".into(),
        StructDef {
            size: Some(Stamped::new(16, OverlayProvenance::Analyst)),
            fields: vec![StructField {
                offset: 0,
                width: 32,
                name: "hp".into(),
                type_hint: None,
                enum_ref: None,
                comment: None,
                provenance: OverlayProvenance::Analyst,
            }],
        },
    );
    ov.site_notes.insert(
        "0x401150@0x40115a".into(),
        SiteNote {
            comment: Some(Stamped::new("start site note".into(), OverlayProvenance::Analyst)),
            ..Default::default()
        },
    );
    ov.site_notes.insert(
        "0x401150@0x40115c".into(),
        SiteNote {
            comment: Some(Stamped::new("scoped interior note".into(), OverlayProvenance::Analyst)),
            ..Default::default()
        },
    );
    ov.site_notes.insert(
        "0x401150@0x401180".into(),
        SiteNote {
            comment: Some(Stamped::new("clean note".into(), OverlayProvenance::Analyst)),
            ..Default::default()
        },
    );
    let ov_p = dir.join("overlay.json");
    let ov_bytes = serde_json::to_vec_pretty(&ov).expect("ser");
    fs::write(&ov_p, &ov_bytes).expect("write overlay");

    // Multi-byte edit covering 0x40115a..0x40115f (interior hits 0x40115c, start hits 0x40115a!).
    let ps = PatchSet::from_edits(vec![
        PatchEdit::new(0x40115a, vec![0xb8, 0x2a, 0x00, 0x00, 0x00], vec![0xb8, 0x2b, 0x00, 0x00, 0x00], None).expect("edit"),
    ]).expect("ps");
    let rev = base.with_patch_set(ps.clone()).expect("rev");
    let rebound = rebind_overlay_for_revision(&ov, &base, &rev, None, &BTreeSet::new());
    assert_eq!(rebound.overlay.functions["0x401150"].name_str(), Some("opaque_fn"));
    assert_eq!(rebound.overlay.structs["Actor"].fields[0].name, "hp");
    assert!(rebound.overlay.site_notes["0x401150@0x40115a"].comment_str().is_some_and(|s| s.contains(PATCHED_OVERLAY_MARKER)));
    assert!(rebound.overlay.site_notes["0x401150@0x40115c"].comment_str().is_some_and(|s| s.contains(PATCHED_OVERLAY_MARKER)));
    assert!(!rebound.overlay.site_notes["0x401150@0x401180"].comment_str().is_some_and(|s| s.contains(PATCHED_OVERLAY_MARKER)));
    assert!(rebound.patched_sites.contains("0x401150@0x40115a"));
    assert!(rebound.patched_sites.contains("0x401150@0x40115c"));

    // Verify rendered CLI pseudo output carries PATCHED_OVERLAY_MARKER while overlay.json stays untouched.
    let elf_p = dir.join("fixture.elf");
    let val_p = dir.join("ret43.json");
    fs::write(&elf_p, &elf_bytes).expect("write elf");
    write_patch_file(&val_p, &PatchSetFile::from_patch_set(Some("ret43".into()), &base, &ps)).expect("write patch");
    let ins_ov = run_cli(&[
        "inspect", "--elf", path_str(&elf_p), "--entry", "0x401150",
        "--format", "pseudo", "--patch", path_str(&val_p), "--overlay", path_str(&ov_p),
    ]);
    assert!(ins_ov.status.success(), "{}", String::from_utf8_lossy(&ins_ov.stderr));
    let pseudo_out = String::from_utf8_lossy(&ins_ov.stdout);
    assert!(
        pseudo_out.contains(&format!("start site note {PATCHED_OVERLAY_MARKER}")),
        "expected site-level overlay dirty marker in rendered pseudo:\n{pseudo_out}"
    );

    // Name-only analyst function note (no comment) must surface dirty_functions without fabricating [overlay:agent].
    let mut ov_clean = Overlay::new(base.digest()).expect("overlay clean");
    ov_clean.image_base = Some(base.load_base());
    ov_clean.functions.insert(
        "0x401150".into(),
        FunctionNote {
            name: Some(Stamped::new("opaque_fn".into(), OverlayProvenance::Analyst)),
            comment: None,
            ..Default::default()
        },
    );
    let ov_clean_p = dir.join("overlay_name_only.json");
    let ov_clean_bytes = serde_json::to_vec_pretty(&ov_clean).expect("ser clean");
    fs::write(&ov_clean_p, &ov_clean_bytes).expect("write clean overlay");
    let ins_clean = run_cli(&[
        "inspect", "--elf", path_str(&elf_p), "--entry", "0x401150",
        "--format", "pseudo", "--patch", path_str(&val_p), "--overlay", path_str(&ov_clean_p),
    ]);
    assert!(ins_clean.status.success(), "{}", String::from_utf8_lossy(&ins_clean.stderr));
    let pseudo_clean = String::from_utf8_lossy(&ins_clean.stdout);
    assert!(
        pseudo_clean.contains("dirty_functions=") && pseudo_clean.contains("0x401150"),
        "expected dirty_functions selector on name-only patched function:\n{pseudo_clean}"
    );
    assert!(
        !pseudo_clean.contains("[overlay:agent]"),
        "must not fabricate [overlay:agent] on commentless dirty function:\n{pseudo_clean}"
    );
    assert_eq!(fs::read(&ov_clean_p).expect("re-read clean"), ov_clean_bytes, "overlay_name_only.json must never be mutated");
    assert_eq!(fs::read(&ov_p).expect("re-read"), ov_bytes, "overlay.json must never be mutated");
    let _ = PcSelector::parse("0x401150").expect("selector");
    let _ = read_patch_file;
}

fn ensure_gdb_adapter() -> PathBuf {
    if let Some(path) = std::env::var_os("CUSTOM_IR_GDB_ADAPTER") {
        return fs::canonicalize(path).expect("CUSTOM_IR_GDB_ADAPTER");
    }
    let bin = Path::new(env!("CARGO_BIN_EXE_custom-ir"));
    let profile_dir = bin.parent().expect("bin dir");
    let sibling = profile_dir.join("ir-gdb-adapter");
    if !sibling.is_file() {
        let mut build = Command::new(env!("CARGO"));
        build.args(["build", "--locked", "--offline", "-p", "ir-gdb-adapter"]);
        if let Some(target_dir) = profile_dir.parent() {
            build.arg("--target-dir").arg(target_dir);
        }
        if profile_dir.ends_with("release") {
            build.arg("--release");
        }
        let out = build.output().expect("build ir-gdb-adapter");
        assert!(
            out.status.success(),
            "failed building ir-gdb-adapter: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    assert!(sibling.is_file(), "missing built ir-gdb-adapter: {}", sibling.display());
    sibling
}

/// Scenario 9 & Scenario 10: Live GDB attestation against patched bytes (CLI Trace v2 +
/// `ir_sdk::live::Session`) and `apply_revision` preflight + breakpoint protection + monotonic
/// CodeGeneration + blocking base-image extraction leakage.
#[test]
fn scenario09_10_live_gdb_revision_attestation_and_apply_revision() {
    use ir_protocol::{CodeGeneration, Coord, EvidenceLevel, ProbeMode, ProbeSpec, Trigger};
    use ir_sdk::{
        live::{EvidenceError, Gdb, GdbAttachConfig, GdbTargetSpec, MutationOutcome, SelectionRequest, Session},
        prelude::{Gba, Program},
    };

    let adapter = ensure_gdb_adapter();
    let dir = TempDir::new("gdb");
    let rom_p = dir.join("game.gba");
    let mut rom = vec![0u8; 0x200];
    rom[0x0..0x4].copy_from_slice(&0xea00_002eu32.to_le_bytes());
    rom[0xb2] = 0x96;
    rom[0xc0..0xc4].copy_from_slice(&0xeaff_fffeu32.to_le_bytes());
    rom[0x100..0x104].copy_from_slice(&[0x01, 0x20, 0x70, 0x47]); // movs r0, #1; bx lr
    let sum = rom[0xa0..0xbd].iter().fold(0u8, |a, &b| a.wrapping_add(b));
    rom[0xbd] = 0u8.wrapping_sub(sum.wrapping_add(0x19));
    fs::write(&rom_p, &rom).expect("write rom");
    let orig_sha1 = sha1_hex(&rom);

    let base = admit(ImageSource::Gba { rom: &rom, symbols: None }, PlacementRequest::default(), AdmissionPolicy::AllowRawCartridge).expect("gba");
    let ps = PatchSet::from_edits(vec![
        PatchEdit::new(0x0800_0100, vec![0x01, 0x20], vec![0x02, 0x20], Some("ret_2".into())).expect("edit"),
    ]).expect("ps");
    let rev = base.with_patch_set(ps.clone()).expect("rev");
    let eff_sha1 = rev.effective_sha1().to_owned();
    let patch_p = dir.join("ret2.json");
    write_patch_file(&patch_p, &PatchSetFile::from_patch_set(Some("ret2".into()), &base, &ps)).expect("write patch");

    let program = Program::<Gba>::from_gba_bytes(rom.clone(), None, AdmissionPolicy::AllowRawCartridge).expect("gba program");
    let base_spec = GdbTargetSpec::from_gba(&program, rom_p.clone()).expect("gba spec");
    let sdk_rev = program.apply_patch(ps.clone()).expect("sdk rev");
    assert_eq!(sdk_rev.revision_id(), rev.revision_id());
    let gdb_cfg = |endpoint: String, allow_unverified: bool| {
        let mut cfg = GdbAttachConfig::new(endpoint);
        cfg.adapter = Some(adapter.clone());
        cfg.allow_unverified = allow_unverified;
        cfg.loopback_only = true;
        cfg
    };

    let mut base_mem = BTreeMap::new();
    let mut patched_mem = BTreeMap::new();
    for (i, &b) in rom.iter().enumerate() {
        base_mem.insert(0x0800_0000 + i as u64, b);
        patched_mem.insert(0x0800_0000 + i as u64, b);
    }
    patched_mem.insert(0x0800_0100, 0x02);
    // GPIO hole bytes may differ in hardware without failing attestation.
    patched_mem.insert(0x0800_00c4, 0x07);

    // Scenario 9a: Patched stub fails against unpatched base, succeeds against --patch, and stamps effective_sha1.
    // Standard ARM stub g packet: 16*4 GPRs + 8*12 FPA + 4 fps + 4 cpsr = 168 bytes.
    let gba_regs = || vec![0u8; 168];
    let patched_stub = Arc::new(Mutex::new(StubState { mem: patched_mem.clone(), regs: gba_regs(), ..Default::default() }));
    let (p_addr1, p_h1) = spawn_rsp_stub(Arc::clone(&patched_stub));
    let fail_base = run_cli(&["runtime", "probe", "--gdb", &p_addr1, "--rom", path_str(&rom_p)]);
    assert!(!fail_base.status.success(), "patched stub must fail unpatched attestation");
    let _ = p_h1.join();

    // Scenario 9a-cli: CLI Trace v2 export against patched stub stamps effective_sha1.
    patched_stub.lock().expect("lock").no_ack = false;
    patched_stub.lock().expect("lock").breakpoints.clear();
    let (p_addr_tr, p_h_tr) = spawn_rsp_stub(Arc::clone(&patched_stub));
    let trace_p = dir.join("patched.trace.json");
    let ok_trace = run_cli(&[
        "runtime", "probe", "--gdb", &p_addr_tr, "--rom", path_str(&rom_p),
        "--patch", path_str(&patch_p), "--trace-out", path_str(&trace_p),
        "--probe", "exec:0x08000100", "--max-events", "1",
    ]);
    assert!(ok_trace.status.success(), "CLI patched trace failed: stdout={} stderr={}", String::from_utf8_lossy(&ok_trace.stdout), String::from_utf8_lossy(&ok_trace.stderr));
    let trace_doc: Value = serde_json::from_slice(&fs::read(&trace_p).expect("read trace")).expect("trace json");
    assert_eq!(trace_doc["image_sha1"], eff_sha1, "{trace_doc}");
    let _ = p_h_tr.join();

    patched_stub.lock().expect("lock").no_ack = false;
    patched_stub.lock().expect("lock").breakpoints.clear();
    let (p_addr2, p_h2) = spawn_rsp_stub(Arc::clone(&patched_stub));
    let started = Session::<Gba, Gdb>::attach_gdb_revision(&sdk_rev, &base_spec, &gdb_cfg(p_addr2, false))
        .expect("attach patched gba");
    assert_eq!(started.evidence_level(), EvidenceLevel::VerifiedAtStop);
    assert!(!started.active_revision().is_base());
    assert_eq!(started.active_revision(), sdk_rev.revision_id());
    assert_eq!(started.base_digest(), orig_sha1);
    assert_eq!(started.effective_digest(), eff_sha1);
    assert_eq!(started.contract().sha1.to_string(), eff_sha1);
    let closed = started.close();
    assert!(closed.reaped && closed.detach_ok, "{closed:?}");
    let _ = p_h2.join();

    // Scenario 9b: Unpatched stub fails against patched revision_id.
    let base_stub = Arc::new(Mutex::new(StubState { mem: base_mem.clone(), regs: gba_regs(), ..Default::default() }));
    let (b_addr0, b_h0) = spawn_rsp_stub(Arc::clone(&base_stub));
    let fail_rev = Session::<Gba, Gdb>::attach_gdb_revision(&sdk_rev, &base_spec, &gdb_cfg(b_addr0, false))
        .err()
        .expect("unpatched stub must fail patched attach");
    assert!(fail_rev.to_string().contains("do not match"), "{fail_rev}");
    let _ = b_h0.join();

    // Scenario 10a: apply_revision preflight rejects mismatched remote bytes without writing M or bumping gen.
    let mut wrong_mem = base_mem.clone();
    wrong_mem.insert(0x0800_0100, 0xff);
    let wrong_stub = Arc::new(Mutex::new(StubState { mem: wrong_mem, regs: gba_regs(), ..Default::default() }));
    let (w_addr, w_h) = spawn_rsp_stub(Arc::clone(&wrong_stub));
    let mut ws = Session::<Gba, Gdb>::attach_gdb(&program, &base_spec, &gdb_cfg(w_addr, true))
        .expect("attach unverified");
    let preflight = ws.apply_revision(&sdk_rev).expect("preflight outcome");
    assert!(
        matches!(
            preflight,
            MutationOutcome::PreflightMismatch {
                static_addr: 0x0800_0100,
                offset: 0,
                expected: 0x01,
                remote: 0xff,
                evidence_level: EvidenceLevel::Diverged,
                code_generation: CodeGeneration::INITIAL,
                ..
            }
        ),
        "{preflight:?}"
    );
    assert!(wrong_stub.lock().expect("lock").events.iter().all(|e| !e.starts_with("M:")), "must not write on preflight failure");
    let ws_closed = ws.close();
    assert!(ws_closed.reaped && ws_closed.detach_ok, "{ws_closed:?}");
    let _ = w_h.join();

    // Scenario 10b: apply_revision removes/re-arms overlapping Z0 breakpoint, writes M, bumps code_generation,
    // sets diverged, and blocks base-image extraction leakage.
    let live_stub = Arc::new(Mutex::new(StubState { mem: base_mem.clone(), regs: gba_regs(), ..Default::default() }));
    let (l_addr, l_h) = spawn_rsp_stub(Arc::clone(&live_stub));
    let mut ls = Session::<Gba, Gdb>::attach_gdb(&program, &base_spec, &gdb_cfg(l_addr, false))
        .expect("attach live");
    ls.install_probe(ProbeSpec {
        trigger: Trigger::Exec(Coord { context: 1, addr: 0x0800_0100 }),
        projections: vec![],
        mode: ProbeMode::Break,
    }).expect("install break probe");
    let applied = ls.apply_revision(&sdk_rev).expect("apply revision");
    assert!(
        matches!(
            applied,
            MutationOutcome::Applied {
                revision_id,
                changed_bytes: 1,
                evidence_level: EvidenceLevel::Diverged,
                code_generation: CodeGeneration(1),
                ..
            } if revision_id == sdk_rev.revision_id()
        ),
        "{applied:?}"
    );
    {
        let st = live_stub.lock().expect("lock");
        assert_eq!(st.mem[&0x0800_0100], 0x02);
        assert_eq!(st.mem[&0x0800_0101], 0x20);
        let z_rm = st.events.iter().position(|e| e == "z0:0x8000100").expect("z0 remove");
        let m_wr = st.events.iter().position(|e| e == "M:0x8000100:02").expect("M write");
        let z_re = st.events.iter().rposition(|e| e == "Z0:0x8000100").expect("Z0 rearm");
        assert!(z_rm < m_wr && m_wr < z_re, "expected z0 -> M -> Z0 order: {:?}", st.events);
    }
    let blocked = ls.observations(SelectionRequest::default()).err();
    assert_eq!(
        blocked,
        Some(EvidenceError::CodeGenerationMutated(CodeGeneration(1))),
        "{blocked:?}"
    );

    // Scenario 10c: Switching to distinct RevisionId with identical effective bytes transitions metadata cleanly.
    let split_rev = program
        .apply_patch(
            PatchSet::from_edits(vec![
                PatchEdit::new(0x0800_0100, vec![0x01], vec![0x02], None).expect("split edit"),
            ]).expect("split ps"),
        )
        .expect("split rev");
    assert_ne!(split_rev.revision_id(), sdk_rev.revision_id(), "distinct edit boundaries yield distinct canonical RevisionId");
    let noop_applied = ls.apply_revision(&split_rev).expect("metadata transition");
    assert!(
        matches!(
            noop_applied,
            MutationOutcome::MetadataOnly {
                previous_revision_id,
                revision_id,
                evidence_level: EvidenceLevel::Diverged,
                code_generation: CodeGeneration(2),
                ..
            } if previous_revision_id == sdk_rev.revision_id() && revision_id == split_rev.revision_id()
        ),
        "equivalent-byte transition must adopt target revision_id: {noop_applied:?}"
    );

    // Scenario 10d: Shared-byte corruption across active ∪ target revisions fails preflight without writing disjoint edit
    // and conservatively downgrades evidence_level without bumping code_generation.
    let rev2 = program
        .apply_patch(
            PatchSet::from_edits(vec![
                PatchEdit::new(0x0800_0100, vec![0x01, 0x20], vec![0x02, 0x20], None).expect("rev2 e1"),
                PatchEdit::new(0x0800_0102, vec![0x70, 0x47], vec![0x00, 0xbf], None).expect("rev2 e2"),
            ]).expect("rev2 ps"),
        )
        .expect("rev2");
    live_stub.lock().expect("lock").mem.insert(0x0800_0100, 0xff);
    let shared_err = ls.apply_revision(&rev2).expect("shared preflight");
    assert!(
        matches!(
            shared_err,
            MutationOutcome::PreflightMismatch {
                evidence_level: EvidenceLevel::Diverged,
                code_generation: CodeGeneration(2),
                ..
            }
        ),
        "{shared_err:?}"
    );
    assert_eq!(live_stub.lock().expect("lock").mem[&0x0800_0102], 0x70, "disjoint edit must not be written when shared byte fails preflight");

    let ls_closed = ls.close();
    assert!(ls_closed.reaped && ls_closed.detach_ok, "{ls_closed:?}");

    // Scenario 10e: Preflight mismatch on a VerifiedAtStop session downgrades evidence_level to diverged without bumping code_generation.
    let mut fresh_mem = base_mem.clone();
    fresh_mem.insert(0x0800_0100, 0x02);
    let verify_stub = Arc::new(Mutex::new(StubState { mem: fresh_mem, regs: gba_regs(), ..Default::default() }));
    let (v_addr, v_h) = spawn_rsp_stub(Arc::clone(&verify_stub));
    let mut vs = Session::<Gba, Gdb>::attach_gdb_revision(&sdk_rev, &base_spec, &gdb_cfg(v_addr, false))
        .expect("attach vs");
    assert_eq!(vs.evidence_level(), EvidenceLevel::VerifiedAtStop);
    verify_stub.lock().expect("lock").mem.insert(0x0800_0100, 0xee);
    let downgrade_err = vs.apply_revision(&sdk_rev).expect("downgrade preflight");
    assert!(
        matches!(
            downgrade_err,
            MutationOutcome::PreflightMismatch {
                evidence_level: EvidenceLevel::Diverged,
                code_generation: CodeGeneration::INITIAL,
                ..
            }
        ),
        "{downgrade_err:?}"
    );
    assert_eq!(vs.evidence_level(), EvidenceLevel::Diverged);
    assert_eq!(vs.code_generation(), CodeGeneration::INITIAL);
    let vs_closed = vs.close();
    assert!(vs_closed.reaped && vs_closed.detach_ok, "{vs_closed:?}");
    let _ = v_h.join();
    let _ = l_h.join();

    // Ensure original ROM stayed untouched on disk and read_patch_file agrees.
    assert_eq!(sha1_hex(&fs::read(&rom_p).expect("rom")), orig_sha1);
    assert_eq!(read_patch_file(&patch_p).expect("read patch").revision_id, rev.revision_id().to_id_string());
    let _ = THUMB;
}

/// Regression test for PE revision-aware GDB attach (`GdbTarget::resolve_patch_file_offset`):
/// `object` is built without the `pe` feature, so attaching a PE target with `revision_id`
/// must resolve file-backed section offsets via `ir_image::pe::Executable`.
#[test]
fn pe_gdb_revision_attach_and_apply_revision() {
    use ir_sdk::{
        live::{EvidenceError, Gdb, GdbAttachConfig, GdbTargetSpec, MutationOutcome, SelectionRequest, Session},
        prelude::{Pe64, Program},
    };

    let adapter = ensure_gdb_adapter();
    let dir = TempDir::new("pe-gdb-rev");

    let mut pe = pe_fixture::PeBuilder::new(true);
    pe.entry = pe_fixture::ENTRY_RVA;
    let code = vec![0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 7; ret
    pe.section(".text", pe_fixture::ENTRY_RVA, 0x200, pe_fixture::CODE, code.clone());
    let pe_bytes = pe.build();
    let orig_sha1 = sha1_hex(&pe_bytes);
    let pe_p = dir.join("tiny.exe");
    fs::write(&pe_p, &pe_bytes).expect("write pe");

    let base = admit(ImageSource::Pe(&pe_bytes), PlacementRequest::default(), AdmissionPolicy::default()).expect("admit pe");
    let entry_va = base.load_base() + u64::from(pe_fixture::ENTRY_RVA);

    // Populate mock stub memory for `.text` with patched byte (7 -> 8).
    let mut mem = BTreeMap::new();
    for off in 0..0x200u64 {
        let b = *code.get(off as usize).unwrap_or(&0);
        mem.insert(entry_va + off, b);
    }
    mem.insert(entry_va + 1, 0x08);
    // Standard x86-64 GDB `g` register packet (17 * 8 + 7 * 4 = 164 bytes; 256 zero bytes safely covers core).
    let x86_regs = vec![0u8; 256];
    let stub = Arc::new(Mutex::new(StubState { mem, regs: x86_regs, ..Default::default() }));
    let (addr, handle) = spawn_rsp_stub(Arc::clone(&stub));

    let program = Program::<Pe64>::from_pe_bytes(pe_bytes.clone()).expect("pe program");
    let base_spec = GdbTargetSpec::from_pe(&program, pe_p.clone()).expect("pe spec");
    let rev8 = program
        .apply_patch(
            PatchSet::from_edits(vec![
                PatchEdit::new(entry_va, vec![0xb8, 0x07, 0x00, 0x00, 0x00], vec![0xb8, 0x08, 0x00, 0x00, 0x00], None)
                    .expect("rev8 edit"),
            ]).expect("rev8 ps"),
        )
        .expect("rev8");
    let rev9 = program
        .apply_patch(
            PatchSet::from_edits(vec![
                PatchEdit::new(entry_va, vec![0xb8, 0x07, 0x00, 0x00, 0x00], vec![0xb8, 0x09, 0x00, 0x00, 0x00], None)
                    .expect("rev9 edit"),
            ]).expect("rev9 ps"),
        )
        .expect("rev9");

    let mut cfg = GdbAttachConfig::new(addr);
    cfg.adapter = Some(adapter);
    cfg.loopback_only = true;

    // Attach to already-patched PE stub using `revision_id` (exercises PE `resolve_patch_file_offset`).
    let mut session = Session::<Pe64, Gdb>::attach_gdb_revision(&rev8, &base_spec, &cfg)
        .expect("attach pe rev8");
    assert!(!session.active_revision().is_base());
    assert_eq!(session.active_revision(), rev8.revision_id());

    // Transition rev8 -> rev9 -> base live and verify memory bytes at each step.
    let to9 = session.apply_revision(&rev9).expect("to9");
    assert!(
        matches!(to9, MutationOutcome::Applied { revision_id, .. } if revision_id == rev9.revision_id()),
        "{to9:?}"
    );
    assert_eq!(stub.lock().expect("lock").mem[&(entry_va + 1)], 0x09);

    let to_base = session.revert_to_base().expect("revert_to_base");
    assert!(
        matches!(to_base, MutationOutcome::Applied { revision_id, .. } if revision_id.is_base()),
        "{to_base:?}"
    );
    assert_eq!(stub.lock().expect("lock").mem[&(entry_va + 1)], 0x07);

    let blocked = session.observations(SelectionRequest::default()).err();
    assert!(
        matches!(blocked, Some(EvidenceError::CodeGenerationMutated(_))),
        "{blocked:?}"
    );

    let closed = session.close();
    assert!(closed.reaped && closed.detach_ok, "{closed:?}");
    let _ = handle.join();
    assert_eq!(sha1_hex(&fs::read(&pe_p).expect("pe")), orig_sha1);
}

#[test]
fn live_gdb_admission_rejects_mismatch_and_blocks_unverified_extraction() {
    use ir_protocol::{CodeGeneration, EvidenceLevel};
    use ir_sdk::{
        live::{EvidenceError, Gdb, GdbAttachConfig, GdbTargetSpec, SelectionRequest, Session},
        prelude::{Gba, Program},
    };

    let adapter = ensure_gdb_adapter();
    let dir = TempDir::new("gdb-admission");
    let rom_p = dir.join("game.gba");
    let mut rom = vec![0u8; 0x200];
    rom[0x0..0x4].copy_from_slice(&0xea00_002eu32.to_le_bytes());
    rom[0xb2] = 0x96;
    rom[0xc0..0xc4].copy_from_slice(&0xeaff_fffeu32.to_le_bytes());
    rom[0x100..0x104].copy_from_slice(&[0x01, 0x20, 0x70, 0x47]);
    let sum = rom[0xa0..0xbd].iter().fold(0u8, |a, &b| a.wrapping_add(b));
    rom[0xbd] = 0u8.wrapping_sub(sum.wrapping_add(0x19));
    fs::write(&rom_p, &rom).expect("write rom");

    let program = Program::<Gba>::from_gba_bytes(rom.clone(), None, AdmissionPolicy::AllowRawCartridge)
        .expect("gba program");
    let spec = GdbTargetSpec::from_gba(&program, rom_p).expect("gba spec");
    let mut mem = BTreeMap::new();
    for (i, &b) in rom.iter().enumerate() {
        mem.insert(0x0800_0000 + i as u64, b);
    }
    let stub = Arc::new(Mutex::new(StubState {
        mem,
        regs: vec![0u8; 168],
        ..Default::default()
    }));
    let cfg = |endpoint: String, allow_unverified: bool| {
        let mut c = GdbAttachConfig::new(endpoint);
        c.adapter = Some(adapter.clone());
        c.allow_unverified = allow_unverified;
        c.loopback_only = true;
        c
    };

    let (ok_addr, ok_h) = spawn_rsp_stub(Arc::clone(&stub));
    let ok_session = Session::<Gba, Gdb>::attach_gdb(&program, &spec, &cfg(ok_addr, false))
        .expect("matching gba attach");
    assert_eq!(ok_session.evidence_level(), EvidenceLevel::VerifiedAtStop);
    let ok_closed = ok_session.close();
    assert!(ok_closed.reaped && ok_closed.detach_ok, "{ok_closed:?}");
    let _ = ok_h.join();

    // Flip byte at 0x08000104: normal attach fails, allow_unverified attaches Unverified
    // and rejects observation extraction before any mutation.
    {
        let mut st = stub.lock().expect("lock");
        st.mem.insert(0x0800_0104, 0xfe);
        st.no_ack = false;
        st.events.clear();
    }
    let (fail_addr, fail_h) = spawn_rsp_stub(Arc::clone(&stub));
    let Err(fail_err) = Session::<Gba, Gdb>::attach_gdb(&program, &spec, &cfg(fail_addr, false)) else {
        panic!("mismatched gdb attach must fail");
    };
    assert!(fail_err.to_string().contains("do not match"), "{fail_err}");
    let _ = fail_h.join();

    {
        let mut st = stub.lock().expect("lock");
        st.no_ack = false;
        st.events.clear();
    }
    let (unv_addr, unv_h) = spawn_rsp_stub(Arc::clone(&stub));
    let mut unv_session = Session::<Gba, Gdb>::attach_gdb(&program, &spec, &cfg(unv_addr, true))
        .expect("unverified gba attach");
    assert_eq!(unv_session.evidence_level(), EvidenceLevel::Unverified);
    assert_eq!(unv_session.code_generation(), CodeGeneration::INITIAL);
    let refused = unv_session.observations(SelectionRequest::default()).err();
    assert_eq!(refused, Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Unverified)), "{refused:?}");
    assert!(
        stub.lock().expect("lock").events.iter().all(|e| !e.starts_with("M:")),
        "must reject unverified observation extraction without mutating remote memory"
    );
    let unv_closed = unv_session.close();
    assert!(unv_closed.reaped && unv_closed.detach_ok, "{unv_closed:?}");
    let _ = unv_h.join();
}
