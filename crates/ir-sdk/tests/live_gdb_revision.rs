//! GDB patch attestation, journal consistency and effective image identity.
#[path = "runtime_support/adapters.rs"]
mod adapters;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{Read, Write},
    net::TcpListener,
    path::PathBuf,
    process::Command,
    sync::{Arc, Mutex},
    thread,
    time::Duration,
};

use arch_common::{image_sha1, registers::gba::THUMB};
use ir_image::{
    AdmissionPolicy, ImageSource, PatchEdit, PatchSet, PlacementRequest, admit, hex_digest,
};
use ir_workbench::workspace::patches::{PatchSetFile, read_patch_file, write_patch_file};
#[allow(dead_code, reason = "shared PE fixture variants")]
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
    fn join(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn sha1_hex(bytes: &[u8]) -> String {
    hex_digest(image_sha1(bytes))
}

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
        let Ok((mut stream, _)) = listener.accept() else {
            return;
        };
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
                if stream.read_exact(&mut b).is_err() {
                    return;
                }
                if b[0] == b'#' {
                    break;
                }
                pkt.push(b[0]);
            }
            let mut csum = [0u8; 2];
            if stream.read_exact(&mut csum).is_err() {
                return;
            }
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
                let a = it
                    .next()
                    .and_then(|s| u64::from_str_radix(s, 16).ok())
                    .unwrap_or(0);
                let k = it
                    .next()
                    .and_then(|s| u32::from_str_radix(s, 16).ok())
                    .unwrap_or(0);
                st.events.push(format!("Z{ty}:{a:#x}"));
                st.breakpoints.insert((ty, a, k));
                "OK".into()
            } else if let Some(rest) = cmd.strip_prefix('z') {
                let mut it = rest.split(',');
                let ty = it.next().and_then(|s| s.parse::<u8>().ok()).unwrap_or(0);
                let a = it
                    .next()
                    .and_then(|s| u64::from_str_radix(s, 16).ok())
                    .unwrap_or(0);
                let k = it
                    .next()
                    .and_then(|s| u32::from_str_radix(s, 16).ok())
                    .unwrap_or(0);
                st.events.push(format!("z{ty}:{a:#x}"));
                st.breakpoints.remove(&(ty, a, k));
                "OK".into()
            } else if cmd == "c" || cmd == "vCont;c" || cmd.starts_with("vCont;c:") {
                if st
                    .breakpoints
                    .iter()
                    .any(|&(ty, a, _)| ty == 0 && a == 0x0800_0100)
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
fn ensure_gdb_adapter() -> PathBuf {
    if let Some(path) = std::env::var_os("CUSTOM_IR_GDB_ADAPTER") {
        return fs::canonicalize(path).expect("CUSTOM_IR_GDB_ADAPTER");
    }
    let sibling = adapters::sibling("ir-gdb-adapter");
    let profile_dir = sibling.parent().expect("test profile");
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
    assert!(
        sibling.is_file(),
        "missing built ir-gdb-adapter: {}",
        sibling.display()
    );
    sibling
}

/// Scenario 9 & Scenario 10: Live GDB attestation against patched bytes (Trace v2 +
/// `ir_sdk::live::Session`) and `apply_revision` preflight + breakpoint protection + monotonic
/// CodeGeneration + blocking base-image extraction leakage.
#[test]
fn scenario09_10_live_gdb_revision_attestation_and_apply_revision() {
    use ir_protocol::{CodeGeneration, Coord, EvidenceLevel, ProbeMode, ProbeSpec, Trigger};
    use ir_sdk::{
        live::{
            EvidenceError, Gdb, GdbAttachConfig, GdbTargetSpec, MutationOutcome, SelectionRequest,
            Session,
        },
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

    let base = admit(
        ImageSource::Gba {
            rom: &rom,
            symbols: None,
        },
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    )
    .expect("gba");
    let ps = PatchSet::from_edits(vec![
        PatchEdit::new(
            0x0800_0100,
            vec![0x01, 0x20],
            vec![0x02, 0x20],
            Some("ret_2".into()),
        )
        .expect("edit"),
    ])
    .expect("ps");
    let rev = base.with_patch_set(ps.clone()).expect("rev");
    let eff_sha1 = rev.effective_sha1().to_owned();
    let patch_p = dir.join("ret2.json");
    write_patch_file(
        &patch_p,
        &PatchSetFile::from_patch_set(Some("ret2".into()), &base, &ps),
    )
    .expect("write patch");

    let program =
        Program::<Gba>::from_gba_bytes(rom.clone(), None, AdmissionPolicy::AllowRawCartridge)
            .expect("gba program");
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
    let patched_stub = Arc::new(Mutex::new(StubState {
        mem: patched_mem.clone(),
        regs: gba_regs(),
        ..Default::default()
    }));
    let (p_addr1, p_h1) = spawn_rsp_stub(Arc::clone(&patched_stub));
    assert!(
        Session::<Gba, Gdb>::attach_gdb(&program, &base_spec, &gdb_cfg(p_addr1, false)).is_err(),
        "patched stub must fail unpatched attestation"
    );
    let _ = p_h1.join();

    patched_stub.lock().expect("lock").no_ack = false;
    patched_stub.lock().expect("lock").breakpoints.clear();
    let (p_addr_tr, p_h_tr) = spawn_rsp_stub(Arc::clone(&patched_stub));
    let mut supplied = base_spec.clone();
    supplied.apply_revision(&rev).expect("patch binding");
    use ir_sdk::live::{
        GdbProbeAddressMode, GdbProbeSpec, GdbVerificationPolicy, gdb::collect_gdb_recording,
    };
    let recording = collect_gdb_recording(
        &supplied,
        &adapter,
        &p_addr_tr,
        None,
        10000,
        1,
        Default::default(),
        GdbVerificationPolicy::VerifiedOnly,
        &[GdbProbeSpec {
            probe: ProbeSpec {
                trigger: Trigger::Exec(Coord {
                    context: 0,
                    addr: 0x08000100,
                }),
                mode: ProbeMode::Stream,
                projections: vec![],
            },
            address_mode: GdbProbeAddressMode::Fixed,
        }],
    )
    .expect("patched observation");
    let trace_doc: serde_json::Value =
        serde_json::from_str(&ir_workbench::to_ir_trace_v2_json(&recording).expect("V2 trace"))
            .expect("serialized trace");
    assert_eq!(trace_doc["image_sha1"], eff_sha1, "{trace_doc}");
    let _ = p_h_tr.join();

    patched_stub.lock().expect("lock").no_ack = false;
    patched_stub.lock().expect("lock").breakpoints.clear();
    let (p_addr2, p_h2) = spawn_rsp_stub(Arc::clone(&patched_stub));
    let started =
        Session::<Gba, Gdb>::attach_gdb_revision(&sdk_rev, &base_spec, &gdb_cfg(p_addr2, false))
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
    let base_stub = Arc::new(Mutex::new(StubState {
        mem: base_mem.clone(),
        regs: gba_regs(),
        ..Default::default()
    }));
    let (b_addr0, b_h0) = spawn_rsp_stub(Arc::clone(&base_stub));
    let fail_rev =
        Session::<Gba, Gdb>::attach_gdb_revision(&sdk_rev, &base_spec, &gdb_cfg(b_addr0, false))
            .err()
            .expect("unpatched stub must fail patched attach");
    assert!(fail_rev.to_string().contains("do not match"), "{fail_rev}");
    let _ = b_h0.join();

    // Scenario 10a: apply_revision preflight rejects mismatched remote bytes without writing M or bumping gen.
    let mut wrong_mem = base_mem.clone();
    wrong_mem.insert(0x0800_0100, 0xff);
    let wrong_stub = Arc::new(Mutex::new(StubState {
        mem: wrong_mem,
        regs: gba_regs(),
        ..Default::default()
    }));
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
    assert!(
        wrong_stub
            .lock()
            .expect("lock")
            .events
            .iter()
            .all(|e| !e.starts_with("M:")),
        "must not write on preflight failure"
    );
    let ws_closed = ws.close();
    assert!(ws_closed.reaped && ws_closed.detach_ok, "{ws_closed:?}");
    let _ = w_h.join();

    // Scenario 10b: apply_revision removes/re-arms overlapping Z0 breakpoint, writes M, bumps code_generation,
    // sets diverged, and blocks base-image extraction leakage.
    let live_stub = Arc::new(Mutex::new(StubState {
        mem: base_mem.clone(),
        regs: gba_regs(),
        ..Default::default()
    }));
    let (l_addr, l_h) = spawn_rsp_stub(Arc::clone(&live_stub));
    let mut ls = Session::<Gba, Gdb>::attach_gdb(&program, &base_spec, &gdb_cfg(l_addr, false))
        .expect("attach live");
    ls.install_probe(ProbeSpec {
        trigger: Trigger::Exec(Coord {
            context: 1,
            addr: 0x0800_0100,
        }),
        projections: vec![],
        mode: ProbeMode::Break,
    })
    .expect("install break probe");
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
        let z_rm = st
            .events
            .iter()
            .position(|e| e == "z0:0x8000100")
            .expect("z0 remove");
        let m_wr = st
            .events
            .iter()
            .position(|e| e == "M:0x8000100:02")
            .expect("M write");
        let z_re = st
            .events
            .iter()
            .rposition(|e| e == "Z0:0x8000100")
            .expect("Z0 rearm");
        assert!(
            z_rm < m_wr && m_wr < z_re,
            "expected z0 -> M -> Z0 order: {:?}",
            st.events
        );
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
            ])
            .expect("split ps"),
        )
        .expect("split rev");
    assert_ne!(
        split_rev.revision_id(),
        sdk_rev.revision_id(),
        "distinct edit boundaries yield distinct canonical RevisionId"
    );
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
                PatchEdit::new(0x0800_0100, vec![0x01, 0x20], vec![0x02, 0x20], None)
                    .expect("rev2 e1"),
                PatchEdit::new(0x0800_0102, vec![0x70, 0x47], vec![0x00, 0xbf], None)
                    .expect("rev2 e2"),
            ])
            .expect("rev2 ps"),
        )
        .expect("rev2");
    live_stub
        .lock()
        .expect("lock")
        .mem
        .insert(0x0800_0100, 0xff);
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
    assert_eq!(
        live_stub.lock().expect("lock").mem[&0x0800_0102],
        0x70,
        "disjoint edit must not be written when shared byte fails preflight"
    );

    let ls_closed = ls.close();
    assert!(ls_closed.reaped && ls_closed.detach_ok, "{ls_closed:?}");

    // Scenario 10e: Preflight mismatch on a VerifiedAtStop session downgrades evidence_level to diverged without bumping code_generation.
    let mut fresh_mem = base_mem.clone();
    fresh_mem.insert(0x0800_0100, 0x02);
    let verify_stub = Arc::new(Mutex::new(StubState {
        mem: fresh_mem,
        regs: gba_regs(),
        ..Default::default()
    }));
    let (v_addr, v_h) = spawn_rsp_stub(Arc::clone(&verify_stub));
    let mut vs =
        Session::<Gba, Gdb>::attach_gdb_revision(&sdk_rev, &base_spec, &gdb_cfg(v_addr, false))
            .expect("attach vs");
    assert_eq!(vs.evidence_level(), EvidenceLevel::VerifiedAtStop);
    verify_stub
        .lock()
        .expect("lock")
        .mem
        .insert(0x0800_0100, 0xee);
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
    assert_eq!(
        read_patch_file(&patch_p).expect("read patch").revision_id,
        rev.revision_id().to_id_string()
    );
    let _ = THUMB;
}

/// Regression test for PE revision-aware GDB attach (`GdbTarget::resolve_patch_file_offset`):
/// `object` is built without the `pe` feature, so attaching a PE target with `revision_id`
/// must resolve file-backed section offsets via `ir_image::pe::Executable`.
#[test]
fn pe_gdb_revision_attach_and_apply_revision() {
    use ir_sdk::{
        live::{
            EvidenceError, Gdb, GdbAttachConfig, GdbTargetSpec, MutationOutcome, SelectionRequest,
            Session,
        },
        prelude::{Pe64, Program},
    };

    let adapter = ensure_gdb_adapter();
    let dir = TempDir::new("pe-gdb-rev");

    let mut pe = pe_fixture::PeBuilder::new(true);
    pe.entry = pe_fixture::ENTRY_RVA;
    let code = vec![0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 7; ret
    pe.section(
        ".text",
        pe_fixture::ENTRY_RVA,
        0x200,
        pe_fixture::CODE,
        code.clone(),
    );
    let pe_bytes = pe.build();
    let orig_sha1 = sha1_hex(&pe_bytes);
    let pe_p = dir.join("tiny.exe");
    fs::write(&pe_p, &pe_bytes).expect("write pe");

    let base = admit(
        ImageSource::Pe(&pe_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("admit pe");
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
    let stub = Arc::new(Mutex::new(StubState {
        mem,
        regs: x86_regs,
        ..Default::default()
    }));
    let (addr, handle) = spawn_rsp_stub(Arc::clone(&stub));

    let program = Program::<Pe64>::from_pe_bytes(pe_bytes.clone()).expect("pe program");
    let base_spec = GdbTargetSpec::from_pe(&program, pe_p.clone()).expect("pe spec");
    let rev8 = program
        .apply_patch(
            PatchSet::from_edits(vec![
                PatchEdit::new(
                    entry_va,
                    vec![0xb8, 0x07, 0x00, 0x00, 0x00],
                    vec![0xb8, 0x08, 0x00, 0x00, 0x00],
                    None,
                )
                .expect("rev8 edit"),
            ])
            .expect("rev8 ps"),
        )
        .expect("rev8");
    let rev9 = program
        .apply_patch(
            PatchSet::from_edits(vec![
                PatchEdit::new(
                    entry_va,
                    vec![0xb8, 0x07, 0x00, 0x00, 0x00],
                    vec![0xb8, 0x09, 0x00, 0x00, 0x00],
                    None,
                )
                .expect("rev9 edit"),
            ])
            .expect("rev9 ps"),
        )
        .expect("rev9");

    let mut cfg = GdbAttachConfig::new(addr);
    cfg.adapter = Some(adapter);
    cfg.loopback_only = true;

    // Attach to already-patched PE stub using `revision_id` (exercises PE `resolve_patch_file_offset`).
    let mut session =
        Session::<Pe64, Gdb>::attach_gdb_revision(&rev8, &base_spec, &cfg).expect("attach pe rev8");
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

    let program =
        Program::<Gba>::from_gba_bytes(rom.clone(), None, AdmissionPolicy::AllowRawCartridge)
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
    let Err(fail_err) = Session::<Gba, Gdb>::attach_gdb(&program, &spec, &cfg(fail_addr, false))
    else {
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
    assert_eq!(
        refused,
        Some(EvidenceError::UnverifiedEvidence(EvidenceLevel::Unverified)),
        "{refused:?}"
    );
    assert!(
        stub.lock()
            .expect("lock")
            .events
            .iter()
            .all(|e| !e.starts_with("M:")),
        "must reject unverified observation extraction without mutating remote memory"
    );
    let unv_closed = unv_session.close();
    assert!(unv_closed.reaped && unv_closed.detach_ok, "{unv_closed:?}");
    let _ = unv_h.join();
}
