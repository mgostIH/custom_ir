#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{fs, io::{BufReader, BufWriter}, path::{Path, PathBuf}, process::{Child, ChildStdin, ChildStdout, Command, Output, Stdio}, sync::atomic::{AtomicU64, Ordering}, thread, time::{Duration, Instant}};

use ir_core::ast::{Bits, Endian, RegId, Width};
use ir_runtime::{AddrSpan, Arch, Capability, Coord, EventPayload, ImageContract, MemSpanQuery, MutableMachine, ObservableMachine, Placement, ProbeMode, ProbeSpec, Projection, ReturnBoundary, ReversibleMachine, RunUntil, RuntimeError, StateDelta, StateQuery, StopReason, TargetAddr, Trigger, X86_RFLAGS, transport::TransportMachine};
use object::{Object, ObjectSymbol};
use serde_json::Value;

#[path = "support/runtime_elf.rs"]
mod runtime_elf;

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");
static NEXT: AtomicU64 = AtomicU64::new(0);

struct Fixture { dir: PathBuf, image: PathBuf, adapter: PathBuf }
impl Fixture {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!("ir-runtime-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        fs::create_dir(&dir).expect("isolated fixture directory");
        let image = dir.join("fixture.elf");
        runtime_elf::build(&image, false);
        let adapter = if let Some(adapter) = std::env::var_os("CUSTOM_IR_TEST_ADAPTER") { PathBuf::from(adapter) }
        else {
            let adapter = dir.join("linux_ptrace_adapter");
            let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tools/runtime/linux_ptrace_adapter.c");
            let result = Command::new("gcc").args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
                .arg(source).arg("-o").arg(&adapter).output().expect("C11 compiler");
            assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
            adapter
        };
        Self { dir, image, adapter }
    }

    fn cli(&self, subcommand: &str) -> Command {
        let mut command = Command::new(CLI);
        command.args(["runtime", subcommand, "--format", "json", "--elf"]).arg(&self.image).arg("--adapter").arg(&self.adapter);
        command
    }

    fn connect(&self, args: &[&str]) -> (Child, Wire) {
        let data = fs::read(&self.image).expect("guest image");
        let expected = ImageContract { arch: Arch::X86_64, sha1: ir_runtime::ImageDigest(arch_common::image_sha1(&data)),
            placement: Placement { static_base: 0, runtime_base: 0, mapping_spans: vec![] } };
        let mut adapter = Command::new(&self.adapter).arg(&self.image).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("adapter");
        let reader = BufReader::new(adapter.stdout.take().expect("adapter stdout"));
        let writer = BufWriter::new(adapter.stdin.take().expect("adapter stdin"));
        match TransportMachine::connect(reader, writer, &expected) {
            Ok(machine) => (adapter, machine),
            Err(error) => { let _ = adapter.wait(); panic!("adapter handshake: {error}"); }
        }
    }

    fn symbol(&self, name: &str) -> u64 {
        let bytes = fs::read(&self.image).expect("ELF bytes");
        object::File::parse(&*bytes).expect("ELF symbols").symbols().find(|s| s.name() == Ok(name)).expect("fixture symbol").address()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) { fs::remove_dir_all(&self.dir).expect("fixture cleanup"); }
}

type Wire = TransportMachine<BufReader<ChildStdout>, BufWriter<ChildStdin>>;
fn coord(addr: u64) -> Coord { Coord { context: 0, addr } }
fn check(output: Output) -> String {
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).expect("CLI output")
}
fn report(command: &mut Command) -> Value {
    serde_json::from_str(&check(command.output().expect("runtime CLI"))).expect("JSON report")
}
fn guest_pid(adapter: &Child) -> u32 {
    let id = adapter.id();
    fs::read_to_string(format!("/proc/{id}/task/{id}/children")).expect("adapter's child list").trim().parse().expect("one traced child")
}
fn reaps(mut adapter: Child, pid: u32) {
    let deadline = Instant::now()+Duration::from_secs(2);
    let status = loop {
        if let Some(status) = adapter.try_wait().expect("adapter wait") { break status; }
        if Instant::now() >= deadline {
            let _ = adapter.kill();
            let _ = adapter.wait();
            panic!("adapter did not exit after closing its protocol stream");
        }
        thread::sleep(Duration::from_millis(5));
    };
    assert!(status.success(), "adapter exited with {status}");
    assert!(!Path::new(&format!("/proc/{pid}")).exists(), "guest process {pid} survived adapter EOF");
}

#[test]
fn runtime_adapter_mutates_selected_state_and_reaps_the_stopped_guest() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&["a"]);
    let pid = guest_pid(&adapter);
    assert!(wire.capabilities().supports(Capability::HardwareWatchpoint));
    let at = coord(fixture.symbol("sample"));
    let trigger = Trigger::Exec(at);
    let first = wire.install(ProbeSpec { trigger, mode: ProbeMode::Stream, projections: vec![] }).expect("stream probe");
    let second = wire.install(ProbeSpec { trigger, mode: ProbeMode::Break, projections: vec![] }).expect("second reference");
    wire.remove(first).expect("retain second reference to INT3");
    assert_eq!(wire.run(RunUntil::Trigger(second)).expect("native entry").reason, StopReason::ProbeHit(second));
    wire.remove(second).expect("restore instruction");
    let state = fixture.symbol("state");
    let query = StateQuery { regs: vec![RegId(6), arch_x86::RIP, arch_x86::ZF, X86_RFLAGS],
        mem_spans: vec![MemSpanQuery::RegRelative { reg: RegId(7), offset: 0, len: 8 }, MemSpanQuery::Absolute(AddrSpan { start: state+4, len: 12 })] };
    let initial = wire.snapshot(&query).expect("entry state with overlapping memory projections");
    assert_eq!(initial.coord, at);
    assert_eq!(initial.regs[&RegId(6)].low_u64(), u64::from(b'a'));
    assert_eq!(initial.regs[&arch_x86::ZF].low_u64(), initial.regs[&X86_RFLAGS].low_u64() >> 6 & 1);
    assert_eq!(initial.mem.read_exact(state, 16).expect("coalesced state"), [5u64.to_le_bytes(), [0;8]].concat());
    wire.apply(&StateDelta { regs: [(RegId(6), Bits::from_u64(Width::B64, 3))].into(), mem: vec![(state, 8u64.to_le_bytes().to_vec())] }).expect("mutate entry inputs");
    assert_eq!(wire.run(RunUntil::Steps(1)).expect("one native instruction").steps, 1);
    let stop = wire.run(RunUntil::Return(ReturnBoundary::StackSlot { sp: arch_x86::RSP, offset: 0, width: Width::B64, endian: Endian::Little })).expect("native return");
    assert!(matches!(stop.reason, StopReason::Returned(TargetAddr::Module(_))));
    let final_state = wire.snapshot(&StateQuery { regs: vec![RegId(0)], mem_spans: query.mem_spans }).expect("return state");
    assert_eq!(final_state.regs[&RegId(0)].low_u64(), 17);
    assert_eq!(final_state.mem.read_exact(state+8, 8), Ok(17u64.to_le_bytes().to_vec()));
    let unmapped = AddrSpan { start: 1, len: 8 };
    assert!(matches!(wire.snapshot(&StateQuery { regs: vec![], mem_spans: vec![MemSpanQuery::Absolute(unmapped)] }),
        Err(RuntimeError::MissingMemorySpan(span)) if span==unmapped));
    assert!(matches!(wire.checkpoint(), Err(RuntimeError::UnsupportedCapability(Capability::Reversible))));
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn runtime_drains_more_than_one_page_without_losing_causal_order() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&[]);
    wire.install(ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol("marker"))), mode: ProbeMode::Stream,
        projections: vec![Projection::Regs(vec![RegId(1)])] }).expect("stream marker");
    assert_eq!(wire.run(RunUntil::Exit).expect("completed native execution").reason, StopReason::Exited(0));
    let rows = wire.drain_events().expect("valid pages");
    for (offset, row) in rows.iter().enumerate() {
        assert!(matches!(&row.payload, EventPayload::Hit { regs, .. } if regs[&RegId(1)].low_u64()==300-offset as u64));
    }
    assert_eq!(rows.len(), 300);
    assert!(rows.windows(2).all(|pair| pair[0].epoch < pair[1].epoch));
    drop(wire);
    assert!(adapter.wait_with_output().expect("adapter completion").status.success());
}

#[test]
fn runtime_probe_exports_auditable_edges_and_exact_write_deltas() {
    let fixture = Fixture::new();
    let trace = fixture.dir.join("trace.json");
    let index = fixture.dir.join("fixture.index");
    check(Command::new(CLI).args(["inspect", "--elf"]).arg(&fixture.image).args(["--index-all", "--index-out"]).arg(&index).output().expect("build fixture index"));
    let result = report(fixture.cli("probe").args(["--probe", "transfer:dispatch", "--watch", "state+8:8", "--trace-out"]).arg(&trace).args(["--", "b"]));
    assert_eq!(result["stop"]["reason"]["kind"], "Exited");
    let events = result["events"].as_array().expect("runtime events");
    assert_eq!(events[0]["payload"]["old_bytes"], serde_json::json!([0,0,0,0,0,0,0,0]));
    assert_eq!(events[0]["payload"]["new_bytes"], serde_json::json!([43,1,0,0,0,0,0,0]));
    assert_eq!(events[1]["payload"]["dst"]["coord"]["addr"], fixture.symbol("xor_value"));
    let audit = check(Command::new(CLI).arg("trace-audit").arg(index).arg(trace).args(["--format", "json"]).output().expect("audit runtime trace"));
    let _parsed: Value = serde_json::from_str(&audit).expect("audit JSON");
    let capped = report(fixture.cli("probe").args(["--probe", "exec:marker", "--max-events", "1"]));
    assert_eq!(capped["complete"], false);
    assert_eq!(capped["event_count"], 1);
}

#[test]
fn runtime_diff_and_divergence_report_their_first_observable_outcome() {
    let fixture = Fixture::new();
    let diff = report(fixture.cli("diff-exec").args(["--symbol", "sample", "--mem-span", "rdi+0:16", "--", "a"]));
    assert_eq!(diff["status"], "ExactMatch", "{diff}");
    let boundary = report(fixture.cli("diff-exec").args(["--symbol", "sample", "--", "a"]));
    assert_eq!(boundary["boundary"]["kind"], "MissingMemorySpan", "{boundary}");
    let divergence = report(fixture.cli("diverge").args(["--watch", "state+8:8", "--probe", "transfer:dispatch", "--run-a", "a", "--run-b", "b"]));
    assert_eq!(divergence["divergence"]["index"], 0);
    assert_eq!(divergence["divergence"]["kind"], "WriteDelta");
    let same = report(fixture.cli("diverge").args(["--probe", "transfer:dispatch", "--run-a", "a", "--run-b", "a"]));
    assert_eq!(same["status"], "NoDivergence");
    let failure = fixture.cli("probe").args(["--timeout-ms", "500", "--", "z"]).output().expect("deadline-bounded run");
    assert!(!failure.status.success());
    let (pid, diagnostic) = failure.stderr.split_first_chunk::<8>().expect("guest announced its PID on stderr");
    let pid = u64::from_le_bytes(*pid);
    assert!(String::from_utf8_lossy(diagnostic).contains("deadline elapsed"));
    assert!(pid > 1 && !Path::new(&format!("/proc/{pid}")).exists(), "guest process {pid} survived CLI timeout");
}

#[test]
fn runtime_pie_uses_link_coordinates_and_relocates_named_watches() {
    let fixture = Fixture::new();
    runtime_elf::build(&fixture.image, true);
    let at = fixture.symbol("xor_value");
    let data = fixture.symbol("state");
    let result = report(fixture.cli("probe").args(["--probe", "transfer:dispatch", "--watch", "state+8:8", "--", "b"]));
    let base = result["placement"]["runtime_base"].as_u64().expect("runtime base");
    assert_ne!(base, 0);
    assert_eq!(result["events"][0]["payload"]["addr"], base+data+8);
    assert_eq!(result["events"][1]["payload"]["dst"]["coord"]["addr"], at);
    let same = report(fixture.cli("diverge").args(["--probe", "transfer:dispatch", "--watch", "state+8:8", "--run-a", "b", "--run-b", "b"]));
    assert_eq!(same["status"], "NoDivergence", "{same}");
}
