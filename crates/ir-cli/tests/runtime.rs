#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{fs, io::{BufReader, BufWriter, Write}, path::{Path, PathBuf}, process::{Child, ChildStdin, ChildStdout, Command, Output, Stdio}, sync::atomic::{AtomicU64, Ordering}, thread, time::{Duration, Instant}};

use ir_core::ast::{Bits, Endian, RegId, Width};
use ir_runtime::{AccessKind, AddrSpan, Arch, Capability, Coord, EventPayload, ImageContract, MemSpanQuery, MutableMachine, ObservableMachine, Placement, ProbeMode, ProbeSpec, Projection, ReturnBoundary, ReversibleMachine, RunUntil, RuntimeError, StateDelta, StateQuery, StopReason, TargetAddr, Trigger, X86_RFLAGS, transport::TransportMachine};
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

    fn build_index(&self) -> PathBuf {
        let path = self.dir.join("fixture.index");
        check(Command::new(CLI).args(["inspect", "--elf"]).arg(&self.image)
            .args(["--index-all", "--index-out"]).arg(&path).output().expect("index fixture"));
        path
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
    assert_eq!(initial.location, at.into());
    assert_eq!(initial.regs[&RegId(6)].low_u64(), u64::from(b'a'));
    assert_eq!(initial.regs[&arch_x86::ZF].low_u64(), initial.regs[&X86_RFLAGS].low_u64() >> 6 & 1);
    assert_eq!(initial.mem.read_exact(state, 16).expect("coalesced state"), [5u64.to_le_bytes(), [0;8]].concat());
    for bad in [1, at.addr] {
        let error = wire.apply(&StateDelta { regs: [(RegId(6), Bits::from_u64(Width::B64, 1))].into(),
            mem: vec![(state, vec![88]), (bad, vec![0])] }).expect_err("rejected second row");
        if bad == 1 { assert!(matches!(error, RuntimeError::MissingMemorySpan(_))); }
        else { assert!(matches!(error, RuntimeError::ReadOnlyMemory(_))); }
        assert_eq!(wire.snapshot(&query).expect("state after rejection"), initial);
    }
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
    let index = fixture.build_index();
    let result = report(fixture.cli("probe").args(["--probe", "transfer:dispatch", "--watch", "state+8:8", "--trace-out"]).arg(&trace).args(["--", "b"]));
    assert_eq!(result["stop"]["reason"]["kind"], "Exited");
    let events = result["events"].as_array().expect("runtime events");
    assert_eq!(events[0]["payload"]["kind"], "WatchHit");
    assert_eq!(events[0]["payload"]["stop_function"], "sample");
    assert_eq!(events[0]["payload"]["delta"]["old_bytes"], serde_json::json!([0,0,0,0,0,0,0,0]));
    assert_eq!(events[0]["payload"]["delta"]["new_bytes"], serde_json::json!([43,1,0,0,0,0,0,0]));
    assert_eq!(events[1]["payload"]["dst"]["coord"]["addr"], fixture.symbol("xor_value"));
    let audit = check(Command::new(CLI).arg("trace-audit").arg(index).arg(trace).args(["--format", "json"]).output().expect("audit runtime trace"));
    let _parsed: Value = serde_json::from_str(&audit).expect("audit JSON");
    let capped_trace = fixture.dir.join("bounded.json");
    let capped = report(fixture.cli("probe").args(["--probe", "exec:marker", "--max-events", "1", "--trace-out"]).arg(&capped_trace));
    let document: Value = serde_json::from_slice(&fs::read(capped_trace).expect("export")).expect("bounded trace");
    assert_eq!(document["truncated"], true);
    assert_eq!(capped["complete"], false);
    assert_eq!(capped["event_count"], 1);
}

#[test]
fn dynamic_plan_binds_plt_and_got_tail_calls_as_machine_jumps() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("dynamic.S");
    fs::write(&source, r#"
        .text
        .globl main
        .type main,@function
    main:
        sub $8, %rsp
        call getpid@PLT
        call tail
        xor %eax, %eax
        add $8, %rsp
        ret
        .size main,.-main
        .globl tail
        .type tail,@function
    tail:
        jmp *getuid@GOTPCREL(%rip)
        .size tail,.-tail
        .section .note.GNU-stack,"",@progbits
    "#).expect("write dynamic fixture");
    check(Command::new("gcc").args(["-no-pie", "-Wl,-z,lazy"]).arg(source)
        .arg("-o").arg(&fixture.image).output().expect("link against libc"));
    let index = fixture.build_index();
    let plan = report(Command::new(CLI).args(["runtime", "plan", "--format", "json", "--index"]).arg(&index));
    let tail = fixture.symbol("tail");
    let bytes = fs::read(&fixture.image).expect("linked instructions");
    let file = object::File::parse(&*bytes).expect("ELF");
    use object::ObjectSection;
    let plt = file.section_by_name(".plt").expect("PLT");
    let in_plt = plt.address()..plt.address() + plt.size();
    let planned = plan["probes"].as_array().expect("semantic probes");
    assert!(planned.iter().any(|spec| {
        let trigger = &spec["trigger"];
        trigger["transfer_kind"] == "IndirectCall"
            && trigger["coord"]["addr"].as_u64().is_some_and(|at| in_plt.contains(&at) || at == tail)
    }), "{plan}");
    let result = report(fixture.cli("probe").arg("--index").arg(&index).args(["--plan-all", "--"]));
    assert_eq!(result["stop"]["reason"], serde_json::json!({"kind":"Exited","code":0}));
    let jumps: Vec<_> = result["events"].as_array().expect("live events").iter()
        .map(|event| &event["payload"])
        .filter(|payload| payload["transfer_kind"] == "IndirectJump")
        .filter_map(|payload| payload["src"]["addr"].as_u64()).collect();
    assert!(jumps.iter().any(|at| in_plt.contains(at)), "{result}");
    assert!(jumps.contains(&tail), "{result}");
    let manual = report(fixture.cli("probe").args(["--probe", "transfer:tail:jump"]));
    assert_eq!(manual["events"][0]["payload"]["transfer_kind"], "IndirectJump");
}

#[test]
fn manual_transfer_and_plan_all_capture_a_single_occurrence() {
    let fixture = Fixture::new();
    let index = fixture.build_index();
    let dispatch = fixture.symbol("dispatch");
    let result = report(fixture.cli("probe").arg("--index").arg(index)
        .args(["--probe", "transfer:dispatch", "--probe", "exec:sample", "--plan-all", "--"]));
    let transfers: Vec<_> = result["events"].as_array().expect("events").iter()
        .filter(|event| event["payload"]["src"]["addr"] == dispatch).collect();
    assert_eq!(transfers.len(), 1, "{result}");
    assert_eq!(transfers[0]["payload"]["dst"]["coord"]["addr"], fixture.symbol("add_value"));
}

#[test]
fn live_plan_budget_counts_bound_unique_transfers_not_semantic_exits() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("returns.S");
    // A pushed register replaces the return token: the semantic exits are
    // unresolved jumps but the actual RET instructions cannot be probed.
    fs::write(&source, r#"
        .text
        .macro exit_site
        .type return_\@,@function
    return_\@:
        push %rax
        ret
        .size return_\@,.-return_\@
        .endm
        .rept 255
        exit_site
        .endr
        .globl _start
        .type _start,@function
    _start:
        lea marker(%rip),%rax
        call first
        call second
        xor %edi,%edi
        mov $60,%eax
        syscall
        .size _start,.-_start
        .type first,@function
    first:
        call *%rax
        ret
        .size first,.-first
        .type second,@function
    second:
        call *%rax
        ret
        .size second,.-second
        .type marker,@function
    marker:
        ret
        .size marker,.-marker
        .section .note.GNU-stack,"",@progbits
    "#).expect("write fixture");
    check(Command::new("gcc").args(["-nostdlib", "-no-pie"]).arg(source)
        .arg("-o").arg(&fixture.image).output().expect("link fixture"));
    let index = fixture.build_index();
    let first = fixture.symbol("first");
    let second = fixture.symbol("second");
    let plan = report(Command::new(CLI).args(["runtime", "plan", "--format", "json", "--index"]).arg(&index));
    let candidates = plan["probes"].as_array().expect("semantic candidates");
    assert_eq!(candidates.len(), 256);
    assert_eq!(candidates[255]["trigger"]["coord"]["addr"], first);
    for mode in ["--plan-all", "--plan-open"] {
        let result = report(fixture.cli("probe").arg("--index").arg(&index)
            .args(["--probe", "transfer:first", mode, "--"]));
        let sources: Vec<_> = result["events"].as_array().expect("events").iter()
            .map(|event| event["payload"]["src"]["addr"].as_u64().expect("transfer")).collect();
        assert_eq!(sources, [first, second], "{mode}");
    }
}

#[test]
fn invalid_probe_selectors_explain_site_requirements() {
    let fixture = Fixture::new();
    for (flag, value, expected) in [
        ("--watch", "MISSING_SYM:4", "ELF symbol"),
        ("--probe", "call:sample", "call instruction site"),
        ("--probe", "transfer:marker", "call or indirect jump"),
    ] {
        let output = fixture.cli("probe").args([flag, value]).output().expect("runtime CLI");
        assert!(!output.status.success());
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(diagnostic.contains(expected), "{diagnostic}");
        if flag == "--watch" {
            assert!(!diagnostic.contains("function symbol"), "{diagnostic}");
        } else if value.starts_with("call:") {
            assert!(diagnostic.contains("exec:"), "{diagnostic}");
        }
    }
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
    let terminated = report(fixture.cli("diverge").args(["--probe", "exec:sample", "--run-a", "a", "--run-b", "x"]));
    assert_eq!(terminated["divergence"]["kind"], "TerminalOutcome");
    assert_eq!(terminated["stop_a"]["code"], 0);
    assert_eq!(terminated["stop_b"]["code"], 1);
    let failure = fixture.cli("probe").args(["--timeout-ms", "500", "--", "z"]).output().expect("deadline-bounded run");
    assert!(!failure.status.success());
    let (pid, diagnostic) = failure.stderr.split_first_chunk::<8>().expect("guest announced its PID on stderr");
    let pid = u64::from_le_bytes(*pid);
    assert!(String::from_utf8_lossy(diagnostic).contains("deadline elapsed"));
    assert!(pid > 1 && !Path::new(&format!("/proc/{pid}")).exists(), "guest process {pid} survived CLI timeout");
}

#[test]
fn native_call_boundaries_require_calls_and_capture_before_transfer() {
    let fixture = Fixture::new();
    let result = report(fixture.cli("probe").args(["--probe", "call:dispatch:regs=rax,rip", "--", "b"]));
    let sample = &result["events"][0]["payload"];
    assert_eq!(sample["kind"], "CallSample");
    assert_eq!(sample["regs"]["rip"], fixture.symbol("dispatch"));
    assert_eq!(sample["regs"]["rax"], fixture.symbol("xor_value"));
    assert_eq!(sample["callee"]["coord"]["addr"], fixture.symbol("xor_value"));
    let (adapter, mut wire) = fixture.connect(&[]);
    let pid = guest_pid(&adapter);
    for trigger in [Trigger::Exec(coord(fixture.symbol("state"))), Trigger::CallBoundary(coord(fixture.symbol("marker")))] {
        assert!(matches!(wire.install(ProbeSpec { trigger, mode: ProbeMode::Stream, projections: vec![] }), Err(RuntimeError::InvalidProbe)));
    }
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn hardware_filters_do_not_assert_exact_operations_and_slices_are_unique() {
    let fixture = Fixture::new();
    let (mut adapter, mut wire) = fixture.connect(&[]);
    let span = AddrSpan { start: fixture.symbol("state"), len: 8 };
    wire.install(ProbeSpec { trigger: Trigger::MemAccess { span, access: AccessKind::ReadWrite }, mode: ProbeMode::Stream, projections: vec![] }).expect("watch without delta");
    wire.install(ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol("sample"))), mode: ProbeMode::Stream,
        projections: [0, 8].map(|offset| Projection::MemSlice { base: RegId(7), offset, len: 8 }).into() }).expect("two slices");
    let stop = wire.run(RunUntil::Exit).expect("observe");
    let events = wire.drain_events().expect("drain");
    assert!(events.iter().any(|e| matches!(e.payload, EventPayload::WatchHit { watched, trigger: AccessKind::ReadWrite, delta: None, .. } if watched == span)));
    let recording = ir_runtime::Recording::new(wire.contract().clone(), events, stop, ir_runtime::TruncationReason::EventLimit);
    let trace = ir_runtime::to_ir_trace_v2(&recording).expect("multiple distinct captures");
    assert_eq!(trace.snapshots.len(), 2);
    assert!(trace.mem_ranges.is_empty());
    drop(wire);
    assert!(adapter.wait().expect("adapter exit").success());
}

#[test]
fn short_chain_and_adjusting_return_survive_observer_breaks() {
    let fixture = Fixture::new();
    let result = report(fixture.cli("diff-exec").args(["--symbol", "visit_node", "--chase-depth", "8", "--", "s"]));
    assert_eq!(result["status"], "ExactMatch", "{result}");
    assert_eq!(result["chase_ends"][0]["kind"], "Null");
    let payload = report(fixture.cli("diff-exec").args(["--symbol", "sample", "--chase-depth", "8", "--", "a"]));
    assert_eq!(payload["status"], "ExactMatch", "{payload}");
    assert_eq!(payload["chase_ends"][0], serde_json::json!({"kind":"Unavailable", "addr":5}));
    let (adapter, mut wire) = fixture.connect(&["s"]);
    let pid = guest_pid(&adapter);
    let at = |name| ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol(name))), mode: ProbeMode::Break, projections: vec![] };
    let entry = wire.install(at("visit_node")).expect("entry");
    let inside = wire.install(at("inside_node")).expect("after push");
    assert_eq!(wire.run(RunUntil::Trigger(entry)).expect("entry").reason, StopReason::ProbeHit(entry));
    let goal = RunUntil::Return(ReturnBoundary::StackSlot { sp: arch_x86::RSP, offset: 0, width: Width::B64, endian: Endian::Little });
    assert_eq!(wire.run(goal).expect("inside").reason, StopReason::ProbeHit(inside));
    assert!(matches!(wire.run(goal).expect("ret imm").reason, StopReason::Returned(TargetAddr::Module(_))));
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn redirected_frame_does_not_inherit_the_paused_return_goal() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&["s"]);
    let pid = guest_pid(&adapter);
    let at = |name| ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol(name))), mode: ProbeMode::Break, projections: vec![] };
    let entry = wire.install(at("visit_node")).expect("entry");
    let inside = wire.install(at("inside_node")).expect("after push");
    wire.run(RunUntil::Trigger(entry)).expect("entry");
    let goal = RunUntil::Return(ReturnBoundary::StackSlot { sp: arch_x86::RSP, offset: 0, width: Width::B64, endian: Endian::Little });
    assert_eq!(wire.run(goal).expect("pause").reason, StopReason::ProbeHit(inside));
    let sp = fixture.symbol("state");
    let destination = fixture.symbol("exit_guest");
    wire.apply(&StateDelta {
        regs: [(arch_x86::RIP, Bits::from_u64(Width::B64, fixture.symbol("marker"))), (arch_x86::RSP, Bits::from_u64(Width::B64, sp))].into(),
        mem: vec![(sp, destination.to_le_bytes().to_vec())],
    }).expect("redirect");
    assert_eq!(wire.run(goal).expect("new frame").reason, StopReason::Returned(coord(destination).into()));
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn oversized_occurrences_do_not_leak_a_prefix() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&[]);
    let pid = guest_pid(&adapter);
    // Repeated visits eventually exhaust the queue in a multi-row occurrence.
    wire.install(ProbeSpec { trigger: Trigger::Exec(coord(fixture.symbol("marker"))), mode: ProbeMode::Stream,
        projections: vec![Projection::MemSlice { base: RegId(7), offset: 0, len: 8 }; 32] }).expect("large occurrence");
    assert!(matches!(wire.run(RunUntil::Exit), Err(RuntimeError::EventQueueFull)));
    let events = wire.drain_events().expect("committed groups");
    assert!(!events.is_empty());
    for group in events.chunk_by(|a, b| a.epoch == b.epoch) { assert_eq!(group.len(), 33); }
    drop(wire);
    reaps(adapter, pid);
}

#[test]
fn ordinary_guest_signal_reaches_its_handler() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("handled.c");
    fs::write(&source, r#"
#include <signal.h>
#include <unistd.h>
static volatile sig_atomic_t caught;
static void record(int sig) { caught=sig; }
int main(int argc, char **argv) {
    if (argc>1) { fork(); return 0; }
    signal(SIGUSR1,record); raise(SIGUSR1);
    if (caught!=SIGUSR1) return 1;
    signal(SIGTRAP,record); raise(SIGTRAP);
    return caught==SIGTRAP ? 7 : 2;
}
"#).expect("guest source");
    check(Command::new("gcc").arg(source).arg("-o").arg(&fixture.image).output().expect("signal fixture"));
    let report = report(&mut fixture.cli("probe"));
    assert_eq!(report["stop"]["reason"]["code"], 7, "{report}");
    let trace = fixture.dir.join("fork.json");
    let stopped = fixture.cli("probe").arg("--trace-out").arg(&trace).args(["--", "fork"]).output().expect("process-tree stop");
    assert!(!stopped.status.success() && !trace.exists());
    assert!(String::from_utf8_lossy(&stopped.stderr).contains("observation incomplete"));
}

#[test]
fn readable_prefix_ends_before_an_unbacked_file_page() {
    let fixture = Fixture::new();
    let source = fixture.dir.join("partial.c");
    fs::write(&source, r#"
#include <stdio.h>
#include <unistd.h>
#include <sys/mman.h>
__attribute__((noinline)) long visit(long **node) { return (long)node[1]; }
int main(void) {
    FILE *f=tmpfile();
    long page=sysconf(_SC_PAGESIZE);
    if (!f || ftruncate(fileno(f),page)) return 1;
    char *data=mmap(NULL,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE,fileno(f),0);
    if (data==MAP_FAILED) return 2;
    long **node=(long **)data;
    node[0]=(long *)(data+page);
    return visit(node);
}
"#).expect("guest source");
    check(Command::new("gcc").arg(source).arg("-o").arg(&fixture.image).output().expect("file mapping fixture"));
    for depth in ["1", "3"] {
        let result = report(fixture.cli("diff-exec").args(["--symbol", "visit", "--chase-depth", depth]));
        assert_eq!(result["status"], "ExactMatch", "{result}");
        assert_eq!(result["chase_ends"][0]["kind"], "Unavailable");
    }
}

#[test]
fn cold_adapter_build_obeys_the_request_deadline() {
    let fixture = Fixture::new();
    let cache = fixture.dir.join("empty-cache");
    // Do not pick up a prebuilt adapter adjacent to the workspace binary.
    let isolated = fixture.dir.join("isolated");
    fs::create_dir(&isolated).expect("isolated CLI");
    let binary = isolated.join("custom-ir");
    if let Err(error) = fs::hard_link(CLI, &binary) {
        assert_eq!(error.kind(), std::io::ErrorKind::CrossesDevices);
        fs::copy(CLI, &binary).expect("copy across filesystems");
    }
    let output = Command::new(binary).args(["runtime", "probe", "--elf"]).arg(&fixture.image)
        .args(["--timeout-ms", "1"]).env_remove("CUSTOM_IR_PTRACE_ADAPTER").env("XDG_CACHE_HOME", &cache)
        .output().expect("deadline-bounded cold build");
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("deadline elapsed"));
    let built = cache.join("custom-ir");
    assert!(!built.exists() || fs::read_dir(built).expect("cache").next().is_none());
}

#[test]
fn syscall_single_step_and_truncated_header_have_distinct_outcomes() {
    let fixture = Fixture::new();
    let (adapter, mut wire) = fixture.connect(&["z"]);
    let pid = guest_pid(&adapter);
    let pc = fixture.symbol("get_pid_syscall");
    let id = wire.install(ProbeSpec { trigger: Trigger::Exec(coord(pc)), mode: ProbeMode::Break, projections: vec![] }).expect("syscall probe");
    assert_eq!(wire.run(RunUntil::Trigger(id)).expect("reach syscall").reason, StopReason::ProbeHit(id));
    let stop = wire.run(RunUntil::Steps(1)).expect("single step syscall");
    assert_eq!(stop.reason, StopReason::StepLimit);
    assert_eq!(stop.location, coord(pc + 2).into());
    drop(wire);
    reaps(adapter, pid);
    let mut adapter = Command::new(&fixture.adapter).arg(&fixture.image).stdin(Stdio::piped()).spawn().expect("adapter");
    adapter.stdin.take().expect("stdin").write_all(b"IRPB").expect("partial header");
    assert!(!adapter.wait().expect("protocol error").success());
}

#[test]
fn runtime_pie_uses_link_coordinates_and_relocates_named_watches() {
    let fixture = Fixture::new();
    runtime_elf::build(&fixture.image, true);
    let (adapter, mut wire) = fixture.connect(&[]);
    let pid = guest_pid(&adapter);
    let state = wire.snapshot(&StateQuery { regs: vec![arch_x86::RIP], mem_spans: vec![] }).expect("initial loader stop");
    assert_eq!(state.location, TargetAddr::External { context: 0, addr: state.regs[&arch_x86::RIP].low_u64() });
    drop(wire);
    reaps(adapter, pid);
    let at = fixture.symbol("xor_value");
    let data = fixture.symbol("state");
    let result = report(fixture.cli("probe").args(["--probe", "transfer:dispatch", "--watch", "state+8:8", "--", "b"]));
    let base = result["placement"]["runtime_base"].as_u64().expect("runtime base");
    assert_ne!(base, 0);
    assert_eq!(result["events"][0]["payload"]["watched"]["start"], base+data+8);
    assert_eq!(result["events"][1]["payload"]["dst"]["coord"]["addr"], at);
    let same = report(fixture.cli("diverge").args(["--probe", "transfer:dispatch", "--watch", "state+8:8", "--run-a", "b", "--run-b", "b"]));
    assert_eq!(same["status"], "NoDivergence", "{same}");
}
