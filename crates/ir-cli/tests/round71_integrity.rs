#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![allow(clippy::unwrap_used, reason = "integration test assertions")]
//! Round 71 Phase 71.1 & 71.2 integrity regression suite:
//! - Safe artifact publication & input-as-output aliasing refusal (direct, symlink, hard link)
//! - Bounded `compare --axioms --private-stack` & `--ram` admission
//! - Oversized ELF zero-fill & import-slot overflow admission checks
//! - Linux adapter instruction-boundary / overlap BPs, `MAP_SHARED` write refusal,
//!   `SignalStop(sig)` + handled `SIGSEGV` under `RunUntil::Return`, and stale DSO invalidation.

use std::{
    fs,
    io::{BufReader, BufWriter},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::{Child, ChildStdin, ChildStdout, Command, Output, Stdio},
    sync::{
        OnceLock,
        atomic::{AtomicU64, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

use arch_common::MachineTarget;
use ir_core::ast::RegId;
use ir_image::{AdmissionPolicy, ImageSource, PlacementRequest};
use ir_protocol::{
    Coord, EvidenceLevel, ImageContract, MutableMachine, ObservableMachine, Placement, ProbeMode,
    ProbeSpec, ReturnGoal, RunUntil, RuntimeError, StateDelta, StateQuery, StopReason,
    TransferKind, Trigger, transport::TransportMachine,
};
use object::{Object, ObjectSymbol};

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");
static NEXT: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(prefix: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "ir-r71-{prefix}-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check_ok(out: Output) -> String {
    assert!(
        out.status.success(),
        "command failed ({:?}):\nstdout: {}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn test_adapter() -> &'static Path {
    static ADAPTER: OnceLock<PathBuf> = OnceLock::new();
    ADAPTER.get_or_init(|| {
        if let Some(path) = std::env::var_os("CUSTOM_IR_PTRACE_ADAPTER") {
            return fs::canonicalize(path).expect("CUSTOM_IR_PTRACE_ADAPTER");
        }
        let sibling = Path::new(CLI).with_file_name("ir-linux-adapter");
        if !sibling.is_file() {
            let profile = sibling.parent().expect("CLI profile");
            let mut build = Command::new(env!("CARGO"));
            build.args(["build", "--locked", "--offline", "-p", "ir-linux-adapter"]);
            if profile.ends_with("release") {
                build.arg("--release");
            }
            check_ok(build.output().expect("build ir-linux-adapter"));
        }
        sibling
    })
}

type Wire = TransportMachine<BufReader<ChildStdout>, BufWriter<ChildStdin>>;

fn connect(image: &Path, args: &[&str]) -> (Child, Wire) {
    let data = fs::read(image).expect("read guest elf");
    let expected = ImageContract {
        target: MachineTarget::X86_SYSV,
        sha1: ir_protocol::ImageDigest(arch_common::image_sha1(&data)),
        placement: Placement {
            static_base: 0,
            runtime_base: 0,
            mapping_spans: vec![],
        },
    };
    let mut adapter = Command::new(test_adapter())
        .arg(image)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn adapter");
    let reader = BufReader::new(adapter.stdout.take().expect("stdout"));
    let writer = BufWriter::new(adapter.stdin.take().expect("stdin"));
    let wire = TransportMachine::connect(reader, writer, &expected).expect("adapter handshake");
    (adapter, wire)
}

fn guest_pid(adapter: &Child) -> u32 {
    let id = adapter.id();
    fs::read_to_string(format!("/proc/{id}/task/{id}/children"))
        .expect("adapter child list")
        .trim()
        .parse()
        .expect("one child pid")
}

fn reap_guest(mut adapter: Child, pid: u32) {
    let _ = adapter.wait();
    let deadline = Instant::now() + Duration::from_secs(2);
    while Path::new(&format!("/proc/{pid}")).exists() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(5));
    }
    assert!(!Path::new(&format!("/proc/{pid}")).exists(), "guest {pid} leaked");
}

fn elf_symbol(image: &Path, name: &str) -> u64 {
    let bytes = fs::read(image).expect("read elf");
    object::File::parse(&*bytes)
        .expect("parse elf")
        .symbols()
        .find(|s| s.name() == Ok(name))
        .unwrap_or_else(|| panic!("missing symbol {name}"))
        .address()
}

fn compile_c(dir: &Path, name: &str, src: &str, extra_flags: &[&str]) -> PathBuf {
    let c_path = dir.join(format!("{name}.c"));
    let bin_path = dir.join(format!("{name}.elf"));
    fs::write(&c_path, src).expect("write c source");
    let mut cmd = Command::new("gcc");
    cmd.args(["-O1", "-no-pie"]).args(extra_flags).arg(&c_path).arg("-o").arg(&bin_path);
    check_ok(cmd.output().expect("gcc"));
    bin_path
}

#[test]
fn input_as_output_aliasing_refused_across_direct_symlink_and_hardlink() {
    let dir = TempDir::new("alias");
    let elf = compile_c(dir.path(), "tiny", "int add1(int x) { return x + 1; }\nint main(void) { return add1(0); }\n", &[]);
    let orig_bytes = fs::read(&elf).expect("read orig elf");

    let sym_alias = dir.path().join("elf_symlink");
    symlink(&elf, &sym_alias).expect("symlink");
    let hard_alias = dir.path().join("elf_hardlink");
    fs::hard_link(&elf, &hard_alias).expect("hardlink");

    // --index-out aliasing input binary (direct, symlink, hardlink)
    for (label, target) in [("direct", &elf), ("symlink", &sym_alias), ("hardlink", &hard_alias)] {
        let out = Command::new(CLI)
            .args(["inspect", "--elf"])
            .arg(&elf)
            .args(["--index-all", "--index-out"])
            .arg(target)
            .output()
            .expect("inspect --index-out");
        assert!(!out.status.success(), "{label}: --index-out must refuse overwriting input");
        assert_eq!(fs::read(&elf).expect("re-read elf"), orig_bytes, "{label}: input mutated");
    }

    // --profile-out aliasing input binary or --index-out
    let idx = dir.path().join("ok.index.gz");
    let out = Command::new(CLI)
        .args(["inspect", "--elf"])
        .arg(&elf)
        .args(["--index-all", "--index-out"])
        .arg(&idx)
        .arg("--profile-out")
        .arg(&hard_alias)
        .output()
        .expect("inspect --profile-out");
    assert!(!out.status.success(), "--profile-out must refuse overwriting input");
    assert!(!idx.exists(), "preflight must fail before writing --index-out");
    assert_eq!(fs::read(&elf).expect("re-read elf"), orig_bytes);

    let out = Command::new(CLI)
        .args(["inspect", "--elf"])
        .arg(&elf)
        .args(["--index-all", "--index-out"])
        .arg(&idx)
        .arg("--profile-out")
        .arg(&idx)
        .output()
        .expect("inspect same index/profile");
    assert!(!out.status.success(), "--profile-out == --index-out must fail");
    assert!(!idx.exists());

    // Build a legitimate index, then verify `scorecard --output` refuses direct/symlink/hardlink alias.
    check_ok(
        Command::new(CLI)
            .args(["inspect", "--elf"])
            .arg(&elf)
            .args(["--index-all", "--index-out"])
            .arg(&idx)
            .output()
            .expect("build index"),
    );
    let idx_bytes = fs::read(&idx).expect("read idx");
    let idx_sym = dir.path().join("idx_sym");
    let idx_hard = dir.path().join("idx_hard");
    symlink(&idx, &idx_sym).expect("idx symlink");
    fs::hard_link(&idx, &idx_hard).expect("idx hardlink");
    for alias in [&idx, &idx_sym, &idx_hard] {
        let out = Command::new(CLI)
            .args(["scorecard"])
            .arg(&idx)
            .arg("--output")
            .arg(alias)
            .output()
            .expect("scorecard alias");
        assert!(!out.status.success(), "scorecard must refuse overwriting input index");
        assert_eq!(fs::read(&idx).expect("re-read idx"), idx_bytes);
    }

    // verify --counterexample aliasing --spec must fail BEFORE running verification.
    let guest_ir = dir.path().join("guest.ir");
    let spec_ir = dir.path().join("spec.ir");
    let contract = dir.path().join("contract.json");
    fs::write(&guest_ir, "fn @g(%x: bv32) -> bv32 {\nentry:\n  %y: bv32 = add %x, 1:bv32\n  ret %y\n}\n").unwrap();
    fs::write(&spec_ir, "fn @s(%x: bv32) -> bv32 {\nentry:\n  ret %x\n}\n").unwrap();
    fs::write(
        &contract,
        r#"{
            "registers": [{"id": 0, "init": {"range": {"width": 32, "lo": 1, "hi": 15}}}],
            "binary_args": [{"register": 0}],
            "spec_args": [{"register": 0}],
            "outputs": [{"binary": {"return": 0}, "spec": {"return": 0}}],
            "binary_exit": "return",
            "binary_bus": "flat",
            "spec_bus": "flat"
        }"#,
    )
    .unwrap();
    let spec_bytes = fs::read(&spec_ir).unwrap();
    let spec_hard = dir.path().join("spec_hard.ir");
    fs::hard_link(&spec_ir, &spec_hard).unwrap();
    let out = Command::new(CLI)
        .args(["verify", "--guest-ir"])
        .arg(&guest_ir)
        .arg("--spec")
        .arg(&spec_ir)
        .arg("--contract")
        .arg(&contract)
        .arg("--counterexample")
        .arg(&spec_hard)
        .output()
        .expect("verify --counterexample alias");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "--counterexample must refuse overwriting input spec");
    assert!(
        stderr.contains("refusing to overwrite"),
        "verify must fail with aliasing refusal, got stderr={stderr}"
    );
    assert_eq!(fs::read(&spec_ir).unwrap(), spec_bytes);
}

#[test]
fn compare_axioms_private_stack_and_ram_bounded_matrix() {
    let dir = TempDir::new("cmp-stack");
    let elf = compile_c(
        dir.path(),
        "cmp",
        r#"
__attribute__((noinline)) int helper(int x) { return x ^ 0x55; }
__attribute__((noinline)) int caller(int x) { return helper(x) + 1; }
int main(void) { return caller(1); }
"#,
        &[],
    );
    let helper_pc = elf_symbol(&elf, "helper");
    let axioms = dir.path().join("axioms.json");
    fs::write(
        &axioms,
        format!(
            r#"{{
                "axioms": [{{
                    "kind": "pure",
                    "label": "helper_pure",
                    "domain": 1,
                    "id": 1,
                    "args": [64],
                    "results": [64]
                }}],
                "sites": [{{
                    "target": {{"addr": "0x{helper_pc:x}", "context": 0}},
                    "axiom": "helper_pure",
                    "arg_regs": [7],
                    "result_regs": [0]
                }}]
            }}"#
        ),
    )
    .unwrap();

    // Passing control with valid private stack sizes 16, 17 (rounds to 32), 32 aligned 32 mod 8,
    // and 65520 (65520B frame + 8B return slot = 65528 <= 65536 mapped-byte limit).
    for spec in ["rsp:16:16:8", "rsp:17:16:8", "rsp:32:32:8", "rsp:65520:16:8"] {
        let out = Command::new(CLI)
            .args(["compare", "--left-elf"])
            .arg(&elf)
            .args(["--left-symbol", "caller", "--right-elf"])
            .arg(&elf)
            .args(["--right-symbol", "caller", "--observe", "return", "--axioms"])
            .arg(&axioms)
            .args(["--private-stack", spec])
            .output()
            .expect("compare valid stack");
        assert!(
            out.status.success(),
            "passing control failed for --private-stack {spec}: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let bad_stacks = [
        ("rsp:0:16:8", "at least 16 bytes"),
        ("rsp:15:16:8", "at least 16 bytes"),
        ("rsp:65536:16:8", "exceeds mapped byte limit"),
        ("rsp:65537:16:8", "exceeds mapped byte limit"),
        ("rsp:18446744073709551615:16:8", "overflows"),
        ("rsp:18446744073709551608:16:8", "overflows"),
        ("rsp:32:64:8", "incompatible"),
        ("rsp:256:1152921504606846976:8", "incompatible"),
    ];
    for (spec, expected_hint) in bad_stacks {
        let out = Command::new(CLI)
            .args(["compare", "--left-elf"])
            .arg(&elf)
            .args(["--left-symbol", "caller", "--right-elf"])
            .arg(&elf)
            .args(["--right-symbol", "caller", "--observe", "return", "--axioms"])
            .arg(&axioms)
            .args(["--private-stack", spec])
            .output()
            .expect("compare --private-stack");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "expected failure for --private-stack {spec}, got stdout={} stderr={stderr}",
            String::from_utf8_lossy(&out.stdout),
        );
        assert!(!stderr.contains("panicked at"), "panic on {spec}: {stderr}");
        assert!(
            stderr.contains(expected_hint) || stderr.contains("private-stack") || stderr.contains("limit") || stderr.contains("align"),
            "unexpected error for {spec}: {stderr}"
        );
    }

    // Repeated --ram exceeding 64 KiB budget must fail before allocating with specific limit error.
    let out = Command::new(CLI)
        .args(["compare", "--left-elf"])
        .arg(&elf)
        .args(["--left-symbol", "caller", "--right-elf"])
        .arg(&elf)
        .args(["--right-symbol", "caller", "--observe", "return", "--axioms"])
        .arg(&axioms)
        .args(["--private-stack", "rsp:16:16:8"])
        .args(["--ram", "0x60000000:40000"])
        .args(["--ram", "0x60020000:40000"])
        .output()
        .expect("compare repeated --ram");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "aggregate --ram > 64 KiB must fail cleanly");
    assert!(
        stderr.contains("exceed limit"),
        "expected budget limit error for repeated --ram, got stderr={stderr}"
    );
}

#[test]
fn elf_two_pass_rejects_oversized_aggregate_zero_fill_before_allocation() {
    // Craft a tiny 176-byte ELF64 with two PT_LOAD segments, each requesting
    // 600 MiB of zero-fill (each < 1 GiB individually, aggregate 1.2 GiB > 1 GiB).
    let mut elf = vec![0u8; 64 + 2 * 56];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&0x400000u64.to_le_bytes()); // e_entry
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

    let seg_sz: u64 = 600 * 1024 * 1024;
    for (idx, vaddr) in [(0usize, 0x400000u64), (1usize, 0x4000_0000u64)] {
        let off = 64 + idx * 56;
        elf[off..off + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        elf[off + 4..off + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
        elf[off + 8..off + 16].copy_from_slice(&0u64.to_le_bytes()); // p_offset
        elf[off + 16..off + 24].copy_from_slice(&vaddr.to_le_bytes()); // p_vaddr
        elf[off + 24..off + 32].copy_from_slice(&vaddr.to_le_bytes()); // p_paddr
        elf[off + 32..off + 40].copy_from_slice(&4u64.to_le_bytes()); // p_filesz
        elf[off + 40..off + 48].copy_from_slice(&seg_sz.to_le_bytes()); // p_memsz
        elf[off + 48..off + 56].copy_from_slice(&0x1000u64.to_le_bytes()); // p_align
    }
    let err = match ir_image::admit(
        ImageSource::Elf(&elf),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    ) {
        Ok(_) => panic!("1.2 GiB aggregate zero-fill ELF must be rejected"),
        Err(e) => e.to_string(),
    };
    assert!(err.contains("aggregate") || err.contains("exceeds"), "unexpected err: {err}");
}

#[test]
fn linux_adapter_rejects_interior_bp_and_map_shared_writes() {
    let dir = TempDir::new("linux-bp-shared");
    let shared_file = dir.path().join("shared.bin");
    let initial_shared = vec![0x42u8; 4096];
    fs::write(&shared_file, &initial_shared).unwrap();

    let elf = compile_c(
        dir.path(),
        "bp_shared",
        r#"
#include <fcntl.h>
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>

__attribute__((noinline, naked)) int lone_mov(void) {
    __asm__ volatile(
        "mov $1, %eax\n"
        "ret\n"
    );
}

volatile uint8_t *shared_ptr = 0;

__attribute__((noinline)) void after_map(void) {
    __asm__ volatile("nop" ::: "memory");
}

int main(int argc, char **argv) {
    int fd = open(argv[1], O_RDWR);
    if (fd < 0) return 99;
    void *p = mmap(0, 4096, PROT_READ | PROT_WRITE, MAP_SHARED, fd, 0);
    if (p == MAP_FAILED) return 98;
    shared_ptr = (volatile uint8_t *)p;
    after_map();
    int v = lone_mov();
    munmap(p, 4096);
    close(fd);
    return v;
}
"#,
        &[],
    );

    let lone_pc = elf_symbol(&elf, "lone_mov");
    let after_pc = elf_symbol(&elf, "after_map");
    let shared_ptr_sym = elf_symbol(&elf, "shared_ptr");

    let (adapter, mut wire) = connect(&elf, &[shared_file.to_str().unwrap()]);
    let pid = guest_pid(&adapter);

    // 1. Interior byte `+1` of `b8 01 00 00 00` (`mov eax, 1`) MUST be rejected!
    let interior = ProbeSpec {
        trigger: Trigger::Exec(Coord { context: 0, addr: lone_pc + 1 }),
        mode: ProbeMode::Break,
        projections: vec![],
    };
    assert!(
        matches!(wire.install(interior), Err(RuntimeError::InvalidProbe)),
        "interior BP on lone mov eax, 1 (+1) must be rejected"
    );

    // 2. Valid boundary BP at `lone_mov`, then attempt overlapping interior BP at `+1` -> rejected.
    let valid_bp = wire
        .install(ProbeSpec {
            trigger: Trigger::Exec(Coord { context: 0, addr: lone_pc }),
            mode: ProbeMode::Break,
            projections: vec![],
        })
        .expect("boundary BP on lone_mov");
    assert!(matches!(
        wire.install(ProbeSpec {
            trigger: Trigger::Exec(Coord { context: 0, addr: lone_pc + 1 }),
            mode: ProbeMode::Break,
            projections: vec![],
        }),
        Err(RuntimeError::InvalidProbe)
    ));

    // 3. Stop at `after_map`, read `shared_ptr`, attempt write into MAP_SHARED -> refused!
    let stop_bp = wire
        .install(ProbeSpec {
            trigger: Trigger::Exec(Coord { context: 0, addr: after_pc }),
            mode: ProbeMode::Break,
            projections: vec![],
        })
        .expect("bp after_map");
    assert_eq!(
        wire.run(RunUntil::Trigger(stop_bp)).expect("hit after_map").reason,
        StopReason::ProbeHit(stop_bp)
    );
    let snap = wire
        .snapshot(&StateQuery {
            regs: vec![],
            mem_spans: vec![ir_protocol::MemSpanQuery::Absolute(
                ir_protocol::AddrSpan::new(shared_ptr_sym, 8).unwrap(),
            )],
        })
        .expect("read shared_ptr");
    let ptr_bytes = snap.mem.read_cow(shared_ptr_sym, 8).expect("shared_ptr bytes");
    let shared_va = u64::from_le_bytes(ptr_bytes.as_ref().try_into().unwrap());
    assert_ne!(shared_va, 0);

    let delta = StateDelta {
        mem: vec![(shared_va, vec![0x99, 0xaa, 0xbb, 0xcc])],
        ..StateDelta::default()
    };
    assert!(
        matches!(wire.apply(&delta), Err(RuntimeError::ReadOnlyMemory(_))),
        "MAP_SHARED write must be refused"
    );

    // Continue through `lone_mov` and verify exit code is 1 (never 204).
    wire.remove(valid_bp).expect("remove lone_mov bp");
    let done = wire.run(RunUntil::Exit).expect("run to exit");
    assert_eq!(done.reason, StopReason::Exited(1));
    drop(wire);
    reap_guest(adapter, pid);

    // Host shared file must be completely untouched.
    assert_eq!(fs::read(&shared_file).unwrap(), initial_shared);
}

#[test]
fn linux_adapter_signal_stop_preserves_delivery_and_handled_sigsegv_under_return() {
    let dir = TempDir::new("linux-sig");
    let elf = compile_c(
        dir.path(),
        "sig_ret",
        r#"
#include <signal.h>
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>

static volatile int got_usr1 = 0;
static volatile int got_segv = 0;
static uint8_t *guarded_page = 0;

static void on_usr1(int sig) {
    if (sig == SIGUSR1) got_usr1 = 1;
}
static void on_segv(int sig) {
    if (sig == SIGSEGV) {
        got_segv = 1;
        mprotect(guarded_page, 4096, PROT_READ | PROT_WRITE);
    }
}

__attribute__((noinline)) int work_with_signals(void) {
    raise(SIGUSR1);
    guarded_page[0] = 7; // triggers handled SIGSEGV -> handler unprotects -> retries store
    return got_usr1 * 10 + got_segv * 20 + guarded_page[0];
}

int main(void) {
    guarded_page = mmap(0, 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (guarded_page == MAP_FAILED) return 99;
    signal(SIGUSR1, on_usr1);
    signal(SIGSEGV, on_segv);
    int r = work_with_signals();
    return r == 37 ? 0 : r;
}
"#,
        &[],
    );

    let work_pc = elf_symbol(&elf, "work_with_signals");
    let (adapter, mut wire) = connect(&elf, &[]);
    let pid = guest_pid(&adapter);

    let entry_bp = wire
        .install(ProbeSpec {
            trigger: Trigger::Exec(Coord { context: 0, addr: work_pc }),
            mode: ProbeMode::Break,
            projections: vec![],
        })
        .expect("bp work");
    assert_eq!(
        wire.run(RunUntil::Trigger(entry_bp)).expect("reach work").reason,
        StopReason::ProbeHit(entry_bp)
    );
    wire.remove(entry_bp).expect("remove bp");

    // 1. First stop under Return(Abi): Linux SIGUSR1 (10) -> wire GDB SignalStop(30), NOT ExternalBoundary::Interrupt!
    let stop1 = wire.run(RunUntil::Return(ReturnGoal::Abi)).expect("stop on SIGUSR1");
    assert_eq!(stop1.reason, StopReason::SignalStop(30));

    // 2. Resuming delivers SIGUSR1 once, runs handler, then hits handled SIGSEGV (11) -> SignalStop(11), NOT terminal Fault!
    let stop2 = wire.run(RunUntil::Return(ReturnGoal::Abi)).expect("stop on handled SIGSEGV");
    assert_eq!(stop2.reason, StopReason::SignalStop(11));

    // 3. Resuming delivers SIGSEGV once, handler mprotects page, store retries, function returns 37!
    let stop3 = wire.run(RunUntil::Return(ReturnGoal::Abi)).expect("complete return after handled SIGSEGV");
    assert!(matches!(stop3.reason, StopReason::Returned(_)), "expected Returned, got {:?}", stop3.reason);

    let snap = wire
        .snapshot(&StateQuery {
            regs: vec![RegId(0)], // RAX
            mem_spans: vec![],
        })
        .expect("read rax");
    assert_eq!(snap.regs[&RegId(0)].low_u64(), 37);

    let done = wire.run(RunUntil::Exit).expect("exit");
    assert_eq!(done.reason, StopReason::Exited(0));
    drop(wire);
    reap_guest(adapter, pid);
}

#[test]
fn linux_adapter_dlclose_replacement_at_same_va_invalidates_stale_dso_attribution() {
    let dir = TempDir::new("linux-dso-swap");
    let so_a = dir.path().join("liba.so");
    let src_a = dir.path().join("a.c");
    fs::write(&src_a, "int fn_entry(void) { return 11; }\n").unwrap();
    check_ok(
        Command::new("gcc")
            .args(["-shared", "-fPIC", "-O1"])
            .arg(&src_a)
            .arg("-o")
            .arg(&so_a)
            .output()
            .expect("build liba.so"),
    );

    // Raw executable file (different inode) filled with NOP sled + `mov eax, 22; ret`
    // mapped at `fn_entry`'s exact page after `dlclose(liba.so)`.
    let stub_file = dir.path().join("replacement_code.bin");
    let mut stub_bytes = vec![0x90u8; 4096];
    let code = [0xb8u8, 0x16, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 22; ret
    stub_bytes[4096 - code.len()..].copy_from_slice(&code);
    fs::write(&stub_file, &stub_bytes).unwrap();

    let elf = compile_c(
        dir.path(),
        "dso_swap",
        r#"
#include <dlfcn.h>
#include <fcntl.h>
#include <stdint.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int (*fn_t)(void);

__attribute__((noinline)) int call_indirect(fn_t f) {
    int r;
    __asm__ volatile(
        ".globl indirect_call_site\n"
        "indirect_call_site:\n"
        "call *%1\n"
        : "=a"(r)
        : "r"(f)
        : "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "memory"
    );
    return r;
}

int main(int argc, char **argv) {
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) return 10;
    fn_t f = (fn_t)dlsym(h, "fn_entry");
    if (!f) return 11;
    uintptr_t page = ((uintptr_t)f) & ~(uintptr_t)4095;
    int r1 = call_indirect(f);
    dlclose(h);
    int fd = open(argv[2], O_RDONLY);
    if (fd < 0) return 12;
    void *m = mmap((void *)page, 4096, PROT_READ | PROT_EXEC, MAP_PRIVATE | MAP_FIXED, fd, 0);
    close(fd);
    if (m != (void *)page) return 13;
    int r2 = call_indirect(f);
    return (r1 == 11 && r2 == 22) ? 0 : 14;
}
"#,
        &["-ldl"],
    );

    let site_pc = elf_symbol(&elf, "indirect_call_site");
    let (adapter, mut wire) = connect(&elf, &[so_a.to_str().unwrap(), stub_file.to_str().unwrap()]);
    let pid = guest_pid(&adapter);

    let probe_id = wire
        .install(ProbeSpec::transfer(
            Coord { context: 0, addr: site_pc },
            TransferKind::IndirectCall,
        ))
        .expect("install indirect call probe");
    let _ = probe_id;

    let done = wire.run(RunUntil::Exit).expect("run dso swap to exit");
    assert_eq!(done.reason, StopReason::Exited(0));
    let events = wire.drain_events().expect("drain events");
    let transfers: Vec<_> = events
        .iter()
        .filter(|e| matches!(e.payload, ir_protocol::EventPayload::Transfer { .. }))
        .collect();
    assert_eq!(transfers.len(), 2, "expected 2 indirect call transfers, got {transfers:?}");
    // Because the second call hit the same VA after `dlclose` + replacement inode,
    // attribution must be downgraded to Unverified (never falsely trusted as liba.so!).
    let att = wire.attestation();
    assert!(
        !att.evidence_level.allows_attribution(),
        "expected attribution invalidated after same-VA replacement, got {att:?}"
    );
    assert_eq!(att.evidence_level, EvidenceLevel::Unverified);

    drop(wire);
    reap_guest(adapter, pid);
}
