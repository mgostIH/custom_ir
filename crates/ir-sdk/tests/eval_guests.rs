//! Guest evaluation against immutable, placed, indexed and captured inputs.
use std::{
    fs,
    io::BufReader,
    path::{Path, PathBuf},
};

use serde_json::{Value, json};
#[path = "eval_support/elf.rs"]
#[allow(dead_code, reason = "shared executable fixture variants")]
mod fixture;

use ir_core::ast::Bits;
use ir_sdk::{
    Elf64, Program,
    eval::{self, BatchOptions, Eligibility, EvaluationRecord, Guest, GuestEvalSpec, Selector},
};
use std::collections::BTreeMap;
#[derive(Copy, Clone, Debug)]
enum Input<'a> {
    Entry(&'a str),
    Index(&'a str),
    Batch(&'a str),
    Reg(&'a str),
    Buf(&'a str),
    Initial,
    Inspect(&'a str),
    Memory(&'a str),
    Steps(&'a str),
    Stop(&'a str),
    Concretize(&'a str),
    Body(&'a str),
    Reply(&'a str),
    Force,
    MaxSites(&'a str),
    MaxTotal(&'a str),
    Trace(&'a str),
    Snapshot(&'a str),
    Base(&'a str),
}
use Input::*;
fn build_index(path: &str, out: &str) {
    let p = Program::<Elf64>::open_elf(path).expect("program");
    let index = ir_sdk::index::IndexBuildRequest::new(&p)
        .build()
        .expect("index")
        .artifact;
    index
        .write(fs::File::create(out).expect("output"))
        .expect("archive");
}
struct Fixture {
    dir: PathBuf,
    elf: PathBuf,
    index: PathBuf,
}

impl Fixture {
    fn new(index: bool) -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..)
            .map(|n| parent.join(format!("custom-ir-eval-{}-{n}", std::process::id())))
            .find(|path| match fs::create_dir(path) {
                Ok(()) => true,
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(err) => panic!("temporary directory: {err}"),
            })
            .expect("temporary directory");
        let fixture = Self {
            elf: dir.join("fixture.elf"),
            index: dir.join("fixture.index"),
            dir,
        };
        fs::write(&fixture.elf, fixture::image()).expect("write ELF fixture");
        if index {
            build_index(text(&fixture.elf), text(&fixture.index));
        }
        fixture
    }

    fn eval(&self, inputs: &[Input<'_>]) -> Result<Value, String> {
        let bytes = fs::read(&self.elf).expect("ELF");
        let base = inputs
            .iter()
            .find_map(|s| {
                if let Base(v) = s {
                    ir_sdk::inspect::parse_address(v)
                } else {
                    None
                }
            })
            .unwrap_or(0);
        let program = if bytes[16] == 3 {
            Program::<Elf64>::from_elf_bytes_at(bytes, ir_image::PlacementRequest::at(base))
        } else {
            Program::<Elf64>::from_elf_bytes(bytes)
        }
        .map_err(|e| e.to_string())?;
        case(program.image(), inputs).map(EvaluationRecord::into_record)
    }
    fn checked(&self, inputs: &[Input<'_>]) -> Value {
        self.eval(inputs)
            .unwrap_or_else(|e| panic!("{inputs:?}: {e}"))
    }
    fn rewrite_index(&self, edit: impl FnOnce(&mut ir_index::Index)) {
        let mut index = ir_index::Index::read(BufReader::new(
            fs::File::open(&self.index).expect("fixture index"),
        ))
        .expect("read fixture index");
        edit(&mut index);
        index
            .write(fs::File::create(&self.index).expect("rewrite fixture index"))
            .expect("write fixture index");
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn text(path: &Path) -> &str {
    path.to_str().expect("UTF-8 path")
}

fn case(image: &ir_image::AdmittedImage, inputs: &[Input<'_>]) -> Result<EvaluationRecord, String> {
    let elf = eval::cartridge_elf(image)?;
    let guest = Guest::new(image, elf.as_ref())?;
    let mut spec = GuestEvalSpec::default();
    let mut batch_options = BatchOptions::default();
    let mut entry = None;
    let mut index = None;
    let mut batch = false;
    let mut eligibility = Eligibility::RequireEligible;
    let mut ir = None;
    let mut replies = vec![];
    let mut trace_path = None;
    let mut snapshot = "live";
    let mut stop = None;
    for &input in inputs {
        match input {
            Entry(e) => entry = Some(e),
            Index(path) => {
                index = Some(ir_sdk::index::open_index(Path::new(path)).map_err(|e| e.to_string())?)
            }
            Batch(e) => {
                entry = Some(e);
                batch = true;
            }
            Force => eligibility = Eligibility::OverrideIndexedEffects,
            Reg(s) => {
                let (name, value) = s.split_once('=').expect("reg=value");
                let reg = guest.register(name)?;
                spec.registers
                    .insert(reg.id, Bits::parse(reg.width, value)?);
            }
            Buf(s) => {
                let (name, value) = s.split_once('=').expect("buffer");
                let reg = guest.register(name)?;
                spec.buffers.push(eval::EvalBufferSpec {
                    reg: reg.id,
                    name: name.into(),
                    size: value.parse().expect("size"),
                    initial_bytes: vec![],
                    uninitialized: false,
                });
            }
            Memory(s) => {
                let (a, hex) = s.split_once('=').expect("region");
                let (pairs, remainder) = hex.as_bytes().as_chunks::<2>();
                assert!(remainder.is_empty());
                let bytes = pairs
                    .iter()
                    .map(|p| {
                        u8::from_str_radix(std::str::from_utf8(p).expect("hex"), 16).expect("byte")
                    })
                    .collect();
                spec.memory
                    .push((ir_sdk::inspect::parse_address(a).expect("address"), bytes));
            }
            Inspect(s) => {
                let (name, n) = s.split_once(':').expect("preview");
                spec.inspect_mem
                    .push((guest.register(name)?.id, n.parse().expect("size")));
            }
            Initial => spec.include_initial_data = true,
            Steps(n) => {
                spec.max_steps = n.parse().expect("fuel");
                batch_options.max_steps = spec.max_steps;
            }
            MaxSites(n) => batch_options.max_sites = n.parse().expect("site budget"),
            MaxTotal(n) => batch_options.max_total_steps = n.parse().expect("batch fuel"),
            Stop(pc) => stop = Some(ir_index::overlay::PcSelector::parse(pc).expect("stop PC")),
            Concretize(r) => spec.smt_concretize = Some(guest.register(r)?.id),
            Body(s) => ir = Some(fs::read_to_string(s).expect("IR")),
            Reply(s) => replies.push(s),
            Trace(path) => trace_path = Some(path),
            Snapshot(id) => snapshot = id,
            Base(_) => (),
        }
    }
    if let Some(e) = entry {
        spec.entry = guest
            .select_with_names(Selector::Name(e), index.as_mut(), None, None)?
            .address();
    }
    spec.stop_at = stop
        .map(|pc| guest.stop_address(spec.entry, pc))
        .transpose()?;
    if batch {
        return eval::evaluate_indexed(
            image,
            index.as_mut().expect("workspace"),
            spec.entry,
            eligibility,
            &batch_options,
        )
        .map(|r| r.evidence);
    }
    let result = if let Some(source) = ir {
        let widths = eval::image_ir_input_widths(&source).map_err(|e| e.to_string())?;
        let mut values = BTreeMap::new();
        for input in replies {
            let (id, v) = input.split_once('=').expect("binding");
            let id = id.parse::<u32>().expect("source");
            values.insert(
                id,
                Bits::parse(*widths.get(&id).ok_or("unknown input")?, v)?,
            );
        }
        eval::eval_image_ir(image, spec, &source, values)
    } else if let Some(path) = trace_path {
        let trace = ir_workbench::workspace::Identity::image(image).trace(Path::new(path), None)?;
        eval::evaluate_trace(image, &trace, snapshot, spec)
    } else if let Some(session) = index.as_mut() {
        eval::evaluate_indexed_entry(image, session, spec)
    } else {
        eval::execute_eval(image, spec, None)
    }
    .map_err(|e| e.to_string())?;
    EvaluationRecord::guest(image, &result)
}
#[test]
fn unbound_load_retains_the_pre_fault_register_snapshot() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // mov eax,42; mov eax,[rdi]; ret
    bytes[0x1370..0x1378].copy_from_slice(&[0xb8, 42, 0, 0, 0, 0x8b, 7, 0xc3]);
    fs::write(&fixture.elf, bytes).expect("load fixture");
    let args = [Entry("0x401370"), Reg("rdi=0x900000")];
    let native = fixture.checked(&args);
    assert_eq!(native["verdict"]["kind"], "UnmappedRead");
    assert_eq!(native["final_regs"]["rax"], "0x2a");
}

#[test]
fn cached_undefined_flags_trap_at_the_read_even_when_dead() {
    let fixture = Fixture::new(false);
    for (code, pc, reg) in [
        // mul ecx; setp al; mov eax,7; ret
        (
            &[0xf7, 0xe1, 0x0f, 0x9a, 0xc0, 0xb8, 7, 0, 0, 0, 0xc3][..],
            0x401372,
            "rcx=3",
        ),
        // imul eax,edi; mov ebx,42; sete al; ret
        (
            &[0x0f, 0xaf, 0xc7, 0xbb, 42, 0, 0, 0, 0x0f, 0x94, 0xc0, 0xc3][..],
            0x401378,
            "rdi=3",
        ),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1370..0x1370 + code.len()].copy_from_slice(code);
        fs::write(&fixture.elf, bytes).expect("status fixture");
        let args = [Entry("0x401370"), Reg("rax=2"), Reg(reg)];
        let native = fixture.checked(&args);
        assert_eq!(native["verdict"]["kind"], "Trapped");
        assert_eq!(native["verdict"]["pc"], json!([0, pc]));
        if pc == 0x401378 {
            assert_eq!(native["final_regs"]["rbx"], "0x2a");
        }
    }
}

#[test]
fn uncached_register_fault_observes_prior_commits_at_the_read_pc() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // mov r10d,42; mov eax,edi; ret
    bytes[0x1370..0x1379].copy_from_slice(&[0x41, 0xba, 42, 0, 0, 0, 0x89, 0xf8, 0xc3]);
    fs::write(&fixture.elf, bytes).expect("register fault fixture");
    let native = fixture.checked(&[Entry("0x401370")]);
    assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
    assert_eq!(native["verdict"]["pc"], json!([0, 0x401376]));
    assert_eq!(native["final_regs"]["r10"], "0x2a");
}

#[test]
fn zeroing_idioms_have_no_register_input_but_prior_reads_still_fault() {
    let fixture = Fixture::new(false);
    for (prefix, verdict) in [(&[][..], "Returned"), (&[0x89, 0xf8][..], "UnmodeledEvent")] {
        // [mov eax,edi;] pxor xmm0,xmm0; xor edi,edi; mov eax,edi; ret
        let code = [
            prefix,
            &[0x66, 0x0f, 0xef, 0xc0, 0x31, 0xff, 0x89, 0xf8, 0xc3],
        ]
        .concat();
        let mut bytes = fixture::image();
        bytes[0x1370..0x1370 + code.len()].copy_from_slice(&code);
        fs::write(&fixture.elf, bytes).expect("zeroing fixture");
        let native = fixture.checked(&[Entry("0x401370")]);
        assert_eq!(native["verdict"]["kind"], verdict);
    }
}

#[test]
fn precise_joins_do_not_speculate_unbound_registers() {
    let fixture = Fixture::new(false);
    for (code, reg) in [
        // test edi,edi; jz join; mov edx,7; join: mov eax,edx; ret
        (
            &[0x85, 0xff, 0x74, 5, 0xba, 7, 0, 0, 0, 0x89, 0xd0, 0xc3][..],
            "rdi=1",
        ),
        // test rdi,rdi; jz early; cmp edi,1; je join; mov edx,7;
        // join: mov eax,edx; ret; early: mov eax,7; ret
        (
            &[
                0x48, 0x85, 0xff, 0x74, 13, 0x83, 0xff, 1, 0x74, 5, 0xba, 7, 0, 0, 0, 0x89, 0xd0,
                0xc3, 0xb8, 7, 0, 0, 0, 0xc3,
            ][..],
            "rdi=0",
        ),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1390..0x1390 + code.len()].copy_from_slice(code);
        fs::write(&fixture.elf, bytes).expect("join fixture");
        let args = [Entry("0x401390"), Reg(reg)];
        let native = fixture.checked(&args);
        assert_eq!(native["verdict"]["kind"], "Returned", "{native}");
        assert_eq!(native["final_regs"]["rax"], "0x7");
    }
}

#[test]
fn leaf_cannot_fold_an_opaque_spill_into_a_register_copy() {
    let fixture = Fixture::new(false);
    for (prefix, leaf) in [
        // push rbx; mov ecx,0; mov esi,0. Reload into rcx; lea rax,[rcx+rsi].
        (
            &[0x53, 0xb9, 0, 0, 0, 0, 0xbe, 0, 0, 0, 0][..],
            [0x48, 0x8b, 0x4c, 0x24, 8, 0x48, 0x8d, 4, 0x31, 0xc3],
        ),
        // mov r10d,0; mov ecx,0; push rbx. Reload into r10; lea rax,[r10+rcx].
        (
            &[0x41, 0xba, 0, 0, 0, 0, 0xb9, 0, 0, 0, 0, 0x53][..],
            [0x4c, 0x8b, 0x54, 0x24, 8, 0x49, 0x8d, 4, 0x0a, 0xc3],
        ),
    ] {
        let mut bytes = fixture::image();
        let call = 0x1390 + prefix.len();
        bytes[0x1390..call].copy_from_slice(prefix);
        bytes[call] = 0xe8;
        bytes[call + 1..call + 5].copy_from_slice(&(0x1150 - (call + 5) as i32).to_le_bytes());
        bytes[call + 5..call + 12].copy_from_slice(&[0x5b, 0xb8, 7, 0, 0, 0, 0xc3]);
        bytes[0x1150..0x115a].copy_from_slice(&leaf);
        fs::write(&fixture.elf, bytes).expect("opaque spill fixture");
        let native = fixture.checked(&[Entry("0x401390")]);
        assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
        assert_eq!(native["verdict"]["pc"], json!([0, 0x401155]));
    }
}

#[test]
fn leaf_copy_to_scratch_register_keeps_callers_opaque_use_fault() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // call 401180; xor r10,rbx; ret. The leaf copies RBX to R10.
    bytes[0x1370..0x1379].copy_from_slice(&[0xe8, 0x0b, 0xfe, 0xff, 0xff, 0x49, 0x31, 0xda, 0xc3]);
    bytes[0x1180..0x1184].copy_from_slice(&[0x49, 0x89, 0xda, 0xc3]);
    fs::write(&fixture.elf, bytes).expect("scratch copy fixture");
    let native = fixture.checked(&[Entry("0x401370")]);
    assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
    assert_eq!(native["verdict"]["pc"], json!([0, 0x401375]));
}

#[test]
fn leaf_identity_cleanup_cannot_elide_an_opaque_use() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // mov ecx,0; call 401150; mov eax,7; ret
    bytes[0x1370..0x1380].copy_from_slice(&[
        0xb9, 0, 0, 0, 0, 0xe8, 0xd6, 0xfd, 0xff, 0xff, 0xb8, 7, 0, 0, 0, 0xc3,
    ]);
    // lea rax,[rbx+rcx]; ret
    bytes[0x1150..0x1155].copy_from_slice(&[0x48, 0x8d, 0x04, 0x0b, 0xc3]);
    fs::write(&fixture.elf, bytes).expect("opaque arithmetic fixture");
    let native = fixture.checked(&[Entry("0x401370")]);
    assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
    assert_eq!(native["verdict"]["pc"], json!([0, 0x401150]));
}

#[test]
fn leaf_return_observes_opaque_results_before_caller_overwrites_them() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    for (caller, leaf, pc) in [
        // call 401180; mov eax,7; ret. The leaf copies RBX to RAX.
        (
            &[0xe8, 0x0b, 0xfe, 0xff, 0xff, 0xb8, 7, 0, 0, 0, 0xc3][..],
            &[0x48, 0x89, 0xd8, 0xc3][..],
            0x401183,
        ),
        // The same opaque result is already in RAX at the call.
        (
            &[
                0x48, 0x89, 0xd8, 0xe8, 8, 0xfe, 0xff, 0xff, 0xb8, 7, 0, 0, 0, 0xc3,
            ][..],
            &[0xc3][..],
            0x401180,
        ),
    ] {
        bytes[0x1180..0x1180 + leaf.len()].copy_from_slice(leaf);
        bytes[0x1370..0x1370 + caller.len()].copy_from_slice(caller);
        fs::write(&fixture.elf, &bytes).expect("opaque result fixture");
        let native = fixture.checked(&[Entry("0x401370")]);
        assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
        assert_eq!(native["verdict"]["pc"], json!([0, pc]));
    }
}

#[test]
fn diagnostic_sites_are_typed_and_cannot_authorize_calls() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("fp.ir");
    let args = [Entry("0x401370"), Body(text(&path))];
    let fp = "// see the mem-site bb0 in the notes
// Specialization: example-site bb0
// fp-site bb0:0 0x401372/ctx0
fn @root() -> () {
    entry:
        %x:bv32, %f:bv5 = fsqrt[f32, ieee] 0:bv32, 7:bv3
        ret
}";
    fs::write(&path, fp).expect("fp IR");
    let replay = fixture.checked(&args);
    assert_eq!(replay["verdict"]["pc"], json!([0, 0x401372]), "{replay}");
    for bad in [
        fp.replace("fp-site", "input-site"),
        fp.replace("/ctx0", "/ctx1"),
        "// input-site bb0 0x401372/ctx0
fn @root() -> () { entry: call 0:bv32, 0x401140:bv64, next
    next: ret }"
            .to_owned(),
    ] {
        fs::write(&path, bad).expect("invalid site");
        assert!(fixture.eval(&args).is_err());
    }
}

#[test]
fn unverified_bytes_in_a_leaf_stop_execution() {
    let fixture = Fixture::new(false);
    for offset in [0, 1] {
        let mut bytes = fixture::relro_with_external_function();
        bytes[16] = 2; // ET_EXEC
        bytes[0x2300..0x2308].copy_from_slice(&(0x401180u64 + offset).to_le_bytes());
        bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // IRELATIVE inside mov rax,rdi
        bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0x0b, 0xfe, 0xff, 0xff, 0xc3]);
        fs::write(&fixture.elf, bytes).expect("relocated leaf");
        let native = fixture.checked(&[Entry("0x401370")]);
        assert_eq!(native["verdict"]["pc"], json!([0, 0x401180]));
    }
}

#[test]
fn joined_status_keeps_path_specific_validity_across_inline_blocks() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("join.ir");
    fs::write(
        &path,
        "fn @join() -> () {
      entry:
        %x:bv64 = read_reg[7, bv64]
        %choose:bv1 = eq %x, 0:bv64
        %flags:bv16 = read_input[0, bv16]
        %unknown_flag:bv1 = extract[6, bv1] %flags
        br_if %choose, forward(%unknown_flag), join(1:bv1)
      forward(%v:bv1):
        jump join(%v)
      join(%zf:bv1):
        write_reg[20, bv1] %zf
        %r:bv1 = read_reg[20, bv1]
        %result:bv64 = zext[bv64] %r
        write_reg[0, bv64] %result
        %sp:bv64 = read_reg[4, bv64]
        %target:bv64 = read_mem[bv64, le, align=1] %sp
        %next:bv64 = add %sp, 8:bv64
        write_reg[4, bv64] %next
        indirect_jump 0:bv32, %target
    }",
    )
    .expect("inline status join");
    let replay =
        |reg| fixture.checked(&[Entry("0x401370"), Body(text(&path)), Reg(reg), Reply("0=0")]);
    let defined = replay("rdi=1");
    assert_eq!(defined["verdict"]["kind"], "Returned", "{defined}");
    assert_eq!(defined["final_regs"]["rax"], "0x1");
    let undefined = replay("rdi=0");
    assert_eq!(undefined["verdict"]["kind"], "Trapped", "{undefined}");
    assert!(undefined["final_regs"]["zf"].is_null());

    // Stop immediately before/after atomic publication. There is no
    // intermediate step at which the undefined carrier can be observed.
    for (fuel, zf) in [("9", json!("0x1")), ("10", Value::Null)] {
        let stopped = fixture.checked(&[
            Entry("0x401370"),
            Body(text(&path)),
            Reg("rdi=0"),
            Reg("zf=1"),
            Reply("0=0"),
            Steps(fuel),
        ]);
        assert_eq!(stopped["verdict"]["kind"], "StepLimit", "{stopped}");
        assert_eq!(stopped["final_regs"]["zf"], zf, "{stopped}");
    }
}

#[test]
fn unsupported_status_expression_cannot_disable_validity_checks() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("unsupported.ir");
    fs::write(
        &path,
        "fn @status() -> () {
        entry:
          %flags:bv16 = read_input[0, bv16]
          %unknown_flag:bv1 = extract[6, bv1] %flags
          %extra:bv1 = xor %unknown_flag, 1:bv1
          write_reg[20, bv1] %unknown_flag
          %zf:bv1 = read_reg[20, bv1]
          ret
    }",
    )
    .expect("inline status expression");
    let report = fixture.checked(&[Entry("0x401370"), Body(text(&path)), Reply("0=0")]);
    assert_eq!(report["verdict"]["kind"], "Trapped", "{report}");
    assert_eq!(report["verdict"]["reason"], "Unimplemented", "{report}");
}

#[test]
fn zero_count_shift_executes_without_hitting_untaken_undefined_flag_select() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // mov eax, 7; shl eax, cl; ret
    bytes[0x1370..0x1378].copy_from_slice(&[0xb8, 0x07, 0x00, 0x00, 0x00, 0xd3, 0xe0, 0xc3]);
    fs::write(&fixture.elf, bytes).expect("write shift fixture");
    let report = fixture.checked(&[Entry("0x401370"), Reg("rcx=0")]);
    assert_eq!(report["verdict"]["kind"], "Returned", "{report}");
    assert_eq!(report["final_regs"]["rax"], "0x7", "{report}");
}

#[test]
fn shift_count_one_keeps_defined_overflow_flag_and_count_two_traps_on_read() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // Native leaf at 0x401280: mov eax, 0x40000000; shl eax, cl; seto al; movzx eax, al; ret
    bytes[0x1280..0x128e].copy_from_slice(&[
        0xb8, 0x00, 0x00, 0x00, 0x40, // mov eax, 0x40000000
        0xd3, 0xe0, // shl eax, cl
        0x0f, 0x90, 0xc0, // seto al
        0x0f, 0xb6, 0xc0, // movzx eax, al
        0xc3, // ret
    ]);
    // Root at 0x401370: call 0x401280; ret
    bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0x0b, 0xff, 0xff, 0xff, 0xc3]);
    fs::write(&fixture.elf, bytes).expect("write shift-of fixture");
    let one = fixture.checked(&[Entry("0x401280"), Reg("rcx=1")]);
    assert_eq!(one["verdict"]["kind"], "Returned", "{one}");
    assert_eq!(one["final_regs"]["rax"], "0x1", "{one}");

    let two = fixture.checked(&[Entry("0x401280"), Reg("rcx=2")]);
    assert_eq!(two["verdict"]["kind"], "Trapped", "{two}");
    assert_eq!(two["verdict"]["reason"], "Unimplemented", "{two}");
}
#[test]
fn undefined_flag_round_trip_through_gpr_traps_even_with_input_binding() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("gpr_roundtrip.ir");
    fs::write(
        &path,
        "fn @roundtrip() -> () {
      entry:
        %flags:bv16 = read_input[0, bv16]
        %b:bv1 = extract[6, bv1] %flags
        %w:bv64 = zext[bv64] %b
        write_reg[0, bv64] %w
        %r:bv64 = read_reg[0, bv64]
        %bit:bv1 = trunc[bv1] %r
        write_reg[20, bv1] %bit
        %zf:bv1 = read_reg[20, bv1]
        %out:bv64 = zext[bv64] %zf
        write_reg[0, bv64] %out
        ret
    }",
    )
    .expect("gpr roundtrip IR");
    let report = fixture.checked(&[Entry("0x401370"), Body(text(&path)), Reply("0=0x40")]);
    assert_eq!(report["verdict"]["kind"], "Trapped", "{report}");
    assert_eq!(report["verdict"]["reason"], "Unimplemented", "{report}");
}

#[test]
fn joined_arithmetic_flag_preserves_defined_arm_and_traps_undefined_arm() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("join_xor.ir");
    fs::write(
        &path,
        "fn @join_xor() -> () {
      entry:
        %x:bv64 = read_reg[7, bv64]
        %choose:bv1 = eq %x, 0:bv64
        br_if %choose, undef, defined
      undef:
        %flags:bv16 = read_input[0, bv16]
        %u:bv1 = extract[6, bv1] %flags
        jump join(%u)
      defined:
        jump join(1:bv1)
      join(%p:bv1):
        %flipped:bv1 = xor %p, 1:bv1
        write_reg[20, bv1] %flipped
        %zf:bv1 = read_reg[20, bv1]
        %out:bv64 = zext[bv64] %zf
        write_reg[0, bv64] %out
        %sp:bv64 = read_reg[4, bv64]
        %target:bv64 = read_mem[bv64, le, align=1] %sp
        %next:bv64 = add %sp, 8:bv64
        write_reg[4, bv64] %next
        indirect_jump 0:bv32, %target
    }",
    )
    .expect("join_xor IR");
    let defined = fixture.checked(&[Entry("0x401370"), Body(text(&path)), Reg("rdi=1")]);
    assert_eq!(defined["verdict"]["kind"], "Returned", "{defined}");
    assert_eq!(defined["final_regs"]["rax"], "0x0", "{defined}");
    let undef = fixture.checked(&[
        Entry("0x401370"),
        Body(text(&path)),
        Reg("rdi=0"),
        Reply("0=0"),
    ]);
    assert_eq!(undef["verdict"]["kind"], "Trapped", "{undef}");
    assert_eq!(undef["verdict"]["reason"], "Unimplemented", "{undef}");
}

#[test]
fn dead_total_division_on_undefined_flags_does_not_trap() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("dead_udiv.ir");
    fs::write(
        &path,
        "fn @dead_udiv() -> () {
      entry:
        %flags:bv16 = read_input[0, bv16]
        %q:bv16 = udiv %flags, 0:bv16
        %v:bv16 = select 1:bv1, 7:bv16, %q
        %out:bv64 = zext[bv64] %v
        write_reg[0, bv64] %out
        %sp:bv64 = read_reg[4, bv64]
        %target:bv64 = read_mem[bv64, le, align=1] %sp
        %next:bv64 = add %sp, 8:bv64
        write_reg[4, bv64] %next
        indirect_jump 0:bv32, %target
    }",
    )
    .expect("dead udiv IR");
    let report = fixture.checked(&[Entry("0x401370"), Body(text(&path))]);
    assert_eq!(report["verdict"]["kind"], "Returned", "{report}");
    assert_eq!(report["final_regs"]["rax"], "0x7", "{report}");
}

#[test]
fn inline_and_native_frames_share_status_validity_in_both_directions() {
    for (redefine, intervening_write) in [(true, false), (false, false), (false, true)] {
        let fixture = Fixture::new(false);
        let mut bytes = fixture::image();
        // The first native leaf invalidates ZF. Either redefine it in
        // the root and read it in another leaf, or read it immediately.
        bytes[0x1280..0x1284].copy_from_slice(&[0x0f, 0xaf, 0xc7, 0xc3]); // imul eax,edi; ret
        let read = [0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0xc3]; // sete al; movzx eax,al; ret
        bytes[0x1150..0x1157].copy_from_slice(&read);
        bytes[0x1370..0x1377].copy_from_slice(&[0x39, 0xff, 0xe8, 0x09, 0xff, 0xff, 0xff]); // cmp edi,edi; call 401280
        if redefine {
            bytes[0x1377..0x137f]
                .copy_from_slice(&[0x39, 0xff, 0xe8, 0xd2, 0xfd, 0xff, 0xff, 0xc3]); // cmp edi,edi; call 401150; ret
        } else if intervening_write {
            bytes[0x1377..0x137c].copy_from_slice(&[0xbb, 42, 0, 0, 0]); // mov ebx,42
            bytes[0x137c..0x1383].copy_from_slice(&read);
        } else {
            bytes[0x1377..0x137e].copy_from_slice(&read);
        }
        fs::write(&fixture.elf, bytes).expect("status fixture");
        let args = [Entry("0x401370"), Reg("rax=3"), Reg("rdi=2")];
        let native = fixture.checked(&args);
        if redefine {
            assert_eq!(native["verdict"]["kind"], "Returned");
            assert_eq!(native["final_regs"]["rax"], "0x1");
        } else {
            assert_eq!(native["verdict"]["kind"], "Trapped");
            let pc = if intervening_write {
                0x40137c
            } else {
                0x401377
            };
            assert_eq!(native["verdict"]["pc"], json!([0, pc]));
        }
    }
}

#[test]
fn inline_resume_uses_only_this_calls_decoded_fallthrough() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    for at in [0x1370usize, 0x1375, 0x137a] {
        bytes[at] = 0xe8;
        bytes[at + 1..at + 5].copy_from_slice(&(0x1140 - (at + 5) as i32).to_le_bytes());
    }
    fs::write(&fixture.elf, bytes).expect("call fixture");
    let path = fixture.dir.join("calls.ir");
    let args = [Entry("0x401370"), Body(text(&path))];
    // The spilled pointer matches B's annotation, but not the decoded
    // fallthrough of the call at A. The mismatch must stop before B.
    let ir = "// call-site bb1 0x401375/ctx0
fn @root() -> () {
  bb0:
    write_mem[bv64, le, align=1] 0x7fff0000fff0:bv64, 0x401375:bv64
    write_reg[4, bv64] 0x7fff0000fff0:bv64
    call 0:bv32, 0x401140:bv64, bb1
  bb1:
    call 0:bv32, 0x401140:bv64, bb2
  bb2:
    indirect_jump 0:bv32, 0:bv64
}";
    fs::write(&path, ir).expect("missing annotation");
    let missing = fixture.eval(&args);
    assert!(
        missing.is_err()
            && missing
                .as_ref()
                .expect_err("rejected")
                .contains("missing call-site")
    );
    for (a, stop) in [(0x40137a, 0x40137a), (0x401370, 0x401375)] {
        fs::write(&path, format!("// call-site bb0 {a:#x}/ctx0\n{ir}")).expect("annotated calls");
        let run = fixture.checked(&args);
        assert_eq!(run["verdict"]["kind"], "UnmodeledEvent", "{run}");
        assert_eq!(run["verdict"]["pc"], json!([0, stop]), "{run}");
        assert!(
            run["verdict"]["detail"]
                .as_str()
                .is_some_and(|s| s.contains("return pointer")),
            "{run}"
        );
    }
}

#[test]
fn inline_call_metadata_requires_verified_loader_bytes() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("relocated.ir");
    fs::write(
        &path,
        "// call-site bb0 0x4010c0/ctx0
fn @root() -> () {
  bb0:
    call 0:bv32, 0x401140:bv64, bb1
  bb1:
    indirect_jump 0:bv32, 0:bv64
}",
    )
    .expect("inline root");
    for offset in [0, 1] {
        let mut bytes = fixture::relro_with_external_function();
        bytes[0x2300..0x2308].copy_from_slice(&(fixture::DECRYPT + offset).to_le_bytes());
        bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // R_X86_64_IRELATIVE
        bytes[0x10c0..0x10c5].copy_from_slice(&[0xe8, 0x7b, 0, 0, 0]);
        fs::write(&fixture.elf, bytes).expect("relocated call");
        let run = fixture.eval(&[Base("0"), Entry("0x4010c0"), Body(text(&path))]);
        let error = run.as_ref().expect_err("rejected");
        assert!(
            run.is_err() && error.contains("unverified loader bytes"),
            "{error}"
        );
    }
}

#[test]
fn dynamic_jump_cannot_authorize_an_arbitrary_tail() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    bytes[0x1370..0x1372].copy_from_slice(&[0xff, 0xe0]); // jmp rax
    fs::write(&fixture.elf, bytes).expect("fixture");
    let ir = fixture.dir.join("dynamic.ir");
    fs::write(&ir,"// call-site bb0 0x401370/ctx0\nfn @tail() -> () { entry: call 0:bv32, 0x401180:bv64, next\n next: ret }").expect("ir");
    let out = fixture.eval(&[Entry("0x401370"), Reg("rax=0x401140"), Body(text(&ir))]);
    assert!(
        out.is_err()
            && out
                .as_ref()
                .expect_err("rejected")
                .contains("matching tail jump"),
        "{out:?}"
    );
}

#[test]
fn replay_accepts_shared_tail_continuations_only_for_identical_sources() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // Two distinct jumps to the same entry.
    bytes[0x1370..0x137a]
        .copy_from_slice(&[0xe9, 0x0b, 0xfe, 0xff, 0xff, 0xe9, 0x06, 0xfe, 0xff, 0xff]);
    fs::write(&fixture.elf, bytes).expect("tail sites");
    let path = fixture.dir.join("shared.ir");
    let root = "// call-site bb1 0x401370/ctx0
fn @root() -> () {
    bb0:
      %x:bv64 = read_reg[7, bv64]
      %zero:bv1 = eq %x, 0:bv64
      br_if %zero, bb1, bb2
    bb1:
      call 0:bv32, 0x401180:bv64, bb3
    bb2:
      call 0:bv32, 0x401180:bv64, bb3
    bb3:
      ret
}";
    fs::write(&path, format!("// call-site bb2 0x401370/ctx0\n{root}")).expect("memoized tail");
    for (input, value) in [("rdi=0", "0x0"), ("rdi=42", "0x2a")] {
        let result = fixture.checked(&[Entry("0x401370"), Body(text(&path)), Reg(input)]);
        assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
        assert_eq!(result["final_regs"]["rax"], value);
    }
    fs::write(&path, format!("// call-site bb2 0x401375/ctx0\n{root}")).expect("conflicting sites");
    let run = fixture.eval(&[Entry("0x401370"), Body(text(&path)), Reg("rdi=42")]);
    assert!(
        run.is_err()
            && run
                .as_ref()
                .expect_err("rejected")
                .contains("ambiguous tail continuation")
    );
}

#[test]
fn trap_operation_and_terminator_retain_the_instruction_pc() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    bytes[0x1370..0x1373].copy_from_slice(&[0x90, 0x0f, 0x0b]); // nop; ud2
    fs::write(&fixture.elf, bytes).expect("trap image");
    let native = fixture.checked(&[Entry("0x401370")]);
    assert_eq!(native["verdict"]["kind"], "Trapped");
    assert_eq!(native["verdict"]["pc"], json!([0, 0x401371]));
}
#[test]
fn evaluates_paired_call_arguments_and_reports_skips_and_budgets() {
    let fixture = Fixture::new(true);
    let args = [Index(text(&fixture.index)), Batch("decrypt")];
    let run = fixture.checked(&args);
    assert_eq!(fixture.checked(&args), run);
    let groups = run["grouped_results"].as_array().expect("decoded batches");
    for plaintext in ["Alpha", "second!"] {
        assert!(
            groups.iter().any(|g| g["decoded"] == plaintext),
            "{groups:?}"
        );
    }
    assert_eq!(run["index_version"], ir_index::CURRENT_SCHEMA_VERSION);
    assert_eq!(run["entry"], json!([0, fixture::DECRYPT]));
    assert_eq!(run["image_sha1"], run["index_sha1"]);
    assert_eq!(run["image_sha1"].as_str().expect("image digest").len(), 40);
    assert!(run["contracts"]["initial_data_bytes"].is_null());
    let sites = run["call_sites"].as_array().expect("call sites");
    assert_eq!(sites.len(), 3, "{run}");
    for (row, (caller, call_pc, name, plaintext, hex, len, key, addr)) in sites.iter().zip([
        (
            0x401000,
            0x401017,
            "first_caller",
            "Alpha",
            "416c70686100",
            6,
            0x5a,
            fixture::RODATA,
        ),
        (
            0x401040,
            0x401057,
            "second_caller",
            "second!",
            "7365636f6e642100",
            8,
            0x31,
            fixture::RODATA + 0x20,
        ),
    ]) {
        assert_eq!(row["caller"], json!([0, caller]));
        assert_eq!(row["caller_name"], name);
        assert_eq!(row["call_pc"], json!([0, call_pc]));
        assert_eq!(row["verdict"]["kind"], "Returned", "{row}");
        assert_eq!(row["preview"]["utf8"], plaintext);
        assert_eq!(row["preview"]["hex"], hex);
        assert_eq!(row["buffers"]["frame_arg_rcx"]["length"], len);
        assert_eq!(
            row["buffers"]["frame_arg_rcx"]["stopped_at_uninitialized_byte"],
            true
        );
        assert_eq!(row["buffers"]["frame_arg_rcx"]["preview"], row["preview"]);
        assert_eq!(
            row["inputs"],
            json!([
                {"register":1,"value":{"k":"frame","off":-40}},
                {"register":2,"value":{"k":"const","v":key}},
                {"register":6,"value":{"k":"const","v":len}},
                {"register":7,"value":{"k":"const","v":addr}},
            ])
        );
    }
    assert_eq!(sites[2]["call_pc"], json!([0, 0x401092]));
    assert_eq!(sites[2]["verdict"]["kind"], "Skipped");
    assert!(
        sites[2]["verdict"]["reason"]
            .as_str()
            .expect("skip reason")
            .contains("rdi")
    );
    assert_eq!(run["summary"]["returned"], 2);
    assert_eq!(run["summary"]["skipped"], 1);
    let limited = fixture.checked(&[&args[..], &[MaxTotal("7"), MaxSites("2")]].concat());
    assert_eq!(limited["summary"]["steps"], 7);
    assert_eq!(limited["summary"]["omitted"], 1);
    assert_eq!(limited["call_sites"][0]["verdict"]["kind"], "StepLimit");
    assert_eq!(
        limited["call_sites"][1]["verdict"],
        json!({"kind":"Skipped", "reason":"total step budget exhausted"})
    );
    let first_only = fixture.checked(&[&args[..], &[MaxTotal("7"), MaxSites("1")]].concat());
    assert_eq!(
        limited["summary"]["lifted_functions"],
        first_only["summary"]["lifted_functions"]
    );
}

#[test]
fn stops_before_call_and_inspects_stack_plaintext() {
    let fixture = Fixture::new(false);
    let run = fixture.checked(&[Entry("inline_decode"), Stop("0x401123"), Inspect("rdi:32")]);
    assert_eq!(run["entry"], json!([0, 0x401100]));
    assert_eq!(run["verdict"]["kind"], "StoppedAtPc", "{run}");
    assert_eq!(run["contracts"]["stop_at"], json!([0, 0x401123]));
    assert_eq!(run["final_regs"]["rip"], "0x401123");
    assert_eq!(run["final_regs"]["rdi"], run["final_regs"]["rsp"]);
    let memory = &run["inspected_memory"][0];
    assert_eq!(memory["length"], 32);
    assert_eq!(memory["truncated"], false);
    assert_eq!(memory["stopped_at_uninitialized_byte"], false);
    assert_eq!(
        memory["preview"]["hex"],
        format!("496e6c696e6500{}", "00".repeat(25))
    );
    assert_eq!(memory["preview"]["utf8"], "Inline");
}

#[test]
fn concretization_replays_unique_and_ambiguous_witnesses() {
    let fixture = Fixture::new(false);
    let unique = fixture.checked(&[Entry("opaque"), Concretize("rax")]);
    let verdict = &unique["smt_concretization"]["verdict"];
    assert_eq!(verdict["kind"], "Unique", "{unique}");
    assert_eq!(verdict["value"], "0x2a");
    assert_eq!(verdict["witness"]["value"], "0x2a");
    let ambiguous = fixture.checked(&[Entry("input_dependent"), Concretize("rax")]);
    let verdict = &ambiguous["smt_concretization"]["verdict"];
    assert_eq!(verdict["kind"], "Ambiguous", "{ambiguous}");
    let a = &verdict["witness_a"];
    let b = &verdict["witness_b"];
    assert_ne!(a["value"], b["value"]);
    for witness in [a, b] {
        let input = format!(
            "rdi={}",
            witness["inputs"]["rdi"].as_str().expect("entry witness")
        );
        let replay = fixture.checked(&[Entry("input_dependent"), Reg(&input)]);
        assert_eq!(replay["verdict"]["kind"], "Returned");
        assert_eq!(replay["final_regs"]["rax"], witness["value"]);
    }
    let undefined = fixture.checked(&[
        Entry("undefined_branch"),
        Reg("rax=1"),
        Reg("rdi=2"),
        Reg("zf=1"),
        Concretize("rax"),
    ]);
    assert_eq!(undefined["verdict"]["kind"], "Trapped", "{undefined}");
    assert!(undefined["final_regs"]["zf"].is_null());
    assert_eq!(
        undefined["smt_concretization"]["verdict"]["kind"], "Unknown",
        "{undefined}"
    );
}

#[test]
fn force_does_not_override_runtime_sandbox_or_step_budget() {
    let fixture = Fixture::new(true);
    let args = [Index(text(&fixture.index)), Batch("unavailable")];
    let refused = fixture.eval(&args);
    assert!(refused.is_err());
    assert!(
        refused
            .as_ref()
            .expect_err("rejected")
            .contains("unknown_call"),
        "{}",
        refused.as_ref().expect_err("rejected")
    );
    let forced = fixture.checked(&[&args[..], &[Force]].concat());
    assert_eq!(
        forced["call_sites"][0]["verdict"]["kind"], "UnmodeledCall",
        "{forced}"
    );
    assert_eq!(
        forced["call_sites"][0]["verdict"]["target"],
        json!([0, 0x406000])
    );
    let looped = fixture.checked(&[
        Index(text(&fixture.index)),
        Batch("spin"),
        Force,
        Steps("20"),
    ]);
    assert_eq!(
        looped["call_sites"][0]["verdict"]["kind"], "StepLimit",
        "{looped}"
    );
    assert_eq!(looped["summary"]["steps"], 20);
}

#[test]
fn analyst_memory_is_writable_sparse_and_separate_from_snapshots() {
    let f = Fixture::new(false);
    let args = [
        Entry("mutate_initial"),
        Reg("rdi=0x403000"),
        Inspect("rdi:4"),
        Memory("0x403003=EF"),
        Memory("0x403000=2a"),
        Memory("403001=ab"),
    ];
    let result = f.checked(&args);
    assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
    assert_eq!(result["final_regs"]["rax"], "0x2b");
    assert_eq!(result["inspected_memory"][0]["preview"]["hex"], "2bab");
    assert_eq!(result["inspected_memory"][0]["truncated"], true);
    assert_eq!(result["provenance"], "analyst_mem");
    assert_eq!(result["inputs"]["memory"][0]["initial"]["hex"], "2a");
    assert!(
        result["contracts"]["stack_bytes"]
            .as_u64()
            .is_some_and(|size| size > 0)
    );
    let missing = f.checked(&[
        Entry("mutate_initial"),
        Memory("402fff=00"),
        Memory("403001=00"),
    ]);
    assert_eq!(missing["verdict"]["kind"], "UnmappedRead", "{missing}");
    assert_eq!(missing["verdict"]["address"], 0x403000);
}

#[test]
fn mutable_image_data_requires_explicit_private_copy() {
    let fixture = Fixture::new(false);
    let args = [Entry("mutate_initial")];
    let unmapped = fixture.checked(&args);
    assert_eq!(unmapped["verdict"]["kind"], "UnmappedRead", "{unmapped}");
    let detail = unmapped["verdict"]["detail"]
        .as_str()
        .expect("unmapped initial-data detail");
    assert!(
        detail.contains("initial writable image data") && detail.contains("include_initial_data"),
        "{detail}"
    );
    let initial = [&args[..], &[Initial]].concat();
    let copied = fixture.checked(&initial);
    assert_eq!(copied["verdict"]["kind"], "Returned", "{copied}");
    assert_eq!(copied["final_regs"]["rax"], "0x12");
    assert_eq!(
        copied["contracts"]["initial_data_bytes"],
        "initial-data-bytes"
    );
    assert_eq!(fixture.checked(&initial), copied);
    assert_eq!(
        fs::read(&fixture.elf).expect("on-disk fixture"),
        fixture::image()
    );
}

#[test]
fn frame_arguments_share_offsets_without_fabricating_contents() {
    let fixture = Fixture::new(true);
    let run = |target| fixture.checked(&[Index(text(&fixture.index)), Batch(target)]);
    let failed = run("read_frame");
    let failed = &failed["call_sites"][0];
    assert_eq!(failed["verdict"]["kind"], "UnmodeledEvent", "{failed}");
    assert_eq!(
        failed["verdict"]["detail"],
        "read of uninitialized caller-frame buffer"
    );
    assert_eq!(failed["buffers"]["frame_arg_rdi"]["preview"]["hex"], "");
    let aliases = fixture.checked(&[
        Index(text(&fixture.index)),
        Batch("alias_frame"),
        MaxSites("1"),
    ]);
    // The necessary predecessor leaf is proved from bytes; no other preparation lifts.
    assert_eq!(aliases["summary"]["lifted_functions"], 4, "{aliases}");
    let aliases = &aliases["call_sites"][0];
    assert_eq!(aliases["verdict"]["kind"], "Returned", "{aliases}");
    assert_eq!(aliases["output_regs"]["rax"], "0x37");
    assert_eq!(aliases["output_regs"]["rsi"], "0x10");
    let buffers = &aliases["buffers"];
    let address = |name| {
        buffers[name]["address"]
            .as_u64()
            .expect("frame buffer address")
    };
    assert_eq!(address("frame_arg_rsi") - address("frame_arg_rdi"), 16);
    assert_eq!(buffers["frame_arg_rsi"]["preview"]["hex"], "37");
    assert_eq!(buffers["frame_arg_rdi"]["length"], 0);

    fixture.rewrite_index(|archive| {
        let caller = archive
            .functions
            .iter_mut()
            .find(|f| f.name == "caller_alias_frame")
            .expect("alias caller");
        let call = caller
            .edit_joined()
            .calls
            .iter_mut()
            .find(|call| call.target.1 == 0x401370)
            .expect("alias call");
        let arg = call
            .args
            .iter_mut()
            .find(|arg| arg.register == 6)
            .expect("rsi evidence");
        arg.value = ir_index::CallArgValue::Frame { off: 1 << 20 };
    });
    let wide = run("alias_frame");
    assert_eq!(wide["call_sites"][0]["verdict"]["kind"], "Skipped");
    assert!(
        wide["call_sites"][0]["verdict"]["reason"]
            .as_str()
            .expect("skip reason")
            .contains("callee-SP-relative")
    );
}

#[test]
fn frame_arguments_with_unverified_offsets_are_skipped() {
    let fixture = Fixture::new(true);
    fixture.rewrite_index(|archive| {
        let caller = archive
            .functions
            .iter_mut()
            .find(|f| f.name == "caller_alias_frame")
            .expect("alias caller");
        let call = caller
            .edit_joined()
            .calls
            .iter_mut()
            .find(|call| call.target.1 == 0x401370)
            .expect("alias call");
        for arg in &mut call.args {
            if let ir_index::CallArgValue::Frame { off } = &mut arg.value {
                *off = if arg.register == arch_common::abi::SYSV.args[0].0 {
                    -7
                } else {
                    9
                };
            }
        }
    });
    let run = fixture.checked(&[Index(text(&fixture.index)), Batch("alias_frame")]);
    let row = &run["call_sites"][0];
    assert_eq!(row["verdict"]["kind"], "Skipped", "{row}");
    assert!(
        row["verdict"]["reason"]
            .as_str()
            .expect("skip reason")
            .contains("callee-SP-relative")
    );
}

#[test]
fn stop_at_backward_x86_branch_is_not_a_delay_slot() {
    let fixture = Fixture::new(false);
    let run = fixture.checked(&[
        Entry("backward_stop"),
        Stop("0x401302"),
        Reg("rax=17"),
        Concretize("rax"),
    ]);
    assert_eq!(run["verdict"]["kind"], "StoppedAtPc", "{run}");
    assert_eq!(run["final_regs"]["rip"], "0x401302");
    assert_eq!(run["final_regs"]["rax"], "0x11");
    let symbolic = &run["smt_concretization"]["verdict"];
    assert_eq!(symbolic["kind"], "Unique", "{symbolic}");
    assert_eq!(symbolic["value"], "0x11");
}

#[test]
fn writable_elf_relro_is_initial_data_not_default_immutable_memory() {
    let fixture = Fixture::new(false);
    let mut elf = fixture::image();
    elf[56..58].copy_from_slice(&4u16.to_le_bytes()); // add PT_GNU_RELRO over the writable data span
    elf[124..128].copy_from_slice(&6u32.to_le_bytes()); // PT_LOAD containing encoded input now PF_R|PF_W
    elf[0x3488..0x3490].copy_from_slice(&3u64.to_le_bytes()); // .rodata fixture span now SHF_ALLOC|SHF_WRITE
    let relro = 64 + 56 * 3;
    elf[relro..relro + 4].copy_from_slice(&0x6474_e552u32.to_le_bytes());
    elf[relro + 16..relro + 24].copy_from_slice(&fixture::RODATA.to_le_bytes());
    elf[relro + 40..relro + 48].copy_from_slice(&0x80u64.to_le_bytes());
    fs::write(&fixture.elf, elf).expect("ELF with writable RELRO");
    let args = [
        Entry("decrypt"),
        Reg("rdi=0x402000"),
        Reg("rsi=6"),
        Reg("rdx=0x5a"),
        Buf("rcx=6"),
    ];
    let default = fixture.checked(&args);
    assert_eq!(default["verdict"]["kind"], "UnmappedRead", "{default}");
    let detail = default["verdict"]["detail"]
        .as_str()
        .expect("partial RELRO detail");
    assert!(
        detail.contains("RELRO") && detail.contains("include_initial_data"),
        "{detail}"
    );
    let opted_in = fixture.checked(&[&args[..], &[Initial]].concat());
    assert_eq!(opted_in["verdict"]["kind"], "Returned", "{opted_in}");
    assert_eq!(
        opted_in["contracts"]["initial_data_bytes"],
        "initial-data-bytes"
    );
    assert_eq!(opted_in["buffers"]["rcx"]["preview"]["utf8"], "Alpha");
}

#[test]
fn eager_relro_admits_a_relative_slot_beside_an_unresolved_slot() {
    let fixture = Fixture::new(false);
    let args = [
        Base("0"),
        Entry("decrypt"),
        Reg("rdi=0x402000"),
        Reg("rsi=6"),
        Reg("rdx=0x5a"),
        Buf("rcx=6"),
    ];
    for (tag, flag) in [(24, 0), (30, 8), (0x6fff_fffb, 1)] {
        fs::write(&fixture.elf, fixture::eager_relro(tag, flag, false)).expect("full RELRO ELF");
        let run = fixture.checked(&args);
        assert_eq!(run["verdict"]["kind"], "Returned", "{run}");
        assert_eq!(
            run["contracts"]["relro"],
            "assumes dynamic linker enforces eager PT_GNU_RELRO"
        );
        assert_eq!(run["buffers"]["rcx"]["preview"]["utf8"], "Alpha");
    }
    fs::write(&fixture.elf, fixture::eager_relro(24, 0, true)).expect("unresolved RELRO ELF");
    let run = fixture.checked(&args);
    assert_eq!(run["buffers"]["rcx"]["preview"]["utf8"], "Alpha");
    let slot = |reg| fixture.checked(&[Base("0"), Entry("read_frame"), Reg(reg)]);
    let resolved = slot("rdi=0x402070");
    assert_eq!(resolved["verdict"]["kind"], "Returned", "{resolved}");
    assert_eq!(resolved["final_regs"]["rax"], "0x12", "{resolved}");
    let unresolved = slot("rdi=0x402078");
    assert_eq!(
        unresolved["verdict"]["kind"], "UnmappedRead",
        "{unresolved}"
    );
    assert!(unresolved["verdict"]["detail"].is_null(), "{unresolved}");
}

#[test]
fn executable_zero_entry_pie_does_not_get_dso_relro() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::eager_relro(24, 0, false);
    bytes[24..32].fill(0);
    let header = 64 + 5 * 56; // Replace PT_INTERP with a file-backed RX load at zero.
    bytes[header..header + 56].fill(0);
    bytes[header..header + 8].copy_from_slice(&[1, 0, 0, 0, 5, 0, 0, 0]);
    for (field, value) in [(8, 0x1100u64), (16, 0x100), (48, 0x1000)] {
        bytes[header + field..header + field + 8].copy_from_slice(&value.to_le_bytes());
    }
    for field in [32, 40] {
        bytes[header + field..header + field + 8].copy_from_slice(&0x100u64.to_le_bytes());
    }
    let admits_relro = || {
        build_index(text(&fixture.elf), text(&fixture.index));
        let index = ir_index::Index::read(BufReader::new(
            fs::File::open(&fixture.index).expect("fixture index"),
        ))
        .expect("index");
        index
            .header
            .contracts
            .iter()
            .any(|contract| contract.contains("assumes dynamic linker enforces PT_GNU_RELRO"))
    };
    fs::write(&fixture.elf, &bytes).expect("executable zero-entry PIE");
    assert!(!admits_relro());
    for (field, value) in [(8, 0x2000u64), (16, 0x2000), (48, 0x200000)] {
        bytes[header + field..header + field + 8].copy_from_slice(&value.to_le_bytes());
    }
    fs::write(&fixture.elf, bytes).expect("DSO with a large-alignment executable segment");
    assert!(admits_relro());
}

#[test]
fn runtime_never_executes_an_external_relocation_in_an_instruction() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::relro_with_external_function();
    bytes[0x2300..0x2308].copy_from_slice(&(fixture::DECRYPT + 12).to_le_bytes());
    bytes[0x2308..0x2310].copy_from_slice(&((1u64 << 32) | 1).to_le_bytes()); // R_X86_64_64.
    bytes[0x10c0..0x10d5].copy_from_slice(&[
        0x85, 0xff, 0x75, 6, 0xb8, 42, 0, 0, 0,
        0xc3, // test edi,edi; jne relocated; return 42.
        0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0xc3,
    ]);
    fs::write(&fixture.elf, bytes).expect("external text relocation");
    let run = fixture.checked(&[Base("0"), Entry("decrypt"), Reg("rdi=0")]);
    assert_eq!(run["verdict"]["kind"], "Returned", "{run}");
    assert_eq!(run["final_regs"]["rax"], "0x2a");
    let run = fixture.checked(&[Base("0"), Entry("decrypt"), Reg("rdi=1")]);
    assert_eq!(run["verdict"]["kind"], "Trapped", "{run}");
    assert!(run["final_regs"]["rax"].is_null(), "{run}");
    let mut bytes = fs::read(&fixture.elf).expect("ELF fixture");
    bytes[0x2300..0x2308].copy_from_slice(&(fixture::DECRYPT + 10).to_le_bytes());
    bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // R_X86_64_IRELATIVE.
    bytes[0x10ca] = 0x06; // Invalid opcode in long mode.
    fs::write(&fixture.elf, bytes).expect("unresolved text relocation");
    let run = fixture.checked(&[Base("0"), Entry("decrypt"), Reg("rdi=0")]);
    assert_eq!(run["final_regs"]["rax"], "0x2a");
    assert_eq!(run["verdict"]["kind"], "Returned", "{run}");
    let run = fixture.checked(&[Base("0"), Entry("decrypt"), Reg("rdi=1")]);
    assert_eq!(run["verdict"]["kind"], "Trapped", "{run}");
}

#[test]
fn copied_argument_follows_the_source_register_across_a_native_call() {
    for refined in [false, true] {
        let fixture = Fixture::new(false);
        fs::write(&fixture.elf, fixture::image_with_copied_argument(refined))
            .expect("caller copying a volatile register");
        build_index(text(&fixture.elf), text(&fixture.index));
        let run = fixture.checked(&[Index(text(&fixture.index)), Batch("decrypt"), MaxSites("1")]);
        assert_eq!(run["call_sites"][0]["preview"]["utf8"], "Alpha", "{run}");
    }
}

#[test]
fn full_relro_snapshot_merges_only_matching_bytes_and_never_advises_opt_in() {
    let fixture = Fixture::new(false);
    let bytes = fixture::eager_relro(24, 0, false);
    fs::write(&fixture.elf, &bytes).expect("PIE fixture");
    let default = fixture.checked(&[Base("0"), Entry("read_frame"), Reg("rdi=0x4020c8")]);
    assert_eq!(
        default["verdict"]["kind"], "UnmappedRead",
        "on-disk DT_DEBUG must not be used: {default}"
    );
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let trace = fixture.dir.join("relro.json");
    let args = [Trace(text(&trace)), Snapshot("live")];
    let write = |pointer: &str, data: String| {
        fs::write(
            &trace,
            json!({"trace_version":1,"image_sha1":sha,
            "module_base":0,"records":[{"kind":"snapshot","id":"live","entry_rva":"0x4012a0",
            "regs":{"rsp":"0x800008","rdi":pointer},"memory":[
                {"addr":"0x402000","bytes_hex":data,"writable":false},
                {"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}
            ]}]})
            .to_string(),
        )
        .expect("write trace")
    };
    write("0x402000", format!("{:02x}", bytes[0x2000]));
    assert_eq!(
        fixture.checked(&args)["final_regs"]["rax"],
        format!("{:#x}", bytes[0x2000])
    );
    write("0x403000", format!("{:02x}", bytes[0x2000]));
    let missing = fixture.checked(&args);
    assert_eq!(missing["verdict"]["kind"], "UnmappedRead");
    assert!(missing["verdict"]["detail"].is_null(), "{missing}");
    write("0x402000", "ff".into());
    let mismatch = fixture.eval(&args);
    assert!(
        mismatch.is_err()
            && mismatch
                .as_ref()
                .expect_err("rejected")
                .contains("modified bytes")
    );
}

#[test]
fn eager_relro_external_function_word_is_taken_only_from_the_snapshot() {
    let fixture = Fixture::new(false);
    let bytes = fixture::relro_with_external_function();
    fs::write(&fixture.elf, &bytes).expect("external-function PIE");
    let run = fixture.checked(&[Base("0"), Entry("read_frame"), Reg("rdi=0x402070")]);
    assert_eq!(run["verdict"]["kind"], "UnmappedRead");
    assert_eq!(
        run["contracts"]["relro"],
        "assumes dynamic linker enforces eager PT_GNU_RELRO"
    );
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let trace = fixture.dir.join("external.json");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
        "kind":"snapshot","id":"live","entry_rva":"0x4012a0","regs":{"rsp":"0x800008","rdi":"0x402070"},"memory":[
            {"addr":"0x402070","bytes_hex":"34b2a1ff437f0000","writable":false},
            {"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}
        ]}]}).to_string()).expect("write runtime function word");
    let replay = fixture.checked(&[Trace(text(&trace)), Snapshot("live")]);
    assert_eq!(replay["verdict"]["kind"], "Returned", "{replay}");
    assert_eq!(replay["final_regs"]["rax"], "0x34");
}

#[test]
fn indexed_import_address_is_not_a_concrete_argument() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::relro_with_external_function();
    bytes[16] = 2; // Fixed placement for the synthetic import namespace.
    // Plant the synthetic address in MOV EDI so the call operand, numeric
    // observation and joined caller evidence all describe the same site.
    bytes[0x1005..0x1009].copy_from_slice(&0x500008u32.to_le_bytes());
    fs::write(&fixture.elf, bytes).expect("ELF with external function");
    build_index(text(&fixture.elf), text(&fixture.index));
    let run = fixture.checked(&[Index(text(&fixture.index)), Batch("decrypt")]);
    assert_eq!(
        run["call_sites"][0]["verdict"],
        json!({
            "kind":"Skipped", "reason":"indexed argument rdi is a synthetic import address"
        })
    );
}

#[test]
fn comparison_of_synthetic_imports_does_not_verify_an_indexed_constant() {
    let fixture = Fixture::new(false);
    fs::write(&fixture.elf, fixture::relro_import_comparison(false))
        .expect("GOT comparison in caller");
    build_index(text(&fixture.elf), text(&fixture.index));
    let run = fixture.checked(&[Index(text(&fixture.index)), Batch("decrypt")]);
    let site = &run["call_sites"][0];
    assert_eq!(site["caller_name"], "first_caller");
    assert_eq!(site["inputs"], json!([]), "{site}");
    assert_eq!(site["verdict"]["kind"], "Skipped", "{site}");
}

#[test]
fn symbolic_import_pruning_does_not_prove_volatile_buffer_preservation() {
    let fixture = Fixture::new(false);
    fs::write(&fixture.elf, fixture::relro_import_comparison(true))
        .expect("GOT comparison in predecessor");
    build_index(text(&fixture.elf), text(&fixture.index));
    let mut archive =
        ir_index::Index::read(fs::read(&fixture.index).expect("archive").as_slice()).expect("read");
    let leaf = archive
        .functions
        .iter_mut()
        .find(|f| f.name == "consume")
        .expect("predecessor leaf");
    assert!(leaf.transfers().preserved.is_empty());
    let mut forged = serde_json::to_value(&*leaf).expect("row");
    forged["component"]["result"]["transfers"] = json!({"preserved": [6, 7]});
    assert!(serde_json::from_value::<ir_index::PublishedSummary>(forged).is_err());
    let run = fixture.checked(&[Index(text(&fixture.index)), Batch("alias_frame")]);
    assert_eq!(run["call_sites"][0]["inputs"], json!([]), "{run}");
    assert_eq!(run["call_sites"][0]["verdict"]["kind"], "Skipped", "{run}");
}

#[test]
fn immutable_table_predecessor_invalidates_the_indexed_caller_stack_coordinate() {
    let fixture = Fixture::new(false);
    fs::write(&fixture.elf, fixture::image_with_split_stack_join()).expect("split-stack caller");
    build_index(text(&fixture.elf), text(&fixture.index));
    fixture.rewrite_index(|archive| {
        let caller = archive
            .functions
            .iter_mut()
            .find(|f| f.name == "first_caller")
            .expect("first caller");
        let call = caller
            .edit_joined()
            .calls
            .iter_mut()
            .find(|call| call.target.1 == fixture::DECRYPT)
            .expect("decoder call");
        call.args.retain(|arg| arg.register != 1);
        call.args.insert(
            0,
            ir_index::CallSiteArg {
                register: 1,
                value: ir_index::CallArgValue::Frame { off: -40 },
            },
        );
    });
    let run = fixture.checked(&[Index(text(&fixture.index)), Batch("decrypt")]);
    let row = &run["call_sites"][0];
    assert_eq!(row["caller_name"], "first_caller");
    assert_eq!(row["verdict"]["kind"], "Skipped", "{row}");
    assert!(
        row["verdict"]["reason"]
            .as_str()
            .expect("skip reason")
            .contains("callee-SP-relative"),
        "{row}"
    );
}

#[test]
fn pairs_local_buffer_with_constants_after_opaque_caller_continuation() {
    let fixture = Fixture::new(false);
    fs::write(&fixture.elf, fixture::image_after_opaque_call()).expect("caller after opaque call");
    build_index(text(&fixture.elf), text(&fixture.index));
    let program = Program::<Elf64>::open_elf(&fixture.elf).expect("ELF");
    let evidence = case(
        program.image(),
        &[Index(text(&fixture.index)), Batch("decrypt")],
    )
    .expect("batch");
    let run = evidence.record();
    let site = &run["call_sites"][0];
    assert_eq!(site["caller_name"], "first_caller");
    assert_eq!(site["call_pc"], json!([0, 0x40101c]));
    assert_eq!(site["verdict"]["kind"], "Returned", "{site}");
    assert_eq!(site["preview"]["utf8"], "Alpha");
    assert_eq!(site["preview"]["utf16le"], "汁桰a", "{site}");
    let edits = evidence.proposed_notes().expect("observations");
    assert!(edits.iter().any(|op|matches!(op,ir_workbench::workspace::tx::EditOp::SetSiteNote{key,note} if key=="0x401000@0x40101c"&&note.decoded_string.as_deref()==Some("Alpha")&&note.decoded_utf16le.as_deref()==Some("汁桰a"))));
}
#[test]
fn elf_writable_section_flag_cannot_override_readonly_load_segment() {
    let fixture = Fixture::new(false);
    let mut elf = fixture::image();
    let data_flags = 64 + 2 * 56 + 4;
    elf[data_flags..data_flags + 4].copy_from_slice(&4u32.to_le_bytes()); // PF_R despite SHF_WRITE
    fs::write(&fixture.elf, elf).expect("ELF with read-only data segment");
    let run = fixture.checked(&[Entry("mutate_initial"), Initial]);
    assert_eq!(run["verdict"]["kind"], "UnmappedRead", "{run}");
    assert_eq!(run["verdict"]["address"], json!(0x403000));
    assert!(run["final_regs"]["rax"].is_null());
}

#[test]
fn partial_index_names_do_not_shadow_live_functions_or_require_bodies() {
    let fixture = Fixture::new(true);
    let expected = fixture.checked(&[Entry("read_frame"), Reg("rdi=0x402000")]);
    fixture.rewrite_index(|archive| {
        let row = archive
            .functions
            .iter()
            .find(|f| f.name == "masked_result")
            .expect("unrelated body");
        archive.functions = vec![{
            let mut fixture = ir_index::PublishedSummary::fixture();
            fixture.edit_identity().entry = row.entry;
            fixture.edit_identity().name = "read_frame_helper".into();
            fixture
        }];
        assert!(
            archive
                .function_aliases
                .iter()
                .any(|(name, _)| name == "load_frame_alias")
        );
    });
    let index = text(&fixture.index);
    for symbol in ["read_frame", "load_frame_alias"] {
        let actual = fixture.checked(&[Index(index), Entry(symbol), Reg("rdi=0x402000")]);
        assert_eq!(actual["verdict"], expected["verdict"]);
        assert_eq!(actual["final_regs"], expected["final_regs"]);
    }
    let batch = fixture.eval(&[Index(index), Batch("load_frame_alias")]);
    assert!(
        batch.is_err()
            && batch
                .as_ref()
                .expect_err("rejected")
                .contains("missing_function_summary")
    );
    fixture
        .rewrite_index(|archive| archive.functions[0].edit_identity().name = "read_frame".into());
    let conflict = fixture.eval(&[Index(index), Entry("read_frame")]);
    assert!(
        conflict.is_err()
            && conflict
                .as_ref()
                .expect_err("rejected")
                .contains("ambiguous function")
    );
}

#[test]
fn forced_target_without_summary_uses_lifted_inputs_and_skips_unknown_arguments() {
    let fixture = Fixture::new(true);
    fixture.rewrite_index(|archive| {
        archive.functions.retain(|f| {
            f.joined()
                .calls
                .iter()
                .any(|edge| edge.target.1 == fixture::DECRYPT)
        });
        // This sparse index inventories callers and their argument witnesses
        // without claiming a body or delegated accesses for the target.
        for caller in &mut archive.functions {
            *caller = {
                let mut fixture = ir_index::PublishedSummary::fixture();
                fixture.edit_identity().entry = caller.entry;
                fixture.edit_identity().name = std::mem::take(&mut caller.edit_identity().name);
                fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
                fixture.edit_joined().calls = std::mem::take(&mut caller.edit_joined().calls);
                fixture
            };
        }
    });
    let args = [Index(text(&fixture.index)), Batch("0x4010c0")];
    let refused = fixture.eval(&args);
    assert!(refused.is_err());
    assert!(
        refused
            .as_ref()
            .expect_err("rejected")
            .contains("missing_function_summary")
    );
    let run = fixture.checked(&[&args[..], &[Force]].concat());
    let named = fixture.checked(&[Index(text(&fixture.index)), Batch("decrypt"), Force]);
    assert_eq!(named["call_sites"], run["call_sites"]);
    assert_eq!(run["blocking_effects"], json!(["missing_function_summary"]));
    assert_eq!(
        run["contracts"]["required_inputs_source"],
        "lifted-register-live-ins"
    );
    assert_eq!(run["call_sites"][0]["preview"]["utf8"], "Alpha", "{run}");
    assert_eq!(run["call_sites"][1]["preview"]["utf8"], "second!");
    assert_eq!(run["call_sites"][2]["verdict"]["kind"], "Skipped");
    assert!(
        run["call_sites"][2]["verdict"]["reason"]
            .as_str()
            .expect("skip reason")
            .contains("rdi")
    );
}

#[test]
fn batch_provenance_and_eligibility_are_visible() {
    use ir_index::whole::{
        DECLARED_BODY_CONTRACT, LINKED_LIBRARY_CONTRACT, LINKED_LIBRARY_PREFIX, LinkedLibrary,
        PROVED_RECEIPT_CONTRACT,
    };
    let fixture = Fixture::new(true);
    fixture.rewrite_index(|archive| {
        let library = LinkedLibrary {
            name: "test-library".into(),
            sha1: "a".repeat(40),
            exports_sha256: "0".repeat(64),
            declared: true,
            bound: 1,
            placement: ir_analysis::effects::Placement {
                start: 0x1000,
                end: 0x2000,
                window: 0x700000,
            },
        };
        archive.header.contracts.extend([
            DECLARED_BODY_CONTRACT.into(),
            LINKED_LIBRARY_CONTRACT.into(),
            PROVED_RECEIPT_CONTRACT.into(),
            format!("{LINKED_LIBRARY_PREFIX}{}", library.line()),
        ]);
        archive
            .header
            .semantic_contract
            .linked_exports
            .push(library);
        archive
            .header
            .semantic_contract
            .proved
            .push(ir_index::EntryIdentity {
                entry: archive.functions[0].entry,
                sha1: "aa".repeat(20),
            });
        for row in &mut archive.functions {
            if matches!(row.name.as_str(), "decrypt" | "first_caller") {
                row.edit_machine().declared = true;
                row.edit_local().proved_receipt = true;
                row.edit_local().linked_library = true;
                row.edit_transfers().return_range = None;
            }
            if row.name == "first_caller" {
                row.edit_local().call_args_truncated = true;
            }
        }
    });
    let args = [Index(text(&fixture.index)), Batch("decrypt")];
    let refused = fixture.eval(&args);
    assert!(refused.is_err());
    assert!(
        refused
            .as_ref()
            .expect_err("rejected")
            .contains("not eligible: declared")
    );
    let run = fixture.checked(&[&args[..], &[Force]].concat());
    let flags = json!({"declared":true,"proved_receipt":true,"linked_library":true});
    assert_eq!(run["target_provenance"], flags);
    assert_eq!(run["call_sites"][0]["caller_provenance"], flags);
    assert_eq!(
        run["call_sites"][1]["caller_provenance"],
        json!({"declared":false,"proved_receipt":false,"linked_library":false})
    );
    assert_eq!(run["call_args_truncated"], true);
    assert_eq!(run["forced"], true);
    assert_eq!(run["blocking_effects"], json!(["declared"]));
}
#[test]
fn trace_snapshot_replays_stack_and_heap_but_never_fills_memory_holes() {
    let fixture = Fixture::new(false);
    let bytes = fixture::image();
    let digest: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let path = fixture.dir.join("snapshot.json");
    let write = |sha: &str| {
        fs::write(&path, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
        "kind":"snapshot","id":"live","entry_rva":"0x4012a0","regs":{"rsp":"0x800008","rdi":"0x900000"},
        "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true},
                  {"addr":"0x900000","bytes_hex":"2a33","writable":false}]
    }]}).to_string()).expect("write trace")
    };
    write(&digest);
    let args = [Trace(text(&path)), Snapshot("live")];
    let replay = fixture.checked(&args);
    assert_eq!(replay["verdict"]["kind"], "Returned", "{replay}");
    assert_eq!(replay["final_regs"]["rax"], "0x2a");
    assert_eq!(replay["final_regs"]["rsp"], "0x800010");
    let replay = fixture.checked(&[&args[..], &[Reg("rdi=0x900001")]].concat());
    assert_eq!(replay["final_regs"]["rax"], "0x33");
    let replay = fixture.checked(&[&args[..], &[Reg("rdi=0x900002")]].concat());
    assert_eq!(replay["verdict"]["kind"], "UnmappedRead", "{replay}");
    assert_eq!(replay["verdict"]["address"], 0x900002);
    write(&"0".repeat(40));
    let wrong = fixture.eval(&args);
    assert!(wrong.is_err());
    assert!(
        wrong
            .as_ref()
            .expect_err("rejected")
            .contains("image_sha1 mismatch")
    );
}

#[test]
fn trace_snapshot_rejects_modified_and_writable_rwx_elf_code() {
    let fixture = Fixture::new(false);
    let trace = fixture.dir.join("snapshot.json");
    let mut elf = fixture::image();
    elf[68] = 7; // Read, write and execute on the first PT_LOAD.
    elf[0x1150..0x1156].copy_from_slice(&[0xb8, 17, 0, 0, 0, 0xc3]); // mov eax,17; ret
    let sha: String = arch_common::image_sha1(&elf)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&fixture.elf, elf).expect("ELF");
    let args = [Trace(text(&trace)), Snapshot("entry")];
    for (insn, writable, valid) in [
        ("b811000000c3", false, true),
        ("b82a000000c3", false, false),
        ("b811000000c3", true, false),
    ] {
        fs::write(
            &trace,
            json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
                "kind":"snapshot","id":"entry","entry_rva":"0x401150","regs":{"rsp":"0x800008"},
                "memory":[{"addr":"0x401150","bytes_hex":insn,"writable":writable},
                    {"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]
            }]})
            .to_string(),
        )
        .expect("trace");
        let run = fixture.eval(&args);
        assert_eq!(run.is_ok(), valid, "{run:?}");
        if valid {
            let result = run.expect("verdict");
            assert_eq!(result["final_regs"]["rax"], "0x11");
        } else {
            assert!(
                run.as_ref()
                    .expect_err("rejected")
                    .contains("overlaps executable code at 0x401150")
            );
        }
    }
}

#[test]
fn opaque_snapshot_spill_respects_captured_stack_permissions() {
    let fixture = Fixture::new(false);
    let trace = fixture.dir.join("snapshot.json");
    let mut elf = fixture::image();
    elf[0x1180..0x1184].copy_from_slice(&[0x53, 0x5b, 0xc3, 0x90]); // push rbx; pop rbx; ret
    let sha: String = arch_common::image_sha1(&elf)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&fixture.elf, elf).expect("ELF");
    for (writable, kind) in [(false, "ReadOnlyWrite"), (true, "Returned")] {
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008"},
            "memory":[{"addr":"0x800000","bytes_hex":"00000000000000001000400000000000","writable":writable}]
        }]}).to_string()).expect("trace");
        let result = fixture.checked(&[Trace(text(&trace)), Snapshot("entry")]);
        assert_eq!(result["verdict"]["kind"], kind, "{result}");
        if !writable {
            assert_eq!(result["verdict"]["address"], json!(0x800000));
        }
    }
}

#[test]
fn leaf_admission_observes_dead_arithmetic_and_status_uses() {
    let fixture = Fixture::new(false);
    for (body, pc, kind) in [
        // xor ecx,ecx; lea rdx,[rbx+rcx]; mov edx,0; ret
        (
            &[0x31, 0xc9, 0x48, 0x8d, 0x14, 0x0b, 0xba, 0, 0, 0, 0, 0xc3][..],
            2,
            "UnmodeledEvent",
        ),
        // mov eax,1; shl eax,2; cmovo eax,eax; ret
        (
            &[0xb8, 1, 0, 0, 0, 0xc1, 0xe0, 2, 0x0f, 0x40, 0xc0, 0xc3][..],
            8,
            "Trapped",
        ),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0xdb, 0xfd, 0xff, 0xff, 0xc3]);
        bytes[0x1150..0x1150 + body.len()].copy_from_slice(body);
        fs::write(&fixture.elf, bytes).expect("leaf");
        for entry in ["0x401370", "0x401150"] {
            let native = fixture.checked(&[Entry(entry)]);
            assert_eq!(native["verdict"]["kind"], kind, "{native}");
            assert_eq!(native["verdict"]["pc"], json!([0, 0x401150 + pc]));
        }
    }
}

#[test]
fn guarded_leaf_with_defined_status_still_returns() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0xdb, 0xfd, 0xff, 0xff, 0xc3]);
    // test edi,edi; jz zero; mov eax,1; ret; zero: xor eax,eax; ret
    bytes[0x1150..0x115d].copy_from_slice(&[
        0x85, 0xff, 0x74, 6, 0xb8, 1, 0, 0, 0, 0xc3, 0x31, 0xc0, 0xc3,
    ]);
    fs::write(&fixture.elf, bytes).expect("guarded leaf");
    for arg in ["rdi=0", "rdi=1"] {
        let native = fixture.checked(&[Entry("0x401370"), Reg(arg)]);
        assert_eq!(native["verdict"]["kind"], "Returned");
    }
}

#[test]
fn branch_proof_stops_at_undefined_overflow_read() -> Result<(), Box<dyn std::error::Error>> {
    let f = Fixture::new(false);
    let mut bytes = fixture::image();
    // mov eax,1; shl eax,2; jo taken; ret; taken: ret
    bytes[0x1150..0x115c].copy_from_slice(&[0xb8, 1, 0, 0, 0, 0xc1, 0xe0, 2, 0x70, 1, 0xc3, 0xc3]);
    fs::write(&f.elf, bytes)?;
    build_index(text(&f.elf), text(&f.index));
    let native = f.checked(&[Entry("0x401150")]);
    assert_eq!(native["verdict"]["kind"], "Trapped");
    assert_eq!(native["verdict"]["pc"], json!([0, 0x401158]));
    Ok(())
}
#[test]
fn bare_qualified_coordinate_outranks_substring_alias() -> Result<(), Box<dyn std::error::Error>> {
    let f = Fixture::new(true);
    let mut target = None;
    f.rewrite_index(|archive| {
        let first = archive
            .functions
            .iter()
            .find(|r| r.name == "read_frame")
            .expect("read_frame")
            .entry;
        let second = archive
            .functions
            .iter()
            .find(|r| r.name == "masked_result")
            .expect("masked_result")
            .entry;
        target = Some(first);
        archive.function_aliases.push(("foo".into(), first));
        archive
            .function_aliases
            .push((format!("foo@{:x}_extra", first.1), second));
        archive.function_aliases.sort();
        archive.function_aliases.dedup();
    });
    let target = target.expect("target");
    let query = format!("foo@{:x}", target.1);
    let got = f.checked(&[Index(text(&f.index)), Entry(&query), Reg("rdi=0x402000")]);
    assert_eq!(got["entry"], json!([target.0, target.1]), "{got}");
    Ok(())
}

#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code, reason = "this integration test only needs the PE builder")]
mod pe_fixture;
fn cartridge(path: &Path) -> Program<ir_sdk::Gba> {
    Program::<ir_sdk::Gba>::from_gba_bytes(
        fs::read(path).expect("GBA"),
        None,
        ir_image::AdmissionPolicy::AllowRawCartridge,
    )
    .expect("admitted")
}
#[test]
fn thumb_eval_preserves_opaque_callee_saved_spills_but_rejects_data_use() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("spill.gba");
    let mut image = vec![0; 0xc0];
    for (offset, words) in [
        (0xc0, [0xb510u16, 0x3001, 0xbd10]), // push {r4,lr}; adds r0,#1; pop {r4,pc}
        (0xd0, [0x1900, 0x4770, 0]),         // adds r0,r0,r4; bx lr
        (0xf0, [0x6820, 0x4770, 0]),         // ldr r0,[r4]; bx lr
        (0x100, [0x2c00, 0xd000, 0x4770]),   // cmp r4,#0; beq ...; bx lr
        (0x110, [0x1c08, 0x4770, 0]),        // adds r0,r1,#0; bx lr
    ] {
        image.resize(offset, 0);
        image.extend(words.into_iter().flat_map(u16::to_le_bytes));
    }
    image[0xe0..0xe8].copy_from_slice(&[0x04, 0x00, 0xa0, 0xe1, 0x1e, 0xff, 0x2f, 0xe1]); // ARM mov r0,r4; bx lr
    fs::write(&rom, image).expect("opaque ROM fixture");
    let p = cartridge(&rom);
    let eval = |e| {
        case(p.image(), &[Entry(e), Reg("r0=25")])
            .expect("GBA evaluation")
            .into_record()
    };
    let restored = eval("0x080000c1");
    assert_eq!(restored, eval("0x080000c0/ctx1"));
    for (entry, message) in [
        ("0x08000101/ctx0", "conflicting instruction context"),
        ("0x080000c0/ctx+1", "invalid function coordinate"),
        ("10000000000000000", "invalid function coordinate"),
    ] {
        let error = case(p.image(), &[Entry(entry)]).err().expect("invalid PC");
        assert!(error.contains(message), "{error}");
    }
    assert_eq!(restored["verdict"]["kind"], "Returned", "{restored}");
    assert_eq!(restored["final_regs"]["r0"], "0x1a", "{restored}");
    assert!(restored["final_regs"]["r4"].is_null(), "{restored}");
    for entry in ["0x080000d1", "0x080000e0", "0x080000f1", "0x08000101"] {
        let rejected = eval(entry);
        assert_eq!(rejected["verdict"]["kind"], "UnmodeledEvent", "{rejected}");
        assert!(
            rejected["verdict"]["detail"]
                .as_str()
                .is_some_and(|s| s.contains("--reg r4=")),
            "{rejected}"
        );
    }
    let undeclared = eval("0x08000111");
    assert_eq!(undeclared["verdict"]["kind"], "UnmodeledEvent");
    assert!(
        undeclared["verdict"]["detail"]
            .as_str()
            .is_some_and(|s| s.contains("r1")),
        "{undeclared}"
    );
}

#[test]
fn win64_restores_opaque_rbx_from_register_home_area() {
    use pe_fixture::{CODE, ENTRY_RVA, IMAGE_BASE, PeBuilder};

    let fixture = Fixture::new(false);
    let exe = fixture.dir.join("home-spill.exe");
    let mut pe = PeBuilder::new(false);
    pe.entry = ENTRY_RVA;
    pe.section(
        ".text",
        ENTRY_RVA,
        0x200,
        CODE,
        vec![
            0x48, 0x89, 0x5c, 0x24, 0x08, // mov [rsp+8], rbx
            0xbb, 17, 0, 0, 0, // mov ebx, 17
            0x48, 0x8b, 0x5c, 0x24, 0x08, // mov rbx, [rsp+8]
            0xb8, 42, 0, 0, 0,    // mov eax, 42
            0xc3, // ret
        ],
    );
    fs::write(&exe, pe.build()).expect("Win64 home spill fixture");
    let entry = IMAGE_BASE + u64::from(ENTRY_RVA);
    let p = Program::<ir_sdk::Pe64>::open_pe(&exe).expect("PE");
    let eval = |extra: &[Input<'_>]| {
        case(
            p.image(),
            &[&[Entry(&format!("{entry:#x}"))][..], extra].concat(),
        )
        .expect("home area")
        .into_record()
    };
    let run = eval(&[]);
    assert_eq!(run["contracts"]["abi"], "win64");
    assert_eq!(run["verdict"]["kind"], "Returned", "{run}");
    assert_eq!(run["final_regs"]["rax"], "0x2a");
    assert!(run["final_regs"]["rbx"].is_null(), "{run}");

    let stopped = eval(&[Stop(&format!("{:#x}", entry + 5)), Inspect("rsp:16")]);
    assert_eq!(stopped["verdict"]["kind"], "StoppedAtPc", "{stopped}");
    let memory = &stopped["inspected_memory"][0];
    assert_eq!(memory["requested_length"], 16);
    assert_eq!(memory["length"], 8); // The concrete return slot precedes the opaque home slot.
    assert_eq!(
        memory["preview"]["hex"]
            .as_str()
            .expect("preview hex")
            .len(),
        16
    );
    assert_eq!(memory["truncated"], true);
    assert_eq!(memory["stopped_at_uninitialized_byte"], true);
}

#[test]
fn initial_n64_bytes_cannot_be_modified_as_executable_code() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("fixture.z64");
    let mut bytes = vec![0u8; 0x1010];
    for (offset, word) in [
        (0, 0x8037_1240u32),
        (8, 0x8000_4200),
        (0x1000, 0xac80_000c), // sw $zero,12($a0)
        (0x1004, 0x03e0_0008),
        (0x100c, 0x2402_002a),
    ] {
        bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&rom, bytes).expect("N64 fixture");
    let p = Program::<ir_sdk::N64>::from_n64_bytes(fs::read(&rom).expect("boot")).expect("N64");
    let run = case(
        p.image(),
        &[Entry("0x80004200"), Reg("a0=0xffffffff80004200"), Initial],
    )
    .expect("run")
    .into_record();
    assert_eq!(run["verdict"]["kind"], "ReadOnlyWrite", "{run}");
    assert_eq!(run["verdict"]["address"], json!(0xffff_ffff_8000_420cu64));
    assert_eq!(run["contracts"]["initial_code_bytes"], "initial-code-bytes");
    assert_eq!(run["contracts"]["initial_data_copy_on_write"], false);
}

#[path = "eval_support/boundaries.rs"]
mod boundaries;

#[test]
fn guest_limits_are_checked_before_mapping_or_execution() {
    let dir = Fixture::new(false);
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_4200u32.to_be_bytes());
    image.extend(
        [0x03e0_0008u32, 0x2402_0007, 0x8000_4200, 0]
            .into_iter()
            .flat_map(u32::to_be_bytes),
    );
    let p = Program::<ir_sdk::N64>::from_n64_bytes(image).expect("boot image");
    let mut req = ir_sdk::index::IndexBuildRequest::new(&p);
    req.options
        .n64_immutable_rodata
        .push(0xffff_ffff_8000_4208..0xffff_ffff_8000_420c);
    req.output = Some(ir_sdk::index::IndexOutput::new(&dir.index));
    req.build().expect("boot overlay");
    let run =
        |options: &[Input<'_>]| case(p.image(), &[&[Entry("0x80004200")][..], options].concat());
    for (inputs, reason) in [
        (vec![Stop("0x80004202")], "misaligned"),
        (vec![Memory("0x100000000=ff")], "non-canonical"),
        (vec![Memory("0x7fffffff=ff00")], "gap"),
        (vec![Memory("0xffffffff=ff00")], "overflows"),
        (vec![Memory("0x80004207=00")], "executable code"),
        (
            vec![Memory("0x80004209=00"), Index(text(&dir.index))],
            "immutable boot data",
        ),
        (
            vec![Memory("0xffffffff8000420d=00"), Memory("0x8000420c=0000")],
            "overlapping",
        ),
    ] {
        let error = run(&inputs).err().expect("invalid guest memory");
        assert!(error.contains(reason), "{inputs:?}: {error}");
    }
}

#[test]
fn guest_n64_register_and_buffer_budgets_are_separate() {
    use arch_common::Lifter;
    use ir_core::ast::RegId;

    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("fixture.z64");
    let mut bytes = vec![0; 0x1010];
    for (offset, word) in [
        (0, 0x8037_1240u32),
        (8, 0x8000_4200),
        (0x1000, 0x03e0_0008),
        (0x1004, 0x9082_0000),
    ] {
        // jr $ra; lbu $v0,0($a0)
        bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&rom, bytes).expect("N64 fixture");
    let p = Program::<ir_sdk::N64>::from_n64_bytes(fs::read(&rom).expect("boot")).expect("N64");
    let mut spec = GuestEvalSpec {
        entry: p
            .fr0_function(0xffff_ffff_8000_4200)
            .expect("entry")
            .address(),
        ..Default::default()
    };
    for id in (0..68).filter(|id| ![4, 29, 31, 34].contains(id)) {
        let r = arch_mips::Vr4300.register(RegId(id)).expect("O32");
        spec.registers.insert(r.id, Bits::from_u64(r.width, 0));
    }
    spec.buffers.push(eval::EvalBufferSpec {
        reg: RegId(4),
        name: "a0".into(),
        initial_bytes: vec![0x2a],
        size: 1,
        uninitialized: false,
    });
    let result = EvaluationRecord::guest(
        p.image(),
        &eval::execute_eval(p.image(), spec, None).expect("N64"),
    )
    .expect("record")
    .into_record();
    assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
    assert_eq!(result["final_regs"]["$v0"], "0x2a", "{result}");
}

#[test]
fn trace_snapshot_thumb_mode_comes_from_effective_registers() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("snapshot.gba");
    let trace = fixture.dir.join("snapshot.json");
    let mut bytes = vec![0; 0x104];
    bytes[0x100..].copy_from_slice(&[0x2a, 0x20, 0x70, 0x47]); // movs r0,#42; bx lr
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&rom, bytes).expect("ROM");
    for (name, value, overrides) in [
        ("T", "0x1", &[][..]),
        ("$t", "0x1", &[][..]),
        ("t", "0x0", &[Reg("t=1")][..]),
    ] {
        fs::write(
            &trace,
            json!({"trace_version":1,"image_sha1":sha,"module_base":"0x8000000","records":[{
                "kind":"snapshot","id":"entry","entry_rva":"0x100","memory":[],
                "regs":{"sp":"0x3004000","lr":"0x8001001",(name):value}
            }]})
            .to_string(),
        )
        .expect("trace");
        let result = case(
            cartridge(&rom).image(),
            &[&[Trace(text(&trace)), Snapshot("entry")][..], overrides].concat(),
        )
        .expect("snapshot")
        .into_record();
        assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
        assert_eq!(result["entry"], json!([1, 0x08000100]));
        assert_eq!(result["final_regs"]["r0"], "0x2a", "{result}");
    }
}

#[test]
fn arm_and_thumb_tail_replay_checks_machine_destination() -> std::io::Result<()> {
    let f = Fixture::new(false);
    let rom = f.dir.join("tail.gba");
    let ir = f.dir.join("tail.ir");
    for (ctx, branch, leaf, entry) in [
        (0, 0xea00_0002u32, 0xe12f_ff1eu32, "0x08000100"),
        (1, 0xe006, 0x4770, "0x08000101"),
    ] {
        let mut image = vec![0; 0x114];
        image[0x100..0x104].copy_from_slice(&branch.to_le_bytes());
        image[0x110..].copy_from_slice(&leaf.to_le_bytes());
        fs::write(&rom, image)?;
        let body = format!(
            "// call-site bb0 0x8000100/ctx{ctx}\nfn @tail() -> () {{
            entry: call {ctx}:bv32, 0x8000110:bv32, done\n done: ret }}"
        );
        fs::write(&ir, &body)?;
        let args = [Entry(entry), Body(text(&ir))];
        assert_eq!(
            case(cartridge(&rom).image(), &args)
                .expect("tail")
                .into_record()["verdict"]["kind"],
            "Returned"
        );
        fs::write(&ir, body.replace("0x8000110", "0x8000114"))?;
        assert!(case(cartridge(&rom).image(), &args).is_err());
    }
    Ok(())
}

#[test]
fn arm_tail_replay_distinguishes_pc_writes_from_sequential_execution() -> std::io::Result<()> {
    let f = Fixture::new(false);
    let rom = f.dir.join("pc.gba");
    let ir = f.dir.join("pc.ir");
    let args = [Entry("0x08000100"), Body(text(&ir))];
    for (opcode, literal, target) in [
        (0xe59f_f000u32, 0x0800_0110u32, 0x0800_0110), // ldr pc,[pc]
        (0xe12f_ff1f, 0xe12f_ff1e, 0x0800_0108),       // bx pc
    ] {
        let mut image = vec![0; 0x114];
        image[0x100..0x104].copy_from_slice(&opcode.to_le_bytes());
        image[0x108..0x10c].copy_from_slice(&literal.to_le_bytes());
        image[0x110..].copy_from_slice(&0xe12f_ff1eu32.to_le_bytes());
        fs::write(&rom, &image)?;
        let body = format!(
            "// call-site bb0 0x8000100/ctx0\nfn @tail() -> () {{
            entry: call 0:bv32, {target:#x}:bv32, done\n done: ret }}"
        );
        fs::write(&ir, &body)?;
        assert_eq!(
            case(cartridge(&rom).image(), &args)
                .expect("tail")
                .into_record()["verdict"]["kind"],
            "Returned"
        );
        fs::write(&ir, body.replace(&format!("{target:#x}"), "0x8000104"))?;
        assert!(case(cartridge(&rom).image(), &args).is_err());
        image[0x100..0x104].copy_from_slice(&0xe1a0_0000u32.to_le_bytes()); // mov r0,r0
        fs::write(&rom, image)?;
        assert!(case(cartridge(&rom).image(), &args).is_err());
    }
    Ok(())
}
