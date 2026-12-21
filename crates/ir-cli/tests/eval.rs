use std::{fs, io::BufReader, path::{Path, PathBuf}};

use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
mod fixture;
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code, reason = "this integration test only needs the PE builder")]
mod pe_fixture;

struct Fixture { dir: PathBuf, elf: PathBuf, index: PathBuf }

impl Fixture {
    fn new(index: bool) -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..).map(|n| parent.join(format!("custom-ir-eval-{}-{n}", std::process::id())))
            .find(|path| match fs::create_dir(path) {
                Ok(()) => true,
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(err) => panic!("temporary directory: {err}"),
            }).expect("temporary directory");
        let fixture = Self { elf: dir.join("fixture.elf"), index: dir.join("fixture.index"), dir };
        fs::write(&fixture.elf, fixture::image()).expect("write ELF fixture");
        if index { fixture::build_index(text(&fixture.elf), text(&fixture.index)); }
        fixture
    }

    fn eval(&self, args: &[&str]) -> std::process::Output {
        fixture::invoke(&[&["eval", "--elf", text(&self.elf), "--format", "json"], args].concat())
    }

    fn checked(&self, args: &[&str]) -> Value {
        let run = self.eval(args);
        assert!(run.status.success(), "{args:?}: {}", String::from_utf8_lossy(&run.stderr));
        serde_json::from_slice(&run.stdout).expect("eval JSON")
    }

    fn rewrite_index(&self, edit: impl FnOnce(&mut ir_index::Index)) {
        let mut index = ir_index::Index::read(BufReader::new(fs::File::open(&self.index).expect("fixture index")))
            .expect("read fixture index");
        edit(&mut index);
        index.write(fs::File::create(&self.index).expect("rewrite fixture index")).expect("write fixture index");
    }
}

impl Drop for Fixture {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.dir); }
}

fn text(path: &Path) -> &str { path.to_str().expect("UTF-8 path") }

#[test]
fn elf_index_cannot_read_a_pointer_across_adjacent_sections() -> Result<(),Box<dyn std::error::Error>> {
    let fixture = Fixture::new(false);
    let warm = fixture.dir.join("replayed.index");
    let mut image = fixture::image();
    // call [rip + 0xffa]; ret, with a pointer to a catalog function.
    image[0x1000..0x1007].copy_from_slice(&[0xff,0x15,0xfa,0x0f,0,0,0xc3]);
    let target = 0x401140u64;
    image[0x2000..0x2008].copy_from_slice(&target.to_le_bytes());
    for split in [false,true] {
        if split {
            // The very same PT_LOAD now consists of two adjacent SHF_ALLOC
            // sections, neither containing the full eight-byte pointer.
            image[60] = 8;
            image[0x34a0..0x34a8].copy_from_slice(&4u64.to_le_bytes());
            image.copy_within(0x3480..0x34c0,0x35c0);
            for (field,n) in [(16,fixture::RODATA+4),(24,0x2004),(32,0x7c),(48,4)] {
                image[0x35c0+field..0x35c8+field].copy_from_slice(&n.to_le_bytes());
            }
        }
        fs::write(&fixture.elf,&image)?;
        for sat in [false,true] {
            let build = |path:&Path,reuse:bool| -> Result<Vec<u8>,Box<dyn std::error::Error>> {
                let mut args = vec!["inspect","--elf",text(&fixture.elf),"--index-all","--index-reusable","--index-out",text(path)];
                if sat { args.push("--index-sat-indirect"); }
                if reuse { args.extend(["--jobs","12","--reuse-index",text(&fixture.index)]); }
                let run = fixture::invoke(&args);
                assert!(run.status.success(),"{args:?}: {}",String::from_utf8_lossy(&run.stderr));
                Ok(fs::read(path)?)
            };
            let bytes = build(&fixture.index,false)?;
            assert_eq!(build(&warm,true)?,bytes);
            let index = ir_index::Index::read(bytes.as_slice())?;
            let f = index.functions.iter().find(|f| f.entry.1 == 0x401000).expect("caller");
            let sites = f.joined().indirect_sites.as_deref().expect("transfer inventory");
            assert_eq!(f.joined().calls.iter().any(|e| e.target.1 == target), !split,"sat={sat}: {sites:?}");
            if split {
                assert!(sites.iter().any(|s| s.kind == ir_index::SiteKind::ComputedCall
                    && s.completeness == ir_index::Completeness::Open && s.targets.is_empty()),"sat={sat}: {sites:?}");
            }
        }
    }
    Ok(())
}

fn export(fixture: &Fixture, entry: &str) -> PathBuf {
    let path = fixture.dir.join("root.ir");
    let run = fixture::invoke(&["inspect", "--elf", text(&fixture.elf), "--entry", entry, "--export-ir", text(&path)]);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    path
}

fn specialize(fixture: &Fixture, entry: &str, extra: &[&str]) -> PathBuf {
    let path = fixture.dir.join("residual.ir");
    let run = fixture::invoke(&[&["inspect", "--elf", text(&fixture.elf), "--entry", entry,
        "--specialize", "--format", "ir"], extra].concat());
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    fs::write(&path, run.stdout).expect("residual IR");
    path
}

#[test]
fn unbound_specialization_retains_the_pre_fault_register_snapshot() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // mov eax,42; mov eax,[rdi]; ret
    bytes[0x1370..0x1378].copy_from_slice(&[0xb8,42,0,0,0,0x8b,7,0xc3]);
    fs::write(&fixture.elf, bytes).expect("load fixture");
    let path = specialize(&fixture, "0x401370", &[]);
    let args = ["--entry","0x401370","--reg","rdi=0x900000"];
    let native = fixture.checked(&args);
    let replay = fixture.checked(&[&args[..], &["--ir", text(&path)]].concat());
    assert_eq!(native["verdict"]["kind"], "UnmappedRead");
    assert_eq!(native["final_regs"]["rax"], "0x2a");
    assert_eq!(replay["verdict"], native["verdict"]);
    assert_eq!(replay["final_regs"], native["final_regs"]);
}

#[test]
fn cached_undefined_flags_trap_at_the_read_even_when_dead() {
    let fixture = Fixture::new(false);
    for (code, pc, reg) in [
        // mul ecx; setp al; mov eax,7; ret
        (&[0xf7,0xe1,0x0f,0x9a,0xc0,0xb8,7,0,0,0,0xc3][..], 0x401372, "rcx=3"),
        // imul eax,edi; mov ebx,42; sete al; ret
        (&[0x0f,0xaf,0xc7,0xbb,42,0,0,0,0x0f,0x94,0xc0,0xc3][..], 0x401378, "rdi=3"),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1370..0x1370 + code.len()].copy_from_slice(code);
        fs::write(&fixture.elf, bytes).expect("status fixture");
        let args = ["--entry","0x401370","--reg","rax=2","--reg",reg];
        let native = fixture.checked(&args);
        assert_eq!(native["verdict"]["kind"], "Trapped");
        assert_eq!(native["verdict"]["pc"], json!([0, pc]));
        if pc == 0x401378 { assert_eq!(native["final_regs"]["rbx"], "0x2a"); }
        for extra in [&[][..], &["--closed-image","--inline-leaves","--saturate"]] {
            let path = specialize(&fixture, "0x401370", extra);
            let replay = fixture.checked(&[&args[..], &["--ir", text(&path)]].concat());
            assert_eq!(replay["verdict"], native["verdict"]);
            assert_eq!(replay["final_regs"], native["final_regs"]);
        }
    }
}

#[test]
fn uncached_register_fault_observes_prior_commits_at_the_read_pc() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // mov r10d,42; mov eax,edi; ret
    bytes[0x1370..0x1379].copy_from_slice(&[0x41,0xba,42,0,0,0,0x89,0xf8,0xc3]);
    fs::write(&fixture.elf, bytes).expect("register fault fixture");
    let native = fixture.checked(&["--entry","0x401370"]);
    assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
    assert_eq!(native["verdict"]["pc"], json!([0, 0x401376]));
    assert_eq!(native["final_regs"]["r10"], "0x2a");
    for extra in [&["--closed-image"][..], &["--closed-image","--inline-leaves","--saturate"]] {
        let path = specialize(&fixture, "0x401370", extra);
        let replay = fixture.checked(&["--entry","0x401370","--ir",text(&path)]);
        assert_eq!(replay["verdict"], native["verdict"]);
        assert_eq!(replay["final_regs"], native["final_regs"]);
    }
}

#[test]
fn zeroing_idioms_have_no_register_input_but_prior_reads_still_fault() {
    let fixture = Fixture::new(false);
    for (prefix, verdict) in [(&[][..], "Returned"), (&[0x89,0xf8][..], "UnmodeledEvent")] {
        // [mov eax,edi;] pxor xmm0,xmm0; xor edi,edi; mov eax,edi; ret
        let code = [prefix, &[0x66,0x0f,0xef,0xc0,0x31,0xff,0x89,0xf8,0xc3]].concat();
        let mut bytes = fixture::image();
        bytes[0x1370..0x1370 + code.len()].copy_from_slice(&code);
        fs::write(&fixture.elf, bytes).expect("zeroing fixture");
        let native = fixture.checked(&["--entry","0x401370"]);
        assert_eq!(native["verdict"]["kind"], verdict);
        let path = specialize(&fixture, "0x401370", &["--closed-image","--inline-leaves","--saturate"]);
        let replay = fixture.checked(&["--entry","0x401370","--ir",text(&path)]);
        assert_eq!(replay["verdict"], native["verdict"]);
        assert_eq!(replay["final_regs"], native["final_regs"]);
    }
}

#[test]
fn precise_joins_do_not_speculate_unbound_registers() {
    let fixture = Fixture::new(false);
    for (code, reg) in [
        // test edi,edi; jz join; mov edx,7; join: mov eax,edx; ret
        (&[0x85,0xff,0x74,5,0xba,7,0,0,0,0x89,0xd0,0xc3][..], "rdi=1"),
        // test rdi,rdi; jz early; cmp edi,1; je join; mov edx,7;
        // join: mov eax,edx; ret; early: mov eax,7; ret
        (&[0x48,0x85,0xff,0x74,13,0x83,0xff,1,0x74,5,0xba,7,0,0,0,0x89,0xd0,0xc3,0xb8,7,0,0,0,0xc3][..], "rdi=0"),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1390..0x1390 + code.len()].copy_from_slice(code);
        fs::write(&fixture.elf, bytes).expect("join fixture");
        let args = ["--entry","0x401390","--reg",reg];
        let native = fixture.checked(&args);
        assert_eq!(native["verdict"]["kind"], "Returned", "{native}");
        assert_eq!(native["final_regs"]["rax"], "0x7");
        for extra in [&[][..], &["--closed-image"]] {
            let path = specialize(&fixture, "0x401390", extra);
            let replay = fixture.checked(&[&args[..], &["--ir", text(&path)]].concat());
            assert_eq!(replay["verdict"], native["verdict"]);
            assert_eq!(replay["final_regs"], native["final_regs"]);
        }
    }
}

#[test]
fn leaf_cannot_fold_an_opaque_spill_into_a_register_copy() {
    let fixture = Fixture::new(false);
    for (prefix, leaf) in [
        // push rbx; mov ecx,0; mov esi,0. Reload into rcx; lea rax,[rcx+rsi].
        (&[0x53,0xb9,0,0,0,0,0xbe,0,0,0,0][..], [0x48,0x8b,0x4c,0x24,8,0x48,0x8d,4,0x31,0xc3]),
        // mov r10d,0; mov ecx,0; push rbx. Reload into r10; lea rax,[r10+rcx].
        (&[0x41,0xba,0,0,0,0,0xb9,0,0,0,0,0x53][..], [0x4c,0x8b,0x54,0x24,8,0x49,0x8d,4,0x0a,0xc3]),
    ] {
        let mut bytes = fixture::image();
        let call = 0x1390 + prefix.len();
        bytes[0x1390..call].copy_from_slice(prefix);
        bytes[call] = 0xe8;
        bytes[call+1..call+5].copy_from_slice(&(0x1150 - (call + 5) as i32).to_le_bytes());
        bytes[call+5..call+12].copy_from_slice(&[0x5b,0xb8,7,0,0,0,0xc3]);
        bytes[0x1150..0x115a].copy_from_slice(&leaf);
        fs::write(&fixture.elf, bytes).expect("opaque spill fixture");
        let native = fixture.checked(&["--entry","0x401390"]);
        assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
        assert_eq!(native["verdict"]["pc"], json!([0, 0x401155]));
        for extra in [&["--closed-image","--inline-leaves"][..], &["--closed-image","--inline-leaves","--saturate"]] {
            let path = specialize(&fixture, "0x401390", extra);
            let replay = fixture.checked(&["--entry","0x401390","--ir",text(&path)]);
            assert_eq!(replay["verdict"], native["verdict"]);
            assert_eq!(replay["final_regs"], native["final_regs"]);
        }
    }
}

#[test]
fn leaf_copy_to_scratch_register_keeps_callers_opaque_use_fault() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // call 401180; xor r10,rbx; ret. The leaf copies RBX to R10.
    bytes[0x1370..0x1379].copy_from_slice(&[0xe8,0x0b,0xfe,0xff,0xff,0x49,0x31,0xda,0xc3]);
    bytes[0x1180..0x1184].copy_from_slice(&[0x49,0x89,0xda,0xc3]);
    fs::write(&fixture.elf, bytes).expect("scratch copy fixture");
    let native = fixture.checked(&["--entry","0x401370"]);
    assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
    assert_eq!(native["verdict"]["pc"], json!([0, 0x401375]));
    for extra in [&["--closed-image","--inline-leaves"][..], &["--closed-image","--inline-leaves","--saturate"]] {
        let path = specialize(&fixture, "0x401370", extra);
        let replay = fixture.checked(&["--entry","0x401370","--ir",text(&path)]);
        assert_eq!(replay["verdict"], native["verdict"]);
        assert_eq!(replay["final_regs"], native["final_regs"]);
    }
}

#[test]
fn leaf_identity_cleanup_cannot_elide_an_opaque_use() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // mov ecx,0; call 401150; mov eax,7; ret
    bytes[0x1370..0x1380].copy_from_slice(&[0xb9,0,0,0,0,0xe8,0xd6,0xfd,0xff,0xff,0xb8,7,0,0,0,0xc3]);
    // lea rax,[rbx+rcx]; ret
    bytes[0x1150..0x1155].copy_from_slice(&[0x48,0x8d,0x04,0x0b,0xc3]);
    fs::write(&fixture.elf, bytes).expect("opaque arithmetic fixture");
    let native = fixture.checked(&["--entry","0x401370"]);
    assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
    assert_eq!(native["verdict"]["pc"], json!([0, 0x401150]));
    for extra in [&["--closed-image","--inline-leaves"][..], &["--closed-image","--inline-leaves","--saturate"]] {
        let path = specialize(&fixture, "0x401370", extra);
        let replay = fixture.checked(&["--entry","0x401370","--ir",text(&path)]);
        assert_eq!(replay["verdict"], native["verdict"]);
        assert_eq!(replay["final_regs"], native["final_regs"]);
    }
}

#[test]
fn leaf_return_observes_opaque_results_before_caller_overwrites_them() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    for (caller, leaf, pc) in [
        // call 401180; mov eax,7; ret. The leaf copies RBX to RAX.
        (&[0xe8,0x0b,0xfe,0xff,0xff,0xb8,7,0,0,0,0xc3][..], &[0x48,0x89,0xd8,0xc3][..], 0x401183),
        // The same opaque result is already in RAX at the call.
        (&[0x48,0x89,0xd8,0xe8,8,0xfe,0xff,0xff,0xb8,7,0,0,0,0xc3][..], &[0xc3][..], 0x401180),
    ] {
        bytes[0x1180..0x1180 + leaf.len()].copy_from_slice(leaf);
        bytes[0x1370..0x1370 + caller.len()].copy_from_slice(caller);
        fs::write(&fixture.elf, &bytes).expect("opaque result fixture");
        let path = specialize(&fixture, "0x401370", &["--closed-image","--inline-leaves"]);
        let native = fixture.checked(&["--entry","0x401370"]);
        assert_eq!(native["verdict"]["kind"], "UnmodeledEvent");
        assert_eq!(native["verdict"]["pc"], json!([0, pc]));
        let replay = fixture.checked(&["--entry","0x401370","--ir",text(&path)]);
        assert_eq!(replay["verdict"], native["verdict"]);
        assert_eq!(replay["final_regs"], native["final_regs"]);
    }
}

#[test]
fn diagnostic_sites_are_typed_and_cannot_authorize_calls() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("fp.ir");
    let args = ["--entry","0x401370","--ir",text(&path)];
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
    for bad in [fp.replace("fp-site", "input-site"), fp.replace("/ctx0", "/ctx1"), "// input-site bb0 0x401372/ctx0
fn @root() -> () { entry: call 0:bv32, 0x401140:bv64, next
    next: ret }".to_owned()] {
        fs::write(&path, bad).expect("invalid site");
        assert!(!fixture.eval(&args).status.success());
    }
}

#[test]
fn unverified_bytes_in_a_leaf_prevent_both_summary_and_splice() {
    let fixture = Fixture::new(false);
    for offset in [0, 1] {
        let mut bytes = fixture::relro_with_external_function();
        bytes[16] = 2; // ET_EXEC
        bytes[0x2300..0x2308].copy_from_slice(&(0x401180u64 + offset).to_le_bytes());
        bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // IRELATIVE inside mov rax,rdi
        bytes[0x1370..0x1376].copy_from_slice(&[0xe8,0x0b,0xfe,0xff,0xff,0xc3]);
        fs::write(&fixture.elf, bytes).expect("relocated leaf");
        let path = specialize(&fixture, "0x401370", &["--closed-image","--inline-leaves"]);
        let ir = fs::read_to_string(&path).expect("residual");
        assert!(ir.contains("summarized_calls=0") && ir.contains("    call "), "{ir}");
        let native = fixture.checked(&["--entry","0x401370"]);
        let replay = fixture.checked(&["--entry","0x401370","--ir",text(&path)]);
        assert_eq!(replay["verdict"], native["verdict"]);
        assert_eq!(replay["verdict"]["pc"], json!([0,0x401180]), "{replay}");
    }
}

#[test]
fn joined_status_keeps_path_specific_validity_across_inline_blocks() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("join.ir");
    fs::write(&path, "fn @join() -> () {
      entry:
        %x:bv64 = read_reg[7, bv64]
        %choose:bv1 = eq %x, 0:bv64
        %flags:bv16 = read_input[0, bv16]
        %undefined:bv1 = extract[6, bv1] %flags
        br_if %choose, forward(%undefined), join(1:bv1)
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
    }").expect("inline status join");
    let replay = |reg| fixture.checked(&["--entry","0x401370","--ir",text(&path),"--reg",reg,"--input","0=0"]);
    let defined = replay("rdi=1");
    assert_eq!(defined["verdict"]["kind"], "Returned", "{defined}");
    assert_eq!(defined["final_regs"]["rax"], "0x1");
    let undefined = replay("rdi=0");
    assert_eq!(undefined["verdict"]["kind"], "Trapped", "{undefined}");
    assert!(undefined["final_regs"]["zf"].is_null());

    // Stop immediately before/after atomic publication. There is no
    // intermediate step at which the undefined carrier can be observed.
    for (fuel, zf) in [("9", json!("0x1")), ("10", Value::Null)] {
        let stopped = fixture.checked(&["--entry","0x401370","--ir",text(&path),"--reg","rdi=0",
            "--reg","zf=1","--input","0=0","--max-steps",fuel]);
        assert_eq!(stopped["verdict"]["kind"], "StepLimit", "{stopped}");
        assert_eq!(stopped["final_regs"]["zf"], zf, "{stopped}");
    }
}

#[test]
fn unsupported_status_expression_cannot_disable_validity_checks() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("unsupported.ir");
    fs::write(&path, "fn @status() -> () {
        entry:
          %flags:bv16 = read_input[0, bv16]
          %undefined:bv1 = extract[6, bv1] %flags
          %extra:bv1 = xor %undefined, 1:bv1
          write_reg[20, bv1] %undefined
          %zf:bv1 = read_reg[20, bv1]
          ret
    }").expect("inline status expression");
    let report = fixture.checked(&["--entry","0x401370","--ir",text(&path),"--input","0=0"]);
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
    let report = fixture.checked(&["--entry", "0x401370", "--reg", "rcx=0"]);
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
        0xd3, 0xe0,                   // shl eax, cl
        0x0f, 0x90, 0xc0,             // seto al
        0x0f, 0xb6, 0xc0,             // movzx eax, al
        0xc3,                         // ret
    ]);
    // Root at 0x401370: call 0x401280; ret
    bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0x0b, 0xff, 0xff, 0xff, 0xc3]);
    fs::write(&fixture.elf, bytes).expect("write shift-of fixture");
    let one = fixture.checked(&["--entry", "0x401280", "--reg", "rcx=1"]);
    assert_eq!(one["verdict"]["kind"], "Returned", "{one}");
    assert_eq!(one["final_regs"]["rax"], "0x1", "{one}");

    let two = fixture.checked(&["--entry", "0x401280", "--reg", "rcx=2"]);
    assert_eq!(two["verdict"]["kind"], "Trapped", "{two}");
    assert_eq!(two["verdict"]["reason"], "Unimplemented", "{two}");

    // Exported root calling the native shift leaf runs cleanly at rcx=1 without `--input`.
    let root_ir = export(&fixture, "0x401370");
    let nested = fixture.checked(&["--entry", "0x401370", "--ir", text(&root_ir), "--reg", "rcx=1"]);
    assert_eq!(nested["verdict"]["kind"], "Returned", "{nested}");
    assert_eq!(nested["final_regs"]["rax"], "0x1", "{nested}");
}

#[test]
fn undefined_flag_round_trip_through_gpr_traps_even_with_input_binding() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("gpr_roundtrip.ir");
    fs::write(&path, "fn @roundtrip() -> () {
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
    }").expect("gpr roundtrip IR");
    let report = fixture.checked(&["--entry", "0x401370", "--ir", text(&path), "--input", "0=0x40"]);
    assert_eq!(report["verdict"]["kind"], "Trapped", "{report}");
    assert_eq!(report["verdict"]["reason"], "Unimplemented", "{report}");
}

#[test]
fn joined_arithmetic_flag_preserves_defined_arm_and_traps_undefined_arm() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("join_xor.ir");
    fs::write(&path, "fn @join_xor() -> () {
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
    }").expect("join_xor IR");
    let defined = fixture.checked(&["--entry", "0x401370", "--ir", text(&path), "--reg", "rdi=1"]);
    assert_eq!(defined["verdict"]["kind"], "Returned", "{defined}");
    assert_eq!(defined["final_regs"]["rax"], "0x0", "{defined}");
    let undef = fixture.checked(&["--entry", "0x401370", "--ir", text(&path), "--reg", "rdi=0", "--input", "0=0"]);
    assert_eq!(undef["verdict"]["kind"], "Trapped", "{undef}");
    assert_eq!(undef["verdict"]["reason"], "Unimplemented", "{undef}");
}

#[test]
fn dead_total_division_on_undefined_flags_does_not_trap() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("dead_udiv.ir");
    fs::write(&path, "fn @dead_udiv() -> () {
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
    }").expect("dead udiv IR");
    let report = fixture.checked(&["--entry", "0x401370", "--ir", text(&path)]);
    assert_eq!(report["verdict"]["kind"], "Returned", "{report}");
    assert_eq!(report["final_regs"]["rax"], "0x7", "{report}");
}

#[test]
fn root_input_binding_does_not_leak_into_native_callee() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // Native leaf at 0x401280: bsf eax, ecx; ret (reads UNDEFINED_RESULT input 1 on ecx == 0).
    bytes[0x1280..0x1284].copy_from_slice(&[0x0f, 0xbc, 0xc1, 0xc3]);
    // Root at 0x401370: call 0x401280; ret
    bytes[0x1370..0x1376].copy_from_slice(&[0xe8, 0x0b, 0xff, 0xff, 0xff, 0xc3]);
    fs::write(&fixture.elf, bytes).expect("write bsf fixture");
    let exported = fs::read_to_string(export(&fixture, "0x401370")).expect("read exported IR");
    // Inject a dead read_input[1, bv64] right before `call` (preserving earlier mem-site indices).
    let patched = exported.replacen("    call ", "    %unused_in: bv64 = read_input[1, bv64]\n    call ", 1);
    let path = fixture.dir.join("root_leak.ir");
    fs::write(&path, patched).expect("write root leak IR");
    let report = fixture.checked(&["--entry", "0x401370", "--ir", text(&path), "--reg", "rcx=0", "--input", "1=0x123"]);
    assert_eq!(report["verdict"]["kind"], "UnmodeledEvent", "{report}");

    let path = specialize(&fixture, "0x401370", &["--closed-image","--inline-leaves"]);
    let args = ["--entry","0x401370","--ir",text(&path),"--reg","rcx=0"];
    assert_eq!(fixture.checked(&args)["verdict"], report["verdict"]);
    let injected = fixture.eval(&[&args[..], &["--input","1=0x123"]].concat());
    assert!(!injected.status.success() && String::from_utf8_lossy(&injected.stderr).contains("unknown root input"));

    let path = specialize(&fixture, "0x401280", &["--closed-image"]);
    let native = fixture.checked(&["--entry","0x401280","--reg","rcx=0"]);
    let replay = fixture.checked(&["--entry","0x401280","--reg","rcx=0","--ir",text(&path)]);
    assert_eq!(replay["verdict"], native["verdict"]);
    assert_eq!(replay["verdict"]["pc"], json!([0,0x401280]));
}

#[test]
fn inline_and_native_frames_share_status_validity_in_both_directions() {
    for (redefine, intervening_write) in [(true, false), (false, false), (false, true)] {
        let fixture = Fixture::new(false);
        let mut bytes = fixture::image();
        // The first native leaf invalidates ZF. Either redefine it in
        // the root and read it in another leaf, or read it immediately.
        bytes[0x1280..0x1284].copy_from_slice(&[0x0f,0xaf,0xc7,0xc3]); // imul eax,edi; ret
        let read = [0x0f,0x94,0xc0,0x0f,0xb6,0xc0,0xc3]; // sete al; movzx eax,al; ret
        bytes[0x1150..0x1157].copy_from_slice(&read);
        bytes[0x1370..0x1377].copy_from_slice(&[0x39,0xff,0xe8,0x09,0xff,0xff,0xff]); // cmp edi,edi; call 401280
        if redefine {
            bytes[0x1377..0x137f].copy_from_slice(&[0x39,0xff,0xe8,0xd2,0xfd,0xff,0xff,0xc3]); // cmp edi,edi; call 401150; ret
        } else if intervening_write {
            bytes[0x1377..0x137c].copy_from_slice(&[0xbb,42,0,0,0]); // mov ebx,42
            bytes[0x137c..0x1383].copy_from_slice(&read);
        } else {
            bytes[0x1377..0x137e].copy_from_slice(&read);
        }
        fs::write(&fixture.elf, bytes).expect("status fixture");
        let path = export(&fixture, "0x401370");
        let args = ["--entry","0x401370","--reg","rax=3","--reg","rdi=2"];
        let native = fixture.checked(&args);
        let inline = fixture.checked(&[&args[..], &["--ir", text(&path)]].concat());
        assert_eq!(native["verdict"]["kind"], inline["verdict"]["kind"], "{native} / {inline}");
        if redefine {
            assert_eq!(inline["verdict"]["kind"], "Returned", "{inline}");
            assert_eq!(inline["final_regs"]["rax"], "0x1");
        } else {
            assert_eq!(inline["verdict"]["kind"], "Trapped", "{inline}");
            let path = specialize(&fixture, "0x401370", &["--closed-image","--inline-leaves","--saturate"]);
            let replay = fixture.checked(&[&args[..], &["--ir", text(&path)]].concat());
            assert_eq!(replay["verdict"], native["verdict"]);
            let pc = if intervening_write { 0x40137c } else { 0x401377 };
            assert_eq!(replay["verdict"]["pc"], json!([0,pc]));
            assert_eq!(replay["final_regs"], native["final_regs"]);
        }
    }
}

#[test]
fn inline_resume_uses_only_this_calls_decoded_fallthrough() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    for at in [0x1370usize, 0x1375, 0x137a] {
        bytes[at] = 0xe8;
        bytes[at+1..at+5].copy_from_slice(&(0x1140 - (at + 5) as i32).to_le_bytes());
    }
    fs::write(&fixture.elf, bytes).expect("call fixture");
    let path = fixture.dir.join("calls.ir");
    let args = ["--entry","0x401370","--ir",text(&path)];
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
    assert!(!missing.status.success() && String::from_utf8_lossy(&missing.stderr).contains("missing call-site"));
    for (a, stop) in [(0x40137a, 0x40137a), (0x401370, 0x401375)] {
        fs::write(&path, format!("// call-site bb0 {a:#x}/ctx0\n{ir}")).expect("annotated calls");
        let run = fixture.checked(&args);
        assert_eq!(run["verdict"]["kind"], "UnmodeledEvent", "{run}");
        assert_eq!(run["verdict"]["pc"], json!([0, stop]), "{run}");
        assert!(run["verdict"]["detail"].as_str().is_some_and(|s| s.contains("return pointer")), "{run}");
    }
}

#[test]
fn inline_call_metadata_requires_verified_loader_bytes() {
    let fixture = Fixture::new(false);
    let path = fixture.dir.join("relocated.ir");
    fs::write(&path, "// call-site bb0 0x4010c0/ctx0
fn @root() -> () {
  bb0:
    call 0:bv32, 0x401140:bv64, bb1
  bb1:
    indirect_jump 0:bv32, 0:bv64
}").expect("inline root");
    for offset in [0, 1] {
        let mut bytes = fixture::relro_with_external_function();
        bytes[0x2300..0x2308].copy_from_slice(&(fixture::DECRYPT + offset).to_le_bytes());
        bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // R_X86_64_IRELATIVE
        bytes[0x10c0..0x10c5].copy_from_slice(&[0xe8,0x7b,0,0,0]);
        fs::write(&fixture.elf, bytes).expect("relocated call");
        let run = fixture.eval(&["--base","0","--entry","0x4010c0","--ir",text(&path)]);
        let error = String::from_utf8_lossy(&run.stderr);
        assert!(!run.status.success() && error.contains("unverified loader bytes"), "{error}");
    }
}

#[test]
fn dynamic_jump_cannot_authorize_an_arbitrary_tail() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    bytes[0x1370..0x1372].copy_from_slice(&[0xff,0xe0]); // jmp rax
    fs::write(&fixture.elf,bytes).expect("fixture");
    let ir = fixture.dir.join("dynamic.ir");
    fs::write(&ir,"// call-site bb0 0x401370/ctx0\nfn @tail() -> () { entry: call 0:bv32, 0x401180:bv64, next\n next: ret }").expect("ir");
    let out = fixture.eval(&["--entry","0x401370","--reg","rax=0x401140","--ir",text(&ir)]);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("matching tail jump"),"{out:?}");
}

#[test]
fn exported_tail_call_reuses_the_callers_return_boundary() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    bytes[0x1370..0x1375].copy_from_slice(&[0xe9,0x0b,0xfe,0xff,0xff]); // jmp 401180
    fs::write(&fixture.elf, &bytes).expect("tail fixture");
    let path = export(&fixture, "0x401370");
    let ir = fs::read_to_string(&path).expect("linked tail");
    assert!(ir.contains("call 0:bv32"), "{ir}");
    let args = ["--entry","0x401370","--reg","rdi=79"];
    let native = fixture.checked(&args);
    let inline = fixture.checked(&[&args[..], &["--ir", text(&path)]].concat());
    assert_eq!(inline["verdict"]["kind"], "Returned", "{inline}");
    assert_eq!(inline["final_regs"]["rax"], "0x4f");
    assert_eq!(inline["final_regs"]["rsp"], native["final_regs"]["rsp"]);
    bytes[0x1371] = 0x0c; // Same instruction, different target.
    fs::write(&fixture.elf, bytes).expect("other tail");
    let run = fixture.eval(&["--entry","0x401370","--ir",text(&path)]);
    assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains("matching tail jump"));
}

#[test]
fn replay_accepts_shared_tail_continuations_only_for_identical_sources() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    // Two distinct jumps to the same entry.
    bytes[0x1370..0x137a].copy_from_slice(&[0xe9,0x0b,0xfe,0xff,0xff,0xe9,0x06,0xfe,0xff,0xff]);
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
        let result = fixture.checked(&["--entry","0x401370","--ir",text(&path),"--reg",input]);
        assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
        assert_eq!(result["final_regs"]["rax"], value);
    }
    fs::write(&path, format!("// call-site bb2 0x401375/ctx0\n{root}")).expect("conflicting sites");
    let run = fixture.eval(&["--entry","0x401370","--ir",text(&path),"--reg","rdi=42"]);
    assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains("ambiguous tail continuation"));
}

#[test]
fn computed_tail_from_an_unnamed_entry_stops_at_a_known_function() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    bytes[0x13a0..0x13a7].copy_from_slice(&[0xb8,0x80,0x11,0x40,0,0xff,0xe0]);
    fs::write(&fixture.elf, bytes).expect("tail image");
    let path = export(&fixture, "0x4013a0");
    assert!(fs::read_to_string(&path).expect("export").contains("call 0:bv32"));
    let replay = fixture.checked(&["--entry","0x4013a0","--reg","rdi=79","--ir",text(&path)]);
    assert_eq!(replay["verdict"]["kind"], "Returned", "{replay}");
    assert_eq!(replay["final_regs"]["rax"], "0x4f");
}

#[test]
fn exported_conditional_and_computed_tails_preserve_the_return_boundary() {
    for code in [
        &[0x85,0xff,0x0f,0x85,0x08,0xfe,0xff,0xff,0xb8,7,0,0,0,0xc3][..], // test edi,edi; jne 401180; return 7
        &[0xb8,0x80,0x11,0x40,0,0xff,0xe0], // mov eax,401180; jmp rax
        &[0xff,0x25,0xca,0x0c,0,0], // jmp [402040]
    ] {
        let fixture = Fixture::new(false);
        let mut bytes = fixture::image();
        bytes[0x1370..0x1370+code.len()].copy_from_slice(code);
        bytes[0x2040..0x2048].copy_from_slice(&0x401180u64.to_le_bytes());
        fs::write(&fixture.elf, bytes).expect("tail image");
        let path = export(&fixture, "0x401370");
        let ir = fs::read_to_string(&path).expect("exported tail");
        assert!(ir.contains("call 0:bv32"), "{ir}");
        let args = ["--entry","0x401370","--reg","rdi=79"];
        let native = fixture.checked(&args);
        let inline = fixture.checked(&[&args[..], &["--ir",text(&path)]].concat());
        assert_eq!(inline["verdict"]["kind"], "Returned", "{inline}");
        assert_eq!(inline["final_regs"]["rax"], "0x4f");
        assert_eq!(inline["final_regs"]["rsp"], native["final_regs"]["rsp"]);
    }
}

#[test]
fn trap_operation_and_terminator_retain_the_instruction_pc() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    bytes[0x1370..0x1373].copy_from_slice(&[0x90,0x0f,0x0b]); // nop; ud2
    fs::write(&fixture.elf, bytes).expect("trap image");
    let path = export(&fixture, "0x401370");
    let native = fixture.checked(&["--entry","0x401370"]);
    assert_eq!(native["verdict"]["kind"], "Trapped");
    assert_eq!(native["verdict"]["pc"], json!([0, 0x401371]));
    let replay = || fixture.checked(&["--entry","0x401370","--ir",text(&path)]);
    assert_eq!(replay()["verdict"], native["verdict"]);
    // A trap event stops execution before its paired exit. Exercise the
    // exit independently as well, including its exported source location.
    let ir = fs::read_to_string(&path).expect("exported trap");
    let exit_only = ir.lines().filter(|line| !line.trim_start().starts_with("trap[")
        && !(line.starts_with("// trap-site bb") && line.contains(':'))).collect::<Vec<_>>().join("\n");
    fs::write(&path, exit_only).expect("trap terminator");
    assert_eq!(replay()["verdict"], native["verdict"]);
}

#[test]
fn thumb_eval_preserves_opaque_callee_saved_spills_but_rejects_data_use() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("spill.gba");
    let mut image = vec![0; 0xc0];
    for (offset, words) in [
        (0xc0, [0xb510u16, 0x3001, 0xbd10]), // push {r4,lr}; adds r0,#1; pop {r4,pc}
        (0xd0, [0x1900, 0x4770, 0]),       // adds r0,r0,r4; bx lr
        (0xf0, [0x6820, 0x4770, 0]),       // ldr r0,[r4]; bx lr
        (0x100, [0x2c00, 0xd000, 0x4770]), // cmp r4,#0; beq ...; bx lr
        (0x110, [0x1c08, 0x4770, 0]),      // adds r0,r1,#0; bx lr
    ] {
        image.resize(offset, 0);
        image.extend(words.into_iter().flat_map(u16::to_le_bytes));
    }
    image[0xe0..0xe8].copy_from_slice(&[0x04, 0x00, 0xa0, 0xe1, 0x1e, 0xff, 0x2f, 0xe1]); // ARM mov r0,r4; bx lr
    fs::write(&rom, image).expect("opaque ROM fixture");
    let eval = |entry| {
        let run = fixture::invoke(&["eval", "--real", text(&rom), "--entry", entry, "--reg", "r0=25", "--format", "json"]);
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        serde_json::from_slice::<Value>(&run.stdout).expect("eval verdict")
    };
    let restored = eval("0x080000c1");
    assert_eq!(restored, eval("0x080000c0/ctx1"));
    for (entry, message) in [("0x08000101/ctx0", "conflicting instruction context"),
        ("0x080000c0/ctx+1", "invalid function coordinate"), ("10000000000000000", "invalid function coordinate")] {
        let run = fixture::invoke(&["eval", "--real", text(&rom), "--entry", entry]);
        assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains(message), "{run:?}");
    }
    assert_eq!(restored["verdict"]["kind"], "Returned", "{restored}");
    assert_eq!(restored["final_regs"]["r0"], "0x1a", "{restored}");
    assert!(restored["final_regs"]["r4"].is_null(), "{restored}");
    for entry in ["0x080000d1", "0x080000e0", "0x080000f1", "0x08000101"] {
        let rejected = eval(entry);
        assert_eq!(rejected["verdict"]["kind"], "UnmodeledEvent", "{rejected}");
        assert!(rejected["verdict"]["detail"].as_str().is_some_and(|s| s.contains("--reg r4=")), "{rejected}");
    }
    let undeclared = eval("0x08000111");
    assert_eq!(undeclared["verdict"]["kind"], "UnmodeledEvent");
    assert!(undeclared["verdict"]["detail"].as_str().is_some_and(|s| s.contains("r1")), "{undeclared}");
}

#[test]
fn thumb_rom_load_and_paired_call_replay_from_the_first_halfword() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("paired.gba");
    let ir = fixture.dir.join("paired.ir");
    let mut image = vec![0; 0x100];
    // push {r4,lr}; ldr r0,[r0]; bl +8; pop {r4,pc}; ...; adds r0,#1; bx lr
    image.extend([0xb510u16,0x6800,0xf000,0xf804,0xbd10,0,0,0,0x3001,0x4770,0x5678,0x1234]
        .into_iter().flat_map(u16::to_le_bytes));
    fs::write(&rom, image).expect("cartridge");
    let residual = fixture::invoke(&["inspect","--rom",text(&rom),"--thumb","--entry","08000100",
        "--specialize","r0=0x08000114","--closed-image","--format","ir"]);
    assert!(residual.status.success(), "{}", String::from_utf8_lossy(&residual.stderr));
    assert!(String::from_utf8_lossy(&residual.stdout).contains("pruned_reads=1"));
    let body = String::from_utf8_lossy(&residual.stdout);
    assert!(body.contains("summarized_calls=1") && body.contains("0x8000104/ctx1"), "{body}");
    fs::write(&ir, residual.stdout).expect("specialized IR");
    let run = |extra: &[&str]| {
        let args = ["eval","--real",text(&rom),"--entry","0x08000101","--reg","r0=0x08000114","--format","json"];
        let result = fixture::invoke(&[&args[..], extra].concat());
        assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
        serde_json::from_slice::<Value>(&result.stdout).expect("verdict")
    };
    let native = run(&[]);
    let replay = run(&["--ir", text(&ir)]);
    assert_eq!(native["verdict"]["kind"], "Returned", "{native}");
    assert_eq!(native["final_regs"]["r0"], "0x12345679");
    assert_eq!(replay["verdict"], native["verdict"]);
    assert_eq!(replay["final_regs"], native["final_regs"]);
}

#[test]
fn inspecting_thumb_sp_reports_opaque_spill_omissions_in_json_and_text() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("inspect-spill.gba");
    let mut image = vec![0; 0xc0];
    image.extend([0xb510u16, 0xbd10].into_iter().flat_map(u16::to_le_bytes)); // push {r4,lr}; pop {r4,pc}
    fs::write(&rom, image).expect("opaque ROM fixture");
    let eval = |format| {
        let args = ["eval", "--real", text(&rom), "--entry", "0x080000c1",
            "--stop-at", "0x080000c2", "--inspect-mem", "sp:8", "--format", format];
        let run = fixture::invoke(&args);
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        run.stdout
    };
    let run: Value = serde_json::from_slice(&eval("json")).expect("eval JSON");
    assert_eq!(run["verdict"]["kind"], "StoppedAtPc", "{run}");
    let memory = &run["inspected_memory"][0];
    let address = memory["address"].as_u64().expect("concrete inspection address");
    assert_eq!(run["final_regs"]["sp"], format!("{address:#x}"));
    assert_eq!(*memory, json!({"register":"sp", "address":address, "requested_length":8,
        "length":0, "truncated":true, "stopped_at_uninitialized_byte":true,
        "preview":{"hex":"", "utf8":null, "utf16le":null}}));

    let output = String::from_utf8(eval("text")).expect("eval text");
    let inspection = output.lines().find(|line| line.starts_with("inspected_memory:")).expect("memory inspection");
    for field in [r#""truncated":true"#, r#""stopped_at_uninitialized_byte":true"#, r#""hex":"""#] {
        assert!(inspection.contains(field), "{inspection}");
    }
}

#[test]
fn win64_restores_opaque_rbx_from_register_home_area() {
    use pe_fixture::{CODE, ENTRY_RVA, IMAGE_BASE, PeBuilder};

    let fixture = Fixture::new(false);
    let exe = fixture.dir.join("home-spill.exe");
    let mut pe = PeBuilder::new(false);
    pe.entry = ENTRY_RVA;
    pe.section(".text", ENTRY_RVA, 0x200, CODE, vec![
        0x48, 0x89, 0x5c, 0x24, 0x08, // mov [rsp+8], rbx
        0xbb, 17, 0, 0, 0,           // mov ebx, 17
        0x48, 0x8b, 0x5c, 0x24, 0x08, // mov rbx, [rsp+8]
        0xb8, 42, 0, 0, 0,           // mov eax, 42
        0xc3,                        // ret
    ]);
    fs::write(&exe, pe.build()).expect("Win64 home spill fixture");
    let entry = IMAGE_BASE + u64::from(ENTRY_RVA);
    let eval = |extra: &[&str]| {
        let run = fixture::invoke(&[&["eval", "--pe", text(&exe), "--entry", &format!("{entry:#x}"),
            "--format", "json"][..], extra].concat());
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        serde_json::from_slice::<Value>(&run.stdout).expect("eval JSON")
    };
    let run = eval(&[]);
    assert_eq!(run["contracts"]["abi"], "win64");
    assert_eq!(run["verdict"]["kind"], "Returned", "{run}");
    assert_eq!(run["final_regs"]["rax"], "0x2a");
    assert!(run["final_regs"]["rbx"].is_null(), "{run}");

    let stopped = eval(&["--stop-at", &format!("{:#x}", entry + 5), "--inspect-mem", "rsp:16"]);
    assert_eq!(stopped["verdict"]["kind"], "StoppedAtPc", "{stopped}");
    let memory = &stopped["inspected_memory"][0];
    assert_eq!(memory["requested_length"], 16);
    assert_eq!(memory["length"], 8); // The concrete return slot precedes the opaque home slot.
    assert_eq!(memory["preview"]["hex"].as_str().expect("preview hex").len(), 16);
    assert_eq!(memory["truncated"], true);
    assert_eq!(memory["stopped_at_uninitialized_byte"], true);
}

#[test]
fn evaluates_paired_call_arguments_and_reports_skips_and_budgets() {
    let fixture = Fixture::new(true);
    let args = ["--index", text(&fixture.index), "--eval-call-sites", "decrypt"];
    let run = fixture.checked(&args);
    assert_eq!(fixture.checked(&args), run);
    assert_eq!(run["index_version"], ir_index::CURRENT_SCHEMA_VERSION);
    assert_eq!(run["entry"], json!([0, fixture::DECRYPT]));
    assert_eq!(run["image_sha1"], run["index_sha1"]);
    assert_eq!(run["image_sha1"].as_str().expect("image digest").len(), 40);
    assert!(run["contracts"]["initial_data_bytes"].is_null());
    let sites = run["call_sites"].as_array().expect("call sites");
    assert_eq!(sites.len(), 3, "{run}");
    for (row, (caller, call_pc, name, plaintext, hex, len, key, addr)) in sites.iter().zip([
        (0x401000, 0x401017, "first_caller", "Alpha", "416c70686100", 6, 0x5a, fixture::RODATA),
        (0x401040, 0x401057, "second_caller", "second!", "7365636f6e642100", 8, 0x31, fixture::RODATA + 0x20),
    ]) {
        assert_eq!(row["caller"], json!([0, caller]));
        assert_eq!(row["caller_name"], name);
        assert_eq!(row["call_pc"], json!([0, call_pc]));
        assert_eq!(row["verdict"]["kind"], "Returned", "{row}");
        assert_eq!(row["preview"]["utf8"], plaintext);
        assert_eq!(row["preview"]["hex"], hex);
        assert_eq!(row["buffers"]["frame_arg_rcx"]["length"], len);
        assert_eq!(row["buffers"]["frame_arg_rcx"]["stopped_at_uninitialized_byte"], true);
        assert_eq!(row["buffers"]["frame_arg_rcx"]["preview"], row["preview"]);
        assert_eq!(row["inputs"], json!([
            {"register":1,"value":{"k":"frame","off":-40}},
            {"register":2,"value":{"k":"const","v":key}},
            {"register":6,"value":{"k":"const","v":len}},
            {"register":7,"value":{"k":"const","v":addr}},
        ]));
    }
    assert_eq!(sites[2]["call_pc"], json!([0, 0x401092]));
    assert_eq!(sites[2]["verdict"]["kind"], "Skipped");
    assert!(sites[2]["verdict"]["reason"].as_str().expect("skip reason").contains("rdi"));
    assert_eq!(run["summary"]["returned"], 2);
    assert_eq!(run["summary"]["skipped"], 1);
    let limited = fixture.checked(&[&args[..], &["--max-total-steps", "7", "--max-sites", "2"]].concat());
    assert_eq!(limited["summary"]["steps"], 7);
    assert_eq!(limited["summary"]["omitted"], 1);
    assert_eq!(limited["call_sites"][0]["verdict"]["kind"], "StepLimit");
    assert_eq!(limited["call_sites"][1]["verdict"], json!({"kind":"Skipped", "reason":"total step budget exhausted"}));
    let first_only = fixture.checked(&[&args[..], &["--max-total-steps", "7", "--max-sites", "1"]].concat());
    assert_eq!(limited["summary"]["lifted_functions"], first_only["summary"]["lifted_functions"]);
}

#[test]
fn stops_before_call_and_inspects_stack_plaintext() {
    let fixture = Fixture::new(false);
    let run = fixture.checked(&["--entry", "inline_decode", "--stop-at", "0x401123", "--inspect-mem", "rdi:32"]);
    assert_eq!(run["entry"], json!([0, 0x401100]));
    assert_eq!(run["verdict"]["kind"], "StoppedAtPc", "{run}");
    assert_eq!(run["contracts"]["stop_at"], json!([0, 0x401123]));
    assert_eq!(run["final_regs"]["rip"], "0x401123");
    assert_eq!(run["final_regs"]["rdi"], run["final_regs"]["rsp"]);
    let memory = &run["inspected_memory"][0];
    assert_eq!(memory["length"], 32);
    assert_eq!(memory["truncated"], false);
    assert_eq!(memory["stopped_at_uninitialized_byte"], false);
    assert_eq!(memory["preview"]["hex"], format!("496e6c696e6500{}", "00".repeat(25)));
    assert_eq!(memory["preview"]["utf8"], "Inline");
}

#[test]
fn concretization_replays_unique_and_ambiguous_witnesses() {
    let fixture = Fixture::new(false);
    let unique = fixture.checked(&["--entry", "opaque", "--smt-concretize", "rax"]);
    let verdict = &unique["smt_concretization"]["verdict"];
    assert_eq!(verdict["kind"], "Unique", "{unique}");
    assert_eq!(verdict["value"], "0x2a");
    assert_eq!(verdict["witness"]["value"], "0x2a");
    let ambiguous = fixture.checked(&["--entry", "input_dependent", "--smt-concretize", "rax"]);
    let verdict = &ambiguous["smt_concretization"]["verdict"];
    assert_eq!(verdict["kind"], "Ambiguous", "{ambiguous}");
    let a = &verdict["witness_a"];
    let b = &verdict["witness_b"];
    assert_ne!(a["value"], b["value"]);
    for witness in [a, b] {
        let input = format!("rdi={}", witness["inputs"]["rdi"].as_str().expect("entry witness"));
        let replay = fixture.checked(&["--entry", "input_dependent", "--reg", &input]);
        assert_eq!(replay["verdict"]["kind"], "Returned");
        assert_eq!(replay["final_regs"]["rax"], witness["value"]);
    }
    let undefined = fixture.checked(&["--entry", "undefined_branch", "--reg", "rax=1", "--reg", "rdi=2", "--reg", "zf=1",
        "--smt-concretize", "rax"]);
    assert_eq!(undefined["verdict"]["kind"], "Trapped", "{undefined}");
    assert!(undefined["final_regs"]["zf"].is_null());
    assert_eq!(undefined["smt_concretization"]["verdict"]["kind"], "Unknown", "{undefined}");
}

#[test]
fn force_does_not_override_runtime_sandbox_or_step_budget() {
    let fixture = Fixture::new(true);
    let args = ["--index", text(&fixture.index), "--eval-call-sites", "unavailable"];
    let refused = fixture.eval(&args);
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("unknown_call"), "{}", String::from_utf8_lossy(&refused.stderr));
    let forced = fixture.checked(&[&args[..], &["--force"]].concat());
    assert_eq!(forced["call_sites"][0]["verdict"]["kind"], "UnmodeledCall", "{forced}");
    assert_eq!(forced["call_sites"][0]["verdict"]["target"], json!([0, 0x406000]));
    let looped = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "spin", "--force", "--max-steps", "20"]);
    assert_eq!(looped["call_sites"][0]["verdict"]["kind"], "StepLimit", "{looped}");
    assert_eq!(looped["summary"]["steps"], 20);
}

#[test]
fn analyst_memory_is_writable_sparse_and_separate_from_snapshots() {
    let f = Fixture::new(false);
    let args = ["--symbol", "mutate_initial", "--reg", "rdi=0x403000", "--inspect-mem", "rdi:4",
        "--mem", "0x403003=EF", "--mem", "0x403000=2a", "--mem", "403001=ab"];
    let result = f.checked(&args);
    assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
    assert_eq!(result["final_regs"]["rax"], "0x2b");
    assert_eq!(result["inspected_memory"][0]["preview"]["hex"], "2bab");
    assert_eq!(result["inspected_memory"][0]["truncated"], true);
    assert_eq!(result["provenance"], "analyst_mem");
    assert_eq!(result["inputs"]["memory"][0]["initial"]["hex"], "2a");
    assert!(result["contracts"]["stack_bytes"].as_u64().is_some_and(|size| size > 0));
    let entry = [&["--entry"][..], &args[1..]].concat();
    assert_eq!(f.checked(&entry), result);
    let missing = f.checked(&["--symbol", "mutate_initial", "--mem", "402fff=00", "--mem", "403001=00"]);
    assert_eq!(missing["verdict"]["kind"], "UnmappedRead", "{missing}");
    assert_eq!(missing["verdict"]["address"], 0x403000);
}

#[test]
fn analyst_memory_rejects_bad_bytes_conflicts_and_reserved_domains() {
    let f = Fixture::new(false);
    let reject = |args: &[&str], message: &str| {
        let run = f.eval(args);
        let diagnostic = String::from_utf8_lossy(&run.stderr);
        assert!(!run.status.success() && diagnostic.contains(message), "{args:?}: {diagnostic}");
    };
    for (extra, message) in [
        (&["--mem", "abc"][..], "ADDR=HEX"),
        (&["--mem", "wrong=aa"], "hexadecimal guest address"),
        (&["--mem", "0x+10=aa"], "hexadecimal guest address"),
        (&["--mem", "+10=aa"], "hexadecimal guest address"),
        (&["--mem", "-10=aa"], "hexadecimal guest address"),
        (&["--mem", "0X=aa"], "hexadecimal guest address"),
        (&["--mem", "123="], "nonempty"),
        (&["--mem", "123=a"], "byte pairs"),
        (&["--mem", "123=0g"], "byte pairs"),
        (&["--mem", "0xfffffffffffffffe=aabb"], "overflows"),
        (&["--mem", "0x400fff=0001"], "executable code"),
        (&["--mem", "0x402000=ff"], "immutable-image-bytes"),
        (&["--mem", "0x403000=ff", "--include-initial-data"], "initial-data-bytes"),
        (&["--mem", "0x7fff00000000=ff"], "sandbox stack"),
        (&["--mem", "0x7ffefffffff0=ff"], "return boundary"),
        (&["--mem", "0x700000000003=ff", "--buf", "rdi=4"], "overlapping memory"),
        (&["--mem", "0x7100000fffff=ff", "--alloc", "consume"], "sandbox heap"),
        (&["--mem", "0x9001=ab", "--mem", "9000=0123"], "overlapping --mem"),
        (&["--mem", "9000=ab", "--mem", "0x9000=ab"], "overlapping --mem"),
        (&["--entry", "consume"], "--entry or --symbol"),
        (&["--eval-call-sites", "consume"], "select exactly one"),
    ] {
        reject(&[&["--symbol", "consume"][..], extra].concat(), message);
    }
    reject(&["--entry", "consume", "--symbol", "consume"], "--entry or --symbol");
    for flag in ["--snapshot", "--snapshot-id", "--seed", "--eval-call-sites", "--ir"] {
        reject(&[flag, "unopened", "--mem", "1000=ff"], &format!("--mem cannot be combined with {flag}"));
    }
    reject(&["--symbol", "consume", "--ir", "unopened", "--mem", "1000=ff"], "--mem cannot be combined with --ir");
    reject(&["--mem", "1000=ff"].repeat(257), "at most 256");
}

#[test]
fn analyst_memory_respects_cartridge_pointer_width() {
    let f = Fixture::new(false);
    let path = f.dir.join("fixture.gba");
    let mut rom = vec![0; 0xc0];
    rom.extend([0x70, 0x47]); // bx lr
    fs::write(&path, rom).expect("fixture ROM");
    for (mapping, expected) in [("0xffffffff=aabb", "pointer domain"), ("0x080000c0=70", "executable code")] {
        let run = fixture::invoke(&["eval", "--real", text(&path), "--entry", "0x080000c1", "--mem", mapping]);
        assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains(expected), "{run:?}");
    }
}

#[test]
fn analyst_memory_runs_emerald_random() {
    let Some(dir) = std::env::var_os("POKEEMERALD_DIR") else { return; };
    let run = fixture::invoke(&["eval", "--real", text(Path::new(&dir)), "--symbol", "Random",
        "--mem", "0x3005d80=01000000", "--mem", "0x20249c0=00000000", "--format", "json"]);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let result: Value = serde_json::from_slice(&run.stdout).expect("eval JSON");
    assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
    assert_eq!(result["final_regs"]["r0"], "0x41c6");
}

#[test]
fn mutable_image_data_requires_explicit_private_copy() {
    let fixture = Fixture::new(false);
    let args = ["--entry", "mutate_initial"];
    let unmapped = fixture.checked(&args);
    assert_eq!(unmapped["verdict"]["kind"], "UnmappedRead", "{unmapped}");
    let detail = unmapped["verdict"]["detail"].as_str().expect("unmapped initial-data detail");
    assert!(detail.contains("initial writable image data") && detail.contains("--include-initial-data"), "{detail}");
    let initial = [&args[..], &["--include-initial-data"]].concat();
    let copied = fixture.checked(&initial);
    assert_eq!(copied["verdict"]["kind"], "Returned", "{copied}");
    assert_eq!(copied["final_regs"]["rax"], "0x12");
    assert_eq!(copied["contracts"]["initial_data_bytes"], "initial-data-bytes");
    assert_eq!(fixture.checked(&initial), copied);
    assert_eq!(fs::read(&fixture.elf).expect("on-disk fixture"), fixture::image());
}

#[test]
fn frame_arguments_share_offsets_without_fabricating_contents() {
    let fixture = Fixture::new(true);
    let run = |target| fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", target]);
    let failed = run("read_frame");
    let failed = &failed["call_sites"][0];
    assert_eq!(failed["verdict"]["kind"], "UnmodeledEvent", "{failed}");
    assert_eq!(failed["verdict"]["detail"], "read of uninitialized caller-frame buffer");
    assert_eq!(failed["buffers"]["frame_arg_rdi"]["preview"]["hex"], "");
    let aliases = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "alias_frame", "--max-sites", "1"]);
    // The necessary predecessor leaf is proved from bytes; no other preparation lifts.
    assert_eq!(aliases["summary"]["lifted_functions"], 4, "{aliases}");
    let aliases = &aliases["call_sites"][0];
    assert_eq!(aliases["verdict"]["kind"], "Returned", "{aliases}");
    assert_eq!(aliases["output_regs"]["rax"], "0x37");
    assert_eq!(aliases["output_regs"]["rsi"], "0x10");
    let buffers = &aliases["buffers"];
    let address = |name| buffers[name]["address"].as_u64().expect("frame buffer address");
    assert_eq!(address("frame_arg_rsi") - address("frame_arg_rdi"), 16);
    assert_eq!(buffers["frame_arg_rsi"]["preview"]["hex"], "37");
    assert_eq!(buffers["frame_arg_rdi"]["length"], 0);

    fixture.rewrite_index(|archive| {
        let caller = archive.functions.iter_mut().find(|f| f.name == "caller_alias_frame").expect("alias caller");
        let call = caller.edit_joined().calls.iter_mut().find(|call| call.target.1 == 0x401370).expect("alias call");
        let arg = call.args.iter_mut().find(|arg| arg.register == 6).expect("rsi evidence");
        arg.value = ir_index::CallArgValue::Frame { off: 1 << 20 };
    });
    let wide = run("alias_frame");
    assert_eq!(wide["call_sites"][0]["verdict"]["kind"], "Skipped");
    assert!(wide["call_sites"][0]["verdict"]["reason"].as_str().expect("skip reason").contains("callee-SP-relative"));
}

#[test]
fn frame_arguments_with_unverified_offsets_are_skipped() {
    let fixture = Fixture::new(true);
    fixture.rewrite_index(|archive| {
        let caller = archive.functions.iter_mut().find(|f| f.name == "caller_alias_frame").expect("alias caller");
        let call = caller.edit_joined().calls.iter_mut().find(|call| call.target.1 == 0x401370).expect("alias call");
        for arg in &mut call.args {
            if let ir_index::CallArgValue::Frame { off } = &mut arg.value {
                *off = if arg.register == arch_common::abi::SYSV.args[0].0 { -7 } else { 9 };
            }
        }
    });
    let run = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "alias_frame"]);
    let row = &run["call_sites"][0];
    assert_eq!(row["verdict"]["kind"], "Skipped", "{row}");
    assert!(row["verdict"]["reason"].as_str().expect("skip reason").contains("callee-SP-relative"));
}

#[test]
fn stop_at_backward_x86_branch_is_not_a_delay_slot() {
    let fixture = Fixture::new(false);
    let run = fixture.checked(&["--entry", "backward_stop", "--stop-at", "0x401302",
        "--reg", "rax=17", "--smt-concretize", "rax"]);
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
    let args = ["--entry", "decrypt", "--reg", "rdi=0x402000", "--reg", "rsi=6", "--reg", "rdx=0x5a", "--buf", "rcx=6"];
    let default = fixture.checked(&args);
    assert_eq!(default["verdict"]["kind"], "UnmappedRead", "{default}");
    let detail = default["verdict"]["detail"].as_str().expect("partial RELRO detail");
    assert!(detail.contains("RELRO") && detail.contains("--include-initial-data"), "{detail}");
    let opted_in = fixture.checked(&[&args[..], &["--include-initial-data"]].concat());
    assert_eq!(opted_in["verdict"]["kind"], "Returned", "{opted_in}");
    assert_eq!(opted_in["contracts"]["initial_data_bytes"], "initial-data-bytes");
    assert_eq!(opted_in["buffers"]["rcx"]["preview"]["utf8"], "Alpha");
}

#[test]
fn eager_relro_admits_a_relative_slot_beside_an_unresolved_slot() {
    let fixture = Fixture::new(false);
    let args = ["--base", "0", "--entry", "decrypt", "--reg", "rdi=0x402000", "--reg", "rsi=6", "--reg", "rdx=0x5a", "--buf", "rcx=6"];
    for (tag, flag) in [(24, 0), (30, 8), (0x6fff_fffb, 1)] {
        fs::write(&fixture.elf, fixture::eager_relro(tag, flag, false)).expect("full RELRO ELF");
        let run = fixture.checked(&args);
        assert_eq!(run["verdict"]["kind"], "Returned", "{run}");
        assert_eq!(run["contracts"]["relro"], "assumes dynamic linker enforces eager PT_GNU_RELRO");
        assert_eq!(run["buffers"]["rcx"]["preview"]["utf8"], "Alpha");
    }
    fs::write(&fixture.elf, fixture::eager_relro(24, 0, true)).expect("unresolved RELRO ELF");
    let run = fixture.checked(&args);
    assert_eq!(run["buffers"]["rcx"]["preview"]["utf8"], "Alpha");
    let slot = |reg| fixture.checked(&["--base", "0", "--entry", "read_frame", "--reg", reg]);
    let resolved = slot("rdi=0x402070");
    assert_eq!(resolved["verdict"]["kind"], "Returned", "{resolved}");
    assert_eq!(resolved["final_regs"]["rax"], "0x12", "{resolved}");
    let unresolved = slot("rdi=0x402078");
    assert_eq!(unresolved["verdict"]["kind"], "UnmappedRead", "{unresolved}");
    assert!(unresolved["verdict"]["detail"].is_null(), "{unresolved}");
}

#[test]
fn partial_relro_is_available_statically_but_not_to_default_eval() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::eager_relro(30, 0, true); // DT_FLAGS without DF_BIND_NOW.
    for (displacement, immutable) in [(0xdc9u32, true), (0xdd1, false), (0xe21, false)] {
        // movzx eax, byte [rip+disp32]; ret: read RELATIVE, IRELATIVE or PT_DYNAMIC.
        bytes[0x12a0..0x12a8].copy_from_slice(&[0x0f, 0xb6, 0x05, 0, 0, 0, 0, 0xc3]);
        bytes[0x12a3..0x12a7].copy_from_slice(&displacement.to_le_bytes());
        fs::write(&fixture.elf, &bytes).expect("partial RELRO fixture");
        let ir = fixture.dir.join("partial.ir");
        let out = fixture::invoke(&["elf", text(&fixture.elf), "--base", "0", "--symbol",
            "read_frame", "--export-ir", text(&ir)]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let body = fs::read_to_string(ir).expect("partial RELRO IR");
        let expected = if immutable { "write_reg[0, bv64] 18:bv64" } else { "write_reg[0, bv64] %" };
        assert!(body.contains(expected), "{body}");
    }
    let run = fixture.checked(&["--base", "0", "--entry", "decrypt", "--reg", "rdi=0x402000",
        "--reg", "rsi=6", "--reg", "rdx=0x5a", "--buf", "rcx=6"]);
    assert_eq!(run["verdict"]["kind"], "UnmappedRead", "{run}");
    assert!(run["verdict"]["detail"].as_str().is_some_and(|detail| detail.contains("--include-initial-data")), "{run}");
}

#[test]
fn interpreterless_eager_elf_does_not_promote_relro() {
    let fixture = Fixture::new(false);
    for (kind, soname) in [(2, false), (3, false), (3, true)] {
        let mut bytes = if soname { fixture::relro_with_external_function() }
            else { fixture::eager_relro(0x6fff_fffb, 1, false) };
        if soname {
            bytes[0x20c0..0x20c8].copy_from_slice(&14u64.to_le_bytes()); // DT_SONAME
            bytes[0x20c8..0x20d0].copy_from_slice(&1u64.to_le_bytes()); // points to the printable dynamic string
        }
        bytes[16] = kind;
        bytes[56] = 5;
        bytes[24..32].copy_from_slice(&0x401000u64.to_le_bytes());
        let concrete = bytes.clone();
        // movzx eax, byte [rip + 0xd59]; ret: read RELRO at 0x402000.
        bytes[0x12a0..0x12a8].copy_from_slice(&[0x0f, 0xb6, 0x05, 0x59, 0x0d, 0, 0, 0xc3]);
        fs::write(&fixture.elf, bytes).expect("interpreterless fixture");
        let ir = fixture.dir.join("freestanding.ir");
        let mut args = vec!["elf", text(&fixture.elf), "--symbol", "read_frame", "--export-ir", text(&ir)];
        if kind == 3 { args.extend(["--base", "0"]); }
        let out = fixture::invoke(&args);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(fs::read_to_string(ir).expect("freestanding IR").contains("read_mem"));
        fs::write(&fixture.elf, concrete).expect("restore concrete read fixture");
        let mut args = vec!["--entry", "read_frame", "--reg", "rdi=0x402000"];
        if kind == 3 { args.extend(["--base", "0"]); }
        assert_eq!(fixture.checked(&args)["verdict"]["kind"], "UnmappedRead");
    }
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
    for field in [32, 40] { bytes[header + field..header + field + 8].copy_from_slice(&0x100u64.to_le_bytes()); }
    let admits_relro = || {
        fixture::build_index(text(&fixture.elf), text(&fixture.index));
        let index = ir_index::Index::read(BufReader::new(fs::File::open(&fixture.index).expect("fixture index")))
            .expect("index");
        index.header.contracts.iter().any(|contract| contract.contains("assumes dynamic linker enforces PT_GNU_RELRO"))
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
        0x85, 0xff, 0x75, 6, 0xb8, 42, 0, 0, 0, 0xc3, // test edi,edi; jne relocated; return 42.
        0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0xc3,
    ]);
    fs::write(&fixture.elf, bytes).expect("external text relocation");
    let run = fixture.checked(&["--base", "0", "--entry", "decrypt", "--reg", "rdi=0"]);
    assert_eq!(run["verdict"]["kind"], "Returned", "{run}");
    assert_eq!(run["final_regs"]["rax"], "0x2a");
    let run = fixture.checked(&["--base", "0", "--entry", "decrypt", "--reg", "rdi=1"]);
    assert_eq!(run["verdict"]["kind"], "Trapped", "{run}");
    assert!(run["final_regs"]["rax"].is_null(), "{run}");
    let mut bytes = fs::read(&fixture.elf).expect("ELF fixture");
    bytes[0x2300..0x2308].copy_from_slice(&(fixture::DECRYPT + 10).to_le_bytes());
    bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes()); // R_X86_64_IRELATIVE.
    bytes[0x10ca] = 0x06; // Invalid opcode in long mode.
    fs::write(&fixture.elf, bytes).expect("unresolved text relocation");
    let run = fixture.checked(&["--base", "0", "--entry", "decrypt", "--reg", "rdi=0"]);
    assert_eq!(run["final_regs"]["rax"], "0x2a");
    assert_eq!(run["verdict"]["kind"], "Returned", "{run}");
    let run = fixture.checked(&["--base", "0", "--entry", "decrypt", "--reg", "rdi=1"]);
    assert_eq!(run["verdict"]["kind"], "Trapped", "{run}");
}

#[test]
fn copied_argument_follows_the_source_register_across_a_native_call() {
    for refined in [false, true] {
        let fixture = Fixture::new(false);
        fs::write(&fixture.elf, fixture::image_with_copied_argument(refined)).expect("caller copying a volatile register");
        fixture::build_index(text(&fixture.elf), text(&fixture.index));
        let run = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "decrypt", "--max-sites", "1"]);
        assert_eq!(run["call_sites"][0]["preview"]["utf8"], "Alpha", "{run}");
    }
}

#[test]
fn full_relro_snapshot_merges_only_matching_bytes_and_never_advises_opt_in() {
    let fixture = Fixture::new(false);
    let bytes = fixture::eager_relro(24, 0, false);
    fs::write(&fixture.elf, &bytes).expect("PIE fixture");
    let default = fixture.checked(&["--base", "0", "--entry", "read_frame", "--reg", "rdi=0x4020c8"]);
    assert_eq!(default["verdict"]["kind"], "UnmappedRead", "on-disk DT_DEBUG must not be used: {default}");
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    let trace = fixture.dir.join("relro.json");
    let args = ["--snapshot", text(&trace), "--snapshot-id", "live"];
    let write = |pointer: &str, data: String| fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,
        "module_base":0,"records":[{"kind":"snapshot","id":"live","entry_rva":"0x4012a0",
        "regs":{"rsp":"0x800008","rdi":pointer},"memory":[
            {"addr":"0x402000","bytes_hex":data,"writable":false},
            {"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}
        ]}]}).to_string()).expect("write trace");
    write("0x402000", format!("{:02x}", bytes[0x2000]));
    assert_eq!(fixture.checked(&args)["final_regs"]["rax"], format!("{:#x}", bytes[0x2000]));
    write("0x403000", format!("{:02x}", bytes[0x2000]));
    let missing = fixture.checked(&args);
    assert_eq!(missing["verdict"]["kind"], "UnmappedRead");
    assert!(missing["verdict"]["detail"].is_null(), "{missing}");
    write("0x402000", "ff".into());
    let mismatch = fixture.eval(&args);
    assert!(!mismatch.status.success() && String::from_utf8_lossy(&mismatch.stderr).contains("modified bytes"));
}

#[test]
fn eager_relro_external_function_word_is_taken_only_from_the_snapshot() {
    let fixture = Fixture::new(false);
    let bytes = fixture::relro_with_external_function();
    fs::write(&fixture.elf, &bytes).expect("external-function PIE");
    let run = fixture.checked(&["--base","0","--entry","read_frame","--reg","rdi=0x402070"]);
    assert_eq!(run["verdict"]["kind"], "UnmappedRead");
    assert_eq!(run["contracts"]["relro"], "assumes dynamic linker enforces eager PT_GNU_RELRO");
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    let trace = fixture.dir.join("external.json");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
        "kind":"snapshot","id":"live","entry_rva":"0x4012a0","regs":{"rsp":"0x800008","rdi":"0x402070"},"memory":[
            {"addr":"0x402070","bytes_hex":"34b2a1ff437f0000","writable":false},
            {"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}
        ]}]}).to_string()).expect("write runtime function word");
    let replay = fixture.checked(&["--snapshot",text(&trace),"--snapshot-id","live"]);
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
    fixture::build_index(text(&fixture.elf), text(&fixture.index));
    let run = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "decrypt"]);
    assert_eq!(run["call_sites"][0]["verdict"], json!({
        "kind":"Skipped", "reason":"indexed argument rdi is a synthetic import address"
    }));
}

#[test]
fn comparison_of_synthetic_imports_does_not_verify_an_indexed_constant() {
    let fixture = Fixture::new(false);
    fs::write(&fixture.elf, fixture::relro_import_comparison(false)).expect("GOT comparison in caller");
    fixture::build_index(text(&fixture.elf), text(&fixture.index));
    let run = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "decrypt"]);
    let site = &run["call_sites"][0];
    assert_eq!(site["caller_name"], "first_caller");
    assert_eq!(site["inputs"], json!([]), "{site}");
    assert_eq!(site["verdict"]["kind"], "Skipped", "{site}");
}

#[test]
fn symbolic_import_pruning_does_not_prove_volatile_buffer_preservation() {
    let fixture = Fixture::new(false);
    fs::write(&fixture.elf, fixture::relro_import_comparison(true)).expect("GOT comparison in predecessor");
    fixture::build_index(text(&fixture.elf), text(&fixture.index));
    let mut archive = ir_index::Index::read(fs::read(&fixture.index).expect("archive").as_slice()).expect("read");
    let leaf = archive.functions.iter_mut().find(|f| f.name == "consume").expect("predecessor leaf");
    assert!(leaf.transfers().preserved.is_empty());
    let mut forged = serde_json::to_value(&*leaf).expect("row");
    forged["component"]["result"]["transfers"] = json!({"preserved": [6, 7]});
    assert!(serde_json::from_value::<ir_index::PublishedSummary>(forged).is_err());
    let run = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "alias_frame"]);
    assert_eq!(run["call_sites"][0]["inputs"], json!([]), "{run}");
    assert_eq!(run["call_sites"][0]["verdict"]["kind"], "Skipped", "{run}");
}

#[test]
fn immutable_table_predecessor_invalidates_the_indexed_caller_stack_coordinate() {
    let fixture = Fixture::new(false);
    fs::write(&fixture.elf, fixture::image_with_split_stack_join()).expect("split-stack caller");
    fixture::build_index(text(&fixture.elf), text(&fixture.index));
    fixture.rewrite_index(|archive| {
        let caller = archive.functions.iter_mut().find(|f| f.name == "first_caller").expect("first caller");
        let call = caller.edit_joined().calls.iter_mut().find(|call| call.target.1 == fixture::DECRYPT).expect("decoder call");
        call.args.retain(|arg| arg.register != 1);
        call.args.insert(0, ir_index::CallSiteArg { register:1, value:ir_index::CallArgValue::Frame { off:-40 } });
    });
    let run = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "decrypt"]);
    let row = &run["call_sites"][0];
    assert_eq!(row["caller_name"], "first_caller");
    assert_eq!(row["verdict"]["kind"], "Skipped", "{row}");
    assert!(row["verdict"]["reason"].as_str().expect("skip reason").contains("callee-SP-relative"), "{row}");
}

#[test]
fn ordinary_elf_inspection_follows_direct_cold_paths() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    bytes[0x1000..0x1009].copy_from_slice(&[0x48, 0x83, 0xec, 8, 0xe9, 0x77, 3, 0, 0]);
    bytes[0x1380..0x138a].copy_from_slice(&[0xb8, 42, 0, 0, 0, 0x48, 0x83, 0xc4, 8, 0xc3]);
    fs::write(&fixture.elf, bytes).expect("cold fragment");
    let ir = fixture.dir.join("cold.ir");
    let out = fixture::invoke(&["elf", text(&fixture.elf), "--symbol", "first_caller", "--export-ir", text(&ir)]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let ir = fs::read_to_string(ir).expect("lifted cold fragment");
    assert!(ir.contains("write_reg[0, bv64] 42:bv64"), "{ir}");
}

#[test]
fn pairs_local_buffer_with_constants_after_opaque_caller_continuation() {
    let fixture = Fixture::new(false);
    fs::write(&fixture.elf, fixture::image_after_opaque_call()).expect("caller after opaque call");
    fixture::build_index(text(&fixture.elf), text(&fixture.index));
    let overlay = fixture.dir.join("evaluated.json");
    let run = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "decrypt",
        "--write-overlay", text(&overlay)]);
    let site = &run["call_sites"][0];
    assert_eq!(site["caller_name"], "first_caller");
    assert_eq!(site["call_pc"], json!([0, 0x40101c]));
    assert_eq!(site["verdict"]["kind"], "Returned", "{site}");
    assert_eq!(site["preview"]["utf8"], "Alpha");
    assert_eq!(site["preview"]["utf16le"], "汁桰a", "{site}");
    let saved: Value = serde_json::from_slice(&fs::read(overlay).expect("overlay")).expect("overlay JSON");
    assert_eq!(saved["site_notes"]["0x401000@0x40101c"]["decoded_string"], "Alpha", "{saved}");
    assert_eq!(saved["site_notes"]["0x401000@0x40101c"]["decoded_utf16le"], "汁桰a", "{saved}");
}

#[test]
fn elf_writable_section_flag_cannot_override_readonly_load_segment() {
    let fixture = Fixture::new(false);
    let mut elf = fixture::image();
    let data_flags = 64 + 2 * 56 + 4;
    elf[data_flags..data_flags + 4].copy_from_slice(&4u32.to_le_bytes()); // PF_R despite SHF_WRITE
    fs::write(&fixture.elf, elf).expect("ELF with read-only data segment");
    let run = fixture.checked(&["--entry", "mutate_initial", "--include-initial-data"]);
    assert_eq!(run["verdict"]["kind"], "UnmappedRead", "{run}");
    assert_eq!(run["verdict"]["address"], json!(0x403000));
    assert!(run["final_regs"]["rax"].is_null());
}

#[test]
fn initial_n64_bytes_cannot_be_modified_as_executable_code() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("fixture.z64");
    let mut bytes = vec![0u8; 0x1010];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200), (0x1000, 0xac80_000c), // sw $zero,12($a0)
        (0x1004, 0x03e0_0008), (0x100c, 0x2402_002a)] {
        bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&rom, bytes).expect("N64 fixture");
    let run = fixture::invoke(&["eval", "--n64", text(&rom), "--entry", "0x80004200", "--reg", "a0=0xffffffff80004200",
        "--include-initial-data", "--format", "json"]);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let run: Value = serde_json::from_slice(&run.stdout).expect("N64 verdict");
    assert_eq!(run["verdict"]["kind"], "ReadOnlyWrite", "{run}");
    assert_eq!(run["verdict"]["address"], json!(0xffff_ffff_8000_420cu64));
    assert_eq!(run["contracts"]["initial_code_bytes"], "initial-code-bytes");
    assert_eq!(run["contracts"]["initial_data_copy_on_write"], false);
}

#[test]
fn guest_n64_register_and_buffer_budgets_are_separate() {
    use arch_common::Lifter;
    use ir_core::ast::RegId;

    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("fixture.z64");
    let mut bytes = vec![0; 0x1010];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200),
        (0x1000, 0x03e0_0008), (0x1004, 0x9082_0000)] { // jr $ra; lbu $v0,0($a0)
        bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&rom, bytes).expect("N64 fixture");
    let bindings: Vec<_> = (0..68).filter(|id| ![4, 29, 31, 34].contains(id)) // buffer, SP, LR, PC
        .map(|id| format!("{}=0", arch_mips::Vr4300.register(RegId(id)).expect("O32 register").name))
        .collect();
    let args: Vec<_> = ["eval", "--n64", text(&rom), "--entry", "0x80004200", "--buf-hex", "a0=2a", "--format", "json"]
        .into_iter().chain(bindings.iter().flat_map(|b| ["--reg", b.as_str()])).collect();
    let run = fixture::invoke(&args);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let result: Value = serde_json::from_slice(&run.stdout).expect("N64 verdict");
    assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
    assert_eq!(result["final_regs"]["$v0"], "0x2a", "{result}");
}

#[test]
fn partial_index_names_do_not_shadow_live_functions_or_require_bodies() {
    let fixture = Fixture::new(true);
    let expected = fixture.checked(&["--entry", "read_frame", "--reg", "rdi=0x402000"]);
    fixture.rewrite_index(|archive| {
        let row = archive.functions.iter().find(|f| f.name == "masked_result").expect("unrelated body");
        archive.functions = vec![{
            let mut fixture = ir_index::PublishedSummary::fixture();
            fixture.edit_identity().entry = row.entry;
            fixture.edit_identity().name = "read_frame_helper".into();
            fixture
        }];
        assert!(archive.function_aliases.iter().any(|(name, _)| name == "load_frame_alias"));
    });
    let index = text(&fixture.index);
    for symbol in ["read_frame", "load_frame_alias"] {
        let actual = fixture.checked(&["--index", index, "--entry", symbol, "--reg", "rdi=0x402000"]);
        assert_eq!(actual["verdict"], expected["verdict"]);
        assert_eq!(actual["final_regs"], expected["final_regs"]);
    }
    let batch = fixture.eval(&["--index", index, "--eval-call-sites", "load_frame_alias"]);
    assert!(!batch.status.success() && String::from_utf8_lossy(&batch.stderr).contains("missing_function_summary"));
    fixture.rewrite_index(|archive| archive.functions[0].edit_identity().name = "read_frame".into());
    let conflict = fixture.eval(&["--index", index, "--entry", "read_frame"]);
    assert!(!conflict.status.success() && String::from_utf8_lossy(&conflict.stderr).contains("ambiguous function"));
}

#[test]
fn forced_target_without_summary_uses_lifted_inputs_and_skips_unknown_arguments() {
    let fixture = Fixture::new(true);
    fixture.rewrite_index(|archive| {
        archive.functions.retain(|f| f.joined().calls.iter().any(|edge| edge.target.1 == fixture::DECRYPT));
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
    let args = ["--index", text(&fixture.index), "--eval-call-sites", "0x4010c0"];
    let refused = fixture.eval(&args);
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("missing_function_summary"));
    let run = fixture.checked(&[&args[..], &["--force"]].concat());
    let named = fixture.checked(&["--index", text(&fixture.index), "--eval-call-sites", "decrypt", "--force"]);
    assert_eq!(named["call_sites"], run["call_sites"]);
    assert_eq!(run["blocking_effects"], json!(["missing_function_summary"]));
    assert_eq!(run["contracts"]["required_inputs_source"], "lifted-register-live-ins");
    assert_eq!(run["call_sites"][0]["preview"]["utf8"], "Alpha", "{run}");
    assert_eq!(run["call_sites"][1]["preview"]["utf8"], "second!");
    assert_eq!(run["call_sites"][2]["verdict"]["kind"], "Skipped");
    assert!(run["call_sites"][2]["verdict"]["reason"].as_str().expect("skip reason").contains("rdi"));
}

#[test]
fn batch_provenance_and_eligibility_are_visible_in_json_and_text() {
    use ir_index::whole::{DECLARED_BODY_CONTRACT, LINKED_LIBRARY_CONTRACT, LINKED_LIBRARY_PREFIX, LinkedLibrary, PROVED_RECEIPT_CONTRACT};
    let fixture = Fixture::new(true);
    fixture.rewrite_index(|archive| {
        let library = LinkedLibrary { name: "test-library".into(), sha1: "a".repeat(40), exports_sha256: "0".repeat(64), declared: true, bound: 1,
            placement: ir_analysis::effects::Placement { start: 0x1000, end: 0x2000, window: 0x700000 } };
        archive.header.contracts.extend([DECLARED_BODY_CONTRACT.into(), LINKED_LIBRARY_CONTRACT.into(),
            PROVED_RECEIPT_CONTRACT.into(), format!("{LINKED_LIBRARY_PREFIX}{}", library.line())]);
        archive.header.semantic_contract.linked_exports.push(library);
        archive.header.semantic_contract.proved.push(ir_index::EntryIdentity { entry: archive.functions[0].entry, sha1: "aa".repeat(20) });
        for row in &mut archive.functions {
            if matches!(row.name.as_str(), "decrypt" | "first_caller") {
                row.edit_machine().declared = true;
                row.edit_local().proved_receipt = true;
                row.edit_local().linked_library = true;
                row.edit_transfers().return_range = None;
            }
            if row.name == "first_caller" { row.edit_local().call_args_truncated = true; }
        }
    });
    let args = ["--index", text(&fixture.index), "--eval-call-sites", "decrypt"];
    let refused = fixture.eval(&args);
    assert!(!refused.status.success());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("not eligible: declared"));
    let run = fixture.checked(&[&args[..], &["--force"]].concat());
    let flags = json!({"declared":true,"proved_receipt":true,"linked_library":true});
    assert_eq!(run["target_provenance"], flags);
    assert_eq!(run["call_sites"][0]["caller_provenance"], flags);
    assert_eq!(run["call_sites"][1]["caller_provenance"], json!({"declared":false,"proved_receipt":false,"linked_library":false}));
    assert_eq!(run["call_args_truncated"], true);
    let run = fixture::invoke(&[&["eval", "--elf", text(&fixture.elf)], &args[..], &["--force"]].concat());
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let output = String::from_utf8(run.stdout).expect("text batch");
    assert!(output.contains("forced=true blocking_effects=[\"declared\"] call_args_truncated=true"), "{output}");
    assert!(output.lines().any(|line| line.starts_with("Target provenance:") && line.contains(&flags.to_string())), "{output}");
    assert!(output.lines().any(|line| line.contains("first_caller") && line.contains(&flags.to_string())
        && line.ends_with("call_args_truncated=true")), "{output}");
}

#[test]
fn trace_snapshot_replays_stack_and_heap_but_never_fills_memory_holes() {
    let fixture = Fixture::new(false);
    let bytes = fixture::image();
    let digest: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    let path = fixture.dir.join("snapshot.json");
    let write = |sha: &str| fs::write(&path, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
        "kind":"snapshot","id":"live","entry_rva":"0x4012a0","regs":{"rsp":"0x800008","rdi":"0x900000"},
        "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true},
                  {"addr":"0x900000","bytes_hex":"2a33","writable":false}]
    }]}).to_string()).expect("write trace");
    write(&digest);
    let args = ["--snapshot", text(&path), "--snapshot-id", "live"];
    let replay = fixture.checked(&args);
    assert_eq!(replay["verdict"]["kind"], "Returned", "{replay}");
    assert_eq!(replay["final_regs"]["rax"], "0x2a");
    assert_eq!(replay["final_regs"]["rsp"], "0x800010");
    let replay = fixture.checked(&[&args[..], &["--reg", "rdi=0x900001"]].concat());
    assert_eq!(replay["final_regs"]["rax"], "0x33");
    let replay = fixture.checked(&[&args[..], &["--reg", "rdi=0x900002"]].concat());
    assert_eq!(replay["verdict"]["kind"], "UnmappedRead", "{replay}");
    assert_eq!(replay["verdict"]["address"], 0x900002);
    write(&"0".repeat(40));
    let wrong = fixture.eval(&args);
    assert!(!wrong.status.success());
    assert!(String::from_utf8_lossy(&wrong.stderr).contains("image_sha1 mismatch"));
}

#[test]
fn trace_snapshot_uses_pie_runtime_base_and_rejects_conflicting_bases() {
    let fixture = Fixture::new(false);
    let trace = fixture.dir.join("snapshot.json");
    let mut image = fixture::image();
    image[16] = 3; // ET_DYN
    let runtime_base = 0x7f00_1234_0000u64;
    let write = |image: &[u8]| {
        let sha: String = arch_common::image_sha1(image).iter().map(|b| format!("{b:02x}")).collect();
        fs::write(&fixture.elf, image).expect("ELF");
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":runtime_base,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008","rdi":"0x2a"},
            "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]
        }]}).to_string()).expect("write trace");
    };
    write(&image);
    let args = ["--snapshot", text(&trace), "--snapshot-id", "entry"];
    let index = text(&fixture.index);
    let base = format!("{runtime_base:#x}");
    let check = |extra: &[&str]| {
        let result = fixture.checked(&[&args[..], extra].concat());
        assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
        assert_eq!(result["entry"], json!([0, runtime_base + 0x401180]));
        assert_eq!(result["final_regs"]["rax"], "0x2a");
    };
    let reject = |extra: &[&str], message: &str| {
        let run = fixture.eval(&[&args[..], extra].concat());
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(!run.status.success() && stderr.contains(message), "{stderr}");
    };

    check(&[]);
    check(&["--base", "auto"]);
    fixture::build_index(text(&fixture.elf), index);
    reject(&["--index", index], "disagrees with snapshot runtime base");
    reject(&["--index", index, "--base", &base], "disagrees with index image base");
    reject(&["--base","0x700000000000"], "disagrees with snapshot runtime base");
    let placed = fixture.dir.join("placed.index");
    let built = fixture::invoke(&["inspect","--elf",text(&fixture.elf),"--base",&base,"--index-all","--index-out",text(&placed)]);
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    check(&["--index",text(&placed)]);

    image[16] = 2; // ET_EXEC
    write(&image);
    reject(&[], "does not match guest image base 0x0");
    reject(&["--base","auto"], "--base auto requires a relocatable image");
}

#[test]
fn trace_snapshot_rejects_wrong_digests_before_records_or_placement() {
    let fixture = Fixture::new(true);
    let trace = fixture.dir.join("snapshot.jsonl");
    let args = ["--snapshot",text(&trace),"--snapshot-id","entry"];
    let mut image = fixture::image();
    image[16] = 3; // ET_DYN
    let sha: String = arch_common::image_sha1(&image).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&fixture.elf, image).expect("PIE fixture");
    let write = |digest: &str, record: &str| {
        let header = json!({"trace_version":1,"image_sha1":digest,"module_base":1});
        fs::write(&trace, format!("{header}\n{record}\n")).expect("write trace");
    };
    for record in [r#"{"kind":"snapshot","id":"entry","entry_rva":0,"regs":{},"memory":[]}"#, "not a record"] {
        write(&"f".repeat(40), record);
        let run = fixture.eval(&args);
        assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains("trace image_sha1 mismatch"),
            "{}", String::from_utf8_lossy(&run.stderr));
    }
    write(&sha, "not a record");
    let run = fixture.eval(&[&args[..], &["--index",text(&fixture.index)]].concat());
    assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains("index image SHA-1 mismatch"),
        "{}", String::from_utf8_lossy(&run.stderr));
}

#[test]
fn auto_base_requires_snapshot_mode_and_relocatable_images() {
    let fixture = Fixture::new(false);
    for args in [
        &["--base","auto","--entry","0x401180"][..],
        &["--base","auto","--snapshot-id","entry"][..],
        &["--base","auto","--eval-call-sites","callee"][..],
    ] {
        let run = fixture.eval(args);
        assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains("--base auto requires --snapshot"));
    }
    for (flag, name) in [("--real","fixture.gba"), ("--n64","fixture.z64")] {
        let rom = fixture.dir.join(name);
        let run = fixture::invoke(&["eval",flag,text(&rom),"--base","auto","--snapshot",text(&rom),"--snapshot-id","entry"]);
        assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains("--base auto requires a relocatable image"));
    }
}

#[test]
fn eval_validates_arguments_and_guest_before_opening_the_index() {
    let fixture = Fixture::new(false);
    let index = text(&fixture.index);
    let trace = fixture.dir.join("snapshot.json");
    let trace = text(&trace);
    let elf = text(&fixture.elf);
    let reject = |args: &[&str], expected: &str| {
        let run = fixture::invoke(&[&["eval","--index",index][..], args].concat());
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(!run.status.success() && stderr.contains(expected), "{stderr}");
    };
    reject(&["--snapshot",trace], "--snapshot requires --snapshot-id");
    reject(&["--snapshot-id","entry"], "--snapshot-id requires --snapshot");
    reject(&["--snapshot",trace,"--snapshot-id","entry","--eval-call-sites","callee"], "snapshot replay cannot use call-site batch");
    reject(&["--elf",elf,"--entry","0x401180","--eval-call-sites","callee"], "select exactly one");
    reject(&["--entry","0x401180"], "eval requires --elf");
    reject(&["--snapshot",trace,"--snapshot-id","entry"], "eval requires --elf");
    reject(&["--elf",elf,"--snapshot",trace,"--snapshot-id","entry","--base","0"], "fixed addresses");
    reject(&["--elf",elf,"--snapshot",trace,"--snapshot-id","entry","--base","auto"], "requires a relocatable image");
    let mut pie = fixture::image();
    pie[16] = 3; // ET_DYN
    fs::write(elf, pie).expect("PIE fixture");
    reject(&["--elf",elf,"--snapshot",trace,"--snapshot-id","entry","--base","1"], "not a canonical page address");
    let pe = fixture.dir.join("fixture.exe");
    fs::write(&pe, pe_fixture::fixture(false)).expect("PE fixture");
    reject(&["--pe",text(&pe),"--snapshot",trace,"--snapshot-id","entry","--base","1"], "unaligned");
    fs::write(elf, b"not an executable").expect("invalid guest header");
    reject(&["--elf",elf,"--entry","0x401180"], "not a little-endian ELF64 executable");
    reject(&["--elf",elf,"--snapshot",trace,"--snapshot-id","entry"], "not a little-endian ELF64 executable");
}

#[test]
fn trace_snapshot_relocates_pe_image_data() {
    use pe_fixture::{CODE, ENTRY_RVA, IMAGE_BASE, PeBuilder, READ_ONLY};

    let fixture = Fixture::new(false);
    let exe = fixture.dir.join("snapshot.exe");
    let trace = fixture.dir.join("snapshot.json");
    let base = IMAGE_BASE + 0x10000;
    let mut pe = PeBuilder::new(false);
    pe.entry = ENTRY_RVA;
    pe.section(".text", ENTRY_RVA, 0x200, CODE, vec![0x48, 0x8b, 0x05, 0xf9, 0x1f, 0, 0, 0xc3]); // mov rax,[rip+0x1ff9]; ret
    pe.section(".const", 0x3000, 0x200, READ_ONLY, (IMAGE_BASE + 0x1234).to_le_bytes().to_vec());
    pe.dir64.push(0x3000);
    let bytes = pe.build();
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&exe, bytes).expect("PE fixture");
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":base,"records":[{
        "kind":"snapshot","id":"entry","entry_rva":ENTRY_RVA,"regs":{"rsp":"0x800008"},
        "memory":[{"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]
    }]}).to_string()).expect("write trace");
    let run = fixture::invoke(&["eval","--pe",text(&exe),"--snapshot",text(&trace),"--snapshot-id","entry","--format","json"]);
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let result: Value = serde_json::from_slice(&run.stdout).expect("eval JSON");
    assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
    assert_eq!(result["entry"], json!([0, base + u64::from(ENTRY_RVA)]));
    assert_eq!(result["final_regs"]["rax"], format!("{:#x}", base + 0x1234));
}

#[test]
fn analyst_memory_rejects_n64_callee_windows_before_and_during_execution() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("callee.z64");
    // A direct callee is admitted even when execution stops before the
    // call; a computed target first becomes known at runtime.
    for (call, stop) in [(0x0c00_1084u32, true), (0x0080_f809, false)] {
        let mut bytes = vec![0; 0x1018];
        for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200), (0x1000, call),
            (0x1008, 0x03e0_0008), (0x1010, 0x03e0_0008)] {
            bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
        }
        fs::write(&rom, bytes).expect("ROM");
        let mut args = vec!["eval", "--n64", text(&rom), "--entry", "0x80004200", "--reg", "a0=0xffffffff80004210",
            "--mem", "0xffffffff80004216=aa", "--format", "json"];
        if stop { args.extend(["--stop-at", "0x80004200"]); }
        let run = fixture::invoke(&args);
        assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr)
            .contains("--mem overlaps N64 executable code at 0xffffffff80004216"), "{run:?}");
    }
}

#[test]
fn analyst_memory_separates_indexed_boot_code_from_adjacent_data() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("indexed.z64");
    let mut bytes = vec![0; 0x1018];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200),
        (0x1000, 0x03e0_0008), (0x1010, 0x03e0_0008)] {
        bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&rom, bytes).expect("ROM");
    let index = fixture::invoke(&["n64", "--n64", text(&rom), "--entry", "0x80004210",
        "--index-all", "--index-out", text(&fixture.index)]);
    assert!(index.status.success(), "{index:?}");
    for (region, data) in [("0xffffffff8000420f=aa", true), ("0xffffffff80004210=aa", false)] {
        let run = fixture::invoke(&["eval", "--n64", text(&rom), "--entry", "0x80004200", "--index", text(&fixture.index),
            "--mem", region, "--format", "json"]);
        assert_eq!(run.status.success(), data, "{run:?}");
        if data {
            let result: Value = serde_json::from_slice(&run.stdout).expect("verdict");
            assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
        } else {
            assert!(String::from_utf8_lossy(&run.stderr).contains("--mem overlaps N64 executable code"));
        }
    }
}

#[test]
fn trace_snapshot_n64_uses_only_captured_mutable_boot_ram() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("snapshot.z64");
    let trace = fixture.dir.join("snapshot.json");
    let mut bytes = vec![0; 0x1010];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200), (0x1000, 0x8c82_000c), // lw v0,12(a0)
        (0x1004, 0x03e0_0008), (0x100c, 17)] {
        bytes[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&rom, bytes).expect("ROM");
    for (region, valid) in [("0xffffffff8000420c=0000002a", true), ("0xffffffff80004207=00", false)] {
        let run = fixture::invoke(&["eval", "--n64", text(&rom), "--entry", "0x80004200", "--reg", "a0=0xffffffff80004200",
            "--mem", region, "--format", "json"]);
        assert_eq!(run.status.success(), valid, "{run:?}");
        if valid {
            let result: Value = serde_json::from_slice(&run.stdout).expect("verdict");
            assert_eq!(result["final_regs"]["$v0"], "0x2a", "{result}");
        } else {
            assert!(String::from_utf8_lossy(&run.stderr).contains("--mem overlaps N64 executable code"));
        }
    }
    for (memory, kind) in [(json!([]), "UnmappedRead"), (json!([{
        "addr":"0xffffffff8000420c","bytes_hex":"0000002a","writable":true
    }]), "Returned")] {
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0xffffffff80004200","memory":memory,
            "regs":{"a0":"0xffffffff80004200","sp":"0xffffffff80006000","ra":"0xffffffff80005000"}
        }]}).to_string()).expect("trace");
        let run = fixture::invoke(&["eval","--n64",text(&rom),"--snapshot",text(&trace),"--snapshot-id","entry","--format","json"]);
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        let result: Value = serde_json::from_slice(&run.stdout).expect("verdict");
        assert_eq!(result["verdict"]["kind"], kind, "{result}");
        if kind == "Returned" { assert_eq!(result["final_regs"]["$v0"], "0x2a", "{result}"); }
        else { assert_eq!(result["verdict"]["address"], json!(0xffff_ffff_8000_420cu64)); }
    }
    let args = ["eval","--n64",text(&rom),"--snapshot",text(&trace),"--snapshot-id","entry","--format","json"];
    // The placed entry and return link are captured machine bits too.
    for (entry, link) in [("0x80004200", "0xffffffff80005000"), ("0xffffffff80004200", "0x80005000")] {
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":entry,"memory":[],
            "regs":{"a0":"0xffffffff80004200","sp":"0xffffffff80006000","ra":link}
        }]}).to_string()).expect("trace");
        let rejected = fixture::invoke(&args);
        assert!(!rejected.status.success() && String::from_utf8_lossy(&rejected.stderr).contains("non-canonical captured instruction"), "{rejected:?}");
    }
    // Snapshot registers are machine state, not analyst coordinate literals.
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
        "kind":"snapshot","id":"entry","entry_rva":"0xffffffff80004200","memory":[],
        "regs":{"a0":"0x80004200","sp":"0xffffffff80006000","ra":"0xffffffff80005000"}
    }]}).to_string()).expect("trace");
    let run = fixture::invoke(&args);
    let result: Value = serde_json::from_slice(&run.stdout).expect("verdict");
    assert_eq!(result["final_regs"]["$a0"], "0x80004200");
    assert_eq!(result["verdict"]["address"], 0x8000_420cu64, "{result}");
    for (insn, writable, valid) in [("8c82000c", false, true), ("24020063", false, false), ("8c82000c", true, false)] {
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0xffffffff80004200",
            "memory":[{"addr":"0xffffffff80004200","bytes_hex":insn,"writable":writable},
                {"addr":"0xffffffff8000420c","bytes_hex":"0000002a","writable":true}],
            "regs":{"a0":"0xffffffff80004200","sp":"0xffffffff80006000","ra":"0xffffffff80005000"}
        }]}).to_string()).expect("trace");
        let run = fixture::invoke(&args);
        assert_eq!(run.status.success(), valid, "{}", String::from_utf8_lossy(&run.stderr));
        if valid {
            let result: Value = serde_json::from_slice(&run.stdout).expect("verdict");
            assert_eq!(result["final_regs"]["$v0"], "0x2a");
        } else {
            assert!(String::from_utf8_lossy(&run.stderr).contains("overlaps N64 executable code at 0xffffffff80004200"));
        }
    }
}

#[test]
fn trace_snapshot_rejects_modified_and_writable_rwx_elf_code() {
    let fixture = Fixture::new(false);
    let trace = fixture.dir.join("snapshot.json");
    let mut elf = fixture::image();
    elf[68] = 7; // Read, write and execute on the first PT_LOAD.
    elf[0x1150..0x1156].copy_from_slice(&[0xb8, 17, 0, 0, 0, 0xc3]); // mov eax,17; ret
    let sha: String = arch_common::image_sha1(&elf).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&fixture.elf, elf).expect("ELF");
    let args = ["--snapshot",text(&trace),"--snapshot-id","entry"];
    for (insn, writable, valid) in [("b811000000c3", false, true), ("b82a000000c3", false, false), ("b811000000c3", true, false)] {
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0x401150","regs":{"rsp":"0x800008"},
            "memory":[{"addr":"0x401150","bytes_hex":insn,"writable":writable},
                {"addr":"0x800008","bytes_hex":"1000400000000000","writable":true}]
        }]}).to_string()).expect("trace");
        let run = fixture.eval(&args);
        assert_eq!(run.status.success(), valid, "{}", String::from_utf8_lossy(&run.stderr));
        if valid {
            let result: Value = serde_json::from_slice(&run.stdout).expect("verdict");
            assert_eq!(result["final_regs"]["rax"], "0x11");
        } else {
            assert!(String::from_utf8_lossy(&run.stderr).contains("overlaps executable code at 0x401150"));
        }
    }
}

#[test]
fn opaque_snapshot_spill_respects_captured_stack_permissions() {
    let fixture = Fixture::new(false);
    let trace = fixture.dir.join("snapshot.json");
    let mut elf = fixture::image();
    elf[0x1180..0x1184].copy_from_slice(&[0x53, 0x5b, 0xc3, 0x90]); // push rbx; pop rbx; ret
    let sha: String = arch_common::image_sha1(&elf).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&fixture.elf, elf).expect("ELF");
    for (writable, kind) in [(false, "ReadOnlyWrite"), (true, "Returned")] {
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0,"records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0x401180","regs":{"rsp":"0x800008"},
            "memory":[{"addr":"0x800000","bytes_hex":"00000000000000001000400000000000","writable":writable}]
        }]}).to_string()).expect("trace");
        let result = fixture.checked(&["--snapshot",text(&trace),"--snapshot-id","entry"]);
        assert_eq!(result["verdict"]["kind"], kind, "{result}");
        if !writable { assert_eq!(result["verdict"]["address"], json!(0x800000)); }
    }
}

#[test]
fn trace_snapshot_thumb_mode_comes_from_effective_registers() {
    let fixture = Fixture::new(false);
    let rom = fixture.dir.join("snapshot.gba");
    let trace = fixture.dir.join("snapshot.json");
    let mut bytes = vec![0; 0x104];
    bytes[0x100..].copy_from_slice(&[0x2a, 0x20, 0x70, 0x47]); // movs r0,#42; bx lr
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&rom, bytes).expect("ROM");
    for (name, value, overrides) in [("T", "0x1", &[][..]), ("t", "0x0", &["--reg","t=1"][..])] {
        fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":"0x8000000","records":[{
            "kind":"snapshot","id":"entry","entry_rva":"0x100","memory":[],
            "regs":{"sp":"0x3004000","lr":"0x8001001",(name):value}
        }]}).to_string()).expect("trace");
        let run = fixture::invoke(&[&["eval","--real",text(&rom),"--snapshot",text(&trace),"--snapshot-id","entry","--format","json"][..], overrides].concat());
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        let result: Value = serde_json::from_slice(&run.stdout).expect("verdict");
        assert_eq!(result["verdict"]["kind"], "Returned", "{result}");
        assert_eq!(result["entry"], json!([1,0x08000100]));
        assert_eq!(result["final_regs"]["r0"], "0x2a", "{result}");
    }
}

#[test]
fn leaf_admission_observes_dead_arithmetic_and_status_uses() {
    let fixture = Fixture::new(false);
    for (body, pc, kind) in [
        // xor ecx,ecx; lea rdx,[rbx+rcx]; mov edx,0; ret
        (&[0x31,0xc9,0x48,0x8d,0x14,0x0b,0xba,0,0,0,0,0xc3][..], 2, "UnmodeledEvent"),
        // mov eax,1; shl eax,2; cmovo eax,eax; ret
        (&[0xb8,1,0,0,0,0xc1,0xe0,2,0x0f,0x40,0xc0,0xc3][..], 8, "Trapped"),
    ] {
        let mut bytes = fixture::image();
        bytes[0x1370..0x1376].copy_from_slice(&[0xe8,0xdb,0xfd,0xff,0xff,0xc3]);
        bytes[0x1150..0x1150 + body.len()].copy_from_slice(body);
        fs::write(&fixture.elf, bytes).expect("leaf");
        for entry in ["0x401370", "0x401150"] {
            let native = fixture.checked(&["--entry",entry]);
            assert_eq!(native["verdict"]["kind"], kind, "{native}");
            assert_eq!(native["verdict"]["pc"], json!([0,0x401150 + pc]));
            for extra in [&[][..], &["--closed-image","--inline-leaves","--saturate"]] {
                let path = specialize(&fixture, entry, extra);
                let replay = fixture.checked(&["--entry",entry,"--ir",text(&path)]);
                assert_eq!(replay["verdict"], native["verdict"], "{entry} {extra:?}");
                assert_eq!(replay["final_regs"], native["final_regs"]);
                if entry == "0x401370" && kind == "UnmodeledEvent" {
                    assert!(fs::read_to_string(path).expect("opaque residual").contains("    call "));
                }
            }
        }
    }
}

#[test]
fn guarded_leaf_with_defined_status_still_inlines() {
    let fixture = Fixture::new(false);
    let mut bytes = fixture::image();
    bytes[0x1370..0x1376].copy_from_slice(&[0xe8,0xdb,0xfd,0xff,0xff,0xc3]);
    // test edi,edi; jz zero; mov eax,1; ret; zero: xor eax,eax; ret
    bytes[0x1150..0x115d].copy_from_slice(&[0x85,0xff,0x74,6,0xb8,1,0,0,0,0xc3,0x31,0xc0,0xc3]);
    fs::write(&fixture.elf, bytes).expect("guarded leaf");
    let path = specialize(&fixture, "0x401370", &["--closed-image","--inline-leaves"]);
    let body = fs::read_to_string(&path).expect("residual");
    assert!(body.contains("inlined_calls=1") && !body.contains("    call "), "{body}");
    for arg in ["rdi=0","rdi=1"] {
        let native = fixture.checked(&["--entry","0x401370","--reg",arg]);
        let replay = fixture.checked(&["--entry","0x401370","--reg",arg,"--ir",text(&path)]);
        assert_eq!(native["verdict"]["kind"], "Returned");
        assert_eq!(replay["verdict"], native["verdict"]);
        assert_eq!(replay["final_regs"], native["final_regs"]);
    }
}

fn console_eval(args: &[&str]) -> Value {
    let out = fixture::invoke(&[&["eval","--format","json"][..], args].concat());
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    serde_json::from_slice(&out.stdout).expect("console evaluation")
}

#[test]
fn thumb_slot_forwarding_cannot_cancel_opaque_xor() -> std::io::Result<()> {
    let f = Fixture::new(false);
    let rom = f.dir.join("opaque.gba");
    let ir = f.dir.join("opaque.ir");
    let mut image = vec![0; 0x100];
    // push {r4}; pop {r0}; eors r0,r4; bx lr
    image.extend([0xb410u16,0xbc01,0x4060,0x4770].into_iter().flat_map(u16::to_le_bytes));
    fs::write(&rom, image)?;
    let residual = fixture::invoke(&["inspect","--rom",text(&rom),"--thumb","--entry","08000100",
        "--specialize","--closed-image","--saturate","--format","ir"]);
    assert!(residual.status.success(), "{}", String::from_utf8_lossy(&residual.stderr));
    fs::write(&ir, residual.stdout)?;
    for (extra, kind) in [(&[][..], "UnmodeledEvent"), (&["--reg","r4=42"], "Returned")] {
        let args = [&["--real",text(&rom),"--entry","0x08000101"][..],extra].concat();
        let native = console_eval(&args);
        let replay = console_eval(&[&args[..], &["--ir",text(&ir)]].concat());
        assert_eq!(native["verdict"]["kind"], kind);
        assert_eq!(replay["verdict"], native["verdict"]);
        assert_eq!(replay["final_regs"], native["final_regs"]);
        if extra.is_empty() { assert_eq!(replay["verdict"]["pc"], json!([1,0x08000104])); }
    }
    Ok(())
}

#[test]
fn interworking_preserves_thumb_call_and_fault_addresses() -> Result<(), Box<dyn std::error::Error>> {
    let f = Fixture::new(false);
    let rom = f.dir.join("interwork.gba");
    let ir = f.dir.join("interwork.ir");
    // ARM add r3,pc,#1; bx r3. Thumb bl +4; ldr r0,[r0]; bx lr; bx lr
    let mut image = vec![0; 0x100];
    image.extend([0xe28f_3001u32,0xe12f_ff13].into_iter().flat_map(u32::to_le_bytes));
    image.extend([0xf000u16,0xf802,0x6800,0x4770,0x4770].into_iter().flat_map(u16::to_le_bytes));
    let digest = ir_cli::inspect::target::hex_digest(arch_common::image_sha1(&image));
    fs::write(&rom, image)?;
    fs::write(f.dir.join("manifest.json"), json!({
        "version":1,"sha1":digest,"isa":"gba","abi":"aapcs",
        "code":[{"context":0,"start":0x08000100,"end":0x08000108},
                {"context":1,"start":0x08000108,"end":0x08000112}]
    }).to_string())?;
    fs::create_dir(f.dir.join("facts"))?;
    fs::write(f.dir.join("facts/entries.jsonl"), "{\"address\":[0,134217984],\"name\":\"mixed\"}\n")?;
    let out = fixture::invoke(&["inspect","--rom",text(&rom),"--project",text(&f.dir),"--function","mixed",
        "--specialize","--format","ir"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let body = String::from_utf8(out.stdout)?;
    assert!(body.contains("0x8000108/ctx1") && body.contains("0x800010c/ctx1"), "{body}");
    fs::write(&ir, &body)?;
    let args = ["--real",text(&rom),"--entry","0x08000100","--reg","r0=0x900000"];
    let native = console_eval(&args);
    let replay = console_eval(&[&args[..], &["--ir",text(&ir)]].concat());
    assert_eq!(native["verdict"]["pc"], json!([1,0x0800010c]), "{native}");
    assert_eq!(replay["verdict"], native["verdict"]);
    assert_eq!(replay["final_regs"], native["final_regs"]);
    fs::write(&ir, body.replace("/ctx1","/ctx2"))?;
    assert!(!fixture::invoke(&[&["eval","--ir",text(&ir)][..], &args].concat()).status.success());
    Ok(())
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
        let body = format!("// call-site bb0 0x8000100/ctx{ctx}\nfn @tail() -> () {{
            entry: call {ctx}:bv32, 0x8000110:bv32, done\n done: ret }}");
        fs::write(&ir, &body)?;
        let args = ["--real",text(&rom),"--entry",entry,"--ir",text(&ir)];
        assert_eq!(console_eval(&args)["verdict"]["kind"], "Returned");
        fs::write(&ir, body.replace("0x8000110","0x8000114"))?;
        assert!(!fixture::invoke(&[&["eval"][..],&args].concat()).status.success());
    }
    Ok(())
}

#[test]
fn arm_tail_replay_distinguishes_pc_writes_from_sequential_execution() -> std::io::Result<()> {
    let f = Fixture::new(false);
    let rom = f.dir.join("pc.gba");
    let ir = f.dir.join("pc.ir");
    let args = ["--real",text(&rom),"--entry","0x08000100","--ir",text(&ir)];
    for (opcode, literal, target) in [
        (0xe59f_f000u32, 0x0800_0110u32, 0x0800_0110), // ldr pc,[pc]
        (0xe12f_ff1f, 0xe12f_ff1e, 0x0800_0108),      // bx pc
    ] {
        let mut image = vec![0; 0x114];
        image[0x100..0x104].copy_from_slice(&opcode.to_le_bytes());
        image[0x108..0x10c].copy_from_slice(&literal.to_le_bytes());
        image[0x110..].copy_from_slice(&0xe12f_ff1eu32.to_le_bytes());
        fs::write(&rom, &image)?;
        let body = format!("// call-site bb0 0x8000100/ctx0\nfn @tail() -> () {{
            entry: call 0:bv32, {target:#x}:bv32, done\n done: ret }}");
        fs::write(&ir, &body)?;
        assert_eq!(console_eval(&args)["verdict"]["kind"], "Returned");
        fs::write(&ir, body.replace(&format!("{target:#x}"), "0x8000104"))?;
        assert!(!fixture::invoke(&[&["eval"][..], &args].concat()).status.success());
        image[0x100..0x104].copy_from_slice(&0xe1a0_0000u32.to_le_bytes()); // mov r0,r0
        fs::write(&rom, image)?;
        assert!(!fixture::invoke(&[&["eval"][..], &args].concat()).status.success());
    }
    Ok(())
}

#[test]
fn branch_proof_stops_at_undefined_overflow_read() -> Result<(), Box<dyn std::error::Error>> {
    let f = Fixture::new(false);
    let mut bytes = fixture::image();
    // mov eax,1; shl eax,2; jo taken; ret; taken: ret
    bytes[0x1150..0x115c].copy_from_slice(&[0xb8,1,0,0,0,0xc1,0xe0,2,0x70,1,0xc3,0xc3]);
    fs::write(&f.elf, bytes)?;
    fixture::build_index(text(&f.elf), text(&f.index));
    let native = f.checked(&["--entry","0x401150"]);
    assert_eq!(native["verdict"]["kind"], "Trapped");
    assert_eq!(native["verdict"]["pc"], json!([0,0x401158]));
    let result = fixture::invoke(&["audit", text(&f.index), "--elf", text(&f.elf),
        "--function","opaque","--arithmetic-anomalies","--format","json"]);
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let report: Value = serde_json::from_slice(&result.stdout)?;
    assert_eq!(report["checked_branches"], 0, "{report}");
    assert_eq!(report["dead_edges"], json!([]));
    assert!(report["skipped"][0][1].as_str().is_some_and(|why| why.contains("0x401158")), "{report}");
    Ok(())
}

#[test]
fn bare_qualified_coordinate_outranks_substring_alias() -> Result<(), Box<dyn std::error::Error>> {
    let f = Fixture::new(true);
    let mut target = None;
    f.rewrite_index(|archive| {
        let first = archive.functions.iter().find(|r| r.name == "read_frame").expect("read_frame").entry;
        let second = archive.functions.iter().find(|r| r.name == "masked_result").expect("masked_result").entry;
        target = Some(first);
        archive.function_aliases.push(("foo".into(), first));
        archive.function_aliases.push((format!("foo@{:x}_extra", first.1), second));
        archive.function_aliases.sort();
        archive.function_aliases.dedup();
    });
    let target = target.expect("target");
    let query = format!("foo@{:x}", target.1);
    let got = f.checked(&["--index", text(&f.index), "--symbol", &query, "--reg", "rdi=0x402000"]);
    assert_eq!(got["entry"], json!([target.0, target.1]), "{got}");
    Ok(())
}
