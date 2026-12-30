//! Producer -> two frames -> separately compiled std-only theorem checker.
//! Finite entry contracts, not a claim about all lengths in the SDK examples.
use arch_common::registers::x86;
use ir_core::ast::{Bits, BlockId, RegId, Width};
use ir_sat::proof::export_v2::{self, Body, Byte, Observation, Request, State};
use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::Arc,
};

type Test = Result<(), Box<dyn std::error::Error>>;
const CHECK: &str = r#"
use std::{io::{self,Read},process::ExitCode};
use ir_cert_check::{CheckerLimits,theorem_v2};
fn frame(input:&mut impl Read,limit:usize)->io::Result<Vec<u8>> {
    let mut size=[0;4];input.read_exact(&mut size)?;
    let n=u32::from_le_bytes(size) as usize;
    if n>limit {return Err(io::Error::other("frame limit"));}
    let mut data=vec![0;n];input.read_exact(&mut data)?;Ok(data)
}
fn main()->io::Result<ExitCode>{
    let mut input=io::stdin().lock();let limits=CheckerLimits::default();
    let expected=frame(&mut input,limits.max_certificate_bytes)?;
    let proof=frame(&mut input,limits.max_certificate_bytes)?;
    Ok(match theorem_v2::verify(&expected,&proof,limits){
        Ok(result)=>{println!("{:?} {:?} {:?}",result.grade(),result.progress(),result.trusted_assumptions());ExitCode::SUCCESS},
        Err(e)=>{eprintln!("{e}");ExitCode::from(1)}
    })
}
"#;
// ir-sat deliberately has no x86 dependency. Link the workspace's lossless
// lifter only in the producer-side original-body extractor, never in CHECK.
const LIFT: &str = r#"
use arch_common::{Lifter,Window,registers::x86};
use ir_analysis::receipt::{Program,MachineKind};
use ir_core::{ast::Width,provenance::Address};
use std::collections::{BTreeSet,VecDeque};
fn main()->Result<(),Box<dyn std::error::Error>>{
    let args:Vec<_>=std::env::args().collect();
    let bytes=std::fs::read(&args[1])?;
    let base:u64=args[2].parse()?;
    let entry=Address{context:x86::LONG,pc:args[3].parse()?};
    let mut todo=VecDeque::from([entry]);let mut seen=BTreeSet::from([entry]);let mut sites=Vec::new();
    while let Some(address)=todo.pop_front(){
        let offset=address.pc.checked_sub(base).ok_or("outside mapping")? as usize;
        let mut unit=arch_x86::X86.lift(Window{address,bytes:bytes.get(offset..).ok_or("unmapped")?})?;
        ir_analysis::view::attach_call(&mut unit,Width::B64)?;
        for (_,next) in ir_passes::cfg::window_exits(address,&unit)?.1 {if seen.insert(next){todo.push_back(next);}}
        sites.push(address);
    }
    let kind=MachineKind::X86SysVElf64;
    let program=Program::linked(kind,kind.target().abi(),&arch_x86::X86,base,&bytes,entry,&sites)?;
    let machine=program.machine_body().ok_or("missing original")?;
    for (id,call) in &machine.calls {println!("{} {}",id.0,call.resume().pc);}
    println!("--\n{}",program.original().function());
    Ok(())
}
"#;

struct Tools(PathBuf);
impl Drop for Tools {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn run(cmd: &mut Command) -> String {
    let output = cmd.output().expect("command");
    assert!(
        output.status.success(),
        "{cmd:?}\n{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("UTF-8")
}
fn rustc(dir: &Path) -> Command {
    let mut cmd = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    cmd.current_dir(dir)
        .env("TMPDIR", dir)
        .arg("--edition=2024");
    cmd
}
fn tools() -> Arc<Tools> {
    static BUILD: std::sync::Mutex<std::sync::Weak<Tools>> =
        std::sync::Mutex::new(std::sync::Weak::new());
    let mut slot = BUILD.lock().expect("build lock");
    if let Some(tools) = slot.upgrade() {
        return tools;
    }
    let path = std::env::temp_dir().join(format!("ir-theorem-v2-{}", std::process::id()));
    fs::create_dir(&path).expect("private test directory");
    let tools = Arc::new(Tools(path));
    let dir = &tools.0;
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-cert-check/src/lib.rs");
    run(rustc(dir)
        .args(["--crate-name=ir_cert_check", "--crate-type=rlib"])
        .arg(source));
    fs::write(dir.join("check.rs"), CHECK).expect("checker entry");
    run(rustc(dir).args([
        "--extern",
        "ir_cert_check=libir_cert_check.rlib",
        "check.rs",
        "-o",
        "check",
    ]));
    *slot = Arc::downgrade(&tools);
    tools
}
impl Tools {
    fn verify(&self, expected: &[u8], proof: &[u8], valid: bool) -> String {
        let mut child = Command::new(self.0.join("check"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("checker");
        let mut input = child.stdin.take().expect("input");
        for bytes in [expected, proof] {
            input
                .write_all(&u32::try_from(bytes.len()).expect("frame").to_le_bytes())
                .expect("length");
            input.write_all(bytes).expect("body");
        }
        drop(input);
        let out = child.wait_with_output().expect("checker result");
        assert_eq!(
            out.status.code(),
            Some(i32::from(!valid)),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).expect("checker output")
    }
    fn prove(&self, request: &Request) -> Result<(), String> {
        let expected = export_v2::prepare(request)?.statement().to_vec();
        let proof = export_v2::prepare(request)?.export()?;
        let report = self.verify(&expected, &proof, true);
        assert!(report.contains("Ranked"));
        if request.image.is_some() {
            assert!(
                report.contains("LiftedIr") && report.contains("fixed decoded instruction fetch")
            );
        } else {
            assert!(report.contains("SuppliedIr"));
        }
        let mut wrong = request.clone();
        if let Some((_, range)) = wrong.observation.ranges.first_mut() {
            range[0] ^= 1;
        } else if let Some(value) = wrong.observation.returned.first_mut() {
            *value = Bits::from_u64(value.width(), value.low_u64() ^ 1);
        } else {
            let r = wrong
                .observation
                .registers
                .get_mut(&RegId(0))
                .ok_or("missing result")?;
            *r = Bits::from_u64(r.width(), r.low_u64() ^ 1);
        }
        let bad = export_v2::prepare(&wrong)?;
        self.verify(bad.statement(), &proof, false);
        let statement = bad.statement().to_vec();
        self.verify(&statement, &bad.export()?, false);
        Ok(())
    }
    fn build_lifter(&self) {
        let dir = std::env::var_os("CARGO_TARGET_DIR")
            .map(PathBuf::from)
            .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target"));
        let target = dir.join(if cfg!(debug_assertions) {
            "debug"
        } else {
            "release"
        });
        let mut cmd = Command::new(env!("CARGO"));
        cmd.env("CARGO_TARGET_DIR", &dir).args([
            "build",
            "--locked",
            "--offline",
            "--lib",
            "--message-format=json",
        ]);
        if !cfg!(debug_assertions) {
            cmd.arg("--release");
        }
        let crates = [
            "ir-core",
            "arch-common",
            "arch-x86",
            "ir-analysis",
            "ir-passes",
        ];
        for name in crates {
            cmd.args(["-p", name]);
        }
        let artifacts = run(&mut cmd);
        fs::write(self.0.join("lift.rs"), LIFT).expect("lifter source");
        let mut compiler = rustc(&self.0);
        // Cargo can use either a common deps directory or per-package
        // build directories. Take the search paths of this build only.
        let dirs = artifacts
            .split('"')
            .filter(|x| x.ends_with(".rlib") || x.ends_with(".so"))
            .map(Path::new)
            .filter(|x| x.is_absolute())
            .filter_map(Path::parent)
            .collect::<std::collections::BTreeSet<_>>();
        for path in dirs {
            compiler
                .arg("-L")
                .arg(format!("dependency={}", path.display()));
        }
        for name in crates {
            let name = name.replace('-', "_");
            compiler
                .arg("--extern")
                .arg(format!("{name}={}/lib{name}.rlib", target.display()));
        }
        run(compiler.args(["lift.rs", "-o", "lift"]));
    }
    fn lift(&self, source: &str, names: &[&str]) -> Result<Request, String> {
        let guest = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../ir-sdk/examples")
            .join(source);
        let elf = self.0.join("guest");
        let text = self.0.join("text");
        let mut cc = Command::new(std::env::var_os("CC").unwrap_or_else(|| "cc".into()));
        cc.args(["-nostdlib", "-static", "-no-pie", "-Wl,--build-id=none"])
            .arg(format!("-Wl,-e,{}", names[0]));
        if source.ends_with(".c") {
            cc.args([
                "-std=c11",
                "-O2",
                "-ffreestanding",
                "-fno-builtin",
                "-fno-stack-protector",
                "-fno-asynchronous-unwind-tables",
                "-fno-pie",
                "-mno-red-zone",
                "-fno-inline",
                "-fno-optimize-sibling-calls",
                "-fno-ipa-stack-alignment",
                "-fno-peephole2",
                "-fno-tree-ch",
                "-fno-tree-vectorize",
                "-fno-tree-loop-distribute-patterns",
                "-fno-tree-loop-optimize",
                "-fno-reorder-blocks",
                "-fno-reorder-blocks-and-partition",
                "-fno-crossjumping",
            ]);
        }
        run(cc.arg(guest).arg("-o").arg(&elf));
        run(Command::new("objcopy")
            .args(["-O", "binary", "-j", ".text"])
            .arg(&elf)
            .arg(&text));
        let sections = run(Command::new("objdump").arg("-h").arg(&elf));
        let address = sections
            .lines()
            .filter_map(|line| {
                let mut fields = line.split_whitespace();
                fields.next()?;
                if fields.next()? == ".text" {
                    fields.nth(1)
                } else {
                    None
                }
            })
            .next()
            .ok_or(".text VA")?;
        let base = u64::from_str_radix(address, 16).map_err(|e| e.to_string())?;
        let symbols = run(Command::new("nm").arg(&elf));
        let mut bodies = BTreeMap::new();
        let mut root = 0;
        for &name in names {
            let addr = symbols
                .lines()
                .find(|line| line.split_whitespace().last() == Some(name))
                .and_then(|line| line.split_whitespace().next())
                .ok_or("missing guest symbol")?;
            let pc = u64::from_str_radix(addr, 16).map_err(|e| e.to_string())?;
            if name == names[0] {
                root = pc;
            }
            let body = run(Command::new(self.0.join("lift"))
                .arg(&text)
                .arg(base.to_string())
                .arg(pc.to_string()));
            let (calls, original) = body.split_once("--\n").ok_or("original IR")?;
            let mut resumes = BTreeMap::new();
            for call in calls.lines() {
                let (block, pc) = call.split_once(' ').ok_or("call")?;
                resumes.insert(
                    BlockId(block.parse().map_err(|_| "block")?),
                    pc.parse().map_err(|_| "resume")?,
                );
            }
            bodies.insert(
                pc,
                Body {
                    original: ir_core::text::parse(original)?,
                    resumes,
                },
            );
        }
        let mut entry = State {
            registers: x86::BANK
                .physical()
                .map(|(r, w)| (r, Bits::from_u64(w, 0)))
                .collect(),
            ..State::default()
        };
        entry.registers.insert(x86::RSP, bv(0x1088));
        map(&mut entry, 0x1088, &0x401000u64.to_le_bytes(), false);
        let image = Some((base, fs::read(text).map_err(|e| e.to_string())?));
        Ok(Request {
            bodies,
            root,
            image,
            entry,
            observation: Observation::default(),
            max_blocks: 10_000,
        })
    }
}
fn bv(n: u64) -> Bits {
    Bits::from_u64(Width::B64, n)
}
fn map(state: &mut State, address: u64, data: &[u8], write: bool) {
    for (i, &value) in data.iter().enumerate() {
        state.memory.insert(
            address + i as u64,
            Byte {
                value,
                read: true,
                write,
            },
        );
    }
}
fn args(req: &mut Request, values: &[u64]) {
    for (id, &x) in [7, 6, 2, 1].into_iter().zip(values) {
        req.entry.registers.insert(RegId(id), bv(x));
    }
}
fn supplied(ir: &str) -> Result<Request, String> {
    let body = Body {
        original: ir_core::text::parse(ir)?,
        resumes: BTreeMap::new(),
    };
    Ok(Request {
        bodies: BTreeMap::from([(0, body)]),
        root: 0,
        image: None,
        entry: State::default(),
        observation: Observation::default(),
        max_blocks: 128,
    })
}

#[test]
fn supplied_original_and_multiple_ranked_loops() -> Test {
    let tools = tools();
    let mut first =
        supplied("fn @add(%0:bv64) -> bv64 { entry: %1:bv64 = add %0, 5:bv64\n ret %1 }")?;
    first.entry.parameters.push(bv(8));
    first.observation.returned.push(bv(13));
    tools.prove(&first)?;
    let mut loops = supplied(
        "fn @loops() -> bv64 {
        entry: jump outer(3:bv64,0:bv64)
        outer(%0:bv64,%1:bv64):
          %2:bv1 = eq %0,0:bv64
          br_if %2,done,inner(2:bv64,%1)
        inner(%3:bv64,%4:bv64):
          %5:bv64 = sub %3,1:bv64
          %6:bv64 = add %4,1:bv64
          %7:bv64 = sub %0,1:bv64
          %8:bv1 = eq %5,0:bv64
          br_if %8,outer(%7,%6),inner(%5,%6)
        done: ret %1 }",
    )?;
    loops.observation.returned.push(bv(6));
    tools.prove(&loops)?;
    loops.max_blocks = 3;
    assert!(export_v2::prepare(&loops).is_err());

    let mut store = supplied(
        "fn @store64(%0:bv64, %1:bv64) -> bv64 {
        entry:
          write_mem[bv64, le, align=1] %0, %1
          ret %1 }",
    )?;
    map(&mut store.entry, 0x2000, &[0; 8], true);
    store.entry.parameters = vec![bv(0x2000), Bits::from_u64(Width::B8, 7)];
    assert!(export_v2::prepare(&store).is_err());

    let mut wr = supplied(
        "fn @wr(%0:bv64) -> bv64 {
        entry:
          write_reg[0, bv64] %0
          ret %0 }",
    )?;
    wr.entry
        .registers
        .insert(RegId(0), Bits::from_u64(Width::B8, 0));
    wr.entry.parameters = vec![bv(1)];
    assert!(export_v2::prepare(&wr).is_err());
    Ok(())
}

#[test]
fn compiled_lifted_crc_fold_scalar_separate_rle_and_overlapping_move() -> Test {
    let tools = tools();
    tools.build_lifter();
    let data: Vec<u8> = (0..131).map(|i| (i * 37 + 9) as u8).collect();
    let mut crc = !0x1357_2468u32;
    for &byte in &data {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            crc = (crc >> 1) ^ (0x82f6_3b78 & 0u32.wrapping_sub(crc & 1));
        }
    }
    for name in ["crc32c_fold", "crc32c_scalar"] {
        let mut req = tools.lift("12_industrial_crc32_proof/crc32c.S", &[name])?;
        map(&mut req.entry, 0x2001, &data, false);
        args(&mut req, &[0x1357_2468, 0x2001, data.len() as u64]);
        req.observation
            .registers
            .insert(RegId(0), bv(u64::from(!crc)));
        tools.prove(&req)?;
    }
    let mut rle = tools.lift(
        "11_rle_roundtrip_proof/codec.c",
        &["rle_roundtrip", "rle_encode", "rle_decode"],
    )?;
    let raw = [7, 7, 9, 2, 2, 2];
    map(&mut rle.entry, 0x1000, &[0; 136], true);
    map(&mut rle.entry, 0x2000, &raw, false);
    map(&mut rle.entry, 0x3000, &[0; 12], true);
    map(&mut rle.entry, 0x4000, &[0; 6], true);
    args(&mut rle, &[0x2000, 6, 0x3000, 0x4000]);
    rle.observation.registers.insert(RegId(0), bv(6));
    rle.observation.ranges.push((0x4000, raw.to_vec()));
    tools.prove(&rle)?;
    for name in ["copy_bytes", "copy_rep", "copy_vector"] {
        let mut req = tools.lift("14_overlapping_memmove/move.S", &[name])?;
        for (src, dst) in [(0x2000, 0x2001), (0x2001, 0x2000)] {
            map(&mut req.entry, 0x2000, &data[..17], false);
            for address in dst..dst + 16 {
                req.entry
                    .memory
                    .get_mut(&address)
                    .ok_or("destination")?
                    .write = true;
            }
            args(&mut req, &[dst, src, 16]);
            req.observation.registers.insert(RegId(0), bv(dst));
            let start = (src - 0x2000) as usize;
            req.observation.ranges = vec![(dst, data[start..start + 16].to_vec())];
            tools.prove(&req)?;
        }
    }
    Ok(())
}
