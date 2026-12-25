//! Fixture producer for tools/diff_native.py. No emulator or toolchain subprocesses here.
use arch_common::{Lifter, Window};
use ir_core::{
    ast::{Bits, ContextId, Endian, Function, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_cranelift::{
    CompileOptions, FAILED, FUEL, Layout, Native, compile_object, compile_object_with,
};
use ir_eval::{
    Executable, Exit,
    memory::Ram,
    trace::{Record, Recorder, Request},
};
use std::{collections::BTreeMap, path::Path};

// Each guest increments n contiguous u32 words in place, using a real backward
// branch. The flag-setting instructions in these loops have no undefined flags.
const ARM: &[u8] = &[
    0x00, 0x20, 0x90, 0xe5, // ldr r2, [r0]
    0x01, 0x20, 0x82, 0xe2, // add r2, r2, #1
    0x00, 0x20, 0x80, 0xe5, // str r2, [r0]
    0x04, 0x00, 0x80, 0xe2, // add r0, r0, #4
    0x01, 0x10, 0x51, 0xe2, // subs r1, r1, #1
    0xf9, 0xff, 0xff, 0x1a, // bne start
];
const THUMB: &[u8] = &[
    0x02, 0x68, // ldr r2, [r0]
    0x01, 0x32, // adds r2, #1
    0x02, 0x60, // str r2, [r0]
    0x04, 0x30, // adds r0, #4
    0x01, 0x39, // subs r1, #1
    0xf9, 0xd1, // bne start
];
const X86: &[u8] = &[
    0x8b, 0x07, // mov eax, [rdi]
    0x83, 0xc0, 0x01, // add eax, 1
    0x89, 0x07, // mov [rdi], eax
    0x48, 0x83, 0xc7, 0x04, // add rdi, 4
    0x83, 0xe9, 0x01, // sub ecx, 1
    0x75, 0xf0, // jne start
    0xf3, 0x0f, 0x58, 0xc1, // addss xmm0, xmm1 under the guest MXCSR rounding mode
];
const MIPS: &[u8] = &[
    0x8c, 0x23, 0x00, 0x00, // lw $v1, 0($at)
    0x24, 0x63, 0x00, 0x01, // addiu $v1, $v1, 1
    0xac, 0x23, 0x00, 0x00, // sw $v1, 0($at)
    0x64, 0x21, 0x00, 0x04, // daddiu $at, $at, 4
    0x14, 0x40, 0xff, 0xfb, // bne $v0, $zero, start
    0x64, 0x42, 0xff, 0xff, // daddiu $v0, $v0, -1 (both paths; branch sees old $v0)
];

struct Guest<'a> {
    name: &'static str,
    lifter: &'a dyn Lifter,
    entry: Address,
    code: &'static [u8],
    ram_base: u64,
    pc: RegId,
    pointer: RegId,
    count: RegId,
    endian: Endian,
    reg_count: u16,
}

impl Guest<'_> {
    fn stop(&self) -> Address {
        Address {
            pc: self.entry.pc + self.code.len() as u64,
            ..self.entry
        }
    }

    fn lift(&self) -> Result<Function, String> {
        let mut units = BTreeMap::new();
        let mut offset = 0;
        while offset < self.code.len() {
            let address = Address {
                pc: self.entry.pc + offset as u64,
                ..self.entry
            };
            let bytes = &self.code[offset..];
            let lifted = self.lifter.lift(Window { address, bytes })?;
            if lifted.len == 0 || lifted.len > bytes.len() {
                return Err(format!("invalid lift length at {address:?}"));
            }
            offset += lifted.len;
            units.insert(address, lifted);
        }
        ir_passes::cfg::link(self.entry, &units)
    }

    fn initial(&self, n: u64) -> Ram {
        let mut ram = Ram {
            base: self.ram_base,
            bytes: (0..4096).map(|i| (i * 73 + n * 11) as u8).collect(),
            ..Ram::default()
        };
        // Wraparound and signed-overflow data, followed by reproducible nonzero RAM.
        let edge_words = match self.endian {
            Endian::Little => [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f],
            Endian::Big => [0xff, 0xff, 0xff, 0xff, 0x7f, 0xff, 0xff, 0xff],
        };
        ram.bytes[0x40..0x48].copy_from_slice(&edge_words);
        for reg in (0..self.reg_count).filter_map(|r| self.lifter.register(RegId(r))) {
            let id = u64::from(reg.id.0);
            let raw = match reg.name {
                "mxcsr" => 0x5fa0,
                // Half-ulp tie at 1.0; MXCSR rounds toward +infinity.
                "xmm0" => 0x4433_2211_3f80_0000,
                "xmm1" => 0x1122_3344_3380_0000,
                "t" => u64::from(self.entry.context == arch_common::registers::gba::THUMB),
                "df" => 1,
                "zero" | "fs_base" | "gs_base" => 0,
                _ if reg.id == self.pc => self.entry.pc,
                _ if reg.id == self.pointer => self.ram_base + 0x40,
                _ if reg.id == self.count => n - u64::from(self.name == "mips"),
                _ => 0xa5cc_d9d1_720d_e921 ^ (id * 0x0102_0304),
            };
            let mut bytes = [0; 16];
            bytes[..8].copy_from_slice(&raw.to_le_bytes());
            bytes[8..].copy_from_slice(&raw.rotate_left(7).to_le_bytes());
            ram.regs
                .insert(reg.id, Bits::from_le_bytes(reg.width, &bytes));
        }
        ram
    }

    fn print_regs(&self, label: &str, ram: &Ram) {
        print!("{label}");
        for (reg, bits) in &ram.regs {
            let name = self.lifter.register(*reg).expect("modeled register").name;
            print!(" {name}={bits}");
        }
        println!();
    }

    fn run(&self) -> Result<(), String> {
        let f = self.lift()?;
        let native = Native::compile(&f)?;
        let reference = Executable::new(&f)?;
        let l1 = ir_passes::optimize(&f)?;
        let compiled = Native::compile(&l1)?;
        let evaluated = Executable::new(&l1)?;
        for n in [1, 3, 7] {
            let initial = self.initial(n);
            if n == 1 {
                let mut fault = initial.clone();
                let address = self.ram_base + fault.bytes.len() as u64;
                let width = fault.regs[&self.pointer].width();
                fault
                    .regs
                    .insert(self.pointer, Bits::from_u64(width, address));
                let (mut h1, mut h2) = (fault.clone(), fault.clone());
                let mut trace = Vec::new();
                let expected = Err(format!("unmapped access at {address:#x}"));
                assert_eq!(
                    evaluated.start(&[])?.run(
                        &mut Recorder::new(&mut h1, |req, reply| {
                            trace.push(Record::capture(req, reply));
                            Ok(())
                        }),
                        16_384
                    ),
                    expected
                );
                assert!(
                    matches!(trace.last().map(|r| &r.request), Some(Request::ReadMem(a, m)) if *a == address && m.width == Width::B32)
                );
                let mut replay = ir_eval::trace::Replay::new(trace.into_iter());
                assert_eq!(compiled.start(&[])?.run(&mut replay, 512), expected);
                replay.finish()?;
                assert_eq!(compiled.start(&[])?.run(&mut h2, 512), expected);
                for host in [h1, h2] {
                    assert_eq!(host.regs, fault.regs);
                    assert_eq!(host.bytes, fault.bytes);
                }
            }
            let (mut env, mut native_env) = (initial.clone(), initial.clone());
            let (mut trace, mut native_trace) = (Vec::new(), Vec::new());
            let exit = reference.start(&[])?.run(
                &mut Recorder::new(&mut env, |event, reply| {
                    trace.push(Record::capture(event, reply));
                    Ok(())
                }),
                16_384,
            );
            let native_exit = native.start(&[])?.run(
                &mut Recorder::new(&mut native_env, |event, reply| {
                    native_trace.push(Record::capture(event, reply));
                    Ok(())
                }),
                512,
            );
            let name = format!("{}-{n}", self.name);
            assert_eq!(native_exit, exit, "{name}: exit");
            assert_eq!(exit?, Exit::IndirectJump(self.stop()), "{name}: sentinel");
            assert_eq!(native_trace, trace, "{name}: exact IR events and replies");
            assert_eq!(native_env.bytes, env.bytes, "{name}: all RAM");
            assert_eq!(native_env.regs, env.regs, "{name}: all registers");
            // L1 intentionally promotes registers. Compare its complete event
            // stream against its own interpreter, and guest state against L0.
            let (mut h1, mut h2) = (initial.clone(), initial.clone());
            let mut l1_trace = Vec::new();
            let l1_exit = evaluated.start(&[])?.run(
                &mut Recorder::new(&mut h1, |event, reply| {
                    l1_trace.push(Record::capture(event, reply));
                    Ok(())
                }),
                16_384,
            )?;
            let mut replay = ir_eval::trace::Replay::new(l1_trace.into_iter());
            assert_eq!(compiled.start(&[])?.run(&mut replay, 512)?, l1_exit);
            replay.finish()?;
            assert_eq!(
                compiled.start(&[])?.run(&mut h2, 512)?,
                Exit::IndirectJump(self.stop())
            );
            assert_eq!(h2.regs, env.regs);
            assert_eq!(h2.bytes, env.bytes);

            println!(
                "case {name} {} {:x} {:x}",
                self.name, self.entry.pc, self.ram_base
            );
            print_bytes("code", self.code);
            self.print_regs("initial_regs", &initial);
            self.print_regs("final_regs", &native_env);
            print_bytes("initial_ram", &initial.bytes);
            print_bytes("final_ram", &native_env.bytes);
            print!("pcs {:x}", self.entry.pc);
            for record in &native_trace {
                if let Request::WriteReg(reg, value) = &record.request
                    && *reg == self.pc
                    && value.low_u64() != self.stop().pc
                {
                    print!(" {:x}", value.low_u64());
                }
            }
            println!();

            // The chosen ARM/Thumb accesses are naturally aligned in ordinary RAM,
            // so the GBA bus does not change their addresses, sizes or values.
            print!("accesses");
            let mut accesses = 0;
            for record in &native_trace {
                let (kind, address, access, value) = match (&record.request, &record.outcome) {
                    (Request::ReadMem(addr, access), Ok(Some(value))) => ('r', addr, access, value),
                    (Request::WriteMem(addr, access, value), Ok(None)) => {
                        ('w', addr, access, value)
                    }
                    _ => continue,
                };
                assert_eq!(access.width, Width::B32);
                assert_eq!(access.endian, self.endian);
                assert_eq!(address % 4, 0);
                print!(" {kind}:{address:x}:4:{:x}", value.low_u64());
                accesses += 1;
            }
            assert_eq!(accesses, 2 * n, "{name}: one read and write per iteration");
            println!();
        }
        Ok(())
    }
}

fn print_bytes(label: &str, bytes: &[u8]) {
    print!("{label} ");
    for byte in bytes {
        print!("{byte:02x}");
    }
    println!();
}

fn emit_object(path: &Path) -> Result<(), String> {
    let f = parse(
        "fn @aot(%n: bv64, %seed: bv64) -> bv64 {
        entry:
            jump step(%n, %seed)
        step(%remaining: bv64, %acc: bv64):
            %zero: bv1 = eq %remaining, 0:bv64
            %n1: bv64 = sub %remaining, 1:bv64
            %mix: bv64 = xor %acc, %remaining
            %acc1: bv64 = add %mix, 3:bv64
            br_if %zero, done(%acc), step(%n1, %acc1)
        done(%result: bv64):
            write_reg[4, bv64] %result
            ret %result
    }",
    )?;
    let layout = Layout::new(&f)?;
    std::fs::write(path, compile_object(&f)?).map_err(|error| error.to_string())?;
    println!("#define FRAME_WORDS {}", layout.words());
    println!("#define N_SLOT {}", layout.slot(f.params[0].id));
    println!("#define SEED_SLOT {}", layout.slot(f.params[1].id));
    println!(
        "#define RESULT_SLOT {}",
        layout.slot(f.blocks[2].params[0].id)
    );
    println!("#define STATUS_FAILED UINT32_C({FAILED})");
    println!("#define STATUS_FUEL UINT32_C({FUEL})");
    Ok(())
}

fn emit_window_object(path: &Path) -> Result<(), String> {
    let f = parse(
        "fn @windows(%src: bv64, %dst: bv64) -> bv32 {
        entry:
            %v: bv32 = read_mem[bv32, be, align=1] %src
            write_mem[bv32, le, align=1] %dst, %v
            jump observe
        observe:
            barrier[fence]
            jump done
        done:
            ret %v
    }",
    )?;
    let layout = Layout::new(&f)?;
    let bytes = compile_object_with(&f, CompileOptions { fast_regions: 2 })?;
    std::fs::write(path, bytes).map_err(|error| error.to_string())?;
    println!("#define FRAME_WORDS {}", layout.words());
    println!("#define SRC_SLOT {}", layout.slot(f.params[0].id));
    println!("#define DST_SLOT {}", layout.slot(f.params[1].id));
    println!(
        "#define RESULT_SLOT {}",
        layout.slot(f.blocks[0].insts[0].results[0].id)
    );
    println!("#define STATUS_FAILED UINT32_C({FAILED})");
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    match args.as_slice() {
        [] => (),
        [mode, path] if mode == "--emit-object" => return emit_object(Path::new(path)),
        [mode, path] if mode == "--emit-window-object" => {
            return emit_window_object(Path::new(path));
        }
        _ => return Err("usage: parity [--emit-object FILE | --emit-window-object FILE]".into()),
    }
    for (name, context, code) in [
        ("arm", arch_common::registers::gba::ARM, ARM),
        ("thumb", arch_common::registers::gba::THUMB, THUMB),
    ] {
        Guest {
            name,
            lifter: &arch_gba::Gba,
            entry: Address {
                context,
                pc: 0x0800_0000,
            },
            code,
            ram_base: 0x0200_0000,
            pc: arch_common::registers::gba::PC,
            pointer: RegId(0),
            count: RegId(1),
            endian: Endian::Little,
            reg_count: 48,
        }
        .run()?;
    }
    Guest {
        name: "x86",
        lifter: &arch_x86::X86,
        entry: Address {
            context: ContextId(0),
            pc: 0x1_0010_0000,
        },
        code: X86,
        ram_base: 0x1_0020_0000,
        pc: arch_common::registers::x86::RIP,
        pointer: RegId(7),
        count: RegId(1),
        endian: Endian::Little,
        reg_count: 48,
    }
    .run()?;
    Guest {
        name: "mips",
        lifter: &arch_mips::Vr4300,
        entry: Address {
            context: arch_common::registers::mips::MIPS,
            pc: 0xffff_ffff_8010_0000,
        },
        code: MIPS,
        ram_base: 0xffff_ffff_8020_0000,
        pc: arch_common::registers::mips::PC,
        pointer: RegId(1),
        count: RegId(2),
        endian: Endian::Big,
        // The integer fixture checks every GPR, HI, LO and PC, not COP1 state.
        reg_count: arch_common::registers::mips::PC.0 + 1,
    }
    .run()
}
