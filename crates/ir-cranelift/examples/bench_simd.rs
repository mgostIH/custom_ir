//! Release benchmark & callback-breakdown driver comparing `ir-eval` vs `ir-cranelift`
//! (`run` and `run_fast`) on synthetic loops and real lifted `x64_modern` ELF functions.
use arch_common::{Lifter, Window};
use ir_core::{
    ast::{Bits, ContextId, Endian, Function, Op, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_cranelift::{CompileOptions, FastAlignment, FastMemoryEnv, FastRegion, Layout, Native};
use ir_eval::{Event, Executable, MachineEnv};
use object::{Object, ObjectSection, ObjectSymbol};
use std::{
    cell::Cell,
    collections::BTreeMap,
    fs,
    path::Path,
    time::Instant,
};

enum SlabBacking<'m> {
    Writable(&'m [Cell<u8>]),
    Readonly(&'m [u8]),
}

impl SlabBacking<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Writable(s) => s.len(),
            Self::Readonly(s) => s.len(),
        }
    }
    fn get(&self, idx: usize) -> u8 {
        match self {
            Self::Writable(s) => s[idx].get(),
            Self::Readonly(s) => s[idx],
        }
    }
}

struct Slab<'m> {
    base: u64,
    bytes: SlabBacking<'m>,
}

struct BenchHost<'m> {
    slabs: Vec<Slab<'m>>,
    regions: Vec<FastRegion<'m>>,
    regs: BTreeMap<RegId, Bits>,
    callbacks: u64,
    mem_callbacks: u64,
    reg_callbacks: u64,
}

impl<'m> BenchHost<'m> {
    fn new(slabs: Vec<Slab<'m>>, regs: BTreeMap<RegId, Bits>) -> Self {
        let mut regions = Vec::with_capacity(slabs.len().min(4));
        for s in slabs.iter().take(4) {
            let reg = match s.bytes {
                SlabBacking::Writable(cells) => {
                    FastRegion::writable(s.base, cells, FastAlignment::AccessAlign)
                }
                SlabBacking::Readonly(raw) => {
                    FastRegion::readonly(s.base, raw, FastAlignment::AccessAlign)
                }
            };
            regions.push(reg);
        }
        Self { slabs, regions, regs, callbacks: 0, mem_callbacks: 0, reg_callbacks: 0 }
    }

    fn reset_counts(&mut self) {
        self.callbacks = 0;
        self.mem_callbacks = 0;
        self.reg_callbacks = 0;
    }

    fn find(&self, addr: u64, len: usize) -> Option<(&Slab<'m>, usize)> {
        for s in &self.slabs {
            if addr >= s.base {
                let off = usize::try_from(addr - s.base).ok()?;
                if off.checked_add(len).is_some_and(|e| e <= s.bytes.len()) {
                    return Some((s, off));
                }
            }
        }
        None
    }
}

impl<'m> MachineEnv for BenchHost<'m> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        self.callbacks += 1;
        match event {
            Event::ReadReg(r, _) => {
                self.reg_callbacks += 1;
                if let Some(v) = self.regs.get(&r) {
                    return Ok(Some(v.clone()));
                }
                let w = arch_x86::X86.register(r).map_or(Width::B64, |d| d.width);
                Ok(Some(Bits::from_u64(w, 0)))
            }
            Event::WriteReg(r, v) => {
                self.reg_callbacks += 1;
                self.regs.insert(r, v.clone());
                Ok(None)
            }
            Event::ReadInput(_, w) => Ok(Some(Bits::from_u64(w, 0))),
            Event::ReadMem(addr, acc) => {
                self.mem_callbacks += 1;
                let len = usize::from(acc.width.bits() / 8);
                let (s, off) = self
                    .find(addr, len)
                    .ok_or_else(|| format!("unmapped read {addr:#x} ({len}B)"))?;
                let mut raw: Vec<u8> = (0..len).map(|i| s.bytes.get(off + i)).collect();
                if acc.endian == Endian::Big {
                    raw.reverse();
                }
                Ok(Some(Bits::from_le_bytes(acc.width, &raw)))
            }
            Event::WriteMem(addr, acc, val) => {
                self.mem_callbacks += 1;
                let len = usize::from(acc.width.bits() / 8);
                let (s, off) = self
                    .find(addr, len)
                    .ok_or_else(|| format!("unmapped write {addr:#x} ({len}B)"))?;
                let SlabBacking::Writable(cells) = s.bytes else {
                    return Err(format!("readonly write {addr:#x}"));
                };
                let mut raw = val.to_le_bytes();
                raw.resize(len, 0);
                if acc.endian == Endian::Big {
                    raw.reverse();
                }
                for (c, b) in cells[off..off + len].iter().zip(raw) {
                    c.set(b);
                }
                Ok(None)
            }
            Event::Barrier(_) => Ok(None),
            Event::Trap(reason) => Err(format!("trap {reason:?}")),
            Event::DeviceRead(..) | Event::DeviceWrite(..) => Err("unexpected device event".into()),
        }
    }
}

impl<'m> FastMemoryEnv<'m> for BenchHost<'m> {
    fn fast_regions(&self) -> &[FastRegion<'m>] {
        &self.regions
    }
}

fn callback_op_breakdown(f: &Function) -> BTreeMap<&'static str, usize> {
    let mut map = BTreeMap::new();
    for b in &f.blocks {
        for inst in &b.insts {
            let key = match &inst.op {
                Op::Extract { .. } => "extract",
                Op::Concat => "concat",
                Op::LaneMap { .. } => "lane_map",
                Op::ByteSelect => "byte_select",
                Op::ReadMem(_) | Op::WriteMem(_) => "mem",
                Op::Fp(_) => "fp",
                Op::ReadReg(..) | Op::WriteReg(..) => "reg",
                Op::ReadInput(..) => "input",
                Op::Barrier(_) => "barrier",
                Op::Observe(_)
                | Op::Const(_)
                | Op::Unary(_)
                | Op::Binary(_)
                | Op::Adc
                | Op::Sbb
                | Op::Select
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::Havoc(_)
                | Op::Trap(_)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..) => "other",
            };
            *map.entry(key).or_insert(0) += 1;
        }
    }
    map
}

fn lift_elf_fn(path: &Path, sym_name: &str) -> Result<(Function, u64, Vec<u8>), String> {
    let data = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let obj = object::File::parse(&*data).map_err(|e| e.to_string())?;
    let sym = obj
        .symbols()
        .find(|s| s.name().ok() == Some(sym_name))
        .ok_or_else(|| format!("missing symbol {sym_name}"))?;
    let start = sym.address();
    let size = sym.size() as usize;
    let text = obj.section_by_name(".text").ok_or("missing .text")?;
    let t_base = text.address();
    let t_data = text.data().map_err(|e| e.to_string())?;
    let off = usize::try_from(start - t_base).map_err(|_| "bad offset")?;
    let code = &t_data[off..off + size];

    let rodata = obj.section_by_name(".rodata").ok_or("missing .rodata")?;
    let ro_base = rodata.address();
    let ro_data = rodata.data().map_err(|e| e.to_string())?.to_vec();

    let mut units = BTreeMap::new();
    let mut cursor = 0usize;
    while cursor < code.len() {
        let addr = Address { context: ContextId(0), pc: start + cursor as u64 };
        let bytes = &code[cursor..];
        let lifted = arch_x86::X86.lift(Window { address: addr, bytes })?;
        if lifted.len == 0 || lifted.len > bytes.len() {
            return Err(format!("invalid lift length at {addr:?}"));
        }
        let is_ret = bytes[0] == 0xc3 && lifted.len == 1;
        units.insert(addr, lifted);
        cursor += units[&addr].len;
        if is_ret {
            break;
        }
    }
    let entry = Address { context: ContextId(0), pc: start };
    let l0 = ir_passes::cfg::link(entry, &units)?;
    let l1 = ir_passes::optimize(&l0)?;
    Ok((l1, ro_base, ro_data))
}

fn bench_case<F>(
    name: &str,
    f: &Function,
    args: &[Bits],
    iters: u32,
    interp_iters: u32,
    mut make_host: F,
) -> Result<(), String>
where
    F: FnMut() -> BenchHost<'static>,
{
    let layout = Layout::new(f)?;
    let t0 = Instant::now();
    let native = Native::compile_with(f, CompileOptions { fast_regions: 4 })?;
    let cold_us = t0.elapsed().as_micros();
    let t1 = Instant::now();
    let _native2 = Native::compile_with(f, CompileOptions { fast_regions: 4 })?;
    let warm_us = t1.elapsed().as_micros();
    let code_bytes = ir_cranelift::compile_object_with(f, CompileOptions { fast_regions: 4 })?.len();
    let interp = Executable::new(f)?;

    let mut h_i = make_host();
    let base_regs_i = h_i.regs.clone();
    let t_i = Instant::now();
    let mut ref_exit = None;
    for _ in 0..interp_iters {
        h_i.reset_counts();
        h_i.regs.clone_from(&base_regs_i);
        let mut m = interp.start(args)?;
        ref_exit = Some(m.run(&mut h_i, 100_000)?);
    }
    let interp_ns = t_i.elapsed().as_nanos() / u128::from(interp_iters);

    let mut h_s = make_host();
    let base_regs_s = h_s.regs.clone();
    let mut slow_cb = 0u64;
    let t_s = Instant::now();
    for _ in 0..iters {
        h_s.reset_counts();
        h_s.regs.clone_from(&base_regs_s);
        let mut m = native.start(args)?;
        let ex = m.run(&mut h_s, 10_000)?;
        assert_eq!(Some(ex), ref_exit, "{name}: slow exit mismatch");
        slow_cb = h_s.callbacks;
    }
    let slow_ns = t_s.elapsed().as_nanos() / u128::from(iters);

    let mut h_f = make_host();
    let base_regs_f = h_f.regs.clone();
    let mut fast_cb = 0u64;
    let mut fast_mem_cb = 0u64;
    let t_f = Instant::now();
    for _ in 0..iters {
        h_f.reset_counts();
        h_f.regs.clone_from(&base_regs_f);
        let mut m = native.start(args)?;
        let ex = m.run_fast(&mut h_f, 10_000)?;
        assert_eq!(Some(ex), ref_exit, "{name}: fast exit mismatch");
        fast_cb = h_f.callbacks;
        fast_mem_cb = h_f.mem_callbacks;
    }
    let fast_ns = t_f.elapsed().as_nanos() / u128::from(iters);
    let ops: usize = f.blocks.iter().map(|b| b.insts.len()).sum();
    let counts = callback_op_breakdown(f);
    // Note: `code.rs` caches `OwnedTargetIsa` in a `OnceLock`, so only the first benchmark's
    // `cold_us` includes ISA construction; later rows measure compile latency with cached ISA.
    println!(
        "{name:22} ops={ops:4} frame={:4} obj={code_bytes:6}B c1={cold_us:6}us c2={warm_us:6}us | \
         interp={interp_ns:7}ns slow={slow_ns:6}ns(cb={slow_cb:4}) fast={fast_ns:6}ns(cb={fast_cb:4},mem_cb={fast_mem_cb:3}) | \
         hist={counts:?}",
        layout.words()
    );
    Ok(())
}

fn leak_cells(data: Vec<u8>) -> &'static [Cell<u8>] {
    let v: Vec<Cell<u8>> = data.into_iter().map(Cell::new).collect();
    Box::leak(v.into_boxed_slice())
}

fn leak_bytes(data: Vec<u8>) -> &'static [u8] {
    Box::leak(data.into_boxed_slice())
}

fn init_elf_regs(sp: u64, rdi: u64, rsi: u64, rdx: u64, rcx: u64, r8: u64) -> BTreeMap<RegId, Bits> {
    let mut m = BTreeMap::new();
    for (id, val) in [
        (arch_common::registers::x86::RSP, sp),
        (RegId(7), rdi),
        (RegId(6), rsi),
        (RegId(2), rdx),
        (RegId(1), rcx),
        (RegId(8), r8),
        (arch_common::registers::x86::MXCSR, 0x1f80),
    ] {
        let w = arch_x86::X86.register(id).map_or(Width::B64, |d| d.width);
        m.insert(id, Bits::from_u64(w, val));
    }
    m
}

fn main() -> Result<(), String> {
    let bench_root = std::env::var_os("IR_BENCHMARKS_DIR").map(std::path::PathBuf::from);
    let base_dir = bench_root.as_deref().map(|r| r.join("x64_modern/bin"));

    // 1. Scalar 64-iteration loop
    let scalar = parse(
        "fn @scalar(%dst: bv64, %src: bv64, %n: bv64) -> bv64 {
        entry:
            jump loop(%dst, %src, %n, 0:bv64)
        loop(%d: bv64, %s: bv64, %k: bv64, %acc: bv64):
            %done: bv1 = eq %k, 0:bv64
            br_if %done, exit(%acc), body
        body:
            %v: bv64 = read_mem[bv64, le, align=1] %s
            %x: bv64 = xor %v, %acc
            %a: bv64 = add %x, 0x9e3779b97f4a7c15:bv64
            write_mem[bv64, le, align=1] %d, %a
            %d2: bv64 = add %d, 8:bv64
            %s2: bv64 = add %s, 8:bv64
            %k2: bv64 = sub %k, 1:bv64
            jump loop(%d2, %s2, %k2, %a)
        exit(%out: bv64):
            ret %out
        }",
    )?;
    let buf_base = 0x10_0000u64;
    let buf_data: Vec<u8> = (0..8192).map(|i| (i * 17 + 3) as u8).collect();
    let s_slab = leak_cells(buf_data.clone());
    bench_case(
        "synth_scalar_64",
        &scalar,
        &[
            Bits::from_u64(Width::B64, buf_base + 2048),
            Bits::from_u64(Width::B64, buf_base),
            Bits::from_u64(Width::B64, 64),
        ],
        500,
        50,
        || BenchHost::new(vec![Slab { base: buf_base, bytes: SlabBacking::Writable(s_slab) }], BTreeMap::new()),
    )?;

    // 2. SSSE3 64-iteration loop (128b unaligned mem + byte_select + lane_map)
    let ssse3 = parse(
        "fn @ssse3(%dst: bv64, %src: bv64, %n: bv64, %idx: bv128) -> bv128 {
        entry:
            jump loop(%dst, %src, %n, 0:bv128)
        loop(%d: bv64, %s: bv64, %k: bv64, %acc: bv128):
            %done: bv1 = eq %k, 0:bv64
            br_if %done, exit(%acc), body
        body:
            %v: bv128 = read_mem[bv128, le, align=1] %s
            %sh: bv128 = byte_select %v, %idx
            %sum: bv128 = lane_map[bv32, add] %acc, %sh
            write_mem[bv128, le, align=1] %d, %sum
            %d2: bv64 = add %d, 16:bv64
            %s2: bv64 = add %s, 16:bv64
            %k2: bv64 = sub %k, 1:bv64
            jump loop(%d2, %s2, %k2, %sum)
        exit(%out: bv128):
            ret %out
        }",
    )?;
    let idx128 = Bits::from_le_bytes(Width::new(128).ok_or("128")?, &[3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12]);
    let s128_slab = leak_cells(buf_data.clone());
    bench_case(
        "synth_ssse3_64",
        &ssse3,
        &[
            Bits::from_u64(Width::B64, buf_base + 4097),
            Bits::from_u64(Width::B64, buf_base + 1),
            Bits::from_u64(Width::B64, 64),
            idx128,
        ],
        500,
        50,
        || BenchHost::new(vec![Slab { base: buf_base, bytes: SlabBacking::Writable(s128_slab) }], BTreeMap::new()),
    )?;

    // 3. AVX2 64-iteration loop (256b unaligned mem + xor + lane_map)
    let avx2 = parse(
        "fn @avx2(%dst: bv64, %src: bv64, %n: bv64, %mask: bv256) -> bv256 {
        entry:
            jump loop(%dst, %src, %n, 0:bv256)
        loop(%d: bv64, %s: bv64, %k: bv64, %acc: bv256):
            %done: bv1 = eq %k, 0:bv64
            br_if %done, exit(%acc), body
        body:
            %v: bv256 = read_mem[bv256, le, align=1] %s
            %x: bv256 = xor %v, %mask
            %sum: bv256 = lane_map[bv32, add] %acc, %x
            write_mem[bv256, le, align=1] %d, %sum
            %d2: bv64 = add %d, 32:bv64
            %s2: bv64 = add %s, 32:bv64
            %k2: bv64 = sub %k, 1:bv64
            jump loop(%d2, %s2, %k2, %sum)
        exit(%out: bv256):
            ret %out
        }",
    )?;
    let mask256 = Bits::from_le_bytes(Width::new(256).ok_or("256")?, &[0x5a; 32]);
    let s256_slab = leak_cells(buf_data);
    bench_case(
        "synth_avx2_64",
        &avx2,
        &[
            Bits::from_u64(Width::B64, buf_base + 4097),
            Bits::from_u64(Width::B64, buf_base + 1),
            Bits::from_u64(Width::B64, 64),
            mask256,
        ],
        500,
        50,
        || BenchHost::new(vec![Slab { base: buf_base, bytes: SlabBacking::Writable(s256_slab) }], BTreeMap::new()),
    )?;

    // 4. Real lifted ELF functions from x64_modern/bin
    let sp_base = 0x7000_0000u64;
    let stack = leak_cells({
        let mut s = vec![0u8; 4096];
        s[4096 - 8..].copy_from_slice(&0x0040_9000u64.to_le_bytes());
        s
    });
    let in_a_base = 0x20_0000u64;
    let in_b_base = 0x30_0000u64;
    let out_base = 0x40_0000u64;
    let fp32_bytes: Vec<u8> = [1.5f32, 2.25, -3.5, 4.75, 5.125, 6.5, 7.25, 8.0]
        .into_iter()
        .flat_map(f32::to_le_bytes)
        .collect();
    let in_a = leak_bytes(fp32_bytes.clone());
    let in_b = leak_bytes(fp32_bytes);
    let out_slab = leak_cells(vec![0u8; 128]);

    if let Some(base_dir) = base_dir.as_deref().filter(|p| p.is_dir()) {
        for (elf_name, sym) in [
            ("x64_sse2_v2.elf", "sse2_packed_fp32"),
            ("x64_sse2_v2.elf", "sse2_packed_int_nt"),
            ("x64_avx2_fma.elf", "avx2_int_lanes"),
            ("x64_avx2_fma.elf", "avx2_fp_fma"),
        ] {
            let (f, ro_base, ro_data) = lift_elf_fn(&base_dir.join(elf_name), sym)?;
            let ro_slab = leak_bytes(ro_data);
            let (rdx, rcx, r8) = (out_base, out_base + 32, out_base + 64);
            bench_case(
                sym,
                &f,
                &[],
                200,
                20,
                || {
                    let slabs = vec![
                        Slab { base: in_a_base, bytes: SlabBacking::Readonly(in_a) },
                        Slab { base: in_b_base, bytes: SlabBacking::Readonly(in_b) },
                        Slab { base: out_base, bytes: SlabBacking::Writable(out_slab) },
                        Slab { base: ro_base, bytes: SlabBacking::Readonly(ro_slab) },
                        Slab { base: sp_base, bytes: SlabBacking::Writable(stack) },
                    ];
                    BenchHost::new(slabs, init_elf_regs(sp_base + 4096 - 8, in_a_base, in_b_base, rdx, rcx, r8))
                },
            )?;
        }
    } else {
        eprintln!("note: set IR_BENCHMARKS_DIR to run real x64_modern ELF benchmarks");
    }
    Ok(())
}
