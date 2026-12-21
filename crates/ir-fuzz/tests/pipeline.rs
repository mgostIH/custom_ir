//! Bounded deterministic pipeline seam oracle:
//! discover -> prepare_module -> CanonicalBodies -> analyze_body_region -> export -> reopen,
//! plus observable equivalence against `ir-eval`.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Lifted, abi::AAPCS, registers::gba::THUMB};
use ir_analysis::{
    discover::{Limits, Tails, discover_scoped},
    frame::FrameContract,
    module::{AnalysisTimes, CanonicalBodies, Region, analyze_body_region},
    specialization::Counts,
    view::{IrView, prepare_module},
};
use ir_core::{
    ast::{Bits, RegId, Width},
    provenance::{Address, Provenance},
    text::parse,
};
use ir_eval::{Event, Executable, Exit, MachineEnv};
use ir_index::{
    Header, Index, SemanticContract,
    whole::{BuildOptions, build_products},
};

struct RegEnv {
    regs: BTreeMap<RegId, Bits>,
    mem: BTreeMap<u64, u8>,
}

impl RegEnv {
    fn new(r0: u32, r1: u32) -> Self {
        let mut regs = BTreeMap::new();
        regs.insert(RegId(0), Bits::from_u64(Width::B32, r0.into()));
        regs.insert(RegId(1), Bits::from_u64(Width::B32, r1.into()));
        Self { regs, mem: BTreeMap::new() }
    }
}

impl MachineEnv for RegEnv {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(reg, width) => {
                Ok(Some(self.regs.get(&reg).cloned().unwrap_or_else(|| Bits::from_u64(width, 0))))
            }
            Event::WriteReg(reg, value) => {
                self.regs.insert(reg, value.clone());
                Ok(None)
            }
            Event::ReadMem(addr, access) => {
                let n = usize::from(access.width.bits() / 8);
                let mut v = 0u64;
                for i in 0..n {
                    let b = u64::from(*self.mem.get(&addr.wrapping_add(i as u64)).unwrap_or(&0));
                    v |= b << (i * 8);
                }
                Ok(Some(Bits::from_u64(access.width, v)))
            }
            Event::WriteMem(addr, access, value) => {
                let n = usize::from(access.width.bits() / 8);
                let v = value.low_u64();
                for i in 0..n {
                    self.mem.insert(addr.wrapping_add(i as u64), ((v >> (i * 8)) & 0xff) as u8);
                }
                Ok(None)
            }
            other @ (Event::ReadInput(..)
            | Event::Trap(_)
            | Event::Barrier(_)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..)) => Err(format!("unexpected event {other:?}")),
        }
    }
}

const CASES: &[(&str, &str)] = &[
    ("const_zero", "fn @c0() -> () { entry: write_reg[0, bv32] 0:bv32\n ret }"),
    ("add_imm", "fn @c1() -> () { entry: %0: bv32 = read_reg[0, bv32]\n %1: bv32 = add %0, 7:bv32\n write_reg[0, bv32] %1\n ret }"),
    ("sub_regs", "fn @c2() -> () { entry: %0: bv32 = read_reg[0, bv32]\n %1: bv32 = read_reg[1, bv32]\n %2: bv32 = sub %0, %1\n write_reg[0, bv32] %2\n ret }"),
    ("xor_fold", "fn @c3() -> () { entry: %0: bv32 = read_reg[0, bv32]\n %1: bv32 = xor %0, %0\n write_reg[0, bv32] %1\n ret }"),
    ("and_mask", "fn @c4() -> () { entry: %0: bv32 = read_reg[0, bv32]\n %1: bv32 = and %0, 0xff:bv32\n write_reg[0, bv32] %1\n ret }"),
    ("or_bits", "fn @c5() -> () { entry: %0: bv32 = read_reg[0, bv32]\n %1: bv32 = or %0, 0x10:bv32\n write_reg[0, bv32] %1\n ret }"),
    ("shl_two", "fn @c6() -> () { entry: %0: bv32 = read_reg[0, bv32]\n %1: bv32 = shl %0, 2:bv32\n write_reg[0, bv32] %1\n ret }"),
    ("branch_select", "fn @c7() -> () { entry: %0: bv32 = read_reg[0, bv32]\n %c: bv1 = eq %0, 0:bv32\n br_if %c, z, nz\n z: write_reg[0, bv32] 1:bv32\n ret\n nz: write_reg[0, bv32] 2:bv32\n ret }"),
    ("diamond_join", "fn @c8() -> () { entry: %0: bv32 = read_reg[0, bv32]\n %c: bv1 = ult %0, 5:bv32\n br_if %c, a, b\n a: %x: bv32 = add %0, 1:bv32\n jump j(%x)\n b: %y: bv32 = add %0, 3:bv32\n jump j(%y)\n j(%r: bv32): write_reg[0, bv32] %r\n ret }"),
    ("counted_loop", "fn @c9() -> () { entry: %n: bv32 = read_reg[0, bv32]\n %m: bv32 = and %n, 3:bv32\n jump lp(0:bv32, 0:bv32)\n lp(%i: bv32, %s: bv32): %c: bv1 = ult %i, %m\n br_if %c, body, done\n body: %ni: bv32 = add %i, 1:bv32\n %ns: bv32 = add %s, %ni\n jump lp(%ni, %ns)\n done: write_reg[0, bv32] %s\n ret }"),
    ("mem_roundtrip", "fn @c10() -> () { entry: %0: bv32 = read_reg[0, bv32]\n write_mem[bv32, le, align=4] 0x2000:bv32, %0\n %1: bv32 = read_mem[bv32, le, align=4] 0x2000:bv32\n write_reg[0, bv32] %1\n ret }"),
    ("mul_add", "fn @c11() -> () { entry: %0: bv32 = read_reg[0, bv32]\n %1: bv32 = read_reg[1, bv32]\n %2: bv32 = mul %0, 3:bv32\n %3: bv32 = add %2, %1\n write_reg[0, bv32] %3\n ret }"),
];

fn run_obs(f: &ir_core::ast::Function, r0: u32, r1: u32) -> Result<(u64, BTreeMap<u64, u8>), String> {
    let mut env = RegEnv::new(r0, r1);
    let exe = Executable::new(f)?;
    let mut m = exe.start(&[])?;
    let out = m.run(&mut env, 1000)?;
    assert!(matches!(out, Exit::Return(_)), "unexpected exit {out:?}");
    let r = env.regs.get(&RegId(0)).map_or(0, Bits::low_u64);
    Ok((r, env.mem))
}

#[test]
fn twelve_case_pipeline_preserves_eval_and_roundtrips_index() -> Result<(), String> {
    for (idx, (name, src)) in CASES.iter().enumerate() {
        let entry = Address { context: THUMB, pc: 0x0800_0000 + (idx as u64) * 0x100 };
        let raw = parse(src)?;
        let discovery = discover_scoped(
            &[entry],
            &AAPCS,
            &[],
            Limits { max_functions: 1, ..Default::default() },
            |_, at| Ok((at == entry).then(|| Lifted::new(raw.clone(), Provenance::new(), 4))),
            None,
            Tails::REFUSED,
        )?;
        let canonical = discovery.bodies.get(&entry).ok_or("missing discovered body")?;
        let prepared = prepare_module(&discovery, &AAPCS, FrameContract::default(), IrView::Canonical)?;
        let region = ir_analysis::body::BodyRegion {
            bodies: prepared.bodies.clone().into_owned(),
        };
        let witness = CanonicalBodies::try_from_region(&region).map_err(|e| e.to_string())?;
        let mut exports = BTreeMap::new();
        let _analysis = analyze_body_region(
            witness,
            &AAPCS,
            100_000,
            None,
            Region {
                imports: &BTreeMap::new(),
                wanted: &BTreeSet::from([entry]),
                exports: &mut exports,
                times: &mut AnalysisTimes::default(),
                frame_contract: FrameContract::default(),
                guard: None,
                counts: &mut Counts::default(),
                code: None,
                footprint_only: false,
            },
        )
        .map_err(|e| e.to_string())?;

        for (r0, r1) in [(0, 0), (3, 5), (0xffff_fffe, 7)] {
            assert_eq!(
                run_obs(&raw, r0, r1)?,
                run_obs(canonical.function(), r0, r1)?,
                "observable mismatch in {name} for ({r0}, {r1})"
            );
        }

        let (rows, _, _) = build_products(
            &BTreeMap::from([(entry, (*name).into())]),
            &AAPCS,
            &[],
            Limits { max_functions: 1, ..Default::default() },
            BuildOptions::default(),
            None,
            |at| {
                discover_scoped(
                    &[at],
                    &AAPCS,
                    &[],
                    Limits { max_functions: 1, ..Default::default() },
                    |_, addr| Ok((addr == entry).then(|| Lifted::new(raw.clone(), Provenance::new(), 4))),
                    None,
                    Tails::REFUSED,
                )
            },
        )?;
        assert_eq!(rows.len(), 1, "expected 1 published row for {name}");
        assert_eq!(rows[0].name, *name);
        let index = Index {
            header: Header {
                semantic_contract: SemanticContract {
                    sha1: "0".repeat(40),
                    isa: "gba".into(),
                    abi: "aapcs".into(),
                    ..Default::default()
                },
                ..Default::default()
            },
            functions: rows,
            ..Default::default()
        };
        let mut buf1 = Vec::new();
        index.write(&mut buf1)?;
        let reopened = Index::read(buf1.as_slice())?;
        assert_eq!(reopened.functions, index.functions, "row mismatch after reopen in {name}");
        let mut buf2 = Vec::new();
        reopened.write(&mut buf2)?;
        assert_eq!(buf1, buf2, "non-deterministic export/reopen in {name}");
    }
    Ok(())
}
