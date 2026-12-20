use ir_core::{
    ast::{Bits, Endian, RegId, Width},
    provenance::Address,
    text::parse,
};
use ir_sat::{
    receipt::{
        self, Axiom, Base, ByteFootprint, ByteSpan, ExactMethod, MachineKind, Program, PureSymbol,
        Request, SymbolId,
    },
    spec::{BinaryExit, Byte, Contract, MemoryWord, Output, Region, RegionKind, WordInit},
};
use std::{collections::BTreeMap, num::NonZeroU64};

pub const IMAGE: u64 = 0x400000;
pub const OWNER: u64 = IMAGE + 0x1000;
pub const FACTORY: u64 = IMAGE + 0x1080;
pub const ALLOC: u64 = IMAGE + 0x10c0;
pub const HELPER: u64 = IMAGE + 0x1100;
pub const SECOND: u64 = IMAGE + 0x1140;
pub const FIRST: u64 = IMAGE + 0x1180;
pub const METHOD: u64 = IMAGE + 0x11a0;
pub const TABLE: u64 = IMAGE + 0x2000;
pub const OBJECT: u64 = IMAGE + 0x3000;
pub const SP: u64 = 0x7ff8;

pub fn at(pc: u64) -> Address {
    Address {
        context: arch_common::registers::x86::LONG,
        pc,
    }
}
#[derive(Clone, Copy, Debug, Default)]
pub struct Variant {
    pub earlier: bool,
    pub symbolic: bool,
    pub unknown: bool,
    pub bad_provider_sp: bool,
    pub bad_factory_sp: bool,
    pub stack_in_image: bool,
    pub other_arg: bool,
    pub restore: bool,
    pub retire: bool,
    pub publish: bool,
    pub second: bool,
    pub missing_prefix: bool,
    pub conditional: bool,
}
pub struct Fixture {
    pub text: Vec<u8>,
    pub table: Vec<u8>,
    pub ranges: BTreeMap<u64, usize>,
    pub resume: u64,
    pub dispatch: u64,
    pub arg: u64,
    variant: Variant,
}
fn call(v: &mut Vec<u8>, start: u64, to: u64) {
    v.push(0xe8);
    v.extend(
        i32::try_from(to as i64 - (start + v.len() as u64 + 4) as i64)
            .expect("fixture rel32")
            .to_le_bytes(),
    );
}
impl Fixture {
    pub fn new(variant: Variant) -> Self {
        let mut text = vec![0xcc; 0x200];
        let mut ranges = BTreeMap::new();
        let mut put = |pc: u64, bytes: &[u8]| {
            let start = (pc - OWNER) as usize;
            text[start..start + bytes.len()].copy_from_slice(bytes);
            ranges.insert(pc, bytes.len());
        };
        let arg = OBJECT + if variant.earlier { 7 } else { 8 };
        // push rbx; lea rsp,[rsp-32]; call factory; mov rbx,rax
        let mut caller = vec![0x53, 0x48, 0x8d, 0x64, 0x24, 0xe0];
        call(&mut caller, OWNER, FACTORY);
        caller.extend([0x48, 0x89, 0xc3]);
        if variant.second {
            call(&mut caller, OWNER, SECOND);
        }
        if variant.symbolic {
            caller.extend([0x48, 0x8d, 0x0c, 0x33]); // [rbx+rsi]
        } else if variant.other_arg {
            caller.extend([0x48, 0x8d, 0x53, 8]); // rdx, not rcx
        } else {
            caller.extend([0x48, 0x8d, 0x4b, (arg - OBJECT) as u8]);
        }
        call(&mut caller, OWNER, HELPER);
        let resume = OWNER + caller.len() as u64;
        caller.extend([0x48, 0x89, 0xd9, 0x48, 0x8b, 0x03]); // rcx=rbx; rax=[rbx]
        // Materialize the address of the selected word before dispatch.
        // This is a result-flow demand, not an independent syntactic slot join.
        caller.extend([
            0x48,
            0x8d,
            0x40,
            if variant.missing_prefix { 16 } else { 8 },
        ]);
        let dispatch = OWNER + caller.len() as u64;
        caller.extend([0xff, 0x10, 0x48, 0x8d, 0x64, 0x24, 0x20, 0x5b, 0xc3]);
        put(OWNER, &caller);
        let mut factory = vec![0x48, 0x8d, 0x64, 0x24, 0xd8];
        call(&mut factory, FACTORY, ALLOC);
        factory.extend([0x48, 0xc7, 0x00]);
        factory.extend((TABLE as u32).to_le_bytes());
        factory.extend([0x48, 0x8d, 0x64, 0x24, if variant.bad_factory_sp { 0x38 } else { 0x28 }, 0xc3]);
        put(FACTORY, &factory);
        let mut allocator = vec![0x48, 0xb8];
        allocator.extend(OBJECT.to_le_bytes());
        if variant.bad_provider_sp {
            allocator.extend([0x48, 0x8d, 0x64, 0x24, 0x10]);
        }
        allocator.push(0xc3);
        put(
            ALLOC,
            if variant.unknown {
                &[0x48, 0x89, 0xf0, 0xc3]
            } else {
                &allocator
            },
        );
        // A genuine indexed machine writer. The local scalar slice loses
        // the register index, while the independent proof sees r10 = 4.
        let mut body = vec![0x49, 0xba, 4, 0, 0, 0, 0, 0, 0, 0];
        if variant.retire {
            // Invalidate the old receiver on release; the external lifetime
            // inventory must veto this before any write-set refinement.
            body.extend([0x48, 0xc7, 0x41, 0xf8, 0, 0, 0, 0]);
        }
        if variant.restore {
            for v in [0, TABLE as u32] {
                body.extend([0xc7, 0x41, 0xf8]);
                body.extend(v.to_le_bytes());
            }
        }
        body.extend([0xc7, 0x01, 42, 0, 0, 0, 0x42, 0xc7, 0x04, 0x11, 43, 0, 0, 0]);
        if variant.publish {
            body.extend([0x48, 0x89, 0x09]);
        } // publish pointer through arg
        body.push(0xc3);
        put(HELPER, &body);
        put(SECOND, &[0xc3]);
        put(FIRST, &[0xc3]);
        put(METHOD, &[0xb8, 7, 0, 0, 0, 0xc3]);
        let table = [FIRST, METHOD].map(u64::to_le_bytes).concat();
        Self {
            text,
            table,
            ranges,
            resume,
            dispatch,
            arg,
            variant,
        }
    }
    pub fn programs(
        &self,
        file: &[u8],
        start: usize,
    ) -> Result<BTreeMap<Address, Program>, String> {
        self.ranges
            .iter()
            .map(|(&pc, &len)| {
                let offset = start + (pc - OWNER) as usize;
                let code = &file[offset..offset + len];
                let windows = arch_x86::instruction_starts(code, pc)
                    .map(at)
                    .collect::<Vec<_>>();
                Ok((
                    at(pc),
                    Program::mapped(
                        MachineKind::X86Win64Pe32Plus,
                        &arch_common::abi::WIN64,
                        &arch_x86::assume_canonical_memory_and_control_targets(),
                        pc,
                        (file, IMAGE, code),
                        at(pc),
                        &windows,
                    )?,
                ))
            })
            .collect()
    }
    pub fn bound(&self) -> ByteFootprint {
        let (displacement, len) = if self.variant.restore || self.variant.retire {
            (-8, 16)
        } else {
            (0, 8)
        };
        ByteFootprint::bounded(vec![ByteSpan {
            base: Base::EntryReg(RegId(1)),
            displacement,
            len: NonZeroU64::new(len).expect("positive frame size"),
        }])
        .expect("affine writer footprint")
    }
    pub fn plan(
        &self,
        dir: &std::path::Path,
        helper: &Program,
    ) -> Result<receipt::Plan, receipt::Refusal> {
        let fixed = |x| WordInit::Fixed(Bits::from_u64(Width::B64, x));
        let sp = if self.variant.stack_in_image { IMAGE + 0x1008 } else { SP };
        let mut stack: Vec<_> = self.resume.to_le_bytes().map(Byte::fixed).into();
        stack.resize(40, Byte::ANY);
        let free = || WordInit::Range {
            width: Width::B64,
            lo: 0,
            hi: u64::MAX,
        };
        let expected = if self.variant.publish { self.arg } else { 42 };
        let contract = Contract {
            registers: [
                (arch_common::registers::x86::RSP, fixed(sp)),
                (RegId(1), fixed(self.arg)),
                (RegId(10), free()),
                (arch_common::registers::x86::RIP, free()),
            ]
            .into(),
            regions: vec![
                Region {
                    base: sp,
                    kind: RegionKind::Ram,
                    bytes: stack,
                },
                Region {
                    base: OBJECT,
                    kind: RegionKind::Ram,
                    bytes: vec![Byte::ANY; 16],
                },
            ],
            binary_exit: BinaryExit::Indirect(at(self.resume)),
            outputs: vec![(
                Output::Memory(MemoryWord {
                    address: self.arg,
                    width: Width::B32,
                    endian: Endian::Little,
                }),
                Output::Return(0),
            )],
            ..Default::default()
        };
        let mut request = Request::verification(
            helper.clone(),
            parse(&format!(
                "fn @stored() -> bv32 {{ entry: ret {expected}:bv32 }}"
            ))?,
            contract,
            ExactMethod::ExactSmtUnsat,
        )?;
        if self.variant.conditional {
            request.premises.push(Axiom::Pure(PureSymbol {
                id: SymbolId::new(1, 2),
                arguments: Box::new([Width::B64]),
                results: Box::new([Width::B64]),
            }));
        }
        let requests = [request];
        receipt::publish(dir, &requests)?;
        receipt::admit(dir, &requests)
    }
    pub fn execute(&self, code: &BTreeMap<Address, Program>) -> Result<Address, String> {
        use ir_eval::{Executable, Exit, Step, memory::Ram};
        fn run(
            code: &BTreeMap<Address, Program>,
            entry: Address,
            ram: &mut Ram,
            depth: usize,
        ) -> Result<Option<Address>, String> {
            assert!(depth < 4);
            let sp = ram.regs[&arch_common::registers::x86::RSP].low_u64() as usize;
            let token = u64::from_le_bytes(*ram.bytes[sp..].first_chunk().ok_or("short stack")?);
            let mut m = Executable::new(code[&entry].original().function())?.start(&[])?;
            for _ in 0..96 {
                let Step::Exit(exit) = m.step(ram)? else {
                    continue;
                };
                match exit {
                    Exit::Call(a) if a.pc == METHOD || a.pc == FIRST => return Ok(Some(a)),
                    Exit::Call(a) => assert_eq!(run(code, a, ram, depth + 1)?, None),
                    Exit::IndirectJump(target) => {
                        assert_eq!(target, at(token));
                        assert_eq!(ram.regs[&arch_common::registers::x86::RSP].low_u64(), sp as u64 + 8);
                        return Ok(None);
                    }
                    other @ (Exit::Return(_) | Exit::Trap(_)) => {
                        return Err(format!("unexpected machine exit {other:?}"));
                    }
                }
            }
            Err("machine oracle fuel".into())
        }
        let mut ram = Ram {
            bytes: vec![0; OBJECT as usize + 16],
            ..Default::default()
        };
        ram.bytes[TABLE as usize..TABLE as usize + 16].copy_from_slice(&self.table);
        ram.regs
            .insert(arch_common::registers::x86::RSP, Bits::from_u64(Width::B64, SP + 48));
        ram.regs.insert(RegId(3), Bits::from_u64(Width::B64, 0));
        let target = run(code, at(OWNER), &mut ram, 0)?.ok_or("no dispatch")?;
        assert_eq!(
            &ram.bytes[OBJECT as usize + 8..OBJECT as usize + 16],
            &[42, 0, 0, 0, 43, 0, 0, 0]
        );
        Ok(target)
    }
}
