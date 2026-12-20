//! Run the original L1, not the canonical body used by the indexer.
use super::{WriteFootprint, classify_write, footprint_range_overlap};
use crate::{Completeness, FieldRef, PublishedSummary, GlobalFootprint, GlobalRegion, GlobalSpan, Mutation,
    whole::{BuildOptions, build_with_options}};
use arch_common::{Abi, Lifted};
use ir_analysis::discover::{Limits, discover};
use ir_core::{ast::{Bits, BlockId, Function, RegId, Width}, provenance::{Address, Provenance, Site, SourceInst}, text::parse};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

const DATA: GlobalRegion = GlobalRegion { start: 0x8000, end: 0x8100 };

fn index(abi: &Abi<'_>, bodies: &[(Address, &Function)], image: &[(u64, &[u8])]) -> Result<Vec<PublishedSummary>, String> {
    let limits = Limits { max_functions: 8, ..Default::default() };
    let roots = bodies.iter().map(|(pc, f)| (*pc, f.name.clone())).collect();
    let options = BuildOptions { memory_regions: &[DATA], ..Default::default() };
    let (rows, run) = build_with_options(&roots, abi, image, limits, options, |entry| {
        discover(&[entry], abi, image, limits, |a| {
            let Some((_, f)) = bodies.iter().find(|(pc, _)| *pc == a) else { return Ok(None) };
            let mut origins = Provenance::new();
            for i in 0..f.blocks.len() {
                origins.insert(Site::Term(BlockId(i as u32)), [SourceInst { address: a, bytes: [0; 4].into() }].into());
            }
            Ok(Some(Lifted::new((*f).clone(), origins, 4)))
        }, None)
    })?;
    assert_eq!(run.failed_functions, 0, "{rows:?}");
    Ok(rows)
}

struct Observer<'a> {
    ram: Ram,
    row: &'a PublishedSummary,
    caller: &'a GlobalFootprint,
    writes: Vec<(usize, WriteFootprint)>,
    input: u64,
    wrapped: bool,
}

impl MachineEnv for Observer<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::ReadMem(addr, access) | Event::WriteMem(addr, access, _) = event {
            for byte in addr..addr + u64::from(access.width.bits() / 8) {
                for fp in [&self.row.joined().direct_globals, &self.row.joined().transitive_globals, self.caller] {
                    let covered = if matches!(event, Event::ReadMem(..)) { fp.may_read(byte..byte+1) }
                        else { fp.may_write(byte..byte+1) };
                    assert!(covered, "{event:?}: byte {byte:#x} absent from {fp:?}");
                }
            }
        }
        if let Event::WriteMem(addr, access, value) = event {
            let mask = u64::MAX >> (64 - access.width.bits());
            let x = self.input;
            let (effect, result, wrap) = match addr - DATA.start {
                64..=127 => (Mutation::AffineInc, x.wrapping_add(3) & mask, x > mask - 3),
                128 => (Mutation::AffineDec, x.wrapping_sub(5) & mask, x < 5),
                144 => (Mutation::Masked, x & 15, false),
                160 => (Mutation::Clamp, x.min(31), false),
                176 => (Mutation::Clamp, if x > mask / 2 { 0 } else { x }, false),
                other => panic!("unexpected write at {other}"),
            };
            assert_eq!(value.low_u64(), result, "{event:?} input {x}");
            let (slot, fp) = self.writes.iter().find(|(i, _)| {
                let a = &self.row.local().accesses[*i];
                a.base.wrapping_add_signed(a.offset) == if addr < DATA.start + 128 { DATA.start + 64 } else { addr }
            }).expect("indexed store");
            for byte in u128::from(addr)..u128::from(addr) + u128::from(access.width.bits() / 8) {
                assert!(matches!(footprint_range_overlap(fp, &(byte..byte+1), &mut 0), Ok(Some(_))),
                    "{event:?}: missing byte {byte:#x}");
            }
            let dep = self.row.local().field_deps.iter().find(|d| d.write == FieldRef::Global(*slot as u32)).expect("store payload");
            let Some(FieldRef::Global(read)) = dep.read else { panic!("missing global source: {dep:?}") };
            let source = &self.row.local().accesses[read as usize];
            assert!(!source.write && source.base.wrapping_add_signed(source.offset) == DATA.start);
            assert!(!wrap || dep.effect.may_wrap(), "{event:?}: {x} wrapped despite {dep:?}");
            self.wrapped |= wrap;
            assert_eq!(dep.effect, effect, "{event:?}");
            if effect.may_wrap() { assert_eq!(dep.amount, if effect == Mutation::AffineInc { 3 } else { 5 }); }
        }
        self.ram.event(event)
    }
}

#[test]
fn concrete_call_ranges_strided_bytes_and_store_payloads() -> Result<(), String> {
    for bits in [8, 16, 32, 64] {
        let (abi, context, arg) = if bits == 64 { (&arch_common::abi::WIN64, arch_common::registers::x86::LONG, 1) }
            else { (&arch_common::abi::AAPCS, arch_common::registers::gba::ARM, 0) };
        let w = abi.pointer_width;
        let caller = Address { context, pc: 0x1000 };
        let leaf = Address { context, pc: 0x2000 };
        let call = parse(&format!("fn @caller() -> () {{ entry:
            %x: {w} = read_reg[{arg}, {w}]
            %i: {w} = and %x, 7:{w}
            write_reg[{arg}, {w}] %i
            call 0:bv32, 8192:{w}, done
            done: ret }}"))?;
        for endian in ["le", "be"] {
            let extension = if bits < w.bits() { format!("zext[{w}] %masked") } else { format!("add %masked, 0:{w}") };
            let body = parse(&format!("fn @leaf() -> () {{ entry:
                %raw: {w} = read_reg[{arg}, {w}]
                %i: {w} = and %raw, 7:{w}
                %off: {w} = shl %i, 3:{w}
                %src: {w} = add 32768:{w}, %off
                %dst: {w} = add 32832:{w}, %off
                %x: bv{bits} = read_mem[bv{bits}, {endian}, align=1] %src
                %inc: bv{bits} = add %x, 3:bv{bits}
                %dec: bv{bits} = sub %x, 5:bv{bits}
                %masked: bv{bits} = and %x, 15:bv{bits}
                %small: bv1 = ult %x, 31:bv{bits}
                %cap: bv{bits} = select %small, %x, 31:bv{bits}
                %negative: bv1 = slt %x, 0:bv{bits}
                %floor: bv{bits} = select %negative, 0:bv{bits}, %x
                write_mem[bv{bits}, {endian}, align=1] %dst, %inc
                write_mem[bv{bits}, {endian}, align=1] 32896:{w}, %dec
                write_mem[bv{bits}, {endian}, align=1] 32912:{w}, %masked
                write_mem[bv{bits}, {endian}, align=1] 32928:{w}, %cap
                write_mem[bv{bits}, {endian}, align=1] 32944:{w}, %floor
                %result: {w} = {extension}
                write_reg[0, {w}] %result
                ret }}"))?;
            let rows = index(abi, &[(caller, &call), (leaf, &body)], &[])?;
            let row = &rows[1];
            let ranges = row.joined().caller_ranges.as_ref().expect("bounded argument");
            let returns = &row.transfers().return_range.as_ref().expect("masked return").registers;
            assert!(!row.local().field_deps_truncated && !row.local().field_payload_incomplete);
            for spans in [&row.joined().direct_globals.reads, &row.joined().direct_globals.writes] {
                assert!(!spans.contains(&GlobalSpan::UnknownGlobal), "{spans:?}");
            }
            let writes = row.local().accesses.iter().enumerate().filter(|(_,a)| a.write)
                .map(|(i,a)| (i,classify_write(a,None,&[DATA]).expect("bounded store"))).collect();
            let mut obs = Observer { ram: Ram { base: DATA.start, bytes: vec![0; 256], ..Default::default() },
                row, caller: &rows[0].joined().transitive_globals, writes, input: 0, wrapped: false };
            let (caller_exec, leaf_exec) = (Executable::new(&call)?, Executable::new(&body)?);
            let mask = u64::MAX >> (64 - bits);
            for n in 0..=255u64 {
                // Exhaust bv8. For larger widths sweep both sides of zero
                // and the sign boundary, plus repeated-byte interiors.
                let x = if bits == 8 { n } else { match n / 64 {
                    0 => n, 1 => mask - (n - 64), 2 => mask / 2 + n - 159,
                    _ => (n * 0x0101_0101_0101_0101) & mask,
                } };
                obs.input = x;
                let mut bytes = x.to_le_bytes();
                let bytes = &mut bytes[..usize::from(bits/8)];
                if endian == "be" { bytes.reverse(); }
                let offset = (n as usize % 8) * 8;
                obs.ram.bytes[offset..offset+bytes.len()].copy_from_slice(bytes);
                obs.ram.regs.insert(RegId(arg), Bits::from_u64(w, n));
                let mut machine = caller_exec.start(&[])?;
                assert_eq!(machine.run(&mut obs, 12)?, Exit::Call(leaf));
                assert_eq!(ranges.matches(|r| obs.ram.regs.get(&RegId(r)).map(Bits::low_u64)), Some(true));
                assert_eq!(leaf_exec.start(&[])?.run(&mut obs, 32)?, Exit::Return(vec![]));
                for fact in returns { assert!(fact.admits(obs.ram.regs[&RegId(fact.register)].low_u64()), "{x}: {fact:?}"); }
                assert_eq!(machine.run(&mut obs, 4)?, Exit::Return(vec![]));
            }
            assert!(obs.wrapped);
        }
    }
    Ok(())
}

#[test]
fn concrete_calls_are_in_the_indexed_exhaustive_set() -> Result<(), String> {
    let at = |pc| Address { context: arch_common::registers::gba::ARM, pc };
    let leaf = parse("fn @leaf() -> () { entry: ret }")?;
    for endian in ["le", "be"] {
        let call = parse(&format!("fn @caller() -> () {{ entry:
            %i: bv32 = read_reg[0, bv32]
            %ok: bv1 = ult %i, 4:bv32
            br_if %ok, lookup, done
            lookup:
            %off: bv32 = shl %i, 2:bv32
            %p: bv32 = add 32768:bv32, %off
            %target: bv32 = read_mem[bv32, {endian}, align=4] %p
            call 0:bv32, %target, done
            done: ret }}"))?;
        let bytes = [0x3000u32, 0x2000, 0x4000, 0x3000].map(|v| if endian == "le" { v.to_le_bytes() } else { v.to_be_bytes() }).concat();
        let rows = index(&arch_common::abi::AAPCS, &[(at(4096),&call),(at(8192),&leaf),(at(12288),&leaf),(at(16384),&leaf)],
            &[(DATA.start,&bytes)])?;
        let [site] = rows[0].joined().indirect_sites.as_deref().expect("call inventory") else { panic!("one computed call") };
        assert_eq!(site.completeness, Completeness::Exhaustive, "{endian}: {site:?}");
        let exec = Executable::new(&call)?;
        let mut ram = Ram { base: DATA.start, bytes, ..Default::default() };
        for x in 0..=255 {
            ram.regs.insert(RegId(0), Bits::from_u64(Width::B32, x));
            match exec.start(&[])?.run(&mut ram, 12)? {
                Exit::Call(pc) => assert!(site.targets.contains(&pc.into()), "{x}: {pc:?} absent from {site:?}"),
                Exit::Return(_) => assert!(x >= 4),
                exit @ (Exit::IndirectJump(_) | Exit::Trap(_)) => panic!("unexpected {exit:?}"),
            }
        }
    }
    Ok(())
}
