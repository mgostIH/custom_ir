use super::*;
use ir_core::{ast::{Bits, Operand, Width}, provenance::Site, text::parse};
use ir_eval::{Executable, Exit, Step, memory::Ram};

#[test]
fn guarded_table_transfers_and_scalar_bindings_cover_every_byte_input() -> Result<(), String> {
    for (bits, endian, transfer) in [(32, "le", "indirect_jump"), (32, "be", "call"),
        (64, "le", "call"), (64, "be", "indirect_jump")] {
        let continuation = if transfer == "call" { ", done" } else { "" };
        let shift = if bits == 32 { 2 } else { 3 };
        let body = parse(&format!("fn @dispatch(%x: bv8) -> () {{
        entry:
            %biased: bv8 = sub %x, 253:bv8
            %ok: bv1 = ult %biased, 6:bv8
            br_if %ok, lookup, done
        lookup:
            %i: bv{bits} = zext[bv{bits}] %biased
            %offset: bv{bits} = shl %i, {shift}:bv{bits}
            %p: bv{bits} = add %offset, 4096:bv{bits}
            %word: bv{bits} = read_mem[bv{bits}, {endian}, align=4] %p
            {transfer} 0:bv32, %word{continuation}
        done:
            ret
        }}"))?;
        let mut ram = Ram { base: 4096, ..Default::default() };
        for i in [3, 1, 0, 5, 2, 4] {
            let word: u64 = (if bits == 64 { 1 << 36 } else { 0 }) + 0x2100 + 0x14 * i;
            let mut bytes = word.to_le_bytes();
            let bytes = &mut bytes[..bits / 8];
            if endian == "be" { bytes.reverse(); }
            ram.bytes.extend_from_slice(bytes);
        }
        let facts = crate::value::analyze(&body)?;
        let ranges = [(ram.base, ram.bytes.as_slice())];
        let image = ReadOnlyImage::new(&ranges)?;
        let (Term::Call { context, target, .. } | Term::IndirectJump { context, target }) = &body.blocks[1].term
            else { unreachable!() };
        let found = Definitions::new(&body).targets(&facts, BlockId(1), &image, context, target, &Sections::default());
        assert!(found.exhaustive && !found.truncated && !found.missing_memory, "{bits} {endian} {transfer}");
        let executable = Executable::new(&body)?;
        let mut taken = BTreeSet::new();
        for x in 0..=255 {
            let mut machine = executable.start(&[Bits::from_u64(Width::B8, x)])?;
            let exit = loop {
                if let Some(Site::Term(block)) = machine.site() {
                    assert!(facts.reachable(block));
                    for inst in &body.blocks[block.0 as usize].insts {
                        for binding in &inst.results {
                            let actual = machine.value(binding.id).expect("executed SSA binding").low_u64();
                            let claim = facts.operand(block, &Operand::Value(binding.id)).expect("reachable value");
                            assert!(claim.contains(actual), "{bits} {endian} {x} {binding:?}: {actual} outside {claim:?}");
                        }
                    }
                }
                if let Step::Exit(exit) = machine.step(&mut ram)? { break exit; }
            };
            match exit {
                Exit::Call(pc) | Exit::IndirectJump(pc) => {
                    assert!(found.targets.contains(&pc), "{bits} {endian} {x}: omitted {pc:?}");
                    taken.insert(pc);
                }
                Exit::Return(_) => assert!((3..253).contains(&x)),
                Exit::Trap(reason) => panic!("{reason:?}"),
            }
        }
        assert_eq!(taken.len(), 6);
    }
    Ok(())
}
