use std::collections::BTreeMap;

use arch_common::{Lifted, Lifter, Window};
use arch_gba::{ARM, Gba, PC, T, THUMB};
use ir_core::{
    ast::*,
    provenance::{Address, Bundle, Site, SourceInst},
};
use ir_eval::{Event, Executable, Exit, MachineEnv};
use ir_passes::cfg::{link, link_with_origins, link_with_provenance};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Host {
    regs: [u32; 21],
    accesses: Vec<(RegId, bool, u32)>,
}

impl MachineEnv for Host {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(id, width) => {
                let value = self.regs[usize::from(id.0)];
                self.accesses.push((id, false, value));
                Ok(Some(Bits::from_u64(width, u64::from(value))))
            }
            Event::WriteReg(id, bits) => {
                let value = bits.low_u64() as u32;
                self.regs[usize::from(id.0)] = value;
                self.accesses.push((id, true, value));
                Ok(None)
            }
            Event::ReadMem(..)
            | Event::WriteMem(..)
            | Event::ReadInput(..)
            | Event::Trap(..)
            | Event::Barrier(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => Err(format!("unexpected event: {event:?}")),
        }
    }
}

fn at(context: ContextId, pc: u64) -> Address {
    Address { context, pc }
}

fn add_gba(
    units: &mut BTreeMap<Address, Lifted>,
    address: Address,
    bytes: &[u8],
) -> Result<(), String> {
    units.insert(address, Gba.lift(Window { address, bytes })?);
    Ok(())
}

fn replay(
    mut pc: Address,
    units: &BTreeMap<Address, Lifted>,
    host: &mut Host,
) -> Result<Exit, String> {
    for _ in 0..64 {
        let unit = Executable::new(&units[&pc].function)?;
        let exit = unit.start(&[])?.run(host, 128)?;
        if let Exit::IndirectJump(next) = exit
            && units.contains_key(&next)
        {
            pc = next;
        } else {
            return Ok(exit);
        }
    }
    Err("replay did not exit the window set".into())
}

fn run(function: &Function, host: &mut Host) -> Result<Exit, String> {
    Executable::new(function)?.start(&[])?.run(host, 1024)
}

#[test]
fn arm_backward_branch_and_predicated_instructions_match_replay() -> Result<(), String> {
    let entry = at(ARM, 0x0800_0108);
    let mut units = BTreeMap::new();
    for (pc, opcode) in [
        (0x0800_0104, 0xe3a0_0000u32), // Unreachable despite coming first by address.
        (0x0800_0108, 0xe250_0001),    // subs r0, r0, #1
        (0x0800_010c, 0x1aff_fffd),    // bne 0x08000108
        (0x0800_0110, 0x03a0_102a),    // moveq r1, #42
        (0x0800_0114, 0x13a0_100d),    // movne r1, #13
    ] {
        add_gba(&mut units, at(ARM, pc), &opcode.to_le_bytes())?;
    }
    let (function, origins) = link_with_origins(entry, &units)?;
    assert_eq!(origins[0], entry);
    assert_eq!(origins.len(), 10); // SUBS plus three blocks each for three predicates.
    assert!(!origins.contains(&at(ARM, 0x0800_0104)));
    assert!(
        function
            .blocks
            .iter()
            .zip(&origins)
            .any(|(block, &origin)| {
                origin == at(ARM, 0x0800_010c)
                    && matches!(&block.term, Term::Jump(edge) if edge.block == BlockId(0))
            })
    );
    for iterations in [1, 3, 7] {
        let mut linked_host = Host::default();
        linked_host.regs[0] = iterations;
        let mut replay_host = linked_host.clone();
        let exit = run(&function, &mut linked_host)?;
        assert_eq!(exit, replay(entry, &units, &mut replay_host)?);
        assert_eq!(exit, Exit::IndirectJump(at(ARM, 0x0800_0118)));
        assert_eq!(linked_host, replay_host);
        assert_eq!(linked_host.regs[0..2], [0, 42]);
    }
    Ok(())
}

#[test]
fn linked_thumb_bl_keeps_the_ordered_bundle_for_every_micro_op() -> Result<(), String> {
    let entry = at(THUMB, 0x1000);
    let bl = at(THUMB, 0x1008);
    let mut units = BTreeMap::new();
    add_gba(&mut units, entry, &[2, 0xe0])?; // b 0x1008
    add_gba(&mut units, bl, &[0, 0xf0, 0x10, 0xf8])?;
    let (function, provenance) = link_with_provenance(entry, &units)?;
    assert_eq!(function.blocks.len(), 2);
    assert!(matches!(&function.blocks[0].term, Term::Jump(edge) if edge.block == BlockId(1)));
    let bundle = &provenance[&Site::Term(BlockId(1))];
    assert!(Bundle::ptr_eq(
        bundle,
        &units[&bl].provenance[&Site::Term(BlockId(0))]
    ));
    assert_eq!(bundle[0].address, bl);
    assert_eq!(&*bundle[0].bytes, &[0, 0xf0]);
    assert_eq!(bundle[1].address, at(THUMB, 0x100a));
    assert_eq!(&*bundle[1].bytes, &[0x10, 0xf8]);
    for j in 0..function.blocks[1].insts.len() {
        assert!(Bundle::ptr_eq(
            &provenance[&Site::Inst(BlockId(1), j)],
            bundle
        ));
    }
    Ok(())
}

#[test]
fn thumb_bx_pc_links_to_aligned_arm_address_not_same_pc_thumb() -> Result<(), String> {
    let entry = at(THUMB, 0x0800_0100);
    let bx = at(THUMB, 0x0800_0102);
    let target = at(ARM, 0x0800_0104);
    let mut units = BTreeMap::new();
    add_gba(&mut units, entry, &0x2007u16.to_le_bytes())?; // movs r0, #7
    add_gba(&mut units, bx, &0x4778u16.to_le_bytes())?; // bx pc (biased PC is 0x08000106)
    add_gba(&mut units, target, &0xe280_1002u32.to_le_bytes())?; // add r1, r0, #2
    add_gba(&mut units, at(THUMB, target.pc), &0x212au16.to_le_bytes())?; // movs r1, #42

    let (function, origins) = link_with_origins(entry, &units)?;
    assert_eq!(origins, [entry, bx, target]);
    assert!(matches!(&function.blocks[1].term, Term::Jump(edge) if edge.block == BlockId(2)));
    let mut linked_host = Host::default();
    linked_host.regs[usize::from(T.0)] = 1;
    let mut replay_host = linked_host.clone();
    let exit = run(&function, &mut linked_host)?;
    assert_eq!(exit, replay(entry, &units, &mut replay_host)?);
    assert_eq!(exit, Exit::IndirectJump(at(ARM, 0x0800_0108)));
    assert_eq!(linked_host, replay_host);
    assert_eq!(linked_host.regs[1], 9);
    assert_eq!(linked_host.regs[usize::from(T.0)], 0);
    Ok(())
}

#[test]
fn dynamic_arm_bx_keeps_both_runtime_contexts_as_exits() -> Result<(), String> {
    let entry = at(ARM, 0x0800_0100);
    let mut units = BTreeMap::new();
    add_gba(&mut units, entry, &0xe12f_ff10u32.to_le_bytes())?; // bx r0
    add_gba(
        &mut units,
        at(ARM, 0x0800_0180),
        &0xe3a0_1013u32.to_le_bytes(),
    )?;
    add_gba(&mut units, at(THUMB, 0x0800_0180), &0x212au16.to_le_bytes())?;
    let (function, origins) = link_with_origins(entry, &units)?;
    assert_eq!(origins, [entry]);
    assert!(matches!(function.blocks[0].term, Term::IndirectJump { .. }));
    for context in [ARM, THUMB] {
        let mut linked_host = Host::default();
        linked_host.regs[0] = 0x0800_0180 | context.0;
        let mut replay_host = linked_host.clone();
        let exit = run(&function, &mut linked_host)?;
        assert_eq!(exit, run(&units[&entry].function, &mut replay_host)?);
        assert_eq!(exit, Exit::IndirectJump(at(context, 0x0800_0180)));
        assert_eq!(linked_host, replay_host);
        assert_eq!(linked_host.regs[usize::from(PC.0)], 0x0800_0180);
        assert_eq!(linked_host.regs[usize::from(T.0)], context.0);
    }
    Ok(())
}

fn window(blocks: Vec<Block>, returns: Vec<Width>) -> Lifted {
    Lifted {
        function: Function {
            name: "test_window".into(),
            params: Vec::new(),
            returns,
            blocks,
        },
        provenance: BTreeMap::new(),
        direct_call: None, computed_call: None,
        len: 1,
    }
}

fn block(insts: Vec<Inst>, term: Term) -> Block {
    Block {
        params: Vec::new(),
        insts,
        term,
    }
}

fn inst(id: u32, width: Width, op: Op, args: Vec<Operand>) -> Inst {
    Inst {
        results: vec![binding(id, width)],
        op,
        args,
    }
}

fn binding(id: u32, width: Width) -> Binding {
    Binding {
        id: ValueId(id),
        width,
    }
}

fn value(id: u32) -> Operand {
    Operand::Value(ValueId(id))
}

fn word(bits: u64) -> Operand {
    Operand::Imm(Bits::from_u64(Width::B32, bits))
}

fn edge(id: u32, args: Vec<Operand>) -> Edge {
    Edge {
        block: BlockId(id),
        args,
    }
}

fn indirect(pc: u64) -> Term {
    Term::IndirectJump {
        context: word(0),
        target: word(pc),
    }
}

#[test]
fn constant_block_arguments_and_dead_fragments_are_resolved_locally() -> Result<(), String> {
    let entry = at(ARM, 10);
    let destination = at(ARM, 20);
    let dead = at(ARM, 30);
    let blocks = vec![
        block(
            vec![inst(
                800,
                Width::B1,
                Op::Const(Bits::from_u64(Width::B1, 1)),
                vec![],
            )],
            Term::BranchIf {
                cond: value(800),
                yes: edge(2, vec![]),
                no: edge(1, vec![]),
            },
        ),
        block(vec![], indirect(dead.pc)),
        block(
            vec![
                inst(
                    42,
                    Width::B32,
                    Op::Const(Bits::from_u64(Width::B32, 0)),
                    vec![],
                ),
                inst(7, Width::B1, Op::ReadReg(RegId(0), Width::B1), vec![]),
            ],
            Term::BranchIf {
                cond: value(7),
                yes: edge(5, vec![]),
                no: edge(4, vec![]),
            },
        ),
        Block {
            params: vec![binding(99, Width::B32)],
            insts: vec![],
            term: Term::IndirectJump {
                context: value(42),
                target: value(99),
            },
        },
        block(vec![], Term::Jump(edge(3, vec![word(destination.pc)]))),
        block(
            vec![inst(
                11,
                Width::B32,
                Op::Binary(Binary::Add),
                vec![word(destination.pc - 1), word(1)],
            )],
            Term::Jump(edge(3, vec![value(11)])),
        ),
        block(vec![], indirect(dead.pc)), // No explicit local edge can reach this block.
    ];
    let returns = window(
        vec![block(
            vec![inst(
                42,
                Width::B32,
                Op::Const(Bits::from_u64(Width::B32, 123)),
                vec![],
            )],
            Term::Return(vec![value(42)]),
        )],
        vec![Width::B32],
    );
    let trap = window(
        vec![block(vec![], Term::TrapExit(TrapReason::Arch(7)))],
        vec![],
    );
    let mut root = window(blocks, vec![]);
    let tag = |byte: u8| -> Bundle {
        [
            SourceInst {
                address: at(ARM, u64::from(byte) * 4),
                bytes: Box::new([byte]),
            },
            SourceInst {
                address: at(ARM, u64::from(byte) * 4 + 2),
                bytes: Box::new([0xff, byte]),
            },
        ]
        .into()
    };
    for (i, block) in root.function.blocks.iter().enumerate() {
        let id = BlockId(i as u32);
        if i != 4 {
            // Block 4 is synthetic: no source instruction for its jump.
            root.provenance.insert(Site::Term(id), tag(i as u8));
        }
        for j in 0..block.insts.len() {
            root.provenance
                .insert(Site::Inst(id, j), tag((i * 8 + j + 8) as u8));
        }
    }
    let units = BTreeMap::from([(entry, root), (destination, returns), (dead, trap)]);
    let (function, origins) = link_with_origins(entry, &units)?;
    assert_eq!(function, link(entry, &units)?);
    assert_eq!(origins, [entry, entry, entry, entry, entry, destination]);
    let (mapped, provenance) = link_with_provenance(entry, &units)?;
    assert_eq!(function, mapped);
    assert_eq!(
        provenance,
        BTreeMap::from([
            (Site::Inst(BlockId(0), 0), tag(8)),
            (Site::Term(BlockId(0)), tag(0)),
            (Site::Inst(BlockId(1), 0), tag(24)),
            (Site::Inst(BlockId(1), 1), tag(25)),
            (Site::Term(BlockId(1)), tag(2)),
            (Site::Inst(BlockId(3), 0), tag(48)),
            (Site::Term(BlockId(3)), tag(5)),
            (Site::Term(BlockId(4)), tag(3)),
        ])
    );
    assert!(matches!(&mapped.blocks[0].term, Term::Jump(edge) if edge.block == BlockId(1)));
    assert!(matches!(&mapped.blocks[4].term, Term::Jump(edge) if edge.block == BlockId(5)));
    assert_eq!(
        function
            .blocks
            .iter()
            .filter(|b| matches!(b.term, Term::BranchIf { .. }))
            .count(),
        1
    );
    for cond in [0, 1] {
        let mut host = Host::default();
        host.regs[0] = cond;
        assert_eq!(
            run(&function, &mut host)?,
            Exit::Return(vec![Bits::from_u64(Width::B32, 123)])
        );
    }
    Ok(())
}

#[test]
fn local_loop_can_invalidate_an_apparent_constant_target() -> Result<(), String> {
    let entry = at(ARM, 10);
    let a = at(ARM, 20);
    let b = at(ARM, 30);
    let condition = binding(2, Width::B1);
    let blocks = vec![
        block(
            vec![],
            Term::Jump(edge(
                1,
                vec![word(a.pc), Operand::Imm(Bits::from_u64(Width::B1, 0))],
            )),
        ),
        Block {
            params: vec![binding(1, Width::B32), condition],
            insts: vec![inst(3, Width::B1, Op::ReadReg(RegId(0), Width::B1), vec![])],
            term: Term::BranchIf {
                cond: value(2),
                yes: edge(3, vec![]),
                no: edge(2, vec![]),
            },
        },
        block(
            vec![],
            Term::BranchIf {
                cond: value(3),
                yes: edge(4, vec![]),
                no: edge(3, vec![]),
            },
        ),
        block(
            vec![],
            Term::IndirectJump {
                context: word(0),
                target: value(1),
            },
        ),
        block(
            vec![],
            Term::Jump(edge(
                1,
                vec![word(b.pc), Operand::Imm(Bits::from_u64(Width::B1, 1))],
            )),
        ),
    ];
    let trap = window(
        vec![block(vec![], Term::TrapExit(TrapReason::Arch(7)))],
        vec![],
    );
    let units = BTreeMap::from([
        (entry, window(blocks, vec![])),
        (a, trap.clone()),
        (b, trap),
    ]);
    let (function, origins) = link_with_origins(entry, &units)?;
    assert_eq!(origins, [entry; 5]);
    for (cond, target) in [(0, a), (1, b)] {
        let mut linked_host = Host::default();
        linked_host.regs[0] = cond;
        let mut replay_host = linked_host.clone();
        let actual = run(&function, &mut linked_host)?;
        assert_eq!(actual, run(&units[&entry].function, &mut replay_host)?);
        assert_eq!(actual, Exit::IndirectJump(target));
        assert_eq!(linked_host, replay_host);
    }
    Ok(())
}

#[test]
fn calls_suspend_even_if_their_target_is_supplied() -> Result<(), String> {
    let entry = at(ARM, 10);
    let callee = at(THUMB, 20);
    let units = BTreeMap::from([
        (
            entry,
            window(
                vec![
                    block(
                        vec![],
                        Term::Call {
                            context: word(u64::from(callee.context.0)),
                            target: word(callee.pc),
                            continuation: edge(1, vec![word(9)]),
                        },
                    ),
                    Block {
                        params: vec![binding(25, Width::B32)],
                        insts: vec![],
                        term: Term::Return(vec![value(25)]),
                    },
                ],
                vec![Width::B32],
            ),
        ),
        (
            callee,
            window(
                vec![block(vec![], Term::TrapExit(TrapReason::Arch(7)))],
                vec![],
            ),
        ),
    ]);
    let (function, origins) = link_with_origins(entry, &units)?;
    assert_eq!(origins, [entry; 2]);
    let executable = Executable::new(&function)?;
    let mut host = Host::default();
    let mut machine = executable.start(&[])?;
    assert_eq!(machine.run(&mut host, 4)?, Exit::Call(callee));
    assert_eq!(
        machine.run(&mut host, 4)?,
        Exit::Return(vec![Bits::from_u64(Width::B32, 9)])
    );
    Ok(())
}
