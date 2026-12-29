//! Structural acceptance fixtures for the solver-independent transition slicer (§5.8).
use ir_analysis::transition::{
    AliasStatus, CoordinateRole, analyze_transitions, verify_cut_set,
};
use ir_core::ast::{
    Access, Binary, Binding, Bits, Block, BlockId, ContextId, Edge, Endian, Function, Inst, Op,
    Operand, Term, ValueId, Width,
};
use ir_core::provenance::{Address, Provenance, Site, SourceInst};
use ir_passes::correspondence::{SiteMap, SiteStatus};

fn b(id: u32, w: Width) -> Binding {
    Binding { id: ValueId(id), width: w }
}

fn val(id: u32) -> Operand {
    Operand::Value(ValueId(id))
}

fn imm(w: Width, v: u64) -> Operand {
    Operand::Imm(Bits::from_u64(w, v))
}

fn byte_access() -> Access {
    Access { width: Width::B8, endian: Endian::Little, align: 1 }
}

fn inst(res: Option<(u32, Width)>, op: Op, args: Vec<Operand>) -> Inst {
    Inst {
        results: res.map(|(id, w)| b(id, w)).into_iter().collect(),
        op,
        args,
    }
}

fn jump(block: u32, args: Vec<Operand>) -> Term {
    Term::Jump(Edge { block: BlockId(block), args })
}

fn br(cond: Operand, yes: u32, yes_args: Vec<Operand>, no: u32, no_args: Vec<Operand>) -> Term {
    Term::BranchIf {
        cond,
        yes: Edge { block: BlockId(yes), args: yes_args },
        no: Edge { block: BlockId(no), args: no_args },
    }
}

#[test]
fn fixture_01_straight_scalar_loop_and_provenance_mapping() {
    let f = Function {
        name: "straight".into(),
        params: vec![b(0, Width::B64), b(1, Width::B64)],
        returns: vec![Width::B64],
        blocks: vec![
            Block { params: vec![], insts: vec![], term: jump(1, vec![imm(Width::B64, 0), val(1)]) },
            Block {
                params: vec![b(2, Width::B64), b(3, Width::B64)],
                insts: vec![
                    inst(Some((4, Width::B1)), Op::Binary(Binary::ULt), vec![val(2), val(0)]),
                ],
                term: br(val(4), 2, vec![], 3, vec![]),
            },
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((5, Width::B64)), Op::Binary(Binary::Add), vec![val(2), imm(Width::B64, 1)]),
                    inst(Some((6, Width::B64)), Op::Binary(Binary::Add), vec![val(3), val(2)]),
                ],
                term: jump(1, vec![val(5), val(6)]),
            },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![val(3)]) },
        ],
    };
    let mut prov = Provenance::new();
    prov.insert(
        Site::Term(BlockId(1)),
        std::sync::Arc::from([SourceInst {
            address: Address { context: ContextId(0), pc: 0x401000 },
            bytes: Box::from([0x90]),
        }]),
    );
    let mut sm = SiteMap::identity(&f);
    sm.record(Site::Term(BlockId(1)), SiteStatus::Rewritten(Site::Term(BlockId(9))));

    let report = analyze_transitions(&f, Some(&prov), Some(&sm)).expect("analyze");
    assert_eq!(report.candidates.len(), 1);
    let c = &report.candidates[0];
    assert!(c.cuts.complete);
    assert_eq!(c.cuts.cuts[0].origin.original, Site::Term(BlockId(1)));
    assert_eq!(c.cuts.cuts[0].origin.analysis, Some(Site::Term(BlockId(9))));
    assert_eq!(c.cuts.cuts[0].origin.guest.map(|a| a.pc), Some(0x401000));
    assert_eq!(c.max_consumption_width, 1);
    // Fixture 13 overlap check: `i` (%2) feeds both branch progress AND sum result (%6)!
    let iv = c.coordinates.iter().find(|coord| coord.value == ValueId(2)).expect("iv");
    assert!(iv.roles.contains(&CoordinateRole::Progress));
    assert!(iv.feeds_result);
}

#[test]
fn fixtures_02_03_04_peeled_and_unrolled_by_two_and_four() {
    // Peeled first iteration + loop unrolled by 2.
    let make_unrolled = |factor: u64, peeled: bool| -> Function {
        let mut entry_insts = vec![];
        if peeled {
            entry_insts.push(inst(Some((100, Width::B8)), Op::ReadMem(byte_access()), vec![val(0)]));
            entry_insts.push(inst(None, Op::WriteMem(byte_access()), vec![val(1), val(100)]));
            entry_insts.push(inst(
                Some((101, Width::B64)),
                Op::Binary(Binary::Add),
                vec![val(0), imm(Width::B64, factor)],
            ));
        }
        let mut body_insts = vec![];
        for k in 0..factor {
            let addr_id = 10 + k as u32 * 2;
            let val_id = 11 + k as u32 * 2;
            body_insts.push(inst(
                Some((addr_id, Width::B64)),
                Op::Binary(Binary::Add),
                vec![val(3), imm(Width::B64, k)],
            ));
            body_insts.push(inst(Some((val_id, Width::B8)), Op::ReadMem(byte_access()), vec![val(addr_id)]));
        }
        body_insts.push(inst(
            Some((50, Width::B64)),
            Op::Binary(Binary::Add),
            vec![val(3), imm(Width::B64, factor)],
        ));
        let entry_arg = if peeled { val(101) } else { val(0) };
        Function {
            name: format!("unroll_{factor}"),
            params: vec![b(0, Width::B64), b(1, Width::B64), b(2, Width::B64)],
            returns: vec![Width::B64],
            blocks: vec![
                Block { params: vec![], insts: entry_insts, term: jump(1, vec![entry_arg]) },
                Block {
                    params: vec![b(3, Width::B64)],
                    insts: vec![inst(Some((4, Width::B1)), Op::Binary(Binary::ULt), vec![val(3), val(2)])],
                    term: br(val(4), 2, vec![], 3, vec![]),
                },
                Block { params: vec![], insts: body_insts, term: jump(1, vec![val(50)]) },
                Block { params: vec![], insts: vec![], term: Term::Return(vec![val(3)]) },
            ],
        }
    };

    let p = analyze_transitions(&make_unrolled(1, true), None, None).expect("peeled");
    assert!(p.candidates[0].recurrences.iter().any(|r| r.peeled));

    let u2 = analyze_transitions(&make_unrolled(2, false), None, None).expect("u2");
    assert_eq!(u2.candidates[0].max_consumption_width, 2);
    // Gate 6: never infer disjointness from distinct pointer origins alone.
    assert!(u2.candidates[0].effects.memory.iter().all(|m| m.alias_status == AliasStatus::Unknown));
    // Gate 8: address and progress coexist on coordinate %3.
    let ptr = u2.candidates[0].coordinates.iter().find(|c| c.value == ValueId(3)).expect("ptr");
    assert!(ptr.roles.contains(&CoordinateRole::Address));
    assert!(ptr.roles.contains(&CoordinateRole::Progress));

    let u4 = analyze_transitions(&make_unrolled(4, false), None, None).expect("u4");
    assert_eq!(u4.candidates[0].max_consumption_width, 4);
}

#[test]
fn fixtures_05_06_07_bulk_tail_interleaved_accumulators_and_nested() {
    // Bulk + tail loops with two interleaved accumulators.
    let bulk_tail = Function {
        name: "bulk_tail".into(),
        params: vec![b(0, Width::B64)],
        returns: vec![Width::B64],
        blocks: vec![
            Block { params: vec![], insts: vec![], term: jump(1, vec![imm(Width::B64, 0), imm(Width::B64, 0), imm(Width::B64, 0)]) },
            Block {
                params: vec![b(1, Width::B64), b(2, Width::B64), b(3, Width::B64)],
                insts: vec![inst(Some((4, Width::B1)), Op::Binary(Binary::ULt), vec![val(1), val(0)])],
                term: br(val(4), 2, vec![], 3, vec![val(1), val(2)]),
            },
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((5, Width::B64)), Op::Binary(Binary::Add), vec![val(1), imm(Width::B64, 2)]),
                    inst(Some((6, Width::B64)), Op::Binary(Binary::Add), vec![val(2), val(1)]),
                    inst(Some((7, Width::B64)), Op::Binary(Binary::Xor), vec![val(3), val(2)]),
                ],
                term: jump(1, vec![val(5), val(6), val(7)]),
            },
            Block {
                params: vec![b(8, Width::B64), b(9, Width::B64)],
                insts: vec![inst(Some((10, Width::B1)), Op::Binary(Binary::ULt), vec![val(8), val(0)])],
                term: br(val(10), 4, vec![], 5, vec![]),
            },
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((11, Width::B64)), Op::Binary(Binary::Add), vec![val(8), imm(Width::B64, 1)]),
                    inst(Some((12, Width::B64)), Op::Binary(Binary::Add), vec![val(9), imm(Width::B64, 1)]),
                ],
                term: jump(3, vec![val(11), val(12)]),
            },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![val(9)]) },
        ],
    };
    let r = analyze_transitions(&bulk_tail, None, None).expect("bulk_tail");
    assert_eq!(r.candidates.len(), 2);
    assert!(r.candidates.iter().all(|c| c.cuts.complete));

    // Nested loop: outer header 1, inner header 2.
    let nested = Function {
        name: "nested".into(),
        params: vec![b(0, Width::B1)],
        returns: vec![],
        blocks: vec![
            Block { params: vec![], insts: vec![], term: jump(1, vec![]) },
            Block { params: vec![], insts: vec![], term: jump(2, vec![]) },
            Block { params: vec![], insts: vec![], term: br(val(0), 2, vec![], 3, vec![]) },
            Block { params: vec![], insts: vec![], term: br(val(0), 1, vec![], 4, vec![]) },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![]) },
        ],
    };
    let nr = analyze_transitions(&nested, None, None).expect("nested");
    assert_eq!(nr.candidates.len(), 2);
    let outer = nr.candidates.iter().find(|c| c.header == BlockId(1)).expect("outer");
    assert!(outer.cuts.complete);
    // Gate 4: verify incomplete cut set reports residual cycle honestly.
    let partial = verify_cut_set(&outer.region, &[BlockId(1)], None, None);
    assert!(!partial.complete);
    assert!(partial.residual_cycle.is_some());
}

#[test]
fn fixtures_08_09_10_11_12_irreducible_parallel_call_membranch_opaque() {
    // Fixture 8: irreducible two-entry cycle (1 <-> 2 both entered from 0).
    let irred = Function {
        name: "irred".into(),
        params: vec![b(0, Width::B1)],
        returns: vec![],
        blocks: vec![
            Block { params: vec![], insts: vec![], term: br(val(0), 1, vec![], 2, vec![]) },
            Block { params: vec![], insts: vec![], term: br(val(0), 2, vec![], 3, vec![]) },
            Block { params: vec![], insts: vec![], term: br(val(0), 1, vec![], 3, vec![]) },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![]) },
        ],
    };
    let ir = analyze_transitions(&irred, None, None).expect("irred");
    assert_eq!(ir.candidates.len(), 1);
    assert!(ir.candidates[0].irreducible);
    assert!(ir.candidates[0].cuts.complete);

    // Fixture 9: parallel edges with identical destination preserve distinct ordinals.
    let parallel = Function {
        name: "parallel".into(),
        params: vec![b(0, Width::B1)],
        returns: vec![],
        blocks: vec![
            Block { params: vec![], insts: vec![], term: jump(1, vec![]) },
            Block { params: vec![], insts: vec![], term: br(val(0), 1, vec![], 1, vec![]) },
        ],
    };
    let pr = analyze_transitions(&parallel, None, None).expect("parallel");
    assert_eq!(pr.candidates[0].region.parallel_edge_pairs, 1);
    assert_eq!(pr.candidates[0].region.edges.len(), 2);
    assert_eq!(pr.candidates[0].region.edges[0].ordinal, 0);
    assert_eq!(pr.candidates[0].region.edges[1].ordinal, 1);

    // Fixtures 10, 11, 12: unresolved call + memory-dependent branch + opaque memory effect.
    let opaque = Function {
        name: "opaque".into(),
        params: vec![b(0, Width::B64), b(1, Width::B64)],
        returns: vec![],
        blocks: vec![
            Block { params: vec![], insts: vec![], term: jump(1, vec![]) },
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((2, Width::B8)), Op::ReadMem(byte_access()), vec![val(0)]),
                    inst(Some((3, Width::B1)), Op::Binary(Binary::Ne), vec![val(2), imm(Width::B8, 0)]),
                    inst(Some((4, Width::B8)), Op::DeviceRead(0, Width::B8), vec![]),
                ],
                term: br(val(3), 2, vec![], 3, vec![]),
            },
            Block {
                params: vec![],
                insts: vec![],
                term: Term::Call {
                    context: imm(Width::B32, 0),
                    target: val(1),
                    continuation: Edge { block: BlockId(1), args: vec![] },
                },
            },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![]) },
        ],
    };
    let or = analyze_transitions(&opaque, None, None).expect("opaque");
    let c = &or.candidates[0];
    assert!(c.has_unresolved_call);
    assert!(c.has_opaque_effect);
    assert_eq!(c.effects.device_ops.len(), 1);
    assert_eq!(c.effects.calls.len(), 1);
    assert!(!c.effects.calls[0].target_is_immediate);
    assert_eq!(c.effects.memory.len(), 1);
    assert_eq!(c.effects.memory[0].alias_status, AliasStatus::Unknown);
}

#[test]
fn reg_effects_inplace_consumption_and_peeled_negative() {
    use ir_core::ast::RegId;
    // Loop with only WriteReg/ReadReg must NOT produce an empty EffectSummary.
    let reg_loop = Function {
        name: "reg_only".into(),
        params: vec![b(0, Width::B1)],
        returns: vec![],
        blocks: vec![
            Block { params: vec![], insts: vec![], term: jump(1, vec![]) },
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((1, Width::B64)), Op::ReadReg(RegId(0), Width::B64), vec![]),
                    inst(None, Op::WriteReg(RegId(1), Width::B64), vec![val(1)]),
                ],
                term: br(val(0), 1, vec![], 2, vec![]),
            },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![]) },
        ],
    };
    let rr = analyze_transitions(&reg_loop, None, None).expect("reg loop");
    assert_eq!(rr.candidates[0].effects.reg_reads.len(), 1);
    assert_eq!(rr.candidates[0].effects.reg_writes.len(), 1);

    // Predecessor reads a B64 bound while loop reads+writes B8 in place at `iv`:
    // peeled must be FALSE and consumption_width must be 1 (not 2).
    let b64_access = Access { width: Width::B64, endian: Endian::Little, align: 8 };
    let inplace = Function {
        name: "inplace".into(),
        params: vec![b(0, Width::B64), b(1, Width::B64)],
        returns: vec![],
        blocks: vec![
            Block {
                params: vec![],
                insts: vec![inst(Some((2, Width::B64)), Op::ReadMem(b64_access), vec![val(1)])],
                term: jump(1, vec![val(0)]),
            },
            Block {
                params: vec![b(3, Width::B64)],
                insts: vec![
                    inst(Some((4, Width::B1)), Op::Binary(Binary::ULt), vec![val(3), val(2)]),
                ],
                term: br(val(4), 2, vec![], 3, vec![]),
            },
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((5, Width::B8)), Op::ReadMem(byte_access()), vec![val(3)]),
                    inst(Some((6, Width::B8)), Op::Binary(Binary::Add), vec![val(5), imm(Width::B8, 1)]),
                    inst(None, Op::WriteMem(byte_access()), vec![val(3), val(6)]),
                    inst(Some((7, Width::B64)), Op::Binary(Binary::Add), vec![val(3), imm(Width::B64, 1)]),
                ],
                term: jump(1, vec![val(7)]),
            },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![]) },
        ],
    };
    let ir = analyze_transitions(&inplace, None, None).expect("inplace");
    assert_eq!(ir.candidates[0].max_consumption_width, 1);
    assert!(ir.candidates[0].recurrences.iter().all(|r| !r.peeled));
    let partial = verify_cut_set(&ir.candidates[0].region, &[], None, None);
    assert!(!partial.complete);

    // Loop with layout-bound `RequireConcrete` still recovers `max_consumption_width == 2`.
    let req_obs = Function {
        name: "require_concrete_unroll".into(),
        params: vec![b(0, Width::B64), b(1, Width::B64)],
        returns: vec![],
        blocks: vec![
            Block { params: vec![], insts: vec![], term: jump(1, vec![val(0)]) },
            Block {
                params: vec![b(2, Width::B64)],
                insts: vec![
                    inst(Some((3, Width::B1)), Op::Binary(Binary::ULt), vec![val(2), val(1)]),
                ],
                term: br(val(3), 2, vec![], 3, vec![]),
            },
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((4, Width::B8)), Op::ReadMem(byte_access()), vec![val(2)]),
                    inst(None, Op::Observe(ir_core::ast::ObservationOp::RequireConcrete(Width::B8)), vec![val(4)]),
                    inst(Some((5, Width::B64)), Op::Binary(Binary::Add), vec![val(2), imm(Width::B64, 1)]),
                    inst(Some((6, Width::B8)), Op::ReadMem(byte_access()), vec![val(5)]),
                    inst(Some((7, Width::B64)), Op::Binary(Binary::Add), vec![val(2), imm(Width::B64, 2)]),
                ],
                term: jump(1, vec![val(7)]),
            },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![]) },
        ],
    };
    let rc = analyze_transitions(&req_obs, None, None).expect("require_concrete allowed");
    assert_eq!(rc.candidates[0].max_consumption_width, 2);

    // Peeling must match loop access offset: loop reads `iv + 8`, advances by 1;
    // preheader reading `base` and passing `base + 1` is NOT peeled, while reading `base + 8` IS.
    let offset_loop = |pre_off: u64| Function {
        name: "offset_peel".into(),
        params: vec![b(0, Width::B64), b(1, Width::B64)],
        returns: vec![],
        blocks: vec![
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((2, Width::B64)), Op::Binary(Binary::Add), vec![val(0), imm(Width::B64, pre_off)]),
                    inst(Some((3, Width::B8)), Op::ReadMem(byte_access()), vec![val(2)]),
                    inst(Some((4, Width::B64)), Op::Binary(Binary::Add), vec![val(0), imm(Width::B64, 1)]),
                ],
                term: jump(1, vec![val(4)]),
            },
            Block {
                params: vec![b(5, Width::B64)],
                insts: vec![
                    inst(Some((6, Width::B1)), Op::Binary(Binary::ULt), vec![val(5), val(1)]),
                ],
                term: br(val(6), 2, vec![], 3, vec![]),
            },
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((7, Width::B64)), Op::Binary(Binary::Add), vec![val(5), imm(Width::B64, 8)]),
                    inst(Some((8, Width::B8)), Op::ReadMem(byte_access()), vec![val(7)]),
                    inst(Some((9, Width::B64)), Op::Binary(Binary::Add), vec![val(5), imm(Width::B64, 1)]),
                ],
                term: jump(1, vec![val(9)]),
            },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![]) },
        ],
    };
    let not_peeled = analyze_transitions(&offset_loop(0), None, None).expect("not peeled");
    assert!(not_peeled.candidates[0].recurrences.iter().all(|r| !r.peeled));
    let is_peeled = analyze_transitions(&offset_loop(8), None, None).expect("is peeled");
    assert!(is_peeled.candidates[0].recurrences.iter().any(|r| r.peeled));

    // Biased starting address: `start = base + 8`, read `start`, enter at `start + 1`,
    // loop reads `iv` and advances by 1 -> MUST be detected as peeled!
    let biased = Function {
        name: "biased_peel".into(),
        params: vec![b(0, Width::B64), b(1, Width::B64)],
        returns: vec![],
        blocks: vec![
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((2, Width::B64)), Op::Binary(Binary::Add), vec![val(0), imm(Width::B64, 8)]),
                    inst(Some((3, Width::B8)), Op::ReadMem(byte_access()), vec![val(2)]),
                    inst(Some((4, Width::B64)), Op::Binary(Binary::Add), vec![val(2), imm(Width::B64, 1)]),
                ],
                term: jump(1, vec![val(4)]),
            },
            Block {
                params: vec![b(5, Width::B64)],
                insts: vec![
                    inst(Some((6, Width::B1)), Op::Binary(Binary::ULt), vec![val(5), val(1)]),
                ],
                term: br(val(6), 2, vec![], 3, vec![]),
            },
            Block {
                params: vec![],
                insts: vec![
                    inst(Some((7, Width::B8)), Op::ReadMem(byte_access()), vec![val(5)]),
                    inst(Some((8, Width::B64)), Op::Binary(Binary::Add), vec![val(5), imm(Width::B64, 1)]),
                ],
                term: jump(1, vec![val(8)]),
            },
            Block { params: vec![], insts: vec![], term: Term::Return(vec![]) },
        ],
    };
    let br_res = analyze_transitions(&biased, None, None).expect("biased peel");
    assert!(br_res.candidates[0].recurrences.iter().any(|r| r.peeled));
}
