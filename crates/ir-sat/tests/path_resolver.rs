use std::collections::{BTreeMap, BTreeSet};

use arch_common::Lifted;
use arch_common::abi::AAPCS;
use ir_analysis::discover::{DiagnosticKind, EdgeEvidence, IndirectRequest, IndirectResolver, ResolverStop, discover};
use ir_analysis::effects;
use ir_core::{
    ast::{BlockId, ContextId, Function, Term},
    provenance::Address,
    text::parse,
};
use ir_sat::{
    path::Limits,
    resolve::{PathSatResolver, Resolution},
};

const fn at(context: u32, pc: u64) -> Address {
    Address {
        context: ContextId(context),
        pc,
    }
}

fn request<'a>(
    f: &'a Function,
    block: u32,
    readonly: &'a [(u64, &'a [u8])],
    max_targets: usize,
) -> Result<IndirectRequest<'a>, String> {
    let Term::IndirectJump { context, target } =
        &f.blocks.get(block as usize).ok_or("missing exit block")?.term
    else {
        return Err("expected an indirect jump".into());
    };
    Ok(IndirectRequest {
        function: f,
        block: BlockId(block),
        source: at(0, 0),
        context,
        target,
        readonly,
        max_targets,
    })
}

#[test]
fn model_blocking_keeps_mode_and_pc_correlated_and_rejects_partial_answers() -> Result<(), String> {
    let straight = parse(
        "fn @jump(%x: bv32) -> () { entry:
            %bit: bv1 = trunc[bv1] %x
            %mode: bv32 = zext[bv32] %bit
            %target: bv32 = select %bit, 8192:bv32, 4096:bv32
            indirect_jump %mode, %target
        }",
    )?;
    let f = parse(
        "fn @jump(%x: bv32) -> () { entry:
            %bit: bv1 = trunc[bv1] %x
            br_if %bit, arm, thumb
        arm:
            jump exit(1:bv32, 8192:bv32)
        thumb:
            jump exit(0:bv32, 4096:bv32)
        exit(%mode: bv32, %target: bv32):
            indirect_jump %mode, %target
        }",
    )?;
    for (f, block) in [(&straight, 0), (&f, 3)] {
        let query = |cap| request(f, block, &[], cap);
        let mut resolver = PathSatResolver::default();
        let found = resolver.resolve(query(2)?)?;
        assert!(found.exhaustive);
        assert_eq!(found.targets, [at(0, 4096), at(1, 8192)]);
        assert_eq!(found.stopped, None);

        assert_eq!(
            resolver.resolve_with_status(query(1)?)?,
            Resolution::TargetLimit,
        );
        let unknown = resolver.resolve(query(1)?)?;
        assert!(!unknown.exhaustive);
        assert!(unknown.targets.is_empty());
        assert_eq!(unknown.stopped, Some(ResolverStop::TargetLimit));

        let mut budget = PathSatResolver::new(Limits {
            max_calls: 2,
            ..Limits::default()
        });
        assert_eq!(
            budget.resolve_with_status(query(2)?)?,
            Resolution::BudgetExhausted,
            "finding both witnesses is not a completeness proof",
        );
        let unknown = budget.resolve(query(2)?)?;
        assert!(!unknown.exhaustive);
        assert!(unknown.targets.is_empty());
        assert_eq!(unknown.stopped, Some(ResolverStop::BudgetExhausted));
    }
    Ok(())
}

#[test]
fn only_missing_bytes_on_reaching_paths_keep_the_exit_unknown() -> Result<(), String> {
    let f = parse(
        "fn @guarded_table(%x: bv32) -> () { entry:
            %idx: bv32 = and %x, 3:bv32
            %odd: bv1 = trunc[bv1] %idx
            br_if %odd, default, lookup
        lookup:
            %offset: bv32 = shl %idx, 2:bv32
            %addr: bv32 = add 8192:bv32, %offset
            %target: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %target
        default:
            ret
        }",
    )?;
    let case0 = 0x3000u32.to_le_bytes();
    let case2 = 0x5000u32.to_le_bytes();
    let table = [(8192, &case0[..]), (8200, &case2[..])];
    let mut resolver = PathSatResolver::default();
    assert_eq!(
        resolver.resolve_with_status(request(&f, 1, &table, 2)?)?,
        Resolution::Complete(vec![at(0, 0x3000), at(0, 0x5000)]),
    );
    assert_eq!(
        resolver.resolve_with_status(request(&f, 1, &table[..1], 2)?)?,
        Resolution::Unsupported,
    );
    let unknown = resolver.resolve(request(&f, 1, &table[..1], 2)?)?;
    assert!(!unknown.exhaustive);
    assert!(unknown.targets.is_empty());
    assert_eq!(unknown.stopped, Some(ResolverStop::Unsupported));
    Ok(())
}

#[test]
fn arbitrary_targets_and_cycles_do_not_produce_candidates() -> Result<(), String> {
    let dynamic = parse("fn @jump(%x: bv32) -> () { entry: indirect_jump 0:bv32, %x }")?;
    let looping = parse(
        "fn @jump(%x: bv32, %repeat: bv1) -> () { entry:
            jump loop(%x)
        loop(%idx: bv32):
            %next: bv32 = add %idx, 1:bv32
            br_if %repeat, loop(%next), exit
        exit:
            indirect_jump 0:bv32, %idx
        }",
    )?;
    let mut resolver = PathSatResolver::default();
    for (f, block, status) in [
        (&dynamic, 0, Resolution::TargetLimit),
        (&looping, 2, Resolution::Unsupported),
    ] {
        assert_eq!(resolver.resolve_with_status(request(f, block, &[], 2)?)?, status);
        let unknown = resolver.resolve(request(f, block, &[], 2)?)?;
        assert!(!unknown.exhaustive);
        assert!(unknown.targets.is_empty());
    }
    Ok(())
}

#[test]
fn depth_limit_never_closes_a_reachable_exit() -> Result<(), String> {
    let f = parse(
        "fn @jump() -> () { entry:
            jump setup
        setup:
            jump middle
        middle:
            jump exit
        exit:
            indirect_jump 0:bv32, 4096:bv32
        }",
    )?;
    assert_eq!(
        PathSatResolver::default().resolve_with_status(request(&f, 3, &[], 1)?)?,
        Resolution::Complete(vec![at(0, 4096)]),
    );
    let mut budget = PathSatResolver::new(Limits {
        max_blocks: 2,
        ..Limits::default()
    });
    assert_eq!(
        budget.resolve_with_status(request(&f, 3, &[], 1)?)?,
        Resolution::BudgetExhausted,
    );
    let unknown = budget.resolve(request(&f, 3, &[], 1)?)?;
    assert!(!unknown.exhaustive);
    assert!(unknown.targets.is_empty());
    Ok(())
}

#[test]
fn tables_over_the_byte_budget_exhaust_it_instead_of_being_unsupported() -> Result<(), String> {
    let f = parse(
        "fn @jump() -> () { entry:
            %target: bv32 = read_mem[bv32, le, align=4] 4096:bv32
            indirect_jump 0:bv32, %target
        }",
    )?;
    let word = 0x3000u32.to_le_bytes();
    let table = [(4096, &word[..])];
    for (cells, status) in [(3, Resolution::BudgetExhausted), (4, Resolution::Complete(vec![at(0, 0x3000)]))] {
        let resolver = PathSatResolver::new(Limits { max_table_cells: cells, ..Limits::default() });
        assert_eq!(resolver.resolve_with_status(request(&f, 0, &table, 2)?)?, status, "{cells} table bytes");
    }
    // The second address is mapped by no range: unknown whatever the budget.
    let partly = parse(
        "fn @jump(%pick: bv1) -> () { entry:
            %addr: bv32 = select %pick, 4100:bv32, 4096:bv32
            %target: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %target
        }",
    )?;
    for cells in [3, 4] {
        let resolver = PathSatResolver::new(Limits { max_table_cells: cells, ..Limits::default() });
        assert_eq!(resolver.resolve_with_status(request(&partly, 0, &table, 2)?)?, Resolution::Unsupported, "{cells} table bytes");
    }
    // Both possible reads are mapped; only the unread gap between them is not.
    let gapped = parse(
        "fn @jump(%pick: bv1) -> () { entry:
            %addr: bv32 = select %pick, 4104:bv32, 4096:bv32
            %target: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 0:bv32, %target
        }",
    )?;
    let other = 0x5000u32.to_le_bytes();
    let tables = [(4096, &word[..]), (4104, &other[..])];
    for (cells, status) in [(7, Resolution::BudgetExhausted), (8, Resolution::Complete(vec![at(0, 0x3000), at(0, 0x5000)]))] {
        let resolver = PathSatResolver::new(Limits { max_table_cells: cells, ..Limits::default() });
        assert_eq!(resolver.resolve_with_status(request(&gapped, 0, &tables, 2)?)?, status, "{cells} table bytes");
    }
    Ok(())
}

const ENTRY: Address = at(1, 0x1000);
const SWITCH_CASES: [Address; 3] = [at(1, 0x1020), at(1, 0x1030), at(1, 0x1040)];

fn switch() -> Result<Function, String> {
    parse(
        "fn @switch() -> () { entry:
            %raw: bv32 = read_mem[bv32, le, align=4] 0x03000000:bv32
            %key: bv32 = xor %raw, 0x80000000:bv32
            %in_range: bv1 = ult %key, 3:bv32
            br_if %in_range, lookup, default
        lookup:
            %index: bv32 = add %raw, 0x80000000:bv32
            %offset: bv32 = shl %index, 2:bv32
            %addr: bv32 = add 0x2000:bv32, %offset
            %target: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 1:bv32, %target
        default:
            ret
        }",
    )
}

fn switch_image() -> Vec<u8> {
    let mut image = vec![0; 4096];
    for (bytes, target) in image.as_chunks_mut::<4>().0.iter_mut().zip(SWITCH_CASES) {
        *bytes = (target.pc as u32).to_le_bytes();
    }
    image
}

fn switch_resolver(calls: usize) -> PathSatResolver<'static> {
    PathSatResolver::new(Limits {
        max_calls: calls,
        max_table_cells: 64,
        ..Limits::default()
    }).with_discovery_projection()
}

#[test]
fn guarded_rom_window_closes_a_switch_after_static_analysis_gives_up() -> Result<(), String> {
    let image = switch_image();
    let table = [(0x2000, image.as_slice())];
    let mut resolver = switch_resolver(32);
    for (solver, missing_case) in [(false, false), (true, false), (true, true)] {
        let found = discover(&[ENTRY], &AAPCS, &table, Default::default(), |address| {
            let function = if address == ENTRY {
                switch()?
            } else if SWITCH_CASES.contains(&address) && !(missing_case && address == SWITCH_CASES[2]) {
                parse("fn @case() -> () { entry: ret }")?
            } else {
                return Ok(None);
            };
            Ok(Some(Lifted::new(function, Default::default(), 2)))
        }, solver.then_some(&mut resolver as &mut dyn IndirectResolver))?;
        let sat_targets: Vec<_> = found.edges().iter().filter(|edge| edge.evidence == EdgeEvidence::SatExhaustive)
            .map(|edge| edge.target).collect();
        let residual = found.graph.diagnostics.iter().any(|d| d.kind == DiagnosticKind::ResidualIndirect);
        if solver && !missing_case {
            assert!(!residual, "{:?}", found.graph.diagnostics);
            assert_eq!(sat_targets, SWITCH_CASES);
            assert!(!found.graph.diagnostics.iter().any(|d| d.kind == DiagnosticKind::IndirectAnalysisLimit));
        } else {
            assert!(residual);
            assert!(sat_targets.is_empty(), "an incomplete or invalid table must not add edges");
        }
    }
    Ok(())
}

#[test]
fn discovery_reports_a_solver_stop_without_claiming_completeness() -> Result<(), String> {
    let image = switch_image();
    let table = [(0x2000, image.as_slice())];
    let mut resolver = switch_resolver(0);
    let found = discover(&[ENTRY], &AAPCS, &table, Default::default(), |address| {
        if address == ENTRY {
            Ok(Some(Lifted::new(switch()?, Default::default(), 2)))
        } else {
            Ok(None)
        }
    }, Some(&mut resolver))?;
    assert!(found.graph.diagnostics.iter().any(|d| d.function == ENTRY
        && d.kind == DiagnosticKind::ResolverStopped(ResolverStop::BudgetExhausted)), "{:?}", found.graph.diagnostics);
    assert!(found.graph.diagnostics.iter().any(|d| d.kind == DiagnosticKind::ResidualIndirect));
    assert!(!found.edges().iter().any(|edge| edge.evidence == EdgeEvidence::SatExhaustive));
    Ok(())
}

#[test]
fn sampled_table_targets_do_not_close_without_an_outside_set_proof() -> Result<(), String> {
    let f = switch()?;
    let image = switch_image();
    let table = [(0x2000, image.as_slice())];
    let query = |cap| request(&f, 1, &table, cap);
    let mut resolver = switch_resolver(32);
    assert_eq!(resolver.resolve_with_status(query(2)?)?, Resolution::TargetLimit);
    assert_eq!(switch_resolver(5).resolve_with_status(query(3)?)?, Resolution::BudgetExhausted);
    assert_eq!(resolver.resolve_with_status(query(3)?)?, Resolution::Complete(SWITCH_CASES.to_vec()));
    let partial = resolver.resolve(query(2)?)?;
    assert!(!partial.exhaustive);
    assert!(partial.targets.is_empty());
    Ok(())
}

/// A partial static lookup (a masked index whose fourth table word lies outside the
/// image) admits an unsupported, immediately trapping target; the SAT set, which sees
/// the guard excluding the fourth entry, contains it and must not close the dispatch.
#[test]
fn sat_closure_rechecks_targets_the_static_pass_admitted() -> Result<(), String> {
    let image: Vec<u8> = SWITCH_CASES.iter().flat_map(|target| (target.pc as u32).to_le_bytes()).collect();
    let table = [(0x2000, image.as_slice())];
    for unsupported in [false, true] {
        let mut resolver = switch_resolver(32);
        let found = discover(&[ENTRY], &AAPCS, &table, Default::default(), |address| {
            let function = if address == ENTRY {
                parse(
                    "fn @switch() -> () { entry:
                        %raw: bv32 = read_mem[bv32, le, align=4] 0x03000000:bv32
                        %flip: bv32 = xor %raw, 3:bv32
                        %low: bv32 = and %flip, 3:bv32
                        %not_three: bv1 = ne %low, 0:bv32
                        br_if %not_three, lookup, default
                    lookup:
                        %index: bv32 = and %raw, 3:bv32
                        %offset: bv32 = shl %index, 2:bv32
                        %addr: bv32 = add 0x2000:bv32, %offset
                        %target: bv32 = read_mem[bv32, le, align=4] %addr
                        indirect_jump 1:bv32, %target
                    default:
                        ret
                    }",
                )?
            } else if address == SWITCH_CASES[0] && unsupported {
                parse("fn @bad() -> () { entry: trap_exit[unimplemented] }")?
            } else if SWITCH_CASES.contains(&address) {
                parse("fn @case() -> () { entry: ret }")?
            } else {
                return Ok(None);
            };
            Ok(Some(Lifted::new(function, Default::default(), 2)))
        }, Some(&mut resolver as &mut dyn IndirectResolver))?;
        let static_first = found.edges().iter()
            .any(|e| e.target == SWITCH_CASES[0] && e.evidence == EdgeEvidence::RomStatic { exhaustive: false });
        assert!(static_first, "the partial static lookup must admit the first entry: {:?}", found.edges());
        let sat_targets: Vec<_> = found.edges().iter().filter(|e| e.evidence == EdgeEvidence::SatExhaustive)
            .map(|e| e.target).collect();
        let residual = found.graph.diagnostics.iter().any(|d| d.kind == DiagnosticKind::ResidualIndirect);
        if unsupported {
            assert!(residual, "{:?}", found.graph.diagnostics);
            assert!(sat_targets.is_empty(), "{sat_targets:?}");
        } else {
            assert!(!residual, "{:?}", found.graph.diagnostics);
            assert_eq!(sat_targets, SWITCH_CASES);
        }
    }
    Ok(())
}

#[test]
fn a_reachable_address_outside_the_sampled_rom_window_stays_unresolved() -> Result<(), String> {
    let f = parse(
        "fn @jump(%idx: bv32) -> () { entry:
            %off: bv32 = shl %idx, 2:bv32
            %addr: bv32 = add 0x2000:bv32, %off
            %target: bv32 = read_mem[bv32, le, align=4] %addr
            indirect_jump 1:bv32, %target
        }",
    )?;
    let image = switch_image();
    let table = [(0x2000, image.as_slice())];
    let unresolved = switch_resolver(32).resolve(request(&f, 0, &table, 3)?)?;
    assert!(!unresolved.exhaustive);
    assert!(unresolved.targets.is_empty());
    Ok(())
}

/// A residual transfer whose path condition is unsatisfiable has an exhaustive, empty
/// SAT target set: the transfer is resolved (unreachable), not an unresolved exit.
#[test]
fn a_transfer_on_an_infeasible_path_counts_as_resolved() -> Result<(), String> {
    let mut resolver = switch_resolver(32);
    let found = discover(&[ENTRY], &AAPCS, &[], Default::default(), |address| {
        if address != ENTRY {
            return Ok(None);
        }
        let function = parse(
            "fn @dead() -> () { entry:
                %raw: bv32 = read_mem[bv32, le, align=4] 0x03000000:bv32
                %five: bv1 = eq %raw, 5:bv32
                %six: bv1 = eq %raw, 6:bv32
                %both: bv1 = and %five, %six
                br_if %both, jump, done
            jump:
                indirect_jump 1:bv32, %raw
            done:
                ret
            }",
        )?;
        Ok(Some(Lifted::new(function, Default::default(), 2)))
    }, Some(&mut resolver as &mut dyn IndirectResolver))?;
    assert!(!found.graph.diagnostics.iter().any(|d| matches!(d.kind,
        DiagnosticKind::ResidualIndirect | DiagnosticKind::ReadOnlyBytesUnavailable | DiagnosticKind::IndirectAnalysisLimit)),
        "the fast query's failure is not an incomplete edge once SAT proves the transfer dead: {:?}", found.graph.diagnostics);
    let dead: Vec<_> = found.graph.dead_transfers.iter().copied().collect();
    let [(function, block)] = dead[..] else {
        return Err(format!("expected one dead transfer, got {dead:?}"));
    };
    assert_eq!(function, ENTRY);
    assert!(matches!(found.bodies[&ENTRY].function().blocks[block.0 as usize].term, Term::IndirectJump { .. }));

    let analysis = ir_analysis::analyze(&found, &AAPCS)?;
    let (function, source) = ir_analysis::CanonicalBody::unwrap_parts(found.bodies[&ENTRY].clone());
    let functions = BTreeMap::from([(ENTRY, function)]);
    let sources = BTreeMap::from([(ENTRY, source)]);
    let unresolved = |dead| -> Result<(bool, bool), String> {
        let transfers = effects::Transfers { incomplete: BTreeSet::new(), dead, ..Default::default() };
        let region = effects::summarize_region(
            &functions, &analysis, &AAPCS, &BTreeMap::new(), &transfers, &sources, Default::default(),
        )?;
        let effects = &region.effects[&ENTRY];
        Ok((effects.unresolved_indirect, effects.register_observer))
    };
    assert_eq!(unresolved(found.graph.dead_transfers.clone())?, (false, false));
    assert_eq!(unresolved(BTreeSet::new())?, (true, true), "without the proof the exit stays unresolved and opaque");
    Ok(())
}
