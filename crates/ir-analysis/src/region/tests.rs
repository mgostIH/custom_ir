use std::{collections::BTreeSet, fmt::Write, time::Instant};

use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use arch_gba::Gba;
use gba_image::{ExecutableRom, parse_elf, read_images};
use ir_core::{text::parse, verify::verify};

use super::*;
use crate::discover::{Limits, discover};

fn cfg(edges: &[&[u32]]) -> Function {
    let mut source = String::from("fn @cfg(%c: bv1) -> () {\n");
    for (block, &succs) in edges.iter().enumerate() {
        writeln!(source, "b{block}:").expect("writing to String");
        match succs {
            [] => writeln!(source, "  ret"),
            [to] => writeln!(source, "  jump b{to}"),
            [yes, no] => writeln!(source, "  br_if %c, b{yes}, b{no}"),
            [_, _, _, ..] => panic!("a terminator has at most two edges"),
        }
        .expect("writing to String");
    }
    source.push('}');
    parse(&source).expect("valid synthetic CFG")
}

fn region_tree(f: &Function) -> RegionTree {
    RegionTree::build(f).expect("region tree within budget")
}

/// A bidirectional chain stays strongly connected after each chosen header is removed,
/// so its nest retains bodies n, n - 1, ..., 2: the build refuses past its budget.
#[test]
fn deep_bidirectional_chain_exceeds_the_membership_budget() {
    let n = 3_000_u32;
    let edges: Vec<Vec<u32>> = (0..n).map(|b| match b {
        0 => vec![1],
        b if b + 1 == n => vec![b - 1],
        b => vec![b - 1, b + 1],
    }).collect();
    let edges: Vec<&[u32]> = edges.iter().map(Vec::as_slice).collect();
    let error = RegionTree::build(&cfg(&edges)).expect_err("quadratic nest");
    assert!(error.contains("retained memberships"), "{error}");
}

/// Every block of a chain also branches to one common exit: the exit's immediate
/// dominator walks each predecessor's chain back to the entry, so the fixpoint is
/// quadratic and the build refuses past its step budget.
#[test]
fn a_chain_into_one_exit_exceeds_the_dominator_budget() {
    let n = 12_000_u32;
    let edges: Vec<Vec<u32>> = (0..n).map(|b| if b + 1 == n { vec![] } else { vec![b + 1, n - 1] }).collect();
    let edges: Vec<&[u32]> = edges.iter().map(Vec::as_slice).collect();
    let error = RegionTree::build(&cfg(&edges)).expect_err("quadratic dominators");
    assert!(error.contains("dominators exceed"), "{error}");
}

fn ids(blocks: &[u32]) -> Vec<BlockId> {
    blocks.iter().copied().map(BlockId).collect()
}

#[test]
fn straight_line_and_diamond() {
    let line = region_tree(&cfg(&[&[1], &[2], &[]]));
    assert!(line.loops.is_empty());
    assert_eq!(
        line.acyclic_regions,
        BTreeMap::from([(id(0), ids(&[0, 1, 2]))])
    );
    assert_eq!(
        line.immediate_dominators,
        BTreeMap::from([(id(0), None), (id(1), Some(id(0))), (id(2), Some(id(1))),])
    );
    let diamond = region_tree(&cfg(&[&[1, 2], &[3], &[3], &[]]));
    assert_eq!(
        diamond.acyclic_regions,
        BTreeMap::from([(id(0), ids(&[0, 1, 2, 3]))])
    );
    assert_eq!(diamond.immediate_dominators[&id(3)], Some(id(0)));
    assert!(diamond.shared_exits.is_empty());
    assert!(diamond.cross_jumped_tails.is_empty());
}

#[test]
fn three_nested_loops() {
    let f = cfg(&[&[1], &[2, 7], &[3, 6], &[4, 5], &[3], &[2], &[1], &[]]);
    let tree = region_tree(&f);
    assert_eq!(tree.root_loops, ids(&[1]));
    for (header, body, latches, exit, children) in [
        (1, &[1, 2, 3, 4, 5, 6][..], &[6][..], 7, &[2][..]),
        (2, &[2, 3, 4, 5], &[5], 6, &[3]),
        (3, &[3, 4], &[4], 5, &[]),
    ] {
        let loop_ = &tree.loops[&id(header)];
        assert_eq!(loop_.headers, ids(&[header as u32]));
        assert_eq!(loop_.body, ids(body));
        assert_eq!(loop_.latches, ids(latches));
        assert_eq!(loop_.normal_exits, [(id(header), id(exit))]);
        assert_eq!(loop_.children, ids(children));
        assert!(!loop_.irreducible);
    }
    assert_eq!(tree.parents[&id(4)], RegionParent::Loop(id(3)));
    assert_eq!(tree.parents[&id(5)], RegionParent::Loop(id(2)));
    assert_eq!(tree.parents[&id(6)], RegionParent::Loop(id(1)));
    assert!(tree.shared_exits.is_empty());
    assert_loop_hierarchy(&f, &tree);
}

#[test]
fn multiple_latches_and_exits() {
    let f = cfg(&[&[1], &[2, 3], &[1, 4], &[1, 5], &[6], &[6], &[]]);
    let tree = region_tree(&f);
    let loop_ = &tree.loops[&id(1)];
    assert_eq!(loop_.latches, ids(&[2, 3]));
    assert_eq!(loop_.normal_exits, [(id(2), id(4)), (id(3), id(5))]);
    assert!(loop_.abnormal_exits.is_empty());
    assert_eq!(
        tree.acyclic_regions,
        BTreeMap::from([
            (id(0), ids(&[0])),
            (id(4), ids(&[4])),
            (id(5), ids(&[5])),
            (id(6), ids(&[6])),
        ])
    );
    assert_eq!(tree.shared_exits, ids(&[6]));
    assert_eq!(tree.cross_jumped_tails, ids(&[1, 6]));
}

#[test]
fn shared_exit_of_distinct_loops() {
    let tree = region_tree(&cfg(&[&[1, 2], &[1, 3], &[2, 3], &[]]));
    assert_eq!(tree.root_loops, ids(&[1, 2]));
    assert_eq!(tree.shared_exits, ids(&[3]));
    assert_eq!(tree.cross_jumped_tails, ids(&[1, 2, 3]));
}

#[test]
fn irreducible_two_entry_loop() {
    let tree = region_tree(&cfg(&[&[1, 2], &[2], &[1, 3], &[]]));
    assert_eq!(tree.root_loops, ids(&[1]));
    let loop_ = &tree.loops[&id(1)];
    assert_eq!(loop_.headers, ids(&[1, 2]));
    assert_eq!(loop_.body, ids(&[1, 2]));
    assert_eq!(loop_.latches, ids(&[1, 2]));
    assert_eq!(loop_.normal_exits, [(id(2), id(3))]);
    assert!(loop_.irreducible);
    assert!(loop_.children.is_empty());
}

#[test]
fn unreachable_predecessors_do_not_create_entries() {
    let tree = region_tree(&cfg(&[&[1], &[2], &[1, 4], &[2, 3], &[]]));
    assert_eq!(tree.root_loops, ids(&[1]));
    assert_eq!(tree.loops[&id(1)].headers, ids(&[1]));
    assert!(!tree.immediate_dominators.contains_key(&id(3)));
    assert!(!tree.parents.contains_key(&id(3)));
    assert!(!tree.dominates(id(3), id(3)));
    assert!(!tree.dominates(id(0), id(3)));
    assert!(!tree.dominates(id(3), id(0)));
    assert!(!tree.dominates(id(0), id(100)));
}

#[test]
fn entry_self_loop_and_parallel_edges() {
    let tree = region_tree(&cfg(&[&[0, 0]]));
    let loop_ = &tree.loops[&id(0)];
    assert_eq!(loop_.headers, ids(&[0]));
    assert_eq!(loop_.body, ids(&[0]));
    assert_eq!(loop_.latches, ids(&[0]));
    assert!(!loop_.irreducible);
    assert!(loop_.children.is_empty());
    assert!(tree.cross_jumped_tails.is_empty());
    assert_eq!(tree.immediate_dominators[&id(0)], None);

    let tree = region_tree(&cfg(&[&[0, 1], &[]]));
    assert_eq!(tree.loops[&id(0)].normal_exits, [(id(0), id(1))]);
    let tree = region_tree(&cfg(&[&[1], &[1, 2], &[3, 3], &[]]));
    assert_eq!(tree.acyclic_regions[&id(2)], ids(&[2, 3]));
    assert!(tree.shared_exits.is_empty());
}

#[test]
fn call_continuation_is_an_intraprocedural_edge() -> Result<(), String> {
    let f = parse(
        "fn @call_loop(%c: bv1) -> () {
        entry: jump header
        header: br_if %c, invoke, done
        invoke: call 0:bv32, 4096:bv32, header
        done: ret
    }",
    )?;
    let tree = region_tree(&f);
    assert_eq!(tree.immediate_dominators[&id(2)], Some(id(1)));
    let loop_ = &tree.loops[&id(1)];
    assert_eq!(loop_.body, ids(&[1, 2]));
    assert_eq!(loop_.latches, ids(&[2]));
    assert_eq!(loop_.normal_exits, [(id(1), id(3))]);
    assert!(loop_.abnormal_exits.is_empty());
    Ok(())
}

#[test]
fn deterministic_and_read_only_in_l0_and_l1() -> Result<(), String> {
    let f = parse(
        "fn @levels(%c: bv1, %d: bv1) -> () {
        entry:
            %x: bv1 = not %c
            %y: bv1 = not %d
            br_if %x, left, right
        left: jump right
        right: br_if %y, left, done
        done: ret
    }",
    )?;
    verify(&f)?;
    let snapshot = f.clone();
    let first = region_tree(&f);
    assert_eq!(f, snapshot);
    assert_eq!(first, region_tree(&f));

    let mut permuted = f.clone();
    permuted.blocks[0].insts.swap(0, 1);
    let Term::BranchIf { cond, yes, no } = &mut permuted.blocks[0].term else {
        panic!("entry branches");
    };
    // Replace !c by c and swap the edge order without changing any paths.
    *cond = ir_core::ast::Operand::Value(f.params[0].id);
    std::mem::swap(yes, no);
    verify(&permuted)?;
    assert_eq!(
        format!("{first:?}"),
        format!("{:?}", region_tree(&permuted))
    );
    assert_eq!(first, region_tree(&ir_passes::canonical_body(&f, &ir_passes::CANONICAL)?));
    Ok(())
}

fn reachable(f: &Function, start: BlockId, allows: impl Fn(BlockId) -> bool) -> BTreeSet<BlockId> {
    let mut seen = BTreeSet::new();
    let mut stack = vec![start];
    while let Some(block) = stack.pop() {
        if allows(block) && seen.insert(block) {
            stack.extend(
                f.blocks[block.0 as usize]
                    .term
                    .edges()
                    .map(|edge| edge.block),
            );
        }
    }
    seen
}

// Reference SCCs by mutual reachability, independent of DFS order or lowlinks.
fn assert_components(
    f: &Function,
    tree: &RegionTree,
    scope: &BTreeSet<BlockId>,
    headers: &[BlockId],
) {
    let allows = |block| scope.contains(&block);
    let mut unassigned = scope.clone();
    let mut expected = Vec::new();
    while let Some(&start) = unassigned.first() {
        let body: Vec<_> = reachable(f, start, allows)
            .into_iter()
            .filter(|&b| reachable(f, b, allows).contains(&start))
            .collect();
        for b in &body {
            unassigned.remove(b);
        }
        if body.len() > 1
            || f.blocks[start.0 as usize]
                .term
                .edges()
                .any(|e| e.block == start)
        {
            expected.push(body);
        }
    }
    let mut actual: Vec<_> = headers
        .iter()
        .map(|h| tree.loops[h].body.as_slice())
        .collect();
    actual.sort_unstable();
    assert_eq!(
        actual,
        expected.iter().map(Vec::as_slice).collect::<Vec<_>>()
    );
}

fn assert_loop_hierarchy(f: &Function, tree: &RegionTree) {
    let live = reachable(f, id(0), |_| true);
    assert_components(f, tree, &live, &tree.root_loops);
    for (&header, loop_) in &tree.loops {
        let from_body = |block| loop_.body.binary_search(&block).is_ok();
        assert!(loop_.headers.contains(&header));
        assert_eq!(loop_.irreducible, loop_.headers.len() > 1);
        assert_eq!(
            loop_.headers,
            loop_
                .body
                .iter()
                .copied()
                .filter(|&b| {
                    b == id(0)
                        || live
                            .iter()
                            .copied()
                            .filter(|&p| !from_body(p))
                            .any(|p| f.blocks[p.0 as usize].term.edges().any(|e| e.block == b))
                })
                .collect::<Vec<_>>()
        );
        let child_scope = loop_
            .body
            .iter()
            .copied()
            .filter(|&b| b != header)
            .collect();
        assert_components(f, tree, &child_scope, &loop_.children);
    }
}

#[test]
fn random_cfg_dominance_matches_vertex_removal() {
    const CASES: usize = 384;
    let mut state = 0xe152_64d9_u32;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 17;
        state ^= state << 5;
        state
    };
    for case in 0..CASES {
        let n = 1 + next() % 16;
        let edges: Vec<Vec<_>> = (0..n)
            .map(|_| (0..next() % 3).map(|_| next() % n).collect())
            .collect();
        let f = cfg(&edges.iter().map(Vec::as_slice).collect::<Vec<_>>());
        let tree = region_tree(&f);
        let live = reachable(&f, id(0), |_| true);
        assert_eq!(
            tree.immediate_dominators
                .keys()
                .copied()
                .collect::<BTreeSet<_>>(),
            live
        );
        assert_eq!(tree.parents.keys().copied().collect::<BTreeSet<_>>(), live);
        let without: Vec<_> = (0..n)
            .map(|d| reachable(&f, id(0), |b| b != BlockId(d)))
            .collect();
        let brute = |d: BlockId, b| live.contains(&b) && !without[d.0 as usize].contains(&b);
        for block in (0..n).map(BlockId) {
            for dominator in (0..n).map(BlockId) {
                assert_eq!(
                    tree.dominates(dominator, block),
                    brute(dominator, block),
                    "case {case}: {edges:?}, {dominator:?} -> {block:?}"
                );
            }
            if let Some(immediate) = tree.immediate_dominators.get(&block) {
                let strict: Vec<_> = live
                    .iter()
                    .copied()
                    .filter(|&d| d != block && brute(d, block))
                    .collect();
                assert_eq!(
                    *immediate,
                    strict
                        .iter()
                        .copied()
                        .find(|&d| strict.iter().all(|&other| brute(other, d)))
                );
            }
        }
        assert_loop_hierarchy(&f, &tree);
        for (&entry, blocks) in &tree.acyclic_regions {
            for &block in blocks {
                assert!(brute(entry, block));
                assert_eq!(tree.parents[&block], RegionParent::Acyclic(entry));
                if block != entry {
                    for &p in &live {
                        if f.blocks[p.0 as usize]
                            .term
                            .edges()
                            .any(|e| e.block == block)
                        {
                            assert!(blocks.contains(&p));
                        }
                    }
                }
            }
        }
    }
}

fn loop_depth(tree: &RegionTree) -> usize {
    let mut depth = 0;
    let mut stack: Vec<_> = tree.root_loops.iter().map(|&header| (header, 1)).collect();
    while let Some((header, current)) = stack.pop() {
        depth = depth.max(current);
        stack.extend(
            tree.loops[&header]
                .children
                .iter()
                .map(|&child| (child, current + 1)),
        );
    }
    depth
}

#[test]
#[ignore = "needs POKEEMERALD_DIR"]
fn real_emerald_regions() -> Result<(), String> {
    let dir = gba_image::checkout(None)?;
    let images = read_images(&dir)?.ok_or_else(|| {
        format!(
            "missing pokeemerald.elf or pokeemerald.gba in {}",
            dir.display()
        )
    })?;
    let elf = parse_elf(&images.elf)?;
    let cartridge = ExecutableRom::new(&elf, &images.rom)?;
    // Baselines for the recovered CFGs from this checkout, independently
    // checked by the mutual-reachability oracle below.
    for (name, expected) in [
        ("CalculateBaseDamage", (1, 1, 0)),
        ("__udivsi3", (3, 1, 0)),
        ("DisplayTrainerInfoOnCard", (21, 3, 0)),
    ] {
        let entry = cartridge.select(&[name.into()], &[], Some(THUMB))?.roots[0];
        let discovery = discover(
            &[entry],
            &AAPCS,
            cartridge.readonly(),
            Limits {
                max_functions: 1,
                ..Limits::default()
            },
            |address| cartridge.decode(address, &Gba),
            None,
        )?;
        let function = discovery
            .functions
            .get(&entry)
            .ok_or_else(|| format!("could not recover {name}: {:?}", discovery.diagnostics))?;
        let start = Instant::now();
        let tree = region_tree(function);
        let elapsed = start.elapsed();
        let loops = tree.loops.len();
        let depth = loop_depth(&tree);
        let irreducible = tree
            .loops
            .values()
            .filter(|loop_| loop_.irreducible)
            .count();
        eprintln!(
            "{name}: {} reachable blocks, {loops} loops, depth {depth}, {irreducible} irreducible, {elapsed:?}",
            tree.parents.len()
        );
        assert_eq!((loops, depth, irreducible), expected, "{name}");
        assert_loop_hierarchy(function, &tree);
    }
    Ok(())
}
