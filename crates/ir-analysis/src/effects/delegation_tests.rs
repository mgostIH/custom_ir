use super::delegation::summarize_region;
use super::summary::{AccessPath, DelegationLimits, Effects, ParameterAccess, RegionEffects, Transfers, Truncation};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::ARM;
use ir_core::{ast::Function, provenance::Address, text::parse};
use std::collections::{BTreeMap, BTreeSet};

const CELL: u64 = 0x0300_5d8c;
const MEMBERS: u64 = 10;

fn member(i: u64) -> Address {
    Address { context: ARM, pc: 0x1000 + 0x100 * i }
}

const CALLER: Address = Address { context: ARM, pc: 0x8000 };

/// A complete recursive SCC: every member reads its own field of the
/// forwarded pointer and calls every other member with that pointer. An
/// outer caller passes a loaded pointer cell. Simple paths of eight hops
/// number in the hundreds of thousands per root.
fn branching_scc() -> Result<BTreeMap<Address, Function>, String> {
    let mut fs = BTreeMap::new();
    for i in 0..MEMBERS {
        let mut body = format!("fn @m{i}() -> () {{
                entry:
                    %p: bv32 = read_reg[0, bv32]
                    %f: bv32 = add %p, {}:bv32
                    %v: bv8 = read_mem[bv8, le, align=1] %f
                    %x: bv32 = zext[bv32] %v
                    write_reg[2, bv32] %x
                    jump c0
            ", 4 * i);
        let others: Vec<_> = (0..MEMBERS).filter(|&j| j != i).collect();
        for (n, j) in others.iter().enumerate() {
            body.push_str(&format!("c{n}:
                    write_reg[0, bv32] %p
                    call 0:bv32, {}:bv32, c{}
                ", member(*j).pc, n + 1));
        }
        body.push_str(&format!("c{}: ret\n}}", others.len()));
        fs.insert(member(i), parse(&body)?);
    }
    fs.insert(CALLER, parse(&format!("fn @caller() -> () {{
            entry:
                %c: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
                write_reg[0, bv32] %c
                call 0:bv32, {}:bv32, done
            done: ret
        }}", member(0).pc))?);
    Ok(fs)
}

fn region(fs: &BTreeMap<Address, Function>, limits: DelegationLimits) -> Result<RegionEffects, String> {
    let analysis = crate::analyze(fs, &AAPCS)?;
    summarize_region(fs, &analysis, &AAPCS, &BTreeMap::new(), &Transfers::default(), &BTreeMap::new(), limits)
}

fn fields(accesses: &BTreeMap<ParameterAccess, AccessPath>) -> BTreeMap<i64, u8> {
    accesses.iter().map(|(a, path)| (a.region.offset, path.len() as u8)).collect()
}

#[test]
fn branching_recursive_scc_walk_is_memoized_within_the_default_budget() -> Result<(), String> {
    let fs = branching_scc()?;
    let region = region(&fs, DelegationLimits::default())?;
    assert!(region.delegation_truncated.is_empty(), "{:?}", region.delegation_truncated);
    // Every field is one forwarding hop from any member, or local.
    for i in 0..MEMBERS {
        let expected = (0..MEMBERS).map(|j| (4 * j as i64, u8::from(i != j))).collect::<BTreeMap<_, _>>();
        assert_eq!(fields(&region.effects[&member(i)].parameter_accesses), expected, "member {i}");
    }
    let witnesses = &region.delegated[&CALLER];
    assert_eq!(witnesses.len(), MEMBERS as usize);
    for (w, j) in witnesses.iter().zip(0..) {
        assert_eq!((w.region.cell().map(|cell| cell.address), w.region.offset, w.callee, w.leaf.function),
            (Some(CELL), 4 * j, member(0), member(j as u64)));
    }
    Ok(())
}

#[test]
fn exhausted_delegation_budgets_truncate_evidence_but_keep_primary_effects() -> Result<(), String> {
    let fs = branching_scc()?;
    let strip = |region: RegionEffects| -> BTreeMap<Address, Effects> {
        region.effects.into_iter().map(|(a, mut e)| {
            e.parameter_accesses.clear();
            e.parameter_accesses_truncated = false;
            (a, e)
        }).collect()
    };
    let complete = region(&fs, DelegationLimits::default())?;
    let witnesses = complete.delegated[&CALLER].clone();
    let primary = strip(complete);
    let all: BTreeSet<_> = fs.keys().copied().collect();
    for (limits, grounded) in [
        // Each root walk stops early; grounding still fits the region pool.
        (DelegationLimits { root_work: 12, ..DelegationLimits::default() }, true),
        // Grounding cannot fit: no witness can name a cell, and walks share what is left.
        (DelegationLimits { region_work: 12, root_work: 12 }, false),
    ] {
        let truncated = region(&fs, limits)?;
        assert_eq!(truncated.delegation_truncated.keys().copied().collect::<BTreeSet<_>>(), all, "{limits:?}");
        for i in 0..MEMBERS {
            assert_eq!(truncated.delegation_truncated[&member(i)], Truncation::Budget, "{limits:?} member {i}");
        }
        for i in 0..MEMBERS {
            // Local sites never depend on the walk.
            let local = fields(&truncated.effects[&member(i)].parameter_accesses);
            assert_eq!(local.get(&(4 * i as i64)), Some(&0), "{limits:?} member {i}");
        }
        let kept = truncated.delegated.get(&CALLER).cloned().unwrap_or_default();
        assert!(kept.is_subset(&witnesses) && kept.len() < witnesses.len(), "{limits:?}");
        assert!(grounded || kept.is_empty(), "{limits:?}");
        assert_eq!(strip(truncated), primary, "{limits:?}");
    }
    Ok(())
}

/// Root R calls A. A reaches C along two equal-length diamond routes, A -> X -> C
/// (tried first) and A -> B -> C, with identical forwarding. C may call X with
/// r0 + 16; only the second route can, since X is already on the first route's path.
/// X reads [r0 + 8]. Exact nonrepeating paths ground both 8 and 24 at R.
#[test]
fn diamond_routes_with_different_paths_each_keep_their_witnesses() -> Result<(), String> {
    let [r, a, b, c, x] = [0, 1, 2, 3, 4].map(member);
    let branch = |left: Address, left_offset: i64, right: Address| format!("fn @f(%k: bv1) -> () {{
            entry:
                %p: bv32 = read_reg[0, bv32]
                br_if %k, left, right
            left:
                %q: bv32 = add %p, {left_offset}:bv32
                write_reg[0, bv32] %q
                call 0:bv32, {}:bv32, done
            right:
                write_reg[0, bv32] %p
                call 0:bv32, {}:bv32, done
            done: ret
        }}", left.pc, right.pc);
    let forward = |to: Address| format!("fn @f() -> () {{
            entry:
                %p: bv32 = read_reg[0, bv32]
                write_reg[0, bv32] %p
                call 0:bv32, {}:bv32, done
            done: ret
        }}", to.pc);
    let fs = BTreeMap::from([
        (r, parse(&forward(a))?),
        (a, parse(&branch(x, 0, b))?),
        (b, parse(&forward(c))?),
        (c, parse(&branch(x, 16, r))?),
        (x, parse(&format!("fn @x() -> () {{
                entry:
                    %p: bv32 = read_reg[0, bv32]
                    %f: bv32 = add %p, 8:bv32
                    %v: bv8 = read_mem[bv8, le, align=1] %f
                    write_reg[0, bv32] %p
                    call 0:bv32, {}:bv32, done
                done: ret
            }}", c.pc))?),
    ]);
    let region = region(&fs, DelegationLimits::default())?;
    assert!(region.delegation_truncated.is_empty(), "{:?}", region.delegation_truncated);
    let at_root: BTreeMap<i64, u8> = region.effects[&r].parameter_accesses.iter()
        .filter(|(access, _)| access.leaf.function == x)
        .map(|(access, path)| (access.region.offset, path.len() as u8))
        .collect();
    // R -> A -> X, and R -> A -> B -> C -> X with the shifted pointer.
    assert_eq!(at_root, BTreeMap::from([(8, 2), (24, 4)]));
    Ok(())
}

#[test]
fn truncation_reaches_callers_through_an_empty_export() -> Result<(), String> {
    // leaf reads [r0 + 4]; wrapper only forwards r0; the caller passes a pointer cell.
    let (leaf, wrapper) = (member(0), member(1));
    let inner = BTreeMap::from([
        (leaf, parse("fn @leaf() -> () {
                entry:
                    %p: bv32 = read_reg[0, bv32]
                    %f: bv32 = add %p, 4:bv32
                    %v: bv32 = read_mem[bv32, le, align=4] %f
                    write_reg[2, bv32] %v
                    ret
            }")?),
        (wrapper, parse(&format!("fn @wrapper() -> () {{
                entry:
                    call 0:bv32, {}:bv32, done
                done: ret
            }}", leaf.pc))?),
    ]);
    // The wrapper's walk is cut before it reaches the leaf: it exports nothing, marked.
    let cut = region(&inner, DelegationLimits { root_work: 0, ..DelegationLimits::default() })?;
    assert_eq!(cut.delegation_truncated.get(&wrapper), Some(&Truncation::Budget));
    let export = cut.effects.into_iter().find(|(a, _)| *a == wrapper).ok_or("wrapper effects")?.1.for_import();
    assert!(export.parameter_accesses.is_empty() && export.parameter_accesses_truncated);

    let outer = BTreeMap::from([(CALLER, parse(&format!("fn @caller() -> () {{
            entry:
                %c: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
                write_reg[0, bv32] %c
                call 0:bv32, {}:bv32, done
            done: ret
        }}", wrapper.pc))?)]);
    let analysis = crate::analyze(&outer, &AAPCS)?;
    let imports = BTreeMap::from([(wrapper, std::sync::Arc::new(export))]);
    let region = summarize_region(&outer, &analysis, &AAPCS, &imports, &Transfers::default(), &BTreeMap::new(),
        DelegationLimits::default())?;
    assert_eq!(region.delegation_truncated.get(&CALLER), Some(&Truncation::Inherited));
    assert!(region.effects[&CALLER].parameter_accesses_truncated);
    Ok(())
}
