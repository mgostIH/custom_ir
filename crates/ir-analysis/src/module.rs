use crate::{
    Analysis, CallInfo, Signature,
    extract::{Local, extract, interfaces},
    frame,
    model::{Graph, Node},
    solve,
};
use arch_common::Abi;
use ir_core::{
    ast::{BlockId, Function, Width},
    provenance::Address,
    verify::verify,
};
use std::collections::{BTreeMap, btree_map::Iter};

mod projections;

type AddressStep = (Node, (Node, i64, Width));

fn rebase(n: Node, offset: usize) -> Node {
    Node(n.0 + offset)
}
fn signature(s: &Signature, o: usize) -> Signature {
    Signature {
        inputs: s.inputs.iter().map(|(&r, &v)| (r, rebase(v, o))).collect(),
        outputs: s.outputs.iter().map(|(&r, &v)| (r, rebase(v, o))).collect(),
        params: s.params.iter().map(|&v| rebase(v, o)).collect(),
        returns: s.returns.iter().map(|&v| rebase(v, o)).collect(),
    }
}
fn instantiate(
    g: &mut Graph,
    origins: &mut Vec<AddressStep>,
    scheme: &Local,
    limit: usize,
) -> Result<usize, String> {
    let local = &scheme.graph;
    let offset = g.count;
    g.count = offset
        .checked_add(local.count)
        .filter(|n| *n <= limit)
        .ok_or("type scheme instantiation exceeds analysis node budget")?;
    let v = |n| rebase(n, offset);
    g.subtypes
        .extend(local.subtypes.iter().map(|&(a, b)| (v(a), v(b))));
    g.fields
        .extend(local.fields.iter().map(|&(a, e, b)| (v(a), e, v(b))));
    g.requires
        .extend(local.requires.iter().map(|&(a, t)| (v(a), t)));
    g.produces
        .extend(local.produces.iter().map(|&(a, t)| (v(a), t)));
    origins.extend(
        scheme
            .origins
            .iter()
            .map(|(&n, &(base, delta, width))| (v(n), (v(base), delta, width))),
    );
    Ok(offset)
}
struct Instance<'a> {
    addr: Address,
    base: usize,
    calls: Iter<'a, BlockId, CallInfo>,
}
/// Expand generics independently between call sites, keeping recursive calls within an active
/// instance monomorphic. The explicit work stack admits deep call graphs without Rust recursion.
fn expand(
    root: Address,
    base: usize,
    schemes: &BTreeMap<Address, Local>,
    g: &mut Graph,
    origins: &mut Vec<AddressStep>,
    limit: usize,
) -> Result<(), String> {
    let new = |addr, base| Instance {
        addr,
        base,
        calls: schemes[&addr].calls.iter(),
    };
    let mut stack = vec![new(root, base)];
    let mut active = BTreeMap::from([(root, base)]);
    while let Some(frame) = stack.last_mut() {
        let Some((_, site)) = frame.calls.next() else {
            active.remove(&frame.addr);
            stack.pop();
            continue;
        };
        let Some(target) = site.target else { continue };
        let Some(callee) = schemes.get(&target) else {
            continue;
        };
        let fresh = !active.contains_key(&target);
        let location = if fresh {
            instantiate(g, origins, callee, limit)?
        } else {
            active[&target]
        };
        for (&r, &actual) in &site.signature.inputs {
            if let Some(&formal) = callee.signature.inputs.get(&r) {
                g.flow(rebase(actual, frame.base), rebase(formal, location));
            }
        }
        for (&r, &ret) in &callee.signature.outputs {
            if let Some(&receiver) = site.signature.outputs.get(&r) {
                g.flow(rebase(ret, location), rebase(receiver, frame.base));
            }
        }
        if fresh {
            active.insert(target, location);
            stack.push(new(target, location));
        }
    }
    Ok(())
}
pub(super) fn analyze(
    fs: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    limit: usize,
) -> Result<Analysis, String> {
    for (a, f) in fs {
        verify(f).map_err(|e| format!("{a:?}: {e}"))?;
    }
    let known = interfaces(fs, abi);
    let mut frames = BTreeMap::new();
    let mut schemes = BTreeMap::new();
    for (&a, f) in fs {
        let frame = frame::recover(f, abi)?;
        schemes.insert(a, extract(a, f, abi, &known, &frame));
        frames.insert(a, frame);
    }
    let mut constraints = Graph::default();
    let mut origins = Vec::new();
    let mut values = BTreeMap::new();
    let mut signatures = BTreeMap::new();
    let mut calls = BTreeMap::new();
    for (&addr, s) in &schemes {
        let o = instantiate(&mut constraints, &mut origins, s, limit)?;
        signatures.insert(addr, signature(&s.signature, o));
        for (&id, &n) in &s.values {
            values.insert((addr, id), rebase(n, o));
        }
        for (&id, site) in &s.calls {
            calls.insert(
                (addr, id),
                CallInfo {
                    target: site.target,
                    signature: signature(&site.signature, o),
                },
            );
        }
        expand(addr, o, &schemes, &mut constraints, &mut origins, limit)?;
    }
    projections::project(&mut constraints, origins)?;
    let types = solve::solve(&constraints)?;
    Ok(Analysis {
        types,
        values,
        signatures,
        frames,
        calls,
        constraints,
    })
}
