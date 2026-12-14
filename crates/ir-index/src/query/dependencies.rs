//! Field adjacency and shortest witnesses. Directory entries are locators:
//! rendering always rebinds them to validated body ordinals.
use super::{QueryOptions, workspace::Selectors};
use crate::{FieldRef, FunctionSummary, Index, Mutation, Pc};
use serde::{Deserialize, Serialize};
use std::{cell::OnceCell, collections::{BTreeMap, BTreeSet, VecDeque}, io::Write};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Base { Global(u64), Pointee(u64, u16), Array(u64, i64), Parameter(Pc,u16), Vtable(u64) }

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Key { base: Base, offset: i64 }

// A direct address must join even if one function used a different anchor.
// A loaded cell (and its storage width) is not the global that stores it.
fn key(row: &FunctionSummary, reference: FieldRef, table: Option<(u16,u64)>, bits:u16) -> Key {
    match reference {
        FieldRef::Global(i) => {
            let a = &row.accesses[i as usize];
            if let Some(at) = a.direct_addr() { return Key { base: Base::Global(at), offset: 0 }; }
            Key { base: if a.cell { Base::Pointee(a.base,a.cell_width.unwrap_or(a.address_bits)) }
                else { Base::Array(a.base,a.stride) }, offset: displacement(a.field_offset.unwrap_or(a.offset),a.address_bits) }
        }
        FieldRef::Parameter(i) => {
            let p = &row.param_fields[i as usize];
            let base = table.filter(|&(r,_)| r == p.register).map_or(Base::Parameter(row.entry,p.register), |(_,t)| Base::Vtable(t));
            Key { base, offset: displacement(p.offset,bits) }
        }
    }
}

// Call certificates run from the leaf outwards. A path, rather than a set of
// per-lane values, keeps both endpoints tied to the same dispatcher sites.
type Site = (usize,usize);
#[derive(Clone, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
struct Link(usize, usize, Option<Key>, Key, Vec<Site>);

const MAX_CHAIN: usize = 8;
const MAX_LINKS: usize = 262_144;
const ROW_WORK: usize = 8192;

fn add(base: u64, offset: i64, bits: u16) -> u64 {
    base.wrapping_add_signed(offset) & (u64::MAX >> (64 - bits))
}

fn displacement(n: i64, bits: u16) -> i64 { (n << (64 - bits)) >> (64 - bits) }

fn bind<'a>(row: impl Fn(usize) -> &'a FunctionSummary, leaf: usize, n: usize, path: &[Site], bits: u16)
    -> Result<Option<(Option<Key>,Key)>,()> {
    use crate::{AddressArithmetic, CallArgValue};
    let callee = row(leaf);
    let dep = callee.field_deps.get(n).ok_or(())?;
    let mut target = callee.entry;
    for &(owner,site) in path {
        let caller = row(owner);
        let call = caller.calls.get(site).ok_or(())?;
        if !call.kind.is_direct() || call.target != target { return Err(()); }
        target = caller.entry;
    }
    let place = |r| -> Result<Option<Key>,()> {
        let FieldRef::Parameter(i) = r else { return Ok(Some(key(callee,r,None,bits))) };
        let p = &callee.param_fields[i as usize];
        let mut register = p.register;
        let mut offset = p.offset;
        let mut arithmetic = p.arithmetic;
        for (depth,&(owner,site)) in path.iter().enumerate() {
            let caller = row(owner);
            let args = &caller.calls[site].args;
            if depth == 0 {
                for guard in &p.guards {
                    if let Some(CallArgValue::Const { v }) = args.iter().find(|a| a.register == guard.register).map(|a| a.value)
                        && (v & (u64::MAX >> (64 - guard.width)) == guard.value) != guard.equal { return Ok(None); }
                }
            }
            match args.iter().find(|a| a.register == register).ok_or(())?.value {
                CallArgValue::Const { v } => {
                    let at = match arithmetic {
                        AddressArithmetic::Native => add(v,offset,bits),
                        AddressArithmetic::SignExtended { word,outer_offset } => {
                            let sum = v.wrapping_add_signed(offset.wrapping_sub(outer_offset));
                            add(displacement(sum as i64,word.bits()) as u64,outer_offset,bits)
                        }
                    };
                    return Ok(Some(Key { base:Base::Global(at),offset:0 }));
                }
                CallArgValue::GlobalWord { base,off } if crate::native(&arithmetic) =>
                    return Ok(Some(Key { base:Base::Pointee(base,bits),offset:displacement(off.wrapping_add(offset),bits) })),
                CallArgValue::Param { reg,off,arithmetic: form } if crate::native(&arithmetic) => {
                    register = reg;
                    arithmetic = match form {
                        AddressArithmetic::Native => form,
                        AddressArithmetic::SignExtended { word,outer_offset } =>
                            AddressArithmetic::SignExtended { word,outer_offset:outer_offset.wrapping_add(offset) },
                    };
                    offset = displacement(off.wrapping_add(offset),bits);
                    if let AddressArithmetic::SignExtended { outer_offset,.. } = form { offset = offset.wrapping_add(outer_offset); }
                }
                CallArgValue::Frame { .. } | CallArgValue::GlobalWord { .. } | CallArgValue::Param { .. } => return Err(()),
            }
        }
        if !crate::native(&arithmetic) { return Err(()); }
        Ok(Some(Key { base:Base::Parameter(target,register),offset }))
    };
    let Some(write) = place(dep.write)? else { return Ok(None) };
    let read = if let Some(r) = dep.read { let Some(k) = place(r)? else { return Ok(None) }; Some(k) } else { None };
    Ok(Some((read,write)))
}

#[derive(Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Graph {
    links: Vec<Link>,
    proofs: Vec<[u8;32]>,
    payload_incomplete: bool,
    catalog_incomplete: bool,
    work_truncated: bool,
    depth_truncated: bool,
    #[serde(skip)]
    adjacency: OnceCell<Adjacency>,
}

#[derive(Default)]
struct Adjacency { readers: BTreeMap<Key,Vec<usize>>, writers: BTreeMap<Key,Vec<usize>> }

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn receiver_projection_budget_is_absorbing_and_cycles_stop() {
        let mut index = crate::tests::delegation_fixture();
        index.functions.truncate(1);
        let row = &mut index.functions[0];
        row.method_slots = (1..=64).map(|i|(i * 4,0)).collect();
        row.calls[0].target = row.entry;
        for i in 0..160u32 {
            row.param_fields.push(crate::ParamField { site:(0,i),register:0,offset:i64::from(i),arithmetic:crate::AddressArithmetic::Native,
                width:8,write:true,source:None,type_hint:None,guarded:false,guards:Vec::new() });
            row.field_deps.push(crate::FieldDep { write:FieldRef::Parameter(i),read:None,effect:Mutation::Zero,amount:0 });
        }
        let graph = Graph::build(&index,&[0]);
        assert!(graph.work_truncated && graph.depth_truncated);
        assert!(graph.links.len() <= ROW_WORK);
        assert!(!graph.links.iter().any(|link| link.1 == 159));
    }
}

impl Graph {
    pub(crate) fn certificate(&self, selectors:&Selectors, objects:&[crate::ObjectName],
        annotations:&ir_analysis::project::Annotations) -> String {
        let digest = if objects.is_sorted() {
            crate::session::sha256::serialized((selectors,objects,annotations,self))
        } else {
            let mut sorted: Vec<_> = objects.iter().collect();
            sorted.sort_unstable();
            crate::session::sha256::serialized((selectors,sorted,annotations,self))
        };
        digest.iter().map(|b| format!("{b:02x}")).collect()
    }

    pub(crate) fn build(index: &Index, ordinals: &[usize]) -> Self {
        let mut graph = Self::default();
        let row = |slot:usize| &index.functions[ordinals[slot]];
        let abi = super::register_model(&index.header).map(|(_,abi)| abi);
        let bits = abi.map_or(64, |a| a.pointer_width.bits());
        let mut incoming = BTreeMap::<usize,Vec<Site>>::new();
        let mut work = MAX_LINKS * 4;
        for owner in 0..ordinals.len() {
            let f = row(owner);
            graph.work_truncated |= f.field_deps_truncated || f.param_fields_truncated || f.method_slots_truncated || f.call_args_truncated;
            graph.payload_incomplete |= f.field_payload_incomplete;
            graph.catalog_incomplete |= f.failure.is_some() || f.local_unresolved || f.unmodeled
                || f.effects.unknown_call || f.effects.unresolved_indirect
                || f.effects.unknown_read || f.effects.unknown_write || !f.unlisted.is_empty()
                || f.calls.iter().any(|e| e.kind.independent_target() || e.kind == crate::EdgeKind::DirectExternal)
                || f.indirect_sites.iter().flatten().any(|s| s.kind == crate::SiteKind::ComputedCall
                    || s.completeness != crate::Completeness::Exhaustive);
            // Empty adjacency is a claim too. Commit every row, not just
            // rows for which a dependency happened to be recovered.
            graph.proofs.push(crate::session::sha256::serialized(f));
            for (i,c) in f.calls.iter().enumerate().filter(|(_,c)| c.kind.is_direct()) {
                if work == 0 { graph.work_truncated = true; break; }
                work -= 1;
                if let Ok(slot) = ordinals.binary_search_by_key(&c.target, |&j| index.functions[j].entry) {
                    incoming.entry(slot).or_default().push((owner,i));
                } else { graph.catalog_incomplete = true; }
            }
        }
        for slot in 0..ordinals.len() {
            let f = row(slot);
            if f.field_deps.is_empty() { continue; }
            let mut budget = ROW_WORK.min(work);
            let initial = budget;
            if budget == 0 || graph.links.len() >= MAX_LINKS { graph.work_truncated = true; break; }
            let mut tables = BTreeSet::new();
            let slots = abi.and_then(|a| a.args.first()).into_iter()
                .flat_map(|r| f.method_slots.iter().map(move |&(table,_)| (r.0,table)));
            let stamps = f.receiver_stamps.iter().filter(|s| !s.returned && s.offset == 0).map(|s| (s.register,s.table));
            for table in slots.chain(stamps) {
                if budget == 0 { graph.work_truncated = true; break; }
                budget -= 1;
                tables.insert(table);
            }
            'deps: for (n,d) in f.field_deps.iter().enumerate() {
                let parameter = matches!(d.write, FieldRef::Parameter(_)) || matches!(d.read, Some(FieldRef::Parameter(_)));
                for table in std::iter::once(None).chain(tables.iter().copied().map(Some).take(if parameter { tables.len() } else { 0 })) {
                    if budget == 0 || graph.links.len() >= MAX_LINKS { graph.work_truncated = true; break 'deps; }
                    budget -= 1;
                    graph.links.push(Link(slot,n,d.read.map(|r| key(f,r,table,bits)),key(f,d.write,table,bits),Vec::new()));
                }
                if !parameter || !incoming.contains_key(&slot) { continue; }
                let Some(abi) = abi else { graph.work_truncated = true; continue };
                let mut queue = VecDeque::from([(slot,Vec::<Site>::new())]);
                while let Some((at,path)) = queue.pop_front() {
                    let Some(calls) = incoming.get(&at) else { continue };
                    if path.len() == MAX_CHAIN { graph.depth_truncated = true; continue; }
                    for &site @ (owner,_) in calls {
                        if budget == 0 || graph.links.len() >= MAX_LINKS { graph.work_truncated = true; break 'deps; }
                        budget -= 1;
                        if owner == slot || path.iter().any(|s| s.0 == owner) { graph.depth_truncated = true; continue; }
                        let mut next = path.clone();
                        next.push(site);
                        match bind(row,slot,n,&next,abi.pointer_width.bits()) {
                            Ok(None) => continue,
                            Err(()) => { graph.work_truncated = true; continue; }
                            Ok(Some((read,write))) => {
                                if matches!(write.base,Base::Parameter(..)) || read.is_some_and(|k| matches!(k.base,Base::Parameter(..))) {
                                    queue.push_back((owner,next.clone()));
                                }
                                graph.links.push(Link(slot,n,read,write,next));
                            }
                        }
                    }
                }
            }
            work -= initial - budget;
        }
        graph.links.sort_unstable();
        graph.links.dedup();
        graph
    }

    pub(crate) fn validate(&self, count: usize) -> Result<(), String> {
        if self.links.len() > MAX_LINKS || !self.links.is_sorted_by(|a,b| a < b)
            || self.proofs.len() != count
            || self.links.iter().any(|l| l.0 >= count || l.1 >= crate::MAX_FIELD_DEPS
                || l.4.len() > MAX_CHAIN || l.4.iter().any(|&(slot,_)| slot >= count)) {
            return Err("invalid field dependency directory".into());
        }
        Ok(())
    }

    pub(crate) fn check(&self, slot: usize, row: &FunctionSummary) -> Result<(), String> {
        if self.proofs.get(slot) != Some(&crate::session::sha256::serialized(row)) {
            return Err("query directory disagrees with body".into());
        }
        Ok(())
    }

    pub(crate) fn plan(&self, index: &Index, selectors: &Selectors, value: &str, options: QueryOptions<'_>) -> Result<Plan,String> {
        let adjacency = self.adjacency.get_or_init(|| {
            let mut a = Adjacency::default();
            for (i,l) in self.links.iter().enumerate() {
                if let Some(k) = l.2 { a.readers.entry(k).or_default().push(i); }
                a.writers.entry(l.3).or_default().push(i);
            }
            a
        });
        let mut names = index.query_names(None,None);
        names.sidecar = options.overlay;
        let offset = options.witnesses.offset.map(i64::try_from).transpose().map_err(|_| "offset exceeds i64")?;
        let (target,register) = if let Some((name,r)) = value.rsplit_once(":r") && !r.is_empty() && r.bytes().all(|c| c.is_ascii_digit()) {
            (name, Some(r.parse::<u16>().map_err(|_| "invalid parameter register")?))
        } else { (value,None) };
        let global = if register.is_some() || target.starts_with("fn:") { None } else {
            index.resolve_global_point(&names,target.strip_prefix("global:").unwrap_or(target))?
        };
        let function = if global.is_none() { Some(selectors.select(index,target.strip_prefix("fn:").unwrap_or(target))?) } else { None };
        let forward = options.dep_direction == Some("forward");
        let map = if forward { &adjacency.readers } else { &adjacency.writers };
        let pointer_bits = super::register_model(&index.header).map(|(_,abi)| abi.pointer_width.bits());
        let offset = offset.map(|off| displacement(off,pointer_bits.unwrap_or(64)));
        let mut queue = VecDeque::new();
        let mut seen = BTreeSet::new();
        for &k in map.keys() {
            let matches = match (global,k.base) {
                (Some(s),Base::Global(at)) => if let Some(off) = offset { add(s.start(),off,pointer_bits.unwrap_or(64)) == at }
                    else { s.start() == at || s.bytes(&index.header.semantic_contract.memory_regions).contains(&u128::from(at)) },
                (Some(s),Base::Pointee(a,_) | Base::Array(a,_) | Base::Vtable(a)) => a == s.start() && offset.is_none_or(|o| o == k.offset),
                (None,Base::Parameter(pc,r)) => Some(pc) == function && register.is_none_or(|arg| arg == r) && offset.is_none_or(|o| o == k.offset),
                _ => false,
            };
            if matches { queue.push_back((k,None,0)); seen.insert(k); }
        }
        let mut plan = Plan { steps: Vec::new(), work_truncated:self.work_truncated, depth_truncated:self.depth_truncated,
            payload_incomplete:self.payload_incomplete, catalog_incomplete:self.catalog_incomplete, pointer_bits };
        let max_depth = options.hops.unwrap_or(1);
        while let Some((key,parent,depth)) = queue.pop_front() {
            if depth == max_depth { plan.depth_truncated = true; continue; }
            for &i in map.get(&key).into_iter().flatten() {
                if plan.steps.len() == 16_384 { plan.work_truncated = true; return Ok(plan); }
                let link = self.links[i].clone();
                let next = if forward { Some(link.3) } else { link.2 };
                if let Some(next) = next && seen.insert(next) {
                    if depth + 1 == max_depth { plan.depth_truncated = true; }
                    else { queue.push_back((next,Some(plan.steps.len()),depth+1)); }
                }
                plan.steps.push((link,parent,depth+1));
            }
        }
        Ok(plan)
    }
}

pub(crate) struct Plan {
    steps: Vec<(Link,Option<usize>,usize)>, work_truncated: bool, depth_truncated: bool,
    payload_incomplete: bool, catalog_incomplete: bool, pointer_bits: Option<u16>,
}

#[derive(Serialize)]
struct Effect {
    read: Option<Key>, write: Key, read_site: Option<((u32,u32),u16,Option<Pc>)>, write_site: ((u32,u32),u16,Option<Pc>),
    provenance: &'static str, effect: Mutation, amount: u64, may_wrap: bool,
}

fn effect(f: &FunctionSummary, d: crate::FieldDep, read: Option<Key>, write: Key, delegated: bool) -> Effect {
    let site = |r: FieldRef| { let (at,_,width,pc) = r.geometry(f).expect("validated dependency"); (at,width,pc) };
    let table = |k: Key| matches!(k.base, Base::Vtable(_));
    Effect { read, write, read_site: d.read.map(site), write_site: site(d.write),
        provenance: if delegated { "via-dispatcher" } else if table(write) || read.is_some_and(table) { "vtable-receiver" } else { "direct" },
        effect: d.effect, amount: d.amount, may_wrap: d.effect.may_wrap() }
}

impl FunctionSummary {
    /// Row-local --field-deps effects, with resolved fields rather than opaque ordinals.
    pub fn field_effects(&self, header: &crate::Header) -> impl Iterator<Item = impl Serialize> {
        let bits = super::register_model(header).map_or(64, |(_, abi)| abi.pointer_width.bits());
        let resolve = move |r| key(self, r, None, bits);
        self.field_deps.iter().map(move |&d| effect(self, d, d.read.map(resolve), resolve(d.write), false))
    }
}

#[derive(Serialize)]
struct Hop<'a> {
    id: usize, parent: Option<usize>, hop: usize, function: Pc, name: &'a str,
    #[serde(flatten)]
    dependency: Effect,
    matches_effect: bool,
    call: Option<(Pc, Pc)>,
    call_path: Vec<(Pc,Pc)>,
}

impl Plan {
    pub(crate) fn slots(&self) -> impl Iterator<Item=usize> + '_ {
        self.steps.iter().flat_map(|(link,..)| std::iter::once(link.0).chain(link.4.iter().map(|s| s.0)))
    }

    pub(crate) fn render<'a>(&self, row: impl Fn(usize) -> &'a FunctionSummary, selector: &str,
        options: QueryOptions<'_>, out: &mut impl Write) -> Result<(),String> {
        let filter = options.dep_effect.unwrap_or("any");
        let direction = options.dep_direction.unwrap_or("backward");
        let mut keep = vec![false; self.steps.len()];
        let matches = |effect| matches!((filter,effect), ("any",_) | ("decrease",Mutation::AffineDec)
            | ("increase",Mutation::AffineInc) | ("zero",Mutation::Zero));
        for (i,&(Link(slot,n,..),parent,_)) in self.steps.iter().enumerate().rev() {
            let link = &self.steps[i].0;
            if n >= row(slot).field_deps.len() || !link.4.is_empty() && self.pointer_bits.and_then(|bits|
                bind(&row,slot,n,&link.4,bits).ok().flatten()) != Some((link.2,link.3)) {
                return Err("invalid field dependency call projection".into());
            }
            keep[i] |= matches(row(slot).field_deps[n].effect);
            if keep[i] && let Some(p) = parent { keep[p] = true; }
        }
        let mut hops = Vec::new();
        for (id,&(Link(slot,n,read,write,ref path),parent,hop)) in self.steps.iter().enumerate() {
            if !keep[id] { continue; }
            let f = row(slot);
            let d = f.field_deps[n];
            let call_path: Vec<_> = path.iter().rev().map(|&(owner,i)| (row(owner).entry,row(owner).calls[i].source)).collect();
            hops.push(Hop { id, parent, hop, function: f.entry, name: &f.name, dependency: effect(f, d, read, write, !path.is_empty()),
                call: call_path.first().copied(), call_path, matches_effect: matches(d.effect) });
        }
        const SCOPE: &str = "Observed payload flow, not execution or alias proof. Affine direction is relative to the source before modular wrap. Vtable membership is conditional.";
        let (work_truncated, depth_truncated) = (self.work_truncated, self.depth_truncated);
        let (payload_incomplete,catalog_incomplete) = (self.payload_incomplete,self.catalog_incomplete);
        let truncated = work_truncated || depth_truncated || payload_incomplete || catalog_incomplete;
        if options.json {
            #[derive(Serialize)]
            struct Report<'a> { query: &'static str, selector: &'a str, direction: &'a str, effect: &'a str, scope: &'static str,
                truncated: bool, work_truncated:bool, depth_truncated:bool, payload_incomplete:bool, catalog_incomplete:bool, hops: Vec<Hop<'a>> }
            crate::display::write_address_json(out,&Report { query:"field-deps",selector,direction,effect:filter,scope:SCOPE,
                truncated,work_truncated,depth_truncated,payload_incomplete,catalog_incomplete,hops })
                .map_err(|e| e.to_string())?;
            writeln!(out).map_err(|e| e.to_string())
        } else {
            writeln!(out,"Field dependencies {selector} {direction} effect={filter} truncated={truncated} work_truncated={work_truncated} depth_truncated={depth_truncated} payload_incomplete={payload_incomplete} catalog_incomplete={catalog_incomplete}\n{SCOPE}").map_err(|e|e.to_string())?;
            for h in hops {
                let d = h.dependency;
                writeln!(out,"  hop={} id={} parent={:?} {} {} {} {:?} amount={} may_wrap={} {:x?} {:x?} -> {:x?} {:x?} call={:x?}",
                    h.hop,h.id,h.parent,h.function,h.name,d.provenance,d.effect,d.amount,d.may_wrap,d.read,d.read_site,d.write,d.write_site,h.call_path).map_err(|e|e.to_string())?;
            }
            Ok(())
        }
    }
}
