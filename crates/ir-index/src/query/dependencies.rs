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
fn key(row: &FunctionSummary, reference: FieldRef, table: Option<(u16,u64)>) -> Key {
    match reference {
        FieldRef::Global(i) => {
            let a = &row.accesses[i as usize];
            if let Some(at) = a.direct_addr() { return Key { base: Base::Global(at), offset: 0 }; }
            Key { base: if a.cell { Base::Pointee(a.base,a.cell_width.unwrap_or(a.address_bits)) }
                else { Base::Array(a.base,a.stride) }, offset: a.field_offset.unwrap_or(a.offset) }
        }
        FieldRef::Parameter(i) => {
            let p = &row.param_fields[i as usize];
            let base = table.filter(|&(r,_)| r == p.register).map_or(Base::Parameter(row.entry,p.register), |(_,t)| Base::Vtable(t));
            Key { base, offset: p.offset }
        }
    }
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
struct Link(usize, usize, Option<Key>, Key, Option<(usize, usize)>);

// Bind only coordinates from the same call instruction. Joining the callee's
// per-lane constant sets here would invent cross-site pairs of objects.
fn bind(caller: &FunctionSummary, callee: &FunctionSummary, call: &crate::CallEdge,
    slot: usize, n: usize, site: (usize,usize), bits: u16) -> Option<Link> {
    use crate::CallArgValue;
    let dep = callee.field_deps.get(n)?;
    if call.target != callee.entry || !call.kind.is_direct() || call.args.is_empty() { return None; }
    let place = |r: FieldRef| -> Option<Key> {
        let own = key(callee,r,None);
        let FieldRef::Parameter(i) = r else { return Some(own) };
        let p = &callee.param_fields[i as usize];
        for guard in &p.guards {
            let Some(crate::CallArgValue::Const { v }) = call.args.iter()
                .find(|a| a.register == guard.register).map(|a| a.value) else { continue };
            if (v & (u64::MAX >> (64 - guard.width)) == guard.value) != guard.equal { return None; }
        }
        if !crate::native(&p.arithmetic) { return Some(own); }
        let Some(arg) = call.args.iter().find(|arg| arg.register == p.register) else { return Some(own) };
        Some(match arg.value {
            CallArgValue::Const { v } if v != 0 => {
                let at = v.checked_add_signed(p.offset)?;
                if u128::from(at) >= 1u128 << bits { return None; }
                Key { base:Base::Global(at),offset:0 }
            }
            CallArgValue::GlobalWord { base, off } =>
                Key { base:Base::Pointee(base,bits),offset:off.checked_add(p.offset)? },
            CallArgValue::Param { reg, off, arithmetic } if crate::native(&arithmetic) =>
                Key { base:Base::Parameter(caller.entry,reg),offset:off.checked_add(p.offset)? },
            CallArgValue::Frame { .. } | CallArgValue::Const { .. } | CallArgValue::Param { .. } => own,
        })
    };
    let write = place(dep.write)?;
    let read = match dep.read { Some(r) => Some(place(r)?), None => None };
    (write != key(callee,dep.write,None) || read != dep.read.map(|r| key(callee,r,None)))
        .then_some(Link(slot,n,read,write,Some(site)))
}

#[derive(Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Graph {
    links: Vec<Link>,
    truncated: bool,
    #[serde(skip)]
    adjacency: OnceCell<Adjacency>,
}

#[derive(Default)]
struct Adjacency { readers: BTreeMap<Key,Vec<usize>>, writers: BTreeMap<Key,Vec<usize>> }

impl Graph {
    pub(crate) fn build(index: &Index, ordinals: &[usize]) -> Self {
        let mut graph = Self::default();
        for (slot,&ordinal) in ordinals.iter().enumerate() {
            let row = &index.functions[ordinal];
            graph.truncated |= row.field_deps_truncated || row.method_slots_truncated || row.call_args_truncated;
            graph.links.extend(Self::links(index, slot, row));
        }
        if let Some((_,abi)) = super::register_model(&index.header) {
            for (owner,&ordinal) in ordinals.iter().enumerate() {
                let caller = &index.functions[ordinal];
                let mut budget = 8192usize;
                'calls: for (i,call) in caller.calls.iter().enumerate() {
                    if call.args.is_empty() || !call.kind.is_direct() { continue; }
                    let Ok(slot) = ordinals.binary_search_by_key(&call.target, |&j| index.functions[j].entry) else { continue };
                    let callee = &index.functions[ordinals[slot]];
                    for n in 0..callee.field_deps.len() {
                        if budget == 0 { graph.truncated = true; break 'calls; }
                        budget -= 1;
                        if let Some(link) = bind(caller,callee,call,slot,n,(owner,i),abi.pointer_width.bits()) {
                            graph.links.push(link);
                        }
                    }
                }
            }
            graph.links.sort_unstable();
        }
        graph
    }

    fn links(index: &Index, slot: usize, row: &FunctionSummary) -> Vec<Link> {
        if row.field_deps.is_empty() { return Vec::new(); }
        let mut links = Vec::with_capacity(row.field_deps.len());
        let receiver = super::register_model(&index.header).and_then(|(_,abi)| abi.args.first()).map(|r| r.0);
        let mut tables = BTreeSet::new();
        if let Some(r) = receiver { tables.extend(row.method_slots.iter().map(|&(table,_)| (r,table))); }
        tables.extend(row.receiver_stamps.iter().filter(|s| !s.returned && s.offset == 0).map(|s| (s.register,s.table)));
        for (i,d) in row.field_deps.iter().enumerate() {
            let link = |table| Link(slot,i,d.read.map(|r| key(row,r,table)),key(row,d.write,table),None);
            links.push(link(None));
            if matches!(d.write, FieldRef::Parameter(_)) || matches!(d.read, Some(FieldRef::Parameter(_))) {
                links.extend(tables.iter().map(|&table| link(Some(table))));
            }
        }
        if !tables.is_empty() { links.sort_unstable(); links.dedup(); }
        links
    }

    pub(crate) fn validate(&self, count: usize) -> Result<(), String> {
        if !self.links.is_sorted_by(|a,b| a < b) || self.links.iter().any(|l| l.0 >= count || l.1 >= crate::MAX_FIELD_DEPS
            || l.4.is_some_and(|(slot,_)| slot >= count)) {
            return Err("invalid field dependency directory".into());
        }
        Ok(())
    }

    pub(crate) fn check(&self, index: &Index, slot: usize, row: &FunctionSummary) -> Result<(), String> {
        let lo = self.links.partition_point(|l| l.0 < slot);
        let hi = self.links.partition_point(|l| l.0 <= slot);
        if !self.links[lo..hi].iter().filter(|l| l.4.is_none()).copied().eq(Self::links(index,slot,row))
            || !self.truncated && (row.field_deps_truncated || row.method_slots_truncated || row.call_args_truncated) {
            return Err("field dependency directory disagrees with body".into());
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
        let mut queue = VecDeque::new();
        let mut seen = BTreeSet::new();
        for &k in map.keys() {
            let matches = match (global,k.base) {
                (Some(s),Base::Global(at)) => if let Some(off) = offset { s.start().checked_add_signed(off) == Some(at) }
                    else { s.start() == at || s.bytes(&index.header.semantic_contract.memory_regions).contains(&u128::from(at)) },
                (Some(s),Base::Pointee(a,_) | Base::Array(a,_) | Base::Vtable(a)) => a == s.start() && offset.is_none_or(|o| o == k.offset),
                (None,Base::Parameter(pc,r)) => Some(pc) == function && register.is_none_or(|arg| arg == r) && offset.is_none_or(|o| o == k.offset),
                _ => false,
            };
            if matches { queue.push_back((k,None,0)); seen.insert(k); }
        }
        let mut plan = Plan { steps: Vec::new(), truncated: self.truncated,
            pointer_bits: super::register_model(&index.header).map(|(_,abi)| abi.pointer_width.bits()) };
        let max_depth = options.hops.unwrap_or(1);
        while let Some((key,parent,depth)) = queue.pop_front() {
            if depth == max_depth { continue; }
            for &i in map.get(&key).into_iter().flatten() {
                if plan.steps.len() == 16_384 { plan.truncated = true; return Ok(plan); }
                let link = self.links[i];
                let next = if forward { Some(link.3) } else { link.2 };
                if let Some(next) = next && seen.insert(next) { queue.push_back((next,Some(plan.steps.len()),depth+1)); }
                plan.steps.push((link,parent,depth+1));
            }
        }
        Ok(plan)
    }
}

pub(crate) struct Plan { steps: Vec<(Link,Option<usize>,usize)>, truncated: bool, pointer_bits: Option<u16> }

#[derive(Serialize)]
struct Hop<'a> {
    id: usize, parent: Option<usize>, hop: usize, function: Pc, name: &'a str,
    read: Option<Key>, write: Key, read_site: Option<((u32,u32),u16,Option<Pc>)>, write_site: ((u32,u32),u16,Option<Pc>),
    provenance: &'static str, effect: Mutation, amount: u64, may_wrap: bool, matches_effect: bool,
    call: Option<(Pc, Pc)>,
}

impl Plan {
    pub(crate) fn slots(&self) -> impl Iterator<Item=usize> + '_ {
        self.steps.iter().flat_map(|&(link,..)| std::iter::once(link.0).chain(link.4.map(|(owner,_)| owner)))
    }

    pub(crate) fn render<'a>(&self, row: impl Fn(usize) -> &'a FunctionSummary, selector: &str,
        options: QueryOptions<'_>, out: &mut impl Write) -> Result<(),String> {
        let filter = options.dep_effect.unwrap_or("any");
        let direction = options.dep_direction.unwrap_or("backward");
        let mut keep = vec![false; self.steps.len()];
        let matches = |effect| matches!((filter,effect), ("any",_) | ("decrease",Mutation::AffineDec)
            | ("increase",Mutation::AffineInc) | ("zero",Mutation::Zero));
        for (i,&(Link(slot,n,..),parent,_)) in self.steps.iter().enumerate().rev() {
            let link = self.steps[i].0;
            if let Some(site @ (owner,edge)) = link.4 {
                let caller = row(owner);
                let proof = caller.calls.get(edge).and_then(|call|
                    bind(caller,row(slot),call,slot,n,site,self.pointer_bits?));
                if proof != Some(link) { return Err("invalid field dependency call projection".into()); }
            }
            keep[i] |= matches(row(slot).field_deps[n].effect);
            if keep[i] && let Some(p) = parent { keep[p] = true; }
        }
        let mut hops = Vec::new();
        for (id,&(Link(slot,n,read,write,site_ref),parent,hop)) in self.steps.iter().enumerate() {
            if !keep[id] { continue; }
            let f = row(slot);
            let d = f.field_deps[n];
            let site = |r: FieldRef| { let (at,_,width,pc) = r.geometry(f).expect("validated dependency"); (at,width,pc) };
            let table = |k: Key| matches!(k.base, Base::Vtable(_));
            hops.push(Hop { id, parent, hop, function: f.entry, name: &f.name, read, write, read_site: d.read.map(site), write_site: site(d.write),
                call: site_ref.map(|(owner,i)| (row(owner).entry,row(owner).calls[i].source)),
                provenance: if site_ref.is_some() { "via-dispatcher" }
                    else if table(write) || read.is_some_and(table) { "vtable-receiver" } else { "direct" },
                effect: d.effect, amount: d.amount, may_wrap: d.effect.may_wrap(), matches_effect: matches(d.effect) });
        }
        const SCOPE: &str = "Observed payload flow, not execution or alias proof. Affine direction is relative to the source before modular wrap. Vtable membership is conditional.";
        if options.json {
            #[derive(Serialize)]
            struct Report<'a> { query: &'static str, selector: &'a str, direction: &'a str, effect: &'a str, scope: &'static str,
                truncated: bool, hops: Vec<Hop<'a>> }
            crate::display::write_address_json(out,&Report { query:"field-deps",selector,direction,effect:filter,scope:SCOPE,truncated:self.truncated,hops })
                .map_err(|e| e.to_string())?;
            writeln!(out).map_err(|e| e.to_string())
        } else {
            writeln!(out,"Field dependencies {selector} {direction} effect={filter} truncated={}\n{SCOPE}",self.truncated).map_err(|e|e.to_string())?;
            for h in hops {
                writeln!(out,"  hop={} id={} parent={:?} {} {} {} {:?} amount={} may_wrap={} {:x?} {:x?} -> {:x?} {:x?} call={:x?}",
                    h.hop,h.id,h.parent,h.function,h.name,h.provenance,h.effect,h.amount,h.may_wrap,h.read,h.read_site,h.write,h.write_site,h.call).map_err(|e|e.to_string())?;
            }
            Ok(())
        }
    }
}
