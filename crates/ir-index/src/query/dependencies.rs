//! Field adjacency and shortest witnesses. Directory entries are locators:
//! rendering always rebinds them to validated body ordinals.
use super::{QueryOptions, workspace::Selectors};
use crate::{AddressArithmetic, CallArgValue, FieldCoordinate, FieldRef, PublishedSummary, Index, MatchKind, Mutation, Pc};
use serde::{Deserialize, Serialize};
use std::{cell::OnceCell, collections::{BTreeMap, BTreeSet, VecDeque}, io::Write};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Base { Global(u64), Pointee(u64, u16), Array(u64), Parameter(Pc,u16), Vtable(u64) }

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Key {
    base: Base,
    offset: i64,
    address_bits: u16,
    arithmetic: AddressArithmetic,
    stride: i64,
    bounds: Option<(u64,u64)>,
}

impl Key {
    fn scalar(base: Base, offset: i64, address_bits: u16) -> Self {
        Self { base, offset:displacement(offset,address_bits), address_bits,
            arithmetic:AddressArithmetic::Native, stride:0, bounds:None }
    }

    fn mapped(self, regions: &[crate::GlobalRegion]) -> bool {
        let Base::Pointee(base, width) = self.base else { return true };
        crate::globals::Cell(base, width, self.address_bits).coverage(regions) == crate::globals::Coverage::Mapped
    }

    fn selects(self, offset: i64) -> Result<Option<MatchKind>, &'static str> {
        // The serialized directory stores the combined displacement. Undo
        // the outer adjustment before solving in the inner word.
        let (base, cell_width) = match self.base {
            Base::Array(base) => (base, None),
            Base::Pointee(base, width) => (base, Some(width)),
            Base::Global(_) | Base::Parameter(..) | Base::Vtable(_) => {
                if !crate::native(&self.arithmetic) { return Err("unknown word-truncated anchor"); }
                (0, None)
            }
        };
        let (form, outer) = match self.arithmetic {
            AddressArithmetic::Native => (crate::globals::Form::Native, 0),
            AddressArithmetic::SignExtended { word, outer_offset } =>
                (crate::globals::Form::SignExtended { word: word.bits(), outer: outer_offset }, outer_offset),
        };
        let a = crate::Access { base, cell: cell_width.is_some(), cell_width, address_bits: self.address_bits,
            width: 8, offset: self.offset.wrapping_sub(outer), stride: self.stride, bounds: self.bounds, ..Default::default() };
        FieldCoordinate::from_parts(&a, form).classify(offset)
    }
}

// A direct address must join even if one function used a different anchor.
// A loaded cell (and its storage width) is not the global that stores it.
fn key(row: &PublishedSummary, reference: FieldRef, table: Option<(u16,u64)>, bits:u16) -> Key {
    match reference {
        FieldRef::Global(i) => {
            let a = &row.local().accesses[i as usize];
            if let Some(at) = a.direct_addr() { return Key::scalar(Base::Global(at),0,a.address_bits); }
            let arithmetic = FieldCoordinate::new(a).expect("validated access").arithmetic();
            let base = if a.cell { Base::Pointee(a.base,a.cell_width.unwrap_or(a.address_bits)) } else { Base::Array(a.base) };
            // Use the physical bias, not a display-only logical field label.
            let outer = match arithmetic { AddressArithmetic::Native => 0, AddressArithmetic::SignExtended { outer_offset,.. } => outer_offset };
            Key { arithmetic, stride:a.stride, bounds:a.bounds,
                ..Key::scalar(base,a.offset.wrapping_add(outer),a.address_bits) }
        }
        FieldRef::Parameter(i) => {
            let p = &row.local().param_fields[i as usize];
            let base = table.filter(|&(r,_)| r == p.register).map_or(Base::Parameter(row.entry,p.register), |(_,t)| Base::Vtable(t));
            Key { arithmetic:p.arithmetic, ..Key::scalar(base,p.offset,bits) }
        }
    }
}

// Call certificates run from the leaf outwards. A path, rather than a set of
// per-lane values, keeps both endpoints tied to the same dispatcher sites.
type Site = (usize,usize);
#[derive(Clone, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
struct Link(usize, usize, Option<Key>, Key, Vec<Site>);

const MAX_WITNESSES: usize = 16_384;
const MAX_CHAIN: usize = 8;
const MAX_LINKS: usize = 262_144;
const ROW_WORK: usize = 8192;

fn add(base: u64, offset: i64, bits: u16) -> u64 {
    base.wrapping_add_signed(offset) & (u64::MAX >> (64 - bits))
}

fn displacement(n: i64, bits: u16) -> i64 { (n << (64 - bits)) >> (64 - bits) }

#[derive(Clone, Copy, PartialEq, Eq)]
enum Route { Matched, Forwarded, Unknown, Excluded }

fn route<'a>(row: &impl Fn(usize) -> &'a PublishedSummary, leaf: &PublishedSummary, d: &crate::FieldDep, path: &[Site]) -> Route {
    let mut result = Route::Matched;
    for field in std::iter::once(d.write).chain(d.read) {
        let FieldRef::Parameter(i) = field else { continue };
        for guard in &leaf.local().param_fields[i as usize].guards {
            let mut reg = guard.register;
            let mut bias = 0u64;
            let mut resolved = false;
            for &(owner,site) in path {
                let args = &row(owner).joined().calls[site].args;
                match args.iter().find(|a| a.register == reg).map(|a| a.value) {
                    Some(CallArgValue::Const { v }) => {
                        let masked = v.wrapping_add(bias) & (u64::MAX >> (64 - guard.width));
                        if (masked == guard.value) != guard.equal { return Route::Excluded; }
                        resolved = true;
                        break;
                    }
                    Some(CallArgValue::Param { reg: source, off, arithmetic }) => {
                        reg = source;
                        bias = bias.wrapping_add_signed(off);
                        if let AddressArithmetic::SignExtended { word, outer_offset } = arithmetic {
                            if word.bits() < guard.width { result = Route::Unknown; break; }
                            bias = bias.wrapping_add_signed(outer_offset);
                        }
                    }
                    _ => { result = Route::Unknown; break; }
                }
            }
            if !resolved && result == Route::Matched { result = Route::Forwarded; }
        }
    }
    result
}

fn bind<'a>(row: impl Fn(usize) -> &'a PublishedSummary, leaf: usize, n: usize, path: &[Site], bits: u16)
    -> Result<Option<(Option<Key>,Key,Route)>,()> {
    let callee = row(leaf);
    let dep = callee.local().field_deps.get(n).ok_or(())?;
    let mut target = callee.entry;
    for &(owner,site) in path {
        let caller = row(owner);
        let call = caller.joined().calls.get(site).ok_or(())?;
        if !call.kind.is_direct() || call.target != target { return Err(()); }
        target = caller.entry;
    }
    let route = route(&row, callee, dep, path);
    if route == Route::Excluded { return Ok(None); }
    let place = |r| -> Result<Option<Key>,()> {
        let FieldRef::Parameter(i) = r else { return Ok(Some(key(callee,r,None,bits))) };
        let p = &callee.local().param_fields[i as usize];
        let mut register = p.register;
        let mut offset = p.offset;
        let mut arithmetic = p.arithmetic;
        for &(owner,site) in path {
            let caller = row(owner);
            let args = &caller.joined().calls[site].args;
            match args.iter().find(|a| a.register == register).ok_or(())?.value {
                CallArgValue::Const { v } => {
                    let at = match arithmetic {
                        AddressArithmetic::Native => add(v,offset,bits),
                        AddressArithmetic::SignExtended { word,outer_offset } => {
                            let sum = v.wrapping_add_signed(offset.wrapping_sub(outer_offset));
                            add(displacement(sum as i64,word.bits()) as u64,outer_offset,bits)
                        }
                    };
                    return Ok(Some(Key::scalar(Base::Global(at),0,bits)));
                }
                CallArgValue::GlobalWord { base,off } if crate::native(&arithmetic) =>
                    return Ok(Some(Key::scalar(Base::Pointee(base,bits),off.wrapping_add(offset),bits))),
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
        Ok(Some(Key { arithmetic, ..Key::scalar(Base::Parameter(target,register),offset,bits) }))
    };
    let Some(write) = place(dep.write)? else { return Ok(None) };
    let read = if let Some(r) = dep.read { let Some(k) = place(r)? else { return Ok(None) }; Some(k) } else { None };
    Ok(Some((read,write,route)))
}

#[derive(Default, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct Graph {
    links: Vec<Link>,
    proofs: Vec<[u8;32]>,
    // (callee, caller) body slots. Independent of field traversal budgets;
    // includes direct calls with no source PC and multiple sites per caller.
    incoming: Vec<(usize, usize)>,
    pub(crate) numeric: crate::numeric::Directory,
    payload_incomplete: bool,
    catalog_incomplete: bool,
    routing_incomplete: bool,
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
    fn physical_candidates_cannot_evict_a_rebound_structural_root() -> Result<(), String> {
        let mut index = crate::tests::delegation_fixture();
        let dep = crate::FieldDep { write: FieldRef::Global(0), read: None, effect: Mutation::Zero, amount: 0 };
        // Same physical key, different logical fields. The only structural
        // witness sorts after an entire output budget of modular matches.
        index.functions = (0..=MAX_WITNESSES / 1024).map(|i| {
            let last = i == MAX_WITNESSES / 1024;
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0, 0x1000 + i as u64 * 4);
                fixture.edit_local().accesses = vec![crate::Access { base: 0x6000, stride: 88, width: 16, address_bits: 32, write: true,
                    field_offset: last.then_some(40), site: Some((0, 0)), ..Default::default() }];
                fixture.edit_local().field_deps = vec![dep; if last { 1 } else { 1024 }];
                fixture
            }
        }).collect();
        let (selectors, ordinals) = Selectors::build(&index);
        let graph = Graph::build(&index, &ordinals);
        let mut options = QueryOptions::default();
        options.witnesses.offset = Some(40);
        let roots = graph.roots(&index, &selectors, "0x6000", options)?;
        let plan = graph.expand(&index, roots, options, |i| &index.functions[ordinals[i]])?;
        let (first, _, _, kind) = &plan.steps[0];
        assert_eq!((*kind, first.0), (MatchKind::Structural, index.functions.len() - 1));
        assert!(plan.work_truncated);
        assert!(plan.steps[1..].iter().all(|s| s.3 == MatchKind::PossibleUnbounded));
        Ok(())
    }

    #[test]
    fn pointee_bridges_require_every_storage_byte_in_both_directions() -> Result<(), String> {
        use crate::GlobalRegion;
        let mut index = crate::tests::delegation_fixture();
        let bridge = 0x3ffe;
        let access = |base, write| crate::Access { base, cell: base == bridge, width: 8, address_bits: 32, write,
            site: Some((0, u32::from(write))), ..Default::default() };
        index.functions = [(0x100, bridge), (bridge, 0x200)].into_iter().map(|(from, to)| {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, from);
            fixture.edit_local().accesses = vec![access(from, false), access(to, true)];
            fixture.edit_local().field_deps = vec![crate::FieldDep { read: Some(FieldRef::Global(0)), write: FieldRef::Global(1),
                effect: Mutation::DirectCopy, amount: 0 }];
            fixture
        }).collect();
        for (start, end, mapped) in [(0, 0x4000, false), (0x4001, 0x4100, false), (0x4000, 0x4100, true)] {
            index.header.semantic_contract.memory_regions = vec![GlobalRegion { start: 0, end: 0x4000 }];
            if start != 0 { index.header.semantic_contract.memory_regions.push(GlobalRegion { start, end }); }
            for (direction, target) in [("forward", "0x100"), ("backward", "0x200")] {
                let mut out = Vec::new();
                index.query_with_options("--field-deps", Some(target), &mut out, None, None,
                    QueryOptions { dep_direction: Some(direction), hops: Some(2), json: true, ..Default::default() })?;
                let result: serde_json::Value = serde_json::from_slice(&out).map_err(|e| e.to_string())?;
                assert_eq!(result["hops"].as_array().expect("hops").len(), if mapped { 2 } else { 1 }, "{result}");
                assert_eq!(result["catalog_incomplete"], !mapped);
            }
        }
        Ok(())
    }

    #[test]
    fn forwarded_guards_require_a_matching_outer_lane() -> Result<(),String> {
        use crate::{CallEdge, CallSiteArg, EdgeKind, FieldDep, FieldGuard, ParamField};
        let mut index = crate::tests::delegation_fixture();
        let [leaf,wrapper,outer] = [Pc(0,0x100),Pc(0,0x200),Pc(0,0x300)];
        let edge = |target, args| CallEdge { target, args, source:target, kind:EdgeKind::Direct, location:None, reads:None };
        let constant = |register,v| CallSiteArg { register, value:CallArgValue::Const { v } };
        let forward = |register,reg| CallSiteArg { register, value:CallArgValue::Param { reg,off:0,arithmetic:AddressArithmetic::Native } };
        index.functions = vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = leaf;
                fixture.edit_local().param_fields = vec![ParamField { site:(1,0), register:0, width:32, offset:4,
                source:None, guarded:false, type_hint:None, write:true, arithmetic:AddressArithmetic::Native,
                guards:vec![FieldGuard { block:0,register:1,width:8,equal:true,value:7 }] }];
                fixture.edit_local().field_deps = vec![FieldDep { write:FieldRef::Parameter(0),read:None,effect:Mutation::Zero,amount:0 }];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = wrapper;
                fixture.edit_joined().calls = vec![edge(leaf,vec![forward(0,0),forward(1,2)])];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = outer;
                fixture.edit_joined().calls = vec![edge(wrapper,vec![constant(0,0x6000)])];
                fixture
            },
        ];
        for value in [None,Some(8),Some(0x107)] {
            let args = &mut index.functions[2].edit_joined().calls[0].args;
            args.truncate(1);
            if let Some(v) = value { args.push(constant(2,v)); }
            let mut out = Vec::new();
            index.query_with_options("--field-deps",Some("0x6004"),&mut out,None,None,QueryOptions { json:true,..Default::default() })?;
            let report:serde_json::Value = serde_json::from_slice(&out).map_err(|e| e.to_string())?;
            assert_eq!(report["routing_incomplete"],value.is_none());
            assert_eq!(report["hops"].as_array().expect("hops").len(),usize::from(value == Some(0x107)));
            if value == Some(0x107) { assert_eq!(report["hops"][0]["call_path"].as_array().expect("path").len(),2); }
        }
        Ok(())
    }

    #[test]
    fn symbolic_field_identity_never_joins_disjoint_index_or_word_coordinates() -> Result<(),String> {
        let mut index = crate::tests::delegation_fixture();
        index.header.semantic_contract = crate::SemanticContract::new(&"a".repeat(40),"mips",arch_common::abi::O32.name,Default::default());
        let access = |cell:bool, base, write| crate::Access { base, cell, cell_width:cell.then_some(32), address_bits:64,
            width:32, write, site:Some((0,u32::from(write))), ..Default::default() };
        let dep = |read| crate::FieldDep { write:FieldRef::Global(0), read, effect:Mutation::Computed, amount:0 };
        let cell = 0x4000;
        index.functions = vec![
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0,0x100);
                fixture.edit_local().accesses = vec![access(false,0x6000,true),access(true,cell,false)];
                fixture.edit_local().field_deps = vec![dep(Some(FieldRef::Global(1)))];
                fixture
            },
            {
                let mut fixture = PublishedSummary::fixture();
                fixture.edit_identity().entry = Pc(0,0x200);
                fixture.edit_local().accesses = vec![access(true,cell,true)];
                fixture.edit_local().field_deps = vec![dep(None)];
                fixture
            },
        ];
        for kind in 0..3 {
            let a = &mut index.functions[1].edit_local().accesses[0];
            a.stride = if kind == 1 { 8 } else { 0 };
            a.bounds = (kind == 1).then_some((1,3));
            if kind == 2 {
                a.arithmetic = AddressArithmetic::SignExtended { word: ir_core::ast::Width::B32, outer_offset: 0 };
            }
            let mut out = Vec::new();
            index.query_with_options("--field-deps",Some("0x6000"),&mut out,None,None,
                QueryOptions { json:true,hops:Some(2),..Default::default() })?;
            let report:serde_json::Value = serde_json::from_slice(&out).map_err(|e|e.to_string())?;
            assert_eq!(report["hops"].as_array().expect("hops").len(), if kind == 0 { 2 } else { 1 }, "{report}");
            let key = key(&index.functions[1], FieldRef::Global(0),None,64);
            if kind == 1 {
                assert_eq!([0,8,12,24].map(|o| key.selects(o).expect("native pointee")),
                    [None, Some(MatchKind::BoundedStart), None, Some(MatchKind::BoundedStart)]);
            }
        }
        Ok(())
    }

    #[test]
    fn array_selectors_apply_sign_extension_at_the_original_anchor() {
        let anchor = 0x7fff_fffcu64;
        let key = Key { base:Base::Array(anchor),offset:0,address_bits:64,
            arithmetic:AddressArithmetic::SignExtended { word:ir_core::ast::Width::B32,outer_offset:0 },
            stride:4,bounds:Some((1,1)) };
        assert_eq!(key.selects(4), Ok(None));
        assert_eq!(key.selects(0xffff_ffff_8000_0000u64.wrapping_sub(anchor) as i64), Ok(Some(MatchKind::BoundedStart)));
        assert!(Key { base:Base::Pointee(anchor,32),..key }.selects(4).is_err());
        assert_eq!(Key { arithmetic:AddressArithmetic::Native,..key }.selects(4), Ok(Some(MatchKind::BoundedStart)));
    }

    #[test]
    fn receiver_projection_budget_is_absorbing_and_cycles_stop() {
        let mut index = crate::tests::delegation_fixture();
        index.functions.truncate(1);
        let row = &mut index.functions[0];
        row.edit_joined().method_slots = (1..=64).map(|i|(i * 4,0)).collect();
        row.edit_joined().calls[0].target = row.entry;
        for i in 0..160u32 {
            row.edit_local().param_fields.push(crate::ParamField { site:(0,i),register:0,offset:i64::from(i),arithmetic:crate::AddressArithmetic::Native,
                width:8,write:true,source:None,type_hint:None,guarded:false,guards:Vec::new() });
            row.edit_local().field_deps.push(crate::FieldDep { write:FieldRef::Parameter(i),read:None,effect:Mutation::Zero,amount:0 });
        }
        let graph = Graph::build(&index,&[0]);
        assert!(graph.work_truncated && graph.depth_truncated);
        assert!(graph.links.len() <= ROW_WORK);
        assert!(!graph.links.iter().any(|link| link.1 == 159));
    }
}

// Selector pairs alone lose the distinction between local and linkable
// names. Bind the typed source inventory without copying export summaries.
struct ExportNames<'a>(&'a [crate::Export]);

impl Serialize for ExportNames<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.0.iter().map(|e| (&e.name, e.ordinal, e.entry, &e.forward)))
    }
}

impl Graph {
    pub(crate) fn certificate(&self, selectors: &Selectors, index: &Index, stats: &crate::query::StatsSummary, slots: &[(u64,u16,Pc)]) -> String {
        let exports = index.exports.as_ref().map(|t| (t.image, t.summaries_included, ExportNames(&t.symbols)));
        let source = (&index.header, &index.annotations, &index.function_aliases, exports);
        let digest = if index.objects.is_sorted() {
            crate::session::sha256::serialized((selectors,&index.objects,source,self,stats,slots))
        } else {
            let mut sorted: Vec<_> = index.objects.iter().collect();
            sorted.sort_unstable();
            crate::session::sha256::serialized((selectors,sorted,source,self,stats,slots))
        };
        digest.iter().map(|b| format!("{b:02x}")).collect()
    }

    pub(crate) fn build(index: &Index, ordinals: &[usize]) -> Self {
        Self::build_with_jobs(index, ordinals, crate::archive_jobs())
    }

    pub(crate) fn build_with_jobs(index: &Index, ordinals: &[usize], jobs: usize) -> Self {
        let row = |slot:usize| &index.functions[ordinals[slot]];
        let abi = super::register_model(&index.header).map(|(_,abi)| abi);
        let mut graph = Self { numeric:crate::numeric::Directory::build(index,ordinals,abi), ..Self::default() };
        let bits = abi.map_or(64, |a| a.pointer_width.bits());
        let mut incoming = BTreeMap::<usize,Vec<Site>>::new();
        let mut work = MAX_LINKS * 4;
        // Empty adjacency is a claim too. Commit every row, not just
        // rows for which a dependency happened to be recovered.
        graph.proofs = crate::ordered_map(ordinals.len(), jobs, |i| crate::session::sha256::serialized(row(i)));
        for owner in 0..ordinals.len() {
            let f = row(owner);
            graph.work_truncated |= f.local().field_deps_truncated || f.local().param_fields_truncated || f.joined().method_slots_truncated || f.local().call_args_truncated;
            graph.payload_incomplete |= f.local().field_payload_incomplete;
            graph.catalog_incomplete |= f.failure().is_some() || f.machine().local_unresolved || f.local().unmodeled
                || f.machine().effects.unknown_call || f.machine().effects.unresolved_indirect
                || f.machine().effects.unknown_read || f.machine().effects.unknown_write || !f.local().unlisted.is_empty()
                || f.joined().calls.iter().any(|e| e.kind.independent_target() || e.kind == crate::EdgeKind::DirectExternal)
                || f.joined().indirect_sites.iter().flatten().any(|s| s.kind == crate::SiteKind::ComputedCall
                    || s.completeness != crate::Completeness::Exhaustive);
            let mut add_caller = |target| {
                if let Ok(slot) = ordinals.binary_search_by_key(&target, |&j| index.functions[j].entry) {
                    graph.incoming.push((slot,owner));
                }
            };
            if index.header.semantic_contract.admission.split_views_sha256.is_some() {
                // Failed rows can retain a direct edge without canonical facts.
                f.global_callees().for_each(add_caller);
            } else {
                for &(_, target, _) in &f.call_facts().direct { add_caller(target); }
            }
            for (i,c) in f.joined().calls.iter().enumerate().filter(|(_,c)| c.kind.is_direct()) {
                if work == 0 { graph.work_truncated = true; break; }
                work -= 1;
                if let Ok(slot) = ordinals.binary_search_by_key(&c.target, |&j| index.functions[j].entry) {
                    incoming.entry(slot).or_default().push((owner,i));
                } else { graph.catalog_incomplete = true; }
            }
        }
        for slot in 0..ordinals.len() {
            let f = row(slot);
            if f.local().field_deps.is_empty() { continue; }
            let mut budget = ROW_WORK.min(work);
            let initial = budget;
            if budget == 0 || graph.links.len() >= MAX_LINKS { graph.work_truncated = true; break; }
            let mut tables = BTreeSet::new();
            let slots = abi.and_then(|a| a.args.first()).into_iter()
                .flat_map(|r| f.joined().method_slots.iter().map(move |&(table,_)| (r.0,table)));
            let stamps = f.joined().receiver_stamps.iter().filter(|s| !s.returned && s.offset == 0).map(|s| (s.register,s.table));
            for table in slots.chain(stamps) {
                if budget == 0 { graph.work_truncated = true; break; }
                budget -= 1;
                tables.insert(table);
            }
            'deps: for (n,d) in f.local().field_deps.iter().enumerate() {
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
                            Ok(None | Some((_,_,Route::Excluded))) => continue,
                            Err(()) => { graph.work_truncated = true; continue; }
                            Ok(Some((_,_,Route::Unknown))) => graph.routing_incomplete = true,
                            Ok(Some((_,_,Route::Forwarded))) => {
                                if incoming.contains_key(&owner) { queue.push_back((owner,next)); }
                                else { graph.routing_incomplete = true; }
                            }
                            Ok(Some((read,write,Route::Matched))) => {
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
        graph.incoming.sort_unstable();
        graph.incoming.dedup();
        graph.links.sort_unstable();
        graph.links.dedup();
        graph
    }

    pub(crate) fn callers(&self, slot: usize) -> std::ops::Range<usize> {
        let start = self.incoming.partition_point(|s| s.0 < slot);
        start..start + self.incoming[start..].partition_point(|s| s.0 == slot)
    }

    pub(crate) fn caller_slot(&self, edge: usize) -> usize { self.incoming[edge].1 }

    pub(crate) fn validate(&self, count: usize) -> Result<(), String> {
        if self.links.len() > MAX_LINKS || !self.links.is_sorted_by(|a,b| a < b)
            || self.proofs.len() != count
            || !self.incoming.is_sorted_by(|a,b| a < b) || self.incoming.iter().any(|&(a,b)| a >= count || b >= count)
            || self.links.iter().any(|l| l.0 >= count || l.1 >= crate::MAX_FIELD_DEPS
                || l.2.into_iter().chain([l.3]).any(|k| !(1..=64).contains(&k.address_bits)
                    || k.bounds.is_some_and(|(lo,hi)| k.stride == 0 || lo > hi))
                || l.4.len() > MAX_CHAIN || l.4.iter().any(|&(slot,_)| slot >= count)) {
            return Err("invalid field dependency directory".into());
        }
        Ok(())
    }

    pub(crate) fn check(&self, slot: usize, row: &PublishedSummary) -> Result<(), String> {
        if self.proofs.get(slot) != Some(&crate::session::sha256::serialized(row)) {
            return Err("query directory disagrees with body".into());
        }
        Ok(())
    }

    fn adjacency(&self, forward: bool) -> &BTreeMap<Key, Vec<usize>> {
        let adjacency = self.adjacency.get_or_init(|| {
            let mut a = Adjacency::default();
            for (i,l) in self.links.iter().enumerate() {
                if let Some(k) = l.2 { a.readers.entry(k).or_default().push(i); }
                a.writers.entry(l.3).or_default().push(i);
            }
            a
        });
        if forward { &adjacency.readers } else { &adjacency.writers }
    }

    pub(crate) fn roots(&self, index: &Index, selectors: &Selectors, value: &str, options: QueryOptions<'_>) -> Result<Plan,String> {
        self.roots_with_inputs(index, selectors, value, options, |entry| {
            index.functions.iter().find(|f| f.entry == entry).map(|f| f.local().inputs.as_slice())
        })
    }

    pub(crate) fn roots_with_inputs<'a>(
        &self,
        index: &Index,
        selectors: &Selectors,
        value: &str,
        options: QueryOptions<'_>,
        mut inputs_for: impl FnMut(Pc) -> Option<&'a [u16]>,
    ) -> Result<Plan, String> {
        let mut names = index.query_names(None,None);
        names.sidecar = options.overlay;
        let offset = options.witnesses.offset.map(i64::try_from).transpose().map_err(|_| "offset exceeds i64")?;
        let (target, register) = super::parse_register_subject(index, value)?;
        let global = if register.is_some() || target.starts_with("fn:") { None } else {
            index.resolve_global_point(&names,target.strip_prefix("global:").unwrap_or(target))?
        };
        let function = if global.is_none() {
            let fn_text = target.strip_prefix("fn:").unwrap_or(target);
            Some(if target.starts_with("fn:") || register.is_some() {
                selectors.select_exact_first(index, options.overlay, fn_text)?
            } else {
                selectors.select(index, fn_text)?
            })
        } else { None };
        let register = register.map(|sel| {
            let entry = function.expect("register selector selects a function");
            super::resolve_register_selector(index, &names, entry, sel, inputs_for(entry))
        }).transpose()?;
        let forward = options.dep_direction == Some("forward");
        let map = self.adjacency(forward);
        let pointer_bits = super::register_model(&index.header).map(|(_,abi)| abi.pointer_width.bits());
        let offset = offset.map(|off| displacement(off,pointer_bits.unwrap_or(64)));
        let mut plan = Plan { candidates: Vec::new(), steps: Vec::new(), work_truncated:self.work_truncated,
            depth_truncated:self.depth_truncated, payload_incomplete:self.payload_incomplete,
            catalog_incomplete:self.catalog_incomplete, routing_incomplete:self.routing_incomplete, pointer_bits };
        for (&k, links) in map {
            let mut kind = MatchKind::Structural;
            let matches = match (global,k.base) {
                (Some(s),Base::Global(at)) => if let Some(off) = offset { add(s.start(),off,pointer_bits.unwrap_or(64)) == at }
                    else { s.start() == at || s.bytes(&index.header.semantic_contract.memory_regions).contains(&u128::from(at)) },
                (Some(s), Base::Pointee(a,_) | Base::Array(a) | Base::Vtable(a)) if a == s.start() => {
                    if !k.mapped(&index.header.semantic_contract.memory_regions) {
                        plan.catalog_incomplete = true;
                        continue;
                    }
                    if let Some(o) = offset {
                        kind = match k.selects(o) {
                            Ok(Some(MatchKind::ByteOverlap) | None) => continue,
                            Ok(Some(kind)) => kind,
                            Err(_) => { plan.catalog_incomplete = true; continue; }
                        };
                    }
                    true
                }
                (None,Base::Parameter(pc,r)) => Some(pc) == function && register.is_none_or(|arg| arg == r) && offset.is_none_or(|o| o == k.offset),
                _ => false,
            };
            if !matches { continue; }
            if options.hops == Some(0) {
                plan.depth_truncated = true;
                break;
            }
            // Directory scanning is bounded by MAX_LINKS, independently of
            // the output budget. Decode only roots needing a logical offset.
            let rebind = offset.is_some() && k.stride != 0;
            plan.candidates.extend(links.iter().map(|&i| (i, rebind.then_some(self.links[i].0), kind)));
        }
        Ok(plan)
    }

    pub(crate) fn expand<'a>(&self, index: &Index, mut plan: Plan, options: QueryOptions<'_>,
        row: impl Fn(usize) -> &'a PublishedSummary) -> Result<Plan, String> {
        let forward = options.dep_direction == Some("forward");
        let map = self.adjacency(forward);
        let selected = |link: &Link| if forward { link.2.expect("read adjacency") } else { link.3 };
        // The frozen directory has the physical formula only. The same key
        // can witness multiple logical fields, so classify individual roots
        // from their certified bodies before choosing shortest paths.
        let mut candidates = std::mem::take(&mut plan.candidates);
        if let Some(off) = options.witnesses.offset {
            for (id, slot, kind) in &mut candidates {
                let Some(slot) = *slot else { continue };
                let link = &self.links[*id];
                let f = row(slot);
                let d = f.local().field_deps.get(link.1).ok_or("invalid field dependency ordinal")?;
                let Some(FieldRef::Global(i)) = (if forward { d.read } else { Some(d.write) }) else {
                    return Err("invalid strided field dependency".into());
                };
                let a = &f.local().accesses[i as usize];
                if a.field_offset.is_some() {
                    *kind = FieldCoordinate::new(a)?.classify(off as i64)?.ok_or("inconsistent field coordinate")?;
                }
            }
        }

        let max_depth = options.hops.unwrap_or(1);
        // Possible roots never take a shortest path or traversal budget
        // from an exact root. The output vector doubles as the BFS queue.
        for possible in [false, true] {
            let mut cursor = plan.steps.len();
            for &(id, _, kind) in &candidates {
                if (kind == MatchKind::PossibleUnbounded) != possible { continue; }
                if plan.steps.len() == MAX_WITNESSES { plan.work_truncated = true; return Ok(plan); }
                plan.steps.push((self.links[id].clone(), None, 1, kind));
            }
            let mut seen: BTreeSet<_> = plan.steps[cursor..].iter().map(|s| selected(&s.0)).collect();
            while cursor < plan.steps.len() {
                let parent = cursor;
                cursor += 1;
                let (link, _, depth, kind) = &plan.steps[parent];
                let Some(next) = (if forward { Some(link.3) } else { link.2 }) else { continue };
                if !seen.insert(next) { continue; }
                if !next.mapped(&index.header.semantic_contract.memory_regions) {
                    plan.catalog_incomplete = true;
                    continue;
                }
                if *depth >= max_depth { plan.depth_truncated = true; continue; }
                let (depth, kind) = (depth + 1, *kind);
                for &i in map.get(&next).into_iter().flatten() {
                    if plan.steps.len() == MAX_WITNESSES { plan.work_truncated = true; return Ok(plan); }
                    plan.steps.push((self.links[i].clone(), Some(parent), depth, kind));
                }
            }
        }
        Ok(plan)
    }
}

pub(crate) struct Plan {
    candidates: Vec<(usize, Option<usize>, MatchKind)>,
    steps: Vec<(Link, Option<usize>, usize, MatchKind)>, work_truncated: bool, depth_truncated: bool,
    payload_incomplete: bool, catalog_incomplete: bool, routing_incomplete:bool, pointer_bits: Option<u16>,
}

#[derive(Serialize)]
struct Effect {
    read: Option<Key>, write: Key, read_site: Option<((u32,u32),u16,Option<Pc>)>, write_site: ((u32,u32),u16,Option<Pc>),
    provenance: &'static str, effect: Mutation, amount: u64, may_wrap: bool,
}

fn effect(f: &PublishedSummary, d: crate::FieldDep, read: Option<Key>, write: Key, delegated: bool) -> Effect {
    let site = |r: FieldRef| { let (at,_,width,pc) = r.geometry(f.local()).expect("validated dependency"); (at,width,pc) };
    let table = |k: Key| matches!(k.base, Base::Vtable(_));
    Effect { read, write, read_site: d.read.map(site), write_site: site(d.write),
        provenance: if delegated { "via-dispatcher" } else if table(write) || read.is_some_and(table) { "vtable-receiver" } else { "direct" },
        effect: d.effect, amount: d.amount, may_wrap: d.effect.may_wrap() }
}

impl PublishedSummary {
    /// Row-local --field-deps effects, with resolved fields rather than opaque ordinals.
    pub fn field_effects(&self, header: &crate::Header) -> impl Iterator<Item = impl Serialize> {
        let bits = super::register_model(header).map_or(64, |(_, abi)| abi.pointer_width.bits());
        let resolve = move |r| key(self, r, None, bits);
        self.local().field_deps.iter().map(move |&d| effect(self, d, d.read.map(resolve), resolve(d.write), false))
    }
}

#[derive(Serialize)]
struct Hop<'a> {
    id: usize, parent: Option<usize>, hop: usize, function: Pc, name: &'a str,
    #[serde(flatten)]
    dependency: Effect,
    matches_effect: bool,
    match_kind: MatchKind,
    call: Option<(Pc, Pc)>,
    call_path: Vec<(Pc,Pc)>,
}

impl Plan {
    pub(crate) fn root_slots(&self) -> impl Iterator<Item=usize> + '_ {
        self.candidates.iter().filter_map(|&(_, slot, _)| slot)
    }

    pub(crate) fn slots(&self) -> impl Iterator<Item=usize> + '_ {
        self.steps.iter().flat_map(|(link,..)| std::iter::once(link.0).chain(link.4.iter().map(|s| s.0)))
    }

    pub(crate) fn render<'a>(&self, row: impl Fn(usize) -> &'a PublishedSummary, selector: &str,
        options: QueryOptions<'_>, out: &mut impl Write) -> Result<(),String> {
        let filter = options.dep_effect.unwrap_or("any");
        let direction = options.dep_direction.unwrap_or("backward");
        let mut keep = vec![false; self.steps.len()];
        let matches = |effect| matches!((filter,effect), ("any",_) | ("decrease",Mutation::AffineDec)
            | ("increase",Mutation::AffineInc) | ("zero",Mutation::Zero));
        for (i,&(Link(slot,n,..),parent,..)) in self.steps.iter().enumerate().rev() {
            let link = &self.steps[i].0;
            if n >= row(slot).local().field_deps.len() || !link.4.is_empty() && self.pointer_bits.and_then(|bits|
                bind(&row,slot,n,&link.4,bits).ok().flatten()) != Some((link.2,link.3,Route::Matched)) {
                return Err("invalid field dependency call projection".into());
            }
            keep[i] |= matches(row(slot).local().field_deps[n].effect);
            if keep[i] && let Some(p) = parent { keep[p] = true; }
        }
        let mut hops = Vec::new();
        let mut possible_unbounded = Vec::new();
        for (id,&(Link(slot,n,read,write,ref path),parent,hop,match_kind)) in self.steps.iter().enumerate() {
            if !keep[id] { continue; }
            let f = row(slot);
            let d = f.local().field_deps[n];
            let call_path: Vec<_> = path.iter().rev().map(|&(owner,i)| (row(owner).entry,row(owner).joined().calls[i].source)).collect();
            let section = if match_kind == MatchKind::PossibleUnbounded { &mut possible_unbounded } else { &mut hops };
            section.push(Hop { id, parent, hop, match_kind, function: f.entry, name: &f.name, dependency: effect(f, d, read, write, !path.is_empty()),
                call: call_path.first().copied(), call_path, matches_effect: matches(d.effect) });
        }
        const SCOPE: &str = "Observed payload flow, not execution or alias proof. Affine direction is relative to the source before modular wrap. Vtable membership is conditional.";
        let (work_truncated, depth_truncated) = (self.work_truncated, self.depth_truncated);
        let (payload_incomplete,catalog_incomplete) = (self.payload_incomplete,self.catalog_incomplete);
        let routing_incomplete = self.routing_incomplete;
        let truncated = work_truncated || depth_truncated || payload_incomplete || catalog_incomplete || routing_incomplete;
        if options.json {
            #[derive(Serialize)]
            struct Report<'a> { query: &'static str, selector: &'a str, direction: &'a str, effect: &'a str, scope: &'static str,
                truncated: bool, work_truncated:bool, depth_truncated:bool, payload_incomplete:bool, catalog_incomplete:bool,
                routing_incomplete:bool, hops: Vec<Hop<'a>>, possible_unbounded: Vec<Hop<'a>> }
            crate::display::write_address_json(out,&Report { query:"field-deps",selector,direction,effect:filter,scope:SCOPE,
                truncated,work_truncated,depth_truncated,payload_incomplete,catalog_incomplete,routing_incomplete,hops,possible_unbounded })
                .map_err(|e| e.to_string())?;
            writeln!(out).map_err(|e| e.to_string())
        } else {
            writeln!(out,"Field dependencies {selector} {direction} effect={filter} truncated={truncated} work_truncated={work_truncated} depth_truncated={depth_truncated} payload_incomplete={payload_incomplete} catalog_incomplete={catalog_incomplete} routing_incomplete={routing_incomplete}\n{SCOPE}").map_err(|e|e.to_string())?;
            let exact = hops.len();
            for (i, h) in hops.into_iter().chain(possible_unbounded).enumerate() {
                if i == exact {
                    writeln!(out, "Possible unbounded modular matches (may require wraparound; not exact field matches):")
                        .map_err(|e| e.to_string())?;
                }
                let d = h.dependency;
                let parent = h.parent.map_or_else(|| "none".into(), |p| p.to_string());
                let read = match (d.read, d.read_site) {
                    (Some(k), Some(s)) => format!("{} @{}", fmt_key(k), fmt_site(s)),
                    (Some(k), None) => fmt_key(k),
                    (None, _) => "none".into(),
                };
                let write = format!("{} @{}", fmt_key(d.write), fmt_site(d.write_site));
                let call = if h.call_path.is_empty() {
                    "none".into()
                } else {
                    h.call_path.iter().map(|(owner, site)| format!("{owner}@{site}")).collect::<Vec<_>>().join(" -> ")
                };
                writeln!(out,"  hop={} id={} parent={} {} {} {} {:?} amount={} may_wrap={} {} -> {} call={} match_kind={}",
                    h.hop,h.id,parent,h.function,h.name,d.provenance,d.effect,d.amount,d.may_wrap,read,write,call,h.match_kind.label()).map_err(|e|e.to_string())?;
            }
            Ok(())
        }
    }
}

fn fmt_signed_hex(n: i64) -> String {
    if n < 0 { format!("-{:#x}", n.unsigned_abs()) } else { format!("+{:#x}", n) }
}

fn fmt_key(k: Key) -> String {
    let mut out = match k.base {
        Base::Global(addr) => format!("global:{addr:#x}"),
        Base::Pointee(addr, bits) => format!("pointee:{addr:#x}({bits}b)"),
        Base::Array(addr) => format!("array:{addr:#x}"),
        Base::Parameter(pc, reg) => format!("param:{pc}:r{reg}"),
        Base::Vtable(table) => format!("vtable:{table:#x}"),
    };
    if k.offset != 0 { out.push_str(&fmt_signed_hex(k.offset)); }
    let mut extras = Vec::new();
    if k.stride != 0 { extras.push(format!("stride={}", k.stride)); }
    if let Some((lo, hi)) = k.bounds { extras.push(format!("bounds={lo}..{hi}")); }
    if let AddressArithmetic::SignExtended { word, outer_offset } = k.arithmetic {
        if outer_offset != 0 {
            extras.push(format!("sext({}b,{})", word.bits(), fmt_signed_hex(outer_offset)));
        } else {
            extras.push(format!("sext({}b)", word.bits()));
        }
    }
    if !extras.is_empty() {
        out.push('[');
        out.push_str(&extras.join(","));
        out.push(']');
    }
    out
}

fn fmt_site(((block, inst), width, pc): ((u32, u32), u16, Option<Pc>)) -> String {
    match pc {
        Some(pc) => format!("bb{block}.{inst}({width}b@{pc})"),
        None => format!("bb{block}.{inst}({width}b)"),
    }
}
