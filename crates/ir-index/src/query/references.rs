use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}, ops::Range};

use ir_analysis::Pc;
use serde::Serialize;

use super::{FnName, Index, Names};
use crate::{CallArgValue, CallSiteArg, DataRef, EdgeKind, FunctionSummary};
use crate::display::Offset;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
enum Kind { Read, Write, Operand, CallArgument, CallArgumentValue, ImportTarget, CallTarget, StaticCallCandidate, HumanCallHint, ObservedCall, IndirectCallTarget }

impl Kind {
    fn text(self) -> &'static str {
        match self {
            Self::Read => "read", Self::Write => "write", Self::Operand => "address operand",
            Self::CallArgument => "call argument (address evidence)",
            Self::CallArgumentValue => "call argument value (unproven numeric match)",
            Self::ImportTarget => "import target", Self::CallTarget => "call target",
            Self::IndirectCallTarget => "indirect call target candidate",
            Self::StaticCallCandidate => "static call candidate", Self::HumanCallHint => "human call hint",
            Self::ObservedCall => "observed call",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
struct Reference {
    addr: u64,
    source: Option<Pc>,
    kind: Kind,
    #[serde(skip_serializing_if = "Option::is_none")]
    stride: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    bounds: Option<(u64, u64)>,
}

impl std::fmt::Display for Reference {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(stride) = self.stride {
            write!(out, "possible strided {} (origin={:#x}, stride={stride}, index=", self.kind.text(), self.addr)?;
            match self.bounds {
                Some((lo, hi)) => write!(out, "{lo}..={hi}")?,
                None => out.write_str("unbounded")?,
            }
            out.write_str(")")?;
        } else {
            out.write_str(self.kind.text())?;
        }
        write!(out, " at {}", location(self.source))
    }
}

fn accesses(row: &FunctionSummary, point: Option<u64>) -> impl Iterator<Item = Reference> + '_ {
    row.accesses.iter().filter_map(move |access| {
        if access.cell { return None; }
        let form = crate::globals::Form::validate(access).ok()?;
        let addr = form.coordinate(access, access.offset);
        let bytes = u64::from(access.width).div_ceil(8);
        if let Some(point) = point {
            let hit = if access.stride != 0 {
                form.strided_hits(access, point)
            } else {
                point.checked_sub(addr).is_some_and(|delta| delta < bytes)
            };
            if !hit { return None; }
        }
        Some(Reference { addr, source: access.source, kind: if access.write { Kind::Write } else { Kind::Read },
            stride: (access.stride != 0).then_some(access.stride), bounds: access.bounds })
    })
}

fn operands(row: &FunctionSummary) -> impl Iterator<Item = Reference> + '_ {
    row.data_refs.iter().map(|reference| Reference { addr: reference.addr, source: reference.source, kind: Kind::Operand, stride: None, bounds: None })
}

fn arguments(row: &FunctionSummary, addr: u64) -> impl Iterator<Item = Reference> + '_ {
    row.calls.iter().flat_map(move |edge| edge.args.iter().filter_map(move |arg| {
        let CallArgValue::Const { v } = arg.value else { return None };
        if v != addr { return None; }
        let source = Some(edge.source);
        let corroborated = row.data_refs.binary_search(&DataRef { addr, source }).is_ok()
            || row.accesses.iter().any(|a| a.source == source && a.direct_addr() == Some(addr));
        let kind = if corroborated { Kind::CallArgument } else { Kind::CallArgumentValue };
        Some(Reference { addr, source, kind, stride: None, bounds: None })
    }))
}

fn import_targets<'a>(row: &'a FunctionSummary, imports: &'a BTreeSet<u64>) -> impl Iterator<Item = Reference> + 'a {
    row.calls.iter().filter(|edge| (edge.kind.is_call() || edge.kind.indirect_confidence().is_some()) && imports.contains(&edge.target.1))
        .map(|edge| Reference { addr: edge.target.1, source: Some(edge.source), kind: Kind::ImportTarget, stride: None, bounds: None })
}

fn write_json(out: &mut impl Write, value: &impl Serialize) -> io::Result<()> {
    serde_json::to_writer(&mut *out, value).map_err(io::Error::other)?;
    writeln!(out)
}

impl Index {
    fn import_addresses(&self, range: &Range<u128>) -> BTreeSet<u64> {
        self.objects.iter().filter(|o| o.import_entry().is_some() && range.contains(&u128::from(o.base)))
            .map(|o| o.base).collect()
    }

    pub(super) fn xrefs(&self, names: &Names<'_>, value: &str, json: bool, out: &mut impl Write) -> io::Result<()> {
        let functions = names.indexed_functions();
        let (addr, target) = match self.resolve_global_point(names, value).map_err(io::Error::other)? {
            Some(selector) => (selector.start(), None),
            None => {
                let target = self.select_function(names, value, functions).map_err(io::Error::other)?;
                (target.1, Some(target))
            }
        };
        let point = u128::from(addr);
        let imports = self.import_addresses(&(point..point + 1));
        let known_address = self.objects.iter().any(|o| addr == o.base || addr.checked_sub(o.base).is_some_and(|off| off < o.size))
            || functions.keys().any(|pc| pc.1 == addr)
            || functions.values().any(|f| f.data_refs.binary_search_by_key(&addr, |r| r.addr).is_ok()
                || accesses(f, Some(addr)).next().is_some());
        let truncated_functions = functions.values().filter(|f| f.data_refs_truncated).count();
        let call_args_truncated_functions = functions.values().filter(|f| f.call_args_truncated).count();
        let rows = functions.values().flat_map(|&f| {
            let arguments = known_address.then(|| arguments(f, addr)).into_iter().flatten();
            let targets = f.calls.iter().filter_map(|edge| {
                if edge.target.1 != addr || target.is_some_and(|pc| pc != edge.target) { return None; }
                let indirect = edge.kind.indirect_confidence().is_some();
                if !edge.kind.is_call() && !indirect { return None; }
                let kind = if edge.kind == EdgeKind::StaticCall { Kind::StaticCallCandidate }
                    else if edge.kind == EdgeKind::HumanCall { Kind::HumanCallHint }
                    else if indirect { Kind::IndirectCallTarget }
                    else if !edge.kind.is_direct() { Kind::ObservedCall }
                    else if imports.contains(&addr) { Kind::ImportTarget }
                    else { Kind::CallTarget };
                Some(Reference { addr, source: Some(edge.source), kind, stride: None, bounds: None })
            });
            let unsourced = super::unsourced_calls(f).flat_map(|site| site.targets.iter())
                .filter(|&&pc| pc.1 == addr && target.is_none_or(|selected| selected == pc))
                .map(|_| Reference { addr, source: None, kind: Kind::IndirectCallTarget, stride: None, bounds: None });
            let exact = operands(f).filter(|r| r.addr == addr).chain(arguments).chain(targets).chain(unsourced);
            let refs: BTreeSet<_> = accesses(f, Some(addr)).chain(exact).collect();
            refs.into_iter().map(move |reference| (f, reference))
        });
        #[derive(Serialize)]
        struct Row<'a> { function: Pc, function_name: &'a str, #[serde(flatten)] reference: Reference }
        if json {
            let references: Vec<_> = rows.map(|(f, reference)| Row { function: f.entry, function_name: &f.name, reference }).collect();
            return write_json(out, &serde_json::json!({"address": addr, "references": references,
                "truncated_functions": truncated_functions, "call_args_truncated_functions": call_args_truncated_functions}));
        }
        writeln!(out, "Cross-references to {value:?} ({addr:#x}):")?;
        for (f, reference) in rows {
            writeln!(out, "  {} {reference}", FnName(names, Some(f), f.entry))?;
        }
        if truncated_functions != 0 { writeln!(out, "  Incomplete: {truncated_functions} functions omitted additional address operands.")?; }
        if call_args_truncated_functions != 0 {
            writeln!(out, "  Incomplete: {call_args_truncated_functions} functions omitted call arguments.")?;
        }
        Ok(())
    }

    pub(super) fn refs_from(&self, names: &Names<'_>, value: &str, json: bool, out: &mut impl Write) -> io::Result<()> {
        let functions = names.indexed_functions();
        let pc = self.select_function(names, value, functions).map_err(io::Error::other)?;
        let f = functions.get(&pc).ok_or_else(|| io::Error::other(format!("no indexed body for {pc}")))?;
        let mut refs = BTreeMap::<u64, BTreeSet<Reference>>::new();
        for reference in accesses(f, None).chain(operands(f)) {
            refs.entry(reference.addr).or_default().insert(reference);
        }
        #[derive(Serialize)]
        struct Row { address: u64, label: String, references: BTreeSet<Reference> }
        let label = |addr| names.object_labels().address(addr).to_string();
        if json {
            let references: Vec<_> = refs.into_iter().map(|(address, references)| Row { address, label: label(address), references }).collect();
            return write_json(out, &serde_json::json!({"function": pc, "function_name": f.name,
                "data_refs_truncated": f.data_refs_truncated, "references": references}));
        }
        writeln!(out, "Data references from {}:", FnName(names, Some(f), pc))?;
        for (addr, references) in refs {
            writeln!(out, "  {}", label(addr))?;
            for reference in references {
                writeln!(out, "    {reference}")?;
            }
        }
        if f.data_refs_truncated { writeln!(out, "  additional address operands omitted")?; }
        Ok(())
    }

    pub(super) fn call_sites(&self, names: &Names<'_>, value: &str, json: bool, out: &mut impl Write) -> io::Result<()> {
        let functions = names.indexed_functions();
        let target = self.select_function(names, value, functions).map_err(io::Error::other)?;
        #[derive(Serialize)]
        struct Row<'a> {
            caller: Pc, caller_name: &'a str, call_pc: Pc, kind: EdgeKind, args: &'a [CallSiteArg],
            #[serde(skip_serializing_if = "crate::is_false")]
            call_args_truncated: bool,
        }
        let rows = functions.values().flat_map(|&f| {
            let mut selected: Vec<_> = f.calls.iter().filter(|edge| edge.target == target && edge.kind.is_direct()).collect();
            selected.sort_unstable_by_key(|edge| (edge.source, edge.kind));
            selected.into_iter().map(move |edge| Row { caller: f.entry, caller_name: &f.name, call_pc: edge.source,
                kind: edge.kind, args: &edge.args, call_args_truncated: f.call_args_truncated })
        });
        if json {
            let call_sites: Vec<_> = rows.collect();
            let call_args_truncated = call_sites.iter().any(|r| r.call_args_truncated);
            return write_json(out, &serde_json::json!({"target": target, "call_sites": call_sites, "call_args_truncated": call_args_truncated}));
        }
        writeln!(out, "Known direct call sites of {}:", FnName(names, functions.get(&target).copied(), target))?;
        for row in rows {
            write!(out, "  {} at {} [{}]", FnName(names, functions.get(&row.caller).copied(), row.caller), row.call_pc, row.kind)?;
            for arg in row.args {
                write!(out, " {}=", names.register(arg.register))?;
                match arg.value {
                    CallArgValue::Const { v } => write!(out, "{}", names.object_labels().address(v))?,
                    CallArgValue::Frame { off } => write!(out, "entry_sp{}", Offset(i128::from(off)))?,
                    CallArgValue::GlobalWord { base, off } => write!(out, "*[{}]{}", names.object_labels().address(base), Offset(i128::from(off)))?,
                    CallArgValue::Param { reg, off } => write!(out, "entry_{}{}", names.register(reg), Offset(i128::from(off)))?,
                }
            }
            if row.call_args_truncated { write!(out, " [call arguments truncated in caller]")?; }
            writeln!(out)?;
        }
        Ok(())
    }

    pub(super) fn render_address_witnesses(&self, names: &Names<'_>, range: Range<u128>, limit: usize, out: &mut impl Write) -> io::Result<()> {
        let imports = self.import_addresses(&range);
        let mut count = 0;
        for &f in names.indexed_functions().values() {
            for reference in operands(f).chain(import_targets(f, &imports)).filter(|r| range.contains(&u128::from(r.addr))) {
                if count == 0 { writeln!(out, "  Address references (not reads or writes):")?; }
                if count < limit {
                    writeln!(out, "    {} {} at {}", FnName(names, Some(f), f.entry), reference.kind.text(), location(reference.source))?;
                }
                count += 1;
            }
        }
        if count > limit { writeln!(out, "    {} more address references omitted", count - limit)?; }
        Ok(())
    }
}

fn location(source: Option<Pc>) -> impl std::fmt::Display {
    std::fmt::from_fn(move |out| match source { Some(pc) => write!(out, "{pc}"), None => out.write_str("unknown PC") })
}
