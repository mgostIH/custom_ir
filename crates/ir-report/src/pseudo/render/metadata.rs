//! Freeze image-, analysis- and overlay-only decorations, not rendered sites.
use super::*;
use crate::pseudo::{
    calls,
    facts::{Def, entry_read, resolve_alias, value},
    plan::{MemoryAddress, expr},
    predicate::Guard,
};

#[derive(Debug)]
pub(in crate::pseudo) struct Metadata {
    pub entry: Address,
    pub abi: Box<str>,
    pub sp: RegId,
    pub pointer_width: Width,
    pub regs: BTreeMap<RegId, &'static str>,
    pub uniform_regs: BTreeMap<RegId, Width>,
    pub fp_policies: Vec<(FpPolicy, &'static str)>,
    pub signature: Vec<(RegId, Option<Width>)>,
    pub open: bool,
    pub entry_stack: bool,
    pub entry_aliases: HashMap<RegId, Box<str>>,
    pub param_notes: HashMap<Site, Box<str>>,
    pub local_anchor: Option<i64>,
    pub resolved_locals: HashMap<i64, Box<str>>,
    pub strides: HashMap<Site, ir_analysis::StridedAccess>,
    pub stride_ids: HashMap<ValueId, ExprId>,
    pub addresses: HashMap<u64, String>,
    pub enums: HashMap<(u64, u16), (String, String)>,
    pub return_enums: HashMap<(u64, u16), (String, String)>,
    pub calls: HashMap<BlockId, calls::CallDecoration>,
    pub receipts: HashMap<BlockId, String>,
    pub fp_predicates: HashMap<BlockId, [&'static str; 2]>,
    pub control: HashMap<BlockId, (&'static str, bool, bool)>,
    pub dominated_controls: Option<(usize, &'static str)>,
    pub notes: String,
    pub(super) sites: BTreeMap<Address, SiteNote>,
    pub entry_trace: bool,
    pub trace_inputs: HashMap<Site, Vec<Site>>,
}

#[derive(Debug, Default)]
pub(super) struct SiteNote {
    pub overlay: String,
    pub runtime: String,
}

impl Metadata {
    pub(in crate::pseudo) fn capture(
        plan: &PseudoPlan<'_>,
        ids: &HashMap<ValueId, ExprId>,
    ) -> io::Result<Self> {
        let compact = !plan.opts.strict && !plan.opts.verbose;
        let interns = calls::CallInterns::build(plan);
        let mut notes = Vec::new();
        plan.header_notes(&mut notes, plan.elided_flags)?;
        if !plan.opts.strict {
            plan.call_legend_in(&mut notes, &interns)?;
        }
        let mut regs = BTreeMap::new();
        let mut register = |reg| {
            if let Some(name) = plan
                .input
                .supplements
                .reg_names
                .and_then(|lookup| lookup(reg))
            {
                regs.insert(reg, name);
            }
        };
        register(plan.input.abi.stack_pointer);
        for reg in plan
            .input
            .abi
            .all_arg_registers()
            .chain(plan.entry_params.keys().copied())
        {
            register(reg);
        }
        let mut addresses = HashMap::new();
        let mut enums = HashMap::new();
        let mut return_enums = HashMap::new();
        let mut literal = |bits: &Bits| -> io::Result<()> {
            if plan.opts.strict || bits.width().bits() > 64 {
                return Ok(());
            }
            let val = bits.low_u64();
            let width = bits.width().bits();
            if let Some(o) = plan.overlay
                && let Some((_, _, Some(name))) = o.return_hint(plan.entry)
                && let Some(text) = o.enum_hint_named(name, val, width)
            {
                return_enums.insert((val, width), (name.to_owned(), text));
            }
            if plan.has_address_label(val)
                || plan.overlay.is_some_and(|o| o.image_preview(val).is_some())
            {
                if let std::collections::hash_map::Entry::Vacant(slot) = addresses.entry(val) {
                    let mut buf = Vec::new();
                    plan.address(&mut buf, val)?;
                    slot.insert(String::from_utf8(buf).map_err(io::Error::other)?);
                }
            } else if let Some(label) = plan.overlay.and_then(|o| o.enum_hint(val, width)) {
                enums.insert((val, width), label);
            }
            Ok(())
        };
        let mut receipts = HashMap::<BlockId, String>::new();
        if let Some(facts) = plan.annotations.proofs
            && !plan.opts.strict
        {
            for receipt in &facts.site_receipts {
                let text = receipts.entry(receipt.call_block).or_default();
                text.push_str(" // ");
                text.push_str(&note_text(&receipt.format_summary()));
            }
        }
        let mut fp_predicates = HashMap::new();
        let mut calls = HashMap::new();
        let mut param_notes = HashMap::new();
        let mut control = HashMap::new();
        let mut trace_inputs = HashMap::new();
        let mut sites = BTreeMap::new();
        let mut entry_trace = false;
        if plan.overlay.is_some() || plan.annotations.trace.is_some() {
            let mut add = |addr| -> io::Result<()> {
                if sites.contains_key(&addr) {
                    return Ok(());
                }
                let mut overlay = Vec::new();
                write_site_notes(&mut overlay, plan.site_notes(addr))?;
                let mut runtime = Vec::new();
                plan.runtime_notes(&mut runtime, addr)?;
                if !overlay.is_empty() || !runtime.is_empty() {
                    sites.insert(
                        addr,
                        SiteNote {
                            overlay: String::from_utf8(overlay).map_err(io::Error::other)?,
                            runtime: String::from_utf8(runtime).map_err(io::Error::other)?,
                        },
                    );
                }
                Ok(())
            };
            let mut at_entry = false;
            if let Some(provenance) = plan.annotations.provenance {
                for src in provenance.values().flat_map(|bundle| bundle.iter()) {
                    at_entry |= src.address == plan.entry;
                    add(src.address)?;
                }
            }
            if !at_entry && plan.annotations.trace.is_some() {
                add(plan.entry)?;
                entry_trace = true;
            }
        }
        for (n, block) in plan.body.blocks.iter().enumerate() {
            let b = BlockId(n as u32);
            if let Some(pred) = plan.fp_comparisons[n] {
                fp_predicates.insert(
                    b,
                    [
                        pred.operator().expect("FP predicate"),
                        pred.negate().operator().expect("FP complement"),
                    ],
                );
            }
            if matches!(block.term, Term::Call { .. })
                || !plan.opts.strict && plan.mechanics.tails[n]
            {
                calls.insert(b, plan.call_decoration(&interns, n, &block.term)?);
                if let Some(args) = plan.call_args.get(n) {
                    for &reg in &args.outputs {
                        register(reg);
                    }
                    for arg in &args.regs {
                        register(arg.reg);
                        if let Some(reg) = arg.entry {
                            register(reg);
                        }
                    }
                }
            }
            if let Some(lanes) = plan.mechanics.returns.get(n).and_then(Option::as_ref) {
                for lane in lanes {
                    if let crate::pseudo::mechanics::ReturnValue::Reg(r, _) = lane {
                        register(*r);
                    }
                }
            }
            if let Some((
                Guard::ControlState {
                    capture,
                    mask,
                    expected,
                    model,
                    ..
                },
                ..,
            )) = plan.guards[n]
            {
                let base = resolve_alias(&plan.aliases, capture);
                let current = plan
                    .values
                    .def(base)
                    .is_some_and(|d| matches!(d.inst.op, Op::ReadReg(..)))
                    && plan.register_current(base, Site::Term(b));
                control.insert(
                    b,
                    (
                        model.name,
                        model.default_guard() == Some((mask, expected)),
                        current,
                    ),
                );
            }
            for (i, inst) in block.insts.iter().enumerate() {
                let site = Site::Inst(b, i);
                if let Op::ReadReg(reg, _) | Op::WriteReg(reg, _) = &inst.op {
                    register(*reg);
                    if matches!(inst.op, Op::ReadReg(..))
                        && plan.input.abi.is_arg_register(*reg)
                        && !plan.statements[n][i].verbatim
                        && plan.statements[n][i].visible()
                        && plan.param_origin(inst, site).is_none()
                        && entry_read(plan.input, plan.body, &plan.cfg, site, *reg)
                        && let Some(alias) = plan.param_label(&plan.reg(*reg), false)
                    {
                        param_notes.insert(site, alias.into());
                    }
                } else if let Op::Const(bits) = &inst.op {
                    literal(bits)?;
                }
                for arg in &inst.args {
                    if let Operand::Imm(bits) = arg {
                        literal(bits)?;
                    }
                }
                if let Some(
                    expr::Rewrite::Offset { delta: bits, .. } | expr::Rewrite::Literal(bits),
                ) = plan.rewrites.get(&site)
                {
                    literal(bits)?;
                }
                if !plan.opts.strict && plan.annotations.provenance.is_some() {
                    plan.trace_inputs(site, &mut trace_inputs);
                }
            }
            for arg in crate::pseudo::lower::inputs(&block.term)
                .chain(block.term.edges().flat_map(|e| &e.args))
            {
                if let Operand::Imm(bits) = arg {
                    literal(bits)?;
                }
            }
            if !plan.opts.strict && plan.annotations.provenance.is_some() {
                plan.trace_inputs(Site::Term(b), &mut trace_inputs);
            }
        }
        if let Some(facts) = plan.sat_proofs() {
            for bits in facts.constants.values() {
                literal(bits)?;
            }
        }
        let mut strides = HashMap::new();
        let mut stride_ids = HashMap::new();
        for (&site, view) in &plan.accesses {
            if let Some(s) = view.strided {
                strides.insert(site, *s);
                for v in std::iter::once(s.index).chain(s.symbolic_bound.map(|b| b.rhs)) {
                    if let Some(&id) = ids.get(&v) {
                        stride_ids.insert(v, id);
                    }
                }
            }
        }
        Ok(Self {
            entry: plan.input.supplements.display_entry(plan.entry),
            abi: plan.input.abi_name.into(),
            sp: plan.input.abi.stack_pointer,
            pointer_width: plan.input.abi.pointer_width,
            regs,
            uniform_regs: if compact {
                collect_uniform_regs(plan)
            } else {
                BTreeMap::new()
            },
            fp_policies: if compact {
                collect_fp_policies(plan)
            } else {
                Vec::new()
            },
            signature: plan
                .signature
                .regs
                .iter()
                .map(|&r| (r, plan.entry_params[&r]))
                .collect(),
            open: plan.signature.open,
            entry_stack: plan.has_entry_stack(),
            entry_aliases: plan
                .entry_aliases
                .iter()
                .map(|(&r, a)| (r, a.as_ref().into()))
                .collect(),
            local_anchor: plan.local_anchor,
            resolved_locals: plan
                .resolved_locals
                .iter()
                .map(|(&o, &s)| (o, s.into()))
                .collect(),
            dominated_controls: plan
                .status_model
                .filter(|_| plan.dominated_controls != 0)
                .map(|m| (plan.dominated_controls, m.name)),
            notes: String::from_utf8(notes).map_err(io::Error::other)?,
            param_notes,
            addresses,
            enums,
            return_enums,
            strides,
            stride_ids,
            control,
            calls,
            sites,
            entry_trace,
            trace_inputs,
            receipts,
            fp_predicates,
        })
    }
}

fn arch_reg_width(input: &crate::dossier::Input<'_>, reg: RegId) -> Option<Width> {
    let bank = match input.isa {
        "x86" => &arch_common::registers::x86::BANK,
        "arm" | "thumb" | "gba" => &arch_common::registers::gba::BANK,
        "mips" => &arch_common::registers::mips::BANK,
        _ => return None,
    };
    let expected_name = bank.name(reg)?;
    let actual_name = input.supplements.reg_names?(reg)?;
    (actual_name == expected_name).then(|| bank.width(reg))?
}

fn collect_uniform_regs(plan: &PseudoPlan<'_>) -> BTreeMap<RegId, Width> {
    let mut seen: BTreeMap<RegId, Option<Width>> = BTreeMap::new();
    let mut observe = |reg: RegId, width: Width| {
        if arch_reg_width(plan.input, reg) != Some(width) {
            seen.insert(reg, None);
            return;
        }
        seen.entry(reg)
            .and_modify(|prev| {
                if *prev != Some(width) {
                    *prev = None;
                }
            })
            .or_insert(Some(width));
    };
    for block in &plan.body.blocks {
        for inst in &block.insts {
            if let Op::ReadReg(reg, width) | Op::WriteReg(reg, width) = inst.op {
                observe(reg, width);
            }
        }
    }
    for (&reg, &width) in &plan.entry_params {
        if let Some(width) = width {
            observe(reg, width);
        }
    }
    drop(observe);
    for (&reg, &width) in &plan.entry_params {
        if width.is_none() {
            seen.insert(reg, None);
        }
    }
    seen.into_iter()
        .filter_map(|(r, w)| Some((r, w?)))
        .collect()
}

fn collect_fp_policies(plan: &PseudoPlan<'_>) -> Vec<(FpPolicy, &'static str)> {
    const TAGS: [&str; 8] = ["FP0", "FP1", "FP2", "FP3", "FP4", "FP5", "FP6", "FP7"];
    let mut order: Vec<(FpPolicy, usize)> = Vec::new();
    for (n, stmts) in plan.statements.iter().enumerate() {
        for (i, stmt) in stmts.iter().enumerate() {
            if stmt.verbatim || plan.dead[n][i] {
                continue;
            }
            if !stmt.visible()
                && !stmt
                    .inst
                    .results
                    .first()
                    .is_some_and(|r| plan.folded.contains_key(&r.id))
            {
                continue;
            }
            if let Op::Fp(fp) = stmt.inst.op {
                if let Some((_, count)) = order.iter_mut().find(|(p, _)| *p == fp.policy) {
                    *count += 1;
                } else {
                    order.push((fp.policy, 1));
                }
            }
        }
    }
    // Order most frequent first so the dominant policy becomes FP0 (omitted at op sites).
    order.sort_by_key(|a| std::cmp::Reverse(a.1));
    let mut hoisted = Vec::new();
    for (policy, count) in order {
        let Some(&tag) = TAGS.get(hoisted.len()) else {
            break;
        };
        let text = fp_policy_text(policy);
        let inline_cost = (text.len() + 2) * count;
        let header_cost = if tag == "FP0" {
            format!("  // {tag} (default on unlabeled fp ops): {text}\n").len()
        } else {
            format!("  // {tag}: {text}\n").len()
        };
        let ref_cost = if tag == "FP0" {
            0
        } else {
            (tag.len() + 2) * count
        };
        if count >= 2 && inline_cost > header_cost + ref_cost {
            hoisted.push((policy, tag));
        }
    }
    hoisted
}

pub(in crate::pseudo) enum EntryName<'a> {
    Alias(Cow<'a, str>),
    Register(Cow<'static, str>),
}

impl std::fmt::Display for EntryName<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Alias(name) => out.write_str(name),
            Self::Register(name) => write!(out, "entry_{name}"),
        }
    }
}

impl PseudoPlan<'_> {
    fn header_notes(&self, out: &mut impl Write, elided: bool) -> io::Result<()> {
        if let Some(comment) = self.overlay.and_then(|o| o.function_comment(self.entry)) {
            writeln!(out, "  // {}", note_text(comment))?;
        }
        if !self.opts.strict
            && let Some(overlay) = self.overlay
        {
            if let Some((rname, rtype, renum)) = overlay.return_hint(self.entry) {
                let mut parts = Vec::new();
                if let Some(v) = rname {
                    parts.push(format!("name={}", note_text(v)));
                }
                if let Some(v) = rtype {
                    parts.push(format!("type={}", note_text(v)));
                }
                if let Some(v) = renum {
                    parts.push(format!("enum={}", note_text(v)));
                }
                if !parts.is_empty() {
                    writeln!(out, "  // return hint: {} [overlay]", parts.join(" "))?;
                }
            }
            for local in &self.local_notes {
                let (status, reason) = local.status();
                write!(
                    out,
                    "  // local hint: {}; {status}",
                    note_text(&local.hint())
                )?;
                if let Some(reason) = reason {
                    write!(out, " ({reason:?})")?;
                }
                writeln!(out)?;
            }
        }
        if self.opts.strict
            && let Some(signature) = self.signature.capabilities
        {
            let mut used = self
                .input
                .abi
                .all_arg_registers()
                .filter(|reg| signature.inputs.contains_key(reg))
                .peekable();
            if used.peek().is_some() {
                write!(out, "  // ABI inputs:")?;
                for reg in used {
                    let name = self.reg(reg);
                    write!(out, " {name}")?;
                    if let Some(alias) = self.param_label(&name, false) {
                        write!(out, "={}", note_text(alias))?;
                    }
                }
                writeln!(out)?;
            }
        }
        if !self.mechanics.implicit_restores.is_empty() {
            write!(
                out,
                "  // Prologue saves and exit restores are implicit for:"
            )?;
            for &reg in &self.mechanics.implicit_restores {
                write!(out, " {}", self.reg(reg))?;
            }
            writeln!(out)?;
        }
        if let Some(anchor) = self.local_anchor {
            writeln!(
                out,
                "  // local_N: entry {}{} + hex byte offset N",
                self.reg(self.input.abi.stack_pointer),
                Offset(anchor.into())
            )?;
        }
        if !self.opts.strict {
            self.render_capabilities(out)?;
            self.compact_notes(out, elided)?;
        }
        let targets = self.effects.get(&self.entry).map(|e| &e.transitive_callees);
        let local;
        let targets = if let Some(set) = targets {
            set
        } else {
            local = self
                .body
                .blocks
                .iter()
                .filter_map(|b| ir_analysis::extract::destination(&b.term))
                .filter(|target| self.input.functions.contains_key(target))
                .collect::<BTreeSet<_>>();
            &local
        };
        if !targets.is_empty() && (self.opts.strict || self.opts.verbose) {
            let limit = if self.opts.verbose {
                targets.len()
            } else {
                self.opts.max_inline_callees
            };
            write!(out, "  // via modeled calls: {}", targets.len())?;
            for (i, &target) in targets.iter().take(limit).enumerate() {
                write!(
                    out,
                    "{}{}",
                    if i == 0 { ": " } else { ", " },
                    calls::display_name(self.input, self.overlay, target, !self.opts.strict)
                )?;
            }
            if targets.len() > limit {
                write!(out, " … ({} more)", targets.len() - limit)?;
            }
            writeln!(out)?;
        }
        Ok(())
    }

    fn render_capabilities(&self, out: &mut impl Write) -> io::Result<()> {
        let Some(signature) = self.signature.capabilities else {
            return Ok(());
        };
        let mut lines = Vec::new();
        let format_node = |node: ir_analysis::Node| -> Option<String> {
            let inferred = self.input.analysis.types.get(node.0)?;
            let has_tag = |tag: ir_analysis::Tag| inferred.tags.contains(&tag);
            let strong_of = |tag: ir_analysis::Tag| {
                inferred
                    .evidence
                    .keys()
                    .any(|c| c.tag == tag && c.strength == ir_analysis::Strength::Strong)
            };
            let weak_of = |tag: ir_analysis::Tag| {
                inferred
                    .evidence
                    .keys()
                    .any(|c| c.tag == tag && c.strength == ir_analysis::Strength::Weak)
            };
            let has_code = has_tag(ir_analysis::Tag::CodePointer);
            let has_ptr = has_tag(ir_analysis::Tag::Pointer);
            let has_int = has_tag(ir_analysis::Tag::Integer);
            let has_signed = has_tag(ir_analysis::Tag::Signed);
            let has_unsigned = has_tag(ir_analysis::Tag::Unsigned);
            let has_bool = has_tag(ir_analysis::Tag::Boolean);
            let has_f32 = has_tag(ir_analysis::Tag::Float32);
            let has_f64 = has_tag(ir_analysis::Tag::Float64);
            let any_group = |tags: &[ir_analysis::Tag], pred: &dyn Fn(ir_analysis::Tag) -> bool| {
                tags.iter().copied().any(pred)
            };
            let int_tags = [
                ir_analysis::Tag::Integer,
                ir_analysis::Tag::Signed,
                ir_analysis::Tag::Unsigned,
                ir_analysis::Tag::Boolean,
            ];
            let fp_tags = [ir_analysis::Tag::Float32, ir_analysis::Tag::Float64];
            let sign_tags = [ir_analysis::Tag::Signed, ir_analysis::Tag::Unsigned];
            let mut strong_conflicts = Vec::new();
            let mut mixed_conflicts = Vec::new();
            let mut weak_conflicts = Vec::new();
            let mut observed_conflicts = Vec::new();
            let has_evidence = !inferred.evidence.is_empty();
            let mut check_pair = |label: &'static str,
                                  a_tags: &[ir_analysis::Tag],
                                  b_tags: &[ir_analysis::Tag],
                                  a_present: bool,
                                  b_present: bool| {
                if !(a_present && b_present) {
                    return;
                }
                if !has_evidence {
                    observed_conflicts.push(label);
                    return;
                }
                let a_strong = any_group(a_tags, &strong_of);
                let b_strong = any_group(b_tags, &strong_of);
                let a_weak = any_group(a_tags, &weak_of);
                let b_weak = any_group(b_tags, &weak_of);
                match (a_strong, b_strong) {
                    (true, true) => strong_conflicts.push(label),
                    (true, false) if b_weak => mixed_conflicts.push(format!("{label}(weak)")),
                    (false, true) if a_weak => mixed_conflicts.push(format!("{label}(strong-rhs)")),
                    (false, false) if a_weak && b_weak => weak_conflicts.push(label),
                    _ => observed_conflicts.push(label),
                }
            };
            let has_any_int = has_int || has_signed || has_unsigned || has_bool;
            let has_any_fp = has_f32 || has_f64;
            check_pair(
                "code_ptr+data_ptr",
                &[ir_analysis::Tag::CodePointer],
                &[ir_analysis::Tag::Pointer],
                has_code,
                has_ptr,
            );
            check_pair(
                "code_ptr+fp",
                &[ir_analysis::Tag::CodePointer],
                &fp_tags,
                has_code,
                has_any_fp,
            );
            check_pair(
                "code_ptr+int",
                &[ir_analysis::Tag::CodePointer],
                &int_tags,
                has_code,
                has_any_int,
            );
            check_pair(
                "data_ptr+fp",
                &[ir_analysis::Tag::Pointer],
                &fp_tags,
                has_ptr,
                has_any_fp,
            );
            check_pair(
                "data_ptr+int",
                &[ir_analysis::Tag::Pointer],
                &int_tags,
                has_ptr,
                has_any_int,
            );
            check_pair("int+fp", &int_tags, &fp_tags, has_any_int, has_any_fp);
            check_pair(
                "signed+unsigned",
                &[ir_analysis::Tag::Signed],
                &[ir_analysis::Tag::Unsigned],
                has_signed,
                has_unsigned,
            );
            check_pair(
                "f32+f64",
                &[ir_analysis::Tag::Float32],
                &[ir_analysis::Tag::Float64],
                has_f32,
                has_f64,
            );
            check_pair(
                "bool+signedness",
                &[ir_analysis::Tag::Boolean],
                &sign_tags,
                has_bool,
                has_signed || has_unsigned,
            );
            let fields: Vec<_> = inferred.fields().collect();
            let has_conflict = !strong_conflicts.is_empty()
                || !mixed_conflicts.is_empty()
                || !weak_conflicts.is_empty()
                || !observed_conflicts.is_empty();
            if fields.is_empty() && !has_code && !has_conflict {
                return None;
            }
            let mut parts = Vec::new();
            if has_code {
                parts.push("callable".to_string());
            }
            if has_ptr {
                parts.push("ptr".to_string());
            }
            if !strong_conflicts.is_empty() {
                parts.push(format!("strong_conflict:{}", strong_conflicts.join("|")));
            }
            if !mixed_conflicts.is_empty() {
                parts.push(format!("mixed_evidence:{}", mixed_conflicts.join("|")));
            }
            if !weak_conflicts.is_empty() {
                parts.push(format!("weak_conflict:{}", weak_conflicts.join("|")));
            }
            if !observed_conflicts.is_empty() {
                parts.push(format!(
                    "observed_tag_conflict:{}",
                    observed_conflicts.join("|")
                ));
            }
            let direct_self_cycle = fields.iter().any(|(_, targets)| targets.contains(&node));
            for (field, _) in fields.iter().take(6) {
                let dir = match field.access {
                    ir_analysis::AccessKind::Load => "r",
                    ir_analysis::AccessKind::Store => "w",
                };
                let order = if field.big_endian { "(be)" } else { "" };
                parts.push(format!(
                    "{}:{dir}:{}{order}",
                    Offset(i128::from(field.offset)),
                    field.width
                ));
            }
            if fields.len() > 6 {
                parts.push(format!("...+{} fields", fields.len() - 6));
            }
            if direct_self_cycle {
                parts.push("direct self-cycle".to_string());
            }
            if !fields.is_empty() || has_ptr {
                parts.push("...".to_string());
            }
            Some(format!("{{{}}}", parts.join(", ")))
        };
        for &reg in &self.signature.regs {
            if let Some(&node) = signature.inputs.get(&reg)
                && let Some(desc) = format_node(node)
            {
                lines.push(format!("{} {desc}", self.entry_name(reg)));
            }
        }
        for (&reg, &node) in &signature.outputs {
            if let Some(desc) = format_node(node) {
                lines.push(format!("ret:{} {desc}", self.reg(reg)));
            }
        }
        if !lines.is_empty() {
            writeln!(
                out,
                "  // capabilities (observed, not must-analysis or nominal types; open ... remainder): {}",
                lines.join("; "),
            )?;
        }
        Ok(())
    }

    fn compact_notes(&self, out: &mut impl Write, elided: bool) -> io::Result<()> {
        let open_abi_call = crate::pseudo::facts::open_call_flag_elisions(self.input)
            && self.call_args.iter().enumerate().any(|(n, call)| {
                !call.known
                    && !call.observation.retains_state()
                    && (matches!(self.body.blocks[n].term, Term::Call { .. })
                        || self.mechanics.tails[n])
            });
        let live_rewrite = |pred: &dyn Fn(&expr::Rewrite<'_>) -> bool| {
            self.rewrites.iter().any(|(&site, rewrite)| {
                let Site::Inst(b, i) = site else {
                    return false;
                };
                if self.dead[index(b)][i] {
                    return false;
                }
                let inst = &self.body.blocks[index(b)].insts[i];
                if let Some(r) = inst.results.first()
                    && self.folded.contains_key(&r.id)
                    && self
                        .sat_proofs()
                        .is_some_and(|p| p.constants.contains_key(&r.id))
                {
                    return false;
                }
                pred(rewrite)
            })
        };
        let rounding = live_rewrite(&|rewrite| matches!(rewrite, expr::Rewrite::Rounding(_)));
        let sse_status = live_rewrite(&|rewrite| {
            matches!(
                rewrite,
                expr::Rewrite::SseStatus(_) | expr::Rewrite::SseComplete(_)
            )
        });
        let sse_de = live_rewrite(&|rewrite| {
            matches!(
                rewrite,
                expr::Rewrite::SseStatus(s) | expr::Rewrite::SseComplete(crate::pseudo::status::SseComplete { status: s, .. })
                    if !matches!(s.denormal, crate::pseudo::status::SseDenormal::None)
            )
        });
        let sse_complete =
            live_rewrite(&|rewrite| matches!(rewrite, expr::Rewrite::SseComplete(_)));
        let denormal_f32 = live_rewrite(&|rewrite| {
            matches!(
                rewrite,
                expr::Rewrite::SseStatus(s) | expr::Rewrite::SseComplete(crate::pseudo::status::SseComplete { status: s, .. })
                    if matches!(s.denormal, crate::pseudo::status::SseDenormal::One(FpFormat::F32, _) | crate::pseudo::status::SseDenormal::Two(FpFormat::F32, _, _))
            )
        });
        let denormal_f64 = live_rewrite(&|rewrite| {
            matches!(
                rewrite,
                expr::Rewrite::SseStatus(s) | expr::Rewrite::SseComplete(crate::pseudo::status::SseComplete { status: s, .. })
                    if matches!(s.denormal, crate::pseudo::status::SseDenormal::One(FpFormat::F64, _) | crate::pseudo::status::SseDenormal::Two(FpFormat::F64, _, _))
            )
        });
        let insert_low8 =
            live_rewrite(&|rewrite| matches!(rewrite, expr::Rewrite::InsertLow { bits: 8, .. }));
        let insert_low32 =
            live_rewrite(&|rewrite| matches!(rewrite, expr::Rewrite::InsertLow { bits: 32, .. }));
        let status_note = (self.elided_status.elided > 0 || self.opts.verbose && self.elided_status.retained > 0).then(|| {
            if self.input.isa == "mips" {
                format!(
                    "$fcsr sticky writes: {} elided, {} retained; enables, traps and rounding kept.",
                    self.elided_status.elided, self.elided_status.retained
                )
            } else {
                format!(
                    "MXCSR sticky writes: {} elided, {} retained; control checks and rounding kept (opaque ABI calls do not observe incoming status).",
                    self.elided_status.elided, self.elided_status.retained
                )
            }
        });
        let fields = !self.opts.verbose
            && self.addresses.iter().any(|(&site, address)| {
                let (Site::Inst(b, i), &MemoryAddress::Field(..)) = (site, address) else {
                    return false;
                };
                let n = index(b);
                let block = &self.body.blocks[n];
                if self.visible(n, i, &block.insts[i]) {
                    return self.overlay.is_none()
                        || self.accesses[&site]
                            .field
                            .as_ref()
                            .is_some_and(|field| field.inferred());
                }
                // A folded single-level call still spells field_N; a vtable
                // dispatch instead spells its two offsets as vtable_N/slot_N.
                block.insts[i].results.first().is_some_and(|r| {
                    self.folded.contains_key(&r.id)
                        && self.uses.get(&r.id) == Some(&(Site::Term(b), 1))
                }) && self
                    .dispatches
                    .get(&n)
                    .is_some_and(|d| d.field.as_ref().is_some_and(|field| field.inferred()))
            });
        let retained_push = self
            .retained_summaries
            .iter()
            .any(|s| s.as_ref().is_some_and(|s| s.push.is_some()));
        let retained_commit = self
            .retained_summaries
            .iter()
            .any(|s| s.as_ref().is_some_and(|s| !s.writes.is_empty()));
        let notes = [
            fields.then_some("field_N: inferred hex byte offset N (mN = -N)."),
            elided.then_some("ABI-dead flags elided (assumes ABI-conforming callers)."),
            open_abi_call.then_some("The standard ABI does not pass arithmetic flags as arguments to suspected open calls."),
            status_note.as_deref(),
            self.rewrites.values().any(|r| matches!(r, expr::Rewrite::FpStatus(_))).then_some(
                "fp_complete($fcsr): replace Cause[17:12] with zext6(flags); only if !trap, OR flags into [6:2] and set C[23] if supplied. Other bits unchanged."),
            sse_status.then_some(if sse_de {
                "sse_status(f[, de=d]):bv6 = concat(f[0..3], d & (f[4:3]==0), f[4]); default de=0."
            } else {
                "sse_status(f):bv6 = concat(f[0..3], 0:bv1, f[4])."
            }),
            sse_complete.then_some("sse_complete(m, f[, de=d]):bv32 = m | zext32(sse_status(f[, de=d]))."),
            denormal_f32.then_some("denormal_f32(a[, b]): subnormal source(s) without NaN operand."),
            denormal_f64.then_some("denormal_f64(a[, b]): subnormal source(s) without NaN operand."),
            insert_low8.then_some("insert_low8(x:bv64, v:bv8):bv64 = concat(x[63:8], v)."),
            insert_low32.then_some("insert_low32(x:bv128, v:bv32):bv128 = concat(x[127:32], v)."),
            retained_push.then_some("push_returnN.le(ret): *(bvN*)(sp - N/8) = ret; sp -= N/8 (retained before transfer)."),
            retained_commit.then_some("commit { ... }: ordered pre-call register writes retained before transfer."),
            self.folded_call_reads.then_some("Redundant call-result captures use the unchanged register in their continuation."),
            rounding.then_some("rm(x):bv3 = concat(0:bv1, x[13] ^ x[14], x[14]); x[14:13] 00/01/10/11 -> 000/010/011/001."),
        ];
        let mut notes = notes.into_iter().flatten();
        if let Some(first) = notes.next() {
            write!(out, "  // {first}")?;
            for note in notes {
                write!(out, " {note}")?;
            }
            writeln!(out)?;
        }
        Ok(())
    }

    pub fn has_address_label(&self, addr: u64) -> bool {
        self.overlay.is_some_and(|o| o.global_name(addr).is_some())
            || self.readonly_string(addr).is_some()
    }

    pub fn address(&self, out: &mut impl Write, addr: u64) -> io::Result<()> {
        if let Some(name) = self.overlay.and_then(|o| o.global_name(addr)) {
            write!(out, "{} /* {addr:#x} */", identifier(name))?;
        } else {
            write!(out, "{addr:#x}")?;
        }
        if let Some(preview) = self.overlay.and_then(|o| o.image_preview(addr)) {
            write!(out, " /* .rdata: {:?} */", note_text(&preview))?;
        } else if let Some(string) = self.readonly_string(addr) {
            // Input's readonly spans do not retain section names.
            write!(out, " /* readonly: {:?} */", note_text(string))?;
        }
        Ok(())
    }

    fn readonly_string(&self, addr: u64) -> Option<&str> {
        if self
            .input
            .discovery
            .admitted_windows(self.entry)
            .iter()
            .any(|&(start, last)| addr >= start.pc && addr <= last)
            || self.input.functions.contains_key(&Address {
                context: self.entry.context,
                pc: addr,
            })
        {
            return None;
        }
        let ranges = self.image.ranges();
        let (base, bytes) = ranges[ranges
            .partition_point(|&(base, _)| base <= addr)
            .checked_sub(1)?];
        let tail = bytes.get(usize::try_from(addr - base).ok()?..)?;
        ir_passes::bytes::decode_utf8_cstr_borrowed(tail, 3, 80)
    }

    pub(in crate::pseudo) fn entry_name(&self, reg: RegId) -> EntryName<'_> {
        self.entry_aliases.get(&reg).map_or_else(
            || EntryName::Register(self.reg(reg)),
            |name| EntryName::Alias(Cow::Borrowed(name)),
        )
    }

    fn runtime_notes(&self, out: &mut impl Write, address: Address) -> io::Result<()> {
        let Some(presentation) = self.annotations.trace else {
            return Ok(());
        };
        let trace = presentation.trace;
        let hits = trace.hits_at(address.into());
        let mut observed = trace
            .edges_at(address.into(), self.entry.into())
            .filter(|(edge, _)| edge.kind != ir_index::trace::EdgeKind::DirectCall)
            .peekable();
        if hits.is_none() && observed.peek().is_none() {
            return Ok(());
        }
        if let Some(hits) = hits {
            write!(out, " /* trace: hit {hits}× */")?;
        }
        if observed.peek().is_some() {
            for (edge, count) in observed.by_ref().take(8) {
                let dst = trace.code(edge.dst, edge.dst_context);
                let label = "Observed";
                write!(
                    out,
                    " /* {label} ({}) -> {:#x}",
                    ir_index::trace::PROVENANCE,
                    dst.0
                )?;
                if let Some(ctx) = dst.1 {
                    write!(out, "/ctx{ctx}")?;
                }
                write!(out, " hit {count}×")?;
                if let Some(vptr) = edge.vptr {
                    write!(out, " vptr={vptr:#x}")?;
                    if let Some(class) = presentation.classes.get(&vptr) {
                        write!(out, " RTTI {}", note_text(class))?;
                    }
                }
                write!(out, " */")?;
            }
            let omitted = observed.count();
            if omitted > 0 {
                write!(out, " /* trace: {omitted} more observed witnesses */")?;
            }
        }
        Ok(())
    }

    fn site_notes(&self, address: Address) -> (Option<&str>, Option<&str>) {
        self.overlay.map_or((None, None), |overlay| {
            (
                overlay.site_note(self.entry, address),
                overlay.site_note_utf16le(self.entry, address),
            )
        })
    }

    // Each list holds contributing sites, in emission order, never their text.
    fn trace_inputs(&self, site: Site, result: &mut HashMap<Site, Vec<Site>>) {
        let mut sites = Vec::new();
        let folded = |arg: &Operand| {
            value(arg)
                .filter(|id| self.folded.contains_key(id))
                .and_then(|_| self.values.def(arg))
                .map(|d| d.site)
        };
        match site {
            Site::Inst(b, i) => {
                let args = &self.body.blocks[index(b)].insts[i].args;
                if let Some(rewrite) = self.rewrites.get(&site) {
                    let mut fuel = if matches!(
                        rewrite,
                        expr::Rewrite::SseStatus(_) | expr::Rewrite::SseComplete(_)
                    ) {
                        64
                    } else {
                        8
                    };
                    let mut seen = HashSet::new();
                    for arg in args {
                        self.trace_condition(arg, &mut sites, &mut fuel, &mut seen);
                    }
                    sites.extend(
                        rewrite
                            .operands()
                            .filter_map(|arg| folded(resolve_alias(&self.aliases, arg))),
                    );
                } else if let Some(MemoryAddress::Field(base, _)) = self.addresses.get(&site)
                    && let Some(source) = folded(base)
                    && matches!(
                        self.values.def(base).map(|d| &d.inst.op),
                        Some(Op::ReadMem(_))
                    )
                {
                    sites.push(source);
                } else {
                    sites.extend(args.iter().filter_map(folded));
                }
            }
            Site::Term(b) => {
                sites.extend(self.rendered[index(b)].iter().filter_map(|arg| folded(arg)));
                if let Term::BranchIf { cond, .. } = &self.body.blocks[index(b)].term {
                    self.trace_condition(cond, &mut sites, &mut 32, &mut HashSet::new());
                }
            }
        }
        if !sites.is_empty() {
            result.insert(site, sites);
        }
    }

    fn trace_condition(
        &self,
        cond: &Operand,
        sites: &mut Vec<Site>,
        fuel: &mut u8,
        seen: &mut HashSet<Site>,
    ) {
        if *fuel != 0
            && let Some(Def {
                inst,
                site: site @ Site::Inst(b, i),
                ..
            }) = self.values.def(cond)
            && self.dead[index(b)][i]
            && seen.insert(site)
        {
            *fuel -= 1;
            for arg in &inst.args {
                self.trace_condition(arg, sites, fuel, seen);
            }
            sites.push(site);
        }
    }
}
