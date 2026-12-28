//! Format SSA leaves, folded definitions and typed recoveries. Parameters are
//! always leaves; the only expansion path follows verified instruction results.
use super::*;
use crate::pseudo::{
    ElisionReason,
    schedule::{AddressForm, Denormal, DisplayKind, LoopForm, Predicate, Rewrite},
};

impl<S, W> Text<'_, S, W> {
    pub(super) fn inputs(&self, site: Site) -> &[ExprId] {
        match &self.f.nodes[self.recipe(site).statement.0].kind {
            NodeKind::Statement { operands, .. } | NodeKind::Transfer { operands, .. } => operands,
            NodeKind::Function { .. }
            | NodeKind::Loop { .. }
            | NodeKind::Labels { .. }
            | NodeKind::Block { .. } => unreachable!("site owner"),
        }
    }

    pub(super) fn recipe(&self, site: Site) -> &Recipe {
        self.f.display.site(site).expect("verified site")
    }

    fn imported(&self, id: ExprId) -> bool {
        self.view.zoom.is_some_and(|z| z.external_defs.binary_search(&id).is_ok())
    }

    // Only immutable entry captures can be spelled through an omitted
    // producer. Never replay a load or a read of a mutable register.
    fn imported_entry(&self, id: ExprId) -> Option<RegId> {
        if self.opts.strict || self.f.expression_name(id).is_some()
            || self.f.display_hint(id).is_some() || self.f.expanded(id)
        { return None; }
        let Recovery::Capture { entry: Some(reg), stack: None } = self.f.definition_recipe(id)?.recovery else {
            return None;
        };
        self.meta.signature.contains(&(reg, Some(self.width(id)))).then_some(reg)
    }

    pub(super) fn captured(&self, id: ExprId) -> bool {
        self.view.materialized.contains(&id) || self.imported(id)
    }

    fn resolve(&self, id: ExprId) -> ExprId {
        if self.captured(id) {
            return id;
        }
        let resolved = self.f.display.resolve(id);
        if resolved != id && self.view.zoom.is_some() && !self.defined_here(resolved) && !self.imported(resolved) {
            return id;
        }
        resolved
    }

    fn defined_here(&self, id: ExprId) -> bool {
        if self.imported(id) {
            return false;
        }
        match self.f.expressions[id.0].kind {
            ExprKind::Literal(_) => true,
            ExprKind::Value {
                definition: DefSite::FunctionParam,
                ..
            } => self.view.selected(BlockId(0)),
            ExprKind::Value {
                definition: DefSite::BlockParam(b) | DefSite::InstResult { block: b, .. },
                ..
            } => self.view.selected(b),
        }
    }

    // A recovered comparison can refer to values behind the imported i1
    // that are not themselves imports. Never reconstruct across that cut.
    pub(super) fn predicate(&self, site: Site) -> Option<Predicate> {
        let Recovery::Predicate(predicate) = self.recipe(site).recovery else {
            return None;
        };
        let (Predicate::Integer { lhs, rhs, .. } | Predicate::Float { lhs, rhs, .. }) = predicate;
        if self.view.materialized.contains(&self.inputs(site)[0])
            || (self.view.zoom.is_some()
                && (!self.defined_here(self.inputs(site)[0])
                    || !self.defined_here(lhs)
                    || !self.defined_here(rhs)))
        {
            return None;
        }
        Some(predicate)
    }

    fn suppressed(&self, row: &Recipe) -> &[ExprId] {
        let NodeKind::Statement { results, .. } = &self.f.nodes[row.statement.0].kind else {
            unreachable!("instruction")
        };
        &results[row.result_count..]
    }

    fn restore_results(&self, row: &Recipe) -> bool {
        !self.view.materialized.is_empty()
            && self
                .suppressed(row)
                .iter()
                .any(|id| self.view.materialized.contains(id))
    }

    // Reify hidden producers at their original site when a cut removes their
    // consumer, or an edit needs the actual SSA name. A revived parameter
    // demands its incoming bindings, never inline expansion through a phi.
    pub(super) fn materialize(&mut self) {
        let f = self.f;
        let mut pending = Vec::new();
        pending.extend(
            f.presentation
                .names
                .keys()
                .chain(f.presentation.hints.keys())
                .copied(),
        );
        for &id in &f.presentation.expanded {
            if let ExprKind::Value {
                definition: DefSite::InstResult { block, inst },
                ..
            } = f.expressions[id.0].kind
            {
                // Expansion belongs to the selected SSA producer, even when
                // all its uses normally share another rounding conversion.
                if f.display.resolve(id) != id {
                    pending.push(id);
                }
                pending.extend_from_slice(self.inputs(Site::Inst(block, inst)));
            }
        }
        if let Some(zoom) = self.view.zoom
            && (zoom.omitted().is_some() || !zoom.external_defs.is_empty())
        {
            for &block_id in zoom.blocks() {
                for &id in &f.nodes[block_id.0].children {
                    let node = &f.nodes[id.0];
                    let site = node.site().expect("site");
                    let row = self.recipe(site);
                    if let NodeKind::Statement { results, .. } = &node.kind
                        && matches!(row.disposition, PlanDisposition::FoldedInto(s) if !self.view.selected(block(s)))
                    {
                        pending.extend_from_slice(results);
                    }
                    if let NodeKind::Transfer {
                        block,
                        operands,
                        edges,
                        ..
                    } = &node.kind
                    {
                        let explicit = self.view.explicit(*block);
                        if !explicit
                            && zoom.omitted().is_some()
                            && matches!(
                                f.display.nodes()[row.owner.0].kind,
                                DisplayKind::Case { .. }
                            )
                            && let Some(&param) = self.view.parameters(*block).first()
                        {
                            // Partial views expose every parameter, including a
                            // binding on the miss edge to a later case test.
                            pending.push(param);
                        }
                        // An intact switch consumes the selector, not each
                        // predicate. Reconsider its tests only if it opens.
                        if matches!(row.recovery, Recovery::Predicate(_))
                            && (explicit
                                || !matches!(
                                    f.display.nodes()[row.owner.0].kind,
                                    DisplayKind::Case { .. }
                                ))
                            && self.predicate(site).is_none()
                        {
                            pending.extend_from_slice(operands);
                        }
                        if explicit
                            && matches!(row.recovery, Recovery::Guard(_) | Recovery::Original)
                        {
                            pending.extend_from_slice(operands);
                        }
                        // A projection can promote an internal fallthrough to a
                        // parallel bind. Its newly live RHSs need definitions too.
                        for edge in edges {
                            let exposed = explicit || !self.view.selected(edge.target);
                            for (binding, &param) in
                                edge.bindings.iter().zip(self.view.parameters(edge.target))
                            {
                                if exposed
                                    || (!f.display.live_parameter(param)
                                        && self.view.parameter(param))
                                {
                                    pending.push(binding.argument);
                                }
                            }
                        }
                    }
                }
            }
        }
        while let Some(id) = pending.pop() {
            let ExprKind::Value { definition, .. } = f.expressions[id.0].kind else {
                continue;
            };
            let (block, inst) = match definition {
                DefSite::FunctionParam => continue,
                DefSite::BlockParam(block) => {
                    if self.view.selected(block) && !f.display.live_parameter(id) {
                        self.view.revive_parameter(block, id, &mut pending);
                        self.materialize_switch(block, true, &mut pending);
                    }
                    continue;
                }
                DefSite::InstResult { block, inst } => (block, inst),
            };
            if !self.view.selected(block) || self.imported(id) {
                continue;
            }
            let site = Site::Inst(block, inst);
            let row = self.recipe(site);
            let restore = self.suppressed(row).contains(&id);
            if !restore
                && !matches!(
                    row.disposition,
                    PlanDisposition::FoldedInto(_)
                        // A cut can expose the flag operands on an L1 edge
                        // even when the complete function only commits dead
                        // flags. Materialize the input as well as its extracts.
                        | PlanDisposition::Elided(ElisionReason::UnusedProducer
                            | ElisionReason::ImmutableRead | ElisionReason::DeadStatusUpdate)
                        | PlanDisposition::Summarized(SummaryKind::Frame)
                )
            {
                continue;
            }
            let NodeKind::Statement {
                results, operands, ..
            } = &f.nodes[row.statement.0].kind
            else {
                unreachable!("instruction")
            };
            if !self.view.materialized.insert(id) {
                continue;
            }
            if restore {
                // A shortened recipe describes only lane zero. Once another
                // lane is demanded, capture the whole op and stop folding its sum.
                self.view.materialized.extend(results);
            }
            pending.extend(operands.iter().copied().filter(|&arg| {
                matches!(
                    f.expressions[arg.0].kind,
                    ExprKind::Value {
                        definition: DefSite::BlockParam(_),
                        ..
                    }
                ) || f.definition_recipe(arg).is_some_and(|r| {
                    // A fold is valid at its planned use only. A revived use
                    // may be across a register write from that capture.
                    matches!(r.disposition, PlanDisposition::FoldedInto(owner) if owner != site)
                        || matches!(r.disposition, PlanDisposition::Elided(_))
                        || self.suppressed(r).contains(&arg)
                })
            }));
            self.materialize_switch(block, false, &mut pending);
        }
    }

    fn materialize_switch(&mut self, block: BlockId, incoming: bool, pending: &mut Vec<ExprId>) {
        if let Some(switch) = self.view.open_test_switch(block, incoming) {
            for (_, child) in self.f.display.children(switch) {
                if let DisplayKind::Case { matched, .. } = child.kind {
                    let test = Site::Term(matched.source);
                    if self.predicate(test).is_none() {
                        pending.extend_from_slice(self.inputs(test));
                    }
                }
            }
        }
    }

    pub(super) fn name(&self, out: &mut impl Write, id: ExprId) -> io::Result<()> {
        match &self.f.expressions[id.0].kind {
            ExprKind::Literal(bits) => self.literal(out, bits, true),
            ExprKind::Value { id: value, .. } => {
                if let Some(name) = self.f.expression_name(id) {
                    write!(out, "{name}")?;
                } else {
                    write!(out, "%{}", value.0)?;
                }
                self.hint(out, id)
            }
        }
    }

    fn hint(&self, out: &mut impl Write, id: ExprId) -> io::Result<()> {
        if let Some(hint) = self.f.display_hint(id) {
            write!(out, " /* {}: {} */", hint.kind(), note_text(hint.text()))?;
        }
        Ok(())
    }

    pub(super) fn bindings(
        &self,
        out: &mut impl Write,
        ids: impl Iterator<Item = ExprId>,
    ) -> io::Result<()> {
        for (i, id) in ids.enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            self.name(out, id)?;
            write!(out, ": {}", self.width(id))?;
        }
        Ok(())
    }

    pub(super) fn width(&self, id: ExprId) -> Width {
        self.f.expressions[id.0].width
    }

    pub(super) fn folded(&self, id: ExprId) -> bool {
        !self.captured(id)
            && self
                .f
                .definition_recipe(id)
                .is_some_and(|row| matches!(row.disposition, PlanDisposition::FoldedInto(_)))
    }

    fn bits(&self, id: ExprId) -> Option<&Bits> {
        if let ExprKind::Literal(bits) = &self.f.expressions[id.0].kind {
            return Some(bits);
        }
        if self.imported(id) {
            return None;
        }
        let Op::Const(bits) = self.f.operation(self.f.definition_recipe(id)?.statement)? else {
            return None;
        };
        Some(bits)
    }

    fn proved(&self, id: ExprId) -> Option<(&Bits, &super::super::ProofAuthority)> {
        let facts = self.f.facts.as_deref()?;
        Some((
            facts.constants.get(&self.f.expressions[id.0].value()?)?,
            &facts.authority,
        ))
    }

    fn operand_name(&self, out: &mut impl Write, id: ExprId) -> io::Result<()> {
        if (cfg!(debug_assertions) || self.view.zoom.is_some())
            && let Some(value) = self.f.expressions[id.0].value()
        {
            self.extra_uses.record(value, self.f.expression_name(id).is_some(), || self.imported(id));
        }
        self.name(out, id)
    }

    pub(super) fn operand(&self, out: &mut impl Write, id: ExprId) -> io::Result<()> {
        let id = self.resolve(id);
        if self.imported(id) && let Some(reg) = self.imported_entry(id) {
            return write!(out, "{}", self.entry_name(reg));
        }
        if self.imported(id) || self.view.materialized.contains(&id) && self.f.expanded(id) {
            return self.operand_name(out, id);
        }
        if let Some((bits, authority)) = self.proved(id) {
            self.literal(out, bits, true)?;
            return write!(
                out,
                " /* proved by sat-smt{} */",
                note_text(&authority.suffix())
            );
        }
        if self.f.expanded(id)
            && let ExprKind::Value {
                definition: DefSite::InstResult { block, inst },
                ..
            } = self.f.expressions[id.0].kind
        {
            let site = Site::Inst(block, inst);
            let op = self
                .f
                .operation(self.recipe(site).statement)
                .expect("instruction");
            if !op.is_total_pure() {
                return self.operand_name(out, id);
            }
            if let Op::Const(bits) = op {
                self.literal(out, bits, true)?;
            } else {
                let mnemonic = Inst {
                    op: op.clone(),
                    args: Vec::new(),
                    results: Vec::new(),
                };
                write!(out, "{mnemonic}(")?;
                for (i, &arg) in self.inputs(site).iter().enumerate() {
                    if i != 0 {
                        write!(out, ", ")?;
                    }
                    self.operand_name(out, arg)?;
                }
                write!(out, ")")?;
            }
            return self.hint(out, id);
        }
        if self.folded(id) {
            let row = self.f.definition_recipe(id).expect("folded definition");
            if let Some(Op::Const(bits)) = self.f.operation(row.statement) {
                return self.literal(out, bits, true);
            }
            return self.expression(
                out,
                self.f.nodes[row.statement.0].site().expect("definition"),
            );
        }
        self.operand_name(out, id)
    }

    fn literal(&self, out: &mut impl Write, bits: &Bits, typed: bool) -> io::Result<()> {
        if bits.width().bits() <= 64 {
            let addr = bits.low_u64();
            if let Some(label) = self.meta.addresses.get(&addr) {
                if typed && !self.opts.strict && let Some((literal, comment)) = label.split_once(" /*") {
                    return write!(out, "{literal}:{} /*{comment}", bits.width());
                }
                write!(out, "{label}")?;
            } else {
                write!(out, "{addr:#x}")?;
            }
        } else if let Some(num) = bits.as_biguint() {
            write!(out, "0x{num:x}")?;
        }
        if typed {
            write!(out, ":{}", bits.width())?;
        }
        Ok(())
    }

    // A literal loses its suffix only when the operator or the other
    // operand determines its width. Keep edited/proved values intact.
    fn immediate(&self, id: ExprId) -> Option<&Bits> {
        let id = self.resolve(id);
        if self.captured(id) || self.f.expanded(id) || self.proved(id).is_some()
            || self.f.display_hint(id).is_some() || self.f.expression_name(id).is_some()
        { return None; }
        if self.folded(id) {
            let row = self.f.definition_recipe(id)?;
            if let Recovery::Rewrite(r) = &row.recovery && let Rewrite::Literal(bits) = r.as_ref() {
                return Some(bits);
            }
        } else if self.f.expressions[id.0].value().is_some() {
            return None;
        }
        self.bits(id)
    }

    pub(super) fn inferred(&self, out: &mut impl Write, id: ExprId) -> io::Result<()> {
        if self.compact() && let Some(bits) = self.immediate(id) {
            if bits.width().bits() <= 64 && bits.low_u64() < 10 && !self.meta.addresses.contains_key(&bits.low_u64()) {
                return write!(out, "{}", bits.low_u64());
            }
            return self.literal(out, bits, false);
        }
        self.operand(out, id)
    }

    pub(super) fn fp_operand(&self, out: &mut impl Write, id: ExprId, format: FpFormat) -> io::Result<()> {
        if self.compact() && let Some(bits) = self.immediate(id) && bits.width() == format.width() {
            let raw = bits.low_u64();
            if raw & format.exp_mask() == format.exp_mask() {
                // Infinities and signaling/quiet NaN payloads are not decimal numbers.
                return write!(out, "bits_{}({raw:#x})", fp_format_text(format));
            }
            return match format {
                FpFormat::F32 => write!(out, "{:?}f", f32::from_bits(raw as u32)),
                FpFormat::F64 => write!(out, "{:?}", f64::from_bits(raw)),
            };
        }
        self.operand(out, id)
    }

    pub(super) fn entry_param(&self, id: ExprId) -> Option<RegId> {
        if self.width(id) != self.meta.pointer_width || self.view.materialized.contains(&id) {
            return None;
        }
        if self.imported(id) { return self.imported_entry(id); }
        let Recovery::Capture { entry, .. } = self.f.definition_recipe(id)?.recovery else {
            return None;
        };
        entry
    }

    pub(super) fn instruction(
        &self,
        out: &mut impl Write,
        state: &mut State,
        site: Site,
        depth: usize,
    ) -> io::Result<()> {
        let row = self.recipe(site);
        let NodeKind::Statement {
            block,
            index: i,
            results,
            ..
        } = &self.f.nodes[row.statement.0].kind
        else {
            unreachable!()
        };
        // Slice owners filter the original visible statements. A definition
        // reified for a retained use (e.g. a cut predicate) belongs to that use.
        if !visible(row.disposition) {
            if !self.view.materialized_at(row) {
                return Ok(());
            }
        } else if self
            .window
            .and_then(|w| w.owners.as_ref())
            .is_some_and(|set| !set.contains(&site))
        {
            state.skipped += 1;
            return Ok(());
        }
        // The schedule places a while header's hidden producers immediately
        // before the test. An edit that reveals one must not hoist it out of
        // the loop: it may read a parameter updated by the backedge.
        if !self.view.materialized.is_empty()
            && !self.view.explicit(*block)
            && matches!(
                self.f.display.nodes()[self.recipe(Site::Term(*block)).owner.0].kind,
                DisplayKind::Loop {
                    form: LoopForm::While { .. },
                    ..
                }
            )
            && !state.while_prelude
        {
            indent(out, depth)?;
            writeln!(out, "while ({{")?;
            state.while_prelude = true;
        }
        indent(out, depth + usize::from(state.while_prelude))?;
        // DisplayKind::Verbatim describes the policy, not mnemonic spelling:
        // strict memory operations and strict+infix binary ops use recipes.
        if row.verbatim && !edited(self.f, site) {
            let inst = &self.f.body().function().blocks[index(*block)].insts[*i];
            write!(
                out,
                "{};",
                display_inst(inst, Some(&|r| self.meta.regs.get(&r).copied()))
            )?;
        } else {
            let count = if self.restore_results(row) {
                results.len()
            } else {
                row.result_count
            };
            if count == 0 && let Some(Op::ReadMem(access)) = self.f.operation(row.statement) {
                write!(out, "read{}(", access.width.bits())?;
                self.operand(out, self.inputs(site)[0])?;
                write!(out, ")")?;
                Self::access_note(out, *access)?;
                write!(out, "; // unused result elided")?;
                self.trace(out, state, site, true)?;
                return writeln!(out);
            }
            self.bindings(out, results.iter().take(count).copied())?;
            if count != 0 {
                write!(out, " = ")?;
            }
            self.expression(out, site)?;
            write!(out, ";")?;
        }
        self.trace(out, state, site, false)?;
        writeln!(out)
    }

    pub(super) fn expression(&self, out: &mut impl Write, site: Site) -> io::Result<()> {
        let row = self.recipe(site);
        let NodeKind::Statement {
            results, operands, ..
        } = &self.f.nodes[row.statement.0].kind
        else {
            unreachable!()
        };
        let op = self.f.operation(row.statement).expect("instruction");
        let restored = self.restore_results(row);
        if !restored && let Recovery::Rewrite(rewrite) = &row.recovery
            && !results.iter().any(|&r| self.f.expanded(r))
        {
            return match **rewrite {
                Rewrite::Slice { base, lo, take, signed } => {
                    let n = self.width(results[0]).bits();
                    if n > take { write!(out, "{}ext{n}(", if signed { 's' } else { 'z' })?; }
                    if take < self.width(base).bits() {
                        if lo == 0 { write!(out, "trunc{take}(")?; }
                        else { write!(out, "extract<{lo}, bv{take}>(")?; }
                        self.operand(out, base)?;
                        write!(out, ")")?;
                    } else { self.operand(out, base)?; }
                    if n > take { write!(out, ")")?; }
                    Ok(())
                }
                Rewrite::Binary(op, a, b) => self.binary(out, op, a, b),
                Rewrite::Broadcast(x) => {
                    write!(out, "broadcast<{}, {}>(", self.width(x), self.width(results[0]))?;
                    self.inferred(out, x)?;
                    write!(out, ")")
                }
                Rewrite::EqMask(a, b, lane) => {
                    write!(out, "packed_eq_mask<bv{lane}>(")?;
                    self.operand(out, a)?;
                    write!(out, ", ")?;
                    self.operand(out, b)?;
                    write!(out, ")")
                }
                Rewrite::HighBits(x, lane) => {
                    write!(out, "pack_high_bits<bv{lane}>(")?;
                    self.operand(out, x)?;
                    write!(out, ")")
                }
                Rewrite::Multiply(base, ref factor) => {
                    write!(out, "(")?;
                    self.operand(out, base)?;
                    write!(out, " * ")?;
                    self.literal(out, factor, !self.compact())?;
                    write!(out, ")")
                }
                Rewrite::BorrowMask { condition, nonzero } => {
                    let width = self.width(results[0]);
                    write!(out, "select<{width}>(")?;
                    self.operand(out, condition)?;
                    if nonzero {
                        write!(out, " != 0")?;
                    }
                    write!(out, ", ")?;
                    self.literal(out, &Bits::low_ones(width, width.bits()), false)?;
                    write!(out, ", 0)")
                }
                Rewrite::SignedZero(x, op) => {
                    write!(out, "(")?;
                    self.operand(out, x)?;
                    write!(out, " {op}s 0)")
                }
                Rewrite::Extend { base, bits, signed } => {
                    let sign = if signed { 's' } else { 'z' };
                    write!(out, "{sign}ext{}(trunc{bits}(", self.width(base).bits())?;
                    self.operand(out, base)?;
                    write!(out, "))")
                }
                Rewrite::Offset {
                    base,
                    sext,
                    ref delta,
                } => {
                    write!(out, "(")?;
                    if sext { write!(out, "sext{}(", delta.width().bits())?; }
                    self.operand(out, base)?;
                    if sext { write!(out, ")")?; }
                    if let Some(magnitude) = negative_addend(delta) {
                        write!(out, " - ")?;
                        self.literal(out, &magnitude, !self.compact())?;
                    } else if delta.low_u64() != 0 {
                        write!(out, " + ")?;
                        self.literal(out, delta, !self.compact())?;
                    }
                    write!(out, ")")
                }
                Rewrite::Literal(ref bits) => self.literal(out, bits, true),
                Rewrite::EntryStack(offset) => self.entry_stack(out, offset),
                Rewrite::FpStatus {
                    base,
                    flags,
                    trap,
                    condition,
                } => {
                    write!(out, "fp_complete(")?;
                    self.operand(out, base)?;
                    write!(out, ", flags=")?;
                    self.operand(out, flags)?;
                    write!(out, ", trap=")?;
                    self.operand(out, trap)?;
                    if let Some(condition) = condition {
                        write!(out, ", C=")?;
                        self.operand(out, condition)?;
                    }
                    write!(out, ")")
                }
                Rewrite::Rounding(capture) => {
                    write!(out, "rm(")?;
                    self.operand(out, capture)?;
                    write!(out, ")")
                }
                Rewrite::SseStatus {
                    base,
                    flags,
                    denormal,
                } => {
                    if let Some(base) = base {
                        write!(out, "sse_complete(")?;
                        self.operand(out, base)?;
                        write!(out, ", ")?;
                    } else {
                        write!(out, "sse_status(")?;
                    }
                    self.operand(out, flags)?;
                    match denormal {
                        Denormal::None => {}
                        Denormal::Always => write!(out, ", de=1")?,
                        Denormal::Other(raw) => {
                            write!(out, ", de=")?;
                            self.operand(out, raw)?;
                        }
                        Denormal::One(format, a) | Denormal::Two(format, a, _) => {
                            write!(out, ", de=denormal_{}(", fp_format_text(format))?;
                            self.operand(out, a)?;
                            if let Denormal::Two(_, _, b) = denormal {
                                write!(out, ", ")?;
                                self.operand(out, b)?;
                            }
                            write!(out, ")")?;
                        }
                    }
                    write!(out, ")")
                }
                Rewrite::InsertLow { base, value, bits } => {
                    write!(out, "insert_low{bits}(")?;
                    self.operand(out, base)?;
                    write!(out, ", ")?;
                    self.operand(out, value)?;
                    write!(out, ")")
                }
            };
        }
        let args = operands.as_slice();
        match (op, args) {
            (Op::Const(bits), []) => return self.literal(out, bits, !self.compact()),
            (Op::ReadReg(reg, width), []) => {
                if let Recovery::Capture { entry, stack } = row.recovery {
                    if let Some(offset) = stack {
                        return self.entry_stack(out, offset);
                    }
                    if let Some(origin) = entry {
                        if self.uniform_reg(origin, *width) {
                            return write!(out, "{}", self.entry_name(origin));
                        }
                        return write!(out, "{}:{width}", self.entry_name(origin));
                    }
                }
                let name = self.reg(*reg);
                if self.folded(results[0]) {
                    if self.uniform_reg(*reg, *width) {
                        return write!(out, "{name}");
                    }
                    return write!(out, "{name}:{width}");
                }
                write!(out, "read_reg<{width}>({name})")?;
                if let Some(alias) = self.meta.param_notes.get(&site) {
                    write!(out, " /* {} */", note_text(alias))?;
                }
                return Ok(());
            }
            (Op::WriteReg(reg, width), [arg]) => {
                if self.uniform_reg(*reg, *width) {
                    write!(out, "{} = ", self.reg(*reg))?;
                    let arg = self.resolve(*arg);
                    if self.proved(arg).is_none()
                        && (self.f.expressions[arg.0].value().is_none() || self.folded(arg))
                        && let Some(bits) = self.bits(arg)
                        && bits.width() == *width
                    {
                        return self.literal(out, bits, false);
                    }
                    return self.operand(out, arg);
                }
                write!(out, "{}:{width} = ", self.reg(*reg))?;
                return self.operand(out, *arg);
            }
            (Op::ReadMem(_), [_]) => return self.memory(out, site, false),
            (Op::WriteMem(_), [_, data]) => {
                self.memory(out, site, true)?;
                write!(out, " = ")?;
                return self.operand(out, *data);
            }
            (Op::Binary(op), [a, b]) => return self.binary(out, *op, *a, *b),
            (Op::Unary(op), [_]) => write!(out, "{}<{}>", op.name(), self.width(results[0]))?,
            (Op::Adc | Op::Sbb, [a, b, carry]) if !restored && row.result_count == 1 => {
                let add = *op == Op::Adc;
                let bin = if add { Binary::Add } else { Binary::Sub };
                if self.bits(*carry).is_some_and(|k| k.low_u64() == 0) {
                    return self.binary(out, bin, *a, *b);
                }
                let bits = self.width(*a).bits();
                write!(out, "(")?;
                self.binary(out, bin, *a, *b)?;
                write!(out, " {} ", if add { "+" } else { "-" })?;
                if bits > 1 { write!(out, "zext{bits}(")?; }
                self.operand(out, *carry)?;
                if bits > 1 { write!(out, ")")?; }
                return write!(out, ")");
            }
            (Op::Adc | Op::Sbb | Op::Select, _) if self.compact() => {
                let name = if *op == Op::Adc { "adc" } else if *op == Op::Sbb { "sbb" } else { "select" };
                write!(out, "{name}<{}>(", self.width(results[0]))?;
                for (n, &arg) in args.iter().enumerate() {
                    if n != 0 { write!(out, ", ")?; }
                    self.inferred(out, arg)?;
                }
                return write!(out, ")");
            }
            (Op::Adc, _) => write!(out, "adc<{}>", self.width(results[0]))?,
            (Op::Sbb, _) => write!(out, "sbb<{}>", self.width(results[0]))?,
            (Op::Select, _) => write!(out, "select<{}>", self.width(results[0]))?,
            (Op::Extract { lo, width }, _) => write!(out, "extract<{lo}, {width}>")?,
            (Op::Concat, _) => write!(out, "concat<{}>", self.width(results[0]))?,
            (Op::ZExt(w), _) => write!(out, "zext{}", w.bits())?,
            (Op::SExt(w), _) => write!(out, "sext{}", w.bits())?,
            (Op::Trunc(w), _) => write!(out, "trunc{}", w.bits())?,
            (Op::LaneMap { lane, op }, _) => write!(out, "lane_map<{lane}, {}>", op.name())?,
            (Op::ByteSelect, _) => write!(out, "byte_select<{}>", self.width(results[0]))?,
            (Op::Fp(fp), _) if !self.opts.strict => {
                format_fp_op(out, *fp, self.meta)?;
                if self.compact() && !matches!(fp.kind, FpKind::FromInt { .. })
                    && !results.iter().any(|&r| self.f.expanded(r))
                {
                    write!(out, "(")?;
                    for (i, &id) in args.iter().enumerate() {
                        if i != 0 { write!(out, ", ")?; }
                        if i + 1 == args.len() { self.inferred(out, id)?; }
                        else { self.fp_operand(out, id, fp.format)?; }
                    }
                    return write!(out, ")");
                }
            }
            (Op::Fp(_) | Op::Observe(_), _) => {
                let op = Inst {
                    op: op.clone(),
                    args: Vec::new(),
                    results: Vec::new(),
                };
                write!(out, "{op}")?;
            }
            (Op::ReadInput(id, w), _) => write!(out, "read_input[{id}, {w}]")?,
            (Op::Havoc(w), _) => write!(out, "havoc<{w}>")?,
            (Op::Trap(reason), _) => write!(out, "trap[{reason}]")?,
            (Op::Barrier(reason), _) => write!(out, "barrier[{reason}]")?,
            (Op::DeviceRead(id, w), _) => write!(out, "device_read[{id}, {w}]")?,
            (Op::DeviceWrite(id, w), _) => write!(out, "device_write[{id}, {w}]")?,
            _ => unreachable!("verified L1 instruction"),
        }
        self.operands(out, args)
    }

    fn binary(&self, out: &mut impl Write, op: Binary, a: ExprId, b: ExprId) -> io::Result<()> {
        let operator = match op {
            Binary::Add => "+",
            Binary::Sub => "-",
            Binary::Mul => "*",
            Binary::And => "&",
            Binary::Or => "|",
            Binary::Xor => "^",
            Binary::Eq => "==",
            Binary::Ne => "!=",
            Binary::ULt | Binary::SLt => "<",
            Binary::ULe | Binary::SLe => "<=",
            Binary::Shl if !self.opts.strict => "<<",
            Binary::LShr if !self.opts.strict => ">>u",
            Binary::AShr if !self.opts.strict => ">>s",
            Binary::UDiv
            | Binary::SDiv
            | Binary::URem
            | Binary::SRem
            | Binary::Shl
            | Binary::LShr
            | Binary::AShr
            | Binary::Rol
            | Binary::Ror => {
                return write!(out, "{}<{}>(", op.name(), self.width(a))
                    .and_then(|()| self.inferred(out, a))
                    .and_then(|()| write!(out, ", "))
                    .and_then(|()| self.inferred(out, b))
                    .and_then(|()| write!(out, ")"));
            }
        };
        let width = self.width(a);
        if op == Binary::Add && !self.opts.strict {
            for (base, addend) in [(a, b), (b, a)] {
                if let Some(bits) = self.immediate(addend)
                    && let Some(magnitude) = negative_addend(bits)
                {
                    write!(out, "(")?;
                    self.operand(out, base)?;
                    write!(out, " - ")?;
                    self.literal(out, &magnitude, !self.compact())?;
                    return write!(out, ")");
                }
            }
        }
        if op.is_comparison() {
            if !self.opts.strict {
                write!(out, "(")?;
                self.comparison(out, a, operator, b, matches!(op, Binary::SLt | Binary::SLe))?;
                write!(out, ")")?;
                self.enum_comment(out, a, b)?;
                return Ok(());
            }
            let ty = if matches!(op, Binary::SLt | Binary::SLe) {
                's'
            } else {
                'u'
            };
            write!(out, "({ty}{}(", width.bits())?;
            self.operand(out, a)?;
            write!(out, ") {operator} {ty}{}(", width.bits())?;
            self.operand(out, b)?;
            write!(out, "))")?;
            self.enum_comment(out, a, b)?;
            return Ok(());
        }
        if self.opts.strict || self.width(b) != width {
            write!(out, "{width}")?;
        }
        let swap = !self.opts.strict && matches!(op, Binary::Add | Binary::Mul | Binary::And | Binary::Or | Binary::Xor)
            && self.immediate(a).is_some() && self.immediate(b).is_none();
        let (a, b) = if swap { (b, a) } else { (a, b) };
        write!(out, "(")?;
        self.operand(out, a)?;
        write!(out, " {operator} ")?;
        if self.width(b) == width { self.inferred(out, b)?; } else { self.operand(out, b)?; }
        write!(out, ")")?;
        if matches!(op, Binary::And | Binary::Or | Binary::Xor) {
            self.enum_comment(out, a, b)?;
        }
        Ok(())
    }

    pub(super) fn return_enum(&self, out: &mut impl Write, arg: ExprId) -> io::Result<()> {
        if let Some(bits) = self.bits(self.resolve(arg))
            && let Some((name, formatted)) = self
                .meta
                .return_enums
                .get(&(bits.low_u64(), bits.width().bits()))
        {
            write!(
                out,
                " /* {} (overlay: {}) */",
                note_text(formatted),
                note_text(name)
            )?;
        }
        Ok(())
    }

    fn enum_comment(&self, out: &mut impl Write, a: ExprId, b: ExprId) -> io::Result<()> {
        for id in [b, a] {
            if let Some(bits) = self.bits(self.resolve(id))
                && let Some((name, formatted)) =
                    self.meta.enums.get(&(bits.low_u64(), bits.width().bits()))
            {
                return write!(
                    out,
                    " /* {} (overlay: {}) */",
                    note_text(formatted),
                    note_text(name)
                );
            }
        }
        Ok(())
    }

    pub(super) fn comparison(
        &self, out: &mut impl Write, lhs: ExprId, op: &str, rhs: ExprId, signed: bool,
    ) -> io::Result<()> {
        let (lhs, rhs, op) = if self.immediate(lhs).is_some() && self.immediate(rhs).is_none() {
            (rhs, lhs, match op { "<" => ">", "<=" => ">=", ">" => "<", ">=" => "<=", _ => op })
        } else { (lhs, rhs, op) };
        let suffix = if matches!(op, "==" | "!=" | "&") { "" } else if signed { "s" } else { "u" };
        self.operand(out, lhs)?;
        write!(out, " {op}{suffix} ")?;
        self.inferred(out, rhs)
    }

    fn access_note(out: &mut impl Write, access: Access) -> io::Result<()> {
        if access.endian == Endian::Big || access.align != 1 {
            let order = if access.endian == Endian::Big { "be" } else { "le" };
            write!(out, " /* {order} align={} */", access.align)?;
        }
        Ok(())
    }

    fn memory(&self, out: &mut impl Write, site: Site, store: bool) -> io::Result<()> {
        let Recovery::Memory(view) = &self.recipe(site).recovery else {
            unreachable!("planned memory access")
        };
        let addr = view.address;
        let width = view.access.width;
        if let AddressForm::Indexed { index, address } = view.form && !self.captured(addr) {
            write!(out, "{}{}[{address:#x} + ", if store { "store" } else { "load" }, width.bits())?;
            self.operand(out, index)?;
            write!(out, "]")?;
        } else if let AddressForm::Local(offset) = view.form {
            if store {
                write!(out, "{width} ")?;
            }
            if let Some(name) = self.meta.resolved_locals.get(&offset) {
                write!(out, "{name}")?;
            } else {
                let displacement = offset.abs_diff(self.meta.local_anchor.unwrap_or(0));
                write!(out, "local_{displacement:x}")?;
            }
        } else if let AddressForm::Stack(offset) = view.form {
            if store {
                write!(out, "*({width}*)")?;
            } else {
                write!(out, "*")?;
            }
            if offset == 0 {
                write!(out, "(")?;
            }
            self.entry_stack(out, offset)?;
            if offset == 0 {
                write!(out, ")")?;
            }
        } else if let AddressForm::Field { base, offset } = view.form
            && (!self.captured(addr) || self.imported(addr) && self.imported_entry(base).is_some()
                && self.f.expression_name(addr).is_none() && self.f.display_hint(addr).is_none())
        {
            let field = view.field.as_ref().expect("planned field spelling");
            if let Some(alts) = &field.alternatives {
                write!(out, "*({width}*)(")?;
                self.object(out, base)?;
                if offset != 0 {
                    write!(
                        out,
                        " {} {:#x}",
                        if offset < 0 { "-" } else { "+" },
                        offset.unsigned_abs()
                    )?;
                }
                write!(
                    out,
                    ") /* {}:{width} ({}): {}; base=",
                    Offset(offset.into()),
                    field.evidence,
                    note_text(alts)
                )?;
                self.exact_value(out, base)?;
                write!(out, " */")?;
            } else {
                let compact =
                    !self.opts.verbose && matches!(field.evidence, "Retypd" | "indexed Retypd");
                if compact && store {
                    write!(out, "{width} ")?;
                }
                self.object(out, base)?;
                write!(out, "->{}", identifier(&field.name))?;
                if !compact {
                    write!(
                        out,
                        " /* {}:{width} ({})",
                        Offset(offset.into()),
                        field.evidence
                    )?;
                    if let Some(ty) = &field.ty {
                        write!(out, " ({})", note_text(ty))?;
                    }
                    write!(out, "; base=")?;
                    self.exact_value(out, base)?;
                    write!(out, " */")?;
                }
            }
        } else if !self.opts.strict
            && store
            && width == self.meta.pointer_width
            && let Some(reg) = self.entry_param(addr)
        {
            // Same width spelling as a local store. The entry parameter is
            // already typed; retain the access width, endianness and alignment.
            write!(out, "{width} *{}", self.entry_name(reg))?;
        } else if !self.opts.strict && !store {
            write!(out, "*")?;
            if self.entry_param(addr).is_some() {
                self.object(out, addr)?;
            } else if self.f.expressions[addr.0].value().is_some() && !self.folded(addr) {
                self.operand(out, addr)?;
            } else {
                write!(out, "(")?;
                self.operand(out, addr)?;
                write!(out, ")")?;
            }
        } else {
            write!(out, "*({width}*)(")?;
            self.operand(out, addr)?;
            write!(out, ")")?;
        }
        Self::access_note(out, view.access)?;
        if !self.opts.strict && self.opts.verbose
            && let Some(strided) = self.meta.strides.get(&site)
        {
            use ir_analysis::stride::{AddressArithmetic, IndexKind};
            write!(out, " /* byte-stride: ")?;
            match strided.arithmetic {
                AddressArithmetic::Native => {
                    write!(
                        out,
                        "base{}{:+}*",
                        Offset(i128::from(strided.offset)),
                        strided.stride
                    )?;
                }
                AddressArithmetic::SignExtended { word, .. } => {
                    write!(
                        out,
                        "sext_{word}(low_{word}(base){}{:+}*",
                        Offset(i128::from(strided.offset)),
                        strided.stride
                    )?;
                }
            }
            let fmt_val = |id: ValueId| -> io::Result<String> {
                let mut buf = Vec::new();
                if let Some(&expr) = self.meta.stride_ids.get(&id) {
                    self.extra_uses.during(ssa::Context::Note, || self.operand(&mut buf, expr))?;
                } else {
                    write!(buf, "%{}", id.0)?;
                }
                Ok(String::from_utf8(buf)
                    .map_err(io::Error::other)?
                    .replace("/*", "/ *")
                    .replace("*/", "* /"))
            };
            match strided.index_kind {
                IndexKind::Value => write!(out, "{}", fmt_val(strided.index)?)?,
                IndexKind::Iteration => write!(out, "k")?,
            }
            if let AddressArithmetic::SignExtended { outer_offset, .. } = strided.arithmetic {
                write!(out, ")")?;
                if outer_offset != 0 {
                    write!(out, "{}", Offset(i128::from(outer_offset)))?;
                }
            }
            if matches!(strided.index_kind, IndexKind::Iteration) {
                write!(out, "; k via phi %{}", strided.index.0)?;
            }
            if let Some((lo, hi)) = strided.count_bound {
                write!(out, "; index_bound=[{lo:#x}..={hi:#x}]")?;
            }
            if let Some(bound) = strided.symbolic_bound {
                use ir_analysis::value::Relation::*;
                let op = match bound.relation {
                    Ult => "<u",
                    Ule => "<=u",
                    Slt => "<s",
                    Sle => "<=s",
                    Eq => "=",
                    Ne => "!=",
                };
                write!(out, "; index {op} {}", fmt_val(bound.rhs)?)?;
            }
            write!(out, " */")?;
        }
        if !self.opts.strict
            && let Some(note) = &view.array_note
        {
            write!(out, " /* overlay-array: {} */", note_text(note))?;
        }
        Ok(())
    }

    fn entry_stack(&self, out: &mut impl Write, offset: i64) -> io::Result<()> {
        let abi = self.meta;
        let sp = abi.sp;
        if self.uniform_reg(sp, abi.pointer_width) {
            if offset == 0 {
                return write!(out, "entry_{}", self.reg(sp));
            }
            return write!(
                out,
                "(entry_{} {} {:#x})",
                self.reg(sp),
                if offset < 0 { "-" } else { "+" },
                offset.unsigned_abs()
            );
        }
        if offset == 0 {
            return write!(out, "entry_{}:{}", self.reg(sp), abi.pointer_width);
        }
        write!(
            out,
            "(entry_{}:{} {} {:#x}:{})",
            self.reg(sp),
            abi.pointer_width,
            if offset < 0 { "-" } else { "+" },
            offset.unsigned_abs(),
            abi.pointer_width
        )
    }

    pub(super) fn object(&self, out: &mut impl Write, base: ExprId) -> io::Result<()> {
        if let Some(reg) = self.entry_param(base) {
            write!(out, "{}", self.entry_name(reg))
        } else {
            self.operand(out, base)
        }
    }

    fn exact_value(&self, out: &mut impl Write, id: ExprId) -> io::Result<()> {
        match &self.f.expressions[id.0].kind {
            ExprKind::Value { id, .. } => write!(out, "%{}", id.0),
            ExprKind::Literal(bits) => write!(out, "{bits}:{}", bits.width()),
        }
    }

    pub(super) fn note_operand(&self, out: &mut impl Write, id: ExprId) -> io::Result<()> {
        let id = self.resolve(id);
        if let Some((bits, authority)) = self.proved(id) {
            return write!(
                out,
                "{bits}:{} (proved by sat-smt{})",
                bits.width(),
                note_text(&authority.suffix())
            );
        }
        // A captured register in a note is an independent typed witness, not
        // a use of the surrounding statement's compact register spelling.
        if self.folded(id)
            && let Some(row) = self.f.definition_recipe(id)
            && matches!(row.recovery, Recovery::Original)
            && let Some(Op::ReadReg(reg, width)) = self.f.operation(row.statement)
        {
            return write!(out, "{}:{width}", self.reg(*reg));
        }
        if self.folded(id)
            || self.f.expression_name(id).is_some()
            || self.f.display_hint(id).is_some()
            || self.f.expanded(id)
        {
            let mut buf = Vec::new();
            self.extra_uses.during(ssa::Context::Note, || self.operand(&mut buf, id))?;
            let text = std::str::from_utf8(&buf).map_err(io::Error::other)?;
            return out.write_all(text.replace("/*", "[").replace("*/", "]").as_bytes());
        }
        self.exact_value(out, id)
    }

    pub(super) fn operands(&self, out: &mut impl Write, args: &[ExprId]) -> io::Result<()> {
        write!(out, "(")?;
        for (i, &id) in args.iter().enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            self.operand(out, id)?;
        }
        write!(out, ")")
    }
}
