//! Stateless formatting of a verified, owned display program. Only annotation
//! deduplication and selection-local materializations live for one emission.
mod call;
mod expression;
mod flow;
mod metadata;
mod ssa;
mod trace;
mod visit;
mod window;

use super::ast::{Arena, Projection};
use super::{
    DecompFunc, ExprId, ExprKind, NodeKind, PlanDisposition, SummaryKind, Zoom,
    cfg::index,
    plan::PseudoPlan,
    schedule::{EdgeId, Policy, Recipe, Recovery},
};
use ir_core::{
    ast::*,
    provenance::{Address, Site},
    text::display_inst,
    verified::DefSite,
};
use ir_index::display::Offset;
pub(super) use metadata::Metadata;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    io::{self, Write},
};
pub(super) use visit::Event;
use visit::View;
use window::Window;

fn block(site: Site) -> BlockId {
    match site {
        Site::Inst(b, _) | Site::Term(b) => b,
    }
}

pub(super) fn visible(disposition: PlanDisposition) -> bool {
    matches!(
        disposition,
        PlanDisposition::Printed
            | PlanDisposition::PreservedFallback
            | PlanDisposition::Summarized(SummaryKind::FpStatusUpdate)
    )
}

fn edited<S, W>(f: &Arena<S, W>, site: Site) -> bool {
    let id = f.display.site(site).expect("site").statement;
    if f.node_comment(id).is_some() || f.node_comment(f.blocks[index(block(site))]).is_some() {
        return true;
    }
    let NodeKind::Statement {
        operands, results, ..
    } = &f.nodes[id.0].kind
    else {
        return false;
    };
    results
        .iter()
        .chain(operands)
        .any(|&e| f.expression_name(e).is_some() || f.display_hint(e).is_some() || f.expanded(e))
}

pub(super) fn function(out: &mut impl Write, plan: &PseudoPlan<'_>) -> io::Result<()> {
    let window = plan
        .opts
        .window
        .filter(|_| plan.opts.window_root.is_none_or(|r| r == plan.entry))
        .map(|w| window::select(plan, w))
        .transpose()?;
    if (plan.input.isa, plan.input.abi_name, plan.input.abi.name) == ("none", "none", "none") {
        listing(out, &super::lower::standalone(plan)?, window.as_ref())
    } else {
        listing(out, &super::lower::listing(plan)?, window.as_ref())
    }
}

fn listing<S, W>(out: &mut impl Write, f: &Arena<S, W>, window: Option<&Window>) -> io::Result<()> {
    let zoom = window.map(|w| f.project(&w.selection, w.owners.as_ref()));
    render(out, f, zoom.as_ref(), window)
}

impl Zoom<'_> {
    pub fn render(&self) -> String {
        text(self.function, Some(self))
    }
}

pub(super) fn text(f: &DecompFunc, zoom: Option<&Zoom<'_>>) -> String {
    let mut out = Vec::new();
    let collapsed = f.collapsed_projection(zoom);
    render(&mut out, f, collapsed.as_ref().or(zoom), None).expect("Vec write");
    String::from_utf8(out).expect("pseudocode is UTF-8")
}

struct Text<'a, S, W> {
    view: View<'a, S, W>,
    f: &'a Arena<S, W>,
    meta: &'a Metadata,
    opts: Policy,
    window: Option<&'a Window>,
    extra_uses: ssa::ExtraUses,
}

fn prepare<'a, S, W>(
    f: &'a Arena<S, W>,
    zoom: Option<&'a Projection<'a, S, W>>,
    window: Option<&'a Window>,
) -> Text<'a, S, W> {
    let mut text = Text {
        view: View::new(f, zoom, window.is_some_and(|w| w.owners.is_some())),
        f,
        meta: &f.metadata,
        opts: f.display.policy(),
        window,
        extra_uses: ssa::ExtraUses::default(),
    };
    text.materialize();
    text
}

// A revived test can open a switch even when no block of it was cut.
// JSON needs the same final layout, without running the text emitter.
pub(super) fn projected_view<'a, S, W>(
    f: &'a Arena<S, W>,
    zoom: Option<&'a Projection<'a, S, W>>,
) -> View<'a, S, W> {
    prepare(f, zoom, None).view
}

fn render<S, W>(
    out: &mut impl Write,
    f: &Arena<S, W>,
    zoom: Option<&Projection<'_, S, W>>,
    window: Option<&Window>,
) -> io::Result<()> {
    out.write_all(f.preamble.as_bytes())?;
    // The report preamble already included discovery diagnostics (including
    // peers). Only the schedule knows about unmodeled, unsourced L1 traps.
    let unsourced = f.display.diagnostics().iter().filter(|d| {
        d.kind == ir_analysis::discover::DiagnosticKind::UnsupportedInstruction
            && d.target.is_none() && !f.diagnostics().contains(d)
    });
    super::write_diagnostics(
        out,
        unsourced,
        true,
        false,
        "",
    )?;
    f.write_annotations(out)?;
    let text = prepare(f, zoom, window);
    let mut state = State::default();
    if text.compact() && !f.display.pcs.is_empty() {
        // Choose coordinates once per function, not per projection. Count
        // source instructions rather than all of one instruction's effects.
        let entry = text.meta.entry;
        let cost = format!("; PCs relative to {:#x}, ctx{}", entry.pc, entry.context.0).len();
        let digits = |v: u64| (64 - v.leading_zeros()).div_ceil(4).max(1) as isize;
        let mut saved = 0;
        for group in f.display.pcs.chunk_by(|a, b| a == b) {
            let addr = group[0];
            if addr.context == entry.context && let Some(delta) = addr.pc.checked_sub(entry.pc)
                && delta <= 0x100_000
            {
                saved += digits(addr.pc) - digits(delta) - 1;
                if saved > cost as isize {
                    state.pc_base = Some((entry.pc, entry.context));
                    break;
                }
            }
        }
    }
    if !text.opts.strict && (cfg!(debug_assertions) || zoom.is_some()) {
        // A cut needs its displayed dependencies before writing the header.
        // Debug builds also check full views against the final emitted text.
        let mut body = Vec::new();
        text.body(&mut body, &mut state)?;
        let imports = ssa::check(&text, &body)?;
        text.header(out, &mut state, &imports)?;
        out.write_all(&body)?;
    } else {
        text.header(out, &mut state, zoom.map_or(&[], |z| z.external_defs()))?;
        text.body(out, &mut state)?;
    }
    text.elided_notes(out, &mut state)?;
    writeln!(out, "}}")
}

#[derive(Default)]
struct State {
    noted_sites: HashSet<Address>,
    trace_sites: HashSet<Address>,
    statement_sites: HashSet<Address>,
    pc_base: Option<(u64, ContextId)>,
    skipped: usize,
    while_prelude: bool,
}

impl State {
    fn relative_pc(&self, addr: Address) -> Option<u64> {
        let (base_pc, base_ctx) = self.pc_base?;
        if addr.context != base_ctx {
            return None;
        }
        let delta = addr.pc.checked_sub(base_pc)?;
        (delta <= 0x100_000).then_some(delta)
    }
}

impl<S, W> Text<'_, S, W> {
    fn compact(&self) -> bool {
        !self.opts.strict && !self.opts.verbose
    }
    fn uniform_reg(&self, reg: RegId, width: Width) -> bool {
        self.meta.uniform_regs.get(&reg) == Some(&width)
    }
    fn reg(&self, reg: RegId) -> Cow<'static, str> {
        self.meta.regs.get(&reg).map_or_else(
            || Cow::Owned(format!("r#{}", reg.0)),
            |name| Cow::Borrowed(*name),
        )
    }
    fn entry_name(&self, reg: RegId) -> metadata::EntryName<'_> {
        self.meta.entry_aliases.get(&reg).map_or_else(
            || metadata::EntryName::Register(self.reg(reg)),
            |name| metadata::EntryName::Alias(Cow::Borrowed(name)),
        )
    }
    fn header(&self, out: &mut impl Write, state: &mut State, imports: &[ExprId]) -> io::Result<()> {
        let f = self.f;
        let meta = self.meta;
        write!(out, "fn {}(", identifier(f.name()))?;
        let NodeKind::Function { parameters, .. } = &f.nodes[f.root.0].kind else {
            unreachable!()
        };
        self.bindings(out, parameters.iter().copied())?;
        if !self.opts.strict {
            let mut separator = if parameters.is_empty() { "" } else { ", " };
            for &(reg, width) in &meta.signature {
                write!(out, "{separator}{}: ", self.entry_name(reg))?;
                if let Some(width) = width {
                    write!(out, "{width}")?;
                } else {
                    write!(out, "?")?;
                }
                separator = ", ";
            }
            if meta.open {
                write!(out, "{separator}...")?;
            }
        }
        write!(out, ")")?;
        let body = f.body().function();
        if !body.returns.is_empty() {
            write!(out, " -> (")?;
            for (i, width) in body.returns.iter().enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{width}")?;
            }
            write!(out, ")")?;
        }
        write!(
            out,
            " {{ // @{:#x} (ctx {})",
            meta.entry.pc, meta.entry.context.0
        )?;
        if meta.entry_trace {
            self.runtime_notes(out, state, f.body().address())?;
        }
        if !self.opts.strict {
            write!(
                out,
                "; witnessed {} register inputs; {}arity unproved",
                meta.abi,
                if meta.open { "open entry, " } else { "" }
            )?;
            if meta.entry_stack {
                write!(
                    out,
                    "; entry_{} is the immutable entry stack pointer",
                    self.reg(meta.sp)
                )?;
            }
            if let Some((base_pc, base_ctx)) = state.pc_base {
                write!(out, "; PCs relative to {base_pc:#x}, ctx{}", base_ctx.0)?;
            }
        }
        writeln!(out)?;
        out.write_all(meta.notes.as_bytes())?;
        for &(policy, tag) in &meta.fp_policies {
            if tag == "FP0" {
                writeln!(
                    out,
                    "  // {tag} (default on unlabeled fp ops): {}",
                    fp_policy_text(policy)
                )?;
            } else {
                writeln!(out, "  // {tag}: {}", fp_policy_text(policy))?;
            }
        }
        let bounded = f.facts.as_deref().filter(|_| self.compact())
            .and_then(|p| p.authority.run).map(super::ProofRun::label);
        if let (Some(proofs), Some(run)) = (f.facts.as_deref(), bounded) {
            let authority = proofs.effective_authority();
            let coverage = match authority.completeness {
                super::ProofCompleteness::Complete => "complete",
                super::ProofCompleteness::Partial => "partial",
                super::ProofCompleteness::Unknown => "unknown",
            };
            write!(out, "  // SMT: run {run}; coverage {coverage}")?;
            match authority.validity {
                super::ProofValidity::Conditional => write!(out, "; conditional: {}", note_text(&authority.premises.join(", ")))?,
                super::ProofValidity::Unverified => write!(out, "; unverified")?,
                super::ProofValidity::Valid => {}
            }
            let n = proofs.branches.len();
            writeln!(out, "; {n} {} pruned", if n == 1 { "branch" } else { "branches" })?;
            for note in &proofs.branches {
                if let Some((site, _)) = note.split_once(" (UNSAT under ") {
                    writeln!(out, "  // {} (UNSAT)", note_text(site))?;
                } else {
                    writeln!(out, "  // {}", note_text(note))?;
                }
            }
        } else if let Some(proofs) = f.facts.as_deref() {
            if let Some(scope) = &proofs.authority.scope {
                writeln!(out, "  // proof scope: {}", note_text(scope))?;
            }
            if !proofs.authority.premises.is_empty() {
                writeln!(
                    out,
                    "  // proof premises: {}",
                    note_text(&proofs.authority.premises.join(", "))
                )?;
            }
            let suffix = proofs.authority.suffix();
            for note in &proofs.branches {
                writeln!(out, "  // {}{}", note_text(note), note_text(&suffix))?;
            }
        }
        use super::{BranchArm, ProofStatus};
        match f.proof_status() {
            ProofStatus::Incomplete { reason } => {
                if !f.strict && bounded.is_none() {
                    writeln!(out, "  // proof incomplete: {}", note_text(reason))?;
                }
            }
            ProofStatus::Disproven(witness) => {
                let arm = match witness.arm() {
                    BranchArm::Then => "then",
                    BranchArm::Else => "else",
                };
                writeln!(
                    out,
                    "  // proof Disproven: replay reached the entry {arm} arm"
                )?;
            }
            ProofStatus::Unattempted | ProofStatus::Proved | ProofStatus::Conditional { .. } => {}
        }
        for &id in f.presentation.comments.keys() {
            if let Some(comment) = f.node_comment(id) {
                match &f.nodes[id.0].kind {
                    NodeKind::Loop { header, .. } => {
                        writeln!(out, "  // loop bb{}: {}", header.0, note_text(comment))?
                    }
                    NodeKind::Labels { entries } => {
                        write!(out, "  // labels")?;
                        for b in entries {
                            write!(out, " bb{}", b.0)?;
                        }
                        writeln!(out, ": {}", note_text(comment))?;
                    }
                    NodeKind::Function { .. }
                    | NodeKind::Block { .. }
                    | NodeKind::Statement { .. }
                    | NodeKind::Transfer { .. } => {}
                }
            }
        }
        if let Some(w) = self.window {
            out.write_all(&w.notes)?;
        }
        if let Some(z) = self.view.zoom {
            if let Some(summary) = z.omitted() {
                writeln!(
                    out,
                    "  // omitted {} blocks, {} sites; entry_omitted={}",
                    summary.blocks, summary.sites, z.entry_omitted
                )?;
                if !self.opts.strict && summary.boundary.iter().any(|cut| !cut.edge.bindings.is_empty()) {
                    writeln!(out, "  // Raw L1 boundary bindings; displayed edges substitute aliases and folded values.")?;
                }
                for cut in &summary.boundary {
                    write!(
                        out,
                        "  // boundary bb{}[{}] -> bb{}(",
                        cut.from.0, cut.ordinal, cut.edge.target.0
                    )?;
                    let params = self.view.parameters(cut.edge.target);
                    for (i, bind) in cut.edge.bindings.iter().enumerate() {
                        if i != 0 {
                            write!(out, ", ")?;
                        }
                        self.name(out, params[i])?;
                        write!(out, " := ")?;
                        self.name(out, bind.argument)?;
                    }
                    writeln!(out, ")")?;
                }
            }
            if !imports.is_empty() {
                write!(out, "  // external defs: ")?;
                self.bindings(out, imports.iter().copied())?;
                writeln!(out)?;
            }
            if self.window.is_some() && z.omitted().is_some() {
                for &id in &z.blocks {
                    let NodeKind::Block { block: b, .. } = f.nodes[id.0].kind else {
                        unreachable!()
                    };
                    for (what, neighbors) in [
                        ("incoming", &f.predecessors[index(b)][..]),
                        ("outgoing", &[][..]),
                    ] {
                        let outgoing = f
                            .display
                            .outgoing(b)
                            .expect("block")
                            .iter()
                            .filter(|_| what == "outgoing")
                            .map(|&id| f.edge(id).expect("edge").target);
                        let mut count = 0;
                        for other in neighbors
                            .iter()
                            .copied()
                            .chain(outgoing)
                            .filter(|&b| !self.view.selected(b))
                        {
                            if count == 0 {
                                write!(out, "  // omitted {what}: ")?;
                            } else {
                                write!(out, ", ")?;
                            }
                            write!(out, "bb{}", other.0)?;
                            if let Some(pc) =
                                block_entry_pc(Some(f.body().provenance()), index(other))
                            {
                                write!(out, " @ {pc:#x}")?;
                            }
                            count += 1;
                        }
                        if count != 0 {
                            writeln!(out)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

fn fp_policy_text(policy: FpPolicy) -> String {
    if policy == FpPolicy::default() {
        return "ieee".to_string();
    }
    let toggle = |enabled| if enabled { "on" } else { "off" };
    let nan = match policy.nan {
        NanPolicy::First => "first",
        NanPolicy::FirstNegative => "first_negative",
        NanPolicy::Canonical => "canonical",
    };
    let tininess = match policy.tininess {
        Tininess::Before => "before",
        Tininess::After => "after",
    };
    format!(
        "daz={}, ftz={}, nan={nan}, tininess={tininess}, trap_subnormal={}",
        toggle(policy.daz),
        toggle(policy.ftz),
        toggle(policy.trap_subnormal)
    )
}

fn fp_format_text(format: FpFormat) -> &'static str {
    match format {
        FpFormat::F32 => "f32",
        FpFormat::F64 => "f64",
    }
}

fn format_fp_op(out: &mut impl Write, inst: FpInst, meta: &Metadata) -> io::Result<()> {
    let format = fp_format_text(inst.format);
    let signedness = |signed| if signed { "signed" } else { "unsigned" };
    match inst.kind {
        FpKind::Add => write!(out, "fadd[{format}")?,
        FpKind::Sub => write!(out, "fsub[{format}")?,
        FpKind::Mul => write!(out, "fmul[{format}")?,
        FpKind::Div => write!(out, "fdiv[{format}")?,
        FpKind::Sqrt => write!(out, "fsqrt[{format}")?,
        FpKind::Fma => write!(out, "ffma[{format}")?,
        FpKind::Eq => write!(out, "feq[{format}")?,
        FpKind::Lt => write!(out, "flt[{format}")?,
        FpKind::Le => write!(out, "fle[{format}")?,
        FpKind::Unordered => write!(out, "funordered[{format}")?,
        FpKind::ToInt { width, signed } => {
            write!(out, "ftoi[{format}, {}, {width}", signedness(signed))?
        }
        FpKind::FromInt { width, signed } => {
            write!(out, "itof[{}, {width}, {format}", signedness(signed))?
        }
        FpKind::Convert(dst) => write!(out, "fconvert[{format}, {}", fp_format_text(dst))?,
    }
    match meta
        .fp_policies
        .iter()
        .find(|(p, _)| *p == inst.policy)
        .map(|(_, tag)| *tag)
    {
        Some("FP0") => {}
        Some(tag) => write!(out, ", {tag}")?,
        None => write!(out, ", {}", fp_policy_text(inst.policy))?,
    }
    write!(out, "]")
}

fn negative_addend(bits: &Bits) -> Option<Bits> {
    let width = bits.width();
    let top = width.bits() - 1;
    if let Some(value) = bits.as_biguint() {
        let sign = Bits::one_hot(width, top)?;
        let sign = sign.as_biguint()?;
        (value > sign).then(|| Bits::from_biguint(width, (sign << 1usize) - value))
    } else {
        (bits.low_u64() > 1u64 << top).then(|| Bits::from_u64(width, bits.low_u64().wrapping_neg()))
    }
}

pub(super) fn field_name(prefix: &str, offset: i64) -> String {
    format!(
        "{prefix}_{}{:x}",
        if offset < 0 { "m" } else { "" },
        offset.unsigned_abs()
    )
}

fn write_site_notes(
    out: &mut impl Write,
    (note, utf16): (Option<&str>, Option<&str>),
) -> io::Result<()> {
    if let Some(note) = note {
        write!(out, " [{}]", note_text(note))?;
    }
    if let Some(text) = utf16 {
        write!(out, " [UTF-16LE: {}]", note_text(text))?;
    }
    Ok(())
}

fn indent(out: &mut impl Write, depth: usize) -> io::Result<()> {
    for _ in 0..depth {
        write!(out, "  ")?;
    }
    Ok(())
}

fn block_entry_pc(
    provenance: Option<&ir_core::provenance::Provenance>,
    block: usize,
) -> Option<u64> {
    let prov = provenance?;
    let id = BlockId(block as u32);
    prov.get(&Site::Inst(id, 0))
        .or_else(|| prov.get(&Site::Term(id)))
        .and_then(|bundle| bundle.first())
        .map(|src| src.address.pc)
}

pub(super) fn note_text(text: &str) -> Cow<'_, str> {
    if !text.contains("*/") && !text.chars().any(char::is_control) {
        return Cow::Borrowed(text);
    }
    let mut escaped = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c.is_control() {
            escaped.extend(c.escape_debug());
        } else {
            escaped.push(c);
            if c == '*' && chars.peek() == Some(&'/') {
                escaped.push(' ');
            }
        }
    }
    Cow::Owned(escaped)
}

pub(super) fn simple_identifier(part: &str) -> bool {
    part.as_bytes()
        .first()
        .is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
        && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

pub(super) fn identifier(name: &str) -> Cow<'_, str> {
    if name.split("::").all(simple_identifier) {
        Cow::Borrowed(name)
    } else {
        Cow::Owned(format!("{:?}", note_text(name)))
    }
}
