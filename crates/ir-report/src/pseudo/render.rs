use super::{
    PresentationOverlay, PseudoOptions, calls,
    cfg::{Cfg, index},
    facts::{
        Def, FlagObservations, Values, elide_producers, entry_read, flag_writes, register_unchanged,
        term_operands, unchanged_between, value,
    },
    mechanics::{Mechanics, ReturnValue, call_preserves},
    predicate::{Guard, Match, Predicate},
};
use crate::dossier::Input;
use ir_analysis::effects::Effects;
use ir_core::{
    ast::*,
    provenance::{Address, Provenance, Site},
    text::display_inst,
};
use ir_index::display::Offset;
use ir_passes::ReadOnlyImage;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet, HashMap},
    io::{self, Write},
};

type GuardEdges<'a> = (Guard<'a>, &'a Edge, &'a Edge, Option<usize>);

struct FieldLabel<'a> {
    name: Cow<'a, str>,
    ty: Option<&'a str>,
    evidence: &'static str,
}

pub(super) struct Dispatch<'a> {
    base: &'a Operand,
    vptr: Option<i64>,
    offset: i64,
    field: Option<FieldLabel<'a>>,
    pub inline: bool,
}

pub(super) struct Listing<'a, 'i, 'o> {
    pub input: &'a Input<'i>,
    pub entry: Address,
    pub opts: &'a PseudoOptions,
    pub overlay: Option<&'o dyn PresentationOverlay>,
    pub provenance: Option<&'i Provenance>,
    pub effects: &'a BTreeMap<Address, Effects>,
    image: &'a ReadOnlyImage<'i>,
    body: &'a Function,
    cfg: &'a Cfg,
    values: &'a Values<'a>,
    dead: Vec<Vec<bool>>,
    folded: HashMap<ValueId, u8>,
    uses: HashMap<ValueId, (Site, usize)>,
    comparisons: Vec<Option<Predicate<'a>>>,
    guards: Vec<Option<GuardEdges<'a>>>,
    mechanics: Mechanics<'a>,
    rendered: Vec<Vec<&'a Operand>>,
}

#[allow(
    clippy::too_many_arguments,
    reason = "borrowed report inputs and the selected body"
)]
pub(super) fn function<'i>(
    out: &mut impl Write,
    input: &Input<'i>,
    entry: Address,
    body: &Function,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
    image: &ReadOnlyImage<'i>,
    effects: &BTreeMap<Address, Effects>,
    observations: FlagObservations<'_>,
) -> io::Result<()> {
    let cfg = Cfg::new(body);
    let values = Values::new(body);
    let matcher = Match {
        values: &values,
        body,
        cfg: &cfg,
        input,
        entry,
    };
    let guards: Vec<_> = (0..body.blocks.len())
        .map(|n| (!opts.strict).then(|| matcher.guard(n)).flatten())
        .collect();
    let mut hidden = vec![false; body.blocks.len()];
    for (_, trap, _, _) in guards.iter().flatten() { hidden[index(trap.block)] = true; }
    let mut dead = if opts.strict {
        body.blocks.iter().map(|b| vec![false; b.insts.len()]).collect()
    } else {
        flag_writes(body, input, &cfg, effects, entry, observations, &hidden)
    };
    let elided = !opts.strict && body.blocks.iter().enumerate().any(|(n, block)| {
        !hidden[n] && block.insts.iter().zip(&dead[n]).any(|(i, &dead)| dead && matches!(i.op, Op::WriteReg(..)))
    });
    let comparisons: Vec<_> = body.blocks.iter().zip(&guards).map(|(b, guard)| {
        if !opts.strict && guard.is_none() && let Term::BranchIf { cond, .. } = &b.term {
            matcher.predicate(cond)
        } else { None }
    }).collect();
    let mechanics = if opts.strict {
        Mechanics::default()
    } else {
        Mechanics::plan(input, entry, body, &cfg, &values, &mut dead, observations.reads.observes_host(entry))
    };
    let rendered = if opts.strict { Vec::new() } else {
        body.blocks.iter().enumerate().map(|(n, b)| {
            let mut args = Vec::new();
            if hidden[n] { return args; }
            if let Some((guard, _, go, _)) = guards[n] {
                match guard {
                    Guard::Alignment { ptr, proved: false, .. } | Guard::Mxcsr(ptr) => args.push(ptr),
                    Guard::Fault { cond, .. } => args.push(cond),
                    Guard::Alignment { proved: true, .. } => {}
                }
                args.extend(&go.args);
            } else if let Some(ret) = &mechanics.returns[n] {
                args.extend(ret.iter().filter_map(|r| r.operand()));
            } else if let Some(p) = comparisons[n] {
                args.extend([p.lhs, p.rhs]);
                args.extend(b.term.edges().flat_map(|edge| &edge.args));
            } else {
                args.extend(term_operands(&b.term));
            }
            if let Some((base, _)) = mechanics.call_stack[n] { args.push(base); }
            args
        }).collect()
    };
    if !opts.strict {
        elide_producers(body, &values, &mut dead, &rendered, |def| {
            mechanics.reads.contains(&def.site) || matches!(def.inst.op, Op::ReadReg(..))
        });
    }
    let mut listing = Listing {
        input,
        entry,
        opts,
        overlay,
        image,
        body,
        cfg: &cfg,
        values: &values,
        dead,
        folded: HashMap::new(),
        uses: HashMap::new(),
        comparisons,
        guards,
        provenance: input.provenance.get(&entry),
        effects,
        mechanics,
        rendered,
    };
    if !opts.strict {
        listing.fold();
    }
    listing.header(out, elided)?;
    let mut emitted = vec![false; body.blocks.len()];
    for (n, &guard) in listing.guards.iter().enumerate() {
        if let Some((kind, trap, _, resumes)) = guard {
            emitted[index(trap.block)] = true;
            if let Guard::Alignment {
                bytes,
                proved: true,
                ..
            } = kind
            {
                write!(
                    out,
                    "  // proved: {bytes}B stack alignment under {} frame",
                    input.abi_name
                )?;
                listing.guard_trace(out, n, trap, resumes, true)?;
                writeln!(out)?;
            }
        }
    }
    for n in 0..body.blocks.len() {
        if emitted[n] {
            continue;
        }
        if !opts.strict && listing.loop_at(out, n, &mut emitted)? {
            continue;
        }
        listing.block(out, n, 1)?;
        emitted[n] = true;
        let mut n = n;
        if !opts.verbose {
            while let Some(guard @ (_, _, go, _)) = listing.guards[n] {
                let next = index(go.block);
                if emitted[next] || cfg.pred[next].as_slice() != [n] || !go.args.is_empty() { break; }
                listing.render_guard(out, n, 2, guard)?;
                listing.instructions(out, next, 2)?;
                emitted[next] = true;
                n = next;
            }
        }
        if !opts.strict
            && (listing.switch(out, n, &mut emitted)? || listing.if_at(out, n, &mut emitted)?)
        {
            continue;
        }
        listing.term(out, n, 2)?;
    }
    writeln!(out, "}}")
}

impl Listing<'_, '_, '_> {
    fn fold(&mut self) {
        let mut note_use = |arg: &Operand, site| {
            if let Some(id) = value(arg) {
                self.uses
                    .entry(id)
                    .and_modify(|(_, c)| *c += 1)
                    .or_insert((site, 1));
            }
        };
        for (n, b) in self.body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            for (i, inst) in b.insts.iter().enumerate() {
                if !self.dead[n][i] {
                    inst.args
                        .iter()
                        .for_each(|arg| note_use(arg, Site::Inst(id, i)));
                }
            }
            let site = Site::Term(id);
            for arg in &self.rendered[n] { note_use(arg, site); }
        }
        for (n, b) in self.body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            for (i, inst) in b.insts.iter().enumerate() {
                let Some(result) = inst.results.first() else { continue; };
                let carry = self.simple_carry(inst);
                let param = matches!(inst.op, Op::ReadReg(..)) && self.param_origin(inst, Site::Inst(id, i)).is_some();
                if self.dead[n][i] || (!carry && (inst.results.len() != 1 || !(param || inst.op.is_total_pure()))) {
                    continue;
                }
                let depth = inst
                    .args
                    .iter()
                    .filter_map(|arg| self.folded.get(&value(arg)?))
                    .copied()
                    .max()
                    .unwrap_or(0);
                if depth >= 8 {
                    continue;
                }
                let can_fold = match self.uses.get(&result.id) {
                    Some((Site::Inst(block, user), 1)) => {
                        *block == id && !matches!(b.insts[*user].op, Op::Fp(_))
                    }
                    Some((Site::Term(block), 1)) => *block == id,
                    _ => false,
                };
                if can_fold {
                    self.folded.insert(result.id, depth + 1);
                }
            }
        }
        for (n, b) in self.body.blocks.iter().enumerate() {
            let block = BlockId(n as u32);
            for (i, inst) in b.insts.iter().enumerate() {
                let Op::ReadReg(reg, width) = inst.op else { continue; };
                let [result] = inst.results.as_slice() else { continue; };
                if width == Width::B1 || self.dead[n][i] || self.folded.contains_key(&result.id) { continue; }
                let site = Site::Inst(block, i);
                let mut next = result.id;
                let use_site = loop {
                    let Some(&(use_site, 1)) = self.uses.get(&next) else { break None; };
                    match use_site {
                        Site::Inst(bid, user) if bid == block && !matches!(b.insts[user].op, Op::Fp(_)) => {
                            if let Some(binding) = b.insts[user].results.first()
                                && self.folded.contains_key(&binding.id)
                            { next = binding.id; } else { break Some(use_site); }
                        }
                        Site::Term(bid) if bid == block => break Some(use_site),
                        Site::Inst(..) | Site::Term(_) => break None,
                    }
                };
                if use_site.is_some_and(|to| register_unchanged(self.input, self.body, self.cfg, site, to, reg)) {
                    self.folded.insert(result.id, 1);
                }
            }
        }
    }

    fn header(&self, out: &mut impl Write, elided: bool) -> io::Result<()> {
        write!(
            out,
            "fn {}(",
            calls::name(self.input, self.overlay, self.entry)
        )?;
        for (i, param) in self.body.params.iter().enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            write!(out, "{param}")?;
        }
        write!(out, ")")?;
        if !self.body.returns.is_empty() {
            write!(out, " -> (")?;
            for (i, width) in self.body.returns.iter().enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{width}")?;
            }
            write!(out, ")")?;
        }
        writeln!(
            out,
            " {{ // @{:#x} (ctx {})",
            self.entry.pc, self.entry.context.0
        )?;
        if let Some(comment) = self.overlay.and_then(|o| o.function_comment(self.entry)) {
            writeln!(out, "  // {}", note_text(comment))?;
        }
        if let Some(signature) = self.input.analysis.signatures.get(&self.entry) {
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
                    if let Some(alias) = self.param_label(&name, false)
                    {
                        write!(out, "={}", note_text(alias))?;
                    }
                }
                writeln!(out)?;
            }
        }
        if elided {
            writeln!(
                out,
                "  // ABI-dead flags elided (assumes ABI-conforming callers)"
            )?;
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
                    calls::name(self.input, self.overlay, target)
                )?;
            }
            if targets.len() > limit {
                write!(out, " … ({} more)", targets.len() - limit)?;
            }
            writeln!(out)?;
        }
        Ok(())
    }

    fn block(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        self.label(out, n, depth)?;
        self.instructions(out, n, depth + 1)
    }

    fn label(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        indent(out, depth)?;
        write!(out, "bb{n}")?;
        let params = &self.body.blocks[n].params;
        if !params.is_empty() {
            write!(out, "(")?;
            for (i, param) in params.iter().enumerate() {
                if i != 0 {
                    write!(out, ", ")?;
                }
                write!(out, "{param}")?;
            }
            write!(out, ")")?;
        }
        writeln!(out, ":")
    }

    fn instructions(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        for (i, inst) in self.body.blocks[n].insts.iter().enumerate() {
            if !self.visible(n, i, inst) {
                continue;
            }
            let site = Site::Inst(BlockId(n as u32), i);
            indent(out, depth)?;
            if self.opts.strict && !matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_))
                || matches!(inst.op, Op::Fp(_))
            {
                write!(
                    out,
                    "{};",
                    display_inst(inst, self.input.supplements.reg_names)
                )?;
            } else {
                let result_len = if self.simple_carry(inst) { 1 } else { inst.results.len() };
                for (i, result) in inst.results[..result_len].iter().enumerate() {
                    if i != 0 {
                        write!(out, ", ")?;
                    }
                    write!(out, "{result}")?;
                }
                if !inst.results.is_empty() {
                    write!(out, " = ")?;
                }
                self.expression(out, inst, Some(site))?;
                write!(out, ";")?;
            }
            self.trace(out, site, false)?;
            writeln!(out)?;
        }
        Ok(())
    }

    fn visible(&self, n: usize, i: usize, inst: &Inst) -> bool {
        !self.dead[n][i]
            && !inst
                .results
                .first()
                .is_some_and(|b| self.folded.contains_key(&b.id))
    }

    pub fn reg(&self, reg: RegId) -> Cow<'static, str> {
        self.input
            .supplements
            .reg_names
            .and_then(|names| names(reg))
            .map_or_else(|| Cow::Owned(format!("r#{}", reg.0)), Cow::Borrowed)
    }

    pub fn operand(&self, out: &mut impl Write, arg: &Operand, address: bool) -> io::Result<()> {
        match arg {
            Operand::Imm(bits) => self.literal(out, bits, address),
            Operand::Value(id) if self.folded.contains_key(id) => {
                let def = self.values.def(arg).expect("a folded SSA definition");
                if let Op::Const(bits) = &def.inst.op {
                    self.literal(out, bits, address)
                } else {
                    self.expression(out, def.inst, Some(def.site))
                }
            }
            Operand::Value(id) => write!(out, "%{}", id.0),
        }
    }

    fn literal(&self, out: &mut impl Write, bits: &Bits, address: bool) -> io::Result<()> {
        if bits.width().bits() <= 64 {
            let addr = bits.low_u64();
            if !self.opts.strict
                && (address
                    || self.has_address_label(addr)
                    || self
                        .overlay
                        .is_some_and(|o| o.image_preview(addr).is_some()))
            {
                self.address(out, addr)?;
            } else {
                write!(out, "{addr:#x}")?;
            }
        } else if let Some(num) = bits.as_biguint() {
            write!(out, "0x{num:x}")?;
        }
        write!(out, ":{}", bits.width())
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
        let ranges = self.image.ranges();
        let (base, bytes) = ranges[ranges
            .partition_point(|&(base, _)| base <= addr)
            .checked_sub(1)?];
        let tail = bytes.get(usize::try_from(addr - base).ok()?..)?;
        let end = tail.iter().take(81).position(|&b| b == 0)?;
        let text = std::str::from_utf8(&tail[..end]).ok()?;
        (end >= 3 && text.chars().all(|c| !c.is_control())).then_some(text)
    }

    fn simple_carry(&self, inst: &Inst) -> bool {
        !self.opts.strict && matches!(inst.op, Op::Adc | Op::Sbb)
            && self.values.small(&inst.args[2]) == Some(0)
            && inst.results[1..].iter().all(|b| !self.uses.contains_key(&b.id))
    }

    fn expression(&self, out: &mut impl Write, inst: &Inst, site: Option<Site>) -> io::Result<()> {
        let args = inst.args.as_slice();
        match (&inst.op, args) {
            (Op::Const(bits), []) => return self.literal(out, bits, false),
            (Op::ReadReg(reg, width), []) => {
                if let Some(site) = site && !self.opts.strict && let Some(origin) = self.param_origin(inst, site) {
                    let name = self.reg(origin);
                    if let Some(label) = self.param_label(&name, false) {
                        return write!(out, "{}:{width}", identifier(label));
                    }
                    return write!(out, "entry_{name}:{width}");
                }
                let name = self.reg(*reg);
                if inst.results.first().is_some_and(|b| self.folded.contains_key(&b.id)) {
                    return write!(out, "{name}:{width}");
                }
                write!(out, "read_reg<{width}>({name})")?;
                if self.input.abi.is_arg_register(*reg)
                    && let Some(site) = site
                    && let Some(alias) = self.param_label(&name, false)
                    && entry_read(self.input, self.body, self.cfg, site, *reg)
                {
                    write!(out, " /* {} */", note_text(alias))?;
                }
                return Ok(());
            }
            (Op::WriteReg(reg, width), [arg]) => {
                write!(out, "{}:{width} = ", self.reg(*reg))?;
                return self.operand(out, arg, false);
            }
            (Op::ReadMem(access), [addr]) => return self.memory(out, *access, addr, site),
            (Op::WriteMem(access), [addr, data]) => {
                self.memory(out, *access, addr, site)?;
                write!(out, " = ")?;
                return self.operand(out, data, false);
            }
            (Op::Binary(op), [a, b]) => return self.binary(out, *op, a, b),
            (Op::Unary(op), [_]) => write!(out, "{}<{}>", op.name(), inst.results[0].width)?,
            (Op::Adc | Op::Sbb, [a, b, _]) if self.simple_carry(inst) => {
                return self.binary(out, if inst.op == Op::Adc { Binary::Add } else { Binary::Sub }, a, b);
            }
            (Op::Adc, _) => write!(out, "adc<{}>", inst.results[0].width)?,
            (Op::Sbb, _) => write!(out, "sbb<{}>", inst.results[0].width)?,
            (Op::Select, _) => write!(out, "select<{}>", inst.results[0].width)?,
            (Op::Extract { lo, width }, _) => write!(out, "extract<{lo}, {width}>")?,
            (Op::Concat, _) => write!(out, "concat<{}>", inst.results[0].width)?,
            (Op::ZExt(w), _) => write!(out, "zext{}", w.bits())?,
            (Op::SExt(w), _) => write!(out, "sext{}", w.bits())?,
            (Op::Trunc(w), _) => write!(out, "trunc{}", w.bits())?,
            (Op::LaneMap { lane, op }, _) => write!(out, "lane_map<{lane}, {}>", op.name())?,
            (Op::ByteSelect, _) => write!(out, "byte_select<{}>", inst.results[0].width)?,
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

    fn binary(&self, out: &mut impl Write, op: Binary, a: &Operand, b: &Operand) -> io::Result<()> {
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
            Binary::UDiv
            | Binary::SDiv
            | Binary::URem
            | Binary::SRem
            | Binary::Shl
            | Binary::LShr
            | Binary::AShr
            | Binary::Rol
            | Binary::Ror => {
                write!(out, "{}<{}>(", op.name(), self.values.width(a))?;
                self.operand(out, a, false)?;
                write!(out, ", ")?;
                self.operand(out, b, false)?;
                return write!(out, ")");
            }
        };
        let width = self.values.width(a);
        if op.is_comparison() {
            let ty = if matches!(op, Binary::SLt | Binary::SLe) {
                's'
            } else {
                'u'
            };
            write!(out, "({ty}{}(", width.bits())?;
            self.operand(out, a, false)?;
            write!(out, ") {operator} {ty}{}(", width.bits())?;
            self.operand(out, b, false)?;
            return write!(out, "))");
        }
        write!(out, "{width}(")?;
        self.operand(out, a, false)?;
        write!(out, " {operator} ")?;
        self.operand(out, b, false)?;
        write!(out, ")")
    }

    fn memory(
        &self,
        out: &mut impl Write,
        access: Access,
        addr: &Operand,
        site: Option<Site>,
    ) -> io::Result<()> {
        let Access {
            width,
            endian,
            align,
        } = access;
        if !self.opts.strict
            && let Some((base, offset)) = self.values.base_offset(addr).or_else(|| {
                let reg = self.entry_param(addr)?;
                self.param_label(&self.reg(reg), true)?;
                Some((addr, 0))
            })
            && let Some(field) = self.field(base, offset)
        {
            self.object(out, base, site)?;
            write!(
                out,
                "->{} /* {}:{width} ({})",
                identifier(&field.name),
                Offset(offset.into()),
                field.evidence
            )?;
            if let Some(ty) = field.ty {
                write!(out, " ({})", note_text(ty))?;
            }
            write!(out, "; base=")?;
            self.exact_value(out, base)?;
            write!(out, " */")?;
        } else {
            write!(out, "*({width}*)(")?;
            self.operand(out, addr, true)?;
            write!(out, ")")?;
        }
        if endian == Endian::Big || align != 1 {
            write!(
                out,
                " /* {} align={align} */",
                if endian == Endian::Big { "be" } else { "le" }
            )?;
        }
        Ok(())
    }

    fn entry_param(&self, base: &Operand) -> Option<RegId> {
        if self.values.width(base) != self.input.abi.pointer_width { return None; }
        let Def { inst, site, .. } = self.values.def(base)?;
        self.param_origin(inst, site)
    }

    fn param_origin(&self, inst: &Inst, site: Site) -> Option<RegId> {
        let Op::ReadReg(reg, width) = inst.op else { return None; };
        let Site::Inst(block, end) = site else { return None; };
        self.reaching_param(block, end, reg, width, &mut 128)
    }

    fn reaching_param(&self, block: BlockId, end: usize, reg: RegId, width: Width, fuel: &mut usize) -> Option<RegId> {
        *fuel = fuel.checked_sub(1)?;
        let n = index(block);
        for inst in self.body.blocks[n].insts[..end].iter().rev() {
            if let Op::WriteReg(r, w) = inst.op && r == reg {
                if w != width { return None; }
                let Def { inst, site: Site::Inst(block, end), .. } = self.values.def(&inst.args[0])? else { return None; };
                let Op::ReadReg(source, w) = inst.op else { return None; };
                if w != width { return None; }
                return self.reaching_param(block, end, source, width, fuel);
            }
            if self.input.memory.register_effect(&inst.op) == ir_core::memory::RegisterEffect::Clobber {
                return None;
            }
        }
        let preds = &self.cfg.pred[n];
        if n == 0 { return (preds.is_empty() && self.input.abi.is_arg_register(reg)).then_some(reg); }
        let from = |&p: &usize, fuel: &mut usize| {
            let pred = &self.body.blocks[p];
            let id = BlockId(p as u32);
            if matches!(pred.term, Term::Call { .. }) && !call_preserves(self.input, self.entry, id, &pred.term, reg) {
                return None;
            }
            self.reaching_param(id, pred.insts.len(), reg, width, fuel)
        };
        let (first, rest) = preds.split_first()?;
        let origin = from(first, fuel)?;
        rest.iter().all(|p| from(p, fuel) == Some(origin)).then_some(origin)
    }

    fn field(&self, base: &Operand, offset: i64) -> Option<FieldLabel<'_>> {
        let reg = self.entry_param(base);
        let indexed_type = reg.and_then(|reg| {
            self.input
                .supplements
                .index?
                .summary(self.entry)?
                .input_types
                .get(&reg.0)
                .map(String::as_str)
        });
        if let Some(reg) = reg
            && let Some(overlay) = self.overlay
        {
            let name = self.reg(reg);
            let explicit = self.param_label(&name, true);
            let hint = explicit.or(indexed_type).unwrap_or(&name);
            if let Some((field, ty)) = overlay.struct_field(hint, offset) {
                return Some(FieldLabel {
                    name: field.into(),
                    ty,
                    evidence: "overlay",
                });
            }
            if explicit.is_some() {
                return Some(FieldLabel {
                    name: field_name("field", offset).into(),
                    ty: None,
                    evidence: "overlay type",
                });
            }
        }
        let inferred = value(base)
            .and_then(|id| self.input.analysis.values.get(&(self.entry, id)))
            .and_then(|node| self.input.analysis.types.get(node.0))
            .is_some_and(|t| {
                t.tags.contains(&ir_analysis::Tag::Pointer)
                    && t.fields().any(|(f, _)| f.offset == offset)
            });
        if inferred || indexed_type.is_some_and(|ty| ty.starts_with("ptr") && ty.contains(" -> S"))
        {
            return Some(FieldLabel {
                name: field_name("field", offset).into(),
                ty: None,
                evidence: if inferred { "Retypd" } else { "indexed Retypd" },
            });
        }
        None
    }

    fn register_current(&self, base: &Operand, use_site: Site) -> bool {
        let Some(def) = self.values.def(base) else {
            return true;
        };
        let Op::ReadReg(reg, _) = def.inst.op else {
            return true;
        };
        register_unchanged(self.input, self.body, self.cfg, def.site, use_site, reg)
    }

    fn object(&self, out: &mut impl Write, base: &Operand, site: Option<Site>) -> io::Result<()> {
        if let Some(reg) = self.entry_param(base) {
            let name = self.reg(reg);
            if let Some(label) = self.param_label(&name, false) {
                write!(out, "{}", identifier(label))
            } else if self.values.def(base).is_some_and(|def| matches!(def.inst.op, Op::ReadReg(r, _) if r == reg))
                && site.is_some_and(|site| self.register_current(base, site))
            {
                write!(out, "{name}")
            } else {
                write!(out, "entry_{name}")
            }
        } else {
            self.operand(out, base, false)
        }
    }

    fn param_label(&self, name: &str, ty: bool) -> Option<&str> {
        let overlay = self.overlay?;
        if ty { overlay.param_type(self.entry, name) } else { overlay.param_name(self.entry, name) }
    }

    fn exact_value(&self, out: &mut impl Write, base: &Operand) -> io::Result<()> {
        // Avoid nesting address-preview comments inside the spelling's annotation.
        if let Some(id) = value(base) {
            write!(out, "%{}", id.0)
        } else if let Operand::Imm(bits) = base {
            write!(out, "{bits}:{}", bits.width())
        } else {
            unreachable!()
        }
    }

    /// The captured loads remain separate L1 statements. Only use the direct
    /// field spelling when a reload at the call cannot pick a different target.
    pub fn dispatch<'a>(
        &'a self,
        target: &'a Operand,
        site: Site,
        slot: Option<ir_index::DispatchSlot>,
    ) -> Option<Dispatch<'a>> {
        if self.opts.strict {
            return None;
        }
        let (ptr, offset, load) = self.loaded_field(target)?;
        let unchanged = |from| {
            unchanged_between(
                self.body,
                self.cfg,
                from,
                site,
                |op| {
                    matches!(op, Op::WriteMem(_))
                        || self.input.memory.register_effect(op)
                            == ir_core::memory::RegisterEffect::Clobber
                },
                |_| true,
            )
        };
        if let Some((base, vptr, table_load)) = self.loaded_field(ptr)
            && slot.is_none_or(|s| s.offset == offset && s.vptr.is_none_or(|off| off == vptr))
        {
            return Some(Dispatch {
                base,
                vptr: Some(vptr),
                offset,
                field: None,
                inline: unchanged(table_load) && self.register_current(base, site),
            });
        }
        let field = self.field(ptr, offset)?;
        Some(Dispatch {
            base: ptr,
            vptr: None,
            offset,
            field: Some(field),
            inline: unchanged(load) && self.register_current(ptr, site),
        })
    }

    pub fn call_stack(&self, out: &mut impl Write, n: usize) -> io::Result<()> {
        if let Some((base, offset)) = self.mechanics.call_stack.get(n).copied().flatten() {
            let abi = self.input.abi;
            write!(out, "{}:{} = ", self.reg(abi.stack_pointer), abi.pointer_width)?;
            self.operand(out, base, false)?;
            if offset != 0 {
                write!(out, " {} {:#x}:{}", if offset < 0 { "-" } else { "+" }, offset.unsigned_abs(), abi.pointer_width)?;
            }
            write!(out, "; ")?;
        }
        Ok(())
    }

    pub fn dispatch_name(
        &self,
        out: &mut impl Write,
        dispatch: &Dispatch<'_>,
        site: Site,
    ) -> io::Result<()> {
        if dispatch.inline || self.entry_param(dispatch.base).is_some() {
            self.object(out, dispatch.base, Some(site))?;
        } else {
            self.exact_value(out, dispatch.base)?;
        }
        if let Some(vptr) = dispatch.vptr {
            if vptr == 0 {
                write!(out, "->vtable")?;
            } else {
                write!(out, "->{}", field_name("vtable", vptr))?;
            }
            write!(out, "->{}", field_name("slot", dispatch.offset))
        } else {
            let field = dispatch.field.as_ref().expect("a one-level dispatch field");
            write!(out, "->{}", identifier(&field.name))
        }
    }

    pub fn dispatch_details(
        &self,
        out: &mut impl Write,
        dispatch: &Dispatch<'_>,
    ) -> io::Result<()> {
        let offset = Offset(dispatch.offset.into());
        if let Some(vptr) = dispatch.vptr {
            write!(
                out,
                "vptr{}, slot{offset}; dispatch shape",
                Offset(vptr.into())
            )
        } else {
            let field = dispatch.field.as_ref().expect("a one-level dispatch field");
            write!(out, "{offset}; {}", field.evidence)
        }
    }

    fn loaded_field<'a>(&'a self, target: &'a Operand) -> Option<(&'a Operand, i64, Site)> {
        let Def {
            inst,
            lane: 0,
            site,
        } = self.values.def(target)?
        else {
            return None;
        };
        let Op::ReadMem(access) = inst.op else {
            return None;
        };
        if access.width != self.input.abi.pointer_width {
            return None;
        }
        let addr = &inst.args[0];
        let (base, offset) = self.values.base_offset(addr).unwrap_or((addr, 0));
        value(base)?;
        Some((base, offset, site))
    }

    fn operands(&self, out: &mut impl Write, args: &[Operand]) -> io::Result<()> {
        write!(out, "(")?;
        for (i, arg) in args.iter().enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            self.operand(out, arg, false)?;
        }
        write!(out, ")")
    }

    fn trace(&self, out: &mut impl Write, site: Site, mut started: bool) -> io::Result<bool> {
        let mut visit = |arg: &Operand| -> io::Result<()> {
            if value(arg).is_some_and(|id| self.folded.contains_key(&id)) {
                started = self.trace(
                    out,
                    self.values.def(arg).expect("a folded SSA definition").site,
                    started,
                )?;
            }
            Ok(())
        };
        match site {
            Site::Inst(b, i) => {
                for arg in &self.body.blocks[index(b)].insts[i].args {
                    visit(arg)?;
                }
            }
            Site::Term(b) => {
                if self.opts.strict {
                    let mut status = Ok(());
                    self.body.blocks[index(b)].term.visit_operands(|arg| {
                        if status.is_ok() { status = visit(arg); }
                    });
                    status?;
                } else {
                    for arg in &self.rendered[index(b)] { visit(arg)?; }
                    if let Term::BranchIf { cond, .. } = &self.body.blocks[index(b)].term {
                        started = self.trace_condition(out, cond, started, &mut 32)?;
                    }
                }
            }
        }
        self.trace_provenance(out, site, started)
    }

    fn trace_condition(&self, out: &mut impl Write, cond: &Operand, mut started: bool, fuel: &mut u8) -> io::Result<bool> {
        if *fuel != 0 && let Some(Def { inst, site: site @ Site::Inst(b, i), .. }) = self.values.def(cond)
            && self.dead[index(b)][i]
        {
            *fuel -= 1;
            for arg in &inst.args { started = self.trace_condition(out, arg, started, fuel)?; }
            started = self.trace_provenance(out, site, started)?;
        }
        Ok(started)
    }

    fn trace_provenance(&self, out: &mut impl Write, site: Site, mut started: bool) -> io::Result<bool> {
        if let Some(bundle) = self
            .provenance
            .and_then(|p| p.get(&site))
            .filter(|b| !b.is_empty())
        {
            if !started {
                write!(out, " //")?;
            }
            started = true;
            for src in bundle.iter() {
                write!(out, " @{:#x}", src.address.pc)?;
                if src.address.context != self.entry.context {
                    write!(out, ":c{}", src.address.context.0)?;
                }
                if let Some(note) = self
                    .overlay
                    .and_then(|o| o.site_note(self.entry, src.address))
                {
                    write!(out, " [{}]", note_text(note))?;
                }
                if let Some(text) = self.overlay.and_then(|o| o.site_note_utf16le(self.entry, src.address)) {
                    write!(out, " [UTF-16LE: {}]", note_text(text))?;
                }
            }
            if self.opts.verbose {
                let block = match site { Site::Inst(b, _) | Site::Term(b) => b };
                write!(out, " (bb{})", block.0)?;
            }
        }
        Ok(started)
    }

    fn condition(
        &self,
        out: &mut impl Write,
        n: usize,
        cond: &Operand,
        inverted: bool,
    ) -> io::Result<()> {
        if inverted {
            write!(out, "!(")?;
        }
        if let Some(pred) = self.comparisons[n] {
            let sign = if pred.signed() { 's' } else { 'u' };
            let width = self.values.width(pred.lhs).bits();
            let op = pred.operator().expect("a renderable predicate");
            if pred.test {
                write!(out, "(")?;
            }
            write!(out, "{sign}{width}(")?;
            self.operand(out, pred.lhs, false)?;
            write!(out, ") {} {sign}{width}(", if pred.test { "&" } else { op })?;
            self.operand(out, pred.rhs, false)?;
            write!(out, ")")?;
            if pred.test {
                write!(out, ") {op} 0")?;
            }
        } else {
            self.operand(out, cond, false)?;
        }
        if inverted {
            write!(out, ")")?;
        }
        Ok(())
    }

    fn term(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        let site = Site::Term(BlockId(n as u32));
        let term = &self.body.blocks[n].term;
        if let Some(guard @ (_, _, go, _)) = self.guards[n] {
            self.render_guard(out, n, depth, guard)?;
            return self.goto(out, go, depth, None);
        }
        match term {
            Term::Jump(edge) => return self.goto(out, edge, depth, Some(site)),
            Term::BranchIf { cond, yes, no } => {
                indent(out, depth)?;
                write!(out, "if (")?;
                self.condition(out, n, cond, false)?;
                if !self.opts.strict && !self.opts.verbose && yes.args.is_empty() && no.args.is_empty() {
                    write!(out, ") goto bb{}; else goto bb{};", yes.block.0, no.block.0)?;
                    self.trace(out, site, false)?;
                    return writeln!(out);
                }
                write!(out, ") {{")?;
                self.trace(out, site, false)?;
                writeln!(out)?;
                self.goto(out, yes, depth + 1, None)?;
                indent(out, depth)?;
                writeln!(out, "}} else {{")?;
                self.goto(out, no, depth + 1, None)?;
                indent(out, depth)?;
                return writeln!(out, "}}");
            }
            Term::Call { continuation, .. } => {
                indent(out, depth)?;
                self.call(out, n, term)?;
                if !self.opts.strict && !self.opts.verbose {
                    write!(out, " goto bb{}", continuation.block.0)?;
                    if !continuation.args.is_empty() { self.operands(out, &continuation.args)?; }
                    write!(out, ";")?;
                    self.trace(out, site, false)?;
                    return writeln!(out);
                }
                self.trace(out, site, false)?;
                writeln!(out)?;
                return self.goto(out, continuation, depth, None);
            }
            Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => {}
        }
        indent(out, depth)?;
        if !self.opts.strict && let Some(results) = &self.mechanics.returns[n] {
            write!(out, "return")?;
            if let [arg] = results.as_slice() {
                write!(out, " ")?;
                self.return_value(out, *arg)?;
            } else if !results.is_empty() {
                write!(out, " (")?;
                for (i, arg) in results.iter().enumerate() {
                    if i != 0 { write!(out, ", ")?; }
                    self.return_value(out, *arg)?;
                }
                write!(out, ")")?;
            }
            write!(out, ";")?;
            self.trace(out, site, false)?;
            return writeln!(out);
        }
        match term {
            Term::IndirectJump { context, target } => {
                write!(out, "jump_indirect(")?;
                self.operand(out, context, false)?;
                write!(out, ", ")?;
                self.operand(out, target, true)?;
                write!(out, ")")?;
            }
            Term::Return(args) if args.is_empty() => write!(out, "return")?,
            Term::Return(args) => {
                write!(out, "return ")?;
                self.operands(out, args)?;
            }
            Term::TrapExit(reason) => write!(out, "trap_exit[{reason}]")?,
            Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } => unreachable!(),
        }
        write!(out, ";")?;
        self.trace(out, site, false)?;
        writeln!(out)
    }

    fn return_value(&self, out: &mut impl Write, value: ReturnValue<'_>) -> io::Result<()> {
        match value {
            ReturnValue::Expr(arg) => self.operand(out, arg, false),
            ReturnValue::Reg(reg, width) => write!(out, "{}:{width}", self.reg(reg)),
        }
    }

    fn render_guard(&self, out: &mut impl Write, n: usize, depth: usize, guard: GuardEdges<'_>) -> io::Result<()> {
        let (guard, trap, _, resumes) = guard;
        let site = Site::Term(BlockId(n as u32));
        let trap_block = &self.body.blocks[index(trap.block)];
        let mode = if matches!(trap_block.term, Term::Jump(_)) { "resumes" } else { "exits" };
        let reason = if let Term::TrapExit(reason) = trap_block.term { reason }
            else if let Some(i) = resumes && let Op::Trap(reason) = trap_block.insts[i].op { reason }
            else { unreachable!("recognized guard") };
        if matches!(guard, Guard::Alignment { proved: true, .. }) { return Ok(()); }
        indent(out, depth)?;
        match guard {
            Guard::Alignment { ptr, bytes, .. } => {
                write!(out, "require_aligned(")?;
                self.operand(out, ptr, false)?;
                write!(out, ", {bytes}); // trap[{reason}] ({mode})")?;
            }
            Guard::Mxcsr(captured) => {
                write!(out, "require_default_mxcsr(")?;
                if !self.register_current(captured, site) { self.operand(out, captured, false)?; }
                write!(out, "); // fp_control_state ({mode})")?;
            }
            Guard::Fault { cond, trap_on_true, reason } => {
                write!(out, "require(")?;
                if trap_on_true { write!(out, "!(")?; }
                self.operand(out, cond, false)?;
                if trap_on_true { write!(out, ")")?; }
                write!(out, "); // trap[{reason}] ({mode})")?;
            }
        }
        self.guard_trace(out, n, trap, resumes, true)?;
        writeln!(out)
    }

    fn guard_trace(
        &self,
        out: &mut impl Write,
        n: usize,
        trap: &Edge,
        resumes: Option<usize>,
        started: bool,
    ) -> io::Result<()> {
        write!(out, "; bb{} trap bb{}", n, trap.block.0)?;
        let mut started = self.trace(out, Site::Term(BlockId(n as u32)), started)?;
        if let Some(i) = resumes {
            started = self.trace(out, Site::Inst(trap.block, i), started)?;
        }
        self.trace(out, Site::Term(trap.block), started)?;
        Ok(())
    }

    fn goto(
        &self,
        out: &mut impl Write,
        edge: &Edge,
        depth: usize,
        site: Option<Site>,
    ) -> io::Result<()> {
        indent(out, depth)?;
        write!(out, "goto bb{}", edge.block.0)?;
        if !edge.args.is_empty() {
            self.operands(out, &edge.args)?;
        }
        write!(out, ";")?;
        if let Some(site) = site {
            self.trace(out, site, false)?;
        }
        writeln!(out)
    }

    /// Structured edges retain parallel SSA parameter bindings, including backedges.
    fn bind(
        &self,
        out: &mut impl Write,
        edge: &Edge,
        depth: usize,
        site: Option<Site>,
    ) -> io::Result<()> {
        if !self.opts.verbose && edge.args.is_empty() {
            let Some(site @ Site::Term(b)) = site else { return Ok(()); };
            if matches!(self.body.blocks[index(b)].term, Term::Call { .. }) { return Ok(()); }
            let Some(provenance) = self.provenance else { return Ok(()); };
            if provenance.get(&site).is_none_or(|bundle| {
                self.cfg.pred[index(b)].iter().any(|&p| provenance.get(&Site::Term(BlockId(p as u32))) == Some(bundle))
            }) { return Ok(()); }
        }
        indent(out, depth)?;
        if edge.args.is_empty() {
            write!(out, "// next bb{}", edge.block.0)?;
        } else {
            write!(out, "bind bb{}", edge.block.0)?;
            self.operands(out, &edge.args)?;
            write!(out, ";")?;
        }
        if let Some(site) = site {
            self.trace(out, site, edge.args.is_empty())?;
        }
        writeln!(out)
    }

    fn chain(
        &self,
        out: &mut impl Write,
        nodes: &[usize],
        depth: usize,
        emitted: &mut [bool],
    ) -> io::Result<()> {
        for &n in nodes {
            emitted[n] = true;
            if !self.opts.verbose && self.body.blocks[n].params.is_empty() {
                self.instructions(out, n, depth)?;
            } else {
                self.block(out, n, depth)?;
            }
            let site = Site::Term(BlockId(n as u32));
            let term = &self.body.blocks[n].term;
            if matches!(term, Term::Call { .. }) {
                indent(out, depth + 1)?;
                self.call(out, n, term)?;
                self.trace(out, site, false)?;
                writeln!(out)?;
            }
            self.bind(
                out,
                term.edges().next().expect("a single-successor chain"),
                depth + 1,
                Some(site),
            )?;
        }
        Ok(())
    }

    fn if_at(&self, out: &mut impl Write, n: usize, emitted: &mut [bool]) -> io::Result<bool> {
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term else {
            return Ok(false);
        };
        if self.guards[n].is_some() {
            return Ok(false);
        }
        let Some(join) = self.cfg.join(n) else {
            return self.terminal_if(out, n, cond, yes, no, emitted);
        };
        let Some(y) = self.cfg.chain(self.body, n, index(yes.block), join) else {
            return Ok(false);
        };
        let Some(z) = self.cfg.chain(self.body, n, index(no.block), join) else {
            return Ok(false);
        };
        if y.iter().chain(&z).any(|&i| emitted[i]) || yes.block == no.block {
            return Ok(false);
        }
        let (yes, no, y, z, inverted) = if y.is_empty() && yes.args.is_empty() && !z.is_empty() {
            (no, yes, z, y, true)
        } else {
            (yes, no, y, z, false)
        };
        write!(out, "    if (")?;
        self.condition(out, n, cond, inverted)?;
        write!(out, ") {{")?;
        self.trace(out, Site::Term(BlockId(n as u32)), false)?;
        writeln!(out)?;
        self.bind(out, yes, 3, None)?;
        self.chain(out, &y, 3, emitted)?;
        if !z.is_empty() || !no.args.is_empty() {
            writeln!(out, "    }} else {{")?;
            self.bind(out, no, 3, None)?;
            self.chain(out, &z, 3, emitted)?;
        }
        writeln!(out, "    }}\n    goto bb{join};")?;
        Ok(true)
    }

    fn terminal_if(
        &self,
        out: &mut impl Write,
        n: usize,
        cond: &Operand,
        yes: &Edge,
        no: &Edge,
        emitted: &mut [bool],
    ) -> io::Result<bool> {
        let local = |edge: &Edge| {
            let k = index(edge.block);
            k != 0
                && !emitted[k]
                && self.cfg.pred[k].as_slice() == [n]
                && matches!(
                    self.body.blocks[k].term,
                    Term::Return(_) | Term::TrapExit(_)
                )
        };
        if !local(yes) || !local(no) {
            return Ok(false);
        }
        write!(out, "    if (")?;
        self.condition(out, n, cond, false)?;
        write!(out, ") {{")?;
        self.trace(out, Site::Term(BlockId(n as u32)), false)?;
        writeln!(out)?;
        for (i, edge) in [yes, no].into_iter().enumerate() {
            if i != 0 {
                writeln!(out, "    }} else {{")?;
            }
            let k = index(edge.block);
            emitted[k] = true;
            self.bind(out, edge, 3, None)?;
            self.block(out, k, 3)?;
            self.term(out, k, 4)?;
        }
        writeln!(out, "    }}")?;
        Ok(true)
    }

    fn loop_at(&self, out: &mut impl Write, n: usize, emitted: &mut [bool]) -> io::Result<bool> {
        let Some(lp) = &self.cfg.loops[n] else {
            return Ok(false);
        };
        if self.guards[n].is_some() || self.guards[lp.latch].is_some() {
            return Ok(false);
        }
        if lp.latch != n
            && let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term
        {
            for (enter, exit, inverted) in [(yes, no, false), (no, yes, true)] {
                let Some(chain) = self.cfg.chain(self.body, n, index(enter.block), n) else {
                    continue;
                };
                if chain.len() + 1 != lp.size
                    || chain.last() != Some(&lp.latch)
                    || chain.iter().any(|&i| emitted[i])
                    || index(exit.block) == n
                    || chain.contains(&index(exit.block))
                {
                    continue;
                }
                emitted[n] = true;
                self.label(out, n, 1)?;
                let site = Site::Term(BlockId(n as u32));
                let b = &self.body.blocks[n];
                let header_has_code = b
                    .insts
                    .iter()
                    .enumerate()
                    .any(|(i, inst)| self.visible(n, i, inst));
                if header_has_code || !exit.args.is_empty() {
                    writeln!(out, "    while (true) {{")?;
                    self.instructions(out, n, 3)?;
                    write!(out, "      if (")?;
                    self.condition(out, n, cond, !inverted)?;
                    write!(out, ") {{")?;
                    self.trace(out, site, false)?;
                    writeln!(out)?;
                    self.bind(out, exit, 4, None)?;
                    writeln!(out, "        break;\n      }}")?;
                } else {
                    write!(out, "    while (")?;
                    self.condition(out, n, cond, inverted)?;
                    write!(out, ") {{")?;
                    self.trace(out, site, false)?;
                    writeln!(out)?;
                }
                self.bind(out, enter, 3, None)?;
                self.chain(out, &chain, 3, emitted)?;
                writeln!(out, "    }}\n    goto bb{};", exit.block.0)?;
                return Ok(true);
            }
        }
        let latch = lp.latch;
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[latch].term else {
            return Ok(false);
        };
        let (back, exit, inverted) = if index(yes.block) == n {
            (yes, no, false)
        } else if index(no.block) == n {
            (no, yes, true)
        } else {
            return Ok(false);
        };
        if !back.args.is_empty() || index(exit.block) == n {
            return Ok(false);
        }
        let tail = if latch == n {
            None
        } else {
            let Term::Jump(edge) = &self.body.blocks[n].term else {
                return Ok(false);
            };
            let Some(chain) = self.cfg.chain(self.body, n, index(edge.block), latch) else {
                return Ok(false);
            };
            let previous = chain.last().copied().unwrap_or(n);
            if self.cfg.pred[latch].as_slice() != [previous]
                || chain.len() + 2 != lp.size
                || emitted[latch]
                || chain.iter().any(|&i| emitted[i])
                || chain.contains(&index(exit.block))
                || index(exit.block) == latch
            {
                return Ok(false);
            }
            Some((edge, chain))
        };
        emitted[n] = true;
        self.label(out, n, 1)?;
        writeln!(out, "    do {{")?;
        self.instructions(out, n, 3)?;
        if let Some((edge, chain)) = tail {
            self.bind(out, edge, 3, Some(Site::Term(BlockId(n as u32))))?;
            self.chain(out, &chain, 3, emitted)?;
            emitted[latch] = true;
            self.block(out, latch, 3)?;
        }
        write!(out, "    }} while (")?;
        self.condition(out, latch, cond, inverted)?;
        write!(out, ");")?;
        self.trace(out, Site::Term(BlockId(latch as u32)), false)?;
        writeln!(out)?;
        self.goto(out, exit, 2, None)?;
        Ok(true)
    }

    fn switch(&self, out: &mut impl Write, n: usize, emitted: &mut [bool]) -> io::Result<bool> {
        let Some(test) = self.case_test(n) else {
            return Ok(false);
        };
        let selector = test.selector;
        let mut current = n;
        let mut test = test;
        let mut chain = Vec::new();
        let mut keys = BTreeSet::new();
        let fallback = loop {
            keys.insert(test.key);
            chain.push((current, test.key, test.case));
            let next = test.next;
            let k = index(next.block);
            let block = &self.body.blocks[k];
            if self.cfg.pred[k].as_slice() != [current]
                || emitted[k]
                || !next.args.is_empty()
                || !block.params.is_empty()
                || block
                    .insts
                    .iter()
                    .enumerate()
                    .any(|(i, inst)| self.visible(k, i, inst))
            {
                break next;
            }
            let Some(candidate) = self.case_test(k) else {
                break next;
            };
            if candidate.selector != selector || keys.contains(&candidate.key) {
                break next;
            }
            current = k;
            test = candidate;
        };
        if chain.len() < 2 {
            return Ok(false);
        }
        let (context, target) = selector;
        write!(out, "    switch (")?;
        if let Some(context) = context {
            write!(out, "(u{}(", self.values.width(context).bits())?;
            self.operand(out, context, false)?;
            write!(out, "), ")?;
        }
        write!(out, "u{}(", self.values.width(target).bits())?;
        self.operand(out, target, false)?;
        if context.is_some() {
            write!(out, ")")?;
        }
        writeln!(out, ")) {{")?;
        for (block, (context, target), edge) in chain {
            emitted[block] = true;
            if let Some(context) = context {
                write!(out, "      case ({context:#x}, {target:#x}): // bb{block}")?;
            } else {
                write!(out, "      case {target:#x}: // bb{block}")?;
            }
            self.trace(out, Site::Term(BlockId(block as u32)), true)?;
            writeln!(out)?;
            self.goto(out, edge, 4, None)?;
        }
        writeln!(out, "      default:")?;
        self.goto(out, fallback, 4, None)?;
        writeln!(out, "    }}")?;
        Ok(true)
    }

    fn case_test(&self, n: usize) -> Option<CaseTest<'_>> {
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term else {
            return None;
        };
        if self.guards[n].is_some() {
            return None;
        }
        let split = |a, b| {
            self.values
                .small(b)
                .map(|k| (a, k))
                .or_else(|| self.values.small(a).map(|k| (b, k)))
        };
        if let Some(p) = self.comparisons[n]
            && let Some(equal) = p.equality()
        {
            let (selector, key) = split(p.lhs, p.rhs)?;
            let (case, next) = if equal { (yes, no) } else { (no, yes) };
            return Some(CaseTest {
                selector: (None, selector),
                key: (None, key),
                case,
                next,
            });
        }
        // Discovery's recovered computed-jump lanes compare the entire
        // (decode context, machine PC) pair. Do not match them by PC alone.
        let both = self.values.def(cond)?;
        let (Op::Binary(Binary::And), [ctx, dst]) = (&both.inst.op, both.inst.args.as_slice())
        else {
            return None;
        };
        let match_eq = |arg| {
            let inst = self.values.def(arg)?.inst;
            if let (Op::Binary(Binary::Eq), [a, b]) = (&inst.op, inst.args.as_slice()) {
                split(a, b)
            } else {
                None
            }
        };
        let (context, ctx_key) = match_eq(ctx)?;
        let (target, dst_key) = match_eq(dst)?;
        Some(CaseTest {
            selector: (Some(context), target),
            key: (Some(ctx_key), dst_key),
            case: yes,
            next: no,
        })
    }
}

struct CaseTest<'a> {
    selector: (Option<&'a Operand>, &'a Operand),
    key: (Option<u64>, u64),
    case: &'a Edge,
    next: &'a Edge,
}

fn field_name(prefix: &str, offset: i64) -> String {
    format!(
        "{prefix}_{}{:x}",
        if offset < 0 { "m" } else { "" },
        offset.unsigned_abs()
    )
}

fn indent(out: &mut impl Write, depth: usize) -> io::Result<()> {
    for _ in 0..depth {
        write!(out, "  ")?;
    }
    Ok(())
}

pub(super) fn note_text(text: &str) -> Cow<'_, str> {
    if !text.contains("*/") && !text.chars().any(char::is_control) { return Cow::Borrowed(text); }
    let mut escaped = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c.is_control() { escaped.extend(c.escape_debug()); }
        else {
            escaped.push(c);
            if c == '*' && chars.peek() == Some(&'/') { escaped.push(' '); }
        }
    }
    Cow::Owned(escaped)
}

pub(super) fn identifier(name: &str) -> Cow<'_, str> {
    if name.split("::").all(|part| {
        part.as_bytes().first().is_some_and(|b| b.is_ascii_alphabetic() || *b == b'_')
            && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    }) {
        Cow::Borrowed(name)
    } else {
        Cow::Owned(format!("{:?}", note_text(name)))
    }
}
