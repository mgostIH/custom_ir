use super::*;
use crate::pseudo::{
    ElisionReason,
    schedule::{GuardRecipe, GuardTest},
};

impl<S, W> Text<'_, S, W> {
    pub(super) fn trace(
        &self,
        out: &mut impl Write,
        state: &mut State,
        site: Site,
        started: bool,
    ) -> io::Result<bool> {
        state.statement_sites.clear();
        self.trace_part(out, state, site, started)
    }

    pub(super) fn trace_part(
        &self,
        out: &mut impl Write,
        state: &mut State,
        site: Site,
        mut started: bool,
    ) -> io::Result<bool> {
        if !self.view.selected(block(site)) {
            return Ok(started);
        }
        if let Some(inputs) = self.meta.trace_inputs.get(&site) {
            for &source in inputs {
                started = self.trace_part(out, state, source, started)?;
            }
        }
        let bundle = self.f.display.addresses(site).expect("site");
        if bundle.is_empty() {
            return Ok(started);
        }
        if !started {
            write!(out, " //")?;
        }
        for &addr in bundle {
            if self.compact() && !state.statement_sites.insert(addr) {
                continue;
            }
            if let Some((base_pc, base_ctx, saved)) = state.pc_probe.as_mut()
                && addr.context == *base_ctx
                && let Some(delta) = addr.pc.checked_sub(*base_pc)
                && delta <= 0x100_000
            {
                let digits = |v: u64| (64 - v.leading_zeros()).div_ceil(4).max(1) as isize;
                *saved += digits(addr.pc) - digits(delta) - 1;
            }
            if let Some(delta) = state.relative_pc(addr) {
                write!(out, " @+{delta:#x}")?;
            } else {
                write!(out, " @{:#x}", addr.pc)?;
                if addr.context != self.f.body().address().context {
                    write!(out, ":c{}", addr.context.0)?;
                }
            }
            if let Some(notes) = self.meta.sites.get(&addr) {
                if !notes.overlay.is_empty() {
                    state.noted_sites.insert(addr);
                    out.write_all(notes.overlay.as_bytes())?;
                }
                self.runtime_notes(out, state, addr)?;
            }
        }
        if self.opts.verbose {
            write!(out, " (bb{})", block(site).0)?;
        }
        Ok(true)
    }

    pub(super) fn runtime_notes(
        &self,
        out: &mut impl Write,
        state: &mut State,
        addr: Address,
    ) -> io::Result<()> {
        if let Some(notes) = self.meta.sites.get(&addr)
            && !notes.runtime.is_empty()
            && state.trace_sites.insert(addr)
        {
            out.write_all(notes.runtime.as_bytes())?;
        }
        Ok(())
    }

    pub(super) fn elided_notes(&self, out: &mut impl Write, state: &mut State) -> io::Result<()> {
        if self.opts.strict || self.meta.sites.is_empty() {
            return Ok(());
        }
        for (&site, bundle) in self.f.body().provenance() {
            if !self.view.selected(block(site)) {
                continue;
            }
            for src in bundle.iter() {
                let addr = src.address;
                let Some(notes) = self.meta.sites.get(&addr) else {
                    continue;
                };
                if notes.overlay.is_empty()
                    && (notes.runtime.is_empty() || state.trace_sites.contains(&addr))
                    || !state.noted_sites.insert(addr)
                {
                    continue;
                }
                write!(out, "  // elided site @{:#x}", addr.pc)?;
                if addr.context != self.f.body().address().context {
                    write!(out, ":c{}", addr.context.0)?;
                }
                out.write_all(notes.overlay.as_bytes())?;
                self.runtime_notes(out, state, addr)?;
                writeln!(out)?;
            }
        }
        Ok(())
    }

    pub(super) fn guard_trace(
        &self,
        out: &mut impl Write,
        state: &mut State,
        g: &GuardRecipe,
    ) -> io::Result<()> {
        let trap = self.f.edge(g.fault).expect("guard").target;
        write!(out, "; bb{} trap bb{}", g.fault.source.0, trap.0)?;
        self.trace(out, state, Site::Term(g.fault.source), true)?;
        if let Some(site) = g.callback {
            self.trace_part(out, state, site, true)?;
        }
        self.trace_part(out, state, Site::Term(trap), true)?;
        Ok(())
    }

    pub(super) fn proved_guards<O: Write>(&self, out: &mut O, state: &mut State) -> io::Result<()> {
        if self.opts.strict {
            return Ok(());
        }
        let abi = &self.meta.abi;
        let mut groups = BTreeMap::new();
        let mut individual = Vec::new();
        for row in self.f.display.recipes() {
            let (PlanDisposition::Elided(reason), Recovery::Guard(g)) =
                (row.disposition, &row.recovery)
            else {
                continue;
            };
            let GuardTest::Alignment { bytes, .. } = g.test else {
                continue;
            };
            if !self.view.selected(g.fault.source) || self.view.explicit(g.fault.source) {
                continue;
            }
            let trap = self.f.edge(g.fault).expect("fault").target;
            let repeated = reason == ElisionReason::DominatedAlignmentGuard;
            let annotated = [
                Some(Site::Term(g.fault.source)),
                g.callback,
                Some(Site::Term(trap)),
            ]
            .into_iter()
            .flatten()
            .any(|site| {
                self.f
                    .display
                    .addresses(site)
                    .expect("site")
                    .iter()
                    .any(|a| self.meta.sites.contains_key(a))
            });
            if self.compact() && !annotated {
                let group = groups.entry(bytes).or_insert((0usize, 0usize, g));
                group.0 += 1;
                group.1 += usize::from(repeated);
            } else {
                individual.push((bytes, repeated, g));
            }
        }
        let single =
            |out: &mut O, state: &mut State, bytes, repeated, g: &GuardRecipe| -> io::Result<()> {
                if repeated {
                    write!(out, "  // proved: {bytes}B alignment by earlier guard")?;
                } else {
                    write!(
                        out,
                        "  // proved: {bytes}B stack alignment under {abi} frame"
                    )?;
                }
                self.guard_trace(out, state, g)?;
                writeln!(out)
            };
        for (bytes, (count, repeated, g)) in groups {
            if count == 1 {
                single(out, state, bytes, repeated != 0, g)?;
            } else if repeated == 0 {
                writeln!(
                    out,
                    "  // {count} alignment guards proved ({bytes} B, {abi} frame); --verbose for sites."
                )?;
            } else if repeated == count {
                writeln!(
                    out,
                    "  // {count} alignment guards proved ({bytes} B, by earlier guard); --verbose for sites."
                )?;
            } else {
                let frame = count - repeated;
                writeln!(
                    out,
                    "  // {count} alignment guards proved ({bytes} B: {frame} {abi} frame, {repeated} by earlier guard); --verbose for sites."
                )?;
            }
        }
        for (bytes, repeated, g) in individual {
            single(out, state, bytes, repeated, g)?;
        }
        if let Some((count, name)) = self.meta.dominated_controls {
            writeln!(
                out,
                "  // {count} dominated {name} control guard(s) elided; checked bits unchanged."
            )?;
        }
        Ok(())
    }
}
