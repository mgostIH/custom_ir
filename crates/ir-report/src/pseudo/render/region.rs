use super::*;

struct BranchShape {
    block: usize,
    yes: Vec<RegionNode>,
    no: Vec<RegionNode>,
}

enum RegionNode {
    Linear(usize),
    Branch(BranchShape),
    Guard(usize),
    Escape(usize, bool),
}

impl<'a> Listing<'a, '_, '_> {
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

    #[allow(clippy::too_many_arguments, reason = "borrowed region and CFG constraints")]
    fn region(
        &self, cfg: &Cfg, mut from: usize, mut n: usize, end: usize, claimed: &mut [bool], nesting: u8,
        natural: Option<&NaturalLoop>,
    ) -> Option<Vec<RegionNode>> {
        let mut nodes = Vec::new();
        let mut merge = false;
        while n != end {
            let root = nodes.is_empty() && n == from;
            let has_external_input = if root {
                false
            } else if merge {
                cfg.pred[n].iter().any(|&p| !claimed[p] || !cfg.dominates(from, p))
            } else {
                cfg.pred[n].as_slice() != [from]
            };
            if n == 0 && !root || claimed[n] || has_external_input {
                return None;
            }
            claimed[n] = true;
            if let Some((_, trap, go, _)) = self.guards[n] {
                if cfg.pred[index(trap.block)].contains(&n) { return None; }
                nodes.push(RegionNode::Guard(n));
                from = n;
                n = index(go.block);
                merge = false;
                continue;
            }
            match &self.body.blocks[n].term {
                Term::Jump(edge) | Term::Call { continuation: edge, .. } => {
                    nodes.push(RegionNode::Linear(n));
                    from = n;
                    n = index(edge.block);
                    merge = false;
                }
                Term::BranchIf { yes, no, .. } if yes.block != no.block && nesting != 0 => {
                    if let Some(lp) = natural {
                        let inside = |edge: &Edge| lp.members.binary_search(&index(edge.block)).is_ok();
                        match (inside(yes), inside(no)) {
                            (true, false) | (false, true) => {
                                // Do not turn a pre-test header into a post-test
                                // loop just to put its extra exit inside.
                                if root && !self.has_visible_instructions(n) { return None; }
                                let escape_on_true = inside(no);
                                nodes.push(RegionNode::Escape(n, escape_on_true));
                                from = n;
                                n = index(if escape_on_true { no.block } else { yes.block });
                                merge = false;
                                continue;
                            }
                            (false, false) => return None,
                            (true, true) => {}
                        }
                    }
                    let join = cfg.join(n)?;
                    if join != end && !cfg.dominates(n, join) { return None; }
                    nodes.push(RegionNode::Branch(BranchShape {
                        block: n,
                        yes: self.region(cfg, n, index(yes.block), join, claimed, nesting - 1, None)?,
                        no: self.region(cfg, n, index(no.block), join, claimed, nesting - 1, None)?,
                    }));
                    from = n;
                    n = join;
                    merge = true;
                }
                Term::BranchIf { .. } | Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => return None,
            }
        }
        Some(nodes)
    }

    pub(super) fn region_linear_term(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<()> {
        let term = &self.body.blocks[n].term;
        let site = Site::Term(BlockId(n as u32));
        if matches!(term, Term::Call { .. }) {
            indent(out, depth)?;
            self.call(out, n, term)?;
            self.trace(out, site, false)?;
            writeln!(out)?;
        }
        let edge = term.edges().next().expect("linear region terminator");
        if self.edge_args(edge).next().is_some() || self.has_visible_instructions(n) {
            self.bind(out, edge, depth, Some(site))?;
        }
        Ok(())
    }

    pub(super) fn has_visible_instructions(&self, n: usize) -> bool {
        self.body.blocks[n].insts.iter().enumerate().any(|(i, inst)| self.visible(n, i, inst))
    }

    fn region_empty(&self, edge: &Edge, nodes: &[RegionNode]) -> bool {
        self.edge_args(edge).next().is_none() && nodes.iter().all(|node| match *node {
            RegionNode::Linear(n) if !self.has_visible_instructions(n) => {
                matches!(&self.body.blocks[n].term, Term::Jump(edge) if self.edge_args(edge).next().is_none())
            }
            RegionNode::Linear(_) | RegionNode::Branch(_) | RegionNode::Guard(_) | RegionNode::Escape(..) => false,
        })
    }

    fn region_branch(&self, out: &mut impl Write, shape: &BranchShape, depth: usize, emitted: &mut [bool]) -> io::Result<()> {
        if self.region_switch(out, shape, depth, emitted)? { return Ok(()); }
        indent(out, depth)?;
        self.region_conditional(out, shape, depth, emitted)
    }

    // An enclosing diamond or natural loop may already own the ladder.
    // Follow only the non-matching arm, and only through empty test blocks.
    fn region_switch(&self, out: &mut impl Write, shape: &BranchShape, depth: usize, emitted: &mut [bool]) -> io::Result<bool> {
        if !matches!(shape.yes.as_slice(), [RegionNode::Branch(_)])
            && !matches!(shape.no.as_slice(), [RegionNode::Branch(_)])
        { return Ok(false); }
        let Some(mut test) = self.case_test(shape.block) else { return Ok(false); };
        let selector = test.selector;
        let mut current = shape;
        let mut keys = BTreeSet::new();
        let mut arms = Vec::new();
        let fallback = loop {
            let Term::BranchIf { yes, .. } = &self.body.blocks[current.block].term else { unreachable!() };
            let (case, rest) = if std::ptr::eq(yes, test.case) {
                (&current.yes, &current.no)
            } else {
                (&current.no, &current.yes)
            };
            keys.insert(test.key);
            arms.push((current.block, test.key, test.case, case));
            let [RegionNode::Branch(next)] = rest.as_slice() else { break rest; };
            if self.edge_args(test.next).next().is_some() || self.has_visible_instructions(next.block) { break rest; }
            let Some(candidate) = self.case_test(next.block) else { break rest; };
            if candidate.selector != selector || keys.contains(&candidate.key) { break rest; }
            current = next;
            test = candidate;
        };
        if arms.len() < 2 { return Ok(false); }
        let returns = self.cfg.join(shape.block).is_some_and(|k| self.return_joins.contains_key(&k));
        self.switch_header(out, selector, depth)?;
        for (block, key, edge, nodes) in arms {
            emitted[block] = true;
            self.case_label(out, block, key, depth + 1)?;
            self.region_arm(out, edge, nodes, depth + 2, emitted)?;
            if !returns {
                indent(out, depth + 2)?;
                writeln!(out, "break;")?;
            }
        }
        indent(out, depth + 1)?;
        writeln!(out, "default:")?;
        self.region_arm(out, test.next, fallback, depth + 2, emitted)?;
        indent(out, depth)?;
        writeln!(out, "}}")?;
        Ok(true)
    }

    fn region_conditional(&self, out: &mut impl Write, shape: &BranchShape, depth: usize, emitted: &mut [bool]) -> io::Result<()> {
        let n = shape.block;
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term else { unreachable!() };
        let y_empty = self.region_empty(yes, &shape.yes);
        let z_empty = self.region_empty(no, &shape.no);
        let (yes, no, y, z) = if y_empty { (no, yes, &shape.no, &shape.yes) }
            else { (yes, no, &shape.yes, &shape.no) };
        write!(out, "if (")?;
        self.condition(out, n, cond, y_empty)?;
        write!(out, ") {{")?;
        self.trace(out, Site::Term(BlockId(n as u32)), false)?;
        writeln!(out)?;
        self.region_arm(out, yes, y, depth + 1, emitted)?;
        if !y_empty && !z_empty {
            indent(out, depth)?;
            if let [RegionNode::Branch(next)] = z.as_slice()
                && self.edge_args(no).next().is_none() && !self.has_visible_instructions(next.block)
            {
                write!(out, "}} else ")?;
                emitted[next.block] = true;
                return self.region_conditional(out, next, depth, emitted);
            }
            writeln!(out, "}} else {{")?;
            self.region_arm(out, no, z, depth + 1, emitted)?;
        } else {
            self.region_arm(out, no, z, depth + 1, emitted)?;
        }
        indent(out, depth)?;
        writeln!(out, "}}")
    }

    fn region_arm(&self, out: &mut impl Write, edge: &Edge, nodes: &[RegionNode], depth: usize, emitted: &mut [bool]) -> io::Result<()> {
        self.bind(out, edge, depth, None)?;
        self.region_nodes(out, nodes, depth, emitted, None)
    }

    fn region_nodes(&self, out: &mut impl Write, nodes: &[RegionNode], depth: usize, emitted: &mut [bool],
        named_header: Option<usize>,
    ) -> io::Result<()> {
        let instructions = |out: &mut _, n| {
            if named_header == Some(n) {
                self.instructions(out, n, depth)?;
                Ok(depth)
            } else {
                self.region_instructions(out, n, depth)
            }
        };
        for node in nodes {
            match node {
                RegionNode::Linear(n) => {
                    emitted[*n] = true;
                    let depth = instructions(out, *n)?;
                    self.region_linear_term(out, *n, depth)?;
                }
                RegionNode::Branch(shape) => {
                    emitted[shape.block] = true;
                    let depth = instructions(out, shape.block)?;
                    self.region_branch(out, shape, depth, emitted)?;
                }
                RegionNode::Guard(n) => {
                    emitted[*n] = true;
                    let depth = instructions(out, *n)?;
                    let guard @ (_, _, go, _) = self.guards[*n].expect("checked guard");
                    self.render_guard(out, *n, depth, guard)?;
                    self.bind(out, go, depth, None)?;
                }
                RegionNode::Escape(n, on_true) => {
                    emitted[*n] = true;
                    let depth = instructions(out, *n)?;
                    let Term::BranchIf { cond, yes, no } = &self.body.blocks[*n].term else { unreachable!() };
                    let (escape, go) = if *on_true { (yes, no) } else { (no, yes) };
                    indent(out, depth)?;
                    write!(out, "if (")?;
                    self.condition(out, *n, cond, !*on_true)?;
                    write!(out, ") {{")?;
                    let site = Site::Term(BlockId(*n as u32));
                    self.trace(out, site, false)?;
                    writeln!(out)?;
                    self.goto(out, escape, depth + 1, None)?;
                    indent(out, depth)?;
                    writeln!(out, "}}")?;
                    self.bind(out, go, depth, None)?;
                }
            }
        }
        Ok(())
    }

    fn region_instructions(&self, out: &mut impl Write, n: usize, depth: usize) -> io::Result<usize> {
        if self.body.blocks[n].params.iter().any(|p| self.live_params.contains(&p.id)) {
            self.label(out, n, depth)?;
            self.instructions(out, n, depth + 1)?;
            Ok(depth + 1)
        } else {
            self.instructions(out, n, depth)?;
            Ok(depth)
        }
    }

    pub(super) fn if_at(&self, out: &mut impl Write, n: usize, emitted: &mut [bool], fallthrough: &mut Option<usize>) -> io::Result<bool> {
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term else {
            return Ok(false);
        };
        if self.guards[n].is_some() {
            return Ok(false);
        }
        let Some(join) = self.cfg.join(n) else {
            if !self.opts.verbose && self.cfg.loops[n].is_none() {
                for (early, next, inverted) in [(yes, no, false), (no, yes, true)] {
                    let k = index(early.block);
                    let go = index(next.block);
                    if k == 0 || go == 0 || emitted[k] || emitted[go] || k == go
                        || self.cfg.pred[k].as_slice() != [n] || self.cfg.pred[go].as_slice() != [n]
                        || self.edge_args(next).next().is_some() || self.cfg.loops[go].is_some()
                        || !matches!(self.body.blocks[k].term, Term::Return(_) | Term::TrapExit(_))
                        || matches!(self.body.blocks[go].term, Term::Return(_) | Term::TrapExit(_))
                        || (0..go).any(|p| !emitted[p] && p != k)
                    { continue; }
                    write!(out, "    if (")?;
                    self.condition(out, n, cond, inverted)?;
                    write!(out, ") {{")?;
                    self.trace(out, Site::Term(BlockId(n as u32)), false)?;
                    writeln!(out)?;
                    emitted[k] = true;
                    self.bind(out, early, 3, None)?;
                    let depth = self.region_instructions(out, k, 3)?;
                    self.term(out, k, depth)?;
                    writeln!(out, "    }}")?;
                    *fallthrough = Some(go);
                    return Ok(true);
                }
            }
            return self.terminal_if(out, n, cond, yes, no, emitted);
        };
        if !self.opts.verbose && yes.block != no.block {
            let mut claimed = emitted.to_vec();
            if let Some(y) = self.region(self.cfg, n, index(yes.block), join, &mut claimed, 24, None)
                && let Some(z) = self.region(self.cfg, n, index(no.block), join, &mut claimed, 24, None)
            {
                // No separately emitted edge may enter the join. Keep its label
                // when it is needed by a parallel SSA binding or a loop.
                let can_fall_through = !emitted[join]
                    && claimed[..join].iter().all(|&b| b)
                    && self.cfg.pred[join].iter().all(|&p| p == n || claimed[p] && !emitted[p])
                    && self.cfg.loops[join].is_none()
                    && !self.body.blocks[join].params.iter().any(|p| self.live_params.contains(&p.id));
                self.region_branch(out, &BranchShape { block: n, yes: y, no: z }, 2, emitted)?;
                if can_fall_through {
                    *fallthrough = Some(join);
                } else if !self.return_joins.contains_key(&join) {
                    writeln!(out, "    goto bb{join};")?;
                }
                return Ok(true);
            }
        }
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
        writeln!(out, "    }}")?;
        if !self.return_joins.contains_key(&join) { writeln!(out, "    goto bb{join};")?; }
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
            let depth = if self.opts.verbose {
                self.block(out, k, 3)?;
                4
            } else {
                self.region_instructions(out, k, 3)?
            };
            self.term(out, k, depth)?;
        }
        writeln!(out, "    }}")?;
        Ok(true)
    }

    pub(super) fn loop_at(&self, out: &mut impl Write, cfg: &Cfg, n: usize, preheader: Option<(usize, &Edge)>,
        emitted: &mut [bool], fallthrough: &mut Option<usize>,
    ) -> io::Result<bool> {
        let Some(lp) = &cfg.loops[n] else { return Ok(false); };
        let latch = lp.latch;
        if self.guards[latch].is_some() { return Ok(false); }
        let complete = |claimed: &[bool], emitted: &[bool], exit: &Edge| {
            let exit = index(exit.block);
            exit != n && (!claimed[exit] || emitted[exit])
                && lp.members.iter().all(|&i| claimed[i] && !emitted[i])
                && claimed.iter().zip(emitted).filter(|&(now, before)| *now && !*before).count() == lp.members.len()
        };
        let condition = |cond: &Operand| self.values.small(cond).is_none();
        if latch != n && self.guards[n].is_none() && !self.has_visible_instructions(n)
            && let Term::BranchIf { cond, yes, no } = &self.body.blocks[n].term
            && condition(cond)
        {
            for (enter, exit, inverted) in [(yes, no, false), (no, yes, true)] {
                if enter.block == exit.block || index(enter.block) == n { continue; }
                let mut claimed = emitted.to_vec();
                claimed[n] = true;
                let Some(nodes) = self.region(cfg, n, index(enter.block), n, &mut claimed, 24, None) else { continue; };
                if !complete(&claimed, emitted, exit) || !claimed[latch] || emitted[latch] { continue; }
                if let Some((p, edge)) = preheader { self.bind(out, edge, 2, Some(Site::Term(BlockId(p as u32))))?; }
                self.loop_header(out, cfg, n, latch)?;
                emitted[n] = true;
                write!(out, "    while (")?;
                self.condition(out, n, cond, inverted)?;
                write!(out, ") {{")?;
                self.trace(out, Site::Term(BlockId(n as u32)), false)?;
                writeln!(out)?;
                self.region_arm(out, enter, &nodes, 3, emitted)?;
                writeln!(out, "    }}")?;
                self.loop_exit(out, n, n, exit, emitted, fallthrough)?;
                return Ok(true);
            }
        }
        // A split backedge can have a separate, empty jump block carrying
        // the parallel assignments. Never hoist those onto the exit edge.
        let (test, again, jump) = if let Term::Jump(edge) = &self.body.blocks[latch].term {
            let [test] = self.cfg.pred[latch].as_slice() else { return Ok(false); };
            if latch == 0 || latch == n || index(edge.block) != n || self.guards[*test].is_some()
                || !self.body.blocks[latch].insts.is_empty() || !self.body.blocks[latch].params.is_empty()
            { return Ok(false); }
            (*test, latch, Some(edge))
        } else {
            (latch, n, None)
        };
        let Term::BranchIf { cond, yes, no } = &self.body.blocks[test].term else { return Ok(false); };
        let (back, exit, inverted) = if index(yes.block) == again {
            (yes, no, false)
        } else if index(no.block) == again {
            (no, yes, true)
        } else {
            return Ok(false);
        };
        let back = jump.unwrap_or(back);
        if emitted[latch] || !condition(cond) || index(exit.block) == latch || index(exit.block) == test { return Ok(false); }
        let mut claimed = emitted.to_vec();
        let Some(nodes) = self.region(cfg, n, n, test, &mut claimed, 24, Some(lp)) else { return Ok(false); };
        if n != test && cfg.pred[test].iter().any(|&p| !claimed[p] || emitted[p]) { return Ok(false); }
        claimed[test] = true;
        claimed[latch] = true;
        if !complete(&claimed, emitted, exit) { return Ok(false); }
        if let Some((p, edge)) = preheader { self.bind(out, edge, 2, Some(Site::Term(BlockId(p as u32))))?; }
        self.loop_header(out, cfg, n, latch)?;
        writeln!(out, "    do {{")?;
        self.region_nodes(out, &nodes, 3, emitted, Some(n))?;
        emitted[latch] = true;
        emitted[test] = true;
        if test == n { self.instructions(out, n, 3)?; }
        else { self.region_instructions(out, test, 3)?; }
        if self.edge_args(back).next().is_some() {
            // Evaluate the condition with the old parameter values. Parallel
            // backedge bindings are performed only on the continuing edge.
            write!(out, "      loop_more_bb{n}: bv1 = ")?;
            self.condition(out, test, cond, inverted)?;
            write!(out, ";")?;
            self.trace(out, Site::Term(BlockId(test as u32)), false)?;
            writeln!(out, "\n      if (loop_more_bb{n}) {{")?;
            self.bind(out, back, 4, jump.map(|_| Site::Term(BlockId(latch as u32))))?;
            writeln!(out, "      }}\n    }} while (loop_more_bb{n});")?;
        } else {
            write!(out, "    }} while (")?;
            self.condition(out, test, cond, inverted)?;
            write!(out, ");")?;
            self.trace(out, Site::Term(BlockId(test as u32)), false)?;
            writeln!(out)?;
        }
        self.loop_exit(out, n, test, exit, emitted, fallthrough)?;
        Ok(true)
    }

    fn loop_header(&self, out: &mut impl Write, cfg: &Cfg, n: usize, latch: usize) -> io::Result<()> {
        if self.opts.verbose || cfg.pred[n].iter().any(|&p| p != latch)
            || self.body.blocks[n].params.iter().any(|p| self.live_params.contains(&p.id))
        { self.label(out, n, 1)?; }
        Ok(())
    }

    fn loop_exit(&self, out: &mut impl Write, header: usize, test: usize, exit: &Edge, emitted: &[bool], fallthrough: &mut Option<usize>) -> io::Result<()> {
        let n = index(exit.block);
        if !self.opts.verbose && self.cfg.pred[n].as_slice() == [test] && self.edge_args(exit).next().is_none()
            && (header + 1..emitted.len()).find(|&i| !emitted[i]) == Some(n)
        {
            *fallthrough = Some(n);
            Ok(())
        } else {
            self.goto(out, exit, 2, None)
        }
    }

    pub(super) fn switch(&self, out: &mut impl Write, n: usize, emitted: &mut [bool]) -> io::Result<bool> {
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
            if k == 0 || self.cfg.pred[k].as_slice() != [current]
                || emitted[k] || self.cfg.join(n) == Some(k)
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
        let join = self.cfg.join(n).filter(|k| !self.return_joins.contains_key(k));
        self.switch_header(out, selector, 2)?;
        let mut breaks = false;
        for (block, key, edge) in chain {
            emitted[block] = true;
            self.case_label(out, block, key, 3)?;
            breaks |= self.switch_arm(out, block, edge, join, emitted)?;
        }
        writeln!(out, "      default:")?;
        breaks |= self.switch_arm(out, current, fallback, join, emitted)?;
        writeln!(out, "    }}")?;
        if let Some(join) = join.filter(|_| breaks) {
            writeln!(out, "    goto bb{join};")?;
        }
        Ok(true)
    }

    fn switch_header(&self, out: &mut impl Write, (context, target): (Option<&Operand>, &Operand), depth: usize) -> io::Result<()> {
        indent(out, depth)?;
        write!(out, "switch (")?;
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
        writeln!(out, ")) {{")
    }

    fn case_label(&self, out: &mut impl Write, block: usize, (context, target): (Option<u64>, u64), depth: usize) -> io::Result<()> {
        indent(out, depth)?;
        if let Some(context) = context {
            write!(out, "case ({context:#x}, {target:#x}): // bb{block}")?;
        } else {
            write!(out, "case {target:#x}: // bb{block}")?;
        }
        self.trace(out, Site::Term(BlockId(block as u32)), true)?;
        writeln!(out)
    }

    // Consume exclusively owned straight-line case bodies, never a shared
    // target. A break transfers to the actual postdominator, not the last key.
    fn switch_arm(&self, out: &mut impl Write, mut from: usize, mut edge: &'a Edge, join: Option<usize>, emitted: &mut [bool]) -> io::Result<bool> {
        let mut site = None;
        loop {
            let n = index(edge.block);
            if Some(n) == join {
                self.bind(out, edge, 4, site)?;
                writeln!(out, "        break;")?;
                return Ok(true);
            }
            let term = &self.body.blocks[n].term;
            if n == 0 || emitted[n] || self.cfg.pred[n].as_slice() != [from] || self.opts.verbose
                || self.cfg.loops[n].is_some() || matches!(term, Term::BranchIf { .. })
            {
                self.goto(out, edge, 4, site)?;
                return Ok(false);
            }
            emitted[n] = true;
            self.bind(out, edge, 4, site)?;
            let depth = self.region_instructions(out, n, 4)?;
            site = Some(Site::Term(edge.block));
            from = n;
            match term {
                Term::Jump(next) => edge = next,
                Term::Call { continuation, .. } => {
                    indent(out, depth)?;
                    self.call(out, n, term)?;
                    self.trace(out, Site::Term(edge.block), false)?;
                    writeln!(out)?;
                    site = None;
                    edge = continuation;
                }
                Term::BranchIf { .. } | Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => {
                    self.term(out, n, depth)?;
                    return Ok(false);
                }
            }
        }
    }

    fn case_test(&self, n: usize) -> Option<CaseTest<'a>> {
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
