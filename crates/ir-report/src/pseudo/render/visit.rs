//! One traversal for text and sparse JSON. Owners are semantic occurrences,
//! not emitted instructions: even a folded expression, a hidden trap snapshot or
//! a shared return corridor has exactly one owner in a selection.
use super::*;
use crate::pseudo::schedule::{
    DisplayId, DisplayKind as D, EdgeAction, LoopForm, Sequence, TransferStyle as T,
};

#[derive(Clone, Copy)]
pub(in crate::pseudo) enum Event {
    Owner(Site),
    Label(BlockId),
    Statement(Site),
    Transfer(BlockId, T),
    Edge(EdgeId, EdgeAction, bool),
    If(EdgeId, bool),
    Else,
    Loop(LoopForm),
    Test(EdgeId, bool),
    EndTest,
    Switch(Option<ExprId>, ExprId),
    Case(EdgeId, Option<u64>, u64),
    Default,
    Break,
    Continue(Option<(EdgeId, bool)>),
    Join(BlockId),
    Guard(BlockId, DisplayId),
    Close,
}

pub(in crate::pseudo) struct View<'a, S, W> {
    pub f: &'a Arena<S, W>,
    pub zoom: Option<&'a Projection<'a, S, W>>,
    // A site slice can cover every block but still name an individual
    // store on a statically untaken path.
    site_slice: bool,
    // Layout and expression emission must agree on every newly visible definition.
    pub(super) materialized: HashSet<ExprId>,
    // Empty in the common full-view case. An open parent does not force a
    // complete nested region to become an unstructured block list.
    cut: Vec<bool>,
    explicit: HashSet<BlockId>,
    exits: HashSet<EdgeId>,
    labels: HashSet<BlockId>,
    joins: HashSet<BlockId>,
}

fn opposite(id: EdgeId) -> EdgeId {
    EdgeId {
        ordinal: id.ordinal ^ 1,
        ..id
    }
}

impl<'a, S, W> View<'a, S, W> {
    pub fn new(f: &'a Arena<S, W>, zoom: Option<&'a Projection<'a, S, W>>, site_slice: bool) -> Self {
        let mut view = Self {
            f,
            zoom,
            site_slice,
            materialized: HashSet::new(),
            cut: Vec::new(),
            explicit: HashSet::new(),
            exits: HashSet::new(),
            labels: HashSet::new(),
            joins: HashSet::new(),
        };
        let Some(omitted) = zoom.and_then(Projection::omitted) else {
            return view;
        };
        let p = f.display_program();
        view.cut.resize(p.nodes().len(), false);
        for (i, node) in p.nodes().iter().enumerate().rev() {
            view.cut[i] = node.kind.site().is_some_and(|s| !view.selected(block(s)))
                || p.children(DisplayId(i)).any(|(child, _)| view.cut[child.0]);
            if let D::ReturnJoin { entry, .. } = node.kind
                && (view.cut[i]
                    || f.predecessors[index(entry)]
                        .iter()
                        .any(|&b| !view.selected(b)))
            {
                view.cut[i] = true;
                view.joins.insert(entry);
                view.labels.insert(entry);
            }
        }
        for e in &omitted.boundary {
            if view.selected(e.edge.target) {
                view.labels.insert(e.edge.target);
            }
        }
        view.mark_open(p.root(), false, None);
        view
    }

    pub fn selected(&self, b: BlockId) -> bool {
        self.zoom.is_none_or(|z| {
            z.omitted.is_none() || z.blocks.binary_search(&self.f.blocks[index(b)]).is_ok()
        })
    }

    pub(in crate::pseudo) fn materialized_at(&self, row: &Recipe) -> bool {
        !self.materialized.is_empty()
            && matches!(&self.f.nodes[row.statement.0].kind, NodeKind::Statement { results, .. }
                if results.iter().any(|id| self.materialized.contains(id)))
    }

    pub(super) fn parameters(&self, b: BlockId) -> &[ExprId] {
        let NodeKind::Block { parameters, .. } = &self.f.nodes[self.f.blocks[index(b)].0].kind
        else {
            unreachable!()
        };
        parameters
    }

    pub(super) fn parameter(&self, id: ExprId) -> bool {
        self.f.display.live_parameter(id)
            || self.zoom.is_some_and(|z| z.omitted.is_some())
            || self.materialized.contains(&id)
    }

    pub(super) fn revive_parameter(&mut self, b: BlockId, id: ExprId, pending: &mut Vec<ExprId>) {
        if self.parameter(id) {
            return;
        }
        // Mark before following incoming arguments: loop-carried parameters
        // can form cycles. Visit each predecessor once, but keep both ordinals.
        self.materialized.insert(id);
        self.labels.insert(b);
        let lane = self
            .parameters(b)
            .iter()
            .position(|&p| p == id)
            .expect("block parameter");
        for sources in self.f.predecessors[index(b)].chunk_by(|a, b| a == b) {
            for &key in self.f.display.outgoing(sources[0]).expect("verified edges") {
                let edge = self.f.edge(key).expect("verified edge");
                if edge.target == b {
                    pending.push(edge.bindings[lane].argument);
                }
            }
        }
    }

    pub(super) fn args(&self, id: EdgeId) -> impl Iterator<Item = ExprId> + '_ {
        let edge = self.f.edge(id).expect("verified edge");
        edge.bindings
            .iter()
            .zip(self.parameters(edge.target))
            .filter_map(|(bind, &p)| self.parameter(p).then_some(bind.argument))
    }

    pub fn return_join(&self, b: BlockId) -> Option<BlockId> {
        if self.joins.contains(&b) {
            None
        } else {
            self.f.display.return_join(b)
        }
    }

    pub fn explicit(&self, b: BlockId) -> bool {
        self.explicit.contains(&b)
    }

    // A cut return corridor no longer substitutes a return at every predecessor.
    // Its definition is scheduled out of line, so even a selected entry needs a goto.
    fn needs_goto(&self, id: EdgeId) -> bool {
        let target = self.f.edge(id).expect("verified edge").target;
        !self.selected(target) || self.joins.contains(&target) || self.exits.contains(&id)
    }

    // An implicit continuation may gain a target binding without becoming
    // a jump. A cut still takes precedence and carries the same arguments.
    fn implicit_action(&self, edge: EdgeId) -> Option<EdgeAction> {
        if self.needs_goto(edge) {
            Some(EdgeAction::Goto)
        } else {
            self.args(edge).next().map(|_| EdgeAction::Bind)
        }
    }

    fn implicit_backedge(&self, header: BlockId, again: EdgeId) -> Option<(EdgeId, EdgeAction)> {
        let target = self.f.edge(again).expect("loop test").target;
        let edge = if target == header { again } else { EdgeId { source: target, ordinal: 0 } };
        self.implicit_action(edge).map(|action| (edge, action))
    }

    fn cut(&self, id: DisplayId) -> bool {
        !self.cut.is_empty() && self.cut[id.0]
    }

    // Later test blocks execute only after earlier cases miss. A statement
    // between case labels has no such execution path. Open just the enclosing
    // switch and reuse the same transfers and labels as a selection cut.
    pub(super) fn open_test_switch(&mut self, block: BlockId, incoming: bool) -> Option<DisplayId> {
        if self.explicit(block) {
            return None;
        }
        let p = self.f.display_program();
        let owner = p.site(Site::Term(block)).expect("verified test").owner;
        if !matches!(p.nodes()[owner.0].kind, D::Case { .. }) {
            return None;
        }
        // Display nodes are in preorder. This scan runs once per opened
        // switch: mark_open makes all its case tests explicit together.
        let switch = DisplayId(
            p.nodes()[..owner.0]
                .iter()
                .rposition(|n| n.end > owner.0 && matches!(n.kind, D::Switch { .. }))
                .expect("case inside verified switch"),
        );
        // The first test already has a normal incoming edge. Later tests
        // have an implicit miss edge that cannot bind inside a case label.
        if incoming
            && p.children(switch).find_map(|(_, n)| {
                if let D::Case { matched, .. } = n.kind {
                    Some(matched.source)
                } else {
                    None
                }
            }) == Some(block)
        {
            return None;
        }
        self.cut.resize(p.nodes().len(), false);
        self.cut[switch.0] = true;
        self.mark_open(switch, true, None);
        Some(switch)
    }

    // Inside an opened arm, preserve the first complete subtree but not its
    // old fallthrough contract: the next emitted block may be a sibling arm.
    fn mark_open(&mut self, parent: DisplayId, open: bool, enclosure: Option<DisplayId>) {
        let p = self.f.display_program();
        for (id, node) in p.children(parent) {
            let opened = if matches!(
                node.kind,
                D::Conditional { .. }
                    | D::Loop { .. }
                    | D::Switch { .. }
                    | D::Guard { .. }
                    | D::ReturnJoin { .. }
            ) {
                self.cut(id)
            } else {
                open
            };
            let enclosure = if open && !opened { Some(id) } else { enclosure };
            if let Some(Site::Term(b)) = node.kind.site()
                && self.selected(b)
            {
                let outgoing = p.outgoing(b).expect("verified edges");
                if let Some(root) = enclosure {
                    let inside = root.0..p.nodes()[root.0].end;
                    for &edge in outgoing {
                        let target = self.f.edge(edge).expect("verified edge").target;
                        let owner = p.site(Site::Term(target)).expect("verified target").owner;
                        if !inside.contains(&owner.0) {
                            self.exits.insert(edge);
                            self.labels.insert(target);
                        }
                    }
                }
                let linear_cut = matches!(node.kind, D::Transfer { .. })
                    && outgoing.iter().any(|&id| self.needs_goto(id));
                if (opened || linear_cut) && self.explicit.insert(b) {
                    for &edge in outgoing {
                        self.labels
                            .insert(self.f.edge(edge).expect("verified edge").target);
                    }
                }
                if open || !self.parameters(b).is_empty() {
                    self.labels.insert(b);
                }
            }
            self.mark_open(id, opened, enclosure);
        }
    }

    pub fn visit(&self, emit: impl FnMut(Event, usize) -> io::Result<()>) -> io::Result<()> {
        let mut walker = Walker {
            view: self,
            emit,
            labeled: HashSet::new(),
        };
        walker.children(self.f.display.root(), 2, false, None)
    }
}

struct Walker<'a, 'v, S, W, F> {
    view: &'v View<'a, S, W>,
    emit: F,
    labeled: HashSet<BlockId>,
}

impl<S, W, F: FnMut(Event, usize) -> io::Result<()>> Walker<'_, '_, S, W, F> {
    fn label(&mut self, b: BlockId, depth: usize) -> io::Result<()> {
        if self.view.selected(b) && (self.view.labels.is_empty() || self.labeled.insert(b)) {
            (self.emit)(Event::Label(b), depth)?;
        }
        Ok(())
    }

    fn owner(&mut self, site: Site, depth: usize, hidden: bool) -> io::Result<bool> {
        let b = block(site);
        if !self.view.selected(b) {
            return Ok(false);
        }
        if !hidden && self.view.labels.contains(&b) {
            self.label(b, depth.saturating_sub(1))?;
        }
        (self.emit)(Event::Owner(site), depth)?;
        Ok(true)
    }

    fn hidden(&mut self, parent: DisplayId, depth: usize) -> io::Result<()> {
        for (id, node) in self.view.f.display.children(parent) {
            if let Some(site) = node.kind.site() {
                self.owner(site, depth, true)?;
            }
            self.hidden(id, depth)?;
        }
        Ok(())
    }

    fn children(
        &mut self,
        parent: DisplayId,
        depth: usize,
        open: bool,
        header: Option<BlockId>,
    ) -> io::Result<()> {
        let f = self.view.f;
        let p = &f.display;
        if !open && let D::Sequence(Sequence::ElseIf(incoming)) = p.nodes()[parent.0].kind {
            self.exit(incoming, None, depth)?;
        }
        let mut previous_cut = false;
        let mut named = None;
        let mut children = p.children(parent).peekable();
        while let Some((id, node)) = children.next() {
            let kind = node.kind;
            if let D::Label(b) = kind {
                let root = parent == p.root();
                self.label(b, if root { 1 } else { depth })?;
                named = (!root).then_some(b);
                continue;
            }
            let d = depth + usize::from(named.is_some() && kind.site().map(block) == named);
            let cut = self.view.cut(id);
            if let Some(site) = kind.site() {
                let selected = self.owner(site, d, false)?;
                if let Site::Term(b) = site
                    && self.view.explicit(b)
                {
                    if selected {
                        (self.emit)(Event::Transfer(b, T::Explicit), d)?;
                    }
                    self.children(id, depth, true, None)?;
                    previous_cut = true;
                    continue;
                }
                if !selected {
                    self.children(id, depth, true, None)?;
                    previous_cut = true;
                    continue;
                }
            }
            let next_edge = children.peek().and_then(|(_, n)| {
                if let D::Edge { id, .. } = n.kind {
                    Some(id)
                } else {
                    None
                }
            });
            match kind {
                D::Label(_) => unreachable!(),
                D::Statement(site) | D::Verbatim(site @ Site::Inst(..)) => {
                    (self.emit)(Event::Statement(site), d)?
                }
                D::Verbatim(Site::Term(b)) => (self.emit)(Event::Transfer(b, T::Explicit), d)?,
                D::Transfer { block, mut style } => {
                    let edge = EdgeId {
                        source: block,
                        ordinal: 0,
                    };
                    if style == T::Fallthrough
                        && next_edge != Some(edge)
                        && self.view.args(edge).next().is_some()
                    {
                        style = T::Bind;
                    }
                    (self.emit)(Event::Transfer(block, style), d)?;
                }
                D::Conditional { first, structured } => {
                    if structured {
                        self.conditional(id, first, d, false, next_edge)?;
                    } else {
                        (self.emit)(Event::Transfer(first.source, T::Explicit), d)?;
                    }
                }
                D::Sequence(_) => self.children(id, depth, open, header)?,
                D::Loop { .. } | D::Switch { .. } if cut => self.children(id, depth, true, None)?,
                D::Loop { header, form } => {
                    if self.view.labels.contains(&header) {
                        self.label(header, d - 1)?;
                    }
                    // A conditional parallel copy needs one explicit test,
                    // not a second implicit test at the bottom of a do-loop.
                    let mut spelling = form;
                    let test = match form {
                        LoopForm::While { enter } => Some(enter),
                        LoopForm::DoWhile => p.children(id).find_map(|(_, n)| {
                            let D::LoopTest { again, capture } = n.kind else { return None };
                            if capture || self.view.implicit_backedge(header, again).is_some() {
                                spelling = LoopForm::Endless;
                            }
                            Some(again)
                        }),
                        LoopForm::Endless => None,
                    };
                    (self.emit)(Event::Loop(spelling), d)?;
                    self.children(id, d + 1, false, Some(header))?;
                    if form != LoopForm::DoWhile {
                        (self.emit)(Event::Close, d)?;
                    }
                    if let Some(again) = test {
                        self.exit(opposite(again), next_edge, d)?;
                    }
                }
                D::LoopTest { again, capture } => {
                    let header = header.expect("loop test inside intact loop");
                    // Planned captures already own an explicit edge. Otherwise
                    // the backedge is implicit, possibly via an empty jump block.
                    let extra = if capture { None } else { self.view.implicit_backedge(header, again) };
                    let capture = capture || extra.is_some();
                    (self.emit)(Event::Test(again, capture), depth)?;
                    self.children(id, depth + 1, false, Some(header))?;
                    if let Some((back, action)) = extra {
                        let event = if action == EdgeAction::Bind {
                            Event::Continue(Some((back, back != again)))
                        } else {
                            Event::Edge(back, action, back != again)
                        };
                        (self.emit)(event, depth + 1)?;
                    }
                    if capture {
                        (self.emit)(Event::EndTest, depth)?;
                    }
                }
                D::Switch { context, selector } => {
                    if !self.view.labels.is_empty()
                        && let Some(header) =
                            p.children(id).find_map(|(_, n)| n.kind.site()).map(block)
                        && self.view.labels.contains(&header)
                    {
                        self.label(header, d - 1)?;
                    }
                    (self.emit)(Event::Switch(context, selector), depth)?;
                    self.children(id, depth + 1, false, None)?;
                    (self.emit)(Event::Close, depth)?;
                }
                D::Case {
                    matched,
                    context,
                    key,
                } => {
                    (self.emit)(Event::Case(matched, context, key), depth)?;
                    self.children(id, depth + 1, false, None)?;
                }
                D::Default(_) if open => self.children(id, depth, true, None)?,
                D::Default(_) => {
                    (self.emit)(Event::Default, depth)?;
                    self.children(id, depth + 1, false, None)?;
                }
                D::Guard {
                    fault,
                    goto_success,
                } => {
                    // Snapshot owners belong to the guard, never its success
                    // continuation. Their comments are emitted inside guard().
                    self.hidden(id, d + 1)?;
                    (self.emit)(Event::Guard(fault.source, id), d)?;
                    if goto_success {
                        (self.emit)(Event::Edge(opposite(fault), EdgeAction::Goto, false), d)?;
                    } else {
                        self.exit(opposite(fault), next_edge, d)?;
                    }
                }
                D::ReturnJoin { .. } if cut => self.children(id, depth, true, None)?,
                D::ReturnJoin { .. } => self.hidden(id, depth)?,
                D::Edge { id, action } => {
                    // Opened owners already emitted their own transfers. A goto
                    // across the boundary replaces a switch's bind + break.
                    previous_cut = self.view.explicit(id.source) || self.view.needs_goto(id);
                    if self.view.selected(id.source) && !self.view.explicit(id.source) {
                        let action = if previous_cut {
                            EdgeAction::Goto
                        } else {
                            action
                        };
                        let traced = matches!(
                            f.body().function().blocks[index(id.source)].term,
                            Term::Jump(_)
                        );
                        let continuation = matches!(children.peek(), Some((_, n)) if n.kind == D::Continue);
                        let back = header.is_some_and(|h| f.edge(id).is_some_and(|e| e.target == h));
                        if !open && action == EdgeAction::Bind && (continuation || back)
                            && self.view.args(id).next().is_some()
                            && (!p.policy().verbose || matches!(p.nodes()[parent.0].kind, D::LoopTest { .. }))
                        {
                            if continuation { children.next(); }
                            (self.emit)(Event::Continue(Some((id, traced))), depth + usize::from(named.is_some()))?;
                        } else {
                            (self.emit)(Event::Edge(id, action, traced), depth)?;
                        }
                    }
                    continue;
                }
                D::Join(b) if !previous_cut && self.view.selected(b) => {
                    // The preceding arms already executed their parallel
                    // bindings. Only a non-adjacent join needs a jump.
                    if p.policy().verbose || !matches!(children.peek(), Some((_, n)) if n.kind == D::Label(b)) {
                        (self.emit)(Event::Join(b), depth)?;
                    }
                }
                D::Break if !open && !previous_cut => (self.emit)(Event::Break, depth)?,
                D::Continue if !open => {
                    (self.emit)(Event::Continue(None), depth + usize::from(named.is_some()))?
                }
                D::Break | D::Continue | D::Join(_) => {}
            }
            previous_cut = cut;
        }
        Ok(())
    }

    fn exit(&mut self, edge: EdgeId, next: Option<EdgeId>, depth: usize) -> io::Result<()> {
        if next != Some(edge)
            && let Some(action) = self.view.implicit_action(edge)
        {
            (self.emit)(Event::Edge(edge, action, false), depth)?;
        }
        Ok(())
    }

    fn conditional(
        &mut self,
        id: DisplayId,
        first: EdgeId,
        depth: usize,
        chained: bool,
        next: Option<EdgeId>,
    ) -> io::Result<()> {
        let f = self.view.f;
        let p = &f.display;
        let mut arms = p.children(id);
        let then = arms.next().expect("then sequence");
        let otherwise = arms.next();
        let statement = p.site(Site::Term(first.source)).expect("if").statement;
        let inverted = f.inverted(statement);
        // Only project a private, closed diamond. Cuts, edits and raw views
        // still expose both arms; semantic ownership remains complete.
        if !chained && !self.view.site_slice && !p.policy().strict && !p.policy().verbose
            && self.view.zoom.is_none_or(|z| z.omitted.is_none()) && f.presentation_revision() == 0
            && let Some(other) = otherwise
            && matches!(other.1.kind, D::Sequence(Sequence::Else(_)))
            && let NodeKind::Transfer { operands, .. } = &f.nodes[statement.0].kind
            && let Some(row) = operands.first().and_then(|&v| f.definition_recipe(v))
            && let Recovery::Rewrite(rewrite) = &row.recovery
            && let crate::pseudo::schedule::Rewrite::Literal(k) = &**rewrite
            && k.width() == Width::B1
            && [then.0, other.0].into_iter().all(|arm| p.children(arm).all(|(_, n)|
                matches!(n.kind, D::Statement(_) | D::Transfer { .. } | D::Edge { .. })))
        {
            let (taken, dead) = if (first.ordinal == 0) == (k.low_u64() == 1) {
                (then.0, other.0)
            } else { (other.0, then.0) };
            self.hidden(dead, depth)?;
            return self.children(taken, depth, false, None);
        }
        let (first_arm, second_arm) = if inverted {
            (otherwise, Some(then))
        } else {
            (Some(then), otherwise)
        };
        (self.emit)(
            Event::If(if inverted { opposite(first) } else { first }, chained),
            depth,
        )?;
        if let Some((arm, _)) = first_arm {
            self.children(arm, depth + 1, false, None)?;
        }
        if let Some((arm, node)) = second_arm {
            let chain = matches!(node.kind, D::Sequence(Sequence::ElseIf(incoming))
                if self.view.implicit_action(incoming).is_none())
                && p.children(arm).all(|(_, n)| {
                    if let D::Statement(s) = n.kind {
                        let row = p.site(s).expect("statement");
                        !visible(row.disposition)
                            && !self.view.materialized_at(row)
                            && !edited(f, s)
                    } else if let D::Conditional { first, .. } = n.kind {
                        !edited(f, Site::Term(first.source))
                    } else {
                        false
                    }
                });
            if chain {
                for (child, node) in p.children(arm) {
                    if let Some(site) = node.kind.site() {
                        self.owner(site, depth, false)?;
                    }
                    if let D::Conditional { first, .. } = node.kind {
                        return self.conditional(child, first, depth, true, None);
                    }
                }
            } else {
                // An originally empty arm can gain a transfer across a cut or
                // a materialized expression after an edit. Keep it exclusive.
                let implicit = matches!(node.kind, D::Sequence(Sequence::ImplicitElse(_)));
                if !implicit
                    || p.children(arm).any(|(_, n)| {
                        let binding = if let D::Edge { id, .. } = n.kind {
                            self.view.implicit_action(id).is_some()
                        } else if let D::Transfer { block, .. } = n.kind {
                            self.view
                                .args(EdgeId {
                                    source: block,
                                    ordinal: 0,
                                })
                                .next()
                                .is_some()
                        } else {
                            false
                        };
                        binding
                            || n.kind.site().is_some_and(|s| {
                                self.view.explicit(block(s))
                                    || self.view.materialized_at(p.site(s).expect("owner"))
                                    || edited(f, s)
                            })
                    })
                {
                    (self.emit)(Event::Else, depth)?;
                }
                self.children(arm, depth + 1, false, None)?;
            }
        }
        (self.emit)(Event::Close, depth)?;
        if otherwise.is_none() {
            self.exit(opposite(first), next, depth)?;
        }
        Ok(())
    }
}
