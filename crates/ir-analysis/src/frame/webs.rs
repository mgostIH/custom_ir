use std::{
    collections::BTreeSet,
    iter::{once, successors},
};

use ir_core::{
    ast::{BlockId, Function, Width},
    provenance::Site,
};

use super::{Frame, RealignedAnchor, Slot, SlotLifetime};

/// One connected set of byte accesses to a non-escaping stack slot.
/// A read in either byte order consumes the same stored bytes, but does not
/// necessarily represent the same scalar value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScopedSlot {
    /// `None` denotes entry SP; `Some` denotes a distinct aligned local anchor.
    pub realigned: Option<RealignedAnchor>,
    pub offset: i64,
    pub width: Width,
    /// Index in the containing frame's scoped slots.
    pub web_id: usize,
    pub writes: Vec<Site>,
    pub reads: Vec<Site>,
    /// The implicit entry memory definition reaches at least one read in this web.
    pub has_entry: bool,
    /// Access blocks and blocks on a CFG path from a reaching store (or entry) to a load.
    pub live_blocks: BTreeSet<BlockId>,
}

impl ScopedSlot {
    pub(crate) fn alignment(&self, entry_alignment: u16) -> u64 {
        self.realigned.map_or(u64::from(entry_alignment), |anchor| anchor.alignment)
    }
}

// A wide join or a loop can have quadratically many (block, definition) pairs.
// Share the budget across all slots; exhaustion must not produce partial webs.
const MAX_WORK: usize = 1 << 22;

struct Budget(usize);

impl Budget {
    fn spend(&mut self, work: usize) -> Result<(), String> {
        self.0 = self
            .0
            .checked_sub(work)
            .ok_or("stack def-use web analysis exceeds work budget")?;
        Ok(())
    }
}

struct Predecessors {
    first: Vec<Option<usize>>,
    edges: Vec<(BlockId, Option<usize>)>,
}

impl Predecessors {
    fn new(f: &Function, budget: &mut Budget) -> Result<Self, String> {
        budget.spend(f.blocks.len())?;
        let mut first = vec![None; f.blocks.len()];
        let mut edges = Vec::with_capacity(f.blocks.len() - 1);
        for (block, body) in f.blocks.iter().enumerate() {
            for edge in body.term.edges() {
                budget.spend(1)?;
                let head = &mut first[edge.block.0 as usize];
                edges.push((BlockId(block as u32), head.replace(edges.len())));
            }
        }
        Ok(Self { first, edges })
    }

    fn of(&self, block: BlockId) -> impl Iterator<Item = BlockId> + '_ {
        successors(self.first[block.0 as usize], move |&edge| {
            self.edges[edge].1
        })
        .map(move |edge| self.edges[edge].0)
    }
}

struct Components {
    // Union by size, with path halving during lookup.
    defs: Vec<(usize, usize)>,
}

impl Components {
    fn new(count: usize) -> Self {
        Self {
            defs: (0..count).map(|id| (id, 1)).collect(),
        }
    }

    fn root(&mut self, mut id: usize) -> usize {
        while self.defs[id].0 != id {
            let parent = self.defs[id].0;
            self.defs[id].0 = self.defs[parent].0;
            id = self.defs[id].0;
        }
        id
    }

    fn union(&mut self, a: usize, b: usize) {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a != b {
            if self.defs[a].1 < self.defs[b].1 {
                std::mem::swap(&mut a, &mut b);
            }
            self.defs[b].0 = a;
            self.defs[a].1 += self.defs[b].1;
        }
    }
}

#[derive(Clone, Copy, Default)]
enum InputDef {
    #[default]
    Unused,
    Needed,
    Reached(usize),
}

#[derive(Clone, Copy, Default)]
struct BlockState {
    last_write: Option<usize>,
    input: InputDef,
    visited: usize,
}

fn block_of(site: Site) -> BlockId {
    match site {
        Site::Inst(block, _) => block,
        Site::Term(_) => unreachable!("stack accesses are instructions"),
    }
}

fn web_for<'a>(
    result: &'a mut Vec<ScopedSlot>,
    ids: &mut [Option<usize>],
    slot: &Slot,
    realigned: Option<RealignedAnchor>,
    root: usize,
) -> &'a mut ScopedSlot {
    let id = *ids[root].get_or_insert_with(|| {
        let id = result.len();
        result.push(ScopedSlot {
            realigned,
            offset: slot.offset,
            width: slot.width,
            web_id: id,
            writes: Vec::new(),
            reads: Vec::new(),
            has_entry: false,
            live_blocks: BTreeSet::new(),
        });
        id
    });
    &mut result[id]
}

fn split_slot(
    f: &Function,
    pred: &Predecessors,
    slot: &Slot,
    realigned: Option<RealignedAnchor>,
    result: &mut Vec<ScopedSlot>,
    budget: &mut Budget,
) -> Result<(), String> {
    budget.spend(f.blocks.len())?;
    budget.spend(slot.writes.len())?;
    budget.spend(slot.reads.len())?;

    // Definition zero is the implicit entry version, including when entry has a backedge.
    // The remaining definitions are numbered in the order of the recovered store sites.
    let mut blocks = vec![BlockState::default(); f.blocks.len()];
    for (index, &write) in slot.writes.iter().enumerate() {
        blocks[block_of(write).0 as usize].last_write = Some(index + 1);
    }
    let mut write_cursor = 0;
    let mut needs_input = false;
    let read_defs: Vec<_> = slot
        .reads
        .iter()
        .map(|&read| {
            let block = block_of(read);
            // Recovery records both lists in block/instruction order.
            while slot
                .writes
                .get(write_cursor)
                .is_some_and(|&write| write < read)
            {
                write_cursor += 1;
            }
            if write_cursor > 0 && block_of(slot.writes[write_cursor - 1]) == block {
                Some(write_cursor)
            } else {
                blocks[block.0 as usize].input = InputDef::Needed;
                needs_input = true;
                None
            }
        })
        .collect();

    let mut components = Components::new(slot.writes.len() + 1);
    let mut pending = Vec::new();
    if needs_input {
        // Solve the forward reaching-definitions equations one definition at a time:
        // a bit propagates across all successors except when killed by a store. This
        // computes the same least fixed point without retaining a full set per block.
        for (def, origin) in once(None)
            .chain(slot.writes.iter().copied().map(Some))
            .enumerate()
        {
            if let Some(origin) = origin {
                let block = block_of(origin).0 as usize;
                if blocks[block].last_write != Some(def) {
                    continue;
                }
                pending.extend(f.blocks[block].term.edges().map(|edge| edge.block));
            } else {
                pending.push(BlockId(0));
            }
            while let Some(block) = pending.pop() {
                budget.spend(1)?;
                let state = &mut blocks[block.0 as usize];
                if state.visited == def + 1 {
                    continue;
                }
                state.visited = def + 1;
                // Only an actual load connects reaching definitions; a join alone does not.
                match state.input {
                    InputDef::Unused => (),
                    InputDef::Needed => state.input = InputDef::Reached(def),
                    InputDef::Reached(other) => components.union(other, def),
                }
                if state.last_write.is_none() {
                    pending.extend(
                        f.blocks[block.0 as usize]
                            .term
                            .edges()
                            .map(|edge| edge.block),
                    );
                }
            }
        }
    }

    // Allocate IDs in store site order, then by loads for any entry-only web, regardless
    // of traversal order or which definition happened to become the union-find root.
    let mut ids = vec![None; slot.writes.len() + 1];
    for (index, &write) in slot.writes.iter().enumerate() {
        let web = web_for(result, &mut ids, slot, realigned, components.root(index + 1));
        web.writes.push(write);
        web.live_blocks.insert(block_of(write));
    }
    for (&read, local) in slot.reads.iter().zip(read_defs) {
        let block = block_of(read);
        let def = if let Some(local) = local {
            local
        } else if let InputDef::Reached(def) = blocks[block.0 as usize].input {
            def
        } else {
            return Err("stack read has no reaching definition".into());
        };
        let web = web_for(result, &mut ids, slot, realigned, components.root(def));
        web.has_entry |= components.root(def) == components.root(0);
        web.reads.push(read);
        if local.is_some() {
            web.live_blocks.insert(block);
        }
    }

    // Backward liveness starts only at reads of the block input. Every predecessor
    // contributes a reaching definition to that web; stop on its last store. In blocks
    // without a store, live_blocks also marks work already done for the web.
    for (block, state) in blocks.iter().enumerate() {
        let InputDef::Reached(def) = state.input else {
            continue;
        };
        let block = BlockId(block as u32);
        let web = web_for(result, &mut ids, slot, realigned, components.root(def));
        if web.live_blocks.insert(block) || state.last_write.is_some() {
            pending.push(block);
        }
        while let Some(block) = pending.pop() {
            for from in pred.of(block) {
                budget.spend(1)?;
                if web.live_blocks.insert(from) && blocks[from.0 as usize].last_write.is_none() {
                    pending.push(from);
                }
            }
        }
    }
    Ok(())
}

pub(super) fn split(
    f: &Function,
    frame: &Frame,
) -> Result<Vec<ScopedSlot>, String> {
    let mut slots = frame.slots.values().map(|slot| (None, slot))
        .chain(frame.realigned_slots.values().map(|slot| (frame.realigned_anchor(), slot)))
        .filter(|(_, slot)| slot.lifetime == SlotLifetime::NonEscaping)
        .peekable();
    let mut result = Vec::new();
    if slots.peek().is_some() {
        // The input has already been verified, including structural reachability.
        let mut budget = Budget(MAX_WORK);
        let pred = Predecessors::new(f, &mut budget)?;
        for (realigned, slot) in slots {
            split_slot(f, &pred, slot, realigned, &mut result, &mut budget)?;
        }
    }
    Ok(result)
}
