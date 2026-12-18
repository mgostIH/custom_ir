use super::*;

mod arguments;
mod callbacks;
mod fields;
mod publication;
mod slots;

use arguments::Arguments;
use callbacks::CallbackAnswer;
use fields::{FieldAnswer, FieldIndex};
use slots::{Dispatch, SlotEvidence, SlotIndex};

#[derive(Clone, Copy)]
struct Decoder<'a> {
    trampolines: &'a Evaluations<'a>,
    entry: &'a dyn Fn(Address) -> bool,
}

impl Decoder<'_> {
    fn decode(self, site: &IndirectSite, value: u64) -> Option<Address> {
        site.decode(value, self.trampolines).filter(|&target| (self.entry)(target))
    }
}

#[derive(Clone, Copy)]
struct Consumer<'a> {
    function: Address,
    item: &'a Collected,
    site: &'a IndirectSite,
}

struct JoinContext<'a, 'image, 'initial> {
    decoder: Decoder<'a>,
    image: Option<&'a ir_passes::ReadOnlyImage<'image>>,
    initial_data: Option<&'a ir_passes::ReadOnlyImage<'initial>>,
    premises: &'a dyn Fn(Address) -> CodePtrConditions,
    linked: &'a BTreeMap<u64, crate::DispatchTable>,
    callback_index: callback::Index<'a>,
    arguments: Arguments,
    values: &'a arguments::Values,
    fields: FieldIndex<'a>,
    slots: SlotIndex,
    leaf_runs: leaf::Runs,
    leaf_relays: BTreeMap<Address, Vec<(BlockId, leaf::Relay)>>,
}

/// The indirect edges and profile counts of the entire catalog.
/// `premises` supplies each row's declaration and receipt provenance for joins.
#[allow(clippy::too_many_arguments)]
pub(in crate::whole) fn join(
    boot_memory: Option<crate::BootMemory>,
    collected: &BTreeMap<Address, Collected>,
    trampolines: &Evaluations<'_>,
    entry: &dyn Fn(Address) -> bool,
    entry_pc: &dyn Fn(u64) -> bool,
    image: Option<&ir_passes::ReadOnlyImage<'_>>,
    premises: &dyn Fn(Address) -> CodePtrConditions,
    linked: &BTreeMap<u64, crate::DispatchTable>,
    leaf_vtables: Option<leaf::LeafVtables<'_>>,
    initial_data: Option<&ir_passes::ReadOnlyImage<'_>>,
) -> Joined {
    let callback_index = callback::Index::new(collected, premises);
    let (values, arguments) = Arguments::new(collected, image.is_some(), premises);
    let fields = FieldIndex::new(collected, &values, premises);
    let slots = SlotIndex::new(collected, leaf_vtables, image, entry_pc, premises);
    let leaf_runs = leaf_vtables.map_or_else(leaf::Runs::default, |loader| {
        leaf::Runs::recover(loader, collected, entry, premises, image.map(|_| slots.scopes()))
    });
    let context = JoinContext { decoder: Decoder { trampolines, entry }, image, initial_data, premises, linked,
        callback_index, arguments, values: &values, fields, slots, leaf_runs, leaf_relays: BTreeMap::new() };
    publication::publish(context, boot_memory, collected)
}
