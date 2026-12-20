use std::{cell::Cell, collections::HashMap};

use ir_core::{ast::*, verify::verify};

/// Frame ABI for `ir_entry`. Cells are native-endian u64s; a value occupies
/// ceil(width/64) consecutive cells, least-significant limb first. The first
/// three cells hold the remaining block budget and the last dispatch context/PC.
/// Slots are allocated in declaration order, independent of sparse ValueIds.
pub struct Layout<'f> {
    constants: HashMap<ValueId, &'f Bits>,
    values: HashMap<ValueId, (usize, Width)>,
    words: usize,
}

impl<'f> Layout<'f> {
    pub fn new(f: &'f Function) -> Result<Self, String> {
        if f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::Observe(_))) {
            return Err("Cranelift does not support replay observers".into());
        }
        verify(f)?;
        if f.blocks.len() > crate::FUEL as usize {
            return Err("too many blocks for native ABI".into());
        }
        let mut words = 3usize;
        let mut values = HashMap::new();
        for binding in f.params.iter().chain(f.blocks.iter().flat_map(|b| {
            b.params
                .iter()
                .chain(b.insts.iter().flat_map(|i| &i.results))
        })) {
            values.insert(binding.id, (words, binding.width));
            words = words
                .checked_add(usize::from(binding.width.bits().div_ceil(64)))
                .ok_or("native frame size overflow")?;
        }
        if words > i32::MAX as usize / 8 {
            return Err("native frame exceeds CLIF address offset range".into());
        }
        for b in &f.blocks {
            u32::try_from(b.insts.len()).map_err(|_| "too many operations for callback site")?;
        }
        let constants = f
            .blocks
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|i| {
                if let Op::Const(v) = &i.op {
                    Some((i.results[0].id, v))
                } else {
                    None
                }
            })
            .collect();
        Ok(Self {
            values,
            words,
            constants,
        })
    }
    pub fn words(&self) -> usize {
        self.words
    }
    /// Cell offset of an SSA binding of the verified function.
    pub fn slot(&self, id: ValueId) -> usize {
        self.values[&id].0
    }
    pub fn width(&self, id: ValueId) -> Width {
        self.values[&id].1
    }
    pub fn constant(&self, id: ValueId) -> Option<&Bits> {
        self.constants.get(&id).copied()
    }
    pub(crate) fn load(&self, cells: &[Cell<u64>], id: ValueId) -> Bits {
        if let Some(value) = self.constant(id) {
            return value.clone();
        }
        let (at, width) = self.values[&id];
        if width.bits() <= 64 {
            return Bits::from_u64(width, cells[at].get());
        }
        let bytes: Vec<_> = cells[at..at + usize::from(width.bits().div_ceil(64))]
            .iter()
            .flat_map(|c| c.get().to_le_bytes())
            .collect();
        Bits::from_le_bytes(width, &bytes)
    }
    pub(crate) fn store(&self, cells: &[Cell<u64>], id: ValueId, value: &Bits) {
        let (at, width) = self.values[&id];
        debug_assert_eq!(width, value.width());
        if let Some(big) = value.as_biguint() {
            let mut digits = big.iter_u64_digits();
            for cell in &cells[at..at + usize::from(width.bits().div_ceil(64))] {
                cell.set(digits.next().unwrap_or(0));
            }
        } else {
            cells[at].set(value.low_u64());
        }
    }
}
