use std::collections::BTreeMap;

use crate::{PublishedSummary, Pc};

/// A borrowed callee directory. Entries are visited in `Pc` order; neither the
/// directory nor the summaries are copied.
#[derive(Clone, Copy)]
pub struct CalleeView<'i, 'a> {
    rows: &'i BTreeMap<Pc, &'a PublishedSummary>,
}

impl<'i, 'a> CalleeView<'i, 'a> {
    pub fn new(rows: &'i BTreeMap<Pc, &'a PublishedSummary>) -> Self { Self { rows } }

    pub fn get(&self, entry: Pc) -> Option<&'a PublishedSummary> { self.rows.get(&entry).copied() }

    pub fn contains_key(&self, entry: Pc) -> bool { self.rows.contains_key(&entry) }

    pub fn keys(&self) -> impl ExactSizeIterator<Item = Pc> + DoubleEndedIterator + 'i {
        self.rows.keys().copied()
    }

    pub fn values(&self) -> impl ExactSizeIterator<Item = &'a PublishedSummary> + DoubleEndedIterator + 'i {
        self.rows.values().copied()
    }

    pub fn len(&self) -> usize { self.rows.len() }

    pub fn is_empty(&self) -> bool { self.rows.is_empty() }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (Pc, &'a PublishedSummary)> + DoubleEndedIterator + 'i {
        self.rows.iter().map(|(&entry, &summary)| (entry, summary))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn returns_original_summaries_in_pc_order() {
        let empty = BTreeMap::new();
        assert!(CalleeView::new(&empty).is_empty());
        let later = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(1, 0x10);
            fixture
        };
        let earlier = {
            let mut fixture = PublishedSummary::fixture();
            fixture.edit_identity().entry = Pc(0, 0x20);
            fixture
        };
        let rows = BTreeMap::from([(later.entry, &later), (earlier.entry, &earlier)]);
        let view = CalleeView::new(&rows);
        assert_eq!(view.len(), 2);
        assert!(!view.is_empty());
        assert!(view.get(Pc(0, later.entry.1)).is_none());
        assert!(std::ptr::eq(view.get(later.entry).expect("later row"), &later));
        let mut rows = view.iter();
        for expected in [&earlier, &later] {
            let (entry, row) = rows.next().expect("row in Pc order");
            assert_eq!(entry, expected.entry);
            assert!(std::ptr::eq(row, expected));
        }
        assert!(rows.next().is_none());
    }
}
