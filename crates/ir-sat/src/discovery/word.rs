//! Bounded byte-word interning for residual-language discovery.
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct WordId(pub u32);

#[derive(Clone, Copy, Debug)]
pub(crate) struct WordCheckpoint(usize);

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WordArena {
    words: Vec<Box<[u8]>>,
    intern: BTreeMap<Box<[u8]>, WordId>,
    total_bytes: usize,
    max_word_len: usize,
    max_total_bytes: usize,
}

impl WordArena {
    pub fn new(max_word_len: usize, max_total_bytes: usize) -> Self {
        let mut arena = Self {
            words: Vec::new(),
            intern: BTreeMap::new(),
            total_bytes: 0,
            max_word_len,
            max_total_bytes,
        };
        let _ = arena.intern(&[]);
        arena
    }

    pub fn empty(&self) -> WordId {
        WordId(0)
    }

    pub fn len(&self) -> usize {
        self.words.len()
    }

    pub(crate) fn checkpoint(&self) -> WordCheckpoint {
        WordCheckpoint(self.words.len())
    }

    pub(crate) fn rollback(&mut self, cp: WordCheckpoint) {
        while self.words.len() > cp.0 {
            if let Some(removed) = self.words.pop() {
                self.total_bytes = self.total_bytes.saturating_sub(removed.len());
                self.intern.remove(&removed);
            }
        }
    }

    pub fn is_empty(&self) -> bool {
        self.words.is_empty()
    }

    pub fn total_bytes(&self) -> usize {
        self.total_bytes
    }

    pub fn get(&self, id: WordId) -> Option<&[u8]> {
        self.words.get(id.0 as usize).map(|b| &**b)
    }

    pub fn intern(&mut self, bytes: &[u8]) -> Option<WordId> {
        if let Some(&id) = self.intern.get(bytes) {
            return Some(id);
        }
        if bytes.len() > self.max_word_len {
            return None;
        }
        let next_bytes = self.total_bytes.checked_add(bytes.len())?;
        if next_bytes > self.max_total_bytes {
            return None;
        }
        let id = WordId(u32::try_from(self.words.len()).ok()?);
        let owned: Box<[u8]> = bytes.into();
        self.words.push(owned.clone());
        self.intern.insert(owned, id);
        self.total_bytes = next_bytes;
        Some(id)
    }

    pub fn append_byte(&mut self, prefix: WordId, byte: u8) -> Option<WordId> {
        let base = self.get(prefix)?;
        if base.len().checked_add(1)? > self.max_word_len {
            return None;
        }
        let mut buf = Vec::with_capacity(base.len() + 1);
        buf.extend_from_slice(base);
        buf.push(byte);
        self.intern(&buf)
    }

    pub fn prepend_byte(&mut self, byte: u8, suffix: WordId) -> Option<WordId> {
        let base = self.get(suffix)?;
        if base.len().checked_add(1)? > self.max_word_len {
            return None;
        }
        let mut buf = Vec::with_capacity(base.len() + 1);
        buf.push(byte);
        buf.extend_from_slice(base);
        self.intern(&buf)
    }

    pub fn concat(&mut self, prefix: WordId, suffix: WordId) -> Option<WordId> {
        let p = self.get(prefix)?;
        let s = self.get(suffix)?;
        let total = p.len().checked_add(s.len())?;
        if total > self.max_word_len {
            return None;
        }
        let mut buf = Vec::with_capacity(total);
        buf.extend_from_slice(p);
        buf.extend_from_slice(s);
        self.intern(&buf)
    }
}
