//! Candidate and frozen finite byte DFAs, plus the strict 9-state UTF-8 reference.
use super::word::{WordArena, WordId};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct StateId(pub u32);

/// Uncertified DFA proposed by observation-table learning.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CandidateDfa {
    pub initial: StateId,
    pub accepting: Vec<bool>,
    /// Total transition table: `transitions[state][byte]`.
    pub transitions: Vec<[StateId; 256]>,
    pub access_words: Vec<WordId>,
    pub distinguishing_suffixes: Vec<WordId>,
}

impl CandidateDfa {
    /// Checks state table bounds before returning acceptance; `None` if malformed.
    pub fn accepts(&self, word: &[u8]) -> Option<bool> {
        let s = self.run(word)?;
        self.accepting.get(s.0 as usize).copied()
    }

    /// Checks state table bounds on every transition; `None` if malformed.
    pub fn run(&self, word: &[u8]) -> Option<StateId> {
        let n = self.transitions.len();
        if n == 0 || self.accepting.len() != n || (self.initial.0 as usize) >= n {
            return None;
        }
        let mut s = self.initial;
        for &b in word {
            let next = self.transitions.get(s.0 as usize)?[usize::from(b)];
            if (next.0 as usize) >= n {
                return None;
            }
            s = next;
        }
        Some(s)
    }

    pub fn state_count(&self) -> usize {
        self.transitions.len()
    }
}

/// Reference DFA frozen with an explicit scalar-equivalence identifier and
/// content digest over the automaton tables so distinct DFAs cannot collide.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FrozenDfa {
    spec_id: u64,
    content_hash: u64,
    dfa: CandidateDfa,
}

fn dfa_content_hash(dfa: &CandidateDfa) -> u64 {
    // Deterministic FNV-1a 64-bit digest over initial state, accept bits, and transitions.
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mix = |h: &mut u64, byte: u8| {
        *h ^= u64::from(byte);
        *h = h.wrapping_mul(0x0100_0000_01b3);
    };
    for b in dfa.initial.0.to_le_bytes() {
        mix(&mut h, b);
    }
    for &acc in &dfa.accepting {
        mix(&mut h, u8::from(acc));
    }
    for row in &dfa.transitions {
        for &target in row {
            for b in target.0.to_le_bytes() {
                mix(&mut h, b);
            }
        }
    }
    h
}

impl FrozenDfa {
    /// Freezes a validated candidate DFA under an explicit scalar-to-DFA
    /// theorem identifier (`spec_id`). Validates all transitions, access words,
    /// and distinguishing suffix IDs.
    pub fn freeze_with_certificate(
        spec_id: u64,
        dfa: CandidateDfa,
        arena: &WordArena,
    ) -> Result<Self, &'static str> {
        let n = dfa.transitions.len();
        if n == 0 || dfa.accepting.len() != n || dfa.access_words.len() != n {
            return Err("malformed DFA state, accepting, or access-word tables");
        }
        if (dfa.initial.0 as usize) >= n {
            return Err("initial state out of range");
        }
        for row in &dfa.transitions {
            if row.iter().any(|s| (s.0 as usize) >= n) {
                return Err("transition target out of range");
            }
        }
        if dfa.distinguishing_suffixes.is_empty()
            || arena.get(dfa.distinguishing_suffixes[0]) != Some(&[][..])
        {
            return Err("distinguishing suffixes must retain empty suffix at index 0");
        }
        for &sid in &dfa.distinguishing_suffixes {
            if arena.get(sid).is_none() {
                return Err("unknown distinguishing suffix ID");
            }
        }
        let mut reached = vec![false; n];
        for &wid in &dfa.access_words {
            let Some(word) = arena.get(wid) else {
                return Err("unknown access word ID");
            };
            let Some(st) = dfa.run(word).map(|s| s.0 as usize) else {
                return Err("malformed DFA transition during access-word check");
            };
            if reached[st] {
                return Err("duplicate access word target state");
            }
            reached[st] = true;
        }
        let content_hash = dfa_content_hash(&dfa);
        Ok(Self {
            spec_id,
            content_hash,
            dfa,
        })
    }

    pub fn spec_id(&self) -> u64 {
        self.spec_id
    }

    pub fn content_hash(&self) -> u64 {
        self.content_hash
    }

    pub fn identity(&self) -> (u64, u64) {
        (self.spec_id, self.content_hash)
    }

    pub fn dfa(&self) -> &CandidateDfa {
        &self.dfa
    }

    pub fn accepts(&self, word: &[u8]) -> bool {
        self.dfa.accepts(word).unwrap_or(false)
    }

    pub fn run(&self, word: &[u8]) -> StateId {
        self.dfa.run(word).unwrap_or(self.dfa.initial)
    }
}

/// Canonical strict UTF-8 residual classes (§4a.2).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
#[repr(u32)]
pub enum Utf8Reference {
    A = 0,
    C1 = 1,
    C2 = 2,
    C3 = 3,
    E0 = 4,
    Ed = 5,
    F0 = 6,
    F4 = 7,
    D = 8,
}

impl Utf8Reference {
    pub const COUNT: usize = 9;

    pub fn step(self, b: u8) -> Self {
        use Utf8Reference::*;
        match self {
            A => match b {
                0x00..=0x7F => A,
                0xC2..=0xDF => C1,
                0xE0 => E0,
                0xE1..=0xEC | 0xEE..=0xEF => C2,
                0xED => Ed,
                0xF0 => F0,
                0xF1..=0xF3 => C3,
                0xF4 => F4,
                _ => D,
            },
            C1 => if (0x80..=0xBF).contains(&b) { A } else { D },
            C2 => if (0x80..=0xBF).contains(&b) { C1 } else { D },
            C3 => if (0x80..=0xBF).contains(&b) { C2 } else { D },
            E0 => if (0xA0..=0xBF).contains(&b) { C1 } else { D },
            Ed => if (0x80..=0x9F).contains(&b) { C1 } else { D },
            F0 => if (0x90..=0xBF).contains(&b) { C2 } else { D },
            F4 => if (0x80..=0x8F).contains(&b) { C2 } else { D },
            D => D,
        }
    }

    pub fn accepts_bytes(bytes: &[u8]) -> bool {
        let mut s = Self::A;
        for &b in bytes {
            s = s.step(b);
        }
        s == Self::A
    }
}

/// The 6-suffix distinguishing set from §4a.2 (for fixture verification only —
/// never handed to the learner as an oracle).
pub fn canonical_utf8_suffixes(arena: &mut WordArena) -> Option<Vec<WordId>> {
    let raw: [&[u8]; 6] = [
        &[],
        &[0x80],
        &[0x80, 0x80],
        &[0xA0, 0x80],
        &[0x80, 0x80, 0x80],
        &[0x90, 0x80, 0x80],
    ];
    raw.into_iter().map(|s| arena.intern(s)).collect()
}

/// Builds the 9-state strict UTF-8 reference `CandidateDfa` with valid access words.
pub fn strict_utf8_dfa(arena: &mut WordArena) -> Option<CandidateDfa> {
    let states = [
        Utf8Reference::A,
        Utf8Reference::C1,
        Utf8Reference::C2,
        Utf8Reference::C3,
        Utf8Reference::E0,
        Utf8Reference::Ed,
        Utf8Reference::F0,
        Utf8Reference::F4,
        Utf8Reference::D,
    ];
    let access_raw: [&[u8]; 9] = [
        &[],
        &[0xC2],
        &[0xE1],
        &[0xF1],
        &[0xE0],
        &[0xED],
        &[0xF0],
        &[0xF4],
        &[0x80],
    ];
    let mut transitions = Vec::with_capacity(Utf8Reference::COUNT);
    for st in states {
        let mut row = [StateId(0); 256];
        for b in 0u8..=255 {
            row[usize::from(b)] = StateId(st.step(b) as u32);
        }
        transitions.push(row);
    }
    let mut accepting = vec![false; Utf8Reference::COUNT];
    accepting[Utf8Reference::A as usize] = true;
    let access_words: Vec<WordId> = access_raw
        .into_iter()
        .map(|w| arena.intern(w))
        .collect::<Option<_>>()?;
    let distinguishing_suffixes = canonical_utf8_suffixes(arena)?;
    Some(CandidateDfa {
        initial: StateId(Utf8Reference::A as u32),
        accepting,
        transitions,
        access_words,
        distinguishing_suffixes,
    })
}
