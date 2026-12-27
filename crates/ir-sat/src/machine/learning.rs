//! Bounded observation-tree refinement. Reachable states require replayed access words.
pub mod symbolic;
pub mod tree;
pub const MAX_CELLS: usize = 4;
pub const MAX_STATES: usize = 2048;

// A basis key is copied frequently during replay. Keep even four-cell keys
// inline, and distinguish a one-element tuple from the legacy scalar wire form.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct State {
    values: [u64; MAX_CELLS],
    tuple_len: usize,
}

impl State {
    pub fn scalar(value: u64) -> Self {
        let mut values = [0; MAX_CELLS];
        values[0] = value;
        Self {
            values,
            tuple_len: 0,
        }
    }

    pub fn cells(&self) -> &[u64] {
        &self.values[..self.tuple_len.max(1)]
    }

    pub fn tuple(v: &[u64]) -> Result<Self, String> {
        if !(1..=MAX_CELLS).contains(&v.len()) {
            return Err("initial must contain 1..=4 values".into());
        }
        Ok(Self {
            values: [0; MAX_CELLS],
            tuple_len: v.len(),
        }
        .with_cells(v))
    }
    pub fn tuple_len(self) -> usize {
        self.tuple_len
    }
    pub fn cells_mut(&mut self) -> &mut [u64] {
        &mut self.values[..self.tuple_len.max(1)]
    }
    fn with_cells(mut self, cells: &[u64]) -> Self {
        self.values[..self.tuple_len.max(1)].copy_from_slice(cells);
        self
    }
}

impl std::fmt::Display for State {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.tuple_len == 0 {
            write!(f, "{}", self.values[0])
        } else {
            write!(f, "{:?}", self.cells())
        }
    }
}
#[derive(Clone, Copy, Debug)]
pub struct Basis {
    pub initial: State,
    pub max_states: usize,
    pub observations: usize,
    pub max_refinements: usize,
}
// Charge retained history and output before cloning words or expanding
// decision trees. A state count alone does not bound the sum of word lengths.
struct HistoryBudget(usize);

impl HistoryBudget {
    fn new() -> Self {
        Self(1 << 20)
    }

    fn charge(&mut self, units: usize) -> Result<(), String> {
        self.0 = self.0.checked_sub(units).ok_or(
            "incomplete equivalence: aggregate replay and transition output budget exceeded",
        )?;
        Ok(())
    }

    fn replay(&mut self, prefix: usize, letter_units: usize) -> Result<(), String> {
        self.charge(32 + (prefix + 1) * letter_units)
    }
}

#[cfg(test)]
#[test]
fn deep_history_fails_before_materializing_a_large_basis() {
    for units in [1, 9] {
        let mut budget = HistoryBudget::new();
        let err = (0..MAX_STATES)
            .try_for_each(|depth| budget.replay(depth, units))
            .expect_err("a long chain must not accumulate unbounded copied words");
        assert!(err.contains("incomplete equivalence") && err.contains("replay"));
    }
}
