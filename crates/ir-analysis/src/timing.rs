//! Optional, exclusive phase measurements. Drop guards count failing paths too.
use std::time::{Duration, Instant};

pub(crate) struct Timer<'a>(Option<(&'a mut Duration, Instant)>);

impl<'a> Timer<'a> {
    pub(crate) fn new(total: Option<&'a mut Duration>) -> Self {
        Self(total.map(|total| (total, Instant::now())))
    }
}

impl Drop for Timer<'_> {
    fn drop(&mut self) {
        if let Some((total, start)) = self.0.take() {
            *total += start.elapsed();
        }
    }
}

/// Disjoint subsets of the kernel's total time. No timing data enters a type or an index record.
#[derive(Default)]
pub(crate) struct KernelPhases {
    pub rule_setup: Duration,
    pub variance_closure: Duration,
    pub affine_projection: Duration,
    pub sketch_record: Duration,
    pub scalar_evidence: Duration,
}
