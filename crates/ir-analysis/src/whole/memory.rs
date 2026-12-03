//! Optional Linux process-wide high-water observations, never input to any analysis.
use crate::index::Pc;
use ir_core::provenance::Address;
use serde::Serialize;
use std::{fs::File, io::{Read, Seek}, time::{Duration, Instant}};

#[derive(Serialize)]
pub struct HighWater {
    pub phase: &'static str,
    /// A multi-function region is named by its first member, not charged to that function.
    pub entry: Option<Pc>,
    pub members: usize,
    pub hwm_kib: u64,
    pub current_kib: u64,
}

pub(super) struct Tracker {
    file: Option<File>,
    buf: String,
    pub samples: Vec<HighWater>,
    pub overhead: Duration,
}

impl Tracker {
    pub fn new(enabled: bool) -> Self {
        let file = (enabled && cfg!(target_os = "linux")).then(|| File::open("/proc/self/status").ok()).flatten();
        Self {file,buf:String::new(),samples:Vec::new(),overhead:Duration::ZERO}
    }

    pub fn sample(&mut self, phase: &'static str, entry: Option<Address>, members: usize) {
        let Some(file)=self.file.as_mut() else { return };
        let start=Instant::now();
        self.buf.clear();
        if file.rewind().and_then(|_| file.read_to_string(&mut self.buf)).is_err() {
            self.file=None;
            return;
        }
        let kib=|key|self.buf.lines().find_map(|s|s.strip_prefix(key))?.split_whitespace().next()?.parse().ok();
        if let (Some(hwm_kib),Some(current_kib))=(kib("VmHWM:"),kib("VmRSS:"))
            && self.samples.last().is_none_or(|s| s.hwm_kib < hwm_kib) {
            self.samples.push(HighWater{phase,entry:entry.map(Into::into),members,hwm_kib,current_kib});
        }
        self.overhead+=start.elapsed();
    }
}
