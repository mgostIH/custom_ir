//! Symbolic certificate export and standalone `ir-cert-check` verification bridge.
//!
//! Never claims [`ExportClassification::PortableMachine`] or
//! [`ExportClassification::PortableOriginalIr`] unless the isolated standalone
//! `ir-cert-check` process exits `0` on the exported packet. All unsupported
//! exports, budget overruns, missing checkers, or rejected packets downgrade
//! cleanly to [`ExportClassification::LiveTheoremOnly`].

use crate::proof::{
    Error as ProofError,
    export_v2::symbolic::{LratProfile, Packet, Standalone},
};

/// Selects which standalone `ir-cert-check` grade must accept a packet.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PacketGrade {
    /// Original-IR or mathematical theorem verified under `ir-cert-check math`.
    OriginalIr,
    /// Lifted machine equivalence theorem verified under `ir-cert-check lifted`.
    Machine,
}

/// Honest portability classification of a proved live theorem.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExportClassification {
    PortableOriginalIr {
        bytes: Vec<u8>,
        sha256: [u8; 32],
        checker_work: u64,
    },
    PortableMachine {
        bytes: Vec<u8>,
        sha256: [u8; 32],
        checker_work: u64,
    },
    LiveTheoremOnly {
        reason: String,
    },
}

/// Verifies an already-exported symbolic `Packet` via the standalone
/// `ir-cert-check` process.
///
/// `checker_work` records the exact wire byte count (expected + certificate)
/// accepted by the standalone verifier process.
/// Pass a cached `Some(&Standalone)` across multiple tasks to avoid rebuilding
/// the standalone checker binary per task.
pub fn verify_packet_standalone(
    grade: PacketGrade,
    packet: &Packet,
    checker: Option<&Standalone>,
    max_packet_bytes: usize,
) -> ExportClassification {
    if max_packet_bytes == 0 {
        return ExportClassification::LiveTheoremOnly {
            reason: "export byte budget exhausted".into(),
        };
    }
    if packet.expected.is_empty() || packet.certificate.is_empty() {
        return ExportClassification::LiveTheoremOnly {
            reason: "empty symbolic packet".into(),
        };
    }
    let total_bytes = packet.expected.len().saturating_add(packet.certificate.len());
    if total_bytes > max_packet_bytes {
        return ExportClassification::LiveTheoremOnly {
            reason: format!(
                "packet size {total_bytes} exceeds budget {max_packet_bytes}"
            ),
        };
    }

    let owned_checker;
    let verifier = if let Some(existing) = checker {
        existing
    } else {
        match Standalone::build() {
            Ok(built) => {
                owned_checker = built;
                &owned_checker
            }
            Err(err) => {
                return ExportClassification::LiveTheoremOnly {
                    reason: format!("standalone checker unavailable: {err}"),
                };
            }
        }
    };

    let verdict = match grade {
        PacketGrade::OriginalIr => verifier.mathematical(packet),
        PacketGrade::Machine => verifier.lifted(packet),
    };
    if let Err(err) = verdict {
        return ExportClassification::LiveTheoremOnly {
            reason: format!("standalone checker rejected packet: {err}"),
        };
    }

    let bytes = packet.certificate.clone();
    let sha256 = arch_common::sha256::digest(&bytes);
    let checker_work = total_bytes as u64;
    match grade {
        PacketGrade::OriginalIr => ExportClassification::PortableOriginalIr {
            bytes,
            sha256,
            checker_work,
        },
        PacketGrade::Machine => ExportClassification::PortableMachine {
            bytes,
            sha256,
            checker_work,
        },
    }
}

/// Exports a theorem using `export_v2::symbolic` (defaulting to
/// [`LratProfile::RupOnly`]) and classifies it strictly via standalone
/// `ir-cert-check` acceptance.
pub fn try_export_and_verify_standalone(
    grade: PacketGrade,
    checker: Option<&Standalone>,
    max_packet_bytes: usize,
    export: impl FnOnce(LratProfile) -> Result<Packet, ProofError>,
) -> ExportClassification {
    if max_packet_bytes == 0 {
        return ExportClassification::LiveTheoremOnly {
            reason: "export byte budget exhausted".into(),
        };
    }
    let packet = match export(LratProfile::RupOnly) {
        Ok(packet) => packet,
        Err(err) => {
            return ExportClassification::LiveTheoremOnly {
                reason: format!("symbolic export failed: {err:?}"),
            };
        }
    };
    verify_packet_standalone(grade, &packet, checker, max_packet_bytes)
}
