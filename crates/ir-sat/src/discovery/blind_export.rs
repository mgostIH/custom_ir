//! Symbolic certificate export and standalone `ir-cert-check` verification bridge.
//!
//! Never claims [`ExportClassification::PortableMachine`] or
//! [`ExportClassification::PortableMath`] unless the isolated standalone
//! `ir-cert-check` process exits `0` on the exported packet. All unsupported
//! exports, budget overruns, missing checkers, or rejected packets downgrade
//! cleanly to [`ExportClassification::LiveTheoremOnly`].

use crate::proof::{
    Error as ProofError,
    export_v2::symbolic::{LratProfile, Packet, Standalone},
};

/// Wire length of the `LE64(expected.len())` frame header piped to `ir-cert-check`.
const FRAME_HEADER_BYTES: usize = size_of::<u64>();

/// Selects which standalone `ir-cert-check` grade must accept a packet.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PacketGrade {
    /// Mathematical theorem verified under `ir-cert-check math` (`Grade::Mathematical`).
    Math,
    /// Lifted machine equivalence theorem verified under `ir-cert-check lifted`.
    Machine,
}

/// Honest portability classification of a proved live theorem.
///
/// `sha256` hashes and `checker_work` counts the exact standalone framed input:
/// `LE64(packet.expected.len()) || packet.expected || packet.certificate`
/// (`8 + expected.len() + certificate.len()` bytes).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExportClassification {
    PortableMath {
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

fn framed_digest(packet: &Packet) -> [u8; 32] {
    let header = (packet.expected.len() as u64).to_le_bytes();
    arch_common::sha256::digest_parts([
        header.as_slice(),
        packet.expected.as_slice(),
        packet.certificate.as_slice(),
    ])
}

/// Verifies an already-exported symbolic `Packet` via the standalone
/// `ir-cert-check` process.
///
/// `checker_work` records and `max_packet_bytes` bounds the exact framed wire
/// byte count (`8 + expected.len() + certificate.len()`) accepted by the
/// standalone verifier process.
/// `sha256` hashes the exact framed stream (`LE64(expected.len()) || expected || certificate`).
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
    let Some(total_bytes) = FRAME_HEADER_BYTES
        .checked_add(packet.expected.len())
        .and_then(|n| n.checked_add(packet.certificate.len()))
    else {
        return ExportClassification::LiveTheoremOnly {
            reason: "packet size overflows usize".into(),
        };
    };
    if total_bytes > max_packet_bytes {
        return ExportClassification::LiveTheoremOnly {
            reason: format!("packet size {total_bytes} exceeds budget {max_packet_bytes}"),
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
        PacketGrade::Math => verifier.mathematical(packet),
        PacketGrade::Machine => verifier.lifted(packet),
    };
    if let Err(err) = verdict {
        return ExportClassification::LiveTheoremOnly {
            reason: format!("standalone checker rejected packet: {err}"),
        };
    }

    let bytes = packet.certificate.clone();
    let sha256 = framed_digest(packet);
    let checker_work = total_bytes as u64;
    match grade {
        PacketGrade::Math => ExportClassification::PortableMath {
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
