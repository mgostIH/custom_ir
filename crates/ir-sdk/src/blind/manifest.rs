//! Frozen 10-arm experimental manifest with orthogonal single-intervention flags.

use serde::{Deserialize, Serialize};

use crate::blind::spec::BlindArm;

/// Evidence-sharing policy across hypotheses within one task run.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SharingMode {
    S0,
    S1,
    S2,
}

impl SharingMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::S0 => "S0",
            Self::S1 => "S1",
            Self::S2 => "S2",
        }
    }
}

/// Orthogonal feature vector defining a single blind-evaluation arm.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ArmManifest {
    pub arm: BlindArm,
    pub transition: bool,
    pub algebra: bool,
    pub residual_lstar: bool,
    pub ice_horn: bool,
    pub adaptive_scheduler: bool,
    pub sharing: SharingMode,
}

impl ArmManifest {
    /// Count how many orthogonal axes differ between two arm manifests.
    pub const fn hamming_distance(self, other: Self) -> usize {
        (self.transition != other.transition) as usize
            + (self.algebra != other.algebra) as usize
            + (self.residual_lstar != other.residual_lstar) as usize
            + (self.ice_horn != other.ice_horn) as usize
            + (self.adaptive_scheduler != other.adaptive_scheduler) as usize
            + (self.sharing as u8 != other.sharing as u8) as usize
    }

    /// True when this arm requires the Wave 2 engine hook (`D..F1`).
    pub const fn requires_engine_hook(self) -> bool {
        self.residual_lstar || self.ice_horn || self.adaptive_scheduler || !matches!(self.sharing, SharingMode::S1)
    }
}

/// Complete frozen manifest table for all 10 arms.
pub const ARM_MANIFESTS: [ArmManifest; 10] = [
    ArmManifest {
        arm: BlindArm::A,
        transition: false,
        algebra: false,
        residual_lstar: false,
        ice_horn: false,
        adaptive_scheduler: false,
        sharing: SharingMode::S1,
    },
    ArmManifest {
        arm: BlindArm::B,
        transition: true,
        algebra: false,
        residual_lstar: false,
        ice_horn: false,
        adaptive_scheduler: false,
        sharing: SharingMode::S1,
    },
    ArmManifest {
        arm: BlindArm::C,
        transition: true,
        algebra: true,
        residual_lstar: false,
        ice_horn: false,
        adaptive_scheduler: false,
        sharing: SharingMode::S1,
    },
    ArmManifest {
        arm: BlindArm::D,
        transition: true,
        algebra: true,
        residual_lstar: true,
        ice_horn: false,
        adaptive_scheduler: false,
        sharing: SharingMode::S1,
    },
    ArmManifest {
        arm: BlindArm::E,
        transition: true,
        algebra: true,
        residual_lstar: true,
        ice_horn: true,
        adaptive_scheduler: false,
        sharing: SharingMode::S1,
    },
    ArmManifest {
        arm: BlindArm::F,
        transition: true,
        algebra: true,
        residual_lstar: true,
        ice_horn: true,
        adaptive_scheduler: true,
        sharing: SharingMode::S1,
    },
    ArmManifest {
        arm: BlindArm::E0,
        transition: true,
        algebra: true,
        residual_lstar: true,
        ice_horn: true,
        adaptive_scheduler: false,
        sharing: SharingMode::S0,
    },
    ArmManifest {
        arm: BlindArm::E1,
        transition: true,
        algebra: true,
        residual_lstar: true,
        ice_horn: true,
        adaptive_scheduler: false,
        sharing: SharingMode::S2,
    },
    ArmManifest {
        arm: BlindArm::F0,
        transition: true,
        algebra: true,
        residual_lstar: true,
        ice_horn: true,
        adaptive_scheduler: true,
        sharing: SharingMode::S0,
    },
    ArmManifest {
        arm: BlindArm::F1,
        transition: true,
        algebra: true,
        residual_lstar: true,
        ice_horn: true,
        adaptive_scheduler: true,
        sharing: SharingMode::S2,
    },
];

/// All 9 paired single-intervention edges in the ablation lattice.
pub const PAIRED_EDGES: [(BlindArm, BlindArm); 9] = [
    (BlindArm::A, BlindArm::B),
    (BlindArm::B, BlindArm::C),
    (BlindArm::C, BlindArm::D),
    (BlindArm::D, BlindArm::E),
    (BlindArm::E, BlindArm::F),
    (BlindArm::E0, BlindArm::E1),
    (BlindArm::E0, BlindArm::F0),
    (BlindArm::E1, BlindArm::F1),
    (BlindArm::F0, BlindArm::F1),
];

/// Look up the frozen manifest entry for `arm`.
pub const fn arm_manifest(arm: BlindArm) -> ArmManifest {
    let idx = match arm {
        BlindArm::A => 0,
        BlindArm::B => 1,
        BlindArm::C => 2,
        BlindArm::D => 3,
        BlindArm::E => 4,
        BlindArm::F => 5,
        BlindArm::E0 => 6,
        BlindArm::E1 => 7,
        BlindArm::F0 => 8,
        BlindArm::F1 => 9,
    };
    ARM_MANIFESTS[idx]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn manifest_covers_all_unique_arms_and_nine_hamming_one_edges() {
        assert_eq!(ARM_MANIFESTS.len(), BlindArm::ALL.len());
        for (i, a) in ARM_MANIFESTS.iter().enumerate() {
            assert_eq!(arm_manifest(a.arm), *a);
            assert_eq!(a.arm, BlindArm::ALL[i]);
            for b in &ARM_MANIFESTS[i + 1..] {
                assert_ne!(
                    a.hamming_distance(*b),
                    0,
                    "duplicate manifest flags for {} and {}",
                    a.arm,
                    b.arm
                );
            }
        }
        assert_eq!(PAIRED_EDGES.len(), 9);
        for (left, right) in PAIRED_EDGES {
            let dist = arm_manifest(left).hamming_distance(arm_manifest(right));
            assert_eq!(
                dist, 1,
                "edge {left}->{right} must have Hamming distance 1, got {dist}"
            );
        }
        assert!(!arm_manifest(BlindArm::A).requires_engine_hook());
        assert!(!arm_manifest(BlindArm::B).requires_engine_hook());
        assert!(!arm_manifest(BlindArm::C).requires_engine_hook());
        for arm in [
            BlindArm::D,
            BlindArm::E,
            BlindArm::F,
            BlindArm::E0,
            BlindArm::E1,
            BlindArm::F0,
            BlindArm::F1,
        ] {
            assert!(arm_manifest(arm).requires_engine_hook());
        }
    }
}
