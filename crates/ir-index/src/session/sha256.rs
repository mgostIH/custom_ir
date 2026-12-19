//! Index-specific serialized evidence, independent of receipt encoding.
use arch_common::sha256::Sha256;

pub(crate) fn serialized(value: impl serde::Serialize) -> [u8; 32] {
    let mut hash = Sha256::new();
    serde_json::to_writer(&mut hash, &value).expect("index evidence serializes");
    hash.finish()
}
