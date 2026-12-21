//! One admission witness per catalog slot, independent of the bounded byte
//! cache. A missing encoding permits rediscovery; a different artifact never does.
use super::*;
use ir_analysis::{CanonicalBody, body::BodySeal};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct IntegrityError(Address);

impl From<IntegrityError> for String {
    fn from(error: IntegrityError) -> Self {
        format!("body integrity error: canonical discovery changed at {} between passes", address(error.0))
    }
}

#[derive(Debug)]
pub(super) enum ReloadError {
    Unavailable(String),
    Integrity(IntegrityError),
}

impl From<IntegrityError> for ReloadError {
    fn from(error: IntegrityError) -> Self { Self::Integrity(error) }
}

impl From<ReloadError> for String {
    fn from(error: ReloadError) -> Self {
        match error {
            ReloadError::Unavailable(message) => message,
            ReloadError::Integrity(error) => error.into(),
        }
    }
}

/// Optional analyses may abstain on I/O failure, never on a changed input.
pub(super) trait OptionalLoad<T> {
    fn optional(self) -> Result<Option<T>, IntegrityError>;
}
impl<T> OptionalLoad<T> for Result<T, ReloadError> {
    fn optional(self) -> Result<Option<T>, IntegrityError> {
        match self {
            Ok(body) => Ok(Some(body)),
            Err(ReloadError::Unavailable(_)) => Ok(None),
            Err(ReloadError::Integrity(error)) => Err(error),
        }
    }
}

/// The discovery can also return peer bodies. Bind *all* keys and IDs, not
/// just the selected root, without retaining its peers or any of their IR.
fn binding(entry: Address, found: &Discovery) -> [u8; 32] {
    let mut sha = arch_common::sha256::Sha256::new();
    sha.update(b"custom-ir-discovery-v1\0");
    sha.update(&entry.context.0.to_le_bytes());
    sha.update(&entry.pc.to_le_bytes());
    sha.update(&[found.graph.static_only_reads as u8]);
    sha.update(&(found.bodies.len() as u64).to_le_bytes());
    for (at, body) in &found.bodies {
        sha.update(&at.context.0.to_le_bytes());
        sha.update(&at.pc.to_le_bytes());
        sha.update(body.id().digest());
    }
    sha.finish()
}

pub(super) struct BodyStore {
    seal: BodySeal,
    binding: [u8; 32],
    stored: Option<cache::Stored>,
}

impl BodyStore {
    pub fn admit(entry: Address, found: &Discovery) -> Result<Self, IntegrityError> {
        let body = found.bodies.get(&entry).ok_or(IntegrityError(entry))?;
        if found.bodies.iter().any(|(at, b)| b.address() != *at) {
            return Err(IntegrityError(entry));
        }
        Ok(Self { seal: body.seal(), binding: binding(entry, found), stored: None })
    }

    pub fn binding(&self) -> &[u8; 32] { &self.binding }
    pub fn windows(&self) -> &[(Address, u64)] { self.seal.admitted_windows() }
    pub fn cached(&self) -> bool { self.stored.is_some() }
    pub fn evict(&mut self) { self.stored = None; }

    fn check_body(&self, body: &CanonicalBody) -> Result<(), IntegrityError> {
        if body.id() != self.seal.id() { return Err(IntegrityError(body.address())); }
        Ok(())
    }

    pub fn encode(&self, body: &CanonicalBody, limit: usize) -> Result<cache::Encoded, IntegrityError> {
        self.check_body(body)?;
        Ok(cache::Encoded::new(body, self.binding, limit))
    }

    pub fn keep(&mut self, cache: &mut cache::Cache, body: &CanonicalBody, encoded: Option<cache::Encoded>)
        -> Result<(), IntegrityError> {
        self.check_body(body)?;
        self.stored = match encoded {
            Some(encoded) => cache.store_encoded(encoded),
            None => cache.store(body, self.binding),
        };
        Ok(())
    }

    fn validate(&self, entry: Address, body: Arc<CanonicalBody>, binding: [u8; 32])
        -> Result<Arc<CanonicalBody>, IntegrityError> {
        if body.address() != entry || binding != self.binding { return Err(IntegrityError(entry)); }
        self.check_body(&body)?;
        Ok(body)
    }

    fn restore(&self, entry: Address, hit: cache::Decoded) -> Result<Arc<CanonicalBody>, IntegrityError> {
        let artifact = hit.map_err(|_| IntegrityError(entry))?;
        let body = self.seal.restore(artifact.function, artifact.source).map_err(|_| IntegrityError(entry))?;
        self.validate(entry, Arc::new(body), artifact.binding)
    }

    pub fn rediscover(&self, entry: Address, load: &mut impl FnMut(Address) -> Result<Discovery, String>)
        -> Result<Arc<CanonicalBody>, ReloadError> {
        let mut found = load(entry).map_err(|e| ReloadError::Unavailable(format!("reloading {}: {e}", address(entry))))?;
        let stamp = binding(entry, &found);
        let body = found.bodies.remove(&entry).ok_or(IntegrityError(entry))?;
        Ok(self.validate(entry, body, stamp)?)
    }

    /// Speculation can miss without invoking the scheduler's loader. A hit
    /// must still validate before prescanning, even if never requested later.
    pub fn ahead(&self, entry: Address, cache: &Mutex<cache::Cache>, scratch: &mut Vec<u8>)
        -> Result<Option<Arc<CanonicalBody>>, IntegrityError> {
        self.stored.as_ref().and_then(|record| cache::Cache::body_ahead(cache, record, scratch))
            .map(|hit| self.restore(entry, hit)).transpose()
    }

    pub fn plan(&self, entry: Address, cache: &mut cache::Cache, load: &mut impl FnMut(Address) -> Result<Discovery, String>)
        -> Result<Arc<CanonicalBody>, ReloadError> {
        if let Some(hit) = self.stored.as_ref().and_then(|record| cache.body(record)) {
            return Ok(self.restore(entry, hit)?);
        }
        cache.profile.reloads += 1;
        self.rediscover(entry, load)
    }

    pub fn take(&mut self, entry: Address, cache: &Mutex<cache::Cache>, load: &mut impl FnMut(Address) -> Result<Discovery, String>)
        -> Result<Arc<CanonicalBody>, ReloadError> {
        if let Some(hit) = self.stored.take().and_then(|record| cache::Cache::take(cache, record)) {
            return Ok(self.restore(entry, hit)?);
        }
        schedule::lock(cache).profile.reloads += 1;
        self.rediscover(entry, load)
    }
}

impl<P> CatalogEntry<P> {
    pub(super) fn store(&self) -> &BodyStore { self.body.as_ref().expect("admitted catalog member") }
}
