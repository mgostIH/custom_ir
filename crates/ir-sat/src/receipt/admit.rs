//! One kernel for publication and reopening. The live graph is reconstructed
//! from original call terminators, not from a producer-selected edge list.
use super::*;
use arch_common::sha256::digest;
use ir_core::ast::{ContextId, Operand, Term};
use std::{
    fs::{self, File, OpenOptions},
    io::{Read, Write},
    path::{Component, Path, PathBuf},
};
use wire::{Digest, Manifest, Node, ProofRecord};

#[derive(Debug)]
pub struct Plan {
    pub(super) receipts: BTreeMap<Address, Admission>,
    pub(super) programs: BTreeMap<Address, Program>,
    pub(super) contracts: BTreeMap<Address, (Observation, wire::Domain)>,
    pub(super) interfaces: BTreeMap<Address, Arc<interface::Interface>>,
    pub(super) producers: BTreeMap<Address, Arc<bind::Producer>>,
    site_telemetry: BTreeMap<Address, crate::spec::EliminationTelemetry>,
    declarations: BTreeMap<PremiseId, Declared>,
    roots: Vec<Key<ProofTag>>,
}
impl Plan {
    pub fn entries(&self) -> impl Iterator<Item = (Address, &Admission)> {
        self.receipts.iter().map(|(&at, r)| (at, r))
    }
    /// Only the exact postcondition included in the admitted interface may
    /// be projected without another solver query (including loop proofs).
    pub fn postcondition(&self, at: Address) -> Option<Checked<NormalReturns, Closed>> {
        let Admission::Closed(source) = self.receipt(at)? else {
            return None;
        };
        let predicate = self.interfaces.get(&at)?.contract.postcondition.clone()?;
        let old = source.statement();
        let mut effects = old.claim().effects.clone();
        effects.registers.entries.clear();
        let relation = Statement::relation(
            old.subject().clone(),
            old.domain().clone(),
            NormalReturns {
                predicate,
                effects,
                exits: old.claim().exits.clone(),
            },
        );
        Some(evidence::project(
            source,
            relation,
            &[
                ObligationKind::Projection,
                ObligationKind::Postcondition,
                ObligationKind::Exit,
            ],
        ))
    }
    pub fn receipt(&self, at: Address) -> Option<&Admission> {
        self.receipts.get(&at)
    }
    pub fn site_telemetry(&self, at: Address) -> Option<&crate::spec::EliminationTelemetry> {
        self.site_telemetry.get(&at)
    }
    pub fn program(&self, at: Address) -> Option<&Program> {
        self.programs.get(&at)
    }
    pub fn receipts(&self) -> impl Iterator<Item = (&Address, &Admission)> {
        self.receipts.iter()
    }
    pub fn original(&self, at: Address) -> Option<&OwnedVerifiedFunction> {
        Some(self.programs.get(&at)?.original())
    }
    pub fn originals(&self, entry: Address) -> Result<OriginalBodies, Refusal> {
        let (observation, domain) = self.contract(entry).ok_or(Refusal::BodyMismatch)?;
        let mut selected = BTreeMap::new();
        let mut pending = vec![entry];
        while let Some(at) = pending.pop() {
            if selected.contains_key(&at) {
                continue;
            }
            let program = self.programs.get(&at).ok_or(Refusal::BodyMismatch)?;
            let receipt = self.receipt(at).ok_or(Refusal::UnavailableProof)?;
            let deps = match receipt {
                Admission::Closed(c) => c.evidence().dependencies(),
                Admission::Conditional(c) => c.evidence().dependencies(),
            };
            let mut links = Vec::new();
            for dep in deps {
                let Some(Site::Term(block)) = dep.site else {
                    return Err(Refusal::BodyMismatch);
                };
                let Term::Call {
                    context: Operand::Imm(c),
                    target: Operand::Imm(t),
                    ..
                } = &program.original().function().blocks[block.0 as usize].term
                else {
                    return Err(Refusal::BodyMismatch);
                };
                let target = Address {
                    context: ContextId(c.low_u64() as u32),
                    pc: t.low_u64(),
                };
                let child = self.receipt(target).ok_or(Refusal::BodyMismatch)?;
                if child.root() != dep.proof
                    || child.statement().id() != dep.claim
                    || child.statement().subject().id() != dep.subject
                {
                    return Err(Refusal::BodyMismatch);
                }
                links.push(wire::Dependency {
                    block,
                    subject: *dep.subject.bytes(),
                    claim: *dep.claim.bytes(),
                    proof: *dep.proof.bytes(),
                });
                pending.push(target);
            }
            let premises: Vec<_> = receipt.premises().iter().map(|p| p.key()).collect();
            let (own, _) = self.contract(at).ok_or(Refusal::HostMismatch)?;
            let subject = Subject::new(program, own, &links, &premises)?;
            if subject.id() != receipt.statement().subject().id() {
                return Err(Refusal::BodyMismatch);
            }
            selected.insert(at, (program.clone(), subject.id()));
        }
        let premises = self.receipts[&entry].statement().domain().clone();
        let mut bodies = OriginalBodies::admitted(entry, selected, observation.clone(), domain.clone(), premises)?;
        if let Some(i) = self.interfaces.get(&entry) { bodies.bind_args(&i.contract.binary_args); }
        Ok(bodies)
    }
    pub fn contract(&self, at: Address) -> Option<(&Observation, &wire::Domain)> {
        self.contracts.get(&at).map(|(o, d)| (o, d))
    }
    pub fn roots(&self) -> &[Key<ProofTag>] {
        &self.roots
    }
    pub fn declarations(&self) -> impl Iterator<Item = &Declared> {
        self.declarations.values()
    }
    pub fn methods(&self) -> impl Iterator<Item = ExactMethod> + '_ {
        self.receipts.values().map(Admission::method)
    }
}

fn regular(path: &Path) -> Result<bool, Refusal> {
    match fs::symlink_metadata(path) {
        Ok(m) if m.is_file() => Ok(true),
        Ok(_) => Err(Refusal::Invalid("not a regular package file".into())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e.into()),
    }
}
fn directory(path: &Path, create: bool) -> Result<(), Refusal> {
    let mut current = PathBuf::new();
    for component in path.components() {
        if matches!(component, Component::ParentDir) {
            return Err(Refusal::Invalid("directory traversal".into()));
        }
        current.push(component);
        if create
            && let Err(e) = fs::create_dir(&current)
            && e.kind() != std::io::ErrorKind::AlreadyExists
        {
            return Err(e.into());
        }
        if !fs::symlink_metadata(&current)?.is_dir() {
            return Err(Refusal::Invalid("invalid package directory".into()));
        }
    }
    Ok(())
}
fn fresh(path: &Path, bytes: &[u8]) -> Result<(), Refusal> {
    if regular(path)? {
        fs::remove_file(path)?;
    }
    let mut file = OpenOptions::new().create_new(true).write(true).open(path)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    Ok(())
}
fn acquire(path: &Path, create: bool) -> Result<File, Refusal> {
    if !regular(path)? && !create {
        return Err(Refusal::UnavailableProof);
    }
    let file = OpenOptions::new()
        .read(true)
        .write(create)
        .create(create)
        .truncate(false)
        .open(path)?;
    let opened = file.metadata()?;
    let entry = fs::symlink_metadata(path)?;
    if !opened.is_file() || !entry.is_file() {
        return Err(Refusal::UnavailableProof);
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if (opened.dev(), opened.ino()) != (entry.dev(), entry.ino()) || opened.nlink() != 1 {
            return Err(Refusal::UnavailableProof);
        }
    }
    Ok(file)
}

// std has no portable openat: pin canonical names and Unix identities on
// both sides of I/O. This detects replacement, not a swap-and-restore race
// entirely within a pathname operation. Package directories must be trusted.
#[derive(PartialEq, Eq)]
struct DirectoryId {
    canonical: PathBuf,
    #[cfg(unix)]
    inode: (u64, u64),
}
impl DirectoryId {
    fn capture(path: &Path) -> Result<Self, Refusal> {
        let meta = fs::symlink_metadata(path)?;
        if !meta.is_dir() { return Err(Refusal::UnavailableProof); }
        Ok(Self {
            canonical: path.canonicalize()?,
            #[cfg(unix)]
            inode: {
                use std::os::unix::fs::MetadataExt;
                (meta.dev(), meta.ino())
            },
        })
    }
}

/// Releases `flock` on the open file description immediately on drop,
/// including on early error paths inside `Store::open`, so a sibling thread's
/// pre-exec `fork`+`exec` child cannot extend lock lifetime.
struct LockGuard(File);
impl Drop for LockGuard {
    fn drop(&mut self) {
        let _ = self.0.unlock();
    }
}

/// Directory lock discipline:
/// - Exclusive lock for writers (`publish`, `invalidate`, `publish_sample`).
/// - Shared lock for readers (`admit`, `inventory`, `session`, `proposals`).
/// - Bounded-retry `try_lock()` / `try_lock_shared()` (2 s budget) waits
///   for transient contention while still refusing a permanently held lock.
/// - `Drop` unlocks explicitly on the open file description before closing the
///   FD, so a sibling thread's pre-`exec` `fork`+`exec` child cannot extend the
///   lock beyond `Store`'s lifetime.
/// - `inventory()` holds only a shared lock while invoking `resolve`; callers
///   must not call writer operations (`publish`, `invalidate`, `publish_sample`)
///   on the same package directory from inside `resolve`.
pub(super) struct Store<'a> {
    dir: &'a Path,
    _lock: LockGuard,
    parents: BTreeMap<PathBuf, DirectoryId>,
    writing: bool,
    metadata: u64,
    artifacts: u64,
    seen: BTreeSet<PathBuf>,
}
impl<'a> Store<'a> {
    fn open(dir: &'a Path, writing: bool) -> Result<Self, Refusal> {
        directory(dir, writing)?;
        let mut parents = BTreeMap::from([(dir.to_owned(), DirectoryId::capture(dir)?)]);
        let lock = acquire(&dir.join(".receipt.lock"), writing)?;
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
        let mut backoff = std::time::Duration::from_millis(1);
        loop {
            let attempt = if writing {
                lock.try_lock()
            } else {
                lock.try_lock_shared()
            };
            match attempt {
                Ok(()) => break,
                Err(std::fs::TryLockError::WouldBlock) if std::time::Instant::now() < deadline => {
                    std::thread::sleep(backoff);
                    backoff = (backoff * 2).min(std::time::Duration::from_millis(5));
                }
                Err(e) => return Err(Refusal::Io(e.to_string())),
            }
        }
        let lock = LockGuard(lock);
        if DirectoryId::capture(dir)? != parents[dir] { return Err(Refusal::UnavailableProof); }
        let manifest = dir.join("manifest.json");
        if writing && regular(&manifest)? {
            // Never retire an unrelated project's manifest when a user
            // accidentally points --proof-dir at it.
            let mut bytes = Vec::new();
            acquire(&manifest, false)?
                .take(wire::MAX_RECORD as u64 + 1)
                .read_to_end(&mut bytes)?;
            let previous: Manifest = wire::decode(&bytes)?;
            if previous.format != wire::PACKAGE {
                return Err(Refusal::UnavailableProof);
            }
            if DirectoryId::capture(dir)? != parents[dir] { return Err(Refusal::UnavailableProof); }
            fs::remove_file(manifest)?;
        }
        for name in ["subjects", "claims", "proofs", "ir", "artifacts", "samples"] {
            let path = dir.join(name);
            directory(&path, writing)?;
            parents.insert(path.clone(), DirectoryId::capture(&path)?);
        }
        Ok(Self {
            dir,
            _lock: lock,
            parents,
            writing,
            metadata: 0,
            artifacts: 0,
            seen: BTreeSet::new(),
        })
    }
    // Neither paths nor suffixes come from the artifact. Digest bytes have a
    // single spelling and cannot contain a path component or extension.
    pub(super) fn path(&self, group: &str, key: &Digest, extension: &str) -> PathBuf {
        use std::fmt::Write;
        let mut name = String::with_capacity(70);
        for b in key {
            write!(name, "{b:02x}").expect("writing string");
        }
        name.push('.');
        name.push_str(extension);
        self.dir.join(group).join(name)
    }
    fn charge(&mut self, bytes: u64, artifact: bool) -> Result<(), Refusal> {
        let (used, limit, aggregate) = if artifact {
            (&mut self.artifacts, wire::MAX_PAYLOAD, wire::MAX_ARTIFACTS)
        } else {
            (&mut self.metadata, wire::MAX_RECORD as u64, wire::MAX_METADATA)
        };
        if bytes > limit || bytes > aggregate - *used {
            return Err(Refusal::Budget("package bytes"));
        }
        *used += bytes;
        Ok(())
    }
    fn check_parent(&self, path: &Path) -> Result<(), Refusal> {
        let parent = path.parent().ok_or(Refusal::UnavailableProof)?;
        if DirectoryId::capture(self.dir)? != self.parents[self.dir]
            || (parent != self.dir && self.parents.get(parent) != Some(&DirectoryId::capture(parent)?)) {
            return Err(Refusal::UnavailableProof);
        }
        Ok(())
    }
    fn read(&mut self, path: &Path, artifact: bool) -> Result<Vec<u8>, Refusal> {
        self.check_parent(path)?;
        let file = acquire(path, false)?;
        let n = file.metadata()?.len();
        self.charge(n, artifact)?;
        let mut data = Vec::with_capacity(n as usize);
        file.take(n + 1).read_to_end(&mut data)?;
        self.check_parent(path)?;
        if data.len() as u64 != n {
            return Err(Refusal::UnavailableProof);
        }
        Ok(data)
    }
    fn write(&mut self, path: PathBuf, data: &[u8], artifact: bool) -> Result<(), Refusal> {
        if self.seen.contains(&path) {
            return Ok(());
        }
        self.charge(data.len() as u64, artifact)?;
        self.check_parent(&path)?;
        fresh(&path, data)?;
        self.check_parent(&path)?;
        self.seen.insert(path);
        Ok(())
    }
    pub(super) fn ir(&mut self, f: &Function) -> Result<wire::Digest, Refusal> {
        let key = *ir_key(f).bytes();
        let path = self.path("ir", &key, "ir");
        if !self.seen.contains(&path) {
            if self.writing {
                let data = f.to_string();
                let parsed = wire::parse_ir(data.as_bytes())?;
                if ir_key(parsed.function()).bytes() != &key {
                    return Err(Refusal::BodyMismatch);
                }
                self.write(path, data.as_bytes(), false)?;
            } else {
                let data = self.read(&path, false)?;
                if ir_key(wire::parse_ir(&data)?.function()).bytes() != &key {
                    return Err(Refusal::BodyMismatch);
                }
                self.seen.insert(path);
            }
        }
        Ok(key)
    }
    pub(super) fn artifact(
        &mut self,
        ext: &str,
        generated: Vec<u8>,
        stored: Option<Digest>,
    ) -> Result<(Digest, Vec<u8>), Refusal> {
        if self.writing {
            let key = digest(&generated);
            let path = self.path("artifacts", &key, ext);
            self.write(path, &generated, true)?;
            Ok((key, generated))
        } else {
            let key = stored.ok_or(Refusal::UnavailableProof)?;
            let path = self.path("artifacts", &key, ext);
            let bytes = self.read(&path, true)?;
            if digest(&bytes) != key || (ext == "cnf" && generated != bytes) {
                return Err(Refusal::UnavailableProof);
            }
            Ok((key, bytes))
        }
    }
    fn commit(&mut self, manifest: &Manifest) -> Result<(), Refusal> {
        let path = self.dir.join("manifest.pending");
        self.write(path.clone(), &wire::encode(manifest)?, false)?;
        fs::rename(&path, self.dir.join("manifest.json"))?;
        self.check_parent(&path)?;
        Ok(())
    }
    fn inventory(&mut self) -> Result<BTreeMap<Address, Stored>, Refusal> {
        let m: Manifest = wire::decode(&self.read(&self.dir.join("manifest.json"), false)?)?;
        if m.format != wire::PACKAGE || m.encoding != wire::ENCODING || m.nodes.is_empty() || m.roots.is_empty() {
            return Err(Refusal::UnavailableProof);
        }
        if m.nodes.len() > wire::MAX_NODES || m.roots.len() > m.nodes.len() {
            return Err(Refusal::Budget("node count"));
        }
        let mut out = BTreeMap::new();
        let mut proofs = BTreeMap::new();
        let mut edges = 0;
        for node in m.nodes {
            let subject: wire::SubjectRecord =
                wire::decode(&self.read(&self.path("subjects", &node.subject, "json"), false)?)?;
            let claim: wire::ClaimRecord = wire::decode(&self.read(&self.path("claims", &node.claim, "json"), false)?)?;
            let proof: ProofRecord = wire::decode(&self.read(&self.path("proofs", &node.proof, "json"), false)?)?;
            edges += proof.dependencies.len();
            if edges > wire::MAX_EDGES {
                return Err(Refusal::Budget("edge count"));
            }
            if subject.id != node.subject
                || claim.id != node.claim
                || claim.subject != node.subject
                || proof.format != wire::DAG
                || proof.subject != node.subject
                || proof.claim != node.claim
                || proof.key().bytes() != &node.proof
            {
                return Err(Refusal::UnavailableProof);
            }
            let entry = Address::from(subject.entry);
            if proofs.insert(node.proof, entry).is_some()
                || out.insert(entry, Stored { subject, claim, proof }).is_some()
            {
                return Err(Refusal::Invalid("duplicate node".into()));
            }
        }
        let mut roots: BTreeSet<_> = proofs.keys().copied().collect();
        let mut graph = Graph::new();
        for (&entry, stored) in &out {
            let mut sites = BTreeSet::new();
            let links = graph.entry(entry).or_default();
            for dep in &stored.proof.dependencies {
                let &target = proofs.get(&dep.proof).ok_or(Refusal::UnavailableProof)?;
                links.push((dep.block, target));
                let child = &out[&target];
                if !sites.insert(dep.block) || child.subject.id != dep.subject || child.claim.id != dep.claim {
                    return Err(Refusal::UnavailableProof);
                }
                roots.remove(&dep.proof);
            }
        }
        // Proposals carry local declarations, not inherited assumptions. Check
        // the latter bottom-up before returning even an untrusted request.
        let mut signatures = BTreeMap::new();
        for at in order(&graph)? {
            let record = &out[&at];
            let mut premises = BTreeSet::new();
            let mxcsr = PremiseId::default_mxcsr().key();
            if record.subject.assume_default_mxcsr {
                premises.insert(mxcsr.bytes());
            }
            for d in &record.claim.declarations {
                if !premises.insert(&d.premise)
                    || signatures.insert(&d.symbol, &d.premise).is_some_and(|p| p != &d.premise)
                {
                    return Err(Refusal::Invalid("duplicate or inconsistent declaration".into()));
                }
            }
            for child in graph[&at].iter().map(|(_, dest)| dest).collect::<BTreeSet<_>>() {
                premises.extend(&out[child].proof.premises);
            }
            if premises.into_iter().ne(&record.proof.premises) {
                return Err(Refusal::UnavailableProof);
            }
        }
        if roots.len() != m.roots.len() || roots != m.roots.into_iter().collect() {
            return Err(Refusal::Invalid("root inventory".into()));
        }
        Ok(out)
    }
}
#[cfg(all(test, unix))]
#[test]
fn replaced_package_parent_is_refused_even_for_identical_files() -> Result<(), Refusal> {
    let root = std::env::temp_dir().join(format!("receipt-parent-{}", std::process::id()));
    let mut store = Store::open(&root, true)?;
    let file = store.path("claims", &[0;32], "json");
    store.write(file.clone(), b"claim", false)?;
    let parent = root.join("claims");
    fs::rename(&parent, root.join("old"))?;
    fs::create_dir(&parent)?;
    fs::write(&file,b"claim")?;
    let read = store.read(&file,false);
    drop(store);
    fs::remove_dir_all(root)?;
    assert_eq!(read, Err(Refusal::UnavailableProof));
    Ok(())
}

#[cfg(all(test, unix))]
#[test]
fn store_unlocks_explicitly_and_handles_concurrent_readers_and_subprocesses() -> Result<(), Refusal> {
    use std::sync::{Arc, atomic::{AtomicBool, Ordering}};
    let root = std::env::temp_dir().join(format!("receipt-lock-stress-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    // Deterministic check: a duplicated FD (simulating fork before exec) must
    // not keep flock held after Store is dropped. Open an independent OFD to
    // observe whether the lock is actually released.
    let writer = Store::open(&root, true)?;
    let dup = writer._lock.0.try_clone()?;
    let probe = acquire(&root.join(".receipt.lock"), false)?;
    assert!(probe.try_lock_shared().is_err(), "independent OFD must block while writer holds lock");
    drop(writer);
    let immediate = probe.try_lock_shared();
    assert!(immediate.is_ok(), "drop must unlock OFD despite live duplicate FD: {immediate:?}");
    let _ = probe.unlock();
    drop(probe);
    drop(dup);

    // Concurrent stress: write -> read interleaved with subprocess spawns and readers.
    let stop = Arc::new(AtomicBool::new(false));
    let mut handles = Vec::new();
    for _ in 0..2 {
        let stop = Arc::clone(&stop);
        let root = root.clone();
        handles.push(std::thread::spawn(move || -> Result<(), Refusal> {
            while !stop.load(Ordering::Relaxed) {
                let store = Store::open(&root, false)?;
                drop(store);
                std::thread::yield_now();
            }
            Ok(())
        }));
    }
    let spawner_stop = Arc::clone(&stop);
    handles.push(std::thread::spawn(move || -> Result<(), Refusal> {
        while !spawner_stop.load(Ordering::Relaxed) {
            let status = std::process::Command::new("/bin/true").status()?;
            assert!(status.success());
        }
        Ok(())
    }));
    for _ in 0..64 {
        let writer = Store::open(&root, true)?;
        drop(writer);
        let reader = Store::open(&root, false)?;
        drop(reader);
    }
    stop.store(true, Ordering::Relaxed);
    for h in handles {
        h.join().expect("lock stress thread panicked")?;
    }
    fs::remove_dir_all(root)?;
    Ok(())
}

struct Stored {
    subject: wire::SubjectRecord,
    claim: wire::ClaimRecord,
    proof: ProofRecord,
}
type Graph = BTreeMap<Address, Vec<(BlockId, Address)>>;

fn graph(requests: &[Request]) -> Result<Graph, Refusal> {
    let mut graph = BTreeMap::new();
    let mut edges = 0;
    let entries: BTreeSet<_> = requests.iter().map(|r| r.program.entry()).collect();
    for request in requests {
        let mut links = Vec::new();
        for (i, b) in request.program.original().function().blocks.iter().enumerate() {
            if let Term::Call { context, target, .. } = &b.term {
                let (Operand::Imm(c), Operand::Imm(t)) = (context, target) else {
                    return Err(Refusal::UnresolvedTarget);
                };
                let target = Address {
                    context: ContextId(c.low_u64() as u32),
                    pc: t.low_u64(),
                };
                // The exact miter retains missing edges as failed coverage,
                // including a call inside a predicate-excluded branch.
                if request.interface.is_some() && !entries.contains(&target) {
                    continue;
                }
                links.push((BlockId(i as u32), target));
                edges += 1;
                if edges > wire::MAX_EDGES {
                    return Err(Refusal::Budget("edge count"));
                }
            }
        }
        if graph.insert(request.program.entry(), links).is_some() {
            return Err(Refusal::Invalid("duplicate entry".into()));
        }
    }
    Ok(graph)
}

// White = absent, grey = None, black = Some(longest path below the node).
// Height also catches a long path through an already black shared child.
fn order(graph: &Graph) -> Result<Vec<Address>, Refusal> {
    let mut colors = BTreeMap::new();
    let mut out = Vec::with_capacity(graph.len());
    for &root in graph.keys() {
        if colors.contains_key(&root) {
            continue;
        }
        let mut stack = vec![(root, 0usize)];
        colors.insert(root, None);
        while let Some((at, next)) = stack.last_mut() {
            let edges = graph.get(at).ok_or(Refusal::UnresolvedTarget)?;
            if let Some(&(_, child)) = edges.get(*next) {
                *next += 1;
                match colors.get(&child) {
                    Some(None) => return Err(Refusal::CyclicDependency),
                    Some(Some(_)) => continue,
                    None => {
                        colors.insert(child, None);
                        stack.push((child, 0));
                    }
                }
                if stack.len() > wire::MAX_DEPTH {
                    return Err(Refusal::Budget("dependency depth"));
                }
            } else {
                let depth = 1 + edges.iter().filter_map(|(_, a)| colors[a]).max().unwrap_or(0);
                if depth > wire::MAX_DEPTH {
                    return Err(Refusal::Budget("dependency depth"));
                }
                colors.insert(*at, Some(depth));
                out.push(*at);
                stack.pop();
            }
        }
    }
    Ok(out)
}

fn run(store: &mut Store<'_>, requests: &[Request], force_original: bool) -> Result<(Plan, crate::spec::EliminationTelemetry), Refusal> {
    let mut telemetry = crate::spec::EliminationTelemetry::default();
    if requests.is_empty() || requests.len() > wire::MAX_NODES {
        return Err(Refusal::Budget("node count"));
    }
    let graph = graph(requests)?;
    let order = order(&graph)?;
    let current: BTreeMap<_, _> = requests.iter().map(|r| (r.program.entry(), r)).collect();
    let mut stored = if store.writing {
        BTreeMap::new()
    } else {
        store.inventory()?
    };
    if !store.writing && stored.keys().ne(current.keys()) {
        return Err(Refusal::BodyMismatch);
    }
    let mut plan = Plan {
        programs: BTreeMap::new(),
        contracts: BTreeMap::new(),
        interfaces: BTreeMap::new(),
        producers: BTreeMap::new(),
        receipts: BTreeMap::new(),
        site_telemetry: BTreeMap::new(),
        declarations: BTreeMap::new(),
        roots: Vec::new(),
    };
    let mut roots: BTreeSet<_> = current.keys().copied().collect();
    let mut nodes = Vec::new();
    let mut signatures = BTreeMap::new();
    for at in order {
        let r = current[&at];
        let files = stored.remove(&at);
        let mut dependencies = Vec::new();
        let mut links = Vec::new();
        let mut premises = BTreeSet::new();
        for &(block, target) in &graph[&at] {
            let child = &plan.receipts[&target];
            let p = &plan.programs[&target];
            if p.abi() != r.program.abi()
                || p.machine() != r.program.machine()
                || (r.interface.is_none()
                    && (!matches!(p.origin(), Origin::SuppliedIr { .. })
                        || !matches!(r.program.origin(), Origin::SuppliedIr { .. })
                        || current[&target].domain != r.domain))
            {
                return Err(Refusal::HostMismatch);
            }
            roots.remove(&target);
            premises.extend(child.premises().iter().copied());
            let dep = Dependency {
                subject: child.statement().subject().id(),
                claim: child.statement().id(),
                proof: child.root(),
                site: Some(Site::Term(block)),
            };
            links.push(wire::Dependency {
                block,
                subject: *dep.subject.bytes(),
                claim: *dep.claim.bytes(),
                proof: *dep.proof.bytes(),
            });
            dependencies.push(dep);
        }
        if files.as_ref().is_some_and(|s| s.proof.dependencies != links) {
            return Err(Refusal::UnavailableProof);
        }
        let task = obligation::Task::new(r, r.program.original().function(), &links, &mut premises, &plan)?;
        let subject = task.statement.subject().record();
        let claim = task.claim_record(store)?;
        for d in &claim.declarations {
            if signatures
                .insert(d.symbol, d.premise)
                .is_some_and(|prior| prior != d.premise)
            {
                return Err(Refusal::Invalid("inconsistent environment signature".into()));
            }
        }
        if let Some(s) = &files {
            if s.subject.abi != subject.abi {
                return Err(Refusal::AbiMismatch);
            }
            if let (Some((image, map, _)), Some((expected, placement, _))) =
                (s.subject.machine_bytes, subject.machine_bytes)
            {
                if image != expected {
                    return Err(Refusal::ImageMismatch);
                }
                if map != placement {
                    return Err(Refusal::MappingMismatch);
                }
            }
            if s.subject.host != subject.host {
                return Err(Refusal::HostMismatch);
            }
            if s.subject != subject || s.claim != claim {
                return Err(Refusal::BodyMismatch);
            }
        }
        for axiom in &r.premises {
            let declared = Declared::check(task.statement.subject().clone(), axiom.clone())?;
            plan.declarations.insert(declared.premise(), declared);
        }
        store.ir(r.program.original().function())?;
        store.ir(r.model.function())?;
        let mut req_telemetry = crate::spec::EliminationTelemetry::default();
        let proof = task.check(store, files.as_ref().map(|s| &s.proof), links, &premises, force_original, &mut req_telemetry)?;
        telemetry.merge(&req_telemetry);
        plan.site_telemetry.insert(at, req_telemetry);
        if files.as_ref().is_some_and(|s| s.proof != proof) {
            return Err(Refusal::UnavailableProof);
        }
        let node = Node {
            subject: subject.id,
            claim: claim.id,
            proof: *proof.key().bytes(),
        };
        if store.writing {
            store.write(
                store.path("subjects", &node.subject, "json"),
                &wire::encode(&subject)?,
                false,
            )?;
            store.write(store.path("claims", &node.claim, "json"), &wire::encode(&claim)?, false)?;
            store.write(store.path("proofs", &node.proof, "json"), &wire::encode(&proof)?, false)?;
        }
        nodes.push(node);
        let receipt = evidence::issue(task.statement, &proof, r.method, dependencies, premises)?;
        if let Some(i) = &r.interface {
            let interface = Arc::new(i.clone());
            // Only here, after the exact check (including on reopen), are
            // precise bounds, closure, return and projection one theorem.
            if task.precise && let Admission::Closed(source) = &receipt
                && let Some(producer) = bind::Producer::checked(source, &interface, &task.contract, &task.observation)
            {
                plan.producers.insert(at, Arc::new(producer));
            }
            plan.interfaces.insert(at, interface);
        }
        plan.receipts.insert(at, receipt);
        plan.programs.insert(at, r.program.clone());
        plan.contracts.insert(at, (task.observation, claim.domain));
    }
    plan.roots = roots.iter().map(|a| plan.receipts[a].root()).collect();
    if store.writing {
        store.commit(&Manifest {
            format: wire::PACKAGE.into(),
            encoding: wire::ENCODING,
            roots: plan.roots.iter().map(|k| *k.bytes()).collect(),
            nodes,
        })?;
    }
    Ok((plan, telemetry))
}

/// Recover *untrusted* requests. Reopening always obtains the program from the
/// live image resolver. Only `admit` can turn this inventory into a plan.
pub fn proposals(
    dir: &Path,
    root: &Program,
    resolve: impl FnMut(Address) -> Result<Program, Refusal>,
) -> Result<Vec<Request>, Refusal> {
    inventory(dir, Some(root), resolve)
}

/// Bind all package roots to an immutable executable before serving queries.
pub fn session(dir: &Path, resolve: impl FnMut(Address) -> Result<Program, Refusal>) -> Result<Plan, Refusal> {
    admit(dir, &inventory(dir, None, resolve)?)
}

fn inventory(dir: &Path, root: Option<&Program>, mut resolve: impl FnMut(Address) -> Result<Program, Refusal>) -> Result<Vec<Request>, Refusal> {
    let mut store = Store::open(dir, false)?;
    let records = store.inventory()?;
    let mut requests = Vec::with_capacity(records.len());
    for (at, s) in records {
        if let (Some(Origin::Machine(m)), Some((image, _, _))) = (root.map(Program::origin), s.subject.machine_bytes)
            && m.image.bytes() != &image
        {
            return Err(Refusal::ImageMismatch);
        }
        let p = resolve(at)?;
        if p.entry() != at {
            return Err(Refusal::BodyMismatch);
        }
        if let (Origin::Machine(m), Some((image, _, _))) = (p.origin(), s.subject.machine_bytes)
            && m.image.bytes() != &image
        {
            return Err(Refusal::ImageMismatch);
        }
        if s.subject.assume_default_mxcsr != p.lift_policy().default_mxcsr {
            return Err(Refusal::Invalid("receipt MXCSR policy mismatch".into()));
        }
        requests.push(interface::decode(p, &s.claim, &s.proof, |key| {
            let bytes = store.read(&store.path("ir", key, "ir"), false)?;
            let f = wire::parse_ir(&bytes)?;
            if ir_key(f.function()).bytes() != key {
                return Err(Refusal::BodyMismatch);
            }
            Ok(f.function().clone())
        })?);
    }
    Ok(requests)
}

/// Retire an earlier run before verification. An unsuccessful invocation
/// must not leave a stale manifest claiming this run was certified.
pub fn invalidate(dir: &Path) -> Result<(), Refusal> {
    if dir.try_exists()? {
        Store::open(dir, true)?;
    }
    Ok(())
}

/// Samples have no DAG node and can never be resolved through admission.
pub fn publish_sample(dir: &Path, sample: &EvidenceRecord) -> Result<PathBuf, Refusal> {
    let EvidenceRecord::EmpiricalSample(s) = sample else {
        return Err(Refusal::UnavailableProof);
    };
    if s.cases == 0 {
        return Err(Refusal::Invalid("empty sample".into()));
    }
    let mut store = Store::open(dir, true)?;
    let data = wire::encode(sample)?;
    let path = store.path("samples", &digest(&data), "json");
    store.write(path.clone(), &data, false)?;
    Ok(path)
}

/// Generate and validate all content before making the manifest visible.
pub fn publish(dir: &Path, requests: &[Request]) -> Result<(), Refusal> {
    publish_with_options(dir, requests, false).map(drop)
}
/// Generate and validate all content with explicit solver strategy options, returning actual telemetry.
pub fn publish_with_options(dir: &Path, requests: &[Request], force_original: bool) -> Result<crate::spec::EliminationTelemetry, Refusal> {
    run(&mut Store::open(dir, true)?, requests, force_original).map(|(_, t)| t)
}
/// Sole public admission entry point. Always reconstruct from current inputs.
pub fn admit(dir: &Path, requests: &[Request]) -> Result<Plan, Refusal> {
    admit_with_options(dir, requests, false).map(|(p, _)| p)
}
/// Reopen and recheck with explicit solver strategy options, returning actual recheck telemetry.
pub fn admit_with_options(dir: &Path, requests: &[Request], force_original: bool) -> Result<(Plan, crate::spec::EliminationTelemetry), Refusal> {
    run(&mut Store::open(dir, false)?, requests, force_original)
}
