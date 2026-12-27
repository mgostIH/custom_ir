//! The v34 authority and replay oracles use admitted bytes, never a CLI subprocess.
#![forbid(unsafe_code)]
use ir_index::{Index, IndirectReason, PublishedSummary};
use ir_sdk::{
    index::{
        EmbeddedFixture, IndexBuildRequest, IndexBuildResult, IndexDiagnostic, IndexOutput, Replay,
        open_index_with_cache, write_query_cache,
    },
    prelude::{Elf64, Pe64, Program, Target},
};
use ir_workbench::workspace::refresh;
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

#[allow(dead_code)]
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;
use pe_fixture::{
    CODE, ImportModule, ImportSymbol, NAMED_IAT_RVA, PeBuilder, READ_ONLY, RuntimeFunction, Unwind,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Result<Self> {
        static ID: AtomicU64 = AtomicU64::new(0);
        let id = ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("ir-sdk-index-{}-{id}", std::process::id()));
        fs::create_dir(&path)?;
        Ok(Self(path))
    }
    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn row<'a>(index: &'a Index, name: &str) -> &'a PublishedSummary {
    index
        .functions
        .iter()
        .find(|row| row.name == name)
        .unwrap_or_else(|| panic!("row {name}"))
}

fn unknown(row: &PublishedSummary) -> bool {
    row.machine().effects.unknown_call
        || row.machine().effects.unknown_read
        || row.machine().effects.unknown_write
}

fn linked_lines(index: &Index) -> Vec<&str> {
    index
        .header
        .contracts
        .iter()
        .filter_map(|line| line.strip_prefix("linked library "))
        .collect()
}

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/link")
        .join(name)
}

#[test]
fn refresh_rejects_stale_cache_mismatched_guests_and_implicit_premise_changes() -> Result<()> {
    use ir_index::overlay::{ASSUMPTIONS_VERSION, AssumptionProposal, Overlay, OverlayProvenance};
    use ir_workbench::workspace::{
        generation::{self, Publication, Refresh},
        refresh::RefreshAction,
    };
    let scratch = Scratch::new()?;
    let index = scratch.path("guest.index");
    let cache = scratch.path("guest.qidx");
    let overlay = scratch.path("overlay.json");
    let p = Program::<Elf64>::open_elf(fixture("host.elf"))?;
    let mut request = IndexBuildRequest::new(&p);
    request.output = Some(IndexOutput::new(&index));
    request.build()?;
    write_query_cache(&index, &cache)?;
    let mut notes = Overlay::new(p.digest())?;
    notes.image_base = Some(p.image().load_base());
    notes.write_atomic(&overlay)?;
    let generation = Refresh {
        dir: &scratch.0,
        index: &index,
        qidx: Some(&cache),
        image_sha1: p.digest(),
        overlay: Some(&overlay),
        placement_digest: None,
        project: None,
    };
    assert_eq!(generation.plan()?.action, RefreshAction::SemanticRebuild);
    let expected = generation.publish(Publication::Preview)?;
    assert!(expected.qidx_sha256.is_some());
    assert!(!scratch.path(refresh::BUILD_PROVENANCE_FILE).exists());
    assert_eq!(generation.publish(Publication::Commit)?, expected);
    assert_eq!(generation.plan()?.action, RefreshAction::UpToDate);
    let invalid = Refresh {
        image_sha1: &"f".repeat(40),
        ..generation
    };
    assert!(invalid.publish(Publication::Commit).is_err());
    let wrong = Refresh {
        placement_digest: Some(&"0".repeat(64)),
        ..generation
    };
    assert!(wrong.publish(Publication::Commit).is_err());
    let broken = scratch.path("corrupt.qidx");
    let mut data = fs::read(&cache)?;
    data[0] ^= 1;
    fs::write(&broken, data)?;
    let invalid = Refresh {
        qidx: Some(&broken),
        ..generation
    };
    assert!(invalid.publish(Publication::Commit).is_err());
    let proposal = AssumptionProposal {
        format_version: ASSUMPTIONS_VERSION,
        id: "mxcsr".into(),
        entry: None,
        statement: "default_mxcsr".into(),
        rationale: None,
        provenance: OverlayProvenance::Analyst,
    };
    let applied = ir_workbench::workspace::tx::commit(
        &overlay,
        p.digest(),
        notes.image_base,
        None,
        Default::default(),
        &[ir_workbench::workspace::tx::EditOp::UpsertAssumption { proposal }],
    )?;
    assert!(applied.changed);
    assert_eq!(generation.plan()?.action, RefreshAction::PresentationOnly);
    assert!(
        generation::status(&scratch.0, Some(&overlay))?
            .accepted_premises
            .is_empty()
    );
    let (changed, premise, _) = refresh::accept_premise_by_proposal_id_bound(
        &overlay,
        &scratch.0,
        "mxcsr",
        Some(p.digest()),
        notes.image_base,
    )?;
    assert!(changed);
    assert_eq!(generation.plan()?.action, RefreshAction::SemanticRebuild);
    assert!(
        generation
            .publish(Publication::Commit)
            .is_err_and(|e| e.contains("default_mxcsr"))
    );
    assert_eq!(
        generation::status(&scratch.0, None)?.build_provenance,
        Some(expected)
    );
    assert!(refresh::revoke_premise(&scratch.0, premise)?.0);
    assert_eq!(generation.plan()?.action, RefreshAction::PresentationOnly);
    Ok(())
}

#[test]
fn detailed_scorecard_preserves_aggregate_metrics_and_guest_order() -> Result<()> {
    let scratch = Scratch::new()?;
    let index = scratch.path("guest.index");
    let cache = scratch.path("guest.qidx");
    let p = Program::<Elf64>::open_elf(fixture("host.elf"))?;
    let mut request = IndexBuildRequest::new(&p);
    request.output = Some(IndexOutput::new(&index));
    let archive = request.build()?.artifact;
    write_query_cache(&index, &cache)?;
    let mut cold = ir_sdk::index::open_index(&index)?;
    let mut warm = open_index_with_cache(&index, &cache)?;
    let summary = ir_sdk::index::index_scorecard(&mut cold)?;
    assert!(summary.functions.is_none());
    let detailed = ir_sdk::index::index_function_scorecard(&mut warm)?;
    assert_eq!(detailed.totals, summary.totals);
    let rows = detailed.functions.ok_or("missing rows")?;
    assert_eq!(rows.len(), archive.functions.len());
    assert!(rows.iter().any(|r| r.name == "host_visit"));
    assert!(
        rows.windows(2)
            .all(|pair| (pair[0].entry.1, pair[0].entry.0) < (pair[1].entry.1, pair[1].entry.0))
    );
    Ok(())
}

fn expect_refusal(request: &IndexBuildRequest<'_>, reason: &str) {
    let error = request.build().err().expect("publication must be refused");
    assert!(error.to_string().contains(reason), "{error}");
}

#[test]
fn archive_and_profile_protect_origins_and_additional_sources_together() -> Result<()> {
    let scratch = Scratch::new()?;
    let origin = scratch.path("original.elf");
    let additional = scratch.path("symbols.elf");
    let bytes = fs::read(fixture("host.elf"))?;
    fs::write(&origin, &bytes)?;
    fs::write(&additional, b"preserve symbols")?;
    let program = Program::<Elf64>::open_elf(&origin)?;
    let mut request = IndexBuildRequest::new(&program);
    let archive = scratch.path("fresh.index");
    for path in [&origin, &additional] {
        for (destination, profile) in [(path, None), (&archive, Some(path.clone()))] {
            let mut output = IndexOutput::new(destination);
            output.sources.push(additional.clone());
            output.profile = profile;
            request.output = Some(output);
            expect_refusal(&request, "refusing to overwrite source");
            assert_eq!(fs::read(&origin)?, bytes);
            assert_eq!(fs::read(&additional)?, b"preserve symbols");
            assert!(!archive.exists());
        }
    }
    Ok(())
}

#[test]
fn image_named_like_provenance_is_not_permission_to_replace_it() -> Result<()> {
    let scratch = Scratch::new()?;
    let source = scratch.path(refresh::BUILD_PROVENANCE_FILE);
    let archive = scratch.path("analysis.index");
    let bytes = fs::read(fixture("host.elf"))?;
    fs::write(&source, &bytes)?;
    let program = Program::<Elf64>::open_elf(&source)?;
    let mut request = IndexBuildRequest::new(&program);
    request.output = Some(IndexOutput::new(&archive));
    expect_refusal(&request, "source");
    assert_eq!(fs::read(&source)?, bytes);
    assert!(!archive.exists());

    // A replacement of the backing path after admission must not bypass
    // alias protection even if the new contents are valid build metadata.
    let other = Scratch::new()?;
    fs::write(
        other.path(refresh::ACCEPTED_PREMISES_FILE),
        r#"{"format_version":1,"premises":[]}"#,
    )?;
    request.output = Some(IndexOutput::new(other.path("valid.index")));
    assert!(request.build()?.publication.expect("published").managed);
    let valid = fs::read(other.path(refresh::BUILD_PROVENANCE_FILE))?;
    fs::write(&source, &valid)?;
    assert!(refresh::read_build_provenance(&scratch.0)?.is_some());
    request.output = Some(IndexOutput::new(&archive));
    expect_refusal(
        &request,
        "cannot alias workspace metadata workspace.build.json",
    );
    assert_eq!(fs::read(&source)?, valid);
    assert!(!archive.exists());
    Ok(())
}

#[test]
fn unlisted_invalid_provenance_is_rejected_without_replacing_either_file() -> Result<()> {
    let scratch = Scratch::new()?;
    let metadata = scratch.path(refresh::BUILD_PROVENANCE_FILE);
    let archive = scratch.path("analysis.index");
    fs::write(&archive, b"previous generation")?;
    let bytes = fs::read(fixture("host.elf"))?;
    let program = Program::<Elf64>::from_elf_bytes(bytes.clone())?;
    let mut request = IndexBuildRequest::new(&program);
    request.output = Some(IndexOutput::new(&archive));
    for contents in [
        bytes.as_slice(),
        br#"{"format_version":1,"image_sha1":"not provenance"}"#,
    ] {
        fs::write(&metadata, contents)?;
        expect_refusal(&request, refresh::BUILD_PROVENANCE_FILE);
        assert_eq!(fs::read(&metadata)?, contents);
        assert_eq!(fs::read(&archive)?, b"previous generation");
        assert!(!scratch.path(refresh::BUILD_LOCK_FILE).exists());
        assert!(!scratch.path(refresh::BUILD_COMMIT_FILE).exists());
    }
    Ok(())
}

#[test]
fn managed_metadata_cannot_alias_sources_overlays_or_linked_libraries() -> Result<()> {
    let scratch = Scratch::new()?;
    let archive = scratch.path("analysis.index");
    let metadata = scratch.path(refresh::BUILD_PROVENANCE_FILE);
    fs::write(
        scratch.path(refresh::ACCEPTED_PREMISES_FILE),
        r#"{"format_version":1,"premises":[]}"#,
    )?;
    let program = Program::<Elf64>::open_elf(fixture("host.elf"))?;
    let mut request = IndexBuildRequest::new(&program);
    request.output = Some(IndexOutput::new(&archive));
    request.build()?;
    // A validated generation is replaceable in the absence of aliases.
    assert!(request.build()?.publication.expect("published").managed);
    let valid = fs::read(&metadata)?;
    let prior = fs::read(&archive)?;
    let marker = scratch.path(refresh::BUILD_COMMIT_FILE);
    fs::write(&marker, b"keep marker")?;
    let index_alias = scratch.path("library.index");
    fs::hard_link(&metadata, &index_alias)?;
    let mut aliases = vec![
        metadata.clone(),
        scratch.path(refresh::ACCEPTED_PREMISES_FILE),
        scratch.path(refresh::BUILD_LOCK_FILE),
        marker.clone(),
        scratch.path("WORKSPACE.BUILD.JSON"),
        index_alias.clone(),
    ];
    #[cfg(unix)]
    {
        let symlink = scratch.path("image-link");
        std::os::unix::fs::symlink(&metadata, &symlink)?;
        aliases.push(symlink);
    }
    for path in aliases {
        let mut output = IndexOutput::new(&archive);
        output.sources.push(path);
        request.output = Some(output);
        expect_refusal(&request, "cannot alias workspace metadata");
    }
    let mut output = IndexOutput::new(&archive);
    output.overlay = Some(index_alias.clone());
    request.output = Some(output);
    expect_refusal(&request, "cannot alias workspace metadata");
    request.output = Some(IndexOutput::new(&archive));
    request.links.push(("libfill.so".into(), index_alias));
    expect_refusal(&request, "cannot alias workspace metadata");
    request.links.clear();
    fs::write(
        scratch.path("manifest.json"),
        serde_json::to_vec(&serde_json::json!({
            "version":1,"sha1":program.digest(),"isa":"x86","abi":"sysv",
            "linked_libraries":[{"name":"libfill.so","index":"library.index"}]
        }))?,
    )?;
    request.project = Some(scratch.0.clone());
    expect_refusal(&request, "cannot alias workspace metadata");
    assert_eq!(fs::read(metadata)?, valid);
    assert_eq!(fs::read(archive)?, prior);
    assert_eq!(fs::read(marker)?, b"keep marker");
    Ok(())
}

fn library(image: &Program<Elf64>, out: &Path) -> Result<Index> {
    let mut request = IndexBuildRequest::new(image);
    request.options.index_exports = true;
    request.output = Some(IndexOutput::new(out));
    let result = request.build()?;
    assert!(!result.profile.functions.is_empty());
    Ok(result.artifact)
}
fn replay<T: Target>(
    scratch: &Scratch,
    label: &str,
    program: &Program<T>,
    links: &[(String, PathBuf)],
) -> Result<IndexBuildResult> {
    let mut request = IndexBuildRequest::new(program);
    request.links.extend_from_slice(links);
    replay_request(scratch, label, request)
}

fn replay_request(
    scratch: &Scratch,
    label: &str,
    mut request: IndexBuildRequest<'_>,
) -> Result<IndexBuildResult> {
    let cold_path = scratch.path(&format!("{label}.cold.index"));
    let warm_path = scratch.path(&format!("{label}.warm.index"));
    let profile = scratch.path(&format!("{label}.profile.json"));
    let mut output = IndexOutput::new(&cold_path);
    output.profile = Some(profile.clone());
    request.output = Some(output);
    request.options.replay = Replay::Record;
    request.options.jobs = 3;
    let cold = request.build()?;
    let rows = cold.profile.functions.len();
    assert!(rows > 0);
    assert_eq!(cold.replay.reused_sccs, 0);
    assert!(cold.replay.reanalyzed_sccs > 0 && !cold.replay.fallback);
    let profile: serde_json::Value = serde_json::from_slice(&fs::read(profile)?)?;
    assert_eq!(
        profile["run"]["functions"]
            .as_array()
            .expect("profile functions")
            .len(),
        rows
    );
    request.options.replay = Replay::From(cold_path.clone());
    request.output = Some(IndexOutput::new(&warm_path));
    request.options.jobs = 1;
    let warm = request.build()?;
    println!(
        "{label}: profile rows cold={rows} warm={}; SCCs reused/reanalyzed cold={}/{} warm={}/{}",
        warm.profile.functions.len(),
        cold.replay.reused_sccs,
        cold.replay.reanalyzed_sccs,
        warm.replay.reused_sccs,
        warm.replay.reanalyzed_sccs
    );
    assert!(!warm.profile.functions.is_empty());
    assert_eq!(warm.replay.reused_sccs, cold.replay.reanalyzed_sccs);
    assert_eq!(warm.replay.reanalyzed_sccs, 0);
    assert!(!warm.replay.fallback);
    assert_eq!(fs::read(&cold_path)?, fs::read(&warm_path)?);
    let cache = scratch.path(&format!("{label}.qidx"));
    write_query_cache(&cold_path, &cache)?;
    let warm_cache = scratch.path(&format!("{label}.warm.qidx"));
    write_query_cache(&warm_path, &warm_cache)?;
    assert_eq!(fs::read(&cache)?, fs::read(&warm_cache)?);
    let mut session = open_index_with_cache(&warm_path, &cache)?;
    let cached = session.report_snapshot()?;
    assert_eq!(cached.header, cold.artifact.header);
    assert_eq!(cached.functions, cold.artifact.functions);
    Ok(cold)
}

#[test]
fn replay_accepts_a_slide_as_a_cold_miss_but_refuses_a_foreign_target() -> Result<()> {
    let scratch = Scratch::new()?;
    let program = |at| -> Result<_> {
        Ok(Program::<Elf64>::from_elf_bytes_at(
            fs::read(fixture("host.elf"))?,
            ir_image::PlacementRequest::at(at),
        )?)
    };
    let exports = scratch.path("libfill.index");
    library(
        &Program::<Elf64>::open_elf(fixture("libfill.so"))?,
        &exports,
    )?;
    let links = [("libfill.so".into(), exports)];
    let before = replay(&scratch, "before", &program(0x400000)?, &links)?;
    let after_program = program(0x800000)?;
    let after = replay(&scratch, "after", &after_program, &links)?;
    assert_eq!(
        row(&after.artifact, "host_peek").entry.1,
        row(&before.artifact, "host_peek").entry.1 + 0x400000
    );
    assert!(!unknown(row(&after.artifact, "host_peek")));
    let previous = scratch.path("before.cold.index");
    let mut request = IndexBuildRequest::new(&after_program);
    request.links.extend_from_slice(&links);
    request.options.replay = Replay::From(previous.clone());
    let out = scratch.path("after.from-before.index");
    request.output = Some(IndexOutput::new(&out));
    let result = request.build()?;
    assert_eq!(result.replay.reused_sccs, 0);
    assert_eq!(result.replay.reanalyzed_sccs, after.replay.reanalyzed_sccs);
    assert_eq!(fs::read(out)?, fs::read(scratch.path("after.cold.index"))?);

    let pe = Program::<Pe64>::from_pe_bytes(pe_fixture::fixture(false))?;
    let refused = scratch.path("foreign.index");
    for (mut foreign, rejection) in [
        (
            IndexBuildRequest::fixture(EmbeddedFixture::Thumb),
            "linking is only supported",
        ),
        (
            IndexBuildRequest::fixture(EmbeddedFixture::N64),
            "linking is only supported",
        ),
        (IndexBuildRequest::new(&pe), "indexed for x86/sysv"),
    ] {
        foreign.options.jobs = 3;
        foreign.output = Some(IndexOutput::new(&refused));
        foreign.options.replay = Replay::From(previous.clone());
        expect_refusal(&foreign, "replay archive indexed for x86/sysv");
        assert!(!refused.exists());
        foreign.options.replay = Replay::Disabled;
        foreign.links.extend_from_slice(&links);
        expect_refusal(&foreign, rejection);
        assert!(!refused.exists());
    }
    Ok(())
}

#[test]
fn replay_can_replace_its_archive_but_not_with_a_profile() -> Result<()> {
    let scratch = Scratch::new()?;
    let source = scratch.path("source.index");
    let host = Program::<Elf64>::open_elf(fixture("host.elf"))?;
    let mut request = IndexBuildRequest::new(&host);
    request.output = Some(IndexOutput::new(&source));
    request.options.replay = Replay::Record;
    let cold = request.build()?;
    let expected = fs::read(&source)?;
    request.options.replay = Replay::From(source.clone());
    let in_place = request.build()?;
    assert_eq!(in_place.replay.reused_sccs, cold.replay.reanalyzed_sccs);
    assert_eq!(fs::read(&source)?, expected);
    let alias = scratch.path("alias");
    fs::hard_link(&source, &alias)?;
    let dest = scratch.path("new.index");
    for profile in [&source, &alias] {
        let mut output = IndexOutput::new(&dest);
        output.profile = Some(profile.to_owned());
        request.output = Some(output);
        expect_refusal(&request, "profile cannot overwrite replay archive");
        assert_eq!(fs::read(profile)?, expected);
        assert!(!dest.exists());
    }
    Ok(())
}

#[test]
fn linked_n64_fixture_replays_the_same_immutable_archive_and_cache() -> Result<()> {
    let scratch = Scratch::new()?;
    let result = replay_request(
        &scratch,
        "linked-boot",
        IndexBuildRequest::fixture(EmbeddedFixture::N64),
    )?;
    let contract = &result.artifact.header.semantic_contract;
    assert!(matches!(
        contract.placement,
        ir_index::ImagePlacement::MappedBoot {
            memory: ir_index::BootMemory::ImmutableRanges { .. },
            ..
        }
    ));
    assert_eq!(contract.boot_rodata.len(), 1);
    assert!(
        contract.boot_rodata[0].0 <= row(&result.artifact, "entry").entry.1
            && row(&result.artifact, "entry").entry.1 < contract.boot_rodata[0].1
    );
    Ok(())
}

#[test]
fn ordinary_and_linked_elf_authority_and_project_binding() -> Result<()> {
    let scratch = Scratch::new()?;
    let host = Program::<Elf64>::open_elf(fixture("host.elf"))?;
    let alone = replay(&scratch, "host", &host, &[])?.artifact;
    for name in ["host_fill", "host_peek", "host_visit"] {
        assert!(
            unknown(row(&alone, name)) && !row(&alone, name).local().linked_library,
            "{name} alone"
        );
        assert!(
            row(&alone, name).machine().effects.host_observer,
            "{name} alone"
        );
    }

    let lib_index = scratch.path("libfill.index");
    let lib = library(
        &Program::<Elf64>::open_elf(fixture("libfill.so"))?,
        &lib_index,
    )?;
    let exports = lib.exports.as_ref().expect("export table");
    let names: Vec<_> = exports
        .symbols
        .iter()
        .map(|e| (e.name.as_deref(), e.summary.is_some()))
        .collect();
    assert_eq!(
        names,
        [
            (Some("fill"), true),
            (Some("peek"), true),
            (Some("visit"), true)
        ]
    );

    let links = [("libfill.so".into(), lib_index.clone())];
    let linked = replay(&scratch, "linked", &host, &links)?.artifact;
    let peek = row(&linked, "host_peek");
    assert!(
        !unknown(peek) && peek.local().linked_library && !peek.machine().effects.host_observer,
        "{peek:?}"
    );
    // fill reads the preemptible fill_count through a static-only GLOB_DAT.
    // The name still binds, but cannot provide a closed semantic interface.
    let fill = row(&linked, "host_fill");
    assert!(
        unknown(fill) && fill.local().linked_library && fill.machine().effects.host_observer,
        "{fill:?}"
    );
    // The library calls whatever the host passes: nothing about it is known.
    let visit = row(&linked, "host_visit");
    assert!(
        visit.machine().effects.unknown_call
            && visit.machine().effects.unknown_write
            && visit.local().linked_library,
        "{visit:?}"
    );
    assert!(visit.machine().effects.host_observer, "{visit:?}");
    assert!(!row(&linked, "bump").local().linked_library);
    let lines = linked_lines(&linked);
    assert_eq!(lines.len(), 1, "{lines:?}");
    assert!(
        lines[0].starts_with("libfill.so: SHA-1 ")
            && lines[0].contains(" (3 imports bound) at 0x7e0000000000 from "),
        "{}",
        lines[0]
    );
    let window = linked
        .objects
        .iter()
        .find(|label| label.name == "libfill.so")
        .expect("window label");
    assert_eq!(
        (window.base, window.size),
        (0x7e00_0000_0000, exports.image.1 - exports.image.0)
    );

    let project = scratch.0.join("project");
    fs::create_dir(&project)?;
    fs::copy(&lib_index, project.join("libfill.index"))?;
    fs::write(
        project.join("manifest.json"),
        format!(
            r#"{{"version":1,"sha1":"{}","isa":"x86","abi":"sysv","linked_libraries":[{{"name":"libfill.so","index":"libfill.index"}}]}}"#,
            linked.header.semantic_contract.sha1
        ),
    )?;

    let mut request = IndexBuildRequest::new(&host);
    request.project = Some(project.clone());
    request.options.replay = Replay::Record;
    let by_project = scratch.path("project.index");
    request.output = Some(IndexOutput::new(&by_project));
    request.build()?;
    assert_eq!(
        fs::read(&by_project)?,
        fs::read(scratch.path("linked.cold.index"))?
    );
    request.output = Some(IndexOutput::new(project.join("manifest.json")));
    let failure = request.build().err().expect("guard project metadata");
    assert!(
        failure.to_string().contains("project input metadata"),
        "{failure}"
    );
    Ok(())
}

#[test]
fn swapped_library_reanalyzes_only_affected_sccs() -> Result<()> {
    let scratch = Scratch::new()?;
    let host = Program::<Elf64>::open_elf(fixture("host.elf"))?;
    // Keep an untainted v1 for the known-to-unknown transition: return
    // after slot[2] = 42, before the GOT load of fill_count.
    let mut image = fs::read(fixture("libfill.so"))?;
    image[0x1007] = 0xc3;

    let direct = scratch.path("direct.index");
    let other = scratch.path("libfill2.index");
    library(&Program::<Elf64>::from_elf_bytes(image)?, &direct)?;
    library(&Program::<Elf64>::open_elf(fixture("libfill2.so"))?, &other)?;
    let cold = replay(&scratch, "direct", &host, &[("libfill.so".into(), direct)])?;
    assert_eq!(cold.replay.reanalyzed_sccs, 8);
    assert!(!unknown(row(&cold.artifact, "host_fill")));
    let mut request = IndexBuildRequest::new(&host);
    request.links.push(("libfill.so".into(), other));
    let path = scratch.path("swapped.index");
    request.output = Some(IndexOutput::new(&path));
    request.options.replay = Replay::From(scratch.path("direct.cold.index"));
    let swapped = request.build()?;
    assert!(unknown(row(&swapped.artifact, "host_fill")));
    assert_eq!(
        (
            swapped.replay.reused_sccs,
            swapped.replay.reanalyzed_sccs,
            swapped.replay.fallback
        ),
        (1, 7, false)
    );
    let cold_path = scratch.path("swapped.cold.index");
    request.output = Some(IndexOutput::new(&cold_path));
    request.options.replay = Replay::Record;
    request.build()?;
    assert_eq!(fs::read(path)?, fs::read(cold_path)?);
    Ok(())
}

#[test]
fn linked_elf_preserves_shape_and_out_writes() -> Result<()> {
    let scratch = Scratch::new()?;
    let lib_index = scratch.path("libshape.index");
    let lib = library(
        &Program::<Elf64>::open_elf(fixture("libshape.so"))?,
        &lib_index,
    )?;
    let exports = lib.exports.as_ref().expect("export table");
    let names: Vec<_> = exports
        .symbols
        .iter()
        .map(|export| (export.name.as_deref(), export.summary.is_some()))
        .collect();
    assert_eq!(
        names,
        [
            (Some("shape_area"), true),
            (Some("shape_height"), true),
            (Some("shape_init"), true)
        ]
    );
    // `*(*(s + 0) + 0)`: the one table stored at `[s + 0]` corroborates its first entry.
    let rect_area = row(&lib, "rect_area").entry;
    let sites = row(&lib, "shape_area")
        .joined()
        .indirect_sites
        .as_ref()
        .expect("indirect sites");
    assert_eq!(sites.len(), 1, "{sites:?}");
    assert_eq!(sites[0].targets, [rect_area], "{sites:?}");
    assert_eq!(sites[0].completeness, ir_index::Completeness::Corroborated);
    assert_eq!(
        sites[0].reason,
        Some(IndirectReason::SlotOfReadonlyTablesStoredAtTheVptrOffset)
    );
    assert_eq!(
        sites[0].evidence.slot,
        Some(ir_index::DispatchSlot {
            offset: 0,
            vptr: Some(0)
        })
    );
    let rdi = arch_common::abi::SYSV.args[0].0;
    let init = row(&lib, "shape_init");
    let ops = init
        .out_writes()
        .iter()
        .find(|write| write.register == rdi && write.offset == 0)
        .expect("ops out-write");
    assert_eq!(ops.bits, 64);
    assert!(ops.value.is_some(), "{ops:?}");

    let host = Program::<Elf64>::open_elf(fixture("shape_host.elf"))?;
    let alone = IndexBuildRequest::new(&host).build()?.artifact;
    let linked = replay(
        &scratch,
        "shape",
        &host,
        &[("libshape.so".into(), lib_index)],
    )?
    .artifact;
    // The host bodies only pass the pointer on: its shape comes from the library's scheme.
    for (name, field) in [("host_height", "+12 bv32 R"), ("host_make", "+8 bv32 W")] {
        assert!(
            !alone
                .functions
                .iter()
                .find(|f| f.name == name)
                .expect("alone row")
                .local()
                .input_types
                .get(&rdi)
                .is_some_and(|ty| ty.is_pointer())
        );
        let row = row(&linked, name);
        assert!(
            row.local().linked_library
                && row
                    .local()
                    .input_types
                    .get(&rdi)
                    .is_some_and(|ty| ty.is_pointer()),
            "{name}: {row:?}"
        );
        assert!(
            row.local().shapes.iter().enumerate().any(|(i, shape)| shape
                .display(ir_index::ShapeRef(i as u32))
                .to_string()
                .contains(field)),
            "{name}: {:?}",
            row.local().shapes
        );
    }
    // The constructor's writes reach the host caller's object.
    let make = row(&linked, "host_make");
    assert!(!unknown(make), "{make:?}");
    // The dispatcher's callback slot shows through: a code pointer at +0 of the ops table at +0.
    let area = row(&linked, "host_area");
    assert!(
        area.local().shapes.iter().enumerate().any(|(i, shape)| {
            let text = shape.display(ir_index::ShapeRef(i as u32)).to_string();
            text.contains("+0 bv64 R:code") && text.contains("linked(")
        }),
        "{:?}",
        area.local().shapes
    );
    Ok(())
}

#[test]
fn pe_scoped_roots_exports_and_repeatable_catalog() -> Result<()> {
    let scratch = Scratch::new()?;
    let pe = Program::<Pe64>::from_pe_bytes(pe_fixture::fixture(false))?;
    let result = replay(&scratch, "pe", &pe, &[])?;
    let entry = pe_fixture::IMAGE_BASE + u64::from(pe_fixture::ENTRY_RVA);
    assert_eq!(row(&result.artifact, "entry_probe").entry.1, entry);
    let symbols = &result
        .artifact
        .exports
        .as_ref()
        .expect("PE exports")
        .symbols;
    assert!(symbols.iter().any(|e| e.ordinal == Some(2)
        && e.entry.is_none()
        && e.forward.as_deref() == Some("other_module.Forwarded")));
    let mut request = IndexBuildRequest::new(&pe);
    assert!(request.add_pe_export(2).is_err());
    assert_eq!(request.add_pe_export(1)?.pc, entry);
    let selected = request.build()?;
    assert!(
        !selected
            .artifact
            .header
            .semantic_contract
            .assumptions
            .leaf_vtables
    );
    Ok(())
}

#[test]
fn an_unpublished_but_relocatable_pe_table_still_widens_patch_impact() -> Result<()> {
    use ir_image::{PatchEdit, PatchSet};
    use ir_sdk::patch::{PatchImpact, analyze_patch_impact};

    let mut image = PeBuilder::new(false);
    image.entry = 0x1000;
    image.runtime_functions.push(RuntimeFunction {
        code: 0x1000..0x1006,
        unwind: Unwind::Info(&[1, 0, 0, 0]),
    });
    let entry = pe_fixture::IMAGE_BASE + 0x1000;
    image.section(".text", 0x1000, 0x1000, CODE, vec![0xb8, 1, 0, 0, 0, 0xc3]);
    image.dir64.push(0x6000);
    image.section(
        ".rodata",
        0x6000,
        0x1000,
        READ_ONLY,
        entry.to_le_bytes().to_vec(),
    );
    let pe = Program::<Pe64>::from_pe_bytes(image.build())?;
    let index = IndexBuildRequest::new(&pe).build()?.artifact;
    let edit = PatchEdit::new(entry + 1, vec![1], vec![2], None)?;
    let patched = pe.apply_patch(PatchSet::from_edits(vec![edit])?)?;
    let PatchImpact::Widened(impact) = analyze_patch_impact(&index, &patched)? else {
        panic!("bounded patch probe cannot reproduce structural table discovery");
    };
    assert!(
        impact
            .reasons()
            .iter()
            .any(|r| r.reason == "unbounded_discovery_projection")
    );
    Ok(())
}

#[test]
fn embedded_fixtures_share_the_profiled_pipeline() -> Result<()> {
    for mode in [
        EmbeddedFixture::X86,
        EmbeddedFixture::Arm,
        EmbeddedFixture::Thumb,
    ] {
        let result = IndexBuildRequest::fixture(mode).build()?;
        assert!(!result.profile.functions.is_empty());
        assert!(
            result
                .artifact
                .functions
                .iter()
                .any(|f| f.failure().is_none())
        );
        let mut bytes = Vec::new();
        result.artifact.write(&mut bytes)?;
        assert_eq!(
            Index::read(bytes.as_slice())?.functions,
            result.artifact.functions
        );
    }
    Ok(())
}

// Synthetic localized PE: callback C is reachable from a leaf, D calls C,
// and E has a foreign flow-loss dependency on D. No assembler or binary tools.
struct CodeBuf {
    base: u64,
    bytes: Vec<u8>,
}

impl CodeBuf {
    fn new(base: u64) -> Self {
        Self {
            base,
            bytes: Vec::new(),
        }
    }

    fn pc(&self) -> u64 {
        self.base + self.bytes.len() as u64
    }

    fn emit(&mut self, data: &[u8]) -> u64 {
        let start = self.pc();
        self.bytes.extend_from_slice(data);
        start
    }

    fn disp(&self, len: u64, target: u64) -> [u8; 4] {
        let next = self.pc() + len;
        let delta = i32::try_from(target as i128 - next as i128).expect("rel32 fits");
        delta.to_le_bytes()
    }

    fn lea_rip(&mut self, prefix: [u8; 3], target: u64) -> u64 {
        let d = self.disp(7, target);
        self.emit(&[prefix[0], prefix[1], prefix[2], d[0], d[1], d[2], d[3]])
    }

    fn lea_rcx(&mut self, target: u64) -> u64 {
        self.lea_rip([0x48, 0x8d, 0x0d], target)
    }
    fn call_rel(&mut self, target: u64) -> u64 {
        let d = self.disp(5, target);
        self.emit(&[0xe8, d[0], d[1], d[2], d[3]])
    }

    fn jmp_rel(&mut self, target: u64) -> u64 {
        let d = self.disp(5, target);
        self.emit(&[0xe9, d[0], d[1], d[2], d[3]])
    }

    fn call_mem(&mut self, slot: u64) -> u64 {
        let d = self.disp(6, slot);
        self.emit(&[0xff, 0x15, d[0], d[1], d[2], d[3]])
    }
}
fn row_at(index: &Index, at: u64) -> Option<&PublishedSummary> {
    index.functions.iter().find(|f| f.entry.1 == at)
}

#[test]
fn pe_leaf_excludes_conflicting_callback_and_foreign_flow_loss() -> Result<()> {
    let base = pe_fixture::IMAGE_BASE;
    let iat_slot = base + u64::from(NAMED_IAT_RVA);
    let ctor_rva = 0x1080u32;
    let member_rva = 0x1100u32;
    let leaf_rva = 0x1200u32;
    let cb_c_rva = 0x1240u32;
    let cb_d_rva = 0x1260u32;
    let cb_e_rva = 0x1290u32;
    let vtable_rva = 0x6000u32;

    let build_pe = |with_leaf_conflict: bool| -> Vec<u8> {
        let mut code = CodeBuf::new(base + 0x1000);
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        if with_leaf_conflict {
            code.call_rel(base + u64::from(ctor_rva));
        }
        code.lea_rcx(base + u64::from(cb_c_rva));
        code.call_mem(iat_slot);
        code.lea_rcx(base + u64::from(cb_d_rva));
        code.call_mem(iat_slot);
        code.lea_rcx(base + u64::from(cb_e_rva));
        code.call_mem(iat_slot);
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
        let entry_end = (code.pc() - base) as u32;

        while code.pc() < base + u64::from(ctor_rva) {
            code.bytes.push(0x90);
        }
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        let d = code.disp(7, base + u64::from(vtable_rva));
        code.emit(&[0x48, 0x8d, 0x05, d[0], d[1], d[2], d[3]]);
        code.emit(&[0x48, 0x89, 0x01]);
        code.emit(&[0x48, 0x8b, 0x01, 0xff, 0x50, 0x08]);
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);
        let ctor_end = (code.pc() - base) as u32;

        while code.pc() < base + u64::from(member_rva) {
            code.bytes.push(0x90);
        }
        code.emit(&[0x89, 0xc8, 0xc3]);
        let member_end = (code.pc() - base) as u32;

        while code.pc() < base + u64::from(leaf_rva) {
            code.bytes.push(0x90);
        }
        code.jmp_rel(base + u64::from(cb_c_rva));

        // Restricted leaf-target callback C reads the IAT and returns so
        // `win64_leaf` accepts `leaf_rva -> cb_c_rva`.
        while code.pc() < base + u64::from(cb_c_rva) {
            code.bytes.push(0x90);
        }
        let d = code.disp(7, iat_slot);
        code.emit(&[0x48, 0x8b, 0x05, d[0], d[1], d[2], d[3]]);
        code.emit(&[0xc3]);

        // Restricted callback D forwards an unresolved table pointer loaded from
        // its live incoming [rdx] into E before calling C (since Win64 calls
        // clobber volatile rdx), then reads the IAT and calls C.
        while code.pc() < base + u64::from(cb_d_rva) {
            code.bytes.push(0x90);
        }
        code.emit(&[0x48, 0x83, 0xec, 0x28]);
        code.emit(&[0x48, 0x8b, 0x0a]); // mov rcx, [rdx]
        code.call_rel(base + u64::from(cb_e_rva));
        let d = code.disp(7, iat_slot);
        code.emit(&[0x48, 0x8b, 0x05, d[0], d[1], d[2], d[3]]);
        code.call_rel(base + u64::from(cb_c_rva));
        code.emit(&[0x48, 0x83, 0xc4, 0x28, 0xc3]);

        // Callback E performs a memory-indirect dispatch through its incoming RCX
        // parameter (`call qword ptr [rcx]`), so backward value-flow enters caller D
        // and records a foreign flow loss with `loss.owner == D`.
        while code.pc() < base + u64::from(cb_e_rva) {
            code.bytes.push(0x90);
        }
        code.emit(&[
            0x48, 0x83, 0xec, 0x28, 0xff, 0x11, 0x48, 0x83, 0xc4, 0x28, 0xc3,
        ]);

        let mut pe = PeBuilder::new(false);
        pe.entry = 0x1000;
        pe.imports = vec![ImportModule {
            name: "USER32.dll",
            symbols: &[ImportSymbol::Name("EnumWindows")],
        }];
        pe.runtime_functions = vec![RuntimeFunction {
            code: 0x1000..entry_end,
            unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]),
        }];
        if with_leaf_conflict {
            pe.runtime_functions.push(RuntimeFunction {
                code: ctor_rva..ctor_end,
                unwind: Unwind::Info(&[1, 4, 1, 0, 4, 0x42, 0, 0]),
            });
            pe.runtime_functions.push(RuntimeFunction {
                code: member_rva..member_end,
                unwind: Unwind::Info(&[1, 0, 0, 0]),
            });
            let mut vtable = Vec::with_capacity(16);
            vtable.extend((base + u64::from(member_rva)).to_le_bytes());
            vtable.extend((base + u64::from(leaf_rva)).to_le_bytes());
            pe.dir64.push(vtable_rva);
            pe.dir64.push(vtable_rva + 8);
            pe.section(".rodata", vtable_rva, 0x1000, READ_ONLY, vtable);
        }
        pe.section(".text", 0x1000, 0x1000, CODE, code.bytes);
        pe.build()
    };

    // Positive control without leaf conflict: confirm E really records a foreign
    // flow loss owned by D (`flow_losses.owner == D`).

    let analyze = |bytes| -> Result<_> {
        let scratch = Scratch::new()?;
        let pe = Program::<Pe64>::from_pe_bytes(bytes)?;
        let mut request = IndexBuildRequest::new(&pe);
        request.options.import_callbacks = true;
        let path = scratch.path("callbacks.index");
        request.options.replay = Replay::Record;
        request.output = Some(IndexOutput::new(&path));
        let cold = request.build()?;
        let expected = fs::read(&path)?;
        request.options.jobs = 3;
        let parallel = scratch.path("parallel.index");
        request.output = Some(IndexOutput::new(&parallel));
        request.build()?;
        assert_eq!(fs::read(&parallel)?, expected);
        request.options.replay = Replay::From(path);
        let warm = request.build()?;
        assert!(warm.replay.reused_sccs > 0);
        assert_eq!(warm.diagnostics, cold.diagnostics);
        let bytes = fs::read(&parallel)?;
        assert_eq!(bytes, expected);
        Ok((Index::read(bytes.as_slice())?, warm.diagnostics))
    };
    let (pos_idx, _) = analyze(build_pe(false))?;
    assert!(
        row_at(&pos_idx, base + u64::from(cb_c_rva)).is_some(),
        "positive control C must exist"
    );
    assert!(
        row_at(&pos_idx, base + u64::from(cb_d_rva)).is_some(),
        "positive control D must exist"
    );
    let pos_e =
        row_at(&pos_idx, base + u64::from(cb_e_rva)).expect("positive control E must exist");
    assert!(
        pos_e
            .joined()
            .flow_losses
            .iter()
            .any(|loss| loss.owner.1 == base + u64::from(cb_d_rva)),
        "positive control E must carry a foreign flow loss owned by D: {:?}",
        pos_e.joined().flow_losses
    );

    // Conflict case: leaf tail-jumps to C, excluding C, D, and foreign-dependent E.

    assert!(pos_e.machine().effects.unknown_call);
    let (idx, diagnostics) = analyze(build_pe(true))?;
    assert!(diagnostics.iter().any(|d|matches!(d,IndexDiagnostic::CallbackPartition(note) if note.starts_with("import-callback-authority: excluded=3 "))));
    let leaf = row_at(&idx, base + u64::from(leaf_rva)).expect("PE vtable leaf must be recovered");
    assert!(
        !leaf.authority().is_restricted(),
        "leaf stays unrestricted: {:?}",
        leaf.authority()
    );
    assert!(
        row_at(&idx, base + u64::from(cb_c_rva)).is_none(),
        "conflicting callback C must be excluded"
    );
    assert!(
        row_at(&idx, base + u64::from(cb_d_rva)).is_none(),
        "dependent callback D must be excluded"
    );
    assert!(
        row_at(&idx, base + u64::from(cb_e_rva)).is_none(),
        "foreign flow-loss dependent E must be excluded"
    );
    assert!(
        idx.header
            .contracts
            .iter()
            .any(|c| c.starts_with("import-callback-authority: excluded=3 ")),
        "all three exclusions must be reported honestly: {:?}",
        idx.header.contracts
    );
    assert!(
        idx.functions
            .iter()
            .flat_map(|row| &row.joined().flow_losses)
            .all(|loss| loss.owner.1 != base + u64::from(cb_c_rva)
                && loss.owner.1 != base + u64::from(cb_d_rva)),
        "no surviving row may retain a foreign flow loss owned by excluded callback C or D"
    );
    Ok(())
}

#[test]
fn open_elf_automatically_protects_its_source_binary() -> Result<()> {
    let scratch = Scratch::new()?;
    let source = scratch.path("host.elf");
    let bytes = fs::read(fixture("host.elf"))?;
    fs::write(&source, &bytes)?;
    let program = Program::<Elf64>::open_elf(&source)?;
    let mut request = IndexBuildRequest::new(&program);
    request.output = Some(IndexOutput::new(&source));
    expect_refusal(&request, "refusing to overwrite source");
    assert_eq!(fs::read(&source)?, bytes);
    Ok(())
}

#[cfg(unix)]
#[test]
fn renamed_source_binary_remains_protected_by_descriptor_identity() -> Result<()> {
    let scratch = Scratch::new()?;
    let original = scratch.path("host.elf");
    let renamed = scratch.path("renamed.elf");
    let bytes = fs::read(fixture("host.elf"))?;
    fs::write(&original, &bytes)?;
    let program = Program::<Elf64>::open_elf(&original)?;
    fs::rename(&original, &renamed)?;
    let mut request = IndexBuildRequest::new(&program);
    request.output = Some(IndexOutput::new(&renamed));
    expect_refusal(&request, "refusing to overwrite source");
    assert_eq!(fs::read(&renamed)?, bytes);
    Ok(())
}
