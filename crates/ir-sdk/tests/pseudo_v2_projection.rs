//! The wire format is a projection, never a proof or a snapshot admission API.
#![forbid(unsafe_code)]

use ir_sdk::{
    Gba, Program, PseudoStyle,
    frozen::FrozenCode,
    inspect::{
        BlockId, BranchWitness, DecompSource, DecompSubject, DecompVerifier, InspectionFormat,
        InspectionOptions, PSEUDO_JSON_VERSION, ProofAnnotation, ProofAuthority, ProofCompleteness,
        ProofStatus, decompile_image, inspect_image,
    },
};
use serde_json::{Value, json};

type Test = Result<(), Box<dyn std::error::Error>>;

// A second applicable impl makes the marker ambiguous at compile time if
// a future derive opens any of these types to deserialized authority.
const _: fn() = || {
    trait NoWireInput<Marker> {
        fn check() {}
    }
    impl<T> NoWireInput<()> for T {}
    impl<T: serde::Deserialize<'static>> NoWireInput<u8> for T {}
    <ProofAuthority as NoWireInput<_>>::check();
    <DecompSubject as NoWireInput<_>>::check();
    <ProofAnnotation as NoWireInput<_>>::check();
    <BranchWitness as NoWireInput<_>>::check();
    <ProofStatus as NoWireInput<_>>::check();
};

#[test]
fn imported_claims_are_only_descriptive_even_on_an_exact_snapshot() -> Test {
    let frozen = FrozenCode::<Gba>::from_thumb_bytes(0x0300_0000, [0x00, 0x68, 0x70, 0x47])?;
    let lifted = frozen.entry_function()?.lift()?;
    let mut f = lifted.decompile(PseudoStyle::Strict)?;
    assert_eq!(f.subject().source, DecompSource::Frozen(frozen.key()));
    let mut doc: Value = serde_json::from_str(&f.to_json()?)?;
    let body = &mut doc["functions"][0];
    assert_eq!(
        body["subject"]["source"],
        json!({"kind":"frozen", "snapshot_key":frozen.key().to_hex()})
    );
    assert_eq!(body["subject"]["entry"]["context"], 1);
    body["proof"] = json!({"status":"Proved", "source":"SatSmt", "completeness":"Complete", "validity":"Valid"});
    let untrusted: Value = serde_json::from_slice(&serde_json::to_vec(&body["proof"])?)?;
    // Even an editor copying the strongest possible label into a typed note
    // cannot cause a read, trap or control edge to be suppressed.
    f.annotate_proof(ProofAnnotation {
        subject: f.subject().clone(),
        note: untrusted.to_string(),
        authority: ProofAuthority::sat_smt(None, ProofCompleteness::Complete, Vec::new()),
    })?;
    DecompVerifier::verify(&f)?;
    assert_eq!(f.proof_status(), &ProofStatus::Unattempted);
    let refreshed: Value = serde_json::from_str(&f.to_json()?)?;
    let result = &refreshed["functions"][0];
    assert_eq!(result["annotation"]["descriptive_only"], true);
    assert_eq!(result["proof"], json!({"status":"Unattempted"}));
    for key in ["subject", "nodes", "expressions", "provenance"] {
        assert_eq!(result[key], body[key]);
    }
    let cut: Value = serde_json::from_str(&f.zoom_at(lifted.entry(), 0)?.to_json()?)?;
    assert_eq!(cut["functions"][0]["proof"], result["proof"]);
    Ok(())
}

#[test]
fn report_decorations_are_distinct_from_nullable_and_core_projection_fields() -> Test {
    let mut cart = vec![0; 0x100];
    cart.extend([0x6800u16, 0x4770].into_iter().flat_map(u16::to_le_bytes)); // ldr r0,[r0]; bx lr
    let program =
        Program::<Gba>::from_gba_bytes(cart, None, ir_image::AdmissionPolicy::AllowRawCartridge)?;
    let entry = program.thumb_function(0x0800_0100)?.address();
    for strict in [false, true] {
        let options = InspectionOptions {
            format: InspectionFormat::PseudoJson,
            pseudo_strict: strict,
            root_only: true,
            ..Default::default()
        };
        let report: Value =
            serde_json::from_str(&inspect_image(program.image(), entry, &options)?)?;
        let ast = decompile_image(program.image(), entry, &options)?;
        let retained: Value = serde_json::from_str(&ast.to_json()?)?;
        let projected: Value = serde_json::from_str(&ast.zoom([BlockId(0)])?.to_json()?)?;
        for doc in [&report, &retained, &projected] {
            assert_eq!(doc["format_version"], PSEUDO_JSON_VERSION);
            for key in [
                "format",
                "isa",
                "abi",
                "view",
                "frame",
                "memory",
                "strict",
                "type_analysis_notice",
            ] {
                assert_eq!(doc.get(key).ok_or(key)?, &report[key]);
            }
            let f = &doc["functions"][0];
            assert_eq!(f["subject"], report["functions"][0]["subject"]);
            for key in [
                "annotation",
                "zoom",
                "boundary_edges",
                "proof",
                "diagnostics",
                "accounting_verified",
            ] {
                assert!(f.get(key).is_some(), "{key}");
            }
        }
        let body = &report["functions"][0];
        assert_eq!(body.get("overlay"), Some(&Value::Null));
        assert!(body["params"].is_array());
        assert!(body.get("capabilities").is_some());
        assert_eq!(body["proof_branches"], json!([]));
        assert_eq!(body["site_receipt_annotations"], json!([]));
        assert_eq!(body["zoom"], Value::Null);
        assert!(projected["functions"][0]["zoom"].is_object());
        let mut reads = 0;
        for node in body["nodes"].as_array().ok_or("nodes")? {
            let transfer = node["kind"] == "transfer";
            assert_eq!(node.get("dispatch").is_some(), transfer);
            assert_eq!(node.get("fp_predicate").is_some(), transfer);
            let load = node["operation"]["kind"] == "read_mem";
            assert_eq!(node.get("access").is_some(), load);
            if load {
                reads += 1;
                assert_eq!(node["access"]["endian"], "Little");
                assert_eq!(node["access"]["width_bits"], 32);
                assert_eq!(node["operation"]["endian"], "Little");
            }
        }
        assert!(reads > 0);
        for doc in [&retained, &projected] {
            let f = &doc["functions"][0];
            for key in [
                "overlay",
                "params",
                "capabilities",
                "proof_branches",
                "site_receipt_annotations",
            ] {
                assert!(f.get(key).is_none(), "{key}");
            }
            for node in f["nodes"].as_array().ok_or("nodes")? {
                for key in ["access", "dispatch", "fp_predicate"] {
                    assert!(node.get(key).is_none(), "{key}");
                }
            }
        }
    }
    Ok(())
}
