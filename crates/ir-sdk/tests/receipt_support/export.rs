use ir_sat::spec::Verdict;
use ir_sdk::verify::{Input, LoadOptions, Subject};
use std::{error::Error, path::Path};
/// Publish only a checked total theorem, never a partial or sampled result.
pub fn prove(
    input: Input<'_>,
    options: LoadOptions<'_>,
    dir: &Path,
) -> Result<ir_sdk::verify::Proof, Box<dyn Error>> {
    let subject = Subject::load(
        input,
        LoadOptions {
            original_code: true,
            ..options
        },
    )?;
    let proof = subject.exact(ir_sat::spec::ExactLimits {
        drat: true,
        ..Default::default()
    })?;
    let Verdict::ProvedEquivalent { certificate } = &proof.verdict else {
        return Err(format!("expected total proof, got {:?}", proof.verdict).into());
    };
    let requests = subject.requests(certificate)?;
    ir_sdk::verify::publish_checked(dir, &requests, ir_sdk::CalleePolicy::ProjectVerified)?;
    Ok(proof)
}
