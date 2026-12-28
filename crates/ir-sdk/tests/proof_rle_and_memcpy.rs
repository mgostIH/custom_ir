//! Exercise the public proof script, including its live rechecks, replayed
//! byte/count/length mutations and missing-separation domain rejection.
#![forbid(unsafe_code)]

#[path = "../examples/11_rle_roundtrip_proof/proof.rs"]
mod proof;

use ir_sdk::verify::script::{Register, Scope, TerminationStatus, X86Reg};

#[test]
#[ignore = "requires GCC 16 x86-64; run with --release -- --ignored or via examples/run_all.sh"]
fn compiled_copy_encoder_and_inline_roundtrip() -> proof::Result<()> {
    let [copy, encode, roundtrip] = proof::run()?;
    for theorem in [&copy, &encode, &roundtrip] {
        let summary = theorem.summary();
        summary.require(TerminationStatus::Total, Scope::Conditional)?;
        assert_eq!(summary.scope(), Scope::Conditional);
        assert!(
            summary
                .program()
                .same_executable_policy(copy.summary().program())
        );
    }
    let copy = copy.summary();
    let enc = encode.summary();
    let rt = roundtrip.summary();
    assert_ne!(copy.address(), enc.address());
    assert_ne!(enc.address(), rt.address());
    assert_ne!(copy.address(), rt.address());

    // No writable stack or input. Only the two designated buffers may be
    // modified by the inlined driver; the final destination has exactly N bytes.
    let [dst] = &copy.layout().modifies[..] else {
        panic!("copy frame")
    };
    assert_eq!(dst.base(), copy.entry().reg(X86Reg::RDI.id())?);
    assert_eq!(dst.length(), copy.entry().reg(X86Reg::RDX.id())?);
    let [tmp] = &enc.layout().modifies[..] else {
        panic!("encoder frame")
    };
    assert_eq!(tmp.base(), enc.entry().reg(X86Reg::RDX.id())?);
    let writable = &rt.layout().modifies;
    assert_eq!(writable.len(), 2);
    let temp = rt.entry().reg(X86Reg::RDX.id())?;
    let out = rt.entry().reg(X86Reg::RCX.id())?;
    let n = rt.entry().reg(X86Reg::RSI.id())?;
    assert!(writable.iter().any(|span| span.base() == temp));
    assert!(
        writable
            .iter()
            .any(|span| span.base() == out && span.length() == n)
    );
    Ok(())
}
