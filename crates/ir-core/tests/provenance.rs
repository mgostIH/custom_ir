use ir_core::{
    ast::{BlockId, ContextId},
    provenance::*,
};

#[test]
fn event_and_terminator_share_exact_source_bundle() {
    let b = BlockId(3);
    let address = |pc| Address {
        context: ContextId(1),
        pc,
    };
    let bundle: Bundle = vec![
        SourceInst {
            address: address(0x8002),
            bytes: [0x00, 0xf0].into(),
        },
        SourceInst {
            address: address(0x8004),
            bytes: [0x8c, 0xf8].into(),
        },
    ]
    .into();
    let mappings = Provenance::from([(Site::Inst(b, 0), bundle.clone()), (Site::Term(b), bundle)]);
    for sources in mappings.values() {
        assert_eq!(
            sources
                .iter()
                .map(|i| (i.address, i.bytes.as_ref()))
                .collect::<Vec<_>>(),
            [
                (address(0x8002), &[0, 0xf0][..]),
                (address(0x8004), &[0x8c, 0xf8][..])
            ]
        );
    }
}
