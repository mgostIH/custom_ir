//! Read-only image inspection: bytes, words, pattern/pointer search,
//! disassembly, symbol resolution, and discipline-preserving IR, CFG, pseudo-C,
//! slice, and specialization helpers.
//!
//! Raw image reads, literal hits, and pointer candidates are presentation and
//! discovery aids only; they never promote unproved dispatch edges or alter
//! proof authority. Lifting helpers explicitly preserve [`crate::view::LiftDiscipline`].

mod bytes;
mod disasm;
mod lift;
mod search;
mod dossier;
mod report;
mod slice;
mod specialize;
mod prune;
mod session;
mod target;
#[cfg(feature = "gba-replay")]
pub use session::inspect_captures;

pub use dossier::indexed_hardware;
pub use session::{InspectionFormat, InspectionOptions, InspectionResources, InspectionView, inspect_image, inspect_fixture, inspect_fixture_set, decompile_image, read_index};
pub use slice::Query as SliceQuery;
pub use specialize::Query as Specialization;
pub use ir_analysis::{discover::Limits, frame::FrameContract, view::IrView};
pub use ir_image::{AdmittedImage,fixture::EmbeddedFixture};
pub use ir_core::{ast::{BlockId,ContextId},provenance::Address};
pub use ir_index::{GuestCodePc, GuestDataAddr, GuestSite, overlay::PcSelector};

pub use bytes::{
    ByteSlice, DEFAULT_BYTE_LENGTH, DecodedWord, MAX_BYTE_LENGTH, SELECTOR_BYTES, WordFormat,
    WordsPreview, admitted_decode, admitted_elf_decode, check_byte_length, elf_start, elf_symbol,
    elf_symbols, exact_preview, parse_address, pe_symbol, pe_symbols, preview_at, printable,
    read_bytes, read_words, report_mappings, symbol_matches, validate_selector, write_preview,
    write_words_preview,
};
pub(crate) use bytes::pe_entry;
pub use disasm::{
    DEFAULT_AFTER, DEFAULT_BEFORE, DEFAULT_MAX_BYTES, DisasmBuilder, DisasmInst, DisasmListing,
    DisasmRequest, MAX_AFTER, MAX_BEFORE, MAX_BYTES_CAP, disassemble, resolve_disasm_symbol,
    write_disasm_report,
};
pub(crate) use lift::PseudoInput;
pub use ir_report::pseudo::{
    BranchArm, BranchWitness, ProofStatus, DisplayHint, Invalidation, Refresh, PSEUDO_JSON_VERSION,
    BoundaryEdge, DecompEdge, DecompExpr, DecompFunc, DecompNode, DecompSource, DecompSubject,
    DecompVerifier, EditError, ElisionReason, ExprId, ExprKind, NodeId, NodeKind, NodeOrigins,
    OmittedRegion, ParallelBind, PlanDisposition, ProofAnnotation, ProofAuthority, ProofCompleteness,
    ProofSource, ProofValidity, ProvenanceMap, SummaryKind, TransferKind, Zoom,
};
pub use lift::{
    CfgBlockSummary, CfgSummary, IrListing, LiftedFunction, PseudoListing, SliceDirection,
    SliceReport, SpecializeBudget, SpecializeReport, lift_function,
};
pub use search::{
    DEFAULT_SEARCH_LIMIT, EncodingChoice, LiteralHit, MAX_LITERAL_BYTES, MAX_SCAN_MATCHES,
    MAX_STRIDED_POINT_CHECKS, MAX_WITNESSES_PER_HIT, PointerMatch, ScopeChoice, SearchMode,
    SearchReport, SearchRequest, TextSearch, pointer_matches_for_xref, search_bound, search_bytes,
    search_image_report, with_image_word_probe, write_search_report,
};
