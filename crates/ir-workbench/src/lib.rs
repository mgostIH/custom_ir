//! Index-aware probe planning and projection of runtime observations.
#![forbid(unsafe_code)]

use ir_index::{Pc, trace::Vptr};
use ir_protocol::{Coord, ObservedVptr};

pub mod claim;
pub mod eval_status;
pub mod evidence;
pub mod frames;
pub mod index_build;
pub mod plan;
pub mod trace;
pub mod trace_export;
pub mod workspace;

pub use plan::{ProbePlanOptions, plan_probes};
pub use trace_export::{
    TraceProjectionReport, to_ir_trace_v2, to_ir_trace_v2_branch_with_report, to_ir_trace_v2_json,
    to_ir_trace_v2_with_report,
};

pub fn coord_from_pc(Pc(context, addr): Pc) -> Coord { Coord { context, addr } }
pub fn pc_from_coord(coord: Coord) -> Pc { Pc(coord.context, coord.addr) }

pub fn vptr_from_observation(value: ObservedVptr) -> Vptr {
    match value {
        ObservedVptr::Module(n) => Vptr::Module(n),
        ObservedVptr::External(n) => Vptr::External(n),
    }
}

pub fn observation_from_vptr(value: Vptr) -> ObservedVptr {
    match value {
        Vptr::Module(n) => ObservedVptr::Module(n),
        Vptr::External(n) => ObservedVptr::External(n),
    }
}
