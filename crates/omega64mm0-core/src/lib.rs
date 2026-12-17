#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod alu;
mod board;
pub mod conversion;
mod derivation;
pub mod file;
pub mod input;
pub mod machine;
mod proof;
pub mod reader;
pub mod text;
pub mod unify;
mod witness;
pub use alu::eval;
pub use derivation::{binds, check_closed, valid_lane_inputs, Failure, Node, CLOSED};
pub use proof::{verify, Goal, MAGIC};

pub const OPS: [&str; 33] = [
    "pinch",
    "coherence",
    "transpose",
    "count",
    "zoom",
    "eyes",
    "step",
    "hit",
    "dot",
    "spin",
    "quot",
    "rem",
    "crt",
    "tick",
    "plane",
    "cell",
    "shell",
    "conj",
    "no11",
    "shadow",
    "meet",
    "plus",
    "times",
    "minus",
    "and",
    "or",
    "xor",
    "shl",
    "shr",
    "div",
    "mod",
    "neg",
    "mulq",
];
