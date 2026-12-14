//! The Rust printer of stark-field-gen: collate the IR manifest that Lean writes, then print
//! the collated SimdIR programs as a `no_std` crate.

pub mod config;
pub mod ir;
pub mod manifest;
pub mod print;
