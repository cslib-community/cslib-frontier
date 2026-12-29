// Copyright (c) 2026 Karn Seth. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Karn Seth

//! Minimal safe, `#![no_std]`, zero-dependency SEC 1 v2.0 uncompressed NIST P-521
//! (secp521r1) point codec written in branchless portable Rust for Charon/Aeneas
//! Lean 4 extraction.
//!
//! Standards:
//! - FIPS 186-5 (Digital Signature Standard)
//! - NIST SP 800-186 (February 2023), §3.2.1.5 (P-521 domain parameters)
//! - SEC 1 v2.0, §§2.3.3–2.3.4 (uncompressed finite-point profile only)
//!
//! Note: The accompanying Lean 4 proofs verify functional correctness and absence
//! of arithmetic overflow/panics in the Aeneas-translated model; they do not claim
//! machine-code constant-time execution or memory erasure guarantees.

#![no_std]
#![forbid(unsafe_code)]

pub mod curve;
pub mod field;
