// Copyright (c) 2026 Karn Seth. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Karn Seth

//! SEC 1 v2.0 (§§2.3.3–2.3.4) uncompressed affine point codec for NIST P-521
//! (secp521r1, FIPS 186-5 / NIST SP 800-186 §3.2.1.5).
//!
//! This module covers only the fixed 133-byte uncompressed finite-point encoding
//! (`0x04 || x (66B BE) || y (66B BE)`). The 1-byte point-at-infinity encoding
//! `[0x00]` and 67-byte compressed encodings `0x02`/`0x03 || x` are outside the
//! `[u8; 133]` input/output type.

use crate::field::{
    ct_eq_u64, fe_add, fe_ct_eq, fe_ct_select, fe_from_bytes_be, fe_mul, fe_mul3_unreduced,
    fe_reduce_weak, fe_sqr, fe_sub, fe_to_bytes_be, Fe, FE_B, FE_ZERO,
};

/// Affine point coordinates `(x, y)` on NIST P-521.
///
/// The `x` and `y` fields are public and do not statically enforce `FeWeak` (`AffValid`)
/// or curve membership (`OnCurve`). Callers must enforce those invariants at the call site.
#[derive(Clone, Copy)]
pub struct AffinePoint {
    pub x: Fe,
    pub y: Fe,
}

/// Zero-coordinate sentinel returned on decode failure (`(0, 0)` does not lie on NIST P-521).
pub const AFFINE_ZERO: AffinePoint = AffinePoint {
    x: FE_ZERO,
    y: FE_ZERO,
};

/// Branchless check that a weak-reduced affine point `(x, y)` satisfies
/// `y^2 == x^3 - 3x + b (mod p)`.
///
/// Precondition: `p.x` and `p.y` satisfy `FeWeak` (`AffValid`).
/// Returns `1` if on curve, else `0`.
pub fn point_is_on_curve(p: &AffinePoint) -> u64 {
    let y2 = fe_sqr(&p.y);
    let x2 = fe_sqr(&p.x);
    let x3 = fe_mul(&x2, &p.x);
    let x3_m = fe_reduce_weak(&fe_mul3_unreduced(&p.x));
    let rhs = fe_add(&fe_sub(&x3, &x3_m), &FE_B);
    fe_ct_eq(&y2, &rhs)
}

/// Parse an uncompressed SEC 1 v2.0 finite point (`0x04 || x (66B BE) || y (66B BE)`)
/// and verify that `x, y < p` and `(x, y)` lies on NIST P-521.
///
/// Total over all `[u8; 133]` inputs (no precondition). Returns `(point, 1)` with
/// canonical coordinates on success, or `(AFFINE_ZERO, 0)` on any failure (including
/// any prefix byte other than `0x04`, non-canonical coordinates `>= p`, or off-curve points).
pub fn point_from_uncompressed_bytes(bytes: &[u8; 133]) -> (AffinePoint, u64) {
    let prefix_ok = ct_eq_u64(bytes[0] as u64, 4);

    let mut xb = [0u8; 66];
    let mut yb = [0u8; 66];
    let mut i: usize = 0;
    while i < 66 {
        xb[i] = bytes[1 + i];
        yb[i] = bytes[67 + i];
        i += 1;
    }

    let (x, x_ok) = fe_from_bytes_be(&xb);
    let (y, y_ok) = fe_from_bytes_be(&yb);
    let pt = AffinePoint { x, y };
    let on_curve = point_is_on_curve(&pt);
    let valid = prefix_ok & x_ok & y_ok & on_curve;
    let out = AffinePoint {
        x: fe_ct_select(&FE_ZERO, &pt.x, valid),
        y: fe_ct_select(&FE_ZERO, &pt.y, valid),
    };
    (out, valid)
}

/// Serialize a weak-reduced (`AffValid`) affine point to uncompressed SEC 1 format
/// (`0x04 || x (66B BE) || y (66B BE)`), canonicalizing each coordinate modulo `p`.
///
/// **Precondition / Contract:** Requires `p.x` and `p.y` to satisfy `FeWeak` (`AffValid`),
/// and for the output to be a valid SEC 1 v2.0 encoding, `(x mod p, y mod p)` must lie on
/// NIST P-521 (`OnCurve`). This function does **not** validate `OnCurve` and does **not**
/// reject `AFFINE_ZERO` (matching the Lean 4 theorem contract): passing `AFFINE_ZERO` emits
/// the off-curve byte string `0x04 || [0u8; 132]`, which `point_from_uncompressed_bytes`
/// rejects with `(AFFINE_ZERO, 0)`.
pub fn point_to_uncompressed_bytes(p: &AffinePoint) -> [u8; 133] {
    let xb = fe_to_bytes_be(&p.x);
    let yb = fe_to_bytes_be(&p.y);
    let mut out = [0u8; 133];
    out[0] = 4u8;
    let mut i: usize = 0;
    while i < 66 {
        out[1 + i] = xb[i];
        out[67 + i] = yb[i];
        i += 1;
    }
    out
}
