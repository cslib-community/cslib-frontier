// Copyright (c) 2026 Karn Seth. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Karn Seth

//! NIST P-521 prime field arithmetic modulo `p = 2^521 - 1` (FIPS 186-5 /
//! NIST SP 800-186 §3.2.1.5).
//!
//! Representation: 9 unsaturated limbs in radix `2^58` (`[58, 58, 58, 58, 58, 58, 58, 58, 57]`).
//! - Weak-reduced invariant (`FeWeak`): `limbs[0], limbs[2..8] < 2^58`, `limbs[1] <= 2^58`,
//!   and `limbs[8] < 2^57`.
//! - Bounded invariant (`FeBound k`): `limbs[0..8] <= k * 2^58` and `limbs[8] <= k * 2^57`.
//! - Canonical invariant (`FeCanonical`): `limbs[0..8] < 2^58`, `limbs[8] < 2^57`, and integer
//!   value strictly `< p` (the redundant representation of `0` as `p` is mapped to `[0; 9]`).
//!
//! All operations are written in `#![no_std]`, `#![forbid(unsafe_code)]` portable safe Rust
//! without value-dependent branches or memory indices in source. Because Rust/LLVM may
//! transform source-level operations during compilation, no machine-code constant-time
//! guarantee is claimed by the accompanying Lean 4 functional proof.

pub const MASK58: u64 = 0x03ff_ffff_ffff_ffff;
pub const MASK57: u64 = 0x01ff_ffff_ffff_ffff;
const MASK57_128: u128 = 0x01ff_ffff_ffff_ffff;

/// Field element modulo `p = 2^521 - 1` in 9-limb radix-`2^58` representation.
///
/// The `limbs` field is public and does not statically enforce `FeBound`/`FeWeak`/`FeCanonical`;
/// callers invoking arithmetic or serialization functions directly must uphold each function's
/// documented limb-bound precondition.
#[derive(Clone, Copy)]
pub struct Fe {
    pub limbs: [u64; 9],
}

pub const FE_ZERO: Fe = Fe { limbs: [0; 9] };

/// Curve parameter `b` for NIST P-521 (`y^2 = x^3 - 3x + b`, NIST SP 800-186 §3.2.1.5).
pub const FE_B: Fe = Fe {
    limbs: [
        0x03451fd46b503f00,
        0x00f7e20f4b0d3c7b,
        0x000bd3bb1bf07357,
        0x0147b1fa4dec594b,
        0x018ef109e1561939,
        0x026cc57cee2d2264,
        0x00540eea2da725b9,
        0x02687e4a688682da,
        0x0051953eb9618e1c,
    ],
};

/// Branchless bit-to-mask conversion: `0 -> 0`, `1 -> u64::MAX`.
/// Caller must pass `bit in {0, 1}`.
#[inline(always)]
pub fn ct_mask_u64(bit: u64) -> u64 {
    0u64.wrapping_sub(bit)
}

/// Branchless zero test: returns `1` if `x == 0`, else `0`.
#[inline(always)]
pub fn ct_is_zero_u64(x: u64) -> u64 {
    1u64 ^ ((x | 0u64.wrapping_sub(x)) >> 63)
}

/// Branchless equality test: returns `1` if `a == b`, else `0`.
#[inline(always)]
pub fn ct_eq_u64(a: u64, b: u64) -> u64 {
    ct_is_zero_u64(a ^ b)
}

#[inline(never)]
pub(crate) fn fe_ct_select_inner(a: &Fe, b: &Fe, choice: u64) -> Fe {
    let m = ct_mask_u64(choice);
    let nm = !m;
    Fe {
        limbs: [
            (a.limbs[0] & nm) | (b.limbs[0] & m),
            (a.limbs[1] & nm) | (b.limbs[1] & m),
            (a.limbs[2] & nm) | (b.limbs[2] & m),
            (a.limbs[3] & nm) | (b.limbs[3] & m),
            (a.limbs[4] & nm) | (b.limbs[4] & m),
            (a.limbs[5] & nm) | (b.limbs[5] & m),
            (a.limbs[6] & nm) | (b.limbs[6] & m),
            (a.limbs[7] & nm) | (b.limbs[7] & m),
            (a.limbs[8] & nm) | (b.limbs[8] & m),
        ],
    }
}

/// Branchless select between `a` (when `choice == 0`) and `b` (when `choice == 1`).
/// Caller must pass `choice in {0, 1}`.
#[inline(always)]
pub fn fe_ct_select(a: &Fe, b: &Fe, choice: u64) -> Fe {
    fe_ct_select_inner(a, b, choice)
}

/// Weak carry reduction for inputs satisfying `FeBound 32` (`limbs[0..8] <= 2^63`,
/// `limbs[8] <= 2^62`).
/// Output satisfies `FeWeak`: `r[0], r[2..8] < 2^58`, `r[1] <= 2^58`, `r[8] < 2^57`.
#[inline(always)]
pub fn fe_reduce_weak(a: &Fe) -> Fe {
    let c8 = a.limbs[8] >> 57;
    let r8_init = a.limbs[8] & MASK57;

    let t0 = a.limbs[0] + c8;
    let r0 = t0 & MASK58;
    let c0 = t0 >> 58;

    let t1 = a.limbs[1] + c0;
    let r1 = t1 & MASK58;
    let c1 = t1 >> 58;

    let t2 = a.limbs[2] + c1;
    let r2 = t2 & MASK58;
    let c2 = t2 >> 58;

    let t3 = a.limbs[3] + c2;
    let r3 = t3 & MASK58;
    let c3 = t3 >> 58;

    let t4 = a.limbs[4] + c3;
    let r4 = t4 & MASK58;
    let c4 = t4 >> 58;

    let t5 = a.limbs[5] + c4;
    let r5 = t5 & MASK58;
    let c5 = t5 >> 58;

    let t6 = a.limbs[6] + c5;
    let r6 = t6 & MASK58;
    let c6 = t6 >> 58;

    let t7 = a.limbs[7] + c6;
    let r7 = t7 & MASK58;
    let c7 = t7 >> 58;

    let t8 = r8_init + c7;
    let r8 = t8 & MASK57;
    let c8_2 = t8 >> 57;

    let s0 = r0 + c8_2;
    let out0 = s0 & MASK58;
    let out1 = r1 + (s0 >> 58);

    Fe {
        limbs: [out0, out1, r2, r3, r4, r5, r6, r7, r8],
    }
}

/// Full canonical reduction into `[0, p - 1]` (strictly `< 2^521 - 1`).
/// Proven for inputs satisfying `FeBound 32` (`limbs[0..8] <= 2^63`, `limbs[8] <= 2^62`).
#[inline(always)]
pub fn fe_canonicalize(a: &Fe) -> Fe {
    // First carry pass guarantees value < 2*p and limbs in weak-reduced range.
    let w = fe_reduce_weak(a);

    // Second carry pass handles the single extra bit in w.limbs[1] <= 2^58.
    let c8 = w.limbs[8] >> 57;
    let r8_0 = w.limbs[8] & MASK57;

    let t0 = w.limbs[0] + c8;
    let mut r0 = t0 & MASK58;
    let t1 = w.limbs[1] + (t0 >> 58);
    let mut r1 = t1 & MASK58;
    let t2 = w.limbs[2] + (t1 >> 58);
    let mut r2 = t2 & MASK58;
    let t3 = w.limbs[3] + (t2 >> 58);
    let mut r3 = t3 & MASK58;
    let t4 = w.limbs[4] + (t3 >> 58);
    let mut r4 = t4 & MASK58;
    let t5 = w.limbs[5] + (t4 >> 58);
    let mut r5 = t5 & MASK58;
    let t6 = w.limbs[6] + (t5 >> 58);
    let mut r6 = t6 & MASK58;
    let t7 = w.limbs[7] + (t6 >> 58);
    let mut r7 = t7 & MASK58;
    let t8 = r8_0 + (t7 >> 58);
    let mut r8 = t8 & MASK57;
    let c = t8 >> 57;

    // One tiny wrap in case r7 carried into r8 == 2^57.
    let u0 = r0 + c;
    r0 = u0 & MASK58;
    let u1 = r1 + (u0 >> 58);
    r1 = u1 & MASK58;
    let u2 = r2 + (u1 >> 58);
    r2 = u2 & MASK58;
    let u3 = r3 + (u2 >> 58);
    r3 = u3 & MASK58;
    let u4 = r4 + (u3 >> 58);
    r4 = u4 & MASK58;
    let u5 = r5 + (u4 >> 58);
    r5 = u5 & MASK58;
    let u6 = r6 + (u5 >> 58);
    r6 = u6 & MASK58;
    let u7 = r7 + (u6 >> 58);
    r7 = u7 & MASK58;
    r8 = (r8 + (u7 >> 58)) & MASK57;

    // Now value is strictly in [0, p]. Map p -> 0 without branching.
    let all = r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & (r8 | (1u64 << 57));
    let is_p = all.wrapping_add(1) >> 58;
    let keep = !ct_mask_u64(is_p);

    Fe {
        limbs: [
            r0 & keep,
            r1 & keep,
            r2 & keep,
            r3 & keep,
            r4 & keep,
            r5 & keep,
            r6 & keep,
            r7 & keep,
            r8 & keep,
        ],
    }
}

/// Branchless equality `a == b (mod p)` for inputs satisfying `FeBound 32`.
/// Returns `1` if equal modulo `p`, else `0`.
#[inline(always)]
pub fn fe_ct_eq(a: &Fe, b: &Fe) -> u64 {
    let ca = fe_canonicalize(a);
    let cb = fe_canonicalize(b);
    let diff = (ca.limbs[0] ^ cb.limbs[0])
        | (ca.limbs[1] ^ cb.limbs[1])
        | (ca.limbs[2] ^ cb.limbs[2])
        | (ca.limbs[3] ^ cb.limbs[3])
        | (ca.limbs[4] ^ cb.limbs[4])
        | (ca.limbs[5] ^ cb.limbs[5])
        | (ca.limbs[6] ^ cb.limbs[6])
        | (ca.limbs[7] ^ cb.limbs[7])
        | (ca.limbs[8] ^ cb.limbs[8]);
    ct_is_zero_u64(diff)
}

/// Unreduced componentwise addition (zero carries).
#[inline(always)]
pub fn fe_add_unreduced(a: &Fe, b: &Fe) -> Fe {
    Fe {
        limbs: [
            a.limbs[0] + b.limbs[0],
            a.limbs[1] + b.limbs[1],
            a.limbs[2] + b.limbs[2],
            a.limbs[3] + b.limbs[3],
            a.limbs[4] + b.limbs[4],
            a.limbs[5] + b.limbs[5],
            a.limbs[6] + b.limbs[6],
            a.limbs[7] + b.limbs[7],
            a.limbs[8] + b.limbs[8],
        ],
    }
}

/// Field addition returning a weak-reduced element (inputs weak-reduced).
#[inline(always)]
pub fn fe_add(a: &Fe, b: &Fe) -> Fe {
    let s = fe_add_unreduced(a, b);
    fe_reduce_weak(&s)
}

/// Unreduced subtraction `a - b + 2*p`, valid when `b` has `limbs[0..8] <= 2*MASK58`
/// and `limbs[8] <= 2*MASK57` (e.g. `FeWeak`) and `a` does not overflow when biased by `2*p`.
#[inline(always)]
pub fn fe_sub_2p(a: &Fe, b: &Fe) -> Fe {
    const P2_58: u64 = 2 * MASK58;
    const P2_57: u64 = 2 * MASK57;
    Fe {
        limbs: [
            a.limbs[0] + P2_58 - b.limbs[0],
            a.limbs[1] + P2_58 - b.limbs[1],
            a.limbs[2] + P2_58 - b.limbs[2],
            a.limbs[3] + P2_58 - b.limbs[3],
            a.limbs[4] + P2_58 - b.limbs[4],
            a.limbs[5] + P2_58 - b.limbs[5],
            a.limbs[6] + P2_58 - b.limbs[6],
            a.limbs[7] + P2_58 - b.limbs[7],
            a.limbs[8] + P2_57 - b.limbs[8],
        ],
    }
}

/// Field subtraction `a - b (mod p)` returning a weak-reduced element (inputs weak-reduced).
#[inline(always)]
pub fn fe_sub(a: &Fe, b: &Fe) -> Fe {
    let d = fe_sub_2p(a, b);
    fe_reduce_weak(&d)
}

/// Unreduced multiply by 3.
#[inline(always)]
pub fn fe_mul3_unreduced(a: &Fe) -> Fe {
    Fe {
        limbs: [
            a.limbs[0] * 3,
            a.limbs[1] * 3,
            a.limbs[2] * 3,
            a.limbs[3] * 3,
            a.limbs[4] * 3,
            a.limbs[5] * 3,
            a.limbs[6] * 3,
            a.limbs[7] * 3,
            a.limbs[8] * 3,
        ],
    }
}

#[inline(always)]
fn mul3(a0: u64, a1: u64, a2: u64, b0: u64, b1: u64, b2: u64) -> [u128; 5] {
    let a0 = a0 as u128;
    let a1 = a1 as u128;
    let a2 = a2 as u128;
    let b0 = b0 as u128;
    let b1 = b1 as u128;
    let b2 = b2 as u128;
    [
        a0 * b0,
        a0 * b1 + a1 * b0,
        a0 * b2 + a1 * b1 + a2 * b0,
        a1 * b2 + a2 * b1,
        a2 * b2,
    ]
}

/// Field multiplication `a * b (mod 2^521 - 1)` via 3x3 Karatsuba (54 `u64 x u64 -> u128` muls).
///
/// Accepts inputs satisfying `FeBound 8` (`limbs[0..8] <= 2^61` and `limbs[8] <= 2^60`)
/// and returns a weak-reduced element (`r[0], r[2..8] < 2^58`, `r[1] <= 2^58`, `r[8] < 2^57`).
/// Kept `#[inline(never)]` to limit caller code-size expansion and preserve the extracted call boundary.
#[inline(never)]
pub fn fe_mul(a: &Fe, b: &Fe) -> Fe {
    let p0 = mul3(
        a.limbs[0], a.limbs[1], a.limbs[2], b.limbs[0], b.limbs[1], b.limbs[2],
    );
    let p1 = mul3(
        a.limbs[3], a.limbs[4], a.limbs[5], b.limbs[3], b.limbs[4], b.limbs[5],
    );
    let p2 = mul3(
        a.limbs[6], a.limbs[7], a.limbs[8], b.limbs[6], b.limbs[7], b.limbs[8],
    );

    let mut t0 = p0[0] + (p1[3] << 1);
    let mut t1 = p0[1] + (p1[4] << 1);
    let mut t2 = p0[2];
    let mut t3 = p0[3] + (p2[0] << 1);
    let mut t4 = p0[4] + (p2[1] << 1);
    let t5_init = p2[2] << 1;
    let mut t6 = p1[0] + (p2[3] << 1);
    let mut t7 = p1[1] + (p2[4] << 1);
    let mut t8 = p1[2];

    let p01 = mul3(
        a.limbs[0] + a.limbs[3],
        a.limbs[1] + a.limbs[4],
        a.limbs[2] + a.limbs[5],
        b.limbs[0] + b.limbs[3],
        b.limbs[1] + b.limbs[4],
        b.limbs[2] + b.limbs[5],
    );
    t3 += p01[0] - p0[0] - p1[0];
    t4 += p01[1] - p0[1] - p1[1];
    let t5 = t5_init + (p01[2] - p0[2] - p1[2]);
    t6 += p01[3] - p0[3] - p1[3];
    t7 += p01[4] - p0[4] - p1[4];

    let p02 = mul3(
        a.limbs[0] + a.limbs[6],
        a.limbs[1] + a.limbs[7],
        a.limbs[2] + a.limbs[8],
        b.limbs[0] + b.limbs[6],
        b.limbs[1] + b.limbs[7],
        b.limbs[2] + b.limbs[8],
    );
    t6 += p02[0] - p0[0] - p2[0];
    t7 += p02[1] - p0[1] - p2[1];
    t8 += p02[2] - p0[2] - p2[2];
    t0 += (p02[3] - p0[3] - p2[3]) << 1;
    t1 += (p02[4] - p0[4] - p2[4]) << 1;

    let p12 = mul3(
        a.limbs[3] + a.limbs[6],
        a.limbs[4] + a.limbs[7],
        a.limbs[5] + a.limbs[8],
        b.limbs[3] + b.limbs[6],
        b.limbs[4] + b.limbs[7],
        b.limbs[5] + b.limbs[8],
    );
    t0 += (p12[0] - p1[0] - p2[0]) << 1;
    t1 += (p12[1] - p1[1] - p2[1]) << 1;
    t2 += (p12[2] - p1[2] - p2[2]) << 1;
    t3 += (p12[3] - p1[3] - p2[3]) << 1;
    t4 += (p12[4] - p1[4] - p2[4]) << 1;

    let r8_init = (t8 & MASK57_128) as u64;
    let c = t8 >> 57;

    let t0 = t0 + c;
    let r0 = (t0 as u64) & MASK58;
    let c = t0 >> 58;

    let t1 = t1 + c;
    let r1 = (t1 as u64) & MASK58;
    let c = t1 >> 58;

    let t2 = t2 + c;
    let r2 = (t2 as u64) & MASK58;
    let c = t2 >> 58;

    let t3 = t3 + c;
    let r3 = (t3 as u64) & MASK58;
    let c = t3 >> 58;

    let t4 = t4 + c;
    let r4 = (t4 as u64) & MASK58;
    let c = t4 >> 58;

    let t5 = t5 + c;
    let r5 = (t5 as u64) & MASK58;
    let c = t5 >> 58;

    let t6 = t6 + c;
    let r6 = (t6 as u64) & MASK58;
    let c = t6 >> 58;

    let t7 = t7 + c;
    let r7 = (t7 as u64) & MASK58;
    let c = t7 >> 58;

    let t8_final = (r8_init as u128) + c;
    let r8 = (t8_final as u64) & MASK57;
    let c8_2 = (t8_final >> 57) as u64;

    let s0 = r0 + c8_2;
    let out0 = s0 & MASK58;
    let out1 = r1 + (s0 >> 58);

    Fe {
        limbs: [out0, out1, r2, r3, r4, r5, r6, r7, r8],
    }
}

/// Field squaring `a^2 (mod 2^521 - 1)` via symmetric 45-mul schoolbook.
///
/// Accepts inputs satisfying `FeBound 8` (`limbs[0..8] <= 2^61` and `limbs[8] <= 2^60`)
/// and returns a weak-reduced element (`r[0], r[2..8] < 2^58`, `r[1] <= 2^58`, `r[8] < 2^57`).
#[inline(always)]
pub fn fe_sqr(a: &Fe) -> Fe {
    let a0 = a.limbs[0] as u128;
    let a1 = a.limbs[1] as u128;
    let a2 = a.limbs[2] as u128;
    let a3 = a.limbs[3] as u128;
    let a4 = a.limbs[4] as u128;
    let a5 = a.limbs[5] as u128;
    let a6 = a.limbs[6] as u128;
    let a7 = a.limbs[7] as u128;
    let a8 = a.limbs[8] as u128;

    let a0_2 = (a.limbs[0] << 1) as u128;
    let a1_2 = (a.limbs[1] << 1) as u128;
    let a2_2 = (a.limbs[2] << 1) as u128;
    let a3_2 = (a.limbs[3] << 1) as u128;
    let a5_2 = (a.limbs[5] << 1) as u128;
    let a6_2 = (a.limbs[6] << 1) as u128;
    let a7_2 = (a.limbs[7] << 1) as u128;
    let a8_2 = (a.limbs[8] << 1) as u128;

    let a1_4 = (a.limbs[1] << 2) as u128;
    let a2_4 = (a.limbs[2] << 2) as u128;
    let a3_4 = (a.limbs[3] << 2) as u128;
    let a4_4 = (a.limbs[4] << 2) as u128;
    let a5_4 = (a.limbs[5] << 2) as u128;
    let a6_4 = (a.limbs[6] << 2) as u128;
    let a7_4 = (a.limbs[7] << 2) as u128;

    let t8 = a0_2 * a8 + a1_2 * a7 + a2_2 * a6 + a3_2 * a5 + a4 * a4;
    let r8_init = (t8 & MASK57_128) as u64;
    let c = t8 >> 57;

    let t0 = c + a0 * a0 + a1_4 * a8 + a2_4 * a7 + a3_4 * a6 + a4_4 * a5;
    let r0 = (t0 as u64) & MASK58;
    let c = t0 >> 58;

    let t1 = c + a0_2 * a1 + a2_4 * a8 + a3_4 * a7 + a4_4 * a6 + a5_2 * a5;
    let r1 = (t1 as u64) & MASK58;
    let c = t1 >> 58;

    let t2 = c + a0_2 * a2 + a1 * a1 + a3_4 * a8 + a4_4 * a7 + a5_4 * a6;
    let r2 = (t2 as u64) & MASK58;
    let c = t2 >> 58;

    let t3 = c + a0_2 * a3 + a1_2 * a2 + a4_4 * a8 + a5_4 * a7 + a6_2 * a6;
    let r3 = (t3 as u64) & MASK58;
    let c = t3 >> 58;

    let t4 = c + a0_2 * a4 + a1_2 * a3 + a2 * a2 + a5_4 * a8 + a6_4 * a7;
    let r4 = (t4 as u64) & MASK58;
    let c = t4 >> 58;

    let t5 = c + a0_2 * a5 + a1_2 * a4 + a2_2 * a3 + a6_4 * a8 + a7_2 * a7;
    let r5 = (t5 as u64) & MASK58;
    let c = t5 >> 58;

    let t6 = c + a0_2 * a6 + a1_2 * a5 + a2_2 * a4 + a3 * a3 + a7_4 * a8;
    let r6 = (t6 as u64) & MASK58;
    let c = t6 >> 58;

    let t7 = c + a0_2 * a7 + a1_2 * a6 + a2_2 * a5 + a3_2 * a4 + a8_2 * a8;
    let r7 = (t7 as u64) & MASK58;
    let c = t7 >> 58;

    let t8_final = (r8_init as u128) + c;
    let r8 = (t8_final as u64) & MASK57;
    let c8_2 = (t8_final >> 57) as u64;

    let s0 = r0 + c8_2;
    let out0 = s0 & MASK58;
    let out1 = r1 + (s0 >> 58);

    Fe {
        limbs: [out0, out1, r2, r3, r4, r5, r6, r7, r8],
    }
}

// ============================================================================
// Big-Endian 66-Byte Serialization
// ============================================================================

#[inline(always)]
fn read_be_u64(bytes: &[u8; 66], offset: usize) -> u64 {
    ((bytes[offset] as u64) << 56)
        | ((bytes[offset + 1] as u64) << 48)
        | ((bytes[offset + 2] as u64) << 40)
        | ((bytes[offset + 3] as u64) << 32)
        | ((bytes[offset + 4] as u64) << 24)
        | ((bytes[offset + 5] as u64) << 16)
        | ((bytes[offset + 6] as u64) << 8)
        | (bytes[offset + 7] as u64)
}

#[inline(always)]
fn write_be_u64(out: &mut [u8; 66], offset: usize, val: u64) {
    out[offset] = (val >> 56) as u8;
    out[offset + 1] = (val >> 48) as u8;
    out[offset + 2] = (val >> 40) as u8;
    out[offset + 3] = (val >> 32) as u8;
    out[offset + 4] = (val >> 24) as u8;
    out[offset + 5] = (val >> 16) as u8;
    out[offset + 6] = (val >> 8) as u8;
    out[offset + 7] = val as u8;
}

/// Deserialize a 66-byte big-endian field element.
/// Returns `(fe, valid)` where `valid == 1` iff the decoded integer is strictly `< p`;
/// otherwise returns `(FE_ZERO, 0)`. Total over all `[u8; 66]` inputs.
pub fn fe_from_bytes_be(bytes: &[u8; 66]) -> (Fe, u64) {
    let w8: u64 = ((bytes[0] as u64) << 8) | (bytes[1] as u64);
    let w7 = read_be_u64(bytes, 2);
    let w6 = read_be_u64(bytes, 10);
    let w5 = read_be_u64(bytes, 18);
    let w4 = read_be_u64(bytes, 26);
    let w3 = read_be_u64(bytes, 34);
    let w2 = read_be_u64(bytes, 42);
    let w1 = read_be_u64(bytes, 50);
    let w0 = read_be_u64(bytes, 58);

    // Top 7 bits of bytes[0] must be 0 (i.e. w8 <= 0x1ff).
    let top_ok = ct_is_zero_u64(w8 >> 9);

    let l0 = w0 & MASK58;
    let l1 = ((w0 >> 58) | (w1 << 6)) & MASK58;
    let l2 = ((w1 >> 52) | (w2 << 12)) & MASK58;
    let l3 = ((w2 >> 46) | (w3 << 18)) & MASK58;
    let l4 = ((w3 >> 40) | (w4 << 24)) & MASK58;
    let l5 = ((w4 >> 34) | (w5 << 30)) & MASK58;
    let l6 = ((w5 >> 28) | (w6 << 36)) & MASK58;
    let l7 = ((w6 >> 22) | (w7 << 42)) & MASK58;
    let l8 = ((w7 >> 16) | (w8 << 48)) & MASK57;

    // Value must not equal p = 2^521 - 1.
    let all = l0 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & (l8 | (1u64 << 57));
    let is_p = all.wrapping_add(1) >> 58;
    let valid = top_ok & (1u64 ^ is_p);

    let mask = ct_mask_u64(valid);
    let fe = Fe {
        limbs: [
            l0 & mask,
            l1 & mask,
            l2 & mask,
            l3 & mask,
            l4 & mask,
            l5 & mask,
            l6 & mask,
            l7 & mask,
            l8 & mask,
        ],
    };
    (fe, valid)
}

/// Serialize a field element satisfying `FeBound 32` to its canonical 66-byte big-endian
/// representation in `[0, p - 1]`.
pub fn fe_to_bytes_be(a: &Fe) -> [u8; 66] {
    let c = fe_canonicalize(a);
    let l = c.limbs;

    let w0 = l[0] | (l[1] << 58);
    let w1 = (l[1] >> 6) | (l[2] << 52);
    let w2 = (l[2] >> 12) | (l[3] << 46);
    let w3 = (l[3] >> 18) | (l[4] << 40);
    let w4 = (l[4] >> 24) | (l[5] << 34);
    let w5 = (l[5] >> 30) | (l[6] << 28);
    let w6 = (l[6] >> 36) | (l[7] << 22);
    let w7 = (l[7] >> 42) | (l[8] << 16);
    let w8 = l[8] >> 48;

    let mut out = [0u8; 66];
    out[0] = (w8 >> 8) as u8;
    out[1] = w8 as u8;
    write_be_u64(&mut out, 2, w7);
    write_be_u64(&mut out, 10, w6);
    write_be_u64(&mut out, 18, w5);
    write_be_u64(&mut out, 26, w4);
    write_be_u64(&mut out, 34, w3);
    write_be_u64(&mut out, 42, w2);
    write_be_u64(&mut out, 50, w1);
    write_be_u64(&mut out, 58, w0);
    out
}
