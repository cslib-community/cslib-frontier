// Copyright (c) 2026 Karn Seth. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Karn Seth

//! First-party tests for the NIST P-521 SEC 1 v2.0 uncompressed point codec.
//!
//! All standard curve constants are taken directly from NIST SP 800-186 (Feb 2023)
//! §3.2.1.5 / FIPS 186-5; boundary points are derived directly from those parameters.

use p521_sec1_codec::curve::{
    point_from_uncompressed_bytes, point_is_on_curve, point_to_uncompressed_bytes, AffinePoint,
    AFFINE_ZERO,
};
use p521_sec1_codec::field::{
    fe_add, fe_canonicalize, fe_ct_eq, fe_from_bytes_be, fe_mul, fe_sqr, fe_sub, fe_to_bytes_be,
    Fe, FE_B, FE_ZERO, MASK57, MASK58,
};

const FE_ONE: Fe = Fe {
    limbs: [1, 0, 0, 0, 0, 0, 0, 0, 0],
};

// NIST SP 800-186 §3.2.1.5 generator G = (Gx, Gy) and -G = (Gx, p - Gy).
const GX_HEX: &str = "00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66";
const GY_HEX: &str = "011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650";
const NEG_GY_HEX: &str = "00e7c6d6958765c43ffba375a04bd382e426670abbb6a864bb97e85042e8d8c199d368118d66a10bd9bf3aaf46fec052f89ecac38f795d8d3dbf77416b89602e99af";

// Boundary points (0, y0) and (0, p - y0) where y0 = sqrt(b) mod p (p = 3 mod 4).
const ZERO_HEX: &str = "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000";
const Y0_HEX: &str = "012df13601594a883ef2d935e44bb90bf4d6619b74e52af7552f97769011c0719eb439cfab2a88d40fe59a2bed1f43557169a2d0a2ccd280c607b92bbf51ffe0b078";
const NEG_Y0_HEX: &str = "00d20ec9fea6b577c10d26ca1bb446f40b299e648b1ad508aad068896fee3f8e614bc63054d5772bf01a65d412e0bcaa8e965d2f5d332d7f39f846d440ae001f4f87";

// Boundary points (p - 1, ym1) and (p - 1, p - ym1).
const P_MINUS_1_HEX: &str = "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe";
const YM1_HEX: &str = "00d9254fdf800496acb33790b103c5ee9fac12832fe546c632225b0f7fce3da4574b1a879b623d722fa8fc34d5fc2a8731aad691a9a8bb8b554c95a051d6aa505acf";
const NEG_YM1_HEX: &str = "0126dab0207ffb69534cc86f4efc3a116053ed7cd01ab939cddda4f08031c25ba8b4e578649dc28dd05703cb2a03d578ce55296e56574474aab36a5fae2955afa530";

fn decode_hex_66(hex: &str) -> [u8; 66] {
    assert_eq!(hex.len(), 132);
    let mut out = [0u8; 66];
    let bytes = hex.as_bytes();
    for i in 0..66 {
        let hi = (bytes[2 * i] as char).to_digit(16).unwrap() as u8;
        let lo = (bytes[2 * i + 1] as char).to_digit(16).unwrap() as u8;
        out[i] = (hi << 4) | lo;
    }
    out
}

fn fe_from_hex(hex: &str) -> Fe {
    let b = decode_hex_66(hex);
    let (fe, ok) = fe_from_bytes_be(&b);
    assert_eq!(ok, 1, "invalid fe hex: {}", hex);
    fe
}

fn encode_raw(tag: u8, xb: &[u8; 66], yb: &[u8; 66]) -> [u8; 133] {
    let mut out = [0u8; 133];
    out[0] = tag;
    out[1..67].copy_from_slice(xb);
    out[67..133].copy_from_slice(yb);
    out
}

fn assert_point_zero(pt: &AffinePoint) {
    assert_eq!(pt.x.limbs, AFFINE_ZERO.x.limbs);
    assert_eq!(pt.y.limbs, AFFINE_ZERO.y.limbs);
}

fn assert_rejected(enc: &[u8; 133]) {
    let (pt, valid) = point_from_uncompressed_bytes(enc);
    assert_eq!(valid, 0);
    assert_point_zero(&pt);
}

/// Deterministic xorshift64* PRNG for reproducible tests.
struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn next_fe(&mut self) -> Fe {
        let mut limbs = [0u64; 9];
        for i in 0..8 {
            limbs[i] = self.next_u64() & MASK58;
        }
        limbs[8] = self.next_u64() & MASK57;
        fe_canonicalize(&Fe { limbs })
    }
}

#[test]
fn test_field_edge_cases_and_identities() {
    let p_rep = Fe {
        limbs: [
            MASK58, MASK58, MASK58, MASK58, MASK58, MASK58, MASK58, MASK58, MASK57,
        ],
    };
    let p_minus_1 = Fe {
        limbs: [
            MASK58 - 1,
            MASK58,
            MASK58,
            MASK58,
            MASK58,
            MASK58,
            MASK58,
            MASK58,
            MASK57,
        ],
    };
    let two_p = Fe {
        limbs: [
            2 * MASK58,
            2 * MASK58,
            2 * MASK58,
            2 * MASK58,
            2 * MASK58,
            2 * MASK58,
            2 * MASK58,
            2 * MASK58,
            2 * MASK57,
        ],
    };

    // Canonicalization of 0, p, 2*p, p - 1.
    assert_eq!(fe_ct_eq(&FE_ZERO, &FE_ZERO), 1);
    assert_eq!(fe_ct_eq(&p_rep, &FE_ZERO), 1);
    assert_eq!(fe_ct_eq(&two_p, &FE_ZERO), 1);
    assert_eq!(fe_canonicalize(&p_rep).limbs, FE_ZERO.limbs);
    assert_eq!(fe_canonicalize(&two_p).limbs, FE_ZERO.limbs);
    assert_eq!(fe_ct_eq(&p_minus_1, &FE_ZERO), 0);
    assert_eq!(fe_to_bytes_be(&p_rep), [0u8; 66]);
    assert_eq!(fe_to_bytes_be(&two_p), [0u8; 66]);

    // (p - 1) + 1 == 0, (p - 1)^2 == 1, 0 - 1 == p - 1.
    assert_eq!(fe_ct_eq(&fe_add(&p_minus_1, &FE_ONE), &FE_ZERO), 1);
    assert_eq!(fe_ct_eq(&fe_sqr(&p_minus_1), &FE_ONE), 1);
    assert_eq!(fe_ct_eq(&fe_sub(&FE_ZERO, &FE_ONE), &p_minus_1), 1);

    // Serialization rejects p and > p, zeroizing output.
    let mut bytes_p = [0xffu8; 66];
    bytes_p[0] = 0x01;
    let (dec_p, ok_p) = fe_from_bytes_be(&bytes_p);
    assert_eq!(ok_p, 0);
    assert_eq!(dec_p.limbs, FE_ZERO.limbs);

    let mut bytes_gt = [0u8; 66];
    bytes_gt[0] = 0x02;
    let (dec_gt, ok_gt) = fe_from_bytes_be(&bytes_gt);
    assert_eq!(ok_gt, 0);
    assert_eq!(dec_gt.limbs, FE_ZERO.limbs);

    // Roundtrip serialization for 0, 1, p - 1, B, Gx, Gy.
    let gx = fe_from_hex(GX_HEX);
    let gy = fe_from_hex(GY_HEX);
    for fe in [FE_ZERO, FE_ONE, p_minus_1, FE_B, gx, gy] {
        let enc = fe_to_bytes_be(&fe);
        let (dec, ok) = fe_from_bytes_be(&enc);
        assert_eq!(ok, 1);
        assert_eq!(fe_ct_eq(&fe, &dec), 1);
        assert_eq!(dec.limbs, fe_canonicalize(&fe).limbs);
    }

    // 200-iteration deterministic xorshift64* algebraic checks.
    let mut rng = Rng(0x1234_5678_9abc_def0);
    for _ in 0..200 {
        let a = rng.next_fe();
        let b = rng.next_fe();
        let c = rng.next_fe();
        assert_eq!(fe_ct_eq(&fe_add(&a, &b), &fe_add(&b, &a)), 1);
        assert_eq!(fe_ct_eq(&fe_mul(&a, &b), &fe_mul(&b, &a)), 1);
        assert_eq!(
            fe_ct_eq(&fe_mul(&fe_mul(&a, &b), &c), &fe_mul(&a, &fe_mul(&b, &c))),
            1
        );
        assert_eq!(
            fe_ct_eq(
                &fe_mul(&a, &fe_add(&b, &c)),
                &fe_add(&fe_mul(&a, &b), &fe_mul(&a, &c))
            ),
            1
        );
        assert_eq!(fe_ct_eq(&fe_sqr(&a), &fe_mul(&a, &a)), 1);
    }
}

#[test]
fn test_valid_standard_and_boundary_point_roundtrips() {
    let valid_cases = [
        ("G", GX_HEX, GY_HEX),
        ("-G", GX_HEX, NEG_GY_HEX),
        ("(0, y0)", ZERO_HEX, Y0_HEX),
        ("(0, p - y0)", ZERO_HEX, NEG_Y0_HEX),
        ("(p - 1, ym1)", P_MINUS_1_HEX, YM1_HEX),
        ("(p - 1, p - ym1)", P_MINUS_1_HEX, NEG_YM1_HEX),
    ];

    for (label, x_hex, y_hex) in valid_cases {
        let xb = decode_hex_66(x_hex);
        let yb = decode_hex_66(y_hex);
        let enc = encode_raw(0x04, &xb, &yb);
        let (pt, valid) = point_from_uncompressed_bytes(&enc);
        assert_eq!(valid, 1, "expected valid for {}", label);
        assert_eq!(point_is_on_curve(&pt), 1, "expected on-curve for {}", label);
        assert_eq!(fe_to_bytes_be(&pt.x), xb, "x mismatch for {}", label);
        assert_eq!(fe_to_bytes_be(&pt.y), yb, "y mismatch for {}", label);
        assert_eq!(
            point_to_uncompressed_bytes(&pt),
            enc,
            "roundtrip mismatch for {}",
            label
        );
    }
}

#[test]
fn test_reject_all_non_0x04_prefix_tags() {
    let gx = decode_hex_66(GX_HEX);
    let gy = decode_hex_66(GY_HEX);

    // Also verify all-zero 133 bytes.
    assert_rejected(&[0u8; 133]);

    // Exhaustive check of all 255 prefix bytes != 0x04 with valid Gx || Gy payload.
    for tag in 0u8..=0xffu8 {
        if tag == 0x04 {
            continue;
        }
        let enc = encode_raw(tag, &gx, &gy);
        let (pt, valid) = point_from_uncompressed_bytes(&enc);
        assert_eq!(valid, 0, "tag 0x{:02x} must be rejected", tag);
        assert_point_zero(&pt);
    }
}

#[test]
fn test_reject_non_canonical_coordinates() {
    let gx = decode_hex_66(GX_HEX);
    let gy = decode_hex_66(GY_HEX);
    let y0 = decode_hex_66(Y0_HEX);

    let mut p_bytes = [0xffu8; 66];
    p_bytes[0] = 0x01;

    let mut p_plus_1 = [0u8; 66];
    p_plus_1[0] = 0x02;

    let all_ff = [0xffu8; 66];

    // x = p with y = Gy.
    assert_rejected(&encode_raw(0x04, &p_bytes, &gy));
    // Adversarial: x = p (congruent to 0 mod p) with y = sqrt(b), where (0, y0) IS on curve.
    assert_rejected(&encode_raw(0x04, &p_bytes, &y0));
    // y = p with x = Gx.
    assert_rejected(&encode_raw(0x04, &gx, &p_bytes));
    // x = p + 1, y = p + 1, and [0xff; 66].
    assert_rejected(&encode_raw(0x04, &p_plus_1, &gy));
    assert_rejected(&encode_raw(0x04, &gx, &p_plus_1));
    assert_rejected(&encode_raw(0x04, &all_ff, &gy));
    assert_rejected(&encode_raw(0x04, &gx, &all_ff));
    assert_rejected(&encode_raw(0x04, &all_ff, &all_ff));

    // All 7 single-bit top-byte masks on BOTH x and y.
    for mask in [0x02u8, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80] {
        let mut bad_x = gx;
        bad_x[0] |= mask;
        assert_rejected(&encode_raw(0x04, &bad_x, &gy));

        let mut bad_y = gy;
        bad_y[0] |= mask;
        assert_rejected(&encode_raw(0x04, &gx, &bad_y));
    }
}

#[test]
fn test_reject_off_curve_points() {
    let gx = decode_hex_66(GX_HEX);
    let gy = decode_hex_66(GY_HEX);
    let zero = [0u8; 66];
    let pm1 = decode_hex_66(P_MINUS_1_HEX);

    assert_eq!(point_is_on_curve(&AFFINE_ZERO), 0);
    assert_rejected(&encode_raw(0x04, &zero, &zero));
    assert_rejected(&encode_raw(0x04, &gx, &zero));
    assert_rejected(&encode_raw(0x04, &zero, &gy));

    let mut gy_flip = gy;
    gy_flip[65] ^= 1;
    assert_rejected(&encode_raw(0x04, &gx, &gy_flip));

    let mut gx_flip = gx;
    gx_flip[65] ^= 1;
    assert_rejected(&encode_raw(0x04, &gx_flip, &gy));

    assert_rejected(&encode_raw(0x04, &pm1, &pm1));

    // x = 3 has no square root for x^3 - 3x + b mod p.
    let mut three = [0u8; 66];
    three[65] = 3;
    assert_rejected(&encode_raw(0x04, &three, &gy));
}

#[test]
fn test_weak_reduced_encoder_canonicalization_and_affine_zero_contract() {
    let y0_be = decode_hex_66(Y0_HEX);
    let y0 = fe_from_hex(Y0_HEX);

    // (a) Weak-reduced x = p_rep with y = y0 encodes to canonical 0x04 || [0; 66] || y0_be.
    let p_rep = Fe {
        limbs: [
            MASK58, MASK58, MASK58, MASK58, MASK58, MASK58, MASK58, MASK58, MASK57,
        ],
    };
    let pt_weak = AffinePoint { x: p_rep, y: y0 };
    assert_eq!(point_is_on_curve(&pt_weak), 1);
    let expected = encode_raw(0x04, &[0u8; 66], &y0_be);
    assert_eq!(point_to_uncompressed_bytes(&pt_weak), expected);

    // (b) Separate FeWeak carry case: limbs[1] = 2^58 on all-max represents p + 2^58 ≡ 2^58 (mod p).
    let p_plus_2_58 = Fe {
        limbs: [
            MASK58,
            1u64 << 58,
            MASK58,
            MASK58,
            MASK58,
            MASK58,
            MASK58,
            MASK58,
            MASK57,
        ],
    };
    let mut expected_2_58 = [0u8; 66];
    // 2^58 = 0x04 << 56 = byte index 66 - 8 = 58.
    expected_2_58[58] = 0x04;
    assert_eq!(fe_to_bytes_be(&p_plus_2_58), expected_2_58);
    assert_eq!(
        fe_canonicalize(&p_plus_2_58).limbs,
        [0, 1, 0, 0, 0, 0, 0, 0, 0]
    );

    // (c) Documented unchecked encoder contract: AFFINE_ZERO emits 0x04 || [0; 132],
    //     which point_from_uncompressed_bytes rejects with (AFFINE_ZERO, 0).
    let mut expected_zero_enc = [0u8; 133];
    expected_zero_enc[0] = 0x04;
    let zero_enc = point_to_uncompressed_bytes(&AFFINE_ZERO);
    assert_eq!(zero_enc, expected_zero_enc);
    assert_rejected(&zero_enc);
}
