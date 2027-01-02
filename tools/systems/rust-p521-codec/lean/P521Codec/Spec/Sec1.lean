/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

public import Init
public import P521Codec.Spec.Params
public import P521Codec.Spec.Field
public import P521Codec.Spec.Curve

@[expose] public section

/-!
# SEC 1 v2.0 Uncompressed Finite-Point Encoding and Decoding

Pure-`Init` specification of the uncompressed finite-point profile
(`0x04 || x_be || y_be`) from SEC 1 v2.0 §§2.3.3–2.3.4 (as instantiated for
NIST P-521, NIST SP 800-186 §3.2.1.5 / FIPS 186-5).

This specification intentionally excludes the 1-byte point-at-infinity encoding
`[0x00]` and compressed encodings `0x02`/`0x03 || x`, returning `none` for
`.infinity`, off-curve points, wrong lengths, and non-`0x04` prefixes.
-/

namespace NistP521

set_option exponentiation.threshold 1024

/-- Canonical octet length of a field element in `[0, p - 1]` (SEC 1 v2.0 §2.3.5,
    `⌈log2(p) / 8⌉`; `0` for `p ≤ 1` and `⌈(⌊log2(p - 1)⌋ + 1) / 8⌉` for `p ≥ 2`). -/
def coordByteLen (p : Nat) : Nat :=
  if p ≤ 1 then 0 else (Nat.log2 (p - 1) + 8) / 8

private theorem log2_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log2 n = k := by
  have hne : n ≠ 0 := by have := Nat.two_pow_pos k; omega
  have h1 : k ≤ Nat.log2 n := (Nat.le_log2 hne).mpr hlo
  have h2 : Nat.log2 n < k + 1 := (Nat.log2_lt hne).mpr hhi
  omega

theorem p521_pred_log2 : Nat.log2 (p521 - 1) = 520 :=
  log2_eq_of_bounds (by decide) (by decide)

theorem p521_coordByteLen : coordByteLen p521 = 66 := by
  unfold coordByteLen
  have hgt : ¬ (p521 ≤ 1) := by decide
  simp only [hgt, ite_false, p521_pred_log2]

theorem p521_uncompressed_len : 1 + 2 * coordByteLen p521 = 133 := by
  rw [p521_coordByteLen]

/-- Unconditional upper bound `p ≤ 256 ^ coordByteLen p` for every `p : Nat`. -/
theorem le_pow256_coordByteLen (p : Nat) : p ≤ 256 ^ coordByteLen p := by
  unfold coordByteLen
  by_cases hp1 : p ≤ 1
  · simp [hp1]
  · simp only [hp1, ite_false]
    have hne : p - 1 ≠ 0 := by omega
    have hlt : p - 1 < 2 ^ (Nat.log2 (p - 1) + 1) :=
      (Nat.log2_lt hne).mp (Nat.lt_succ_self (Nat.log2 (p - 1)))
    have hexp : Nat.log2 (p - 1) + 1 ≤ 8 * ((Nat.log2 (p - 1) + 8) / 8) := by omega
    have hpow_le : 2 ^ (Nat.log2 (p - 1) + 1) ≤ 2 ^ (8 * ((Nat.log2 (p - 1) + 8) / 8)) :=
      Nat.pow_le_pow_right (by decide) hexp
    have h256 : 2 ^ (8 * ((Nat.log2 (p - 1) + 8) / 8)) = 256 ^ ((Nat.log2 (p - 1) + 8) / 8) := by
      rw [Nat.pow_mul]
    rw [h256] at hpow_le
    omega

theorem p521_le_pow256_coordByteLen : p521 ≤ 256 ^ coordByteLen p521 :=
  le_pow256_coordByteLen p521

/-- SEC 1 v2.0 §2.3.3 uncompressed point encoding (`0x04 || x_be || y_be`) for finite
    `OnCurve` points. Returns `none` for `.infinity` or off-curve/out-of-range coordinates. -/
def encodeUncompressedPoint (E : CurveParams) (P : AffinePoint) : Option (List UInt8) :=
  match P with
  | .infinity => none
  | .affine x y =>
    if OnCurve E (.affine x y) then
      let flen := coordByteLen E.p
      some ((0x04 : UInt8) :: (natToBytesBE flen x ++ natToBytesBE flen y))
    else
      none

/-- SEC 1 v2.0 §2.3.4 uncompressed point decoding (`0x04 || x_be || y_be`), validating
    exact length, prefix tag `0x04`, canonical coordinate bounds `< E.p`, and `OnCurve`. -/
def decodeUncompressedPoint (E : CurveParams) (bs : List UInt8) : Option AffinePoint :=
  let flen := coordByteLen E.p
  match bs with
  | tag :: rest =>
    if tag = (0x04 : UInt8) ∧ rest.length = 2 * flen then
      let x := bytesToNatBE (rest.take flen)
      let y := bytesToNatBE (rest.drop flen)
      if OnCurve E (.affine x y) then
        some (.affine x y)
      else
        none
    else
      none
  | [] => none

theorem encodeUncompressedPoint_length {E : CurveParams} {P : AffinePoint} {bs : List UInt8}
    (h : encodeUncompressedPoint E P = some bs) :
    bs.length = 1 + 2 * coordByteLen E.p := by
  cases P with
  | infinity => simp [encodeUncompressedPoint] at h
  | affine x y =>
    dsimp only [encodeUncompressedPoint] at h
    split at h
    · cases h
      simp [natToBytesBE_length]
      omega
    · cases h

theorem decodeUncompressedPoint_onCurve {E : CurveParams} {bs : List UInt8} {P : AffinePoint}
    (h : decodeUncompressedPoint E bs = some P) :
    OnCurve E P ∧ P ≠ .infinity := by
  unfold decodeUncompressedPoint at h
  cases bs with
  | nil => cases h
  | cons tag rest =>
    dsimp only at h
    split at h
    · split at h
      · rename_i hon
        cases h
        exact ⟨hon, by intro hc; cases hc⟩
      · cases h
    · cases h

theorem decode_encode_uncompressed {E : CurveParams} {x y : Nat}
    (hOn : OnCurve E (.affine x y)) :
    ∃ bs, encodeUncompressedPoint E (.affine x y) = some bs ∧
      decodeUncompressedPoint E bs = some (.affine x y) := by
  have hpBound : E.p ≤ 256 ^ coordByteLen E.p := le_pow256_coordByteLen E.p
  rcases hOn with ⟨hx, hy, heq⟩
  have hOn' : OnCurve E (.affine x y) := ⟨hx, hy, heq⟩
  let bx := natToBytesBE (coordByteLen E.p) x
  let by_ := natToBytesBE (coordByteLen E.p) y
  have hbxLen : bx.length = coordByteLen E.p := natToBytesBE_length (coordByteLen E.p) x
  have hbyLen : by_.length = coordByteLen E.p := natToBytesBE_length (coordByteLen E.p) y
  refine ⟨(0x04 : UInt8) :: (bx ++ by_), ?_, ?_⟩
  · unfold encodeUncompressedPoint
    simp [hOn', bx, by_]
  · unfold decodeUncompressedPoint
    dsimp only
    have hrestLen : (bx ++ by_).length = 2 * coordByteLen E.p := by
      simp [hbxLen, hbyLen]; omega
    have htake : (bx ++ by_).take (coordByteLen E.p) = bx := by
      rw [← hbxLen]; exact List.take_left
    have hdrop : (bx ++ by_).drop (coordByteLen E.p) = by_ := by
      rw [← hbxLen]; exact List.drop_left
    have hdecX : bytesToNatBE bx = x := by
      dsimp only [bx]
      rw [bytesToNatBE_natToBytesBE, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hx hpBound)]
    have hdecY : bytesToNatBE by_ = y := by
      dsimp only [by_]
      rw [bytesToNatBE_natToBytesBE, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hy hpBound)]
    simp [hrestLen, htake, hdrop, hdecX, hdecY, hOn']

theorem encode_decode_uncompressed {E : CurveParams} {bs : List UInt8} {P : AffinePoint}
    (h : decodeUncompressedPoint E bs = some P) :
    encodeUncompressedPoint E P = some bs := by
  unfold decodeUncompressedPoint at h
  cases bs with
  | nil => cases h
  | cons tag rest =>
    dsimp only at h
    split at h
    · rename_i hhdr
      rcases hhdr with ⟨htag, hlen⟩
      split at h
      · rename_i hOn
        cases h
        unfold encodeUncompressedPoint
        simp only [hOn, ite_true]
        have htakeLen : (rest.take (coordByteLen E.p)).length = coordByteLen E.p := by
          rw [List.length_take]; omega
        have hdropLen : (rest.drop (coordByteLen E.p)).length = coordByteLen E.p := by
          rw [List.length_drop]; omega
        have hbx : natToBytesBE (coordByteLen E.p) (bytesToNatBE (rest.take (coordByteLen E.p))) =
            rest.take (coordByteLen E.p) := by
          conv => lhs; arg 1; rw [← htakeLen]
          exact natToBytesBE_bytesToNatBE _
        have hby : natToBytesBE (coordByteLen E.p) (bytesToNatBE (rest.drop (coordByteLen E.p))) =
            rest.drop (coordByteLen E.p) := by
          conv => lhs; arg 1; rw [← hdropLen]
          exact natToBytesBE_bytesToNatBE _
        rw [hbx, hby, List.take_append_drop, htag]
      · cases h
    · cases h

end NistP521
