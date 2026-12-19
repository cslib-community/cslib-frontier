/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The ristretto255 prime-order quotient group

This module formalizes the RFC 9496 [deValenceGriggTankersleyValsorda2023] Sections 4.1–4.2 and
4.3.3 foundations for `ristretto255`: the constant `invSqrtAMinusD`, the ratio square-root
algorithm `sqrtRatioM1Nat` (`SQRT_RATIO_M1`), the 4-torsion subgroup `fourTorsion`, the even
subgroup `evenSubgroup = [2] Ed25519Point` (`P ∈ evenSubgroup ↔ IsSquare (1 - P.y ^ 2)`), the
equivalence relation `RistrettoRel`, and the prime-order quotient group
`RistrettoPoint := evenSubgroup ⧸ fourTorsionInEven` of exact cardinality `ell25519`.

## Main definitions

* `Cslib.Crypto.Ristretto255.invSqrtAMinusD`, `Cslib.Crypto.Ristretto255.sqrtRatioM1Nat`:
  RFC 9496 Sections 4.1–4.2 constant and ratio square-root algorithm.
* `Cslib.Crypto.Ristretto255.fourTorsion`, `Cslib.Crypto.Ristretto255.evenSubgroup`,
  `Cslib.Crypto.Ristretto255.RistrettoRel`, `Cslib.Crypto.Ristretto255.RistrettoPoint`,
  `Cslib.Crypto.Ristretto255.generator`: 4-torsion subgroup, even subgroup, equivalence relation,
  prime-order quotient group, and canonical generator.

## Main results

* `Cslib.Crypto.Ristretto255.sqrtRatioM1Nat_spec_nonzero`: full specification of `SQRT_RATIO_M1`.
* `Cslib.Crypto.Ristretto255.ristrettoRel_iff_sub_mem_fourTorsion`: equivalence of `RistrettoRel`
  with cosets of `fourTorsion`.
* `Cslib.Crypto.Ristretto255.mem_evenSubgroup_iff_isSquare`: algebraic characterization of
  `evenSubgroup`.
* `Cslib.Crypto.Ristretto255.natCard_ristrettoPoint`: exact prime cardinality `ell25519`.

## References

* [H. de Valence, J. Grigg, M. Hamburg, I. Lovecruft, G. Tankersley and F. Valsorda,
  *The ristretto255 and decaf448 Groups*, RFC 9496,
  December 2023][deValenceGriggTankersleyValsorda2023], Sections 4.1–4.3.
-/

public section

namespace Cslib.Crypto.Ristretto255

open Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519 WeierstrassCurve

/-! ### RFC 9496 Section 4.1 constants and sign helpers -/

/-- RFC 9496 Section 4.1 constant `INVSQRT_A_MINUS_D = sqrt(1 / (-1 - d25519)) mod p25519`. -/
@[expose] def invSqrtAMinusDNat : ℕ :=
  54469307008909316920995813868745141605393597292927456921205312896311721017578

/-- `INVSQRT_A_MINUS_D` in `Fp25519`. -/
@[expose] def invSqrtAMinusD : Fp25519 := (invSqrtAMinusDNat : Fp25519)

/-- `invSqrtAMinusDNat < p25519`. -/
theorem invSqrtAMinusDNat_lt : invSqrtAMinusDNat < p25519 := by decide

/-- `invSqrtAMinusD ^ 2 * (-1 - d25519) = 1` in `Fp25519`. -/
theorem invSqrtAMinusD_sq : invSqrtAMinusD ^ 2 * (-1 - d25519) = 1 := by
  have hcast : ((invSqrtAMinusDNat ^ 2 * (1 + d25519Nat) + 1 : ℕ) : Fp25519) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  push_cast at hcast
  rw [invSqrtAMinusD, d25519]
  linear_combination -hcast

/-- `invSqrtAMinusD ≠ 0`. -/
theorem invSqrtAMinusD_ne_zero : invSqrtAMinusD ≠ 0 := fun h => by
  have h1 := invSqrtAMinusD_sq
  rw [h, zero_pow two_ne_zero, zero_mul] at h1
  exact zero_ne_one h1

/-- `-1 - d25519 ≠ 0` in `Fp25519`. -/
theorem neg_one_sub_d25519_ne_zero : (-1 : Fp25519) - d25519 ≠ 0 := fun h => by
  have h1 := invSqrtAMinusD_sq
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- RFC 9496 Section 2.1 sign predicate `IS_NEGATIVE`: `true` iff the canonical representative in
`[0, p25519)` is odd. -/
@[expose] def isNeg (a : Fp25519) : Bool := a.val % 2 == 1

/-- `0` is non-negative (`isNeg 0 = false`). -/
@[simp, scoped grind =] theorem isNeg_zero : isNeg 0 = false := by simp [isNeg]

/-- Negation flips `isNeg` for every nonzero field element. -/
theorem isNeg_neg {a : Fp25519} (ha : a ≠ 0) : isNeg (-a) = !isNeg a := by
  have hval : (-a).val = p25519 - a.val := by
    rw [ZMod.neg_val]
    simp [ha]
  have hlt : a.val < p25519 := a.val_lt
  have hodd : p25519 % 2 = 1 := p25519_odd
  simp only [isNeg, hval]
  have hpar : (p25519 - a.val) % 2 = 1 - a.val % 2 := by omega
  rw [hpar]
  have hmod2 : a.val % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases a.val % 2 <;> decide

/-- Two non-negative field elements with equal squares are equal. -/
theorem eq_of_sq_eq_of_isNeg_false {a b : Fp25519} (hsq : a ^ 2 = b ^ 2)
    (ha : isNeg a = false) (hb : isNeg b = false) : a = b := by
  have hfac : (a - b) * (a + b) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · linear_combination h
  · have hneg : a = -b := by linear_combination h
    by_cases hb0 : b = 0
    · rw [hneg, hb0, neg_zero]
    · rw [hneg, isNeg_neg hb0, hb] at ha
      exact absurd ha (by decide)

/-- Non-negative field representative `CT_ABS(a)` modulo `p25519`. -/
@[expose] def fpAbsNat (a : ℕ) : ℕ :=
  let r := a % p25519
  if r % 2 = 1 then fpSub 0 r else r

/-- `fpAbsNat a < p25519`. -/
theorem fpAbsNat_lt (a : ℕ) : fpAbsNat a < p25519 := by
  dsimp only [fpAbsNat]
  split_ifs
  · exact fpSub_lt 0 _
  · exact Nat.mod_lt a p25519_prime.pos

/-- `fpAbsNat a` is always even (`% 2 = 0`). -/
@[simp, scoped grind =] theorem fpAbsNat_mod_two (a : ℕ) : fpAbsNat a % 2 = 0 := by
  dsimp only [fpAbsNat]
  split_ifs with h
  · have hlt : a % p25519 < p25519 := Nat.mod_lt a p25519_prime.pos
    have hne : a % p25519 ≠ 0 := by omega
    have hsub : fpSub 0 (a % p25519) = p25519 - a % p25519 := by
      unfold fpSub
      rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    have hodd : p25519 % 2 = 1 := p25519_odd
    omega
  · omega

/-- Casting `fpAbsNat a` to `Fp25519` gives a non-negative element (`isNeg = false`). -/
@[simp, scoped grind =] theorem isNeg_natCast_fpAbsNat (a : ℕ) :
    isNeg (fpAbsNat a : Fp25519) = false := by
  simp only [isNeg, ZMod.val_natCast, Nat.mod_eq_of_lt (fpAbsNat_lt a), fpAbsNat_mod_two]
  decide

/-- `(fpAbsNat a : Fp25519) ^ 2 = (a : Fp25519) ^ 2`. -/
@[simp, scoped grind =] theorem natCast_fpAbsNat_sq (a : ℕ) :
    (fpAbsNat a : Fp25519) ^ 2 = (a : Fp25519) ^ 2 := by
  dsimp only [fpAbsNat]
  split_ifs <;> simp [ZMod.natCast_mod]

/-! ### RFC 9496 Section 4.2 `SQRT_RATIO_M1` -/

/-- RFC 9496 Section 4.2 `SQRT_RATIO_M1(u, v)` on natural representatives modulo `p25519`. -/
@[expose] def sqrtRatioM1Nat (u v : ℕ) : Bool × ℕ :=
  let uMod := u % p25519
  let vMod := v % p25519
  let v3 := fpMul (fpSq vMod) vMod
  let v7 := fpMul (fpMul v3 v3) vMod
  let r := fpMul (fpMul uMod v3) (fpPow (fpMul uMod v7) decodeExp)
  let check := fpMul vMod (fpSq r)
  let correctSign := check == uMod
  let flippedSign := check == fpSub 0 uMod
  let flippedSignI := check == fpMul (fpSub 0 uMod) sqrtMinusOneNat
  let rPrime := fpMul sqrtMinusOneNat r
  let rSel := if flippedSign || flippedSignI then rPrime else r
  let rAbs := fpAbsNat rSel
  let wasSq := correctSign || flippedSign
  (wasSq, rAbs)

/-- The returned root of `sqrtRatioM1Nat` is strictly below `p25519`. -/
theorem sqrtRatioM1Nat_snd_lt (u v : ℕ) : (sqrtRatioM1Nat u v).2 < p25519 := fpAbsNat_lt _

/-- The returned root of `sqrtRatioM1Nat` is even (non-negative). -/
@[simp, scoped grind =] theorem sqrtRatioM1Nat_snd_mod_two (u v : ℕ) :
    (sqrtRatioM1Nat u v).2 % 2 = 0 := fpAbsNat_mod_two _

/-- `sqrtRatioM1Nat` on `u ≡ 0 (mod p25519)` returns `(true, 0)`. -/
theorem sqrtRatioM1Nat_zero_left {u : ℕ} (v : ℕ) (hu : (u : Fp25519) = 0) :
    sqrtRatioM1Nat u v = (true, 0) := by
  have hu0 : u % p25519 = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff u p25519).mp hu)
  simp [sqrtRatioM1Nat, hu0, fpMul, fpSq, fpSub, fpAbsNat]

/-- `sqrtRatioM1Nat` on `u ≢ 0` and `v ≡ 0 (mod p25519)` returns `(false, 0)`. -/
theorem sqrtRatioM1Nat_zero_right {u v : ℕ} (hu : (u : Fp25519) ≠ 0) (hv : (v : Fp25519) = 0) :
    sqrtRatioM1Nat u v = (false, 0) := by
  have hv0 : v % p25519 = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff v p25519).mp hv)
  have hu_ne : u % p25519 ≠ 0 := fun h =>
    hu ((ZMod.natCast_eq_zero_iff u p25519).mpr (Nat.dvd_of_mod_eq_zero h))
  have hnu_ne : fpSub 0 (u % p25519) ≠ 0 := fun h => hu (by
    have hcast : ((fpSub 0 (u % p25519) : ℕ) : Fp25519) = 0 := by rw [h, Nat.cast_zero]
    simpa only [natCast_fpSub, Nat.cast_zero, zero_sub, ZMod.natCast_mod, neg_eq_zero] using hcast)
  simp [sqrtRatioM1Nat, hv0, fpMul, fpSq, fpAbsNat, hu_ne.symm, hnu_ne.symm]

/-- Complete specification of `sqrtRatioM1Nat` for nonzero `u` and `v` in `Fp25519`:
`was_square = true ↔ IsSquare (u / v)`, when `was_square = true` then `v * r² = u`, and when
`was_square = false` then `v * r² = sqrtMinusOne * u`. -/
theorem sqrtRatioM1Nat_spec_nonzero {u v : ℕ} (hu : (u : Fp25519) ≠ 0) (hv : (v : Fp25519) ≠ 0) :
    ((sqrtRatioM1Nat u v).1 = true ↔ IsSquare ((u : Fp25519) / (v : Fp25519))) ∧
    ((sqrtRatioM1Nat u v).1 = true →
      (v : Fp25519) * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 = (u : Fp25519)) ∧
    ((sqrtRatioM1Nat u v).1 = false →
      (v : Fp25519) * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 =
        sqrtMinusOne * (u : Fp25519)) := by
  set uMod := u % p25519
  set vMod := v % p25519
  set v3 := fpMul (fpSq vMod) vMod
  set v7 := fpMul (fpMul v3 v3) vMod
  set r := fpMul (fpMul uMod v3) (fpPow (fpMul uMod v7) decodeExp)
  set check := fpMul vMod (fpSq r)
  have hu_eq : (uMod : Fp25519) = (u : Fp25519) := ZMod.natCast_mod u p25519
  have hv_eq : (vMod : Fp25519) = (v : Fp25519) := ZMod.natCast_mod v p25519
  have hv3_eq : (v3 : Fp25519) = (v : Fp25519) ^ 3 := by
    simp only [v3, natCast_fpMul, natCast_fpSq, hv_eq]
    ring
  have hv7_eq : (v7 : Fp25519) = (v : Fp25519) ^ 7 := by
    simp only [v7, natCast_fpMul, hv3_eq, hv_eq]
    ring
  set U : Fp25519 := (u : Fp25519)
  set V : Fp25519 := (v : Fp25519)
  set e4 := (p25519 - 1) / 4
  set c : Fp25519 := (U * V ^ 7) ^ e4
  have hcheck_cast : (check : Fp25519) = U * c := by
    have hexp : 2 * decodeExp + 1 = e4 := by decide
    simp only [check, r, natCast_fpMul, natCast_fpSq, natCast_fpPow, hu_eq, hv_eq, hv3_eq, hv7_eq]
    calc V * (U * V ^ 3 * (U * V ^ 7) ^ decodeExp) ^ 2
        = U * ((U * V ^ 7) ^ (2 * decodeExp + 1)) := by
            conv_rhs => rw [pow_succ, pow_mul]
            ring
      _ = U * c := by rw [hexp]
  have hUV7_ne : U * V ^ 7 ≠ 0 := mul_ne_zero hu (pow_ne_zero 7 hv)
  have hc4 : c ^ 4 = 1 := by
    dsimp only [c]
    rw [← pow_mul, show e4 * 4 = p25519 - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one hUV7_ne
  have hroots : c = 1 ∨ c = -1 ∨ c = sqrtMinusOne ∨ c = -sqrtMinusOne := by
    have hfac : (c - 1) * (c + 1) * (c - sqrtMinusOne) * (c + sqrtMinusOne) = 0 := by
      linear_combination hc4 - c ^ 2 * sqrtMinusOne_sq + sqrtMinusOne_sq
    rcases mul_eq_zero.mp hfac with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left
          linear_combination h1
        · right
          left
          linear_combination h2
      · right
        right
        left
        linear_combination h3
    · right
      right
      right
      linear_combination h4
  have hcheck_eq_iff : ∀ (w : ℕ), w < p25519 →
      ((check == w) = true ↔ (check : Fp25519) = (w : Fp25519)) := by
    intro w hw
    rw [beq_iff_eq, natCast_fp25519_eq_iff, Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt hw]
  have h1 : (check == uMod) = true ↔ c = 1 := by
    rw [hcheck_eq_iff uMod (Nat.mod_lt _ p25519_prime.pos), hcheck_cast, hu_eq]
    constructor
    · intro h
      exact mul_left_cancel₀ hu (by rw [h, mul_one])
    · intro h
      rw [h, mul_one]
  have h2 : (check == fpSub 0 uMod) = true ↔ c = -1 := by
    rw [hcheck_eq_iff (fpSub 0 uMod) (fpSub_lt _ _), hcheck_cast, natCast_fpSub, Nat.cast_zero,
      zero_sub, hu_eq]
    constructor
    · intro h
      exact mul_left_cancel₀ hu (by rw [h, mul_neg_one])
    · intro h
      rw [h, mul_neg_one]
  have h3 : (check == fpMul (fpSub 0 uMod) sqrtMinusOneNat) = true ↔ c = -sqrtMinusOne := by
    rw [hcheck_eq_iff _ (fpMul_lt _ _), hcheck_cast, natCast_fpMul, natCast_fpSub, Nat.cast_zero,
      zero_sub, hu_eq]
    change U * c = -U * sqrtMinusOne ↔ c = -sqrtMinusOne
    constructor
    · intro h
      exact mul_left_cancel₀ hu (by linear_combination h)
    · intro h
      rw [h]
      ring
  have h_one_ne_neg_one : (1 : Fp25519) ≠ -1 := fun h =>
    two_ne_zero_fp25519 (by linear_combination h)
  have h_i_ne_one : sqrtMinusOne ≠ 1 := fun h =>
    h_one_ne_neg_one (by have := sqrtMinusOne_sq; rw [h, one_pow] at this; exact this)
  have h_i_ne_neg_one : sqrtMinusOne ≠ -1 := fun h =>
    h_one_ne_neg_one (by have := sqrtMinusOne_sq; rw [h, neg_sq, one_pow] at this; exact this)
  have h_i_ne_ni : sqrtMinusOne ≠ -sqrtMinusOne := fun h =>
    mul_ne_zero two_ne_zero_fp25519 sqrtMinusOne_ne_zero (by linear_combination h)
  have hvr2 : V * (r : Fp25519) ^ 2 = U * c := by
    rw [← hcheck_cast]
    simp [check, hv_eq]
  have h_not_sq : c ^ 2 = -1 → ¬ IsSquare (U / V) := by
    intro hc2 ⟨w, hw⟩
    have heuler : (U * V ^ 7) ^ ((p25519 - 1) / 2) = -1 := by
      dsimp only [c] at hc2
      rwa [← pow_mul, show e4 * 2 = (p25519 - 1) / 2 by decide] at hc2
    have hmul : U = w * w * V := (div_eq_iff hv).mp hw
    exact not_isSquare_of_euler_neg_one heuler ⟨w * V ^ 4, by rw [hmul]; ring⟩
  have hbf : ∀ b : Bool, (b = true → False) → b = false := fun b hb => by
    cases b with | false => rfl | true => exact (hb rfl).elim
  rcases hroots with hc | hc | hc | hc
  · have hb1 : (check == uMod) = true := h1.mpr hc
    have hb2 : (check == fpSub 0 uMod) = false :=
      hbf _ fun h => h_one_ne_neg_one (hc.symm.trans (h2.mp h))
    have hb3 : (check == fpMul (fpSub 0 uMod) sqrtMinusOneNat) = false :=
      hbf _ fun h => h_i_ne_neg_one (by linear_combination hc.symm.trans (h3.mp h))
    have hvr : V * (fpAbsNat r : Fp25519) ^ 2 = U := by rw [natCast_fpAbsNat_sq, hvr2, hc, mul_one]
    rw [show sqrtRatioM1Nat u v = (true, fpAbsNat r) by
      simp [sqrtRatioM1Nat, uMod, vMod, v3, v7, r, check, hb1, hb2, hb3]]
    exact ⟨⟨fun _ => ⟨(fpAbsNat r : Fp25519), by rw [div_eq_iff hv]; linear_combination -hvr⟩,
      fun _ => rfl⟩, fun _ => hvr, fun h => Bool.noConfusion h⟩
  · have hb1 : (check == uMod) = false :=
      hbf _ fun h => h_one_ne_neg_one.symm (hc.symm.trans (h1.mp h))
    have hb2 : (check == fpSub 0 uMod) = true := h2.mpr hc
    have hvr : V * (fpAbsNat (fpMul sqrtMinusOneNat r) : Fp25519) ^ 2 = U := by
      rw [natCast_fpAbsNat_sq, natCast_fpMul, mul_pow]
      change V * (sqrtMinusOne ^ 2 * (r : Fp25519) ^ 2) = U
      rw [sqrtMinusOne_sq]
      linear_combination -hvr2 - U * hc
    rw [show sqrtRatioM1Nat u v = (true, fpAbsNat (fpMul sqrtMinusOneNat r)) by
      simp [sqrtRatioM1Nat, uMod, vMod, v3, v7, r, check, hb1, hb2]]
    exact ⟨⟨fun _ => ⟨(fpAbsNat (fpMul sqrtMinusOneNat r) : Fp25519), by
        rw [div_eq_iff hv]
        linear_combination -hvr⟩, fun _ => rfl⟩,
      fun _ => hvr, fun h => Bool.noConfusion h⟩
  · have hb1 : (check == uMod) = false := hbf _ fun h => h_i_ne_one (hc.symm.trans (h1.mp h))
    have hb2 : (check == fpSub 0 uMod) = false :=
      hbf _ fun h => h_i_ne_neg_one (hc.symm.trans (h2.mp h))
    have hb3 : (check == fpMul (fpSub 0 uMod) sqrtMinusOneNat) = false :=
      hbf _ fun h => h_i_ne_ni (hc.symm.trans (h3.mp h))
    have hvr : V * (fpAbsNat r : Fp25519) ^ 2 = sqrtMinusOne * U := by
      rw [natCast_fpAbsNat_sq, hvr2, hc]
      ring
    rw [show sqrtRatioM1Nat u v = (false, fpAbsNat r) by
      simp [sqrtRatioM1Nat, uMod, vMod, v3, v7, r, check, hb1, hb2, hb3]]
    exact ⟨⟨fun h => Bool.noConfusion h, fun h => (h_not_sq (by rw [hc, sqrtMinusOne_sq]) h).elim⟩,
      fun h => Bool.noConfusion h, fun _ => hvr⟩
  · have hb1 : (check == uMod) = false :=
      hbf _ fun h => h_i_ne_neg_one (by linear_combination -(hc.symm.trans (h1.mp h)))
    have hb2 : (check == fpSub 0 uMod) = false :=
      hbf _ fun h => h_i_ne_one (by linear_combination -(hc.symm.trans (h2.mp h)))
    have hb3 : (check == fpMul (fpSub 0 uMod) sqrtMinusOneNat) = true := h3.mpr hc
    have hvr : V * (fpAbsNat (fpMul sqrtMinusOneNat r) : Fp25519) ^ 2 = sqrtMinusOne * U := by
      rw [natCast_fpAbsNat_sq, natCast_fpMul, mul_pow]
      change V * (sqrtMinusOne ^ 2 * (r : Fp25519) ^ 2) = sqrtMinusOne * U
      rw [sqrtMinusOne_sq]
      linear_combination -hvr2 - U * hc
    rw [show sqrtRatioM1Nat u v = (false, fpAbsNat (fpMul sqrtMinusOneNat r)) by
      simp [sqrtRatioM1Nat, uMod, vMod, v3, v7, r, check, hb1, hb2, hb3]]
    exact ⟨⟨fun h => Bool.noConfusion h,
      fun h => (h_not_sq (by rw [hc, neg_sq, sqrtMinusOne_sq]) h).elim⟩,
      fun h => Bool.noConfusion h, fun _ => hvr⟩

/-- Whenever `(sqrtRatioM1Nat u v).1 = true`, the returned root `r` satisfies `v * r² = u`. -/
theorem sqrtRatioM1Nat_mul_sq_of_true {u v : ℕ} (h : (sqrtRatioM1Nat u v).1 = true) :
    (v : Fp25519) * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 = (u : Fp25519) := by
  by_cases hu : (u : Fp25519) = 0
  · rw [sqrtRatioM1Nat_zero_left v hu, hu]
    simp
  · by_cases hv : (v : Fp25519) = 0
    · rw [sqrtRatioM1Nat_zero_right hu hv] at h
      exact absurd h (by decide)
    · exact (sqrtRatioM1Nat_spec_nonzero hu hv).2.1 h

/-! ### 4-torsion subgroup, even subgroup `[2] E`, and quotient `RistrettoPoint` -/

/-- The 4-torsion generator `T₄ = (sqrt(-1), 0)` on `edwards25519`. -/
@[expose] def fourTorsionPoint : Ed25519Point := ⟨sqrtMinusOne, 0, by simp [Equation]⟩

/-- Adding `fourTorsionPoint` rotates `(x, y) ↦ (sqrtMinusOne * y, sqrtMinusOne * x)`. -/
theorem add_fourTorsionPoint (P : Ed25519Point) :
    P + fourTorsionPoint =
      ⟨sqrtMinusOne * P.y, sqrtMinusOne * P.x, by
        have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
        simp only [Equation, mul_pow, sqrtMinusOne_sq]
        linear_combination heq⟩ := by
  ext
  · simp [fourTorsionPoint]
  · simp [fourTorsionPoint]
    ring

/-- Adding `order2Point` negates both coordinates: `(x, y) ↦ (-x, -y)`. -/
theorem add_order2Point (P : Ed25519Point) :
    P + order2Point = ⟨-P.x, -P.y, by simpa [Equation] using P.eq⟩ := by
  ext <;> simp [order2Point]

/-- `fourTorsionPoint + fourTorsionPoint = order2Point`. -/
theorem fourTorsionPoint_add_self : fourTorsionPoint + fourTorsionPoint = order2Point := by
  ext
  · simp [fourTorsionPoint, order2Point]
  · simp [fourTorsionPoint, order2Point, ← sq]

/-- `4 • fourTorsionPoint = 0`. -/
theorem four_smul_fourTorsionPoint : 4 • fourTorsionPoint = 0 := by
  simp only [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, two_nsmul, fourTorsionPoint_add_self]
  ext <;> simp [order2Point]

/-- The additive order of `fourTorsionPoint` is `4`. -/
theorem addOrderOf_fourTorsionPoint : addOrderOf fourTorsionPoint = 4 := by
  have hdvd : addOrderOf fourTorsionPoint ∣ 4 :=
    addOrderOf_dvd_of_nsmul_eq_zero four_smul_fourTorsionPoint
  have hpos : 0 < addOrderOf fourTorsionPoint :=
    addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨4, by decide, four_smul_fourTorsionPoint⟩)
  have hle : addOrderOf fourTorsionPoint ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : addOrderOf fourTorsionPoint
  · have h0 : fourTorsionPoint = 0 := by
      have h1 := addOrderOf_nsmul_eq_zero fourTorsionPoint
      rw [h, one_nsmul] at h1
      exact h1
    exact absurd (congrArg Ed25519Point.x h0) sqrtMinusOne_ne_zero
  · have h2 : 2 • fourTorsionPoint = 0 := by
      have h1 := addOrderOf_nsmul_eq_zero fourTorsionPoint
      rwa [h] at h1
    rw [two_nsmul, fourTorsionPoint_add_self] at h2
    have hy := congrArg Ed25519Point.y h2
    simp only [order2Point, zero_y] at hy
    exact absurd (by linear_combination hy.symm : (2 : Fp25519) = 0) two_ne_zero_fp25519
  · exact absurd hdvd (by decide)
  · rfl

/-- The 4-torsion subgroup `E[4] = ⟨(sqrtMinusOne, 0)⟩` of `Ed25519Point`. -/
@[expose] def fourTorsion : AddSubgroup Ed25519Point := AddSubgroup.zmultiples fourTorsionPoint

/-- `fourTorsion` has cardinality `4`. -/
theorem natCard_fourTorsion : Nat.card fourTorsion = 4 := by
  rw [fourTorsion, Nat.card_zmultiples, addOrderOf_fourTorsionPoint]

private lemma fourTorsion_cases_of_xy {T : Ed25519Point} (hxy : T.x = 0 ∨ T.y = 0) :
    T = 0 ∨ T = order2Point ∨ T = fourTorsionPoint ∨ T = -fourTorsionPoint := by
  have hEq : -T.x ^ 2 + T.y ^ 2 = 1 + d25519 * T.x ^ 2 * T.y ^ 2 := T.eq
  rcases hxy with hx | hy
  · rw [hx, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul, add_zero] at hEq
    rcases mul_eq_zero.mp (by linear_combination hEq : (T.y - 1) * (T.y + 1) = 0) with h | h
    · exact Or.inl (Ed25519Point.ext hx (by simp only [zero_y]; linear_combination h))
    · exact Or.inr (Or.inl (Ed25519Point.ext hx (by simp only [order2Point]; linear_combination h)))
  · rw [hy, zero_pow two_ne_zero, add_zero, mul_zero, add_zero] at hEq
    have hfac : (T.x - sqrtMinusOne) * (T.x + sqrtMinusOne) = 0 := by
      linear_combination -hEq - sqrtMinusOne_sq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inr (Or.inr (Or.inl
        (Ed25519Point.ext (by simp only [fourTorsionPoint]; linear_combination h) hy)))
    · exact Or.inr (Or.inr (Or.inr
        (Ed25519Point.ext (by simp only [neg_x, fourTorsionPoint]; linear_combination h) hy)))

/-- Exact coordinate characterization of `fourTorsion`: `T ∈ E[4] ↔ T.x = 0 ∨ T.y = 0`. -/
theorem mem_fourTorsion_iff (T : Ed25519Point) : T ∈ fourTorsion ↔ T.x = 0 ∨ T.y = 0 := by
  constructor
  · intro hT
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hT
    have hmod : k • fourTorsionPoint = ((k % 4).toNat) • fourTorsionPoint := by
      have h4z : (4 : ℤ) • fourTorsionPoint = 0 := by exact_mod_cast four_smul_fourTorsionPoint
      calc k • fourTorsionPoint
          = (4 * (k / 4) + k % 4) • fourTorsionPoint := by rw [Int.mul_ediv_add_emod k 4]
        _ = (k / 4) • ((4 : ℤ) • fourTorsionPoint) + (k % 4) • fourTorsionPoint := by
              rw [add_zsmul, mul_comm, mul_zsmul]
        _ = (k % 4) • fourTorsionPoint := by rw [h4z, zsmul_zero, zero_add]
        _ = ((k % 4).toNat) • fourTorsionPoint := by
              rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
    rw [hmod]
    have hlt : (k % 4).toNat < 4 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
      have := Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0)
      omega
    interval_cases (k % 4).toNat
    · left
      simp
    · right
      simp [fourTorsionPoint]
    · left
      rw [two_nsmul, fourTorsionPoint_add_self]
      rfl
    · right
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, fourTorsionPoint_add_self, one_nsmul,
        add_comm, add_order2Point]
      simp [fourTorsionPoint]
  · intro hxy
    rcases fourTorsion_cases_of_xy hxy with rfl | rfl | rfl | rfl
    · exact zero_mem _
    · rw [← fourTorsionPoint_add_self, ← two_nsmul]
      exact nsmul_mem (AddSubgroup.mem_zmultiples fourTorsionPoint) 2
    · exact AddSubgroup.mem_zmultiples fourTorsionPoint
    · exact neg_mem (AddSubgroup.mem_zmultiples fourTorsionPoint)

/-- Explicit enumeration of the 4 elements of `fourTorsion`. -/
theorem mem_fourTorsion_cases {T : Ed25519Point} (hT : T ∈ fourTorsion) :
    T = 0 ∨ T = order2Point ∨ T = fourTorsionPoint ∨ T = -fourTorsionPoint :=
  fourTorsion_cases_of_xy ((mem_fourTorsion_iff T).mp hT)

/-- RFC 9496 Section 4.3.3 equivalence relation on `Ed25519Point`:
`P.x * Q.y = P.y * Q.x ∨ P.y * Q.y = P.x * Q.x`. -/
@[expose] def RistrettoRel (P Q : Ed25519Point) : Prop :=
  P.x * Q.y = P.y * Q.x ∨ P.y * Q.y = P.x * Q.x

instance (P Q : Ed25519Point) : Decidable (RistrettoRel P Q) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- RFC 9496 Section 4.3.3 equivalence matches coset equivalence modulo `fourTorsion`:
`RistrettoRel P Q ↔ Q - P ∈ fourTorsion`. -/
theorem ristrettoRel_iff_sub_mem_fourTorsion (P Q : Ed25519Point) :
    RistrettoRel P Q ↔ Q - P ∈ fourTorsion := by
  rw [mem_fourTorsion_iff, sub_eq_add_neg, add_x, add_y, neg_x, neg_y]
  have hden := denom_ne_zero Q (-P)
  simp only [neg_x, neg_y] at hden
  rw [div_eq_zero_iff, div_eq_zero_iff]
  simp only [hden.1, hden.2, or_false, RistrettoRel]
  constructor
  · rintro (h | h)
    · left
      linear_combination -h
    · right
      linear_combination h
  · rintro (h | h)
    · left
      linear_combination -h
    · right
      linear_combination h

/-- The doubling endomorphism `P ↦ P + P` on `Ed25519Point`. -/
@[expose] def doublingHom : Ed25519Point →+ Ed25519Point where
  toFun P := P + P
  map_zero' := add_zero 0
  map_add' P Q := by abel

/-- The even subgroup `[2] Ed25519Point` (image of `doublingHom`). -/
@[expose] def evenSubgroup : AddSubgroup Ed25519Point := doublingHom.range

/-- Exact characterization of the kernel of doubling: `{0, order2Point}`. -/
theorem mem_doublingHom_ker_iff (P : Ed25519Point) :
    P ∈ doublingHom.ker ↔ P = 0 ∨ P = order2Point := by
  simp only [AddMonoidHom.mem_ker, doublingHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · intro h
    have hneg : P = -P := eq_neg_of_add_eq_zero_left h
    have hx0 : P.x = 0 := by
      have hx := congrArg Ed25519Point.x hneg
      simp only [neg_x] at hx
      exact (mul_eq_zero.mp (by linear_combination hx : (2 : Fp25519) * P.x = 0)).resolve_left
        two_ne_zero_fp25519
    have heq := P.eq
    simp only [Equation, hx0, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul,
      add_zero] at heq
    have hfac : (P.y - 1) * (P.y + 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hy | hy
    · exact Or.inl (Ed25519Point.ext hx0 (by simp only [zero_y]; linear_combination hy))
    · exact Or.inr (Ed25519Point.ext hx0 (by simp only [order2Point]; linear_combination hy))
  · rintro (rfl | rfl)
    · exact add_zero 0
    · ext <;> simp [order2Point]

/-- `doublingHom.ker` has cardinality `2`. -/
theorem natCard_doublingHom_ker : Nat.card doublingHom.ker = 2 := by
  have hne : (0 : Ed25519Point) ≠ order2Point := fun h => by
    have hy := congrArg Ed25519Point.y h
    simp only [zero_y, order2Point] at hy
    exact two_ne_zero_fp25519 (by linear_combination hy)
  let e : Bool ≃ doublingHom.ker :=
    { toFun := fun b => if b then ⟨order2Point, (mem_doublingHom_ker_iff _).mpr (Or.inr rfl)⟩
        else ⟨0, zero_mem _⟩
      invFun := fun P => decide (P.val = order2Point)
      left_inv := fun b => by cases b <;> simp [hne]
      right_inv := fun ⟨P, hP⟩ => by
        rcases (mem_doublingHom_ker_iff P).mp hP with rfl | rfl <;> simp [hne] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The even subgroup `[2] Ed25519Point` has cardinality `4 * ell25519`. -/
theorem natCard_evenSubgroup : Nat.card evenSubgroup = 4 * ell25519 := by
  have h := AddSubgroup.card_ker_mul_card_range doublingHom
  rw [natCard_doublingHom_ker, natCard_ed25519Point] at h
  change Nat.card doublingHom.range = 4 * ell25519
  omega

/-- The even subgroup `[2] Ed25519Point` has index `2` in `Ed25519Point`. -/
theorem evenSubgroup_index : evenSubgroup.index = 2 := by
  have h := evenSubgroup.card_mul_index
  rw [natCard_evenSubgroup, natCard_ed25519Point] at h
  have hpos : 0 < 4 * ell25519 := Nat.mul_pos (by decide) ell25519_prime.pos
  nlinarith

/-- The `x`-coordinate of an explicit 8-torsion point `T₈` with `2 • T₈ = fourTorsionPoint`. -/
private def eightTorsionXNat : ℕ :=
  43496726750457979451437558183816721346016168361625936758514574428539776020131

/-- The `y`-coordinate of `T₈`. -/
private def eightTorsionYNat : ℕ :=
  55188659117513257062467267217118295137698188065244968500265048394206261417927

private def eightTorsionPoint : Ed25519Point :=
  ⟨(eightTorsionXNat : Fp25519), (eightTorsionYNat : Fp25519), by
    simp only [Equation, d25519]
    have hcast : ((eightTorsionYNat ^ 2 : ℕ) : Fp25519) =
        ((eightTorsionXNat ^ 2 + 1 +
          d25519Nat * eightTorsionXNat ^ 2 * eightTorsionYNat ^ 2 : ℕ) : Fp25519) :=
      (natCast_fp25519_eq_iff _ _).mpr (by decide +kernel)
    push_cast at hcast
    linear_combination hcast⟩

private theorem eightTorsionPoint_add_self :
    eightTorsionPoint + eightTorsionPoint = fourTorsionPoint := by
  have hden := denom_ne_zero eightTorsionPoint eightTorsionPoint
  simp only [eightTorsionPoint, d25519] at hden
  ext
  · simp only [add_x, fourTorsionPoint, eightTorsionPoint, d25519, sqrtMinusOne]
    rw [div_eq_iff hden.1]
    have hcast : ((2 * eightTorsionXNat * eightTorsionYNat : ℕ) : Fp25519) =
        ((sqrtMinusOneNat *
          (1 + d25519Nat * eightTorsionXNat ^ 2 * eightTorsionYNat ^ 2) : ℕ) : Fp25519) :=
      (natCast_fp25519_eq_iff _ _).mpr (by decide +kernel)
    push_cast at hcast
    linear_combination hcast
  · simp only [add_y, fourTorsionPoint, eightTorsionPoint, d25519]
    rw [div_eq_iff hden.2, zero_mul]
    have hcast : ((eightTorsionYNat ^ 2 + eightTorsionXNat ^ 2 : ℕ) : Fp25519) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    push_cast at hcast
    linear_combination hcast

private theorem not_isSquare_one_sub_eightTorsionPoint_y_sq :
    ¬ IsSquare (1 - eightTorsionPoint.y ^ 2) := by
  have hcast : ((fpSub 1 (fpSq eightTorsionYNat) : ℕ) : Fp25519) =
      1 - eightTorsionPoint.y ^ 2 := by
    simp only [eightTorsionPoint, natCast_fpSub, natCast_fpSq, Nat.cast_one]
  rw [← hcast]
  exact not_isSquare_of_euler_neg_one (euler_neg_one_of_powMod (by decide +kernel))

/-- `fourTorsion` is contained in `evenSubgroup`. -/
theorem fourTorsion_le_evenSubgroup : fourTorsion ≤ evenSubgroup := by
  rw [fourTorsion, AddSubgroup.zmultiples_le]
  exact ⟨eightTorsionPoint, eightTorsionPoint_add_self⟩

/-- `Ed25519.basePoint` lies in `evenSubgroup`. -/
theorem basePoint_mem_evenSubgroup : Ed25519.basePoint ∈ evenSubgroup := by
  refine ⟨((ell25519 + 1) / 2) • Ed25519.basePoint, ?_⟩
  change ((ell25519 + 1) / 2) • Ed25519.basePoint + ((ell25519 + 1) / 2) • Ed25519.basePoint =
    Ed25519.basePoint
  rw [← add_nsmul, show (ell25519 + 1) / 2 + (ell25519 + 1) / 2 = ell25519 + 1 by decide,
    add_nsmul, ell25519_smul_basePoint, one_nsmul, zero_add]

/-- Every point in `evenSubgroup` satisfies `IsSquare (1 - P.y ^ 2)`. -/
theorem isSquare_one_sub_y_sq_of_mem_evenSubgroup {P : Ed25519Point} (hP : P ∈ evenSubgroup) :
    IsSquare (1 - P.y ^ 2) := by
  rcases hP with ⟨Q, rfl⟩
  change IsSquare (1 - (Q + Q).y ^ 2)
  have hden := (denom_ne_zero Q Q).2
  have heq : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
  have hident : (1 - Q.y ^ 2) * (1 + Q.x ^ 2) = (-1 - d25519) * Q.x ^ 2 * Q.y ^ 2 := by
    linear_combination -heq
  refine ⟨2 * Q.x * Q.y / (invSqrtAMinusD * (1 - d25519 * Q.x ^ 2 * Q.y ^ 2)), ?_⟩
  simp only [add_y]
  have hden_eq : 1 - d25519 * Q.x ^ 2 * Q.y ^ 2 ≠ 0 := by
    convert hden using 1
    ring
  have hinv := invSqrtAMinusD_ne_zero
  rw [show Q.y * Q.y = Q.y ^ 2 by ring, show Q.x * Q.x = Q.x ^ 2 by ring,
    show d25519 * Q.x * Q.x * Q.y * Q.y = d25519 * Q.x ^ 2 * Q.y ^ 2 by ring]
  have hsq : 1 - d25519 * Q.x ^ 2 * Q.y ^ 2 = 2 + Q.x ^ 2 - Q.y ^ 2 := by linear_combination heq
  have hdiff : (1 - d25519 * Q.x ^ 2 * Q.y ^ 2) ^ 2 - (Q.y ^ 2 + Q.x ^ 2) ^ 2 =
      4 * (1 - Q.y ^ 2) * (1 + Q.x ^ 2) := by
        rw [hsq]
        ring
  rw [div_pow, one_sub_div (pow_ne_zero 2 hden_eq), hdiff, mul_assoc 4, hident]
  field_simp [hden_eq, hinv]
  linear_combination 4 * Q.x ^ 2 * Q.y ^ 2 * invSqrtAMinusD_sq

/-- Any point on `edwards25519` with `y² = 1` satisfies `x = 0`. -/
theorem x_eq_zero_of_y_sq_eq_one {P : Ed25519Point} (h : P.y ^ 2 = 1) : P.x = 0 := by
  have heq := P.eq
  simp only [Equation, h, mul_one] at heq
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (by linear_combination -heq : (1 + d25519) * P.x ^ 2 = 0)).resolve_left one_add_d25519_ne_zero)

private lemma vieta_mul_isSquare {u₁ v₁ u₂ v₂ : Fp25519}
    (h₁ : curve25519.toWeierstrass.toAffine.Nonsingular u₁ v₁)
    (h₂ : curve25519.toWeierstrass.toAffine.Nonsingular u₂ v₂)
    (hne : u₁ ≠ u₂) :
    IsSquare (u₁ * u₂ *
      curve25519.toWeierstrass.toAffine.addX u₁ u₂
        (curve25519.toWeierstrass.toAffine.slope u₁ u₂ v₁ v₂)) := by
  have heq₁ : v₁ ^ 2 = u₁ ^ 3 + (montgomeryA : Fp25519) * u₁ ^ 2 + u₁ :=
    (Curve25519.toWeierstrass_equation_iff u₁ v₁).mp h₁.1
  have heq₂ : v₂ ^ 2 = u₂ ^ 3 + (montgomeryA : Fp25519) * u₂ ^ 2 + u₂ :=
    (Curve25519.toWeierstrass_equation_iff u₂ v₂).mp h₂.1
  have hdiff : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hslope : curve25519.toWeierstrass.toAffine.slope u₁ u₂ v₁ v₂ = (v₂ - v₁) / (u₂ - u₁) := by
    rw [Affine.slope_of_X_ne hne]
    field_simp [hdiff, sub_ne_zero.mpr hne]
    ring
  have haddX : curve25519.toWeierstrass.toAffine.addX u₁ u₂ ((v₂ - v₁) / (u₂ - u₁)) =
      ((v₂ - v₁) / (u₂ - u₁)) ^ 2 - u₁ - u₂ - (montgomeryA : Fp25519) := by
    simp [Affine.addX, toWeierstrass_eq_ofCubic]
    ring
  rw [hslope, haddX]
  refine ⟨(v₁ * u₂ - v₂ * u₁) / (u₂ - u₁), ?_⟩
  field_simp [hdiff]
  linear_combination (u₁ * u₂ - u₂ ^ 2) * heq₁ + (u₁ * u₂ - u₁ ^ 2) * heq₂

/-- Exact algebraic characterization of `evenSubgroup`: `P ∈ evenSubgroup ↔ IsSquare (1 - P.y ^ 2)`.
-/
theorem mem_evenSubgroup_iff_isSquare (P : Ed25519Point) :
    P ∈ evenSubgroup ↔ IsSquare (1 - P.y ^ 2) := by
  refine ⟨isSquare_one_sub_y_sq_of_mem_evenSubgroup, fun hsq => ?_⟩
  by_contra hnot
  have hT8_not : eightTorsionPoint ∉ evenSubgroup := fun h =>
    not_isSquare_one_sub_eightTorsionPoint_y_sq (isSquare_one_sub_y_sq_of_mem_evenSubgroup h)
  have hP_sub_T8 : P - eightTorsionPoint ∈ evenSubgroup := by
    let q : Ed25519Point →+ (Ed25519Point ⧸ evenSubgroup) := QuotientAddGroup.mk' evenSubgroup
    have hqP : q P ≠ 0 := fun h0 => hnot ((QuotientAddGroup.eq_zero_iff P).mp h0)
    have hqT : q eightTorsionPoint ≠ 0 := fun h0 =>
      hT8_not ((QuotientAddGroup.eq_zero_iff eightTorsionPoint).mp h0)
    have hq_eq : q P = q eightTorsionPoint := by
      classical
      have : Finite (Ed25519Point ⧸ evenSubgroup) :=
        Nat.finite_of_card_ne_zero (by
          change evenSubgroup.index ≠ 0
          rw [evenSubgroup_index]
          decide)
      let _ : Fintype (Ed25519Point ⧸ evenSubgroup) := Fintype.ofFinite _
      have hft : Fintype.card (Ed25519Point ⧸ evenSubgroup) = 2 := by
        rw [← Nat.card_eq_fintype_card]
        exact evenSubgroup_index
      by_contra hne
      have hcard3 : ({0, q eightTorsionPoint, q P} :
          Finset (Ed25519Point ⧸ evenSubgroup)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hqT.symm, hqP.symm]),
          Finset.card_insert_of_notMem (by simp [Ne.symm hne]), Finset.card_singleton]
      have hle := Finset.card_le_univ ({0, q eightTorsionPoint, q P} :
        Finset (Ed25519Point ⧸ evenSubgroup))
      omega
    have hsub0 : q (P - eightTorsionPoint) = 0 := by rw [map_sub, hq_eq, sub_self]
    exact (QuotientAddGroup.eq_zero_iff (P - eightTorsionPoint)).mp hsub0
  set R := P - eightTorsionPoint
  have hP_eq : P = R + eightTorsionPoint := by
    dsimp only [R]
    abel
  have hu_sq : ∀ Q : Ed25519Point, Q.y ≠ 1 →
      (IsSquare (1 - Q.y ^ 2) ↔ IsSquare ((1 + Q.y) / (1 - Q.y))) := by
    intro Q hy1
    have h1my : 1 - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
    have hfac : 1 - Q.y ^ 2 = ((1 + Q.y) / (1 - Q.y)) * (1 - Q.y) ^ 2 := by
      field_simp [h1my]
      ring
    rw [hfac]
    refine ⟨fun ⟨a, ha⟩ => ⟨a / (1 - Q.y), ?_⟩,
      fun ⟨a, ha⟩ => ⟨a * (1 - Q.y), by linear_combination (1 - Q.y) ^ 2 * ha⟩⟩
    field_simp [h1my] at ha ⊢
    linear_combination ha
  have hT8_y1 : eightTorsionPoint.y ≠ 1 := by
    intro h
    apply not_isSquare_one_sub_eightTorsionPoint_y_sq
    rw [h, one_pow, sub_self]
    exact IsSquare.zero
  have hT8_x0 : eightTorsionPoint.x ≠ 0 := by
    intro h
    have heq := eightTorsionPoint.eq
    simp only [Equation, h, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul,
      add_zero] at heq
    apply not_isSquare_one_sub_eightTorsionPoint_y_sq
    rw [heq, sub_self]
    exact IsSquare.zero
  have hT8_not_u : ¬ IsSquare ((1 + eightTorsionPoint.y) / (1 - eightTorsionPoint.y)) :=
    fun h => not_isSquare_one_sub_eightTorsionPoint_y_sq ((hu_sq eightTorsionPoint hT8_y1).mpr h)
  by_cases hRx : R.x = 0
  · rcases fourTorsion_cases_of_xy (Or.inl hRx) with hR | hR | hR | hR
    · rw [hP_eq, hR, zero_add] at hsq
      exact not_isSquare_one_sub_eightTorsionPoint_y_sq hsq
    · rw [hP_eq, hR, add_comm, add_order2Point] at hsq
      change IsSquare (1 - (-eightTorsionPoint.y) ^ 2) at hsq
      rw [neg_sq] at hsq
      exact not_isSquare_one_sub_eightTorsionPoint_y_sq hsq
    · rw [hR] at hRx
      exact sqrtMinusOne_ne_zero hRx
    · rw [hR] at hRx
      exact neg_ne_zero.mpr sqrtMinusOne_ne_zero hRx
  · have hRy1 : R.y ≠ 1 := fun hy => hRx (x_eq_zero_of_y_sq_eq_one (by rw [hy, one_pow]))
    have hPy1 : P.y ≠ 1 := fun hy => hnot (by
      have hP0 : P = 0 := Ed25519Point.ext (x_eq_zero_of_y_sq_eq_one (by rw [hy, one_pow])) hy
      exact hP0 ▸ zero_mem _)
    have hPx0 : P.x ≠ 0 := fun hx =>
      hnot (fourTorsion_le_evenSubgroup ((mem_fourTorsion_iff P).mpr (Or.inl hx)))
    have hRu_sq : IsSquare ((1 + R.y) / (1 - R.y)) :=
      (hu_sq R hRy1).mp (isSquare_one_sub_y_sq_of_mem_evenSubgroup hP_sub_T8)
    have hPu_sq : IsSquare ((1 + P.y) / (1 - P.y)) := (hu_sq P hPy1).mp hsq
    have hu_ne : (1 + R.y) / (1 - R.y) ≠ (1 + eightTorsionPoint.y) / (1 - eightTorsionPoint.y) :=
      fun heq => hT8_not_u (heq ▸ hRu_sq)
    have h1py_ne : ∀ Q : Ed25519Point, Q.x ≠ 0 → 1 + Q.y ≠ 0 := fun Q hQx h =>
      hQx (x_eq_zero_of_y_sq_eq_one (by linear_combination (Q.y - 1) * h))
    have hRu_ne : (1 + R.y) / (1 - R.y) ≠ 0 :=
      div_ne_zero (h1py_ne R hRx) (sub_ne_zero.mpr (Ne.symm hRy1))
    have hPu_ne : (1 + P.y) / (1 - P.y) ≠ 0 :=
      div_ne_zero (h1py_ne P hPx0) (sub_ne_zero.mpr (Ne.symm hPy1))
    -- Apply Vieta's identity via the birational isomorphism `toWeierstrassAddEquiv`.
    have hWadd : toWeierstrass P = toWeierstrass R + toWeierstrass eightTorsionPoint := by
      have h := toWeierstrassAddEquiv.map_add R eightTorsionPoint
      rwa [← hP_eq] at h
    rcases hWR : toWeierstrass R with _ | ⟨u₁, v₁, hns₁⟩
    · simp [toWeierstrass, hRy1, hRx] at hWR
    rcases hWT : toWeierstrass eightTorsionPoint with _ | ⟨u₂, v₂, hns₂⟩
    · simp [toWeierstrass, hT8_y1, hT8_x0] at hWT
    rcases hWP : toWeierstrass P with _ | ⟨u₃, v₃, hns₃⟩
    · simp [toWeierstrass, hPy1, hPx0] at hWP
    have hu₁ : u₁ = (1 + R.y) / (1 - R.y) := by
      simp only [toWeierstrass, hRy1, hRx, ↓reduceDIte, Affine.Point.some.injEq] at hWR
      exact hWR.left.symm
    have hu₂ : u₂ = (1 + eightTorsionPoint.y) / (1 - eightTorsionPoint.y) := by
      simp only [toWeierstrass, hT8_y1, hT8_x0, ↓reduceDIte, Affine.Point.some.injEq] at hWT
      exact hWT.left.symm
    have hu₃ : u₃ = (1 + P.y) / (1 - P.y) := by
      simp only [toWeierstrass, hPy1, hPx0, ↓reduceDIte, Affine.Point.some.injEq] at hWP
      exact hWP.left.symm
    rw [hWR, hWT, hWP, Affine.Point.add_some (fun ⟨h, _⟩ => hu_ne (hu₁ ▸ hu₂ ▸ h))] at hWadd
    have hu3_eq := ((Affine.Point.some.injEq _ _ _ _ _ _).mp hWadd).left
    have hvieta := vieta_mul_isSquare hns₁ hns₂ (by rwa [hu₁, hu₂])
    rw [← hu3_eq, hu₁, hu₂, hu₃] at hvieta
    rcases hRu_sq with ⟨a, ha⟩
    rcases hPu_sq with ⟨b, hb⟩
    rcases hvieta with ⟨c, hc⟩
    have ha0 : a ≠ 0 := fun h => hRu_ne (by rw [ha, h, mul_zero])
    have hb0 : b ≠ 0 := fun h => hPu_ne (by rw [hb, h, mul_zero])
    refine hT8_not_u ⟨c / (a * b), ?_⟩
    have h1m : 1 - eightTorsionPoint.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hT8_y1)
    rw [ha, hb] at hc
    field_simp [ha0, hb0, h1m] at hc ⊢
    linear_combination hc

/-- `fourTorsion` regarded as an additive subgroup of `evenSubgroup`. -/
@[expose] def fourTorsionInEven : AddSubgroup evenSubgroup := fourTorsion.addSubgroupOf evenSubgroup

/-- `fourTorsionInEven` has cardinality `4`. -/
theorem natCard_fourTorsionInEven : Nat.card fourTorsionInEven = 4 := by
  let e : fourTorsionInEven ≃ fourTorsion :=
    { toFun := fun ⟨⟨P, _⟩, hP⟩ => ⟨P, hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨⟨P, fourTorsion_le_evenSubgroup hP⟩, hP⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Nat.card_congr e, natCard_fourTorsion]

/-- The `ristretto255` prime-order quotient group `evenSubgroup ⧸ fourTorsionInEven`
([deValenceGriggTankersleyValsorda2023], Section 4). -/
abbrev RistrettoPoint : Type := evenSubgroup ⧸ fourTorsionInEven

/-- Canonical quotient projection `evenSubgroup →+ RistrettoPoint`. -/
@[expose] def quotientMk : evenSubgroup →+ RistrettoPoint := QuotientAddGroup.mk' fourTorsionInEven

/-- `RistrettoPoint` has exact prime cardinality `ell25519`. -/
theorem natCard_ristrettoPoint : Nat.card RistrettoPoint = ell25519 := by
  have h := fourTorsionInEven.card_mul_index
  rw [natCard_fourTorsionInEven, natCard_evenSubgroup] at h
  change fourTorsionInEven.index = ell25519
  omega

/-- Every `RistrettoPoint` is annihilated by `ell25519`. -/
theorem ell25519_smul (x : RistrettoPoint) : ell25519 • x = 0 := by
  rw [← natCard_ristrettoPoint]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)

/-- `RistrettoPoint` is a `ZMod ell25519`-module. -/
instance instModuleZModRistrettoPoint : Module (ZMod ell25519) RistrettoPoint :=
  AddCommMonoid.zmodModule ell25519_smul

/-- Two even points represent the same `RistrettoPoint` iff they satisfy `RistrettoRel`. -/
theorem quotientMk_eq_iff_ristrettoRel (P Q : evenSubgroup) :
    quotientMk P = quotientMk Q ↔ RistrettoRel P.val Q.val := by
  rw [quotientMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
    ristrettoRel_iff_sub_mem_fourTorsion]
  change -P + Q ∈ fourTorsionInEven ↔ Q.val - P.val ∈ fourTorsion
  simp [fourTorsionInEven, AddSubgroup.mem_addSubgroupOf, sub_eq_add_neg, add_comm]

/-- The canonical `ristretto255` generator represented by `Ed25519.basePoint`
([deValenceGriggTankersleyValsorda2023], Section 4). -/
@[expose] def generator : RistrettoPoint :=
  quotientMk ⟨Ed25519.basePoint, basePoint_mem_evenSubgroup⟩

/-- `generator ≠ 0`. -/
theorem generator_ne_zero : generator ≠ 0 := by
  intro h
  have hmem : Ed25519.basePoint ∈ fourTorsion := by
    have h0 : quotientMk ⟨Ed25519.basePoint, basePoint_mem_evenSubgroup⟩ = quotientMk 0 := by
      simpa [generator] using h
    have hrel := (quotientMk_eq_iff_ristrettoRel _ _).mp h0
    have hsub := (ristrettoRel_iff_sub_mem_fourTorsion _ _).mp hrel
    simpa using neg_mem hsub
  rcases (mem_fourTorsion_iff Ed25519.basePoint).mp hmem with hx | hy
  · exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff basePointXNat p25519).mp hx))
      (by decide)
  · exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff basePointYNat p25519).mp hy))
      (by decide)

end Cslib.Crypto.Ristretto255
