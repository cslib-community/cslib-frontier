/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.GroupTheory.QuotientGroup.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The ristretto255 prime-order group

This module formalizes the `ristretto255` prime-order group specified in RFC 9496
[deValenceGriggTankersleyValsorda2023], Sections 4.1–4.3, and instantiates both
`Cslib.Crypto.PrimeOrderGroupFamily` (`Cslib.Crypto.ristretto255GroupFamily`) and
`Cslib.Crypto.DecodablePrimeOrderGroupFamily` (`Cslib.Crypto.ristretto255DecodableGroupFamily`).

`RistrettoPoint` is constructed as `evenSubgroup ⧸ fourTorsionInEven`, where
`evenSubgroup = [2] Ed25519Point` (`P ∈ evenSubgroup ↔ IsSquare (1 - P.y ^ 2)`) and
`fourTorsion = ⟨(sqrtMinusOne, 0)⟩`, giving exact prime cardinality `Nat.card RistrettoPoint =
ell25519` and exact agreement between RFC 9496 Section 4.3.3 equivalence and cosets of `E[4]`.
RFC 9496 `SQRT_RATIO_M1`, canonical encoding `encode`, canonical decoding `decode`, round-trip and
non-canonical rejection laws, and polynomial-time bit-level group operations are all proved
without axioms.

## Main definitions

* `Cslib.Crypto.Ristretto255.invSqrtAMinusD`, `Cslib.Crypto.Ristretto255.sqrtRatioM1Nat`:
  RFC 9496 Sections 4.1–4.2 constant and ratio square-root algorithm.
* `Cslib.Crypto.Ristretto255.fourTorsion`, `Cslib.Crypto.Ristretto255.evenSubgroup`,
  `Cslib.Crypto.Ristretto255.RistrettoRel`, `Cslib.Crypto.Ristretto255.RistrettoPoint`:
  4-torsion subgroup, even subgroup, RFC 9496 equivalence relation, and quotient group.
* `Cslib.Crypto.Ristretto255.encode`, `Cslib.Crypto.Ristretto255.decode`:
  RFC 9496 Section 4.3 canonical 32-byte encoding and decoding.
* `Cslib.Crypto.ristretto255GroupFamily`, `Cslib.Crypto.ristretto255DecodableGroupFamily`:
  canonical `PrimeOrderGroupFamily` and `DecodablePrimeOrderGroupFamily` instances.

## References

* [H. de Valence, J. Grigg, G. Tankersley, F. Valsorda and I. Lovecruft,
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
  push_cast at hcast; rw [invSqrtAMinusD, d25519]; linear_combination -hcast

/-- `invSqrtAMinusD ≠ 0`. -/
theorem invSqrtAMinusD_ne_zero : invSqrtAMinusD ≠ 0 := fun h => by
  have h1 := invSqrtAMinusD_sq; rw [h, zero_pow two_ne_zero, zero_mul] at h1; exact zero_ne_one h1

/-- `-1 - d25519 ≠ 0` in `Fp25519`. -/
theorem neg_one_sub_d25519_ne_zero : (-1 : Fp25519) - d25519 ≠ 0 := fun h => by
  have h1 := invSqrtAMinusD_sq; rw [h, mul_zero] at h1; exact zero_ne_one h1

/-- RFC 9496 Section 2.1 sign predicate `IS_NEGATIVE`: `true` iff the canonical representative in
`[0, p25519)` is odd. -/
@[expose] def isNeg (a : Fp25519) : Bool := a.val % 2 == 1

/-- `0` is non-negative (`isNeg 0 = false`). -/
@[simp, scoped grind =] theorem isNeg_zero : isNeg 0 = false := by simp [isNeg]

/-- Negation flips `isNeg` for every nonzero field element. -/
theorem isNeg_neg {a : Fp25519} (ha : a ≠ 0) : isNeg (-a) = !isNeg a := by
  have hval : (-a).val = p25519 - a.val := by rw [ZMod.neg_val]; simp [ha]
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
  simp only [isNeg, ZMod.val_natCast, Nat.mod_eq_of_lt (fpAbsNat_lt a), fpAbsNat_mod_two]; decide

/-- `(fpAbsNat a : Fp25519) ^ 2 = (a : Fp25519) ^ 2`. -/
@[simp, scoped grind =] theorem natCast_fpAbsNat_sq (a : ℕ) :
    (fpAbsNat a : Fp25519) ^ 2 = (a : Fp25519) ^ 2 := by
  dsimp only [fpAbsNat]; split_ifs <;> simp [ZMod.natCast_mod]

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
    simp only [v3, natCast_fpMul, natCast_fpSq, hv_eq]; ring
  have hv7_eq : (v7 : Fp25519) = (v : Fp25519) ^ 7 := by
    simp only [v7, natCast_fpMul, hv3_eq, hv_eq]; ring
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
        · left; linear_combination h1
        · right; left; linear_combination h2
      · right; right; left; linear_combination h3
    · right; right; right; linear_combination h4
  have hcheck_eq_iff : ∀ (w : ℕ), w < p25519 →
      ((check == w) = true ↔ (check : Fp25519) = (w : Fp25519)) := by
    intro w hw
    rw [beq_iff_eq, natCast_fp25519_eq_iff, Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt hw]
  have h1 : (check == uMod) = true ↔ c = 1 := by
    rw [hcheck_eq_iff uMod (Nat.mod_lt _ p25519_prime.pos), hcheck_cast, hu_eq]
    constructor
    · intro h; exact mul_left_cancel₀ hu (by rw [h, mul_one])
    · intro h; rw [h, mul_one]
  have h2 : (check == fpSub 0 uMod) = true ↔ c = -1 := by
    rw [hcheck_eq_iff (fpSub 0 uMod) (fpSub_lt _ _), hcheck_cast, natCast_fpSub, Nat.cast_zero,
      zero_sub, hu_eq]
    constructor
    · intro h; exact mul_left_cancel₀ hu (by rw [h, mul_neg_one])
    · intro h; rw [h, mul_neg_one]
  have h3 : (check == fpMul (fpSub 0 uMod) sqrtMinusOneNat) = true ↔ c = -sqrtMinusOne := by
    rw [hcheck_eq_iff _ (fpMul_lt _ _), hcheck_cast, natCast_fpMul, natCast_fpSub, Nat.cast_zero,
      zero_sub, hu_eq]
    change U * c = -U * sqrtMinusOne ↔ c = -sqrtMinusOne
    constructor
    · intro h; exact mul_left_cancel₀ hu (by linear_combination h)
    · intro h; rw [h]; ring
  have h_one_ne_neg_one : (1 : Fp25519) ≠ -1 := fun h =>
    two_ne_zero_fp25519 (by linear_combination h)
  have h_i_ne_one : sqrtMinusOne ≠ 1 := fun h =>
    h_one_ne_neg_one (by have := sqrtMinusOne_sq; rw [h, one_pow] at this; exact this)
  have h_i_ne_neg_one : sqrtMinusOne ≠ -1 := fun h =>
    h_one_ne_neg_one (by have := sqrtMinusOne_sq; rw [h, neg_sq, one_pow] at this; exact this)
  have h_i_ne_ni : sqrtMinusOne ≠ -sqrtMinusOne := fun h =>
    mul_ne_zero two_ne_zero_fp25519 sqrtMinusOne_ne_zero (by linear_combination h)
  have hvr2 : V * (r : Fp25519) ^ 2 = U * c := by rw [← hcheck_cast]; simp [check, hv_eq]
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
      rw [sqrtMinusOne_sq]; linear_combination -hvr2 - U * hc
    rw [show sqrtRatioM1Nat u v = (true, fpAbsNat (fpMul sqrtMinusOneNat r)) by
      simp [sqrtRatioM1Nat, uMod, vMod, v3, v7, r, check, hb1, hb2]]
    exact ⟨⟨fun _ => ⟨(fpAbsNat (fpMul sqrtMinusOneNat r) : Fp25519),
      by rw [div_eq_iff hv]; linear_combination -hvr⟩, fun _ => rfl⟩,
      fun _ => hvr, fun h => Bool.noConfusion h⟩
  · have hb1 : (check == uMod) = false := hbf _ fun h => h_i_ne_one (hc.symm.trans (h1.mp h))
    have hb2 : (check == fpSub 0 uMod) = false :=
      hbf _ fun h => h_i_ne_neg_one (hc.symm.trans (h2.mp h))
    have hb3 : (check == fpMul (fpSub 0 uMod) sqrtMinusOneNat) = false :=
      hbf _ fun h => h_i_ne_ni (hc.symm.trans (h3.mp h))
    have hvr : V * (fpAbsNat r : Fp25519) ^ 2 = sqrtMinusOne * U := by
      rw [natCast_fpAbsNat_sq, hvr2, hc]; ring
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
      rw [sqrtMinusOne_sq]; linear_combination -hvr2 - U * hc
    rw [show sqrtRatioM1Nat u v = (false, fpAbsNat (fpMul sqrtMinusOneNat r)) by
      simp [sqrtRatioM1Nat, uMod, vMod, v3, v7, r, check, hb1, hb2, hb3]]
    exact ⟨⟨fun h => Bool.noConfusion h,
      fun h => (h_not_sq (by rw [hc, neg_sq, sqrtMinusOne_sq]) h).elim⟩,
      fun h => Bool.noConfusion h, fun _ => hvr⟩

/-- Whenever `(sqrtRatioM1Nat u v).1 = true`, the returned root `r` satisfies `v * r² = u`. -/
theorem sqrtRatioM1Nat_mul_sq_of_true {u v : ℕ} (h : (sqrtRatioM1Nat u v).1 = true) :
    (v : Fp25519) * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 = (u : Fp25519) := by
  by_cases hu : (u : Fp25519) = 0
  · rw [sqrtRatioM1Nat_zero_left v hu, hu]; simp
  · by_cases hv : (v : Fp25519) = 0
    · rw [sqrtRatioM1Nat_zero_right hu hv] at h; exact absurd h (by decide)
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
  · simp [fourTorsionPoint]; ring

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
      rw [h, one_nsmul] at h1; exact h1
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
    · left; simp
    · right; simp [fourTorsionPoint]
    · left; rw [two_nsmul, fourTorsionPoint_add_self]; rfl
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
    · left; linear_combination -h
    · right; linear_combination h
  · rintro (h | h)
    · left; linear_combination -h
    · right; linear_combination h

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
    push_cast at hcast; linear_combination hcast⟩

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
    push_cast at hcast; linear_combination hcast
  · simp only [add_y, fourTorsionPoint, eightTorsionPoint, d25519]
    rw [div_eq_iff hden.2, zero_mul]
    have hcast : ((eightTorsionYNat ^ 2 + eightTorsionXNat ^ 2 : ℕ) : Fp25519) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    push_cast at hcast; linear_combination hcast

private lemma euler_neg_one_of_powMod {a : ℕ}
    (h : Nat.powMod a ((p25519 - 1) / 2) p25519 = p25519 - 1) :
    (a : Fp25519) ^ ((p25519 - 1) / 2) = -1 := by
  have h1 : ((Nat.powMod a ((p25519 - 1) / 2) p25519 : ℕ) : Fp25519) =
      ((p25519 - 1 : ℕ) : Fp25519) := congrArg Nat.cast h
  rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_sub (by decide : 1 ≤ p25519), ZMod.natCast_self, Nat.cast_one, zero_sub] at h1
  exact h1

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
    convert hden using 1; ring
  have hinv := invSqrtAMinusD_ne_zero
  rw [show Q.y * Q.y = Q.y ^ 2 by ring, show Q.x * Q.x = Q.x ^ 2 by ring,
    show d25519 * Q.x * Q.x * Q.y * Q.y = d25519 * Q.x ^ 2 * Q.y ^ 2 by ring]
  have hsq : 1 - d25519 * Q.x ^ 2 * Q.y ^ 2 = 2 + Q.x ^ 2 - Q.y ^ 2 := by linear_combination heq
  have hdiff : (1 - d25519 * Q.x ^ 2 * Q.y ^ 2) ^ 2 - (Q.y ^ 2 + Q.x ^ 2) ^ 2 =
      4 * (1 - Q.y ^ 2) * (1 + Q.x ^ 2) := by rw [hsq]; ring
  rw [div_pow, one_sub_div (pow_ne_zero 2 hden_eq), hdiff, mul_assoc 4, hident]
  field_simp [hden_eq, hinv]
  linear_combination 4 * Q.x ^ 2 * Q.y ^ 2 * invSqrtAMinusD_sq

private lemma x_eq_zero_of_y_sq_eq_one {P : Ed25519Point} (h : P.y ^ 2 = 1) : P.x = 0 := by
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
    (Ed25519.weierstrass_eq_iff u₁ v₁).mp h₁.1
  have heq₂ : v₂ ^ 2 = u₂ ^ 3 + (montgomeryA : Fp25519) * u₂ ^ 2 + u₂ :=
    (Ed25519.weierstrass_eq_iff u₂ v₂).mp h₂.1
  have hdiff : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hslope : curve25519.toWeierstrass.toAffine.slope u₁ u₂ v₁ v₂ = (v₂ - v₁) / (u₂ - u₁) := by
    rw [Affine.slope_of_X_ne hne]; field_simp [hdiff, sub_ne_zero.mpr hne]; ring
  have haddX : curve25519.toWeierstrass.toAffine.addX u₁ u₂ ((v₂ - v₁) / (u₂ - u₁)) =
      ((v₂ - v₁) / (u₂ - u₁)) ^ 2 - u₁ - u₂ - (montgomeryA : Fp25519) := by
    simp [Affine.addX, toWeierstrass_eq_ofCubic]; ring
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
          change evenSubgroup.index ≠ 0; rw [evenSubgroup_index]; decide)
      let _ : Fintype (Ed25519Point ⧸ evenSubgroup) := Fintype.ofFinite _
      have hft : Fintype.card (Ed25519Point ⧸ evenSubgroup) = 2 := by
        rw [← Nat.card_eq_fintype_card]; exact evenSubgroup_index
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
  have hP_eq : P = R + eightTorsionPoint := by dsimp only [R]; abel
  have hu_sq : ∀ Q : Ed25519Point, Q.y ≠ 1 →
      (IsSquare (1 - Q.y ^ 2) ↔ IsSquare ((1 + Q.y) / (1 - Q.y))) := by
    intro Q hy1
    have h1my : 1 - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
    rw [show 1 - Q.y ^ 2 = ((1 + Q.y) / (1 - Q.y)) * (1 - Q.y) ^ 2 by field_simp [h1my]; ring]
    exact ⟨fun ⟨a, ha⟩ => ⟨a / (1 - Q.y), by field_simp [h1my] at ha ⊢; linear_combination ha⟩,
      fun ⟨a, ha⟩ => ⟨a * (1 - Q.y), by linear_combination (1 - Q.y) ^ 2 * ha⟩⟩
  have hT8_y1 : eightTorsionPoint.y ≠ 1 := fun h =>
    not_isSquare_one_sub_eightTorsionPoint_y_sq (by rw [h, one_pow, sub_self]; exact IsSquare.zero)
  have hT8_x0 : eightTorsionPoint.x ≠ 0 := fun h => by
    have heq := eightTorsionPoint.eq
    simp only [Equation, h, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul,
      add_zero] at heq
    exact not_isSquare_one_sub_eightTorsionPoint_y_sq (by rw [heq, sub_self]; exact IsSquare.zero)
  have hT8_not_u : ¬ IsSquare ((1 + eightTorsionPoint.y) / (1 - eightTorsionPoint.y)) :=
    fun h => not_isSquare_one_sub_eightTorsionPoint_y_sq ((hu_sq eightTorsionPoint hT8_y1).mpr h)
  by_cases hRx : R.x = 0
  · rcases fourTorsion_cases_of_xy (Or.inl hRx) with hR | hR | hR | hR
    · rw [hP_eq, hR, zero_add] at hsq; exact not_isSquare_one_sub_eightTorsionPoint_y_sq hsq
    · rw [hP_eq, hR, add_comm, add_order2Point] at hsq
      change IsSquare (1 - (-eightTorsionPoint.y) ^ 2) at hsq
      rw [neg_sq] at hsq; exact not_isSquare_one_sub_eightTorsionPoint_y_sq hsq
    · exact absurd (by rw [hR] at hRx; exact hRx) sqrtMinusOne_ne_zero
    · exact absurd (by rw [hR] at hRx; exact hRx) (neg_ne_zero.mpr sqrtMinusOne_ne_zero)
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
    have hRu_ne : (1 + R.y) / (1 - R.y) ≠ 0 := div_ne_zero
      (fun h => hRx (x_eq_zero_of_y_sq_eq_one (by rw [eq_neg_of_add_eq_zero_right h]; ring)))
      (sub_ne_zero.mpr (Ne.symm hRy1))
    have hPu_ne : (1 + P.y) / (1 - P.y) ≠ 0 := div_ne_zero
      (fun h => hPx0 (x_eq_zero_of_y_sq_eq_one (by rw [eq_neg_of_add_eq_zero_right h]; ring)))
      (sub_ne_zero.mpr (Ne.symm hPy1))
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

/-! ### RFC 9496 Section 4.3.2 canonical encoding -/

/-- RFC 9496 Section 4.3.2 encoding from extended homogeneous coordinates `(X, Y, Z, T)` to a
canonical field element `s ∈ [0, p25519)`. -/
@[expose] def encodeExtNat (E : ExtPoint) : ℕ :=
  let u1 := fpMul (fpAdd E.Z E.Y) (fpSub E.Z E.Y)
  let u2 := fpMul E.X E.Y
  let invsqrt := (sqrtRatioM1Nat 1 (fpMul u1 (fpSq u2))).2
  let den1 := fpMul invsqrt u1
  let den2 := fpMul invsqrt u2
  let zInv := fpMul (fpMul den1 den2) E.T
  let ix0 := fpMul E.X sqrtMinusOneNat
  let iy0 := fpMul E.Y sqrtMinusOneNat
  let enchanted := fpMul den1 invSqrtAMinusDNat
  let rotate := fpMul E.T zInv % 2 == 1
  let x := if rotate then iy0 else E.X
  let y0 := if rotate then ix0 else E.Y
  let denInv := if rotate then enchanted else den2
  let y := if fpMul x zInv % 2 == 1 then fpSub 0 y0 else y0
  fpAbsNat (fpMul denInv (fpSub E.Z y))

/-- RFC 9496 Section 4.3.2 encoding on an affine `Ed25519Point`. -/
@[expose] def encodePointNat (P : Ed25519Point) : ℕ := encodeExtNat (extOfAffine P)

/-- `encodeExtNat E < p25519`. -/
theorem encodeExtNat_lt (E : ExtPoint) : encodeExtNat E < p25519 := fpAbsNat_lt _

/-- `encodeExtNat E` is always even (`% 2 = 0`). -/
@[simp, scoped grind =] theorem encodeExtNat_mod_two (E : ExtPoint) :
    encodeExtNat E % 2 = 0 := fpAbsNat_mod_two _

private def canonicalRepStep1 (P : Ed25519Point) : Ed25519Point :=
  if isNeg (P.x * P.y) then P + fourTorsionPoint else P

private def canonicalRep (P : Ed25519Point) : Ed25519Point :=
  let P1 := canonicalRepStep1 P
  if isNeg P1.x then P1 + order2Point else P1

/-- `canonicalRep P` is the unique representative `Q` in `P + E[4]` with `isNeg Q.x = false`
and `isNeg (Q.x * Q.y) = false` whenever `P ∉ fourTorsion`. -/
private lemma canonicalRep_spec {P : Ed25519Point} (hP : P ∉ fourTorsion) :
    RistrettoRel P (canonicalRep P) ∧
      isNeg (canonicalRep P).x = false ∧ isNeg ((canonicalRep P).x * (canonicalRep P).y) = false ∧
      ∀ Q' : Ed25519Point, RistrettoRel P Q' →
        isNeg Q'.x = false → isNeg (Q'.x * Q'.y) = false → Q' = canonicalRep P := by
  have hx0 : P.x ≠ 0 := fun h => hP ((mem_fourTorsion_iff P).mpr (Or.inl h))
  have hy0 : P.y ≠ 0 := fun h => hP ((mem_fourTorsion_iff P).mpr (Or.inr h))
  have ht0 : P.x * P.y ≠ 0 := mul_ne_zero hx0 hy0
  set P1 := canonicalRepStep1 P
  have hP1_rel : P1 - P ∈ fourTorsion := by
    dsimp [P1, canonicalRepStep1]; split_ifs
    · rw [add_sub_cancel_left]; exact AddSubgroup.mem_zmultiples fourTorsionPoint
    · simp
  have hP1_xy : isNeg (P1.x * P1.y) = false := by
    dsimp [P1, canonicalRepStep1]; split_ifs with hneg
    · rw [add_fourTorsionPoint, show (sqrtMinusOne * P.y) * (sqrtMinusOne * P.x) = -(P.x * P.y) by
        linear_combination P.x * P.y * sqrtMinusOne_sq, isNeg_neg ht0, hneg]; rfl
    · simpa using hneg
  have hP1_x0 : P1.x ≠ 0 := by
    dsimp [P1, canonicalRepStep1]; split_ifs
    · rw [add_fourTorsionPoint]; exact mul_ne_zero sqrtMinusOne_ne_zero hy0
    · exact hx0
  set Q := canonicalRep P
  have hQ_rel : Q - P ∈ fourTorsion := by
    dsimp [Q, canonicalRep]; split_ifs
    · have hord : order2Point ∈ fourTorsion := by
        rw [← fourTorsionPoint_add_self, ← two_nsmul]
        exact nsmul_mem (AddSubgroup.mem_zmultiples fourTorsionPoint) 2
      rw [show P1 + order2Point - P = (P1 - P) + order2Point by abel]; exact add_mem hP1_rel hord
    · exact hP1_rel
  have hQ_x : isNeg Q.x = false := by
    dsimp [Q, canonicalRep]; split_ifs with hneg
    · rw [add_order2Point, isNeg_neg hP1_x0, hneg]; rfl
    · simpa using hneg
  have hQ_xy : isNeg (Q.x * Q.y) = false := by
    dsimp [Q, canonicalRep]; split_ifs
    · rw [add_order2Point]; simpa using hP1_xy
    · exact hP1_xy
  refine ⟨(ristrettoRel_iff_sub_mem_fourTorsion P Q).mpr hQ_rel, hQ_x, hQ_xy, ?_⟩
  intro Q' hrel' hQ'x hQ'xy
  have hsub : Q' - Q ∈ fourTorsion := by
    rw [show Q' - Q = (Q' - P) - (Q - P) by abel]
    exact sub_mem ((ristrettoRel_iff_sub_mem_fourTorsion P Q').mp hrel') hQ_rel
  have hQnot4 : Q ∉ fourTorsion := fun hQ4 =>
    hP (by rw [show P = Q - (Q - P) by abel]; exact sub_mem hQ4 hQ_rel)
  have hQx0 : Q.x ≠ 0 := fun h => hQnot4 ((mem_fourTorsion_iff Q).mpr (Or.inl h))
  have hQxy0 : Q.x * Q.y ≠ 0 :=
    mul_ne_zero hQx0 fun h => hQnot4 ((mem_fourTorsion_iff Q).mpr (Or.inr h))
  rcases mem_fourTorsion_cases hsub with h | h | h | h
  · exact sub_eq_zero.mp h
  · rw [show Q' = Q + order2Point by rw [← h]; abel, add_order2Point, isNeg_neg hQx0, hQ_x] at hQ'x
    exact absurd hQ'x (by decide)
  · rw [show Q' = Q + fourTorsionPoint by rw [← h]; abel, add_fourTorsionPoint,
      show (sqrtMinusOne * Q.y) * (sqrtMinusOne * Q.x) = -(Q.x * Q.y) by
        linear_combination Q.x * Q.y * sqrtMinusOne_sq, isNeg_neg hQxy0, hQ_xy] at hQ'xy
    exact absurd hQ'xy (by decide)
  · have hneg4 : -fourTorsionPoint = fourTorsionPoint + order2Point := by
      rw [← fourTorsionPoint_add_self]; symm; apply eq_neg_of_add_eq_zero_left
      have h4 := four_smul_fourTorsionPoint
      rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, two_nsmul] at h4
      rw [← h4]; abel
    rw [show Q' = Q + fourTorsionPoint + order2Point by rw [add_assoc, ← hneg4, ← h]; abel,
      add_order2Point, add_fourTorsionPoint,
      show (-(sqrtMinusOne * Q.y)) * (-(sqrtMinusOne * Q.x)) = -(Q.x * Q.y) by
        linear_combination Q.x * Q.y * sqrtMinusOne_sq, isNeg_neg hQxy0, hQ_xy] at hQ'xy
    exact absurd hQ'xy (by decide)

/-- Core algebraic characterization of `encodeExtNat`:
- For `P ∈ fourTorsion`, `encodeExtNat E = 0`.
- For `P ∈ evenSubgroup \ fourTorsion`, `encodeExtNat E` is the unique non-negative field element
  whose square equals `(1 - Q.y) / (1 + Q.y)` for the canonical representative `Q ∈ P + E[4]`. -/
theorem encodeExtNat_spec {E : ExtPoint} {P : Ed25519Point}
    (hP : P ∈ evenSubgroup) (hE : E.Represents P) :
    (P ∈ fourTorsion → encodeExtNat E = 0) ∧
    (∀ Q : Ed25519Point, P ∉ fourTorsion → RistrettoRel P Q →
      isNeg Q.x = false → isNeg (Q.x * Q.y) = false →
      1 + Q.y ≠ 0 ∧ (encodeExtNat E : Fp25519) ^ 2 = (1 - Q.y) / (1 + Q.y)) := by
  rcases hE with ⟨hZ, hX, hY, hT⟩
  set u1 := fpMul (fpAdd E.Z E.Y) (fpSub E.Z E.Y)
  set u2 := fpMul E.X E.Y
  set u1u2Sq := fpMul u1 (fpSq u2)
  have hu1_cast : (u1 : Fp25519) = (E.Z : Fp25519) ^ 2 * (1 - P.y ^ 2) := by
    simp only [u1, natCast_fpMul, natCast_fpAdd, natCast_fpSub, hY]; ring
  have hu2_cast : (u2 : Fp25519) = (E.Z : Fp25519) ^ 2 * (P.x * P.y) := by
    simp only [u2, natCast_fpMul, hX, hY]; ring
  have hu1u2_cast : (u1u2Sq : Fp25519) =
      (E.Z : Fp25519) ^ 6 * ((1 - P.y ^ 2) * (P.x * P.y) ^ 2) := by
    simp only [u1u2Sq, natCast_fpMul, natCast_fpSq, hu1_cast, hu2_cast]; ring
  constructor
  · intro hP4
    have hzero : (u1u2Sq : Fp25519) = 0 := by
      rw [hu1u2_cast]
      rcases (mem_fourTorsion_iff P).mp hP4 with hx0 | hy0
      · simp [hx0]
      · simp [hy0]
    have hsr := sqrtRatioM1Nat_zero_right (u := 1) (v := u1u2Sq) one_ne_zero hzero
    unfold encodeExtNat
    change fpAbsNat (fpMul (if fpMul E.T (fpMul (fpMul (fpMul (sqrtRatioM1Nat 1 u1u2Sq).2 u1)
        (fpMul (sqrtRatioM1Nat 1 u1u2Sq).2 u2)) E.T) % 2 == 1 then
      fpMul (fpMul (sqrtRatioM1Nat 1 u1u2Sq).2 u1) invSqrtAMinusDNat else
      fpMul (sqrtRatioM1Nat 1 u1u2Sq).2 u2) _) = 0
    rw [hsr]
    simp only [fpMul, Nat.zero_mul, Nat.zero_mod, ite_self, fpAbsNat,
      show (0 = 1) = False by decide, ↓reduceIte]
  · intro Q hPnot4 hrel hQx hQxy
    have hPx0 : P.x ≠ 0 := fun h => hPnot4 ((mem_fourTorsion_iff P).mpr (Or.inl h))
    have hPy0 : P.y ≠ 0 := fun h => hPnot4 ((mem_fourTorsion_iff P).mpr (Or.inr h))
    have h1my2_ne : 1 - P.y ^ 2 ≠ 0 := fun h =>
      hPx0 (x_eq_zero_of_y_sq_eq_one (by linear_combination -h))
    have hu1_ne : (u1 : Fp25519) ≠ 0 := by
      rw [hu1_cast]; exact mul_ne_zero (pow_ne_zero 2 hZ) h1my2_ne
    have hu2_ne : (u2 : Fp25519) ≠ 0 := by
      rw [hu2_cast]; exact mul_ne_zero (pow_ne_zero 2 hZ) (mul_ne_zero hPx0 hPy0)
    have hu1u2_ne : (u1u2Sq : Fp25519) ≠ 0 := by
      simp only [u1u2Sq, natCast_fpMul, natCast_fpSq]
      exact mul_ne_zero hu1_ne (pow_ne_zero 2 hu2_ne)
    have hu1u2_sq : IsSquare ((1 : Fp25519) / (u1u2Sq : Fp25519)) := by
      rcases isSquare_one_sub_y_sq_of_mem_evenSubgroup hP with ⟨a, ha⟩
      refine ⟨1 / ((E.Z : Fp25519) ^ 3 * a * (P.x * P.y)), ?_⟩
      have ha0 : a ≠ 0 := fun h => h1my2_ne (by rw [ha, h, mul_zero])
      rw [hu1u2_cast, ha]
      field_simp [hZ, ha0, hPx0, hPy0]
    have hspec := sqrtRatioM1Nat_spec_nonzero (u := 1) (v := u1u2Sq) one_ne_zero hu1u2_ne
    have hwasSq : (sqrtRatioM1Nat 1 u1u2Sq).1 = true := hspec.1.mpr (by simpa using hu1u2_sq)
    set invsqrt := (sqrtRatioM1Nat 1 u1u2Sq).2
    have hinv_sq : (u1u2Sq : Fp25519) * (invsqrt : Fp25519) ^ 2 = 1 := by
      simpa using hspec.2.1 hwasSq
    set den1 := fpMul invsqrt u1
    set den2 := fpMul invsqrt u2
    set zInv := fpMul (fpMul den1 den2) E.T
    have hzInv_cast : (zInv : Fp25519) = (E.Z : Fp25519)⁻¹ := by
      apply mul_right_cancel₀ hZ
      rw [inv_mul_cancel₀ hZ]
      calc (zInv : Fp25519) * (E.Z : Fp25519)
          = (u1u2Sq : Fp25519) * (invsqrt : Fp25519) ^ 2 := by
              simp only [zInv, den1, den2, u1u2Sq, natCast_fpMul, natCast_fpSq, hu1_cast,
                hu2_cast, hT]; ring
        _ = 1 := hinv_sq
    have ht_zInv : ((fpMul E.T zInv : ℕ) : Fp25519) = P.x * P.y := by
      simp only [natCast_fpMul, hT, hzInv_cast, mul_inv_cancel_right₀ hZ]
    have hrot_eq : (fpMul E.T zInv % 2 == 1) = isNeg (P.x * P.y) := by
      simp only [isNeg, ← ht_zInv, ZMod.val_natCast, Nat.mod_eq_of_lt (fpMul_lt _ _)]
    have heqP : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
    have hident : (1 - P.y ^ 2) * (1 + P.x ^ 2) = (-1 - d25519) * P.x ^ 2 * P.y ^ 2 := by
      linear_combination -heqP
    have h1px2_ne : 1 + P.x ^ 2 ≠ 0 := fun h => by
      rw [h, mul_zero] at hident
      exact mul_ne_zero (mul_ne_zero neg_one_sub_d25519_ne_zero (pow_ne_zero 2 hPx0))
        (pow_ne_zero 2 hPy0) hident.symm
    have hQ_eq_sel : Q = canonicalRep P :=
      (canonicalRep_spec hPnot4).2.2.2 Q hrel hQx hQxy
    set P1 := canonicalRepStep1 P
    set Qsel := canonicalRep P
    have hQsel_y2 : Qsel.y ^ 2 = P1.y ^ 2 := by
      dsimp [Qsel, canonicalRep]; split_ifs
      · rw [add_order2Point]; dsimp only; ring
      · rfl
    have h1myQsel : 1 - Qsel.y ^ 2 ≠ 0 := by
      rw [hQsel_y2]
      dsimp [P1, canonicalRepStep1]; split_ifs
      · rw [add_fourTorsionPoint]; simp only [mul_pow, sqrtMinusOne_sq]
        convert h1px2_ne using 2; ring
      · exact h1my2_ne
    have h1pQy_ne : 1 + Q.y ≠ 0 := by
      rw [hQ_eq_sel]; intro h; exact h1myQsel (by linear_combination (1 - Qsel.y) * h)
    refine ⟨h1pQy_ne, ?_⟩
    rw [hQ_eq_sel]
    set xNat := if (fpMul E.T zInv % 2 == 1) then fpMul E.Y sqrtMinusOneNat else E.X
    set y0Nat := if (fpMul E.T zInv % 2 == 1) then fpMul E.X sqrtMinusOneNat else E.Y
    set denInvNat := if (fpMul E.T zInv % 2 == 1) then fpMul den1 invSqrtAMinusDNat else den2
    have hxNat_cast : (xNat : Fp25519) = P1.x * (E.Z : Fp25519) := by
      simp only [xNat, hrot_eq, P1, canonicalRepStep1]; split_ifs
      · rw [add_fourTorsionPoint]; simp only [natCast_fpMul, hY, sqrtMinusOne]; ring
      · exact hX
    have hy0Nat_cast : (y0Nat : Fp25519) = P1.y * (E.Z : Fp25519) := by
      simp only [y0Nat, hrot_eq, P1, canonicalRepStep1]; split_ifs
      · rw [add_fourTorsionPoint]; simp only [natCast_fpMul, hX, sqrtMinusOne]; ring
      · exact hY
    have hx_zInv : ((fpMul xNat zInv : ℕ) : Fp25519) = P1.x := by
      simp only [natCast_fpMul, hxNat_cast, hzInv_cast, mul_inv_cancel_right₀ hZ]
    have hnegx_eq : (fpMul xNat zInv % 2 == 1) = isNeg P1.x := by
      simp only [isNeg, ← hx_zInv, ZMod.val_natCast, Nat.mod_eq_of_lt (fpMul_lt _ _)]
    set yNat := if (fpMul xNat zInv % 2 == 1) then fpSub 0 y0Nat else y0Nat
    have hyNat_cast : (yNat : Fp25519) = Qsel.y * (E.Z : Fp25519) := by
      simp only [yNat, hnegx_eq, Qsel, canonicalRep]; split_ifs
      · rw [add_order2Point]
        simp only [natCast_fpSub, Nat.cast_zero, zero_sub, hy0Nat_cast]; ring
      · exact hy0Nat_cast
    have hdenInv_sq : (denInvNat : Fp25519) ^ 2 * ((E.Z : Fp25519) ^ 2 * (1 - Qsel.y ^ 2)) = 1 := by
      rw [hQsel_y2]
      simp only [denInvNat, hrot_eq, P1, canonicalRepStep1]; split_ifs
      · rw [add_fourTorsionPoint]
        simp only [den1, natCast_fpMul, mul_pow, hu1_cast, sqrtMinusOne_sq]
        have h1 : (invsqrt : Fp25519) ^ 2 * (((E.Z : Fp25519) ^ 2) ^ 2 * (1 - P.y ^ 2) ^ 2) *
            (invSqrtAMinusDNat : Fp25519) ^ 2 * ((E.Z : Fp25519) ^ 2 * (1 - -1 * P.x ^ 2)) =
            (invsqrt : Fp25519) ^ 2 * (E.Z : Fp25519) ^ 6 * (1 - P.y ^ 2) *
            ((1 - P.y ^ 2) * (1 + P.x ^ 2)) * invSqrtAMinusD ^ 2 := by
          simp only [invSqrtAMinusD]; ring
        rw [h1, hident]
        calc (invsqrt : Fp25519) ^ 2 * (E.Z : Fp25519) ^ 6 * (1 - P.y ^ 2) *
              ((-1 - d25519) * P.x ^ 2 * P.y ^ 2) * invSqrtAMinusD ^ 2
            = ((u1u2Sq : Fp25519) * (invsqrt : Fp25519) ^ 2) *
                (invSqrtAMinusD ^ 2 * (-1 - d25519)) := by rw [hu1u2_cast]; ring
          _ = 1 := by rw [hinv_sq, invSqrtAMinusD_sq, mul_one]
      · simp only [den2, natCast_fpMul, mul_pow, hu2_cast]
        calc (invsqrt : Fp25519) ^ 2 * (((E.Z : Fp25519) ^ 2) ^ 2 * (P.x ^ 2 * P.y ^ 2)) *
              ((E.Z : Fp25519) ^ 2 * (1 - P.y ^ 2))
            = (u1u2Sq : Fp25519) * (invsqrt : Fp25519) ^ 2 := by rw [hu1u2_cast]; ring
          _ = 1 := hinv_sq
    change (fpAbsNat (fpMul denInvNat (fpSub E.Z yNat)) : Fp25519) ^ 2 =
      (1 - Qsel.y) / (1 + Qsel.y)
    rw [natCast_fpAbsNat_sq, natCast_fpMul, natCast_fpSub, hyNat_cast, mul_pow,
      eq_div_iff (by rwa [← hQ_eq_sel])]
    calc (denInvNat : Fp25519) ^ 2 * ((E.Z : Fp25519) - Qsel.y * (E.Z : Fp25519)) ^ 2 *
          (1 + Qsel.y)
        = (denInvNat : Fp25519) ^ 2 * ((E.Z : Fp25519) ^ 2 * (1 - Qsel.y ^ 2)) *
            (1 - Qsel.y) := by ring
      _ = 1 - Qsel.y := by rw [hdenInv_sq, one_mul]

private lemma encodeExtNat_eq_of_sq_eq {E₁ E₂ : ExtPoint}
    (hsq : (encodeExtNat E₁ : Fp25519) ^ 2 = (encodeExtNat E₂ : Fp25519) ^ 2) :
    encodeExtNat E₁ = encodeExtNat E₂ := by
  have hcast := eq_of_sq_eq_of_isNeg_false hsq (isNeg_natCast_fpAbsNat _) (isNeg_natCast_fpAbsNat _)
  have hmod := (natCast_fp25519_eq_iff _ _).mp hcast
  rwa [Nat.mod_eq_of_lt (encodeExtNat_lt E₁), Nat.mod_eq_of_lt (encodeExtNat_lt E₂)] at hmod

/-- `encodeExtNat` agrees with `encodePointNat` on every extended representative of an even point.
-/
theorem encodeExtNat_eq_encodePointNat {E : ExtPoint} {P : Ed25519Point}
    (hP : P ∈ evenSubgroup) (hE : E.Represents P) :
    encodeExtNat E = encodePointNat P := by
  unfold encodePointNat
  have h1 := encodeExtNat_spec hP hE
  have h2 := encodeExtNat_spec hP (extOfAffine_represents P)
  by_cases hP4 : P ∈ fourTorsion
  · rw [h1.1 hP4, h2.1 hP4]
  · obtain ⟨hrel, hQx, hQxy, _⟩ := canonicalRep_spec hP4
    exact encodeExtNat_eq_of_sq_eq
      ((h1.2 _ hP4 hrel hQx hQxy).2.trans (h2.2 _ hP4 hrel hQx hQxy).2.symm)

/-- RFC 9496 encoding is invariant across 4-torsion-equivalent even points. -/
theorem encodePointNat_eq_of_ristrettoRel {P Q : Ed25519Point}
    (hP : P ∈ evenSubgroup) (hQ : Q ∈ evenSubgroup) (hrel : RistrettoRel P Q) :
    encodePointNat P = encodePointNat Q := by
  unfold encodePointNat
  have hsub : Q - P ∈ fourTorsion := (ristrettoRel_iff_sub_mem_fourTorsion P Q).mp hrel
  have h1 := encodeExtNat_spec hP (extOfAffine_represents P)
  have h2 := encodeExtNat_spec hQ (extOfAffine_represents Q)
  by_cases hP4 : P ∈ fourTorsion
  · rw [h1.1 hP4, h2.1 (by simpa only [sub_add_cancel] using add_mem hsub hP4)]
  · have hQnot4 : Q ∉ fourTorsion := fun hQ4 =>
      hP4 (by simpa only [sub_sub_cancel] using sub_mem hQ4 hsub)
    obtain ⟨hPC, hCx, hCxy, _⟩ := canonicalRep_spec hP4
    have hQC : RistrettoRel Q (canonicalRep P) := (ristrettoRel_iff_sub_mem_fourTorsion _ _).mpr (by
      have h1' := (ristrettoRel_iff_sub_mem_fourTorsion P _).mp hPC
      simpa only [sub_sub_sub_cancel_right] using sub_mem h1' hsub)
    exact encodeExtNat_eq_of_sq_eq
      ((h1.2 _ hP4 hPC hCx hCxy).2.trans (h2.2 _ hQnot4 hQC hCx hCxy).2.symm)

/-- Canonical field-element encoding `RistrettoPoint → ℕ` in `[0, p25519)`. -/
@[expose] def encodeField (x : RistrettoPoint) : ℕ :=
  Quotient.liftOn x (fun P => encodePointNat P.val) fun P Q hrel => by
    have hmem : -P + Q ∈ fourTorsionInEven := (QuotientAddGroup.leftRel_apply).mp hrel
    have hrel' : RistrettoRel P.val Q.val :=
      (ristrettoRel_iff_sub_mem_fourTorsion P.val Q.val).mpr (by
        simpa [fourTorsionInEven, AddSubgroup.mem_addSubgroupOf, sub_eq_add_neg, add_comm]
          using hmem)
    exact encodePointNat_eq_of_ristrettoRel P.property Q.property hrel'

/-- `encodeField (quotientMk P) = encodePointNat P.val`. -/
@[simp, scoped grind =] theorem encodeField_quotientMk (P : evenSubgroup) :
    encodeField (quotientMk P) = encodePointNat P.val := rfl

/-- `encodeField x < p25519`. -/
theorem encodeField_lt (x : RistrettoPoint) : encodeField x < p25519 :=
  Quotient.inductionOn x fun _ => encodeExtNat_lt _

/-- `encodeField x` is even (`% 2 = 0`). -/
@[simp, scoped grind =] theorem encodeField_mod_two (x : RistrettoPoint) :
    encodeField x % 2 = 0 :=
  Quotient.inductionOn x fun _ => encodeExtNat_mod_two _

/-- RFC 9496 Section 4.3.2 canonical 32-byte little-endian encoding of a `RistrettoPoint`. -/
@[expose] def encode (x : RistrettoPoint) : List Byte := encodeLittleEndian 32 (encodeField x)

/-- `encode x` always has length `32`. -/
@[simp, scoped grind =] theorem length_encode (x : RistrettoPoint) : (encode x).length = 32 :=
  length_encodeLittleEndian 32 _

/-- Computing `encode (quotientMk P)` from any extended homogeneous representative `E` of `P`. -/
theorem encode_quotientMk_of_represents {E : ExtPoint} {P : evenSubgroup}
    (hE : E.Represents P.val) :
    encode (quotientMk P) = encodeLittleEndian 32 (encodeExtNat E) := by
  rw [encode, encodeField_quotientMk, encodeExtNat_eq_encodePointNat P.property hE]

/-! ### RFC 9496 Section 4.3.1 canonical decoding -/

/-- Result of the RFC 9496 Section 4.3.1 arithmetic decoding core: validity flag and canonical
affine/extended coordinates `(x, y, t)`. -/
structure DecodeResult where
  /-- Whether the input passed all canonicality and square-root checks. -/
  ok : Bool
  /-- Non-negative `x`-coordinate modulo `p25519`. -/
  x : ℕ
  /-- Canonical `y`-coordinate modulo `p25519`. -/
  y : ℕ
  /-- Product coordinate `t = x * y mod p25519`. -/
  t : ℕ
  deriving DecidableEq, Repr

/-- Pure arithmetic RFC 9496 Section 4.3.1 decode core returning `⟨ok, x, y, t⟩`. -/
@[expose] def decodeCore (s : ℕ) : DecodeResult :=
  let ss := fpSq s
  let u1 := fpSub 1 ss
  let u2 := fpAdd 1 ss
  let u2Sq := fpSq u2
  let v := fpSub (fpSub 0 (fpMul d25519Nat (fpSq u1))) u2Sq
  let sr := sqrtRatioM1Nat 1 (fpMul v u2Sq)
  let invsqrt := sr.2
  let denX := fpMul invsqrt u2
  let denY := fpMul (fpMul invsqrt denX) v
  let x := fpAbsNat (fpMul (fpMul 2 s) denX)
  let y := fpMul u1 denY
  let t := fpMul x y
  let ok := !(p25519 ≤ s || s % 2 == 1 || !sr.1 || t % 2 == 1 || y == 0)
  ⟨ok, x, y, t⟩

/-- Shared algebraic step for RFC 9496 Section 4.3.1 decoding when `invsqrt` satisfies
`v * u2² * invsqrt² = 1`. -/
private lemma decode_xy_of_invsqrt {s invsqrt : ℕ}
    (hinv : ((fpMul (fpSub (fpSub 0 (fpMul d25519Nat (fpSq (fpSub 1 (fpSq s)))))
      (fpSq (fpAdd 1 (fpSq s)))) (fpSq (fpAdd 1 (fpSq s))) : ℕ) : Fp25519) *
      (invsqrt : Fp25519) ^ 2 = 1) :
    let u1 := fpSub 1 (fpSq s)
    let u2 := fpAdd 1 (fpSq s)
    let v := fpSub (fpSub 0 (fpMul d25519Nat (fpSq u1))) (fpSq u2)
    let denX := fpMul invsqrt u2
    let x := fpAbsNat (fpMul (fpMul 2 s) denX)
    let y := fpMul u1 (fpMul (fpMul invsqrt denX) v)
    (u2 : Fp25519) ≠ 0 ∧ (v : Fp25519) ≠ 0 ∧
      (y : Fp25519) = (u1 : Fp25519) / (u2 : Fp25519) ∧
      (x : Fp25519) ^ 2 = 4 * (s : Fp25519) ^ 2 / (v : Fp25519) := by
  intro u1 u2 v denX x y
  have hu2_ne : (u2 : Fp25519) ≠ 0 := fun h0 => by
    have hz : ((fpMul v (fpSq u2) : ℕ) : Fp25519) = 0 := by simp [h0]
    rw [hz, zero_mul] at hinv; exact zero_ne_one hinv
  have hv_ne : (v : Fp25519) ≠ 0 := fun h0 => by
    have hz : ((fpMul v (fpSq u2) : ℕ) : Fp25519) = 0 := by simp [h0]
    rw [hz, zero_mul] at hinv; exact zero_ne_one hinv
  have hinv_v : (v : Fp25519) * ((u2 : Fp25519) ^ 2 * (invsqrt : Fp25519) ^ 2) = 1 := by
    simp only [natCast_fpMul, natCast_fpSq] at hinv; linear_combination hinv
  refine ⟨hu2_ne, hv_ne, ?_, ?_⟩
  · simp only [y, denX, natCast_fpMul]; rw [eq_div_iff hu2_ne]
    calc (u1 : Fp25519) * ((invsqrt : Fp25519) * ((invsqrt : Fp25519) * (u2 : Fp25519)) *
          (v : Fp25519)) * (u2 : Fp25519)
        = (u1 : Fp25519) * ((v : Fp25519) * ((u2 : Fp25519) ^ 2 * (invsqrt : Fp25519) ^ 2)) :=
          by ring
      _ = (u1 : Fp25519) := by rw [hinv_v, mul_one]
  · simp only [x, denX, natCast_fpAbsNat_sq, natCast_fpMul, Nat.cast_ofNat]; rw [eq_div_iff hv_ne]
    calc (2 * (s : Fp25519) * ((invsqrt : Fp25519) * (u2 : Fp25519))) ^ 2 * (v : Fp25519)
        = 4 * (s : Fp25519) ^ 2 *
            ((v : Fp25519) * ((u2 : Fp25519) ^ 2 * (invsqrt : Fp25519) ^ 2)) := by ring
      _ = 4 * (s : Fp25519) ^ 2 := by rw [hinv_v, mul_one]

/-- Algebraic soundness of `decodeCore`: whenever `(decodeCore s).ok = true`, `(x, y)` lies in
`evenSubgroup` with canonical signs, `y ≠ 0`, `1 + s² ≠ 0`, `y = (1 - s²) / (1 + s²)`,
and `t = x * y` modulo `p25519`. -/
theorem decodeCore_spec {s : ℕ} (hok : (decodeCore s).ok = true) :
    let r := decodeCore s
    s < p25519 ∧ s % 2 = 0 ∧
      1 + (s : Fp25519) ^ 2 ≠ 0 ∧
      Equation (r.x : Fp25519) (r.y : Fp25519) ∧
      IsSquare (1 - (r.y : Fp25519) ^ 2) ∧
      (r.y : Fp25519) = (1 - (s : Fp25519) ^ 2) / (1 + (s : Fp25519) ^ 2) ∧
      ((s : Fp25519) = 0 ↔ (r.x : Fp25519) = 0) ∧
      (r.y : Fp25519) ≠ 0 ∧
      isNeg (r.x : Fp25519) = false ∧
      isNeg ((r.x : Fp25519) * (r.y : Fp25519)) = false ∧
      (r.t : Fp25519) = (r.x : Fp25519) * (r.y : Fp25519) := by
  dsimp only [decodeCore] at hok ⊢
  set ss := fpSq s
  set u1 := fpSub 1 ss
  set u2 := fpAdd 1 ss
  set u2Sq := fpSq u2
  set v := fpSub (fpSub 0 (fpMul d25519Nat (fpSq u1))) u2Sq
  set sr := sqrtRatioM1Nat 1 (fpMul v u2Sq)
  set invsqrt := sr.2
  set denX := fpMul invsqrt u2
  set denY := fpMul (fpMul invsqrt denX) v
  set x := fpAbsNat (fpMul (fpMul 2 s) denX)
  set y := fpMul u1 denY
  set t := fpMul x y
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.not_eq_false',
    decide_eq_false_iff_not, beq_eq_false_iff_ne, not_le] at hok
  rcases hok with ⟨⟨⟨⟨hs_lt, hs_even⟩, hwasSq⟩, ht_even⟩, hy_ne0⟩
  have hinv : ((fpMul v u2Sq : ℕ) : Fp25519) * (invsqrt : Fp25519) ^ 2 = 1 := by
    simpa [sr, invsqrt] using sqrtRatioM1Nat_mul_sq_of_true hwasSq
  obtain ⟨hu2_ne, hv_ne, hy_eq, hx_sq⟩ := decode_xy_of_invsqrt hinv
  change (u2 : Fp25519) ≠ 0 at hu2_ne
  change (v : Fp25519) ≠ 0 at hv_ne
  change (y : Fp25519) = (u1 : Fp25519) / (u2 : Fp25519) at hy_eq
  change (x : Fp25519) ^ 2 = 4 * (s : Fp25519) ^ 2 / (v : Fp25519) at hx_sq
  have hu1_c : (u1 : Fp25519) = 1 - (s : Fp25519) ^ 2 := by simp [u1, ss]
  have hu2_c : (u2 : Fp25519) = 1 + (s : Fp25519) ^ 2 := by simp [u2, ss]
  have hv_c : (v : Fp25519) = -(d25519 * (u1 : Fp25519) ^ 2) - (u2 : Fp25519) ^ 2 := by
    simp [v, u2Sq, d25519]
  have heq : Equation (x : Fp25519) (y : Fp25519) := by
    simp only [Equation, hx_sq, hy_eq]
    field_simp [hu2_ne, hv_ne]; rw [hv_c, hu1_c, hu2_c]; ring
  have hsq : IsSquare (1 - (y : Fp25519) ^ 2) := by
    refine ⟨2 * (s : Fp25519) / (u2 : Fp25519), ?_⟩
    rw [hy_eq]; field_simp [hu2_ne]; rw [hu1_c, hu2_c]; ring
  have hsx : (s : Fp25519) = 0 ↔ (x : Fp25519) = 0 := by
    constructor
    · intro h0; apply sq_eq_zero_iff.mp; rw [hx_sq, h0]; simp
    · intro hx0
      have h4 : (4 : Fp25519) ≠ 0 := by
        rw [show (4 : Fp25519) = 2 * 2 by norm_num]
        exact mul_ne_zero two_ne_zero_fp25519 two_ne_zero_fp25519
      have hsq0 : 4 * (s : Fp25519) ^ 2 / (v : Fp25519) = 0 := by
        rw [← hx_sq, hx0, zero_pow two_ne_zero]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp
        ((div_eq_zero_iff.mp hsq0).resolve_right hv_ne)).resolve_left h4)
  have hy_cast_ne : (y : Fp25519) ≠ 0 := fun hy0 => hy_ne0 (by
    have := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff y p25519).mp hy0)
    rwa [Nat.mod_eq_of_lt (fpMul_lt _ _)] at this)
  have ht_cast : (t : Fp25519) = (x : Fp25519) * (y : Fp25519) := by simp [t]
  have ht_nn : isNeg ((x : Fp25519) * (y : Fp25519)) = false := by
    rw [← ht_cast, isNeg, ZMod.val_natCast, Nat.mod_eq_of_lt (fpMul_lt _ _)]
    exact beq_false_of_ne ht_even
  refine ⟨hs_lt, by omega, hu2_c ▸ hu2_ne, heq, hsq, by rw [hy_eq, hu1_c, hu2_c], hsx,
    hy_cast_ne, isNeg_natCast_fpAbsNat _, ht_nn, ht_cast⟩

/-- RFC 9496 Section 4.3.1 field-level decoding from a natural `s` to an even `Ed25519Point`. -/
@[expose] def decodeFieldRaw (s : ℕ) : Option evenSubgroup :=
  if hok : (decodeCore s).ok = true then
    let st := decodeCore s
    have hsp := decodeCore_spec hok
    let P : Ed25519Point := ⟨(st.x : Fp25519), (st.y : Fp25519), hsp.2.2.2.1⟩
    some ⟨P, (mem_evenSubgroup_iff_isSquare P).mpr hsp.2.2.2.2.1⟩
  else none

/-- RFC 9496 Section 4.3.1 decoding from a field representative `s : ℕ` to `Option RistrettoPoint`.
-/
@[expose] def decodeField (s : ℕ) : Option RistrettoPoint := (decodeFieldRaw s).map quotientMk

/-- RFC 9496 Section 4.3.1 canonical 32-byte decoding to `Option RistrettoPoint`. -/
@[expose] def decode (bs : List Byte) : Option RistrettoPoint :=
  if bs.length != 32 then none else decodeField (decodeLittleEndian bs)

/-- `decodeField` rejects non-canonical inputs `s ≥ p25519`. -/
theorem decodeField_none_of_ge {s : ℕ} (hs : p25519 ≤ s) : decodeField s = none := by
  simp [decodeField, decodeFieldRaw, decodeCore, hs]

/-- `decodeField` rejects negative (odd) field elements `s % 2 = 1`. -/
theorem decodeField_none_of_odd {s : ℕ} (hs : s % 2 = 1) : decodeField s = none := by
  simp [decodeField, decodeFieldRaw, decodeCore, hs]

/-- Decoding rejects byte strings whose length is not `32`. -/
theorem decode_none_of_length_ne {bs : List Byte} (h : bs.length ≠ 32) : decode bs = none := by
  simp [decode, h]

/-- Decoding rejects non-canonical 32-byte encodings whose value is `≥ p25519`. -/
theorem decode_none_of_ge {bs : List Byte} (hs : p25519 ≤ decodeLittleEndian bs) :
    decode bs = none := by rw [decode]; split_ifs <;> simp [decodeField_none_of_ge hs]

/-- Decoding rejects negative (odd) 32-byte encodings. -/
theorem decode_none_of_odd {bs : List Byte} (hs : decodeLittleEndian bs % 2 = 1) :
    decode bs = none := by rw [decode]; split_ifs <;> simp [decodeField_none_of_odd hs]

/-- Canonicality of field-level decoding: `decodeField s = some x → encodeField x = s`. -/
theorem encodeField_of_decodeField_eq_some {s : ℕ} {x : RistrettoPoint}
    (h : decodeField s = some x) : encodeField x = s := by
  unfold decodeField decodeFieldRaw at h
  split_ifs at h with hok
  · simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rw [encodeField_quotientMk]
    obtain ⟨hs_lt, hs_even, h1ps2, heq, hsq, hy_eq, hsx, hy_ne, hPx_nn, hPxy_nn, _⟩ :=
      decodeCore_spec hok
    set P : Ed25519Point := ⟨((decodeCore s).x : Fp25519), ((decodeCore s).y : Fp25519), heq⟩
    have hspec := encodeExtNat_spec ((mem_evenSubgroup_iff_isSquare P).mpr hsq)
      (extOfAffine_represents P)
    unfold encodePointNat
    by_cases hs0 : s = 0
    · subst hs0
      exact hspec.1 ((mem_fourTorsion_iff P).mpr (Or.inl (hsx.mp Nat.cast_zero)))
    · have hs_ne : (s : Fp25519) ≠ 0 := fun h0 => hs0 (by
        have := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff s p25519).mp h0)
        rwa [Nat.mod_eq_of_lt hs_lt] at this)
      have hPnot4 : P ∉ fourTorsion := fun h4 => by
        rcases (mem_fourTorsion_iff P).mp h4 with hx0 | hy0
        · exact hs_ne (hsx.mpr hx0)
        · exact hy_ne hy0
      have ⟨_, henc_sq⟩ := hspec.2 P hPnot4 (Or.inl (mul_comm _ _)) hPx_nn hPxy_nn
      have h1py_eq : (1 - P.y) / (1 + P.y) = (s : Fp25519) ^ 2 := by
        change (1 - ((decodeCore s).y : Fp25519)) / (1 + ((decodeCore s).y : Fp25519)) = _
        rw [hy_eq]; field_simp [h1ps2]
        rw [show 1 + (s : Fp25519) ^ 2 + (1 - (s : Fp25519) ^ 2) = 2 by ring,
          div_eq_iff two_ne_zero_fp25519]; ring
      have hs_nn : isNeg (s : Fp25519) = false := by
        simp only [isNeg, ZMod.val_natCast, Nat.mod_eq_of_lt hs_lt, hs_even]; decide
      have hcast_eq : (encodeExtNat (extOfAffine P) : Fp25519) = (s : Fp25519) :=
        eq_of_sq_eq_of_isNeg_false (henc_sq.trans h1py_eq) (isNeg_natCast_fpAbsNat _) hs_nn
      have hmod := (natCast_fp25519_eq_iff _ _).mp hcast_eq
      rwa [Nat.mod_eq_of_lt (encodeExtNat_lt _), Nat.mod_eq_of_lt hs_lt] at hmod
  · simp at h

private lemma decodeCore_zero : decodeCore 0 = ⟨true, 0, 1, 0⟩ := by decide +kernel

/-- Round-trip law for field-level encoding/decoding: `decodeField (encodeField x) = some x`. -/
@[simp, scoped grind =] theorem decodeField_encodeField (x : RistrettoPoint) :
    decodeField (encodeField x) = some x := by
  induction x using Quotient.inductionOn with
  | h P =>
    change decodeField (encodePointNat P.val) = some (quotientMk P)
    by_cases hP4 : P.val ∈ fourTorsion
    · have hs0 : encodePointNat P.val = 0 :=
        (encodeExtNat_spec P.property (extOfAffine_represents P.val)).1 hP4
      rw [hs0]
      have hdec0 : decodeField 0 = some 0 := by
        unfold decodeField decodeFieldRaw
        have hok0 : (decodeCore 0).ok = true := by rw [decodeCore_zero]
        simp only [hok0, ↓reduceDIte, Option.map_some, Option.some.injEq]
        change quotientMk _ = quotientMk 0
        rw [quotientMk_eq_iff_ristrettoRel, ristrettoRel_iff_sub_mem_fourTorsion]
        simp only [AddSubgroup.coe_zero, zero_sub, neg_mem_iff, decodeCore_zero]
        exact (mem_fourTorsion_iff _).mpr (Or.inl rfl)
      rw [hdec0]; apply congrArg some; symm
      change quotientMk P = quotientMk 0
      rw [quotientMk_eq_iff_ristrettoRel, ristrettoRel_iff_sub_mem_fourTorsion]
      simpa using neg_mem hP4
    · obtain ⟨hPQ, hQx, hQxy, _⟩ := canonicalRep_spec hP4
      set Q := canonicalRep P.val
      have hspec := encodeExtNat_spec P.property (extOfAffine_represents P.val)
      have ⟨h1pQy, hs_sq⟩ := hspec.2 Q hP4 hPQ hQx hQxy
      set s := encodePointNat P.val
      change (s : Fp25519) ^ 2 = (1 - Q.y) / (1 + Q.y) at hs_sq
      have hs_lt : s < p25519 := encodeExtNat_lt _
      have hs_even : s % 2 = 0 := encodeExtNat_mod_two _
      have hQnot4 : Q ∉ fourTorsion := fun hQ4 => hP4 (by
        have hsub := (ristrettoRel_iff_sub_mem_fourTorsion P.val Q).mp hPQ
        have : P.val = Q - (Q - P.val) := by abel
        rw [this]; exact sub_mem hQ4 hsub)
      have hQx0 : Q.x ≠ 0 := fun h => hQnot4 ((mem_fourTorsion_iff Q).mpr (Or.inl h))
      have hQy0 : Q.y ≠ 0 := fun h => hQnot4 ((mem_fourTorsion_iff Q).mpr (Or.inr h))
      have hs_ne0 : (s : Fp25519) ≠ 0 := fun h0 => by
        rw [h0, zero_pow two_ne_zero] at hs_sq
        have hy1 : Q.y = 1 := by
          have := (div_eq_zero_iff.mp hs_sq.symm).resolve_right h1pQy
          linear_combination -this
        exact hQx0 (x_eq_zero_of_y_sq_eq_one (by rw [hy1, one_pow]))
      set ss := fpSq s
      set u1 := fpSub 1 ss
      set u2 := fpAdd 1 ss
      set u2Sq := fpSq u2
      set v := fpSub (fpSub 0 (fpMul d25519Nat (fpSq u1))) u2Sq
      have hu1_c : (u1 : Fp25519) = 2 * Q.y / (1 + Q.y) := by
        simp only [u1, ss, natCast_fpSub, natCast_fpSq, Nat.cast_one, hs_sq]
        field_simp [h1pQy]; ring
      have hu2_c : (u2 : Fp25519) = 2 / (1 + Q.y) := by
        simp only [u2, ss, natCast_fpAdd, natCast_fpSq, Nat.cast_one, hs_sq]
        field_simp [h1pQy]; ring
      have hu2_ne : (u2 : Fp25519) ≠ 0 := by
        rw [hu2_c]; exact div_ne_zero two_ne_zero_fp25519 h1pQy
      have hv_c : (v : Fp25519) = -(u2 : Fp25519) ^ 2 * (d25519 * Q.y ^ 2 + 1) := by
        simp only [v, u2Sq, natCast_fpSub, natCast_fpMul, natCast_fpSq, Nat.cast_zero, zero_sub,
          d25519, hu1_c, hu2_c]
        field_simp [h1pQy]; ring
      have hv_ne : (v : Fp25519) ≠ 0 := by
        rw [hv_c]
        exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hu2_ne))
          (d25519_mul_sq_add_one_ne_zero Q.y)
      have hv_eq_4s2 : (v : Fp25519) * Q.x ^ 2 = 4 * (s : Fp25519) ^ 2 := by
        rw [hv_c, hu2_c, hs_sq]
        have heqQ : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
        have heq : (d25519 * Q.y ^ 2 + 1) * Q.x ^ 2 = Q.y ^ 2 - 1 := by linear_combination -heqQ
        field_simp [h1pQy]; linear_combination -4 * heq
      have hvu2_ne : ((fpMul v u2Sq : ℕ) : Fp25519) ≠ 0 := by
        simp only [u2Sq, natCast_fpMul, natCast_fpSq]
        exact mul_ne_zero hv_ne (pow_ne_zero 2 hu2_ne)
      have hvu2_sq : IsSquare ((1 : Fp25519) / ((fpMul v u2Sq : ℕ) : Fp25519)) := by
        refine ⟨Q.x / (2 * (s : Fp25519) * (u2 : Fp25519)), ?_⟩
        simp only [u2Sq, natCast_fpMul, natCast_fpSq]
        field_simp [two_ne_zero_fp25519, hs_ne0, hu2_ne, hv_ne]
        linear_combination hv_eq_4s2.symm
      have hsr_spec := sqrtRatioM1Nat_spec_nonzero (u := 1) (v := fpMul v u2Sq) one_ne_zero hvu2_ne
      have hwasSq : (sqrtRatioM1Nat 1 (fpMul v u2Sq)).1 = true :=
        hsr_spec.1.mpr (by simpa only [Nat.cast_one] using hvu2_sq)
      set invsqrt := (sqrtRatioM1Nat 1 (fpMul v u2Sq)).2
      have hinv : ((fpMul v u2Sq : ℕ) : Fp25519) * (invsqrt : Fp25519) ^ 2 = 1 := by
        simpa only [Nat.cast_one] using hsr_spec.2.1 hwasSq
      obtain ⟨_, _, hy1, hx1⟩ := decode_xy_of_invsqrt hinv
      set denX := fpMul invsqrt u2
      set denY := fpMul (fpMul invsqrt denX) v
      set xNat := fpAbsNat (fpMul (fpMul 2 s) denX)
      set yNat := fpMul u1 denY
      set tNat := fpMul xNat yNat
      change (yNat : Fp25519) = (u1 : Fp25519) / (u2 : Fp25519) at hy1
      change (xNat : Fp25519) ^ 2 = 4 * (s : Fp25519) ^ 2 / (v : Fp25519) at hx1
      have hy_eq : (yNat : Fp25519) = Q.y := by
        rw [hy1, hu1_c, hu2_c]; field_simp [h1pQy, two_ne_zero_fp25519]
      have hx_sq : (xNat : Fp25519) ^ 2 = Q.x ^ 2 := by
        rw [hx1, div_eq_iff hv_ne]; linear_combination -hv_eq_4s2
      have hx_eq : (xNat : Fp25519) = Q.x :=
        eq_of_sq_eq_of_isNeg_false hx_sq (isNeg_natCast_fpAbsNat _) hQx
      have ht_even : (tNat % 2 == 1) = false := by
        have ht_c : (tNat : Fp25519) = Q.x * Q.y := by
          simp only [tNat, natCast_fpMul, hx_eq, hy_eq]
        have ht_lt : tNat < p25519 := fpMul_lt xNat yNat
        rw [isNeg, ← ht_c, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt] at hQxy
        exact hQxy
      have hy_ne0 : (yNat == 0) = false := by
        rw [beq_eq_false_iff_ne]
        intro h0; exact hQy0 (by rw [← hy_eq, h0, Nat.cast_zero])
      have hcore : decodeCore s = ⟨true, xNat, yNat, tNat⟩ := by
        change (⟨!(decide (p25519 ≤ s) || (s % 2 == 1) || !(sqrtRatioM1Nat 1 (fpMul v u2Sq)).1 ||
          (tNat % 2 == 1) || (yNat == 0)), xNat, yNat, tNat⟩ : DecodeResult) =
          ⟨true, xNat, yNat, tNat⟩
        rw [decide_eq_false (not_le.mpr hs_lt), hs_even, hwasSq, ht_even, hy_ne0]; rfl
      have hok : (decodeCore s).ok = true := by rw [hcore]
      unfold decodeField decodeFieldRaw
      simp only [hok, ↓reduceDIte, Option.map_some, Option.some.injEq]
      rw [quotientMk_eq_iff_ristrettoRel]
      have hQ_pt : (⟨((decodeCore s).x : Fp25519), ((decodeCore s).y : Fp25519),
          (decodeCore_spec hok).2.2.2.1⟩ : Ed25519Point) = Q := by
        ext <;> simp only [hcore, hx_eq, hy_eq]
      change RistrettoRel (⟨((decodeCore s).x : Fp25519),
        ((decodeCore s).y : Fp25519), (decodeCore_spec hok).2.2.2.1⟩ : Ed25519Point) P.val
      rw [hQ_pt]
      rcases hPQ with h | h
      · exact Or.inl (by linear_combination -h)
      · exact Or.inr (by linear_combination h)

/-- Round-trip law for 32-byte RFC 9496 encoding and decoding: `decode (encode x) = some x`. -/
@[simp, scoped grind =] theorem decode_encode (x : RistrettoPoint) :
    decode (encode x) = some x := by
  have hlt : encodeField x < 256 ^ 32 := lt_trans (encodeField_lt x) (by decide)
  unfold decode encode
  simp only [length_encodeLittleEndian, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    decodeLittleEndian_encodeLittleEndian, Nat.mod_eq_of_lt hlt, decodeField_encodeField]

/-- Canonicality of 32-byte RFC 9496 decoding: `decode bs = some x → encode x = bs`. -/
theorem encode_of_decode_eq_some {bs : List Byte} {x : RistrettoPoint}
    (h : decode bs = some x) : encode x = bs := by
  unfold decode at h
  split_ifs at h with hlen
  have hlen' : bs.length = 32 := by simpa only [bne_iff_ne, ne_eq, not_not] using hlen
  rw [encode, encodeField_of_decodeField_eq_some h, ← hlen',
    encodeLittleEndian_decodeLittleEndian]

/-! ### Bit-string representation and polynomial-time group operations -/

/-- Canonical 256-bit little-endian encoding of a `RistrettoPoint`. -/
@[expose] def encodeBits (x : RistrettoPoint) : List Bool :=
  Cslib.BitString.lowBits 256 (encodeField x)

/-- `encodeBits x` always has length `256`. -/
@[simp, scoped grind =] theorem length_encodeBits (x : RistrettoPoint) :
    (encodeBits x).length = 256 := Cslib.BitString.length_lowBits 256 _

/-- `encodeBits` is injective. -/
theorem encodeBits_injective : Function.Injective encodeBits := by
  intro x y h
  have hlt_x : encodeField x < 2 ^ 256 := lt_trans (encodeField_lt x) (by decide)
  have hlt_y : encodeField y < 2 ^ 256 := lt_trans (encodeField_lt y) (by decide)
  have hval : encodeField x = encodeField y := by
    have := congrArg Turing.MultiTapeTM.ofBits h
    rwa [encodeBits, encodeBits, Turing.MultiTapeTM.ofBits_lowBits hlt_x,
      Turing.MultiTapeTM.ofBits_lowBits hlt_y] at this
  simpa only [decodeField_encodeField, Option.some.injEq] using congrArg decodeField hval

/-- Canonical 256-bit decoder for `RistrettoPoint`. -/
@[expose] def decodeBits (w : List Bool) : Option RistrettoPoint :=
  if w.length = 256 then decodeField (Turing.MultiTapeTM.ofBits w) else none

/-- Decoding an encoded bit string recovers the `RistrettoPoint`. -/
@[simp, scoped grind =] theorem decodeBits_encodeBits (x : RistrettoPoint) :
    decodeBits (encodeBits x) = some x := by
  have hlt : encodeField x < 2 ^ 256 := lt_trans (encodeField_lt x) (by decide)
  simp [decodeBits, encodeBits, Turing.MultiTapeTM.ofBits_lowBits hlt]

private lemma lowBits_ofBits {w : List Bool} {n : ℕ} (hlen : w.length = n) :
    Cslib.BitString.lowBits n (Turing.MultiTapeTM.ofBits w) = w := by
  have hlt : Turing.MultiTapeTM.ofBits w < 2 ^ n := by
    rw [← List.reverse_reverse w, Turing.MultiTapeTM.ofBits_reverse, ← hlen, ← List.length_reverse]
    exact Cslib.BitString.binaryValue_lt_two_pow w.reverse
  apply List.reverse_injective
  apply Cslib.BitString.binaryValue_injective_of_length_eq
  · simp [hlen]
  · rw [← Turing.MultiTapeTM.ofBits_reverse, List.reverse_reverse,
      Turing.MultiTapeTM.ofBits_lowBits hlt, ← Turing.MultiTapeTM.ofBits_reverse,
      List.reverse_reverse]

/-- `decodeBits` accepts only canonical 256-bit encodings. -/
theorem encodeBits_eq_of_decodeBits_eq_some {w : List Bool} {x : RistrettoPoint}
    (h : decodeBits w = some x) : w = encodeBits x := by
  unfold decodeBits at h
  split_ifs at h with hlen
  rw [encodeBits, encodeField_of_decodeField_eq_some h, lowBits_ofBits hlen]

/-- Pure arithmetic membership test for a field element `s` to be a valid ristretto255 encoding. -/
@[expose] def isElemField (s : ℕ) : Bool := (decodeCore s).ok

private lemma isSome_decodeField_eq_isElemField (s : ℕ) :
    (decodeField s).isSome = isElemField s := by
  unfold decodeField decodeFieldRaw isElemField; split_ifs with h <;> simp [h]

/-- A 32-byte string fails `decode` iff `isElemField` returns `false` on its little-endian value.
-/
theorem decode_eq_none_iff_isElemField_false {bs : List Byte} (hlen : bs.length = 32) :
    decode bs = none ↔ isElemField (decodeLittleEndian bs) = false := by
  rw [decode, ite_eq_right_iff.mpr (fun h => absurd hlen (by simpa using h)),
    ← Option.isNone_iff_eq_none, ← Option.not_isSome,
    isSome_decodeField_eq_isElemField, Bool.not_eq_true']

/-- Bit-level membership test for `ristretto255`. -/
@[expose] def isElemBits (p : Unit × List Bool) : Bool :=
  decide (p.2.length = 256) && isElemField (Turing.MultiTapeTM.ofBits p.2)

/-- `(decodeBits w).isSome = isElemBits ((), w)`. -/
theorem isSome_decodeBits_eq_isElemBits (p : Unit × List Bool) :
    (decodeBits p.2).isSome = isElemBits p := by
  unfold decodeBits isElemBits; split_ifs with hlen <;>
    simp [hlen, isSome_decodeField_eq_isElemField]

/-- Pure arithmetic decoder from field element `s` to extended coordinates `(X, Y, Z, T)`,
returning `extZero` on invalid encodings. -/
@[expose] def decodeToExt (s : ℕ) : ExtPoint :=
  let st := decodeCore s
  if st.ok then ⟨st.x, st.y, 1, st.t⟩ else extZero

private lemma decodeToExt_represents_of_decodeFieldRaw {s : ℕ} {P : evenSubgroup}
    (h : decodeFieldRaw s = some P) : (decodeToExt s).Represents P.val := by
  unfold decodeFieldRaw at h
  split_ifs at h with hok
  simp only [Option.some.injEq] at h
  subst h
  have ht := (decodeCore_spec hok).2.2.2.2.2.2.2.2.2.2
  simp only [decodeToExt, hok, ↓reduceIte, ExtPoint.Represents, Nat.cast_one, mul_one,
    ne_eq, one_ne_zero, not_false_eq_true, true_and]
  exact ht

/-- Word-level addition of encoded `ristretto255` elements. -/
@[expose] def addBits : Unit × List Bool × List Bool → List Bool
  | (_, x, y) =>
    Cslib.BitString.lowBits 256 (encodeExtNat (extAdd
      (decodeToExt (Turing.MultiTapeTM.ofBits x))
      (decodeToExt (Turing.MultiTapeTM.ofBits y))))

/-- `addBits` computes group addition on encoded `RistrettoPoint`s. -/
theorem addBits_encodeBits (x y : RistrettoPoint) :
    addBits ((), encodeBits x, encodeBits y) = encodeBits (x + y) := by
  have hltx : encodeField x < 2 ^ 256 := lt_trans (encodeField_lt x) (by decide)
  have hlty : encodeField y < 2 ^ 256 := lt_trans (encodeField_lt y) (by decide)
  have hdecx := decodeField_encodeField x
  have hdecy := decodeField_encodeField y
  cases hrx : decodeFieldRaw (encodeField x) with
  | none => simp [decodeField, hrx] at hdecx
  | some Px =>
    cases hry : decodeFieldRaw (encodeField y) with
    | none => simp [decodeField, hry] at hdecy
    | some Py =>
      simp only [decodeField, hrx, hry, Option.map_some, Option.some.injEq] at hdecx hdecy
      have hrep := extAdd_represents (decodeToExt_represents_of_decodeFieldRaw hrx)
        (decodeToExt_represents_of_decodeFieldRaw hry)
      have hxy : x + y = quotientMk (Px + Py) := by rw [← hdecx, ← hdecy, map_add]
      have henc := encodeExtNat_eq_encodePointNat (Px + Py).property hrep
      simp only [addBits, encodeBits, Turing.MultiTapeTM.ofBits_lowBits hltx,
        Turing.MultiTapeTM.ofBits_lowBits hlty, henc, hxy, encodeField_quotientMk]

/-- Word-level scalar multiplication of an encoded `ristretto255` element by `a : ℕ`. -/
@[expose] def smulBits : Unit × ℕ × List Bool → List Bool
  | (_, a, x) =>
    Cslib.BitString.lowBits 256 (encodeExtNat (extScalarMulBits 253 (a % ell25519)
      (decodeToExt (Turing.MultiTapeTM.ofBits x))))

/-- `smulBits` computes scalar multiplication on encoded `RistrettoPoint`s. -/
theorem smulBits_encodeBits (a : ℕ) (x : RistrettoPoint) :
    smulBits ((), a, encodeBits x) = encodeBits ((a : ZMod ell25519) • x) := by
  rw [Nat.cast_smul_eq_nsmul]
  have hlt : encodeField x < 2 ^ 256 := lt_trans (encodeField_lt x) (by decide)
  have hdec := decodeField_encodeField x
  cases hr : decodeFieldRaw (encodeField x) with
  | none => simp [decodeField, hr] at hdec
  | some Px =>
    simp only [decodeField, hr, Option.map_some, Option.some.injEq] at hdec
    have hk_lt : a % ell25519 < 2 ^ 253 :=
      lt_trans (Nat.mod_lt a ell25519_prime.pos) ell25519_lt_two_pow_253
    have hrep := extScalarMulBits_represents hk_lt (decodeToExt_represents_of_decodeFieldRaw hr)
    have hmod_smul : a • x = (a % ell25519) • x := by
      calc a • x = (ell25519 * (a / ell25519) + a % ell25519) • x := by rw [Nat.div_add_mod]
        _ = (a / ell25519) • (ell25519 • x) + (a % ell25519) • x := by rw [add_nsmul, mul_nsmul]
        _ = (a % ell25519) • x := by rw [ell25519_smul, smul_zero, zero_add]
    have hsmul_q : (a % ell25519) • x = quotientMk ((a % ell25519) • Px) := by
      rw [← hdec, map_nsmul]
    have henc := encodeExtNat_eq_encodePointNat ((a % ell25519) • Px).property hrep
    simp only [smulBits, encodeBits, Turing.MultiTapeTM.ofBits_lowBits hlt, henc, hmod_smul,
      hsmul_q, encodeField_quotientMk]

/-! ### Polynomial-time computability certificates -/

section PolyTime

open Turing.MultiTapeTM

private abbrev ExtTuple := ℕ × ℕ × ℕ × ℕ

private abbrev encExtTuple : ExtTuple ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat encNat))

private def extToTuple (E : ExtPoint) : ExtTuple := (E.X, E.Y, E.Z, E.T)

private def extOfTuple (t : ExtTuple) : ExtPoint := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

private lemma extOfTuple_extToTuple (E : ExtPoint) : extOfTuple (extToTuple E) = E := by
  cases E; rfl

section
variable {α : Type} {enc : α ↪ List Bool}

private lemma pt_mod_const {f : α → ℕ} (c : ℕ) (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => f a % c) enc encNat :=
  ComputableInPolyTime.binary_mod' hf (.const c)

private lemma pt_fpAdd {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => fpAdd (f a) (g a)) enc encNat :=
  pt_mod_const p25519 (ComputableInPolyTime.binary_add' hf hg)

private lemma pt_fpSub {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => fpSub (f a) (g a)) enc encNat :=
  pt_mod_const p25519 (ComputableInPolyTime.binary_sub'
    (ComputableInPolyTime.binary_add' (pt_mod_const p25519 hf) (.const p25519))
    (pt_mod_const p25519 hg))

private lemma pt_fpMul {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => fpMul (f a) (g a)) enc encNat :=
  pt_mod_const p25519 (ComputableInPolyTime.binary_mul' hf hg)

private lemma pt_fpSq {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => fpSq (f a)) enc encNat := pt_fpMul hf hf

private lemma pt_fpAbsNat {f : α → ℕ} (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => fpAbsNat (f a)) enc encNat := by
  have hr := pt_mod_const p25519 hf
  exact (((pt_mod_const 2 hr).decide_eq' (.const 1)).ite' (pt_fpSub (.const 0) hr) hr).of_enc_eq
    fun a => by dsimp only [fpAbsNat]; split_ifs <;> simp_all

private lemma pt_id (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x : α => x) enc enc := ComputableInPolyTime.of_eq fun _ => rfl

private lemma pt_fpPow_const {f : α → ℕ} (e : ℕ) (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => fpPow (f a) e) enc encNat :=
  (ComputableInPolyTime.binary_powMod hf (.const e) (.const p25519)
    (fun _ => p25519_prime.pos)).of_enc_eq fun _ => congrArg encNat (Nat.powMod_def _ _ _)

private lemma pt_natBeq {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => f a == g a) enc encBool :=
  (hf.decide_eq' hg).of_enc_eq fun a => congrArg encBool (by by_cases h : f a = g a <;> simp [h])

private lemma pt_natLe {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool :=
  (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.binary_lt' hg hf)).of_enc_eq fun a =>
    congrArg encBool (by by_cases h : f a ≤ g a <;> simp [h, Nat.lt_of_not_le])

private lemma pt_not {f : α → Bool} (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun a => !(f a)) enc encBool := ComputableInPolyTime.bool_not.comp hf

private lemma pt_or {f g : α → Bool} (hf : ComputableInPolyTime f enc encBool)
    (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun a => f a || g a) enc encBool :=
  ComputableInPolyTime.bool_or.comp (hf.prod hg)

end

private lemma computableInPolyTime_sqrtRatioM1Nat :
    ComputableInPolyTime (fun p : ℕ × ℕ => sqrtRatioM1Nat p.1 p.2)
      (encProd encNat encNat) (encProd encBool encNat) := by
  have hu := pt_mod_const p25519 (ComputableInPolyTime.fst encNat encNat)
  have hv := pt_mod_const p25519 (ComputableInPolyTime.snd encNat encNat)
  have hv3 := pt_fpMul (pt_fpSq hv) hv
  have hv7 := pt_fpMul (pt_fpMul hv3 hv3) hv
  have hr := pt_fpMul (pt_fpMul hu hv3) (pt_fpPow_const decodeExp (pt_fpMul hu hv7))
  have hchk := pt_fpMul hv (pt_fpSq hr)
  have hcs := pt_natBeq hchk hu
  have hfs := pt_natBeq hchk (pt_fpSub (.const 0) hu)
  have hfsi := pt_natBeq hchk (pt_fpMul (pt_fpSub (.const 0) hu) (.const sqrtMinusOneNat))
  have hrsel := (pt_or hfs hfsi).ite' (pt_fpMul (.const sqrtMinusOneNat) hr) hr
  exact ((pt_or hcs hfs).prod (pt_fpAbsNat hrsel)).of_enc_eq fun _ => rfl

private def decodeResToTuple (r : DecodeResult) : Bool × ℕ × ℕ × ℕ := (r.ok, r.x, r.y, r.t)

private lemma computableInPolyTime_decodeCore :
    ComputableInPolyTime (fun s => decodeResToTuple (decodeCore s)) encNat
      (encProd encBool (encProd encNat (encProd encNat encNat))) := by
  have hs := pt_id encNat
  have hss := pt_fpSq hs
  have hu1 := pt_fpSub (.const 1) hss
  have hu2 := pt_fpAdd (.const 1) hss
  have hu2Sq := pt_fpSq hu2
  have hv := pt_fpSub (pt_fpSub (.const 0) (pt_fpMul (.const d25519Nat) (pt_fpSq hu1))) hu2Sq
  have hsr := computableInPolyTime_sqrtRatioM1Nat.comp
    ((ComputableInPolyTime.const 1).prod (pt_fpMul hv hu2Sq))
  have hinv := hsr.snd'
  have hdenX := pt_fpMul hinv hu2
  have hdenY := pt_fpMul (pt_fpMul hinv hdenX) hv
  have hx := pt_fpAbsNat (pt_fpMul (pt_fpMul (.const 2) hs) hdenX)
  have hy := pt_fpMul hu1 hdenY
  have ht := pt_fpMul hx hy
  have hok := pt_not (pt_or (pt_or (pt_or (pt_or (pt_natLe (.const p25519) hs)
    (pt_natBeq (pt_mod_const 2 hs) (.const 1))) (pt_not hsr.fst'))
    (pt_natBeq (pt_mod_const 2 ht) (.const 1))) (pt_natBeq hy (.const 0)))
  exact (hok.prod (hx.prod (hy.prod ht))).of_enc_eq fun _ => rfl

/-- `isElemBits` is computable in polynomial time. -/
theorem computableInPolyTime_isElemBits :
    ComputableInPolyTime isElemBits (encProd encUnit encBits) encBool := by
  have hbits := ComputableInPolyTime.snd encUnit encBits
  have hof := ComputableInPolyTime.bitsToNat.comp hbits
  have hlen := (ComputableInPolyTime.bitsLow (.const (encOut := encUnary) 256) hof).decide_eq' hbits
  have helem := computableInPolyTime_decodeCore.fst'.comp hof
  refine (ComputableInPolyTime.bool_and' hlen helem).of_enc_eq fun ⟨_, w⟩ => ?_
  have hiff : Cslib.BitString.lowBits 256 (ofBits w) = w ↔ w.length = 256 :=
    ⟨fun h => by rw [← h, Cslib.BitString.length_lowBits], lowBits_ofBits⟩
  simp only [isElemBits, isElemField, decodeResToTuple, Function.comp_apply,
    decide_eq_decide.mpr hiff]

private lemma computableInPolyTime_decodeToExtTuple :
    ComputableInPolyTime (fun s : ℕ => extToTuple (decodeToExt s)) encNat encExtTuple := by
  have hd := computableInPolyTime_decodeCore
  exact (hd.fst'.ite' (hd.snd'.fst'.prod
    (hd.snd'.snd'.fst'.prod ((ComputableInPolyTime.const (encOut := encNat) 1).prod
      hd.snd'.snd'.snd')))
    (ComputableInPolyTime.const (encOut := encExtTuple) (extToTuple extZero))).of_enc_eq fun s => by
      dsimp only [decodeToExt, decodeResToTuple, extToTuple, extZero]
      split_ifs with h <;> simp only [h, Bool.false_eq_true, ↓reduceIte]

private lemma computableInPolyTime_encodeExtTuple :
    ComputableInPolyTime (fun t : ExtTuple => encodeExtNat (extOfTuple t)) encExtTuple encNat := by
  have hid := pt_id encExtTuple
  have hX := hid.fst'; have hY := hid.snd'.fst'
  have hZ := hid.snd'.snd'.fst'; have hT := hid.snd'.snd'.snd'
  have hu1 := pt_fpMul (pt_fpAdd hZ hY) (pt_fpSub hZ hY)
  have hu2 := pt_fpMul hX hY
  have hinv := (computableInPolyTime_sqrtRatioM1Nat.comp
    ((ComputableInPolyTime.const 1).prod (pt_fpMul hu1 (pt_fpSq hu2)))).snd'
  have hden1 := pt_fpMul hinv hu1; have hden2 := pt_fpMul hinv hu2
  have hzInv := pt_fpMul (pt_fpMul hden1 hden2) hT
  have hix0 := pt_fpMul hX (.const sqrtMinusOneNat)
  have hiy0 := pt_fpMul hY (.const sqrtMinusOneNat)
  have hench := pt_fpMul hden1 (.const invSqrtAMinusDNat)
  have hrot := pt_natBeq (pt_mod_const 2 (pt_fpMul hT hzInv)) (.const 1)
  have hx := hrot.ite' hiy0 hX
  have hy0 := hrot.ite' hix0 hY
  have hdenInv := hrot.ite' hench hden2
  have hy := (pt_natBeq (pt_mod_const 2 (pt_fpMul hx hzInv)) (.const 1)).ite'
    (pt_fpSub (.const 0) hy0) hy0
  exact (pt_fpAbsNat (pt_fpMul hdenInv (pt_fpSub hZ hy))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_extAddTuple :
    ComputableInPolyTime
      (fun p : ExtTuple × ExtTuple => extToTuple (extAdd (extOfTuple p.1) (extOfTuple p.2)))
      (encProd encExtTuple encExtTuple) encExtTuple := by
  have hp := ComputableInPolyTime.fst encExtTuple encExtTuple
  have hq := ComputableInPolyTime.snd encExtTuple encExtTuple
  have hA := pt_fpMul (pt_fpSub hp.snd'.fst' hp.fst') (pt_fpSub hq.snd'.fst' hq.fst')
  have hB := pt_fpMul (pt_fpAdd hp.snd'.fst' hp.fst') (pt_fpAdd hq.snd'.fst' hq.fst')
  have hC := pt_fpMul (pt_fpMul (pt_fpMul hp.snd'.snd'.snd' (.const 2)) (.const d25519Nat))
    hq.snd'.snd'.snd'
  have hD := pt_fpMul (pt_fpMul hp.snd'.snd'.fst' (.const 2)) hq.snd'.snd'.fst'
  have hE := pt_fpSub hB hA; have hF := pt_fpSub hD hC
  have hG := pt_fpAdd hD hC; have hH := pt_fpAdd hB hA
  exact ((pt_fpMul hE hF).prod ((pt_fpMul hG hH).prod
    ((pt_fpMul hF hG).prod (pt_fpMul hE hH)))).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_extScalarMulLoopTuple (fuel : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × ExtTuple × ExtTuple =>
        extToTuple (extScalarMulLoop fuel p.1 (extOfTuple p.2.1) (extOfTuple p.2.2)))
      (encProd encNat (encProd encExtTuple encExtTuple)) encExtTuple := by
  induction fuel with
  | zero => exact (ComputableInPolyTime.snd encNat (encProd encExtTuple encExtTuple)).fst'
  | succ f ih =>
    have hadd := computableInPolyTime_extAddTuple
    have hk := ComputableInPolyTime.fst encNat (encProd encExtTuple encExtTuple)
    have hpair := ComputableInPolyTime.snd encNat (encProd encExtTuple encExtTuple)
    have hacc := hpair.fst'; have hcur := hpair.snd'
    have hdiv := ComputableInPolyTime.binary_div' hk (.const 2)
    have hacc' := ((pt_mod_const 2 hk).decide_eq' (.const 1)).ite' (hadd.comp (hacc.prod hcur)) hacc
    have hstep := hdiv.prod (hacc'.prod (hadd.comp (hcur.prod hcur)))
    exact ((hk.decide_eq' (.const 0)).ite' hacc (ih.comp hstep)).of_enc_eq fun p => by
      dsimp only [extScalarMulLoop, Function.comp_apply]
      by_cases h0 : p.1 = 0
      · simp only [h0, decide_true, ↓reduceIte]; rfl
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : p.1 % 2 = 1
        · simp only [h1, decide_true, ↓reduceIte, extOfTuple_extToTuple]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, extOfTuple_extToTuple]

private lemma polyTime_addBits_aux
    (dec : ℕ → ExtPoint) (enc : ExtPoint → ℕ) (op : ExtPoint → ExtPoint → ExtPoint)
    (hdec : ComputableInPolyTime (fun s => extToTuple (dec s)) encNat encExtTuple)
    (hop : ComputableInPolyTime
      (fun p : ExtTuple × ExtTuple => extToTuple (op (extOfTuple p.1) (extOfTuple p.2)))
      (encProd encExtTuple encExtTuple) encExtTuple)
    (henc : ComputableInPolyTime (fun t => enc (extOfTuple t)) encExtTuple encNat) :
    ComputableInPolyTime
      (fun (_, x, y) =>
        Cslib.BitString.lowBits 256 (enc (op (dec (ofBits x)) (dec (ofBits y)))))
      (encDescBitsPair encUnit) encBits := by
  have hpair := ComputableInPolyTime.snd encUnit (encProd encBits encBits)
  have hx := hdec.comp (ComputableInPolyTime.bitsToNat.comp hpair.fst')
  have hy := hdec.comp (ComputableInPolyTime.bitsToNat.comp hpair.snd')
  have hval : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool =>
        enc (op (dec (ofBits p.2.1)) (dec (ofBits p.2.2))))
      (encDescBitsPair encUnit) encNat :=
    (henc.comp (hop.comp (hx.prod hy))).of_enc_eq fun p =>
      congrArg (fun E => encNat (enc E))
        ((congrArg₂ op (extOfTuple_extToTuple _).symm (extOfTuple_extToTuple _).symm).trans
          (extOfTuple_extToTuple _).symm)
  exact (ComputableInPolyTime.bitsLow (.const (encOut := encUnary) 256) hval).of_enc_eq
    fun ⟨_, _, _⟩ => rfl

/-- `addBits` is computable in polynomial time. -/
theorem computableInPolyTime_addBits :
    ComputableInPolyTime addBits (encDescBitsPair encUnit) encBits :=
  polyTime_addBits_aux decodeToExt encodeExtNat extAdd
    computableInPolyTime_decodeToExtTuple computableInPolyTime_extAddTuple
    computableInPolyTime_encodeExtTuple

private lemma polyTime_smulBits_aux
    (dec : ℕ → ExtPoint) (enc : ExtPoint → ℕ)
    (loop : ℕ → ExtPoint → ExtPoint → ExtPoint) (z0 : ExtPoint)
    (hdec : ComputableInPolyTime (fun s => extToTuple (dec s)) encNat encExtTuple)
    (hloop : ComputableInPolyTime
      (fun p : ℕ × ExtTuple × ExtTuple =>
        extToTuple (loop p.1 (extOfTuple p.2.1) (extOfTuple p.2.2)))
      (encProd encNat (encProd encExtTuple encExtTuple)) encExtTuple)
    (henc : ComputableInPolyTime (fun t => enc (extOfTuple t)) encExtTuple encNat) :
    ComputableInPolyTime
      (fun (_, a, x) =>
        Cslib.BitString.lowBits 256 (enc (loop (a % ell25519) z0 (dec (ofBits x)))))
      (encProd encUnit (encProd encNat encBits)) encBits := by
  have hpair := ComputableInPolyTime.snd encUnit (encProd encNat encBits)
  have hx := hdec.comp (ComputableInPolyTime.bitsToNat.comp hpair.snd')
  have harg := (pt_mod_const ell25519 hpair.fst').prod
    ((ComputableInPolyTime.const (encOut := encExtTuple) (extToTuple z0)).prod hx)
  have hval : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => enc (loop (p.2.1 % ell25519) z0 (dec (ofBits p.2.2))))
      (encProd encUnit (encProd encNat encBits)) encNat :=
    (henc.comp (hloop.comp harg)).of_enc_eq fun p =>
      congrArg (fun E => encNat (enc E))
        ((congrArg₂ (loop (p.2.1 % ell25519))
          (extOfTuple_extToTuple _).symm (extOfTuple_extToTuple _).symm).trans
          (extOfTuple_extToTuple _).symm)
  exact (ComputableInPolyTime.bitsLow (.const (encOut := encUnary) 256) hval).of_enc_eq
    fun ⟨_, _, _⟩ => rfl

/-- `smulBits` is computable in polynomial time. -/
theorem computableInPolyTime_smulBits :
    ComputableInPolyTime smulBits (encProd encUnit (encProd encNat encBits)) encBits :=
  polyTime_smulBits_aux decodeToExt encodeExtNat (extScalarMulLoop 253) extZero
    computableInPolyTime_decodeToExtTuple (computableInPolyTime_extScalarMulLoopTuple 253)
    computableInPolyTime_encodeExtTuple

end PolyTime

end Cslib.Crypto.Ristretto255

namespace Cslib.Crypto

open Ristretto255 Turing.MultiTapeTM

/-- The `ristretto255` prime-order group instantiated as a `PrimeOrderGroupFamily`
([deValenceGriggTankersleyValsorda2023], Section 4). -/
@[expose] def ristretto255GroupFamily : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := Ed25519.ell25519
  prime_order _ := Ed25519.ell25519_prime
  Carrier _ := RistrettoPoint
  generator _ := generator
  card_carrier _ := natCard_ristrettoPoint
  generator_ne_zero _ := generator_ne_zero
  encode _ := encodeBits
  encode_injective _ := encodeBits_injective
  add := addBits
  add_encode _ := addBits_encodeBits
  smul := smulBits
  smul_encode _ := smulBits_encodeBits
  computableInPolyTime_order := ComputableInPolyTime.const Ed25519.ell25519
  computableInPolyTime_generator := ComputableInPolyTime.const (encodeBits generator)
  computableInPolyTime_add := computableInPolyTime_addBits
  computableInPolyTime_smul := computableInPolyTime_smulBits

/-- The `ristretto255` prime-order group instantiated as a `DecodablePrimeOrderGroupFamily`
([deValenceGriggTankersleyValsorda2023], Section 4). -/
@[expose] def ristretto255DecodableGroupFamily : DecodablePrimeOrderGroupFamily where
  toPrimeOrderGroupFamily := ristretto255GroupFamily
  decode _ := decodeBits
  decode_encode _ := decodeBits_encodeBits
  encode_eq_of_decode_eq_some := encodeBits_eq_of_decodeBits_eq_some
  computableInPolyTime_isElem :=
    computableInPolyTime_isElemBits.of_enc_eq fun p =>
      congrArg encBool (isSome_decodeBits_eq_isElemBits p)

end Cslib.Crypto
