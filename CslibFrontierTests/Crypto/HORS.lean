/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Primitives.HORS
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for HORS Few-Time Signature Subset-Resilience Core

Executable `decide` checks and `PMF` probability instantiations for
`Cslib.Crypto.Primitives.HORS`:

1. **`t = 8, k = 2, r = 2` (`(ZMod 11)` with injective `fAff`):**
   completeness (`verify_sign`), `revealedIndices H8 ![0, 1] = {0, 1, 2, 3}` of size `4`,
   computable forgery via `forgeOfSubset` on covered message `2` (`H8 2 = ![1, 2]`), `none`
   on uncovered message `3` (`H8 3 = ![2, 4]`), and rejection of a tampered signature coordinate.
2. **With- vs. without-replacement `PMF` bounds (`t = 8`):**
   exact `(4 / 8) ^ 2 = 1 / 4` vs. `Nat.choose 4 2 / Nat.choose 8 2 = 3 / 14 < 1 / 4`, plus the
   `R.card < k` zero-probability boundary (`s = 2, k = 3` gives `0` without replacement vs.
   `1 / 64 > 0` with replacement).
3. **Negative boundaries:**
   exhausted budget `r * k ≥ t` (`t = 4, k = 2, r = 2`, `revealedIndices = univ`) yields
   probability `1` under both sampling models and trivial forgery on every message, while
   non-injective `fSq x = x ^ 2` over `ZMod 11` accepts a distinct signature `σ' ≠ sign sk H m`.
-/

namespace CslibFrontierTests.Crypto.Primitives.HORS

open Cslib.Crypto.Primitives.HORS
open Cslib.Probability
open scoped ENNReal

public section

/-- Injective affine map `x ↦ 2 * x + 1` on `ZMod 11`. -/
@[expose] def fAff (x : ZMod 11) : ZMod 11 := 2 * x + 1

/-- Non-injective squaring map `x ↦ x ^ 2` on `ZMod 11`. -/
@[expose] def fSq (x : ZMod 11) : ZMod 11 := x ^ 2

/-- Sample `8`-slot secret key over `ZMod 11`. -/
@[expose] def sk8 : Fin 8 → ZMod 11 := fun i => (i.val : ZMod 11) + 1

/-- Subset selector for `t = 8, k = 2` over four test messages `Fin 4`: messages `0` and `1`
reveal `{0, 1, 2, 3}`, message `2` lies inside `{0, 1, 2, 3}`, and message `3` touches `4`. -/
@[expose] def H8 : Fin 4 → Fin 2 → Fin 8
  | 0 => ![0, 1]
  | 1 => ![2, 3]
  | 2 => ![1, 2]
  | 3 => ![2, 4]

/-- Executable `decide` tests on `t = 8, k = 2, r = 2`: completeness, revealed-set cardinality `4`,
successful subset-covering forgery on `2`, uncovered rejection on `3`, and tampered rejection. -/
example :
    verify fAff (pkGen fAff sk8) H8 0 (sign sk8 H8 0) ∧
      verify fAff (pkGen fAff sk8) H8 1 (sign sk8 H8 1) ∧
      revealedIndices H8 ![0, 1] = ({0, 1, 2, 3} : Finset (Fin 8)) ∧
      (revealedIndices H8 ![0, 1]).card = 4 ∧
      forgeOfSubset H8 ![0, 1] ![sign sk8 H8 0, sign sk8 H8 1] 2 = some ![sk8 1, sk8 2] ∧
      verify fAff (pkGen fAff sk8) H8 2 ![sk8 1, sk8 2] ∧
      forgeOfSubset H8 ![0, 1] ![sign sk8 H8 0, sign sk8 H8 1] 3 = none ∧
      ¬ verify fAff (pkGen fAff sk8) H8 0 ![0, sk8 1] := by
  decide

/-- Concrete `t = 8, k = 2, r = 2` probability comparison: with-replacement equals `1 / 4`,
without-replacement equals `3 / 14`, and `3 / 14 < 1 / 4`. Also checks the `s < k` boundary
(`s = 2 < 3 = k` gives `0` without replacement and `1 / 64` with replacement). -/
theorem zmod11_t8_probability_comparison :
    (PMF.uniformOfFintype (Fin 2 → Fin 8)).toOuterMeasure
        {h | ∀ i, h i ∈ revealedIndices H8 ![0, 1]} = 1 / 4 ∧
      (PMF.uniformOfFinset ((Finset.univ : Finset (Fin 8)).powersetCard 2)
          (Finset.powersetCard_nonempty.mpr (by decide))).toOuterMeasure
          {S | S ⊆ revealedIndices H8 ![0, 1]} = 3 / 14 ∧
      (3 / 14 : ℝ≥0∞) < 1 / 4 ∧
      (PMF.uniformOfFinset ((Finset.univ : Finset (Fin 8)).powersetCard 3)
          (Finset.powersetCard_nonempty.mpr (by decide))).toOuterMeasure
          {S | S ⊆ revealedIndices H8 (fun _ : Fin 1 => 0)} = 0 ∧
      (PMF.uniformOfFintype (Fin 3 → Fin 8)).toOuterMeasure
          {h | ∀ i, h i ∈ revealedIndices H8 (fun _ : Fin 1 => 0)} = 1 / 64 := by
  have hR4 : (revealedIndices H8 ![0, 1]).card = 4 := by decide
  have hR2 : (revealedIndices H8 (fun _ : Fin 1 => 0)).card = 2 := by decide
  have h42 : Nat.choose 4 2 = 6 := by decide
  have h82 : Nat.choose 8 2 = 28 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [uniformTuple_subset_eq (revealedIndices H8 ![0, 1]), hR4]
    have hhalf : ((4 : ℕ) : ℝ≥0∞) / ((8 : ℕ) : ℝ≥0∞) = 2⁻¹ := by
      rw [Nat.cast_ofNat, Nat.cast_ofNat, ← one_div,
        ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_cast
    rw [hhalf, ← ENNReal.inv_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_cast, one_div]
  · rw [uniformPowerset_subset_eq (by decide : 2 ≤ 8) (revealedIndices H8 ![0, 1]), hR4, h42, h82]
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_cast
  · rw [ENNReal.div_lt_iff (by norm_num) (by norm_num), one_div, mul_comm, ← div_eq_mul_inv,
      ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_cast
  · exact uniformPowerset_subset_eq_zero (by decide : 3 ≤ 8) (by omega)
  · rw [uniformTuple_subset_eq (revealedIndices H8 (fun _ : Fin 1 => 0)), hR2]
    have hqtr : ((2 : ℕ) : ℝ≥0∞) / ((8 : ℕ) : ℝ≥0∞) = 4⁻¹ := by
      rw [Nat.cast_ofNat, Nat.cast_ofNat, ← one_div,
        ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_cast
    rw [hqtr, ← ENNReal.inv_pow, show (4 : ℝ≥0∞) ^ 3 = 64 by norm_cast, one_div]

/-- Exhausted-budget selector for `t = 4, k = 2`: `msgs = ![0, 1]` covers all of `Fin 4`. -/
@[expose] def H4Exhaust : Fin 3 → Fin 2 → Fin 4
  | 0 => ![0, 1]
  | 1 => ![2, 3]
  | 2 => ![3, 0]

/-- Budget-exhaustion boundary (`r * k = 4 = t`): `revealedIndices` covers `Finset.univ`, both
sampling models assign probability `1` to landing inside `revealedIndices`, and `forgeOfSubset`
forges message `2` cleanly. -/
theorem budget_exhausted_trivial_forgery :
    revealedIndices H4Exhaust ![0, 1] = Finset.univ ∧
      (PMF.uniformOfFintype (Fin 2 → Fin 4)).toOuterMeasure
          {h | ∀ i, h i ∈ revealedIndices H4Exhaust ![0, 1]} = 1 ∧
      (PMF.uniformOfFinset ((Finset.univ : Finset (Fin 4)).powersetCard 2)
          (Finset.powersetCard_nonempty.mpr (by decide))).toOuterMeasure
          {S | S ⊆ revealedIndices H4Exhaust ![0, 1]} = 1 ∧
      verify fAff (pkGen fAff ![1, 2, 3, 4]) H4Exhaust 2 ![4, 1] ∧
      forgeOfSubset H4Exhaust ![0, 1]
          ![sign ![1, 2, 3, 4] H4Exhaust 0, sign ![1, 2, 3, 4] H4Exhaust 1] 2 =
        some ![4, 1] := by
  have huniv : revealedIndices H4Exhaust ![0, 1] = Finset.univ := by decide
  have hcard : (revealedIndices H4Exhaust ![0, 1]).card = 4 := by decide
  refine ⟨huniv, ?_, ?_, by decide, by decide⟩
  · rw [uniformTuple_subset_eq (revealedIndices H4Exhaust ![0, 1]), hcard]
    rw [ENNReal.div_self (by norm_num) (by norm_num), one_pow]
  · rw [uniformPowerset_subset_eq (by decide : 2 ≤ 4) (revealedIndices H4Exhaust ![0, 1]), hcard]
    exact ENNReal.div_self (Nat.cast_ne_zero.mpr (by decide)) (ENNReal.natCast_ne_top _)

/-- Non-injective `fSq x = x ^ 2` boundary: `![(-1 : ZMod 11), -2]` differs from `sign sk8 H8 0`
(`![1, 2]`), yet passes verification against `pkGen fSq sk8`. -/
example :
    (![(-1 : ZMod 11), -2] : Fin 2 → ZMod 11) ≠ sign sk8 H8 0 ∧
      verify fSq (pkGen fSq sk8) H8 0 ![(-1 : ZMod 11), -2] := by
  decide

/-- Injectivity converse and `r`-time union-bound instantiation on `(fAff, sk8, H8)`:
under `fAff` and `pkGen fAff sk8` injectivity, no valid signature on uncovered message `3`
can be formed solely from revealed keys `sk8 '' revealedIndices H8 ![0, 1]`. -/
theorem zmod11_injective_and_union_bounds :
    (¬ ∃ σ : Fin 2 → ZMod 11,
        verify fAff (pkGen fAff sk8) H8 3 σ ∧
          ∀ i : Fin 2, ∃ idx ∈ revealedIndices H8 ![0, 1], σ i = sk8 idx) ∧
      (PMF.uniformOfFintype (Fin 2 → Fin 8)).toOuterMeasure
          {h | ∀ i, h i ∈ revealedIndices H8 ![0, 1]} ≤
        (((2 * 2 : ℕ) : ℝ≥0∞) / (8 : ℝ≥0∞)) ^ 2 ∧
      (PMF.uniformOfFinset ((Finset.univ : Finset (Fin 8)).powersetCard 2)
          (Finset.powersetCard_nonempty.mpr (by decide))).toOuterMeasure
          {S | S ⊆ revealedIndices H8 ![0, 1]} ≤
        (Nat.choose (2 * 2) 2 : ℝ≥0∞) / (Nat.choose 8 2 : ℝ≥0∞) := by
  have hfin : ∀ a b : Fin 8, pkGen fAff sk8 a = pkGen fAff sk8 b → a.val = b.val := by
    decide
  have hpk : Function.Injective (pkGen fAff sk8) := fun a b hab => Fin.ext (hfin a b hab)
  refine ⟨?_, uniformTuple_subset_revealedIndices_le H8 ![0, 1],
    uniformPowerset_subset_revealedIndices_le (by decide : 2 ≤ 8) H8 ![0, 1]⟩
  rintro ⟨σ, hver, hrev⟩
  have hcov := subset_of_verify_of_injective_pk hpk hver hrev 1
  revert hcov
  decide

end

end CslibFrontierTests.Crypto.Primitives.HORS
