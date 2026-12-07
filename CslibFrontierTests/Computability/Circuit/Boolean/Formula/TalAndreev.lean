/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalAndreev
import Mathlib.Tactic.NormNum

/-!
# Client tests and boundary witnesses for `TalAndreev`

Strict-module client tests exercising the public API of
`CslibFrontier.Computability.Circuit.Boolean.Formula.TalAndreev`:

* `sum_fourierCoeff_bitVal_sq_gt_le_formulaSize` on a 3-bit function with `formulaSize ≤ 3`;
* `one_div_four_pow_le_sum_fourierCoeff_sq_of_totalDegree_eq` at `d = 2` and a concrete degree-2
  function (`x 0 && x 1`) attaining weight `≥ 1 / 16`;
* `rpProb_totalDegree_eq_le_formulaSize` at `p = 1 / 8`, `d = 2`, and boundary `p = 0`;
* `mem_blockFreeSet_iff`, `expect_blockRestrict_base_pow_totalDegree_le_formulaSize`, and
  `exists_blockRestrict_sum_pow_totalDegree_le` (including the `β = 0` boundary);
* `exists_readOnce_macroTree_of_leafSize` at `s = 1` on a 3-leaf `DMFormula`;
* `card_filter_macroTree_degree_le_lt` on a concrete 2-leaf `PosFormula`;
* `andreev_mul_le_formulaSize` and `formulaSize_andreev_div_ge_pow_three_div_log_pow_four`.
-/

public section

namespace CslibFrontierTests.TalAndreev

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Formula.Hastad
open Finset
open scoped BigOperators

/-- Concrete exponential Fourier tail bound on a 3-variable function. -/
theorem witness_fourierTail_formulaSize (f : BooleanFunction 3) (m : ℕ) :
    ∑ S : Finset (Fin 3) with m < #S, fourierCoeff (fun x => bitVal ℝ (f x)) S ^ 2 ≤
      2 * (1 / 2 : ℝ) ^ (m / (40 * (Nat.sqrt (formulaSize f) + 1))) :=
  sum_fourierCoeff_bitVal_sq_gt_le_formulaSize f m

/-- Concrete top-degree Fourier granularity witness at degree 2 (weight `≥ 1 / 16`). -/
theorem witness_granularity_and2 (g : BooleanFunction 3)
    (hdeg : totalDegree (fun x => bitVal ℝ (g x)) = 2) :
    (1 / 16 : ℝ) ≤
      ∑ S : Finset (Fin 3) with 2 ≤ #S, fourierCoeff (fun x => bitVal ℝ (g x)) S ^ 2 := by
  have h := one_div_four_pow_le_sum_fourierCoeff_sq_of_totalDegree_eq g (by decide) hdeg
  norm_num at h
  exact h

/-- Concrete Tal spectral switching bound at `p = 1 / 8`, `d = 2`. -/
theorem witness_rpProb_switching {n : ℕ} (f : BooleanFunction n) :
    rpProb (1 / 8 : ℝ) (univ.filter fun ρ : PartialAssignment (Fin n) =>
      totalDegree (fun x => bitVal ℝ (f (ρ.fill x))) = 2) ≤
      3 * (80 * ((Nat.sqrt (formulaSize f) + 1 : ℕ) : ℝ)) ^ 2 := by
  have h := rpProb_totalDegree_eq_le_formulaSize f (p := 1 / 8) (by norm_num) (by norm_num)
    (d := 2) (by decide)
  have hmul : (640 : ℝ) * (1 / 8 : ℝ) = 80 := by norm_num
  rwa [hmul] at h

/-- Boundary witness at `p = 0`: every `d ≥ 1` degree event has `R_0`-probability `≤ 0`. -/
theorem witness_rpProb_zero {n : ℕ} (f : BooleanFunction n) :
    rpProb 0 (univ.filter fun ρ : PartialAssignment (Fin n) =>
      totalDegree (fun x => bitVal ℝ (f (ρ.fill x))) = 1) ≤ 0 := by
  have h := rpProb_totalDegree_eq_le_formulaSize f (p := 0) le_rfl zero_le_one (d := 1) le_rfl
  simpa using h

/-- Concrete membership check for `blockFreeSet` on `2` blocks of size `3`. -/
theorem witness_mem_blockFreeSet :
    let t : Fin 2 → Fin 3 := ![1, 2]
    finProdFinEquiv ((0 : Fin 2), (1 : Fin 3)) ∈ blockFreeSet t ∧
      finProdFinEquiv ((0 : Fin 2), (0 : Fin 3)) ∉ blockFreeSet t := by
  intro t
  rw [mem_blockFreeSet_iff, mem_blockFreeSet_iff]
  simp [t]

/-- Boundary witness for `expect_blockRestrict_base_pow_totalDegree_le_formulaSize` at `β = 0`. -/
theorem witness_blockRestrict_base_zero {b : ℕ} (f : BooleanFunction (b * 1)) :
    𝔼 t : Fin b → Fin 1, 𝔼 z : BitString (b * 1),
        (0 : ℝ) ^ totalDegree (fun y : BitString (b * 1) =>
          bitVal ℝ (f ((blockFreeSet t).piecewise y z))) ≤ 4 :=
  expect_blockRestrict_base_pow_totalDegree_le_formulaSize (b := b) (m := 1) le_rfl le_rfl f
    (by norm_num)

/-- Concrete simultaneous block-restriction switching instantiation. -/
theorem witness_blockRestrict_sum {K b m s : ℕ} (hm : 1 ≤ m)
    (g : Fin K → BooleanFunction (b * m)) (hg : ∀ i : Fin K, formulaSize (g i) ≤ 2 * s)
    (hsmall : (640 * ((Nat.sqrt (2 * s) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) / (m : ℝ) ≤ 1 / 2) :
    ∃ (t : Fin b → Fin m) (z : BitString (b * m)),
      ∑ i : Fin K, (b + 1) ^
        totalDegree (fun y : BitString (b * m) =>
          bitVal ℝ (g i ((blockFreeSet t).piecewise y z))) ≤ 4 * K :=
  exists_blockRestrict_sum_pow_totalDegree_le hm g hg hsmall

/-- Concrete read-once macro-tree decomposition at `s = 1` on a 3-leaf `DMFormula`. -/
theorem witness_readOnce_macroTree :
    let F : DMFormula 3 := .and (.lit 0 false) (.or (.lit 1 false) (.lit 2 true))
    ∃ (K : ℕ) (T : PosFormula K) (comp : Fin K → DMFormula 3),
      T.IsReadOnce ∧
      (∀ i : Fin K, (comp i).leafSize ≤ 2) ∧
      (∀ x : BitString 3, T.eval (fun i => (comp i).eval x) = F.eval x) ∧
      K ≤ 10 := by
  intro F
  obtain ⟨K, T, comp, hro, hsz, hev, hK⟩ := exists_readOnce_macroTree_of_leafSize (s := 1) le_rfl F
  refine ⟨K, T, comp, hro, hsz, hev, ?_⟩
  simp only [F, DMFormula.leafSize_and, DMFormula.leafSize_or, DMFormula.leafSize_lit] at hK
  omega

/-- Concrete macro-tree counting witness on a 2-leaf conjunction with budget `R = 2`. -/
theorem witness_card_macroTree :
    #{f : BooleanFunction 2 | ∃ g : Fin 2 → BooleanFunction 2,
        (∀ x : BitString 2, (PosFormula.and (.var 0) (.var 1)).eval (fun i => g i x) = f x) ∧
        ∑ i : Fin 2, (2 + 1) ^ totalDegree (fun x => bitVal ℝ (g i x)) ≤ 2} < 128 := by
  simpa using card_filter_macroTree_degree_le_lt (b := 2) (K := 2) (R := 2) (by decide)
    (.and (.var 0) (.var 1))

/-- Concrete finite `(b, m, s)` Tal–Andreev bound instantiation at `b = 4`, `s = 1`, `m = 12800`,
forcing `formulaSize (andreev 4 12800) ≥ 1`. -/
theorem witness_andreev_finite :
    1 ≤ formulaSize (andreev 4 12800) := by
  have h := andreev_mul_le_formulaSize (b := 4) (m := 12800) (s := 1) (by decide) (by decide) le_rfl
    (by
      have hsq : Nat.sqrt 2 = 1 :=
        le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.2 (by decide))) (Nat.le_sqrt.2 (by decide))
      rw [show 2 * 1 = 2 by rfl, hsq]
      norm_num)
  norm_num at h
  omega

/-- Unconditional `Ω(N ^ 3 / log ^ 4 N)` De Morgan formula lower bound for Andreev's function. -/
theorem witness_andreev_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
      c * ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 3 /
          Real.log ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ 4 ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) :=
  formulaSize_andreev_div_ge_pow_three_div_log_pow_four

end CslibFrontierTests.TalAndreev
