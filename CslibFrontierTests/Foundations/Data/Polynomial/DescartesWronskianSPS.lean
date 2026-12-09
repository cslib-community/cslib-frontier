/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Polynomial.DescartesWronskianSPS

/-!
# Checked instances for `DescartesWronskianSPS`

Concrete non-vacuity witnesses for
`CslibFrontier.Foundations.Data.Polynomial.DescartesWronskianSPS`:

* Concrete Koiran–Portier–Tavenas Wronskian–Rolle witness on `F = ![1, X]` (nonvanishing prefix
  Wronskians `1` and `1`), giving `posRootsCard (c₀ + c₁ X) ≤ 1` for every nontrivial linear
  combination.
* High-power `k = 2, u = 2, r = 3` Koiran–Portier–Tavenas Wronskian–Rolle witnesses
  `(1 + X + X ^ 2) ^ 100 - (1 + 2 * X + 3 * X ^ 5) ^ 100` (beating expanded Descartes
  `2 * 2 * 3 ^ 100 - 1`) and `(1 + X + X ^ 2) ^ 1000 - (1 + 2 * X + 3 * X ^ 5) ^ 1000` (beating
  both degree `5000` and expanded Descartes with the same exponent-independent bound `1959`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DescartesWronskianSPS

open Polynomial Polynomial.SPS

/-! ### Non-vacuity witness 1: Direct KPT Wronskian–Rolle bound on `![1, X]` -/

/-- Direct concrete witness of the KPT Wronskian–Rolle bound on `F = ![1, X]`: both prefix
Wronskians equal `1`, so any nontrivial linear combination `c₀ + c₁ X` has at most `1` positive
real root. -/
theorem kpt_wronskian_linear_witness (c₀ c₁ : ℝ) (hc : c₀ ≠ 0 ∨ c₁ ≠ 0) :
    posRootsCard (C c₀ * (1 : ℝ[X]) + C c₁ * X) ≤ 1 := by
  let F : Fin 2 → ℝ[X] := ![1, X]
  let c : Fin 2 → ℝ := ![c₀, c₁]
  have hW0 : prefixWronskian F 0 = 1 := by
    simp [prefixWronskian, polyWronskian, Derivation.wronskian, Derivation.wronskianMatrix, F]
  have hW1 : prefixWronskian F 1 = 1 := by
    simp [prefixWronskian, polyWronskian, Derivation.wronskian, Derivation.wronskianMatrix,
      Matrix.det_fin_two, F]
  have hW : ∀ s : Fin 2, prefixWronskian F s ≠ 0 := by
    intro s; fin_cases s <;> simp [hW0, hW1]
  have hc' : ∃ i : Fin 2, c i ≠ 0 := by
    rcases hc with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  have hbound := posRootsCard_linearComb_le_of_wronskian F c hW hc'
  have hsum : ∑ i : Fin 2, C (c i) * F i = C c₀ * (1 : ℝ[X]) + C c₁ * X := by
    simp [Fin.sum_univ_two, F, c]
  have h1_zero : posRootsCard 1 = 0 := by
    have hempty : posRoots (1 : ℝ[X]) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
        have h := ((mem_posRoots one_ne_zero).1 hx).2
        simp at h
    exact congrArg Finset.card hempty
  have hWroots : ∑ s : Fin 2, posRootsCard (prefixWronskian F s) = 0 := by
    rw [Fin.sum_univ_two, hW0, hW1, h1_zero, add_zero]
  rw [hsum, hWroots] at hbound
  exact hbound

/-! ### Non-vacuity witness 2: High-power `k = 2, u = 2, r = 3` bounded-factor bound -/

private lemma support_card_one_add_X_add_X_sq :
    (1 + X + X ^ 2 : ℝ[X]).support.card ≤ 3 := by
  have hsub : (1 + X + X ^ 2 : ℝ[X]).support ⊆ {0, 1, 2} := by
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hn
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · simp [h1]
      · by_cases h2 : n = 2
        · simp [h2]
        · exfalso
          rw [ite_eq_right h0, ite_eq_right (Ne.symm h1), ite_eq_right h2] at hn
          norm_num at hn
  exact (Finset.card_le_card hsub).trans (by decide)

private lemma support_card_one_add_twoX_add_threeX5 :
    (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]).support.card ≤ 3 := by
  have hsub : (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]).support ⊆ {0, 1, 5} := by
    intro n hn
    rw [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hn
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · simp [h1]
      · by_cases h5 : n = 5
        · simp [h5]
        · exfalso
          rw [ite_eq_right h0, ite_eq_right (Ne.symm h1), ite_eq_right h5] at hn
          norm_num at hn
  exact (Finset.card_le_card hsub).trans (by decide)

/-- Uniform exponent-independent KPT real-root bound `≤ 1959` for
`(1 + X + X ^ 2) ^ e - (1 + 2 * X + 3 * X ^ 5) ^ e` for every `e ≥ 1`. -/
theorem highPower_k2_u2_r3_realRoots_le (e : ℕ) (he : 1 ≤ e) :
    realRootsCard ((1 + X + X ^ 2 : ℝ[X]) ^ e - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ e) ≤
      1959 := by
  let h : Fin 2 → ℝ[X] := ![1 + X + X ^ 2, 1 + C 2 * X + C 3 * X ^ 5]
  let α : Fin 2 → Fin 2 → ℕ := ![![e, 0], ![0, e]]
  let c : Fin 2 → ℝ := ![1, -1]
  have hh : ∀ ν : Fin 2, (h ν).support.card ≤ 3 := by
    intro ν
    fin_cases ν
    · exact support_card_one_add_X_add_X_sq
    · exact support_card_one_add_twoX_add_threeX5
  have heq : (∑ i : Fin 2, C (c i) * ∏ ν : Fin 2, h ν ^ α i ν) =
      (1 + X + X ^ 2 : ℝ[X]) ^ e - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ e := by
    simp [Fin.sum_univ_two, Fin.prod_univ_two, h, α, c, sub_eq_add_neg]
  have hne : (1 + X + X ^ 2 : ℝ[X]) ^ e - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ e ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : ℝ[X] => p.eval 1) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
      one_pow, mul_one] at hev
    have hlt : (3 : ℝ) ^ e < (6 : ℝ) ^ e :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have hnorm : (1 + 1 + 1 : ℝ) ^ e - (1 + 2 + 3 : ℝ) ^ e = (3 : ℝ) ^ e - (6 : ℝ) ^ e := by
      norm_num
    linarith
  have hbound : realRootsCard (∑ i : Fin 2, C (c i) * ∏ ν : Fin 2, h ν ^ α i ν) ≤
      boundedFactorRealBound 2 2 3 :=
    realRoots_le_of_boundedDistinctSparseFactors h hh α c (heq.symm ▸ hne)
  rw [heq] at hbound
  have hval : boundedFactorRealBound 2 2 3 = 1959 := by decide
  exact hval ▸ hbound

/-- Explicit `e = 100` witness `(1 + X + X ^ 2) ^ 100 - (1 + 2 * X + 3 * X ^ 5) ^ 100`:
Wronskian–Rolle bounds distinct real roots by `1959`, beating expanded Descartes
`2 * 2 * 3 ^ 100 - 1`. -/
theorem highPower_100_beats_descartes :
    realRootsCard
        ((1 + X + X ^ 2 : ℝ[X]) ^ 100 - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ 100) ≤ 1959 ∧
      1959 < 2 * 2 * 3 ^ 100 - 1 :=
  ⟨highPower_k2_u2_r3_realRoots_le 100 (by decide), by decide⟩

/-- Explicit `e = 1000` witness: the exact same Wronskian–Rolle bound `1959` beats both naive
degree (`5000`) and expanded Descartes (`2 * 2 * 3 ^ 1000 - 1`). -/
theorem highPower_1000_beats_degree_and_descartes :
    realRootsCard
        ((1 + X + X ^ 2 : ℝ[X]) ^ 1000 - (1 + C 2 * X + C 3 * X ^ 5 : ℝ[X]) ^ 1000) ≤ 1959 ∧
      1959 < 5 * 1000 :=
  ⟨highPower_k2_u2_r3_realRoots_le 1000 (by decide), by decide⟩

end CslibFrontierTests.DescartesWronskianSPS
