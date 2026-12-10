/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Code.MRRW2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Hahn polynomials, Johnson-scheme Delsarte LP, and the second MRRW bound

Client-side `module` tests checking public API visibility, concrete Hahn polynomial evaluations and
smallest-root bounds, tight constant-weight Delsarte LP and finite MRRW2 bounds, and asymptotic
MRRW2 boundary values and strict separation `mrrw2Rate δ < mrrw1Rate δ` (`0 < δ ≤ 1 / 4`).
-/

namespace CslibFrontierTests.Foundations.Data.Code.MRRW2

open Cslib Cslib.Code

/-! ### Concrete Hahn polynomial and smallest-root checks -/

/-- Concrete `(n, w) = (8, 3)` checks:
1. `hahnSmallestRoot 8 3 1 = 15 / 8` and strict interlacing `hahnSmallestRoot 8 3 2 < 15 / 8`.
2. Tight Johnson-scheme Delsarte LP bound for `(n, w, d) = (8, 3, 6)`: choosing `c 0 = 3, c 1 = 5`
   gives `|C| ≤ 8 / 3 < 3` (hence `|C| ≤ 2`) for every constant-weight-`3` code of distance `≥ 6`,
   non-vacuously witnessed by `{11100000, 00011100}` (`|C₀| = 2`).
3. Concrete finite MRRW2 code-size bound for `(n, w, t) = (8, 3, 1)` (`2 * 15 / 8 = 15 / 4 ≤ 4`). -/
example :
    (hahnSmallestRoot 8 3 1 = 15 / 8 ∧ hahnSmallestRoot 8 3 2 < 15 / 8) ∧
    (∀ C : Finset (Fin 8 → Bool), (∀ u ∈ C, BitString.weight u = 3) →
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → 6 ≤ hammingDist u v) → (C.card : ℝ) ≤ 8 / 3) ∧
    (let w0 : Fin 8 → Bool := fun i => i.val < 3
     let w1 : Fin 8 → Bool := fun i => 3 ≤ i.val ∧ i.val < 6
     let C₀ : Finset (Fin 8 → Bool) := {w0, w1}
     C₀.card = 2 ∧ (∀ u ∈ C₀, BitString.weight u = 3) ∧
       (∀ u ∈ C₀, ∀ v ∈ C₀, u ≠ v → 6 ≤ hammingDist u v)) ∧
    (∀ C : Finset (Fin 8 → Bool),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → (4 : ℝ) ≤ (hammingDist x y : ℝ)) →
      (C.card : ℝ) * (Nat.choose 8 3 : ℝ) ≤
        (2 : ℝ) ^ 8 * (4 * (8 : ℝ) * (Nat.choose 8 1 : ℝ))) := by
  have hahnQNorm_eval_n8_w3_k1 (x : ℝ) :
      (hahnQNorm 8 3 1).eval x = 1 - (8 / 15 : ℝ) * x := by
    have hdeg : (hahnQNorm 8 3 1).natDegree = 1 :=
      natDegree_hahnQNorm (n := 8) (w := 3) (k := 1) (by omega) (by omega)
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
    have h0 : (hahnQNorm 8 3 1).eval 0 = 1 := hahnQNorm_eval_zero 8 3 1
    have h1 : (hahnQNorm 8 3 1).eval 1 = 7 / 15 := by
      have he := hahnQNorm_eval_one (n := 8) (w := 3) (k := 1) (by omega) (by omega)
      norm_num at he
      exact he
    have hx := congrArg (fun p : Polynomial ℝ => p.eval x) hlin
    have hc0 : (hahnQNorm 8 3 1).coeff 0 = 1 := by
      have hx0 := congrArg (fun p : Polynomial ℝ => p.eval 0) hlin
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        mul_zero, zero_add] at hx0
      linarith
    have hc1 : (hahnQNorm 8 3 1).coeff 1 = -(8 / 15 : ℝ) := by
      have hx1 := congrArg (fun p : Polynomial ℝ => p.eval 1) hlin
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        mul_one] at hx1
      linarith
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X] at hx
    rw [hc0, hc1] at hx
    linarith
  have hroot : hahnSmallestRoot 8 3 1 = 15 / 8 := by
    have hev := hahnSmallestRoot_eval_eq_zero (n := 8) (w := 3) (k := 1)
      le_rfl (by omega) (by omega)
    rw [hahnQNorm_eval_n8_w3_k1] at hev
    linarith
  refine ⟨⟨hroot, hroot ▸ hahnSmallestRoot_succ_lt (n := 8) (w := 3) (k := 1) le_rfl (by omega)
      (by omega)⟩, fun C hCw hCd => ?_, ?_, fun C hCd => ?_⟩
  · let c : ℕ → ℝ := fun k => match k with | 0 => 3 | 1 => 5 | _ => 0
    let P : Polynomial ℝ := ∑ k ∈ Finset.range 2, Polynomial.C (c k) * hahnQNorm 8 3 k
    have hP0 : P.eval 0 = 8 := by
      simp only [P, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hahnQNorm_eval_zero, mul_one,
        c]
      norm_num
    have hP_eval : ∀ x : ℝ, P.eval x = 8 - (8 / 3 : ℝ) * x := fun x => by
      simp only [P, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hahnQNorm_zero,
        Polynomial.eval_one, hahnQNorm_eval_n8_w3_k1, c]
      ring
    have hlp := cw_bitstring_delsarte_lp_bound (n := 8) (w := 3) (m := 1)
      (by omega) (by omega) C hCw (c := c) (by norm_num [c])
      (fun k _ => by rcases k with _ | _ | k <;> norm_num [c])
      (by rfl)
      (fun u hu v hv huv => by
        rw [hP_eval]
        have hd : 6 / 2 ≤ hammingDist u v / 2 :=
          Nat.div_le_div_right (hCd u hu v hv huv)
        have hdR : (3 : ℝ) ≤ ((hammingDist u v / 2 : ℕ) : ℝ) := by exact_mod_cast hd
        linarith)
    rw [hP0] at hlp
    norm_num [c] at hlp
    exact hlp
  · refine ⟨by decide, fun u hu => ?_, fun u hu v hv huv => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · decide
      · decide
      · exact absurd rfl huv
  · refine mrrw2_code_card_le (n := 8) (w := 3) (t := 1) le_rfl (by omega) (by omega) (by omega) C
      fun x hx y hy hxy => ?_
    linarith [hroot, hCd x hx y hy hxy]

/-- Windowed smallest-root bound at `n = 12, w = 5, t = 3, m = 2`. -/
example : hahnSmallestRoot 12 5 3 ≤ 455 / 36 - 8 * Real.sqrt 20 / 121 := by
  have h := hahnSmallestRoot_le_window (n := 12) (w := 5) (t := 3) (m := 2)
    (by omega) (by omega) (by omega) (by omega)
  norm_num at h ⊢
  linarith

/-! ### Asymptotic MRRW2 boundary values and strict separation checks -/

/-- Boundary values and nonnegativity of `mrrw2Rate`, plus strict separation
`mrrw2Rate (1 / 4) < mrrw1Rate (1 / 4)`. -/
example :
    mrrw2Rate 0 = 1 ∧ mrrw2Rate (1 / 2) = 0 ∧ 0 ≤ mrrw2Rate (1 / 5) ∧
      mrrw2Rate (1 / 4) < mrrw1Rate (1 / 4) :=
  ⟨mrrw2Rate_zero, mrrw2Rate_half, mrrw2Rate_nonneg (by norm_num),
    mrrw2Rate_lt_mrrw1Rate (by norm_num) le_rfl⟩

end CslibFrontierTests.Foundations.Data.Code.MRRW2
