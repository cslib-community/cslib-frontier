/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.Approximation.Hastad.LinearTest
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Counterexample to the printed Corollary 19.13 of Arora and Barak (Exercise 19.2).

The table `nae` on three bits is `true` (sign `-1`) exactly at `000` and `111`. Its sign is
`1/2 - (χ₀₁ + χ₀₂ + χ₁₂) / 2` (`fourierCoeff_nae`). At noise rate `ρ = 1/4` the linearity test
accepts it with probability `1/2 + 1/64` (`linearProb_nae`), so `δ = 1/64`. For every `k ≥ 2` the
unweighted low-degree cubic sum is `-1/4` (`sum_lowDegree_cube_nae`), below `2δ - ε = -7/32` at
`ε = 1/4`. The printed cutoff `ln (1/ε) / (2ρ) = 2 ln 4` exceeds `2`, so every admissible `k` is a
counterexample. -/

set_option linter.privateModule false

namespace CslibFrontierTests.LinearTestLowDegree

open Finset Cslib.BitString Cslib.PCP.Hastad

private def nae (g : Fin 3 → Bool) : Bool := g 0 == g 1 && g 1 == g 2

private theorem signVal_nae (x : Fin 3 → Bool) :
    signVal (nae x) = 1 / 2 - 1 / 2 * chi ℝ {0, 1} x - 1 / 2 * chi ℝ {0, 2} x -
      1 / 2 * chi ℝ {1, 2} x := by
  simp only [chi_eq_prod_signVal, prod_pair (show (0 : Fin 3) ≠ 1 by decide),
    prod_pair (show (0 : Fin 3) ≠ 2 by decide), prod_pair (show (1 : Fin 3) ≠ 2 by decide), nae]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num [signVal]

private theorem fourierCoeff_nae (T : Finset (Fin 3)) :
    fourierCoeff (fun g => signVal (nae g)) T =
      (if T = ∅ then 1 / 2 else 0) - 1 / 2 * (if {0, 1} = T then 1 else 0) -
        1 / 2 * (if {0, 2} = T then 1 else 0) - 1 / 2 * (if {1, 2} = T then 1 else 0) := by
  simp only [signVal_nae]
  rw [fourierCoeff_sub, fourierCoeff_sub, fourierCoeff_sub, fourierCoeff_const,
    fourierCoeff_const_mul, fourierCoeff_const_mul, fourierCoeff_const_mul, fourierCoeff_chi,
    fourierCoeff_chi, fourierCoeff_chi]

private theorem univ_finset_fin_three : (univ : Finset (Finset (Fin 3))) =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
  decide

private theorem linearProb_nae : linearProb id (1 / 4) nae nae = 1 / 2 + 1 / 64 := by
  rw [linearProb_eq_add_linearCorr, linearCorr_id_eq_sum, univ_finset_fin_three]
  simp (disch := decide) only [sum_insert, sum_singleton, fourierCoeff_nae]
  simp (config := { decide := true })
  norm_num

private theorem sum_lowDegree_cube_nae {k : ℕ} (hk : 2 ≤ k) :
    ∑ T ∈ univ.filter (fun T : Finset (Fin 3) => #T ≤ k),
      fourierCoeff (fun g => signVal (nae g)) T ^ 3 = -1 / 4 := by
  rw [sum_filter, univ_finset_fin_three]
  simp (disch := decide) only [sum_insert, sum_singleton, fourierCoeff_nae]
  simp (config := { decide := true })
  simp only [hk, ite_true]
  norm_num

/-- **The printed Corollary 19.13 is false** [Arora and Barak, draft 2007-01-08, p. 393/409].
Its hypotheses hold for `nae` with `ρ = ε = 1/4` and `δ = 1/64 > 0`, yet for every `k` at or
above the cutoff `ln (1/ε) / (2ρ)`, the unweighted sum `∑_{#T ≤ k} F̂(T) ^ 3` is below `2δ - ε`. -/
example : ∃ (A : (Fin 3 → Bool) → Bool) (ρ ε δ : ℝ), 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < ε ∧ ε < 1 ∧
    0 < δ ∧ 1 / 2 + δ ≤ linearProb id ρ A A ∧
    ∀ k : ℕ, Real.log (1 / ε) / (2 * ρ) ≤ k →
      ∑ T ∈ univ.filter (fun T : Finset (Fin 3) => #T ≤ k),
        fourierCoeff (fun g => signVal (A g)) T ^ 3 < 2 * δ - ε := by
  refine ⟨nae, 1 / 4, 1 / 4, 1 / 64, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, linearProb_nae.ge, fun k hk => ?_⟩
  have hlog : 1 < Real.log 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 (Real.exp_one_lt_d9.trans (by norm_num))
  have hk2 : 2 ≤ k := by
    have : (2 : ℝ) < k := by
      have h4 : Real.log (1 / (1 / 4 : ℝ)) / (2 * (1 / 4)) = 2 * Real.log 4 := by norm_num; ring
      linarith
    exact_mod_cast this.le
  rw [sum_lowDegree_cube_nae hk2]
  norm_num

end CslibFrontierTests.LinearTestLowDegree
