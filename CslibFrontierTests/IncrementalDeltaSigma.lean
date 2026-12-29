/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Electrical.IncrementalDeltaSigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic -- shake: keep (instance for `fin_cases`)
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the accuracy of incremental delta-sigma converters

The hypotheses of the accuracy bounds hold on runs that exist: the ideal first-order modulator for
every constant input within the reference, and a second-order modulator with input zero.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.IncrementalDeltaSigma

open Finset Cslib.Electrical.IncrementalDeltaSigma

/-! ### First order -/

/-- The integrator of the ideal first-order modulator with constant input `u`. -/
noncomputable def ideal (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ideal u n + u - if 0 ≤ ideal u n then 1 else -1

/-- Without disturbances the mean of the bits is within `2 / N` of every input within the
reference. -/
example {u : ℝ} (hu : |u| ≤ 1) {N : ℕ} (hN : N ≠ 0) :
    |(∑ n ∈ range N, if 0 ≤ ideal u n then (1 : ℝ) else -1) / N - u| ≤ 2 / N := by
  have hv : ∀ n < N, |ideal u (n + 1) - (ideal u n + u - if 0 ≤ ideal u n then 1 else -1)| ≤ 0 :=
    fun n _ => by simp [ideal]
  have hy : ∀ n < N, Decides 0 (ideal u n) (if 0 ≤ ideal u n then 1 else -1) := fun n _ => by
    by_cases h : 0 ≤ ideal u n
    · exact Or.inl ⟨by simp [h], by linarith⟩
    · exact Or.inr ⟨by simp [h], by linarith⟩
  have hV := abs_integrator_le (U := 1) (by norm_num) (by norm_num [ideal]) (fun _ _ => hu) hy hv
  have h := abs_mean_sub_mean_le (ρ := 0) (by simp [ideal]) hV hv
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hN'] at h
  exact h.trans_eq (by ring)

/-- With a disturbance of 1 % and a comparator uncertainty of 2 %, for an input that varies. -/
example {u v y : ℕ → ℝ} (h0 : v 0 = 0) (hu : ∀ n, |u n| ≤ 9 / 10)
    (hy : ∀ n, Decides (1 / 50) (v n) (y n))
    (hv : ∀ n, |v (n + 1) - (v n + u n - y n)| ≤ 1 / 100) :
    |(∑ n ∈ range 1000, y n) / 1000 - (∑ n ∈ range 1000, u n) / 1000| ≤ 3 / 250 := by
  have hV := abs_integrator_le (N := 1000) (by norm_num) (by rw [h0]; norm_num) (fun n _ => hu n)
    (fun n _ => hy n) fun n _ => hv n
  have h := abs_mean_sub_mean_le (ρ := 0) (by simp [h0]) hV fun n _ => hv n
  norm_num at h ⊢
  linarith

/-! ### Second order -/

/-- The first integrator of a second-order modulator with gains `b = c = 1 / 2` and `a = 1`, for the
input zero: a run of period four. -/
noncomputable def first (n : ℕ) : ℝ := ![0, -1 / 2, 0, 1 / 2] (Fin.ofNat 4 n)

/-- The second integrator of the same run. -/
noncomputable def second (n : ℕ) : ℝ := ![0, -1, -1 / 4, 3 / 4] (Fin.ofNat 4 n)

/-- The bits of the same run. -/
noncomputable def bits (n : ℕ) : ℝ := ![1, -1, -1, 1] (Fin.ofNat 4 n)

theorem ofNat_succ (n : ℕ) : Fin.ofNat 4 (n + 1) = Fin.ofNat 4 n + 1 := by
  ext
  simp [Fin.val_add]

/-- The bits are the decisions of an ideal comparator on the second integrator. -/
example (n : ℕ) : Decides 0 (second n) (bits n) := by
  unfold second bits
  generalize Fin.ofNat 4 n = i
  fin_cases i <;> norm_num [Decides]

/-- The second integrator stays within `1`, so the estimate of the input zero is within
`4 / N.choose 2`. -/
example {N : ℕ} (hN : 2 ≤ N) : |estimate (1 / 2 * (1 / 2)) 1 bits N| ≤ 4 / N.choose 2 := by
  have h := abs_estimate_sub_rampMean_le (u := fun _ => 0) (y := bits) (z := first) (w := second)
    (a := 1) (b := 1 / 2) (c := 1 / 2) (ρ₁ := 0) (ρ₂ := 0) (e₁ := 0) (e₂ := 0) (W := 1) (N := N)
    (by norm_num) (by simp [first]) (by simp [second])
    (fun n _ => by
      unfold first bits
      rw [ofNat_succ]
      generalize Fin.ofNat 4 n = i
      fin_cases i <;> norm_num [Fin.add_def])
    (fun n _ => by
      unfold first second bits
      rw [ofNat_succ]
      generalize Fin.ofNat 4 n = i
      fin_cases i <;> norm_num [Fin.add_def])
    (by
      unfold second
      generalize Fin.ofNat 4 N = i
      fin_cases i <;> norm_num [abs_le])
  rw [rampMean_const 0 hN, sub_zero] at h
  refine h.trans_eq ?_
  norm_num [abs_of_pos, div_eq_mul_inv, mul_comm]

end CslibFrontierTests.IncrementalDeltaSigma
