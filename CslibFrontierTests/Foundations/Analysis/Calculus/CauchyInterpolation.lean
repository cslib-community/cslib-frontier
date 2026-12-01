/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Calculus.CauchyInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ordinary-Import Tests for Cauchy Remainder Theorem for Lagrange Interpolation

Exercises the public module interface of
`CslibFrontier.Foundations.Analysis.Calculus.CauchyInterpolation` under ordinary `module` imports
(without `import all`) on concrete instances and boundary cases:

* `exists_iteratedDeriv_eq_zero_of_zeros`: strictly interior zeros for order `1` (`n = 0`) and
  order `2` (`n = 1`) on `t ↦ t * (t - 1) * (t - 2)`.
* `exists_sub_interpolate_eq_iteratedDeriv`: the `d = 0` single-node boundary at both a node point
  (`x = 0`) and an off-node point (`x = 1`).
* `abs_sub_interpolate_expSum_le`: the `d = 0` boundary and `d = 1` case on `cos θ = Re (e^{i θ})`.
-/

public section

namespace Cslib.Analysis.Tests

open Cslib.Analysis
open scoped Polynomial

/-- Order-1 iterated Rolle's theorem yields a strictly interior zero in `(0, 1)` for
`g(t) = t (t - 1)`. -/
theorem iteratedRolle_quad_strict_interior :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 1,
      iteratedDeriv 1 (fun t : ℝ => t * (t - 1)) ξ = 0 := by
  let t : Fin 2 → ℝ := ![0, 1]
  have ht : StrictMono t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hg : ContDiff ℝ (0 + 1 : ℕ) (fun x : ℝ => x * (x - 1)) :=
    contDiff_id.mul (contDiff_id.sub contDiff_const)
  have hz : ∀ i : Fin 2, t i * (t i - 1) = 0 := by
    intro i
    fin_cases i <;> simp [t]
  simpa [t] using exists_iteratedDeriv_eq_zero_of_zeros hg ht hz

/-- Order-2 iterated Rolle's theorem yields a strictly interior zero in `(0, 2)` for
`g(t) = t (t - 1) (t - 2)`. -/
theorem iteratedRolle_cubic_strict_interior :
    ∃ ξ ∈ Set.Ioo (0 : ℝ) 2,
      iteratedDeriv 2 (fun t : ℝ => t * (t - 1) * (t - 2)) ξ = 0 := by
  let t : Fin 3 → ℝ := ![0, 1, 2]
  have ht : StrictMono t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hg : ContDiff ℝ (1 + 1 : ℕ) (fun x : ℝ => x * (x - 1) * (x - 2)) :=
    (contDiff_id.mul (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const)
  have hz : ∀ i : Fin 3, t i * (t i - 1) * (t i - 2) = 0 := by
    intro i
    fin_cases i <;> simp [t]
  simpa [t] using exists_iteratedDeriv_eq_zero_of_zeros hg ht hz

/-- Single-node (`d = 0`) Cauchy interpolation remainder at the node point `x = 0`. -/
theorem cauchyRemainder_single_node_at_node :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 0,
      (0 : ℝ) ^ 2 -
        (Lagrange.interpolate Finset.univ (fun _ : Fin 1 => (0 : ℝ))
          (fun i => ((fun _ : Fin 1 => (0 : ℝ)) i) ^ 2)).eval 0 =
        (iteratedDeriv 1 (fun x : ℝ => x ^ 2) ξ / ((1 : ℕ).factorial : ℝ)) *
          ∏ i : Fin 1, ((0 : ℝ) - (fun _ : Fin 1 => (0 : ℝ)) i) := by
  let nodes : Fin 1 → ℝ := fun _ => 0
  have hnodes : StrictMono nodes := fun i j hij => by
    fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  have hf : ContDiff ℝ (0 + 1 : ℕ) (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
  obtain ⟨ξ, hξ, hrem⟩ := exists_sub_interpolate_eq_iteratedDeriv hf hnodes 0
  exact ⟨ξ, by simpa [nodes] using hξ, hrem⟩

/-- Single-node (`d = 0`) Cauchy interpolation remainder on `x ↦ x ^ 2` at an off-node point. -/
theorem cauchyRemainder_single_node_sq :
    ∃ ξ ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℝ) ^ 2 -
        (Lagrange.interpolate Finset.univ (fun _ : Fin 1 => (0 : ℝ))
          (fun i => ((fun _ : Fin 1 => (0 : ℝ)) i) ^ 2)).eval 1 =
        (iteratedDeriv 1 (fun x : ℝ => x ^ 2) ξ / ((1 : ℕ).factorial : ℝ)) *
          ∏ i : Fin 1, ((1 : ℝ) - (fun _ : Fin 1 => (0 : ℝ)) i) := by
  let nodes : Fin 1 → ℝ := fun _ => 0
  have hnodes : StrictMono nodes := fun i j hij => by
    fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  have hf : ContDiff ℝ (0 + 1 : ℕ) (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
  simpa [nodes] using exists_sub_interpolate_eq_iteratedDeriv hf hnodes 1

/-- Degree-`0` boundary of `abs_sub_interpolate_expSum_le` on `cos θ = Re (exp (i θ))`. -/
theorem expSum_interp_deg_zero :
    ∃ p : ℝ[X], p.natDegree ≤ 0 ∧
      p.eval 2 = (∑ _r ∈ ({()} : Finset Unit),
        (1 : ℂ) * Complex.exp (Complex.I * (((1 : ℝ) * 2 : ℝ) : ℂ))).re ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        |(∑ _r ∈ ({()} : Finset Unit),
            (1 : ℂ) * Complex.exp (Complex.I * (((1 : ℝ) * θ : ℝ) : ℂ))).re - p.eval θ| ≤
          (∑ _r ∈ ({()} : Finset Unit), ‖(1 : ℂ)‖ * |(1 : ℝ)| ^ (0 + 1)) * 2 /
            ((0 + 1).factorial : ℝ) :=
  abs_sub_interpolate_expSum_le ({()} : Finset Unit) (fun _ => 1) (fun _ => 1) 0 (by norm_num)

/-- Degree-`1` instance of `abs_sub_interpolate_expSum_le` on `cos θ = Re (exp (i θ))`. -/
theorem expSum_interp_deg_one :
    ∃ p : ℝ[X], p.natDegree ≤ 1 ∧
      p.eval 2 = (∑ _r ∈ ({()} : Finset Unit),
        (1 : ℂ) * Complex.exp (Complex.I * (((1 : ℝ) * 2 : ℝ) : ℂ))).re ∧
      ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        |(∑ _r ∈ ({()} : Finset Unit),
            (1 : ℂ) * Complex.exp (Complex.I * (((1 : ℝ) * θ : ℝ) : ℂ))).re - p.eval θ| ≤
          (∑ _r ∈ ({()} : Finset Unit), ‖(1 : ℂ)‖ * |(1 : ℝ)| ^ (1 + 1)) * 2 /
            ((1 + 1).factorial : ℝ) :=
  abs_sub_interpolate_expSum_le ({()} : Finset Unit) (fun _ => 1) (fun _ => 1) 1 (by norm_num)

end Cslib.Analysis.Tests
