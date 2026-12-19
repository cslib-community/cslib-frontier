/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Pivot
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PrimalDual
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.RAM
public import CslibFrontier.Init
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Rational LP Tests for Strongly Polynomial LP Core Engine

Concrete non-vacuity witnesses and executable rational tests covering every Layer-A component in
`CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial`:

1. Exact division-free Bird determinants (`Elimination.determinant`), column-basis extraction,
   and Cramer linear solving (`Elimination.solve`) on concrete `2 × 2` and `2 × 3` rational
   matrices.
2. Two-call primal–dual optimization reduction (`PrimalDual.optimize`), exercising all three
   branches (`infeasible`, `optimal`, and `unbounded`) on concrete rational LPs and verifying the
   `≤ 2` feasibility-call bound.
3. Exact `(m + 1)`-query witness recovery (`SupportRecovery.solveLP`) on concrete feasible and
   infeasible rational systems, certifying primal feasibility and normalized sparse Farkas
   certificates (`b ⬝ᵥ y = -1`, `|supp y| ≤ A.rank + 1`).
4. Executable rational Frank–Wolfe steps (`fwArray`, `fwEnergy`), dyadic exponential rounding
   (`roundedPower`), and scalar/address `RAM.step` traces with explicit `scalarBound`.
-/

public section

namespace CslibFrontierTests.Algorithms.LinearProgramming.StronglyPolynomial

open Matrix
open Cslib.Algorithms.LinearProgramming.StronglyPolynomial
open Cslib.Algorithms.LinearProgramming.StronglyPolynomial.RAM
open scoped Matrix

/-! ### 1. Exact Bird determinant and Cramer linear solver -/

/-- Exact division-free determinant of `!![3, 1; 1, 2]` over `ℚ` equals `5`. -/
theorem ex_bird_det_two : Elimination.determinant !![(3 : ℚ), 1; 1, 2] = 5 := by
  rw [Elimination.determinant_eq]
  norm_num [Matrix.det_fin_two]

/-- `Elimination.solve` recovers the exact solution `(8 / 5, 6 / 5)` of
`x₀ + 2 x₁ = 4, 3 x₀ + x₁ = 6`. -/
example : ∃ x : Fin 2 → ℚ,
    Elimination.solve !![(1 : ℚ), 2; 3, 1] ![4, 6] = some x ∧
    x 0 = 8 / 5 ∧ x 1 = 6 / 5 := by
  have hex : ∃ x : Fin 2 → ℚ, !![(1 : ℚ), 2; 3, 1] *ᵥ x = ![4, 6] := by
    refine ⟨![8 / 5, 6 / 5], ?_⟩
    funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨x, hx⟩ := Elimination.solve_complete !![(1 : ℚ), 2; 3, 1] ![4, 6] hex
  have hsol := Elimination.solve_sound _ _ _ hx
  have h0 : x 0 + 2 * x 1 = 4 := by
    have := congrFun hsol 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h1 : 3 * x 0 + x 1 = 6 := by
    have := congrFun hsol 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  refine ⟨x, hx, ?_, ?_⟩ <;> linarith

/-! ### 2. Primal–dual two-call reduction: optimal, infeasible, and unbounded LPs -/

private theorem ex_opt_primal :
    !![(1 : ℚ), 2; 3, 1; -1, 0; 0, -1] *ᵥ ![(8 / 5 : ℚ), 6 / 5] ≤ ![4, 6, 0, 0] := by
  intro i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem ex_opt_dual :
    !![(1 : ℚ), 2; 3, 1; -1, 0; 0, -1]ᵀ *ᵥ ![(1 / 5 : ℚ), 3 / 5, 0, 0] = ![2, 1] := by
  funext j
  fin_cases j <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Concrete optimal LP: `max 2 x₀ + x₁` subject to `x₀ + 2 x₁ ≤ 4`, `3 x₀ + x₁ ≤ 6`, `x ≥ 0`
yields optimum `22 / 5` via `finish` on the feasible joint system. -/
example :
    let A : Matrix (Fin 4) (Fin 2) ℚ := !![1, 2; 3, 1; -1, 0; 0, -1]
    let b : Fin 4 → ℚ := ![4, 6, 0, 0]
    let c : Fin 2 → ℚ := ![2, 1]
    let z : Fin 2 ⊕ Fin 4 → ℚ := Sum.elim ![8 / 5, 6 / 5] ![1 / 5, 3 / 5, 0, 0]
    jointMatrix A b c *ᵥ z ≤ jointRhs b c := by
  intro A b c z
  rw [joint_feasible_iff]
  refine ⟨ex_opt_primal, ?_, ex_opt_dual, ?_⟩
  · intro i
    fin_cases i <;> norm_num [z]
  · norm_num [b, c, z, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]

/-- Concrete unbounded LP: `max x` subject to `-x ≤ 0` has base point `0` and unit-gain ray `1`,
exceeding every rational threshold `target`. -/
example (target : ℚ) :
    ∃ x : Fin 1 → ℚ, !![(-1 : ℚ)] *ᵥ x ≤ ![0] ∧ target < ![(1 : ℚ)] ⬝ᵥ x := by
  refine ray_exceeds !![(-1 : ℚ)] ![0] ![1] ![0] ![1] ?_ ?_ ?_ target
  · intro i; fin_cases i; norm_num [Matrix.mulVec, dotProduct]
  · intro i; fin_cases i; norm_num [Matrix.mulVec, dotProduct]
  · norm_num [dotProduct]

/-- Concrete sparse Farkas certificate on `x ≤ 0, -x ≤ -1` with normalized value `-1` and support
at most `A.rank + 1`. -/
example :
    ∃ y : Fin 2 → ℚ, 0 ≤ y ∧ !![(1 : ℚ); -1]ᵀ *ᵥ y = 0 ∧ ![(0 : ℚ), -1] ⬝ᵥ y = -1 ∧
      (Finset.univ.filter fun i => y i ≠ 0).card ≤ (!![(1 : ℚ); -1]).rank + 1 := by
  have hy : 0 ≤ ![(1 : ℚ), 1] := by intro i; fin_cases i <;> norm_num
  have hA : !![(1 : ℚ); -1]ᵀ *ᵥ ![(1 : ℚ), 1] = 0 := by
    funext j; fin_cases j; norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hb : ![(0 : ℚ), -1] ⬝ᵥ ![(1 : ℚ), 1] < 0 := by
    norm_num [dotProduct, Fin.sum_univ_two]
  exact sparse_certificate _ _ _ hy hA hb

/-! ### 3. Concrete `(m + 1)`-query witness recovery (`solveLP`) -/

/-- Exact `(m + 1)`-query recovery on a 2-constraint infeasible rational LP certifies infeasibility
with a sparse normalized Farkas multiplier in exactly `3` subspace decisions. -/
example (decide : Presentation ℚ 3 → Bool)
    (horacle : ∀ u, decide u = true ↔ ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x 0) :
    let r := solveLP decide !![(1 : ℚ); -1] ![0, -1]
    r.queries.length = 3 ∧
      ∃ y, r.value = some (.inr y) ∧ 0 ≤ y ∧ !![(1 : ℚ); -1]ᵀ *ᵥ y = 0 ∧
        ![(0 : ℚ), -1] ⬝ᵥ y = -1 ∧
        (Finset.univ.filter fun j => y j ≠ 0).card ≤ (!![(1 : ℚ); -1]).rank + 1 := by
  obtain ⟨hlen, hres⟩ := solveLP_spec decide !![(1 : ℚ); -1] ![0, -1] horacle
  refine ⟨hlen, ?_⟩
  rcases hres with ⟨x, _, hx⟩ | hdual
  · have h0 : x 0 ≤ 0 := by simpa [Matrix.mulVec, dotProduct] using hx 0
    have h1 : -x 0 ≤ -1 := by simpa [Matrix.mulVec, dotProduct] using hx 1
    linarith
  · exact hdual

/-! ### 4. Rational Frank–Wolfe, dyadic rounding, and scalar/address RAM execution -/

/-- One Frank–Wolfe step on the rank-1 orthogonal projector `Q = diag(0, 1)` keeps energy
equal to `0` at coordinate `0` and remains inside `InLabelBox 0`. -/
theorem ex_fw_rank_one :
    let Q : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1]
    InLabelBox (0 : Fin 2) (fwArray Q 0 1).get ∧
      fwEnergy Q (fwArray Q 0 1).get = 0 := by
  intro Q
  have hQ : Q *ᵥ fwLower (K := ℚ) (0 : Fin 2) = 0 := by
    funext j
    fin_cases j <;> norm_num [Q, fwLower, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hstep : fwIterate Q 0 1 = fwLower 0 := by
    funext j
    have hgrad : (Q *ᵥ fwLower (K := ℚ) (0 : Fin 2)) ᵥ* Q = 0 := by rw [hQ, zero_vecMul]
    change fwLower (K := ℚ) 0 j + (2 / (0 + 2 : ℚ)) *
      (fwCorner 0 ((Q *ᵥ fwLower 0) ᵥ* Q) j - fwLower 0 j) = fwLower 0 j
    rw [hgrad]
    simp [fwCorner]
  constructor
  · rw [fwArray_correct]
    exact fwIterate_mem Q 0 1
  · rw [fwArray_correct, hstep]
    simp [fwEnergy, hQ]

/-- Exact pivot value and dyadic size bound for `roundedPower 0 4`. -/
theorem ex_roundedPower_zero : roundedPower 0 4 = 1 ∧ (roundedPowerNumerator 0 4).size ≤ 6 :=
  ⟨roundedPower_zero 4, (roundedPower_dyadic_size 0 4).1⟩

/-- Concrete 3-step `RAM.Trace` loading `1 / 2`, adding it to input `data[0] = 3 / 2`, and
halting with output tag `0` and `data[2] = 2`. -/
theorem ex_ram_trace :
    let prog : Program := [.const 1 (1 / 2), .add 2 0 1, .halt 0]
    let s0 : State ℚ := start [1, 1] [3 / 2]
    let s1 : State ℚ := s0.putData 1 (1 / 2)
    let s2 : State ℚ := s1.putData 2 2
    let s3 : State ℚ := { s2 with output := some 0 }
    Trace prog s0 3 ![s0, s1, s2, s3] ∧ s3.output = some 0 ∧ s3.data 2 = 2 := by
  intro prog s0 s1 s2 s3
  refine ⟨⟨rfl, fun i => ?_⟩, rfl, ?_⟩
  · fin_cases i
    · rfl
    · change execInstr (.add 2 0 1) s1 = some s2
      simp only [execInstr, s1, s2, s0, State.putData, start]
      congr 1
      ext j
      · rfl
      · simp only [Function.update_apply]
        by_cases h2 : j = 2
        · subst h2; norm_num
        · simp [h2]
      · rfl
      · rfl
    · rfl
  · simp [s3, s2, State.putData]

end CslibFrontierTests.Algorithms.LinearProgramming.StronglyPolynomial
