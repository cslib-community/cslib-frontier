/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Tests for finite-field depth-3 circuit lower bounds

Concrete instantiations over `ZMod 2` and `ZMod 3`, boundary checks, `MOD_3` and
`DepthThreeCircuit` evaluations, `SPCircuit` product-depth-1 collapse, `dualSymmPoly` permutation
invariance and determinant/permanent projections, and non-vacuity checks (`detFamily ∈ VP` vs. no
polynomially bounded depth-3 circuits over finite fields) for
`CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeFiniteField`.
-/

public section

namespace CslibFrontierTests.DepthThreeFiniteField

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Concrete `DepthThreeCircuit` and `SPCircuit` evaluations over `ZMod 2` -/

/-- A single depth-3 product term `(x₀ + x₁) * (x₀ + 1)` over `ZMod 2`. -/
@[expose] def sampleTerm : DepthThreeTerm (ZMod 2) (Fin 2) where
  fanIn := 2
  term := ⟨![![1, 1], ![1, 0]], ![0, 1]⟩

/-- A single-term depth-3 circuit computing `(x₀ + x₁) * (x₀ + 1)` over `ZMod 2`. -/
@[expose] def sampleCircuit : DepthThreeCircuit (ZMod 2) (Fin 2) where
  terms := [sampleTerm]

/-- Boundary check: empty depth-3 circuit has zero top fan-in and zero total size. -/
@[expose] def emptyCircuit : DepthThreeCircuit (ZMod 2) (Fin 2) where
  terms := []

example : emptyCircuit.topFanIn = 0 := rfl
example : emptyCircuit.totalSize = 0 := rfl
example : sampleCircuit.topFanIn = 1 := rfl
example : sampleCircuit.totalSize = 3 := rfl
example : sampleCircuit.topFanIn ≤ sampleCircuit.totalSize := sampleCircuit.topFanIn_le_totalSize

theorem eval_sampleCircuit (x : Fin 2 → ZMod 2) :
    eval x sampleCircuit.polynomial = (x 0 + x 1) * (x 0 + 1) := by
  simp [sampleCircuit, DepthThreeCircuit.polynomial, sampleTerm, DepthThreeTerm.polynomial,
    Cslib.Circuits.DepthThree.Term.polynomial, Fin.prod_univ_two, Fin.sum_univ_two]

example : eval ![0, 0] sampleCircuit.polynomial = 0 := by rw [eval_sampleCircuit]; decide
example : eval ![0, 1] sampleCircuit.polynomial = 1 := by rw [eval_sampleCircuit]; decide
example : eval ![1, 0] sampleCircuit.polynomial = 0 := by rw [eval_sampleCircuit]; decide

/-- Concrete `SPFormula` computing `x₀ * x₁ + 1` over `ZMod 2`. -/
private noncomputable def sampleFormula : SPFormula (ZMod 2) 2 :=
  .add ![1, 1] ![.mul ![.input 0, .input 1], .const 1]

/-- Concrete `SPCircuit` of `productDepth ≤ 1` computing `x₀ * x₁ + 1` over `ZMod 2`. -/
noncomputable def sampleSP : SPCircuit (ZMod 2) 2 :=
  sampleFormula.toCircuit

theorem productDepth_sampleSP_le : sampleSP.productDepth ≤ 1 := by
  refine (SPCircuit.productDepth_toCircuit_le sampleFormula).trans_eq ?_
  simp [sampleFormula, Fin.univ_succ]

example : ∃ D : DepthThreeCircuit (ZMod 2) (Fin 2),
    D.topFanIn ≤ sampleSP.size + 1 ∧ D.polynomial = sampleSP.polynomial :=
  sampleSP.exists_depthThreeCircuit_of_productDepth_le_one productDepth_sampleSP_le

/-! ### Rank-splitting and projection pullback witnesses -/

example : ∃ (E : Finset (Fin 2 → ZMod 2)) (Q : MvPolynomial (Fin 2) (ZMod 2)),
    E.card * (Fintype.card (ZMod 2)) ^ 2 ≤
      sampleCircuit.topFanIn * (Fintype.card (ZMod 2) - 1) ^ 2 *
        (Fintype.card (ZMod 2)) ^ (Fintype.card (Fin 2)) ∧
    Q.totalDegree ≤ (2 - 1) * (Fintype.card (ZMod 2) - 1) ∧
    ∀ x, x ∉ E → eval x Q = eval x sampleCircuit.polynomial :=
  sampleCircuit.exists_lowDegree_approx 2

example (ρ : Fin 2 → Fin 1 ⊕ ZMod 2) :
    (sampleCircuit.compProjection ρ).topFanIn = 1 :=
  sampleCircuit.topFanIn_compProjection ρ

/-! ### Concrete `MOD_3` evaluation over `ZMod 2` -/

example : eval (![0, 0, 0] : Fin 3 → ZMod 2) (modThree (ZMod 2) 3) = 0 := by
  rw [eval_modThree_of_card_eq_two (ZMod.card 2) 3]
  decide

example : eval (![1, 0, 1] : Fin 3 → ZMod 2) (modThree (ZMod 2) 3) = 1 := by
  rw [eval_modThree_of_card_eq_two (ZMod.card 2) 3]
  decide

example : eval (![1, 1, 1] : Fin 3 → ZMod 2) (modThree (ZMod 2) 3) = 0 := by
  rw [eval_modThree_of_card_eq_two (ZMod.card 2) 3]
  decide

/-! ### Dual symmetric polynomial symmetry and projections over `ZMod 2` -/

example (σ : Equiv.Perm (Fin 3)) (y : Fin 3 → ZMod 2) (z : ZMod 2) :
    eval (Fin.snoc (y ∘ σ) z) (dualSymmPoly (ZMod 2) 3) =
      eval (Fin.snoc y z) (dualSymmPoly (ZMod 2) 3) :=
  eval_dualSymmPoly_perm_invariant (ZMod 2) 3 σ y z

example : IsProjection (dualSymmPoly (ZMod 2) 1) (genericMatrix (ZMod 2) 81).det :=
  isProjection_dualSymmPoly_det (ZMod 2) (by rw [ZMod.card]; decide)

example : IsProjection (dualSymmPoly (ZMod 2) 1) (genericMatrix (ZMod 2) 81).permanent :=
  isProjection_dualSymmPoly_permanent (ZMod 2) (by rw [ZMod.card]; decide)

/-! ### Concrete `VP` vs. depth-3 separation instantiations over `ZMod 2` and `ZMod 3` -/

example : detFamily (ZMod 2) ∈ VP (ZMod 2) ∧
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ D : DepthThreeCircuit (ZMod 2) (Fin (N * N)),
        D.topFanIn ≤ B N ∧ ∀ x : Fin (N * N) → ZMod 2,
          eval x D.polynomial = eval x ((detFamily (ZMod 2)).poly N) :=
  ⟨detFamily_mem_VP, DepthThreeCircuit.not_polynomiallyBounded_det (ZMod 2)⟩

example : detFamily (ZMod 3) ∈ VP (ZMod 3) ∧
    ¬ ∃ B : ℕ → ℕ, Cslib.PolynomiallyBounded B ∧
      ∀ N, ∃ C : SPCircuit (ZMod 3) (N * N),
        C.productDepth ≤ 1 ∧ C.size ≤ B N ∧ ∀ x : Fin (N * N) → ZMod 3,
          eval x C.polynomial = eval x ((detFamily (ZMod 3)).poly N) :=
  ⟨detFamily_mem_VP, SPCircuit.not_polynomiallyBounded_det_productDepth_le_one (ZMod 3)⟩

example : ∃ α : ℝ, 0 < α ∧ ∀ (D : ∀ N, DepthThreeCircuit (ZMod 2) (Fin (N * N))),
    (∀ N x, eval x (D N).polynomial = eval x ((permFamily (ZMod 2)).poly N)) →
    ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (α * (N : ℝ)) < ((D N).topFanIn : ℝ) :=
  DepthThreeCircuit.eventually_exp_lt_topFanIn_permanent (ZMod 2)

end CslibFrontierTests.DepthThreeFiniteField
