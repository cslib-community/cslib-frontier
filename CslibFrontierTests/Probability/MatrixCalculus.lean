/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.MatrixCalculus

/-!
# Tests for Matrix Functional Calculus and the Gibbs Variational Formula

Concrete `1 × 1` positive witnesses for `gibbs_variational_le` and `gibbs_variational_eq` in
`WithTop ℝ`, together with an `A = 0` boundary counterexample showing that `A.PosDef` cannot be
dropped from `gibbs_variational_eq` once stated with `Cslib.Quantum.relativeEntropy`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Probability.MatrixCalculus

open Cslib.Probability Cslib.Quantum Matrix
open scoped ComplexOrder

/-- Positive `1 × 1` witness for `gibbs_variational_le` and `gibbs_variational_eq`:
at `H = 0`, `A = 1`, `Y = 0` gives `(0 : WithTop ℝ) ≤ (matExp (0 + matLog 1)).trace.re + D(0 ‖ 1)`
and `Y = matExp (0 + matLog 1)` attains equality. -/
example :
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Y : Matrix (Fin 1) (Fin 1) ℂ := matExp (H + matLog A)
    (((0 * H).trace.re + (0 : Matrix (Fin 1) (Fin 1) ℂ).trace.re : ℝ) : WithTop ℝ) ≤
      ((matExp (H + matLog A)).trace.re : WithTop ℝ) + relativeEntropy 0 A ∧
    (((Y * H).trace.re + Y.trace.re : ℝ) : WithTop ℝ) =
      (Y.trace.re : WithTop ℝ) + relativeEntropy Y A := by
  intro H A Y
  exact ⟨gibbs_variational_le Matrix.isHermitian_zero Matrix.PosDef.one Matrix.PosSemidef.zero,
    gibbs_variational_eq Matrix.isHermitian_zero Matrix.PosDef.one⟩

/-- Concrete `A = 0` boundary counterexample for `gibbs_variational_eq`: when `H = 0` and
`A = 0 : Matrix (Fin 1) (Fin 1) ℂ`, `Y = matExp (H + matLog A)` is positive definite, so
`¬ SupportLE Y 0` and `relativeEntropy Y 0 = ⊤`, making the RHS `⊤` while the LHS is finite. -/
example :
    let H : Matrix (Fin 1) (Fin 1) ℂ := 0
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    let Y : Matrix (Fin 1) (Fin 1) ℂ := matExp (H + matLog A)
    ¬ A.PosDef ∧
    (((Y * H).trace.re + Y.trace.re : ℝ) : WithTop ℝ) ≠
      (Y.trace.re : WithTop ℝ) + relativeEntropy Y A := by
  intro H A Y
  have hnotpd : ¬ A.PosDef := by
    intro hpd
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 (x := fun _ : Fin 1 => (1 : ℂ))
      (fun h => one_ne_zero (congrFun h 0))
    simp only [A, Matrix.zero_mulVec, dotProduct_zero, lt_self_iff_false] at hpos
  have hYpd : Y.PosDef := posDef_matExp (Matrix.isHermitian_zero.add (cfc_predicate Real.log A))
  have hnotSupp : ¬ SupportLE Y A := by
    intro hsupp
    have hY0 : Y *ᵥ (fun _ : Fin 1 => (1 : ℂ)) = 0 := hsupp _ (Matrix.zero_mulVec _)
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hYpd).2 (x := fun _ : Fin 1 => (1 : ℂ))
      (fun h => one_ne_zero (congrFun h 0))
    rw [hY0, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨hnotpd, ?_⟩
  rw [relativeEntropy_of_not_supportLE hnotSupp, WithTop.add_top]
  exact WithTop.coe_ne_top

end CslibFrontierTests.Probability.MatrixCalculus
