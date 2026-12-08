/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Compound
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GoldenThompson

/-!
# Ordinary-Import Tests for Compound Matrices and the Golden–Thompson Inequality

Checks a concrete asymmetric `2 × 2` minor entry of `Matrix.compoundMatrix 2` on a non-diagonal
`3 × 3` matrix, and smoke-checks `Matrix.trace_exp_add_le_trace_exp_mul_exp` and
`Matrix.l2_opNorm_exp_add_le_l2_opNorm_exp_mul_exp` on the noncommuting Hermitian Pauli matrices
`σ_z` and `σ_x`.
-/

set_option linter.privateModule false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.GoldenThompson

/-- Helper proving `ofFinEmbEquiv.symm ⟨{a, b}, _⟩` enumerates `{a, b}` as `![a, b]` for `a < b`. -/
private theorem coe_ofFinEmbEquiv_symm_pair {a b : Fin 3} (hab : a < b)
    (hc : ({a, b} : Finset (Fin 3)).card = 2) :
    (Set.powersetCard.ofFinEmbEquiv.symm ⟨{a, b}, hc⟩ : Fin 2 → Fin 3) = ![a, b] := by
  have hf : StrictMono (![a, b] : Fin 2 → Fin 3) := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp_all
  let e : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![a, b] hf
  have hS : (⟨{a, b}, hc⟩ : Set.powersetCard (Fin 3) 2) = Set.powersetCard.ofFinEmbEquiv e := by
    apply Subtype.ext
    ext x
    simp [e, Set.powersetCard.ofFinEmbEquiv, Fin.exists_fin_two, eq_comm]
  rw [hS, Equiv.symm_apply_apply]
  rfl

/-- Concrete `compoundMatrix 2` boundary check on a non-diagonal `3 × 3` integer matrix: the
`({0, 2}, {1, 2})` minor of `!![1, 2, 3; 0, 4, 5; 7, 8, 9]` is `2 * 9 - 3 * 8 = -6`. -/
example :
    let M : Matrix (Fin 3) (Fin 3) ℤ := !![1, 2, 3; 0, 4, 5; 7, 8, 9]
    let S : Set.powersetCard (Fin 3) 2 :=
      ⟨{0, 2}, show ({0, 2} : Finset (Fin 3)).card = 2 by decide⟩
    let T : Set.powersetCard (Fin 3) 2 :=
      ⟨{1, 2}, show ({1, 2} : Finset (Fin 3)).card = 2 by decide⟩
    M.compoundMatrix 2 S T = -6 := by
  intro M S T
  rw [compoundMatrix, coe_ofFinEmbEquiv_symm_pair (by decide) _,
    coe_ofFinEmbEquiv_symm_pair (by decide) _, det_fin_two]
  simp [M]

/-- Noncommuting Hermitian Pauli matrices `σ_z` and `σ_x`: verifies `σ_z * σ_x ≠ σ_x * σ_z` and
instantiates the Golden–Thompson trace and spectral-norm inequalities. -/
private def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private theorem isHermitian_pauliZ : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]

private theorem isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

private theorem pauliZ_mul_pauliX_ne : pauliZ * pauliX ≠ pauliX * pauliZ := fun h => by
  have h01 := congrFun (congrFun h 0) 1
  simp [pauliZ, pauliX] at h01
  norm_num at h01

example :
    pauliZ * pauliX ≠ pauliX * pauliZ ∧
      (NormedSpace.exp (pauliZ + pauliX)).trace.re ≤
        (NormedSpace.exp pauliZ * NormedSpace.exp pauliX).trace.re ∧
      ‖NormedSpace.exp (pauliZ + pauliX)‖ ≤
        ‖NormedSpace.exp pauliZ * NormedSpace.exp pauliX‖ :=
  ⟨pauliZ_mul_pauliX_ne,
    trace_exp_add_le_trace_exp_mul_exp isHermitian_pauliZ isHermitian_pauliX,
    l2_opNorm_exp_add_le_l2_opNorm_exp_mul_exp isHermitian_pauliZ isHermitian_pauliX⟩

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.GoldenThompson
