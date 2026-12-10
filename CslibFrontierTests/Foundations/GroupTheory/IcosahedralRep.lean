/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.GroupTheory.IcosahedralRep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `CslibFrontier.Foundations.GroupTheory.IcosahedralRep`

Concrete checks on the generators `p2Alt`, `p3Alt`, `p5Alt`, the algebraic representation
`icosahedralRepQPhi`, the real orthogonal representation `icosahedralRep`, and the transported
representation `GF4.icosahedralRepSL2`.
-/

public section

namespace CslibFrontierTests.IcosahedralRep

open Cslib Matrix

-- The canonical generators of `A₅` have orders 2, 3, and 5 and satisfy
-- `p2Alt * p5Alt = p5Alt⁴ * p2Alt`.
example : p2Alt ^ 2 = 1 ∧ p3Alt ^ 3 = 1 ∧ p5Alt ^ 5 = 1 ∧ p2Alt * p5Alt = p5Alt ^ 4 * p2Alt := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    · simp only [Subgroup.coe_pow, Subgroup.coe_mul, Subgroup.coe_one,
        p2Alt_val, p3Alt_val, p5Alt_val]
      exact Equiv.Perm.ext fun i => by fin_cases i <;> decide

-- Traces of the `ℚ(φ)` matrices on `p2Alt`, `p3Alt`, and `p5Alt`.
example : (icosahedralRepQPhi p2Alt).val.trace = -1 ∧ (icosahedralRepQPhi p3Alt).val.trace = 0 ∧
    (icosahedralRepQPhi p5Alt).val.trace = ⟨0, 1⟩ := by
  rw [icosahedralRepQPhi_p2Alt, icosahedralRepQPhi_p3Alt, icosahedralRepQPhi_p5Alt]
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.trace, Fin.sum_univ_three]
  · simp [Matrix.trace, Fin.sum_univ_three]
  · apply QuadraticAlgebra.ext <;> (simp [Matrix.trace, Fin.sum_univ_three]; norm_num)

-- Real orthogonality, non-scalarity on nontrivial elements, and involution trace `-1`.
example : (icosahedralRep p5Alt).valᵀ * (icosahedralRep p5Alt).val = 1 ∧
    (icosahedralRep p5Alt).val ≠ (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (icosahedralRep (p5Alt * p2Alt * p5Alt⁻¹)).val.trace = -1 := by
  refine ⟨icosahedralRep_orthogonal p5Alt, icosahedralRep_not_scalar ?_ 1, ?_⟩
  · intro h
    have h0 : p5Alt.val 0 = (1 : Equiv.Perm (Fin 5)) 0 := by rw [h]; rfl
    rw [p5Alt_val] at h0
    exact absurd h0 (by decide)
  · refine trace_icosahedralRep_of_involution ?_ ?_
    · intro h
      have h0 : (p5Alt * p2Alt * p5Alt⁻¹ : alternatingGroup (Fin 5)).val 0 =
          (1 : Equiv.Perm (Fin 5)) 0 := by rw [h]; rfl
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, p2Alt_val, p5Alt_val] at h0
      exact absurd h0 (by decide)
    · apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, p2Alt_val, p5Alt_val]
      exact Equiv.Perm.ext fun i => by fin_cases i <;> decide

-- Transported `SL₂(𝔽₄)` representation: orthogonality, non-scalarity on `sigmaSL2`, and `T₀` trace.
example : (GF4.icosahedralRepSL2 GF4.sigmaSL2).valᵀ * (GF4.icosahedralRepSL2 GF4.sigmaSL2).val = 1 ∧
    (GF4.icosahedralRepSL2 GF4.sigmaSL2).val ≠ (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (GF4.icosahedralRepSL2 GF4.involutionT0).val.trace = -1 :=
  ⟨GF4.icosahedralRepSL2_orthogonal _,
   GF4.icosahedralRepSL2_not_scalar (by decide) 2,
   GF4.trace_icosahedralRepSL2_involutionT0⟩

end CslibFrontierTests.IcosahedralRep
