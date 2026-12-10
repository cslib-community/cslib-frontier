/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.ClosedSubgroup

/-!
# Tests for `CslibFrontier.Foundations.LinearAlgebra.Matrix.ClosedSubgroup`

Concrete checks on `realFrobeniusInner`, `lieAlgebraOrthComplement`, `identityComponent`, and
the Cartan / von Neumann theorems for the full unitary group `⊤` and the trivial subgroup `⊥`.
-/

open Cslib.Matrix.ClosedSubgroup
open scoped Matrix Topology

namespace CslibFrontierTests.MatrixClosedSubgroup

/-- Concrete Frobenius inner product values on `2 × 2` complex matrices, including orthogonality of
two skew-Hermitian matrices. -/
example :
    realFrobeniusInner (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 2 ∧
      realFrobeniusInner !![Complex.I, 0; 0, -Complex.I] !![(0 : ℂ), 1; -1, 0] = 0 := by
  constructor
  · simp [realFrobeniusInner, Matrix.trace]
  · simp [realFrobeniusInner, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- For the full unitary group `⊤ ≤ Matrix.unitaryGroup (Fin 2) ℂ`, every skew-Hermitian matrix
lies in `lieAlgebra`, so `lieAlgebraOrthComplement` is trivial and the quotient by
`identityComponent` is finite. -/
example :
    let G : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) := ⊤
    let hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin 2) ℂ)) := isClosed_univ
    lieAlgebra G hG = skewHermitianSubspace (Fin 2) ∧
      lieAlgebraOrthComplement G hG = ⊥ ∧
      IsOpen (identityComponent G hG : Set G) ∧
      IsClosed (identityComponent G hG : Set G) ∧
      Finite (G ⧸ identityComponent G hG) := by
  intro G hG
  have hlie : lieAlgebra G hG = skewHermitianSubspace (Fin 2) := by
    refine le_antisymm (lieAlgebra_le_skewHermitian G hG) fun A hA => mem_lieAlgebra.mpr fun t => ?_
    have htA : t • A ∈ skewHermitianSubspace (Fin 2) :=
      (skewHermitianSubspace (Fin 2)).smul_mem t hA
    exact ⟨⟨NormedSpace.exp (t • A), exp_mem_unitaryGroup_of_skewHermitian htA⟩, trivial, rfl⟩
  have horth : lieAlgebraOrthComplement G hG = ⊥ := by
    have hinf := lieAlgebra_inf_orthComplement G hG
    rw [hlie, inf_eq_right.mpr (lieAlgebraOrthComplement_le_skewHermitian G hG)] at hinf
    exact hinf
  exact ⟨hlie, horth, identityComponent_isOpen G hG, identityComponent_isClosed G hG,
    finite_quotient_identityComponent G hG⟩

/-- For the discrete closed subgroup `⊥ ≤ Matrix.unitaryGroup (Fin 1) ℂ`, the Lie algebra is
trivial, its orthogonal complement is all of `skewHermitianSubspace (Fin 1)`, and the exponential
neighborhood and compactness theorems instantiate cleanly. -/
example :
    let G : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ) := ⊥
    let hG : IsClosed (G : Set (Matrix.unitaryGroup (Fin 1) ℂ)) := isClosed_singleton
    lieAlgebra G hG = ⊥ ∧
      lieAlgebraOrthComplement G hG = skewHermitianSubspace (Fin 1) ∧
      {g : G | ∃ A ∈ lieAlgebra G hG, g.val.val = NormedSpace.exp A} ∈ nhds (1 : G) ∧
      CompactSpace G ∧
      Finite (G ⧸ identityComponent G hG) := by
  intro G hG
  have hlie : lieAlgebra G hG = ⊥ := by
    rw [eq_bot_iff]
    intro A hA
    rw [Submodule.mem_bot]
    ext a b
    have hconst : ∀ t : ℝ, NormedSpace.exp (t • A) a b = (1 : Matrix (Fin 1) (Fin 1) ℂ) a b := by
      intro t
      obtain ⟨g, hg, hgv⟩ := (mem_lieAlgebra.mp hA) t
      have hg1 : g = 1 := hg
      rw [← hgv, hg1]
      rfl
    have hd1 := hasDerivAt_exp_smul_entry A 0 a b
    simp only [zero_smul, NormedSpace.exp_zero, mul_one] at hd1
    have hfun : (fun t : ℝ => NormedSpace.exp (t • A) a b) =
        fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ) a b := funext hconst
    have hd0 : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A) a b) 0 0 := by
      rw [hfun]
      exact hasDerivAt_const 0 _
    exact hd1.unique hd0
  have horth : lieAlgebraOrthComplement G hG = skewHermitianSubspace (Fin 1) := by
    have hsup := lieAlgebra_sup_orthComplement G hG
    simpa only [hlie, bot_sup_eq] using hsup
  exact ⟨hlie, horth, exp_lieAlgebra_mem_nhds_one G hG, compactSpace_of_isClosed hG,
    finite_quotient_identityComponent G hG⟩

end CslibFrontierTests.MatrixClosedSubgroup
