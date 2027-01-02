/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Real-to-Complex Embedding for Finite Matrices

Provides the entrywise real-to-complex `ℝ`-`StarAlgHom` embedding
`ofRealStarAlgHom : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ` together with transport lemmas for
Hermiticity, positive semidefiniteness, trace, continuous functional calculus (`cfc`), and
`NormedSpace.exp`.

## Main definitions

* `Cslib.ForMathlib.Matrix.ofRealStarAlgHom`: entrywise embedding
  `Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ`.

## Main results

* `Cslib.ForMathlib.Matrix.ofRealStarAlgHom_eq_map`,
  `Cslib.ForMathlib.Matrix.ofRealStarAlgHom_apply`: defining equations for `ofRealStarAlgHom`.
* `Cslib.ForMathlib.Matrix.ofRealStarAlgHom_isHermitian`: real symmetric matrices embed as complex
  Hermitian matrices.
* `Cslib.ForMathlib.Matrix.ofRealStarAlgHom_posSemidef`: real positive semidefinite matrices embed
  as complex positive semidefinite matrices.
* `Cslib.ForMathlib.Matrix.ofRealStarAlgHom_trace`: `ofRealStarAlgHom` commutes with
  `Matrix.trace`.
* `Cslib.ForMathlib.Matrix.ofRealStarAlgHom_cfc`: `ofRealStarAlgHom` commutes with `cfc` on real
  symmetric matrices.
* `Cslib.ForMathlib.Matrix.ofRealStarAlgHom_exp`: `ofRealStarAlgHom` commutes with
  `NormedSpace.exp` on real symmetric matrices.

## Attribution

Shared matrix transport layer extracted from `TraceExpConcavity.lean` (Karn Seth) and
`PsdFactorizationScaling.lean` (Samuel Schlesinger).
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Cslib.ForMathlib.Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise real-to-complex embedding `Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ`. -/
def ofRealStarAlgHom : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ :=
  { Complex.ofRealHom.mapMatrix with
    commutes' := fun _ => Matrix.ext fun i j => by
      by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h]
    map_star' := fun _ => Matrix.ext fun _ _ => by simp [Matrix.star_eq_conjTranspose] }

/-- `ofRealStarAlgHom` acts entrywise by `Complex.ofReal`. -/
@[scoped grind =]
theorem ofRealStarAlgHom_eq_map (A : Matrix ι ι ℝ) :
    ofRealStarAlgHom A = A.map Complex.ofReal := by rfl

/-- Entrywise formula for `ofRealStarAlgHom`. -/
@[simp, scoped grind =]
theorem ofRealStarAlgHom_apply (A : Matrix ι ι ℝ) (i j : ι) :
    ofRealStarAlgHom A i j = (A i j : ℂ) := by rfl

/-- `ofRealStarAlgHom` preserves Hermiticity (real symmetry to complex Hermiticity). -/
theorem ofRealStarAlgHom_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (ofRealStarAlgHom A).IsHermitian :=
  (map_star ofRealStarAlgHom A).symm.trans (congrArg ofRealStarAlgHom hA)

/-- `ofRealStarAlgHom` preserves positive semidefiniteness. -/
theorem ofRealStarAlgHom_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (ofRealStarAlgHom A).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hB, map_mul, map_star]
  exact posSemidef_conjTranspose_mul_self _

/-- `ofRealStarAlgHom` commutes with `Matrix.trace`. -/
@[simp, scoped grind =]
theorem ofRealStarAlgHom_trace (A : Matrix ι ι ℝ) :
    (ofRealStarAlgHom A).trace = (A.trace : ℂ) := by
  simp [ofRealStarAlgHom, Matrix.trace]

/-- `ofRealStarAlgHom` commutes with continuous functional calculus on real symmetric matrices. -/
theorem ofRealStarAlgHom_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ofRealStarAlgHom (cfc f A) = cfc f (ofRealStarAlgHom A) :=
  StarAlgHom.map_cfc ofRealStarAlgHom f A (continuousOn_spectrum_matrix A f)
    ofRealStarAlgHom.toLinearMap.continuous_of_finiteDimensional hA (hA.isSelfAdjoint.map _)

/-- `ofRealStarAlgHom` commutes with `NormedSpace.exp` on real symmetric matrices. -/
theorem ofRealStarAlgHom_exp {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ofRealStarAlgHom (NormedSpace.exp A) = NormedSpace.exp (ofRealStarAlgHom A) := by
  rw [← CFC.real_exp_eq_normedSpace_exp (a := A) hA.isSelfAdjoint,
    ← CFC.real_exp_eq_normedSpace_exp (a := ofRealStarAlgHom A)
      (ofRealStarAlgHom_isHermitian hA).isSelfAdjoint,
    ofRealStarAlgHom_cfc hA]

end Cslib.ForMathlib.Matrix
