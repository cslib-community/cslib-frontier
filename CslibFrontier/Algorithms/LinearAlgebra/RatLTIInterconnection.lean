/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate
public import CslibFrontier.Foundations.Analysis.ODE.Interconnection

/-!
# Series and parallel connections of rational LTI models

The executable counterparts of `LTISystem.series` and `LTISystem.parallel` on the rational models
`Cslib.LinearAlgebra.RatLTI` of the impulse-response certificates. `RatLTI.series` and
`RatLTI.parallel` compute the rows of the block realizations, with the products recomputed by the
kernel-reducible `rowsMul`, so that the existing checkers (`EnergyCert`, `DecayCert`, ...) run on
the composite model by `decide +kernel`. The state `Fin (n₁ + n₂)` lists the states of the first
model, then those of the second.

Read over `ℝ` (`RatLTI.toSystem`), the composite is the real interconnection of the real parts,
with its state `Fin n₁ ⊕ Fin n₂` relabelled by `finSumFinEquiv` (`RatLTI.toSystem_series`,
`RatLTI.toSystem_parallel`). Relabelling the state preserves the transfer function and the
response kernel (`LTISystem.transferFunction_reindexState`,
`LTISystem.responseKernel_reindexState`), so a certificate accepted for the composite model is a
statement about the real interconnection.

## Main definitions

* `Cslib.LinearAlgebra.RatLTI.series`, `Cslib.LinearAlgebra.RatLTI.parallel`

## Main results

* `Cslib.LinearAlgebra.RatLTI.toSystem_series`, `Cslib.LinearAlgebra.RatLTI.toSystem_parallel`
-/

public section

open Matrix Mathlib.Tactic.Matrix

namespace Cslib.LinearAlgebra.RatLTI

variable {n₁ n₂ m p q : ℕ}

/-- The **series connection** of rational models, the output of `G₁` driving `G₂`: the rows of
`A = [[A₁, 0], [B₂ C₁, A₂]]`, `B = [[B₁], [B₂ D₁]]`, `C = [D₂ C₁, C₂]` and `D = D₂ D₁`, with the
states of `G₁` first. -/
@[expose] def series (G₁ : RatLTI n₁ m p) (G₂ : RatLTI n₂ p q) : RatLTI (n₁ + n₂) m q where
  A := rowsOfMatrix ((fromBlocks (ofLists n₁ n₁ G₁.A) 0 (ofLists n₂ n₁ (rowsMul n₂ p n₁ G₂.B G₁.C))
    (ofLists n₂ n₂ G₂.A)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
  B := rowsOfMatrix ((fromRows (ofLists n₁ m G₁.B)
    (ofLists n₂ m (rowsMul n₂ p m G₂.B G₁.D))).submatrix finSumFinEquiv.symm id)
  C := rowsOfMatrix ((fromCols (ofLists q n₁ (rowsMul q p n₁ G₂.D G₁.C))
    (ofLists q n₂ G₂.C)).submatrix id finSumFinEquiv.symm)
  D := rowsOfMatrix (ofLists q m (rowsMul q p m G₂.D G₁.D))

/-- The **parallel connection** of rational models with the same input and output: the rows of
`A = [[A₁, 0], [0, A₂]]`, `B = [[B₁], [B₂]]`, `C = [C₁, C₂]` and `D = D₁ + D₂`, with the states of
`G₁` first. -/
@[expose] def parallel (G₁ : RatLTI n₁ m p) (G₂ : RatLTI n₂ m p) : RatLTI (n₁ + n₂) m p where
  A := rowsOfMatrix ((fromBlocks (ofLists n₁ n₁ G₁.A) 0 0
    (ofLists n₂ n₂ G₂.A)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
  B := rowsOfMatrix ((fromRows (ofLists n₁ m G₁.B) (ofLists n₂ m G₂.B)).submatrix
    finSumFinEquiv.symm id)
  C := rowsOfMatrix ((fromCols (ofLists p n₁ G₁.C) (ofLists p n₂ G₂.C)).submatrix id
    finSumFinEquiv.symm)
  D := rowsMap₂ (· + ·) p m G₁.D G₂.D

/-- **The rational series connection computes the real one.** Read over `ℝ`, the series
connection of two rational models is the series connection of their real systems, with the state
`Fin n₁ ⊕ Fin n₂` relabelled as `Fin (n₁ + n₂)`. -/
theorem toSystem_series (G₁ : RatLTI n₁ m p) (G₂ : RatLTI n₂ p q) :
    (G₁.series G₂).toSystem = (G₁.toSystem.series G₂.toSystem).reindexState finSumFinEquiv := by
  simp only [toSystem, series, LTISystem.reindexState, LTISystem.series, ofLists_rowsOfMatrix,
    ofLists_rowsMul]
  congr 1
  · ext i j
    simp only [map_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
      simp [Matrix.mul_apply, Rat.cast_sum]
  · ext i j
    simp only [map_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> simp [Matrix.mul_apply, Rat.cast_sum]
  · ext i j
    simp only [map_apply, submatrix_apply]
    rcases finSumFinEquiv.symm j with j | j <;> simp [Matrix.mul_apply, Rat.cast_sum]
  · ext i j
    simp [Matrix.mul_apply, Rat.cast_sum]

/-- **The rational parallel connection computes the real one.** Read over `ℝ`, the parallel
connection of two rational models is the parallel connection of their real systems, with the
state `Fin n₁ ⊕ Fin n₂` relabelled as `Fin (n₁ + n₂)`. -/
theorem toSystem_parallel (G₁ : RatLTI n₁ m p) (G₂ : RatLTI n₂ m p) :
    (G₁.parallel G₂).toSystem =
      (G₁.toSystem.parallel G₂.toSystem).reindexState finSumFinEquiv := by
  simp only [toSystem, parallel, LTISystem.reindexState, LTISystem.parallel, ofLists_rowsOfMatrix,
    ofLists_rowsMap₂]
  congr 1
  · ext i j
    simp only [map_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp
  · ext i j
    simp only [map_apply, submatrix_apply]
    rcases finSumFinEquiv.symm i with i | i <;> simp
  · ext i j
    simp only [map_apply, submatrix_apply]
    rcases finSumFinEquiv.symm j with j | j <;> simp
  · ext i j
    simp

end Cslib.LinearAlgebra.RatLTI
