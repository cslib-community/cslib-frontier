/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, block-diagonal matrix calculus)

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.LinearAlgebra.Lagrange

/-!
# Block-diagonal matrices as operators

A block-diagonal matrix acts independently on each component of a vector. For Hermitian
blocks, the real continuous functional calculus also acts independently on each block.
Interpolate one polynomial on the finite union of the relevant spectra, then use that
block diagonalization commutes with polynomial evaluation.

## Main results

* `Matrix.reindex_blockDiagonal`: relabel the blocks by an equivalence.
* `Matrix.blockDiagonal_mulVec_apply`: blockwise action on vectors.
* `Cslib.ForMathlib.Matrix.cfc_blockDiagonal`: blockwise evaluation in the functional calculus.
-/

public section

namespace Matrix

open Finset

/-- Reindexing the block labels independently of the matrix indices reindexes the family of
blocks. -/
theorem reindex_blockDiagonal {ι X Y α : Type*} [DecidableEq X] [DecidableEq Y] [Zero α]
    (e : X ≃ Y) (A : X → Matrix ι ι α) :
    reindex (Equiv.prodCongr (Equiv.refl ι) e) (Equiv.prodCongr (Equiv.refl ι) e)
      (blockDiagonal A) = blockDiagonal (A ∘ e.symm) := by
  ext ⟨i, y⟩ ⟨j, y'⟩
  simp only [reindex_apply, submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Prod.map_fst, Prod.map_snd, Equiv.refl_symm, Equiv.refl_apply, blockDiagonal_apply,
    Function.comp_apply, e.symm.injective.eq_iff]

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- Matrix-vector multiplication by a block diagonal matrix is blockwise. -/
theorem blockDiagonal_mulVec_apply (A : X → Matrix ι ι ℂ) (v : ι × X → ℂ) (i : ι) (x : X) :
    (blockDiagonal A *ᵥ v) (i, x) = (A x *ᵥ fun j => v (j, x)) i := by
  unfold mulVec dotProduct
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => by simp [blockDiagonal_apply, ite_mul]

variable [DecidableEq ι]

private def blockDiagonalAlgHom :
    (X → Matrix ι ι ℂ) →ₐ[ℝ] Matrix (ι × X) (ι × X) ℂ where
  toRingHom := blockDiagonalRingHom ι X ℂ
  commutes' z := by
    change blockDiagonal (fun _ : X => algebraMap ℝ (Matrix ι ι ℂ) z) = _
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (blockDiagonal_smul z 1).trans (congrArg (z • ·) blockDiagonal_one)

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X] [DecidableEq ι]

/-- Evaluating a real function on a block-diagonal Hermitian matrix acts blockwise. -/
theorem cfc_blockDiagonal (f : ℝ → ℝ) (A : X → Matrix ι ι ℂ)
    (hA : ∀ x, (A x).IsHermitian) :
    cfc f (blockDiagonal A) = blockDiagonal (fun x => cfc f (A x)) := by
  classical
  let T := spectrum ℝ (blockDiagonal A) ∪ ⋃ x, spectrum ℝ (A x)
  have hT : T.Finite := (blockDiagonal A).finite_real_spectrum.union
    (Set.finite_iUnion fun x => (A x).finite_real_spectrum)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hbig : IsSelfAdjoint (blockDiagonal A) :=
    (blockDiagonal_conjTranspose A).trans (congrArg blockDiagonal (funext hA))
  rw [(cfc_congr fun r hr => (hp r (Or.inl hr)).symm).trans (cfc_polynomial P _ hbig)]
  simp only [fun x => (cfc_congr fun r hr =>
    (hp r (Or.inr (Set.mem_iUnion.mpr ⟨x, hr⟩))).symm).trans
      (cfc_polynomial P (A x) (show IsSelfAdjoint (A x) from hA x))]
  change Polynomial.aeval (blockDiagonalAlgHom A) P =
    blockDiagonalAlgHom fun x => Polynomial.aeval (A x) P
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_pi_apply]

end Cslib.ForMathlib.Matrix
