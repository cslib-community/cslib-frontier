/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.Matrix.Order

/-!
# Gram vectors of a positive semidefinite kernel

A symmetric kernel `B : T → T → ℝ` on a finite set whose quadratic form `∑ₛ ∑ₜ xₛ xₜ B s t` is
nonnegative is a Gram kernel: some vectors `w s` of a Euclidean space have
`B s t = ⟪w s, w t⟫` (`Cslib.exists_gram_vectors`). The vectors are the columns of a square Gram
factor of the matrix.

This is the step "represent `B` by Gram vectors" in the proof of
[OpenAI2026HamiltonianPermanent, Lemma 6.2].

## Main results

* `Cslib.exists_gram_vectors`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Matrix
open scoped MatrixOrder

namespace Cslib

/-- **Gram vectors of a positive semidefinite kernel.** -/
theorem exists_gram_vectors {T : Type*} [Fintype T] (B : T → T → ℝ)
    (hsymm : ∀ s t, B s t = B t s) (hpsd : ∀ x : T → ℝ, 0 ≤ ∑ s, ∑ t, x s * x t * B s t) :
    ∃ w : T → EuclideanSpace ℝ T, ∀ s t, B s t = inner ℝ (w s) (w t) := by
  classical
  let A : Matrix T T ℝ := Matrix.of B
  have hA : A.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun x => ?_⟩
    · ext s t
      simp [A, Matrix.conjTranspose_apply, hsymm]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, A, Matrix.of_apply, mul_sum]
      simpa only [mul_left_comm, mul_comm] using hpsd x
  obtain ⟨w, hw⟩ := hA.exists_gram_vectors (Equiv.refl T)
  exact ⟨w, fun s t => (hw s t).symm⟩

end Cslib
