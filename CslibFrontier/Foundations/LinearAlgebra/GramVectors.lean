/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Gram vectors of a positive semidefinite kernel

A symmetric kernel `B : T → T → ℝ` on a finite set whose quadratic form `∑ₛ ∑ₜ xₛ xₜ B s t` is
nonnegative is a Gram kernel: some vectors `w s` of a Euclidean space have
`B s t = ⟪w s, w t⟫` (`Cslib.exists_gram_vectors`). The vectors are the rows of the eigenvector
matrix scaled by the square roots of the eigenvalues.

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

namespace Cslib

/-- **Gram vectors of a positive semidefinite kernel.** -/
theorem exists_gram_vectors {T : Type*} [Fintype T] (B : T → T → ℝ)
    (hsymm : ∀ s t, B s t = B t s) (hpsd : ∀ x : T → ℝ, 0 ≤ ∑ s, ∑ t, x s * x t * B s t) :
    ∃ w : T → EuclideanSpace ℝ T, ∀ s t, B s t = inner ℝ (w s) (w t) := by
  classical
  set A : Matrix T T ℝ := Matrix.of B with hAdef
  have hA : A.IsHermitian := by
    ext s t
    simp [A, Matrix.conjTranspose_apply, hsymm]
  set b := hA.eigenvectorBasis
  set ev := hA.eigenvalues
  -- the eigenvalues are nonnegative
  have hev : ∀ j, 0 ≤ ev j := fun j => by
    have h := hpsd (b j)
    have hmul := hA.mulVec_eigenvectorBasis j
    have e : ∑ s, ∑ t, (b j) s * (b j) t * B s t = ∑ s, (b j) s * (A *ᵥ ⇑(b j)) s := by
      refine sum_congr rfl fun s _ => ?_
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, mul_sum]
      exact sum_congr rfl fun t _ => by ring
    rw [e, hmul] at h
    have hn : ∑ s, (b j) s * (b j) s = 1 := by
      have := b.orthonormal.1 j
      rw [EuclideanSpace.norm_eq] at this
      have h2 : ∑ s, ‖(b j) s‖ ^ 2 = 1 := by
        rw [Real.sqrt_eq_one] at this
        exact this
      simpa [sq, Real.norm_eq_abs, abs_mul_abs_self] using h2
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have : ∑ s, (b j) s * (ev j * (b j) s) = ev j * ∑ s, (b j) s * (b j) s := by
      rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
    rw [this, hn, mul_one] at h
    exact h
  -- the kernel in the eigenvector basis
  have hexp : ∀ s t, B s t = ∑ j, ev j * (b j) s * (b j) t := fun s t => by
    have h1 : (EuclideanSpace.single t (1 : ℝ) : EuclideanSpace ℝ T) =
        ∑ j, (b j) t • b j := by
      conv_lhs => rw [← b.sum_repr' (EuclideanSpace.single t (1 : ℝ))]
      refine sum_congr rfl fun j _ => ?_
      rw [EuclideanSpace.inner_single_right]
      simp
    have h2 : B s t = (A *ᵥ ⇑(EuclideanSpace.single t (1 : ℝ) : EuclideanSpace ℝ T)) s := by
      simp [A, Matrix.mulVec, dotProduct]
    rw [h2, h1]
    have h3 : (⇑(∑ j, (b j) t • b j) : T → ℝ) = ∑ j, (b j) t • ⇑(b j) := by
      ext k; simp
    rw [h3, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    have := congrFun (hA.mulVec_eigenvectorBasis j) s
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    ring
  refine ⟨fun s => WithLp.toLp 2 fun j => √(ev j) * (b j) s, fun s t => ?_⟩
  rw [hexp, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  refine sum_congr rfl fun j _ => ?_
  have := Real.mul_self_sqrt (hev j)
  calc ev j * (b j) s * (b j) t = (√(ev j) * √(ev j)) * (b j) s * (b j) t := by rw [this]
    _ = √(ev j) * (b j) t * (√(ev j) * (b j) s) := by ring

end Cslib
