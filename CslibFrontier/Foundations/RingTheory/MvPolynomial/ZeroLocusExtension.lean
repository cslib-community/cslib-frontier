/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/RingTheory/Nullstellensatz.lean`)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Affine closures under extension of the base field

Let `K` be a field extension of `k`, `S` a set of `k`-points and `T` a set of `K`-points containing
the image of `S`. A point of the affine (Zariski) closure of `S` over `k` lies, after extending
scalars, in the closure of `T` over `K`. A `k`-linear functional `f : K →ₗ[k] k` applied to the
coefficients of a polynomial over `K` gives a polynomial over `k` whose value at each `k`-point is
`f` of the value of the original one, so a polynomial over `K` separating the point from `T`
yields one over `k` separating it from `S`.

## Main results

* `MvPolynomial.algebraMap_comp_mem_zeroLocus_vanishingIdeal`: a point of the closure of `S` over
  `k` maps into the closure over `K` of any set containing the image of `S`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 16, opening
  paragraph (p. 65), passing the closure hypothesis from the prime field to its algebraic closure;
  see also Section 3.2 (p. 11)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace MvPolynomial

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- Applying `f : K →ₗ[k] k` to the value of a polynomial over `K` at a `k`-point is the
evaluation of a polynomial over `k`. -/
private theorem exists_polynomial_dual_eval (f : K →ₗ[k] k) (P : MvPolynomial σ K) :
    ∃ Q : MvPolynomial σ k, ∀ x : σ → k,
      aeval x Q = f (aeval (algebraMap k K ∘ x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C (f a), fun x => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨P', hP'⟩ := hP
    obtain ⟨Q', hQ'⟩ := hQ
    exact ⟨P' + Q', fun x => by simp only [map_add, hP', hQ']⟩
  | mul_X P i hP =>
    obtain ⟨Q, hQ⟩ := hP
    refine ⟨Q * X i, fun x => ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, hQ, Function.comp_apply, ← Algebra.commutes,
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- A point of the affine closure of `S` over `k` maps into the affine closure over `K` of any
set `T` of `K`-points containing the image of `S`. -/
theorem algebraMap_comp_mem_zeroLocus_vanishingIdeal {S : Set (σ → k)} {T : Set (σ → K)}
    (hST : Set.MapsTo (algebraMap k K ∘ ·) S T) {c : σ → k}
    (hc : c ∈ zeroLocus k (vanishingIdeal k S)) :
    algebraMap k K ∘ c ∈ zeroLocus K (vanishingIdeal K T) := by
  intro P hP
  by_contra hn
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hn
  obtain ⟨Q, hQ⟩ := exists_polynomial_dual_eval f P
  have hz := hc Q fun x hx => by rw [hQ, hP _ (hST hx), map_zero]
  exact zero_ne_one (hz.symm.trans ((hQ c).trans hf))

end MvPolynomial
