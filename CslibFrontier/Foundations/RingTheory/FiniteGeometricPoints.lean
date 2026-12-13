/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Jacobson.Artinian

/-!
# Finite geometric fibers and finite coordinate algebras

A finite-type algebra over a field with finitely many points over an algebraically closed
extension is finite-dimensional, including when the algebra has nilpotents.

## Main results

* `Ring.krullDimLE_zero_of_finite_maximalSpectrum`: a Jacobson ring with finitely many maximal
  ideals has Krull dimension zero.
* `Module.finite_of_finite_geometric_points`: a finite-type `k`-algebra with finitely many
  `k`-algebra maps to an algebraically closed extension is finite-dimensional over `k`.
* `Ideal.finite_quotient_of_finite_geometric_fiber`: the quotient by functions with finitely many
  common zeros over such an extension is finite-dimensional.
* `MvPolynomial.finite_quotient_of_finite_zeroLocus`: the same for an ideal of polynomials in
  finitely many variables with a finite zero locus.

These are standard facts, not results of the paper. The proof of Proposition 17.2 of
[OpenAI2026HamiltonianPermanent] uses them when it passes from a finite set of common zeros to
a finite special fiber.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17.2, proof of Proposition 17.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Ideal

/-- A Jacobson ring with finitely many maximal ideals is zero-dimensional. -/
theorem Ring.krullDimLE_zero_of_finite_maximalSpectrum (R : Type*) [CommRing R]
    [IsJacobsonRing R] [Finite (MaximalSpectrum R)] : Ring.KrullDimLE 0 R := by
  refine (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp <|
    PrimeSpectrum.discreteTopology_iff_finite_isMaximal_and_sInf_le_nilradical.mpr
      ⟨(MaximalSpectrum.equivSubtype R).finite_iff.mp ‹_›, ?_⟩).2
  rw [nilradical, radical_eq_jacobson, Ideal.jacobson]
  exact sInf_le_sInf fun _ h => h.2

/-- A finite-type algebra has finite vector-space dimension when its geometric points over
an algebraically closed extension form a finite set. -/
theorem Module.finite_of_finite_geometric_points (k K R : Type*) [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Finite (R →ₐ[k] K)] : Module.Finite k R := by
  have he (m : MaximalSpectrum R) : ∃ f : R →ₐ[k] K, RingHom.ker f = m.asIdeal := by
    let := Ideal.Quotient.field m.asIdeal
    have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m.asIdeal)
    exact ⟨(IsAlgClosed.lift : (R ⧸ m.asIdeal) →ₐ[k] K).comp (Quotient.mkₐ k _),
      (RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans mk_ker⟩
  choose f hf using he
  have : Finite (MaximalSpectrum R) :=
    .of_injective f fun m n e => MaximalSpectrum.ext <| by rw [← hf m, ← hf n, e]
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  exact (Module.finite_iff_krullDimLE_zero k R).mpr
    (Ring.krullDimLE_zero_of_finite_maximalSpectrum R)

/-- If functions on a finite-type algebra have finitely many common zeros over an algebraically
closed extension, the quotient by them is finite-dimensional over `k`. -/
theorem Ideal.finite_quotient_of_finite_geometric_fiber {k K R ι : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    (f : ι → R) (h : {x : R →ₐ[k] K | ∀ i, x (f i) = 0}.Finite) :
    Module.Finite k (R ⧸ Ideal.span (Set.range f)) := by
  have := h.to_subtype
  have : Finite ((R ⧸ span (Set.range f)) →ₐ[k] K) :=
    .of_injective (β := {x : R →ₐ[k] K | ∀ i, x (f i) = 0})
      (fun x => ⟨x.comp (Quotient.mkₐ k _), fun i => by
        simp [Quotient.eq_zero_iff_mem.mpr (subset_span (Set.mem_range_self i))]⟩)
      fun _ _ he => Quotient.algHom_ext k (congrArg Subtype.val he)
  exact Module.finite_of_finite_geometric_points k K _

/-- A finite zero locus over an algebraically closed extension makes the affine polynomial
quotient finite-dimensional. -/
theorem MvPolynomial.finite_quotient_of_finite_zeroLocus {k K σ : Type*} [Field k] [Field K]
    [Algebra k K] [IsAlgClosed K] [Finite σ] (I : Ideal (MvPolynomial σ k))
    (h : (MvPolynomial.zeroLocus K I).Finite) : Module.Finite k (MvPolynomial σ k ⧸ I) := by
  have := h.to_subtype
  have : Finite ((MvPolynomial σ k ⧸ I) →ₐ[k] K) :=
    .of_injective (β := zeroLocus K I)
      (fun x => ⟨x.comp (Quotient.mkₐ k I) ∘ X, fun p hp => by
        rw [← aeval_unique]; simp [Quotient.eq_zero_iff_mem.mpr hp]⟩)
      fun _ _ he => Quotient.algHom_ext k (algHom_ext (congrFun (congrArg Subtype.val he)))
  exact Module.finite_of_finite_geometric_points k K _
