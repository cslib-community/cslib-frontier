/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Foundations.RingTheory.AffinePointHeight
import CslibFrontier.Foundations.RingTheory.MvPolynomial.BoundedRationalRelations
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel

/-!
# Images of hypersurfaces and avoidance by constant displacements

A proper hypersurface in an affine domain of dimension at most `h` maps into a
hypersurface under `h` regular functions. For a family with one extra output, time,
the resulting equation allows simultaneous avoidance on all components dominating
the time line by choosing one displacement over the infinite constant field.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace MvPolynomial

open Ideal

variable {k R I : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [Fintype I]

/-- A proper hypersurface maps into a hypersurface under as many regular functions
as the dimension of the ambient affine domain. The relation lies in the principal ideal. -/
theorem exists_ne_zero_aeval_mem_span_singleton
    (hR : ringKrullDim R ≤ Fintype.card I) (f : I → R) {b : R} (hb : b ≠ 0) :
    ∃ q : MvPolynomial I k, q ≠ 0 ∧ aeval f q ∈ span {b} := by
  let y (i : Option I) := i.elim b f
  have hdep : ¬ AlgebraicIndependent k y := by
    intro hy
    obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
    obtain ⟨s, _, hs, hheight⟩ := m.exists_trdeg_eq_height k
    have hcard := m.card_le_height_of_algebraicIndependent hy
    rw [hheight, Fintype.card_option] at hcard
    rw [hs] at hR
    have hle : s ≤ Fintype.card I := by exact_mod_cast hR
    have hlt : Fintype.card I + 1 ≤ s := by exact_mod_cast hcard
    omega
  obtain ⟨q, r, hqr, hne⟩ := Function.not_injective_iff.mp hdep
  obtain ⟨g, hg, _, hmem⟩ := exists_relation_mod_span_singleton_of_aeval_eq_zero
    f hb (q - r) (sub_ne_zero.mpr hne) (by change aeval y _ = _; rw [map_sub, hqr, sub_self])
  exact ⟨g, hg, hmem⟩

omit [Fintype I] in
/-- A point with nonzero time and nonzero evaluation gives a displacement for which
the specialized polynomial in time is nonzero. -/
private theorem aeval_time_mul_div_ne_zero {q : MvPolynomial (Option I) k} (x : Option I → k)
    (ht : x none ≠ 0) (hx : eval x q ≠ 0) :
    aeval (fun i => i.elim (Polynomial.X : Polynomial k)
      (fun j => Polynomial.X * Polynomial.C (x (some j) / x none))) q ≠ 0 := by
  intro h
  apply hx
  have he : (Polynomial.aeval (x none)).comp
      (aeval (fun i : Option I => i.elim (Polynomial.X : Polynomial k)
        (fun j => Polynomial.X * Polynomial.C (x (some j) / x none)))) = aeval x := by
    apply algHom_ext
    rintro (_ | i)
    · simp
    · simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, map_mul,
        Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self_apply]
      rw [mul_comm, div_mul_cancel₀ _ ht]
  have hz := congrArg (Polynomial.aeval (x none)) h
  simpa only [← AlgHom.comp_apply, he, map_zero, aeval_eq_eval] using hz

omit [Fintype I] in
/-- A nonzero equation in time and displacement coordinates remains nonzero in time
after specializing each displacement coordinate to time times a suitable constant. -/
private theorem exists_aeval_time_mul_ne_zero [Infinite k] {q : MvPolynomial (Option I) k}
    (hq : q ≠ 0) :
    ∃ v : I → k, aeval (fun i => i.elim (Polynomial.X : Polynomial k)
      (fun j => Polynomial.X * Polynomial.C (v j))) q ≠ 0 := by
  obtain ⟨x, hx⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero
    (mul_ne_zero (X_ne_zero none) hq)
  rw [map_mul, eval_X, mul_ne_zero_iff] at hx
  exact ⟨fun i => x (some i) / x none, aeval_time_mul_div_ne_zero x hx.1 hx.2⟩

omit [Fintype I] in
/-- A finite subfield of size larger than the relation's degree plus one supplies
a displacement which preserves its nonzero specialization in time. -/
private theorem exists_aeval_time_mul_ne_zero_of_card [Finite I] {E : Type*} [Field E] [Finite E]
    (φ : E →+* k) {q : MvPolynomial (Option I) k} (hq : q ≠ 0)
    (hcard : q.totalDegree + 1 < Nat.card E) :
    ∃ v : I → E, aeval (fun i => i.elim (Polynomial.X : Polynomial k)
      (fun j => Polynomial.X * Polynomial.C (φ (v j)))) q ≠ 0 := by
  classical
  have hd : (X none * q).totalDegree < Nat.card E :=
    (totalDegree_mul _ _).trans_lt (by simpa [add_comm] using hcard)
  let := Fintype.ofFinite E
  let S := Finset.univ.image φ
  have hS : S.card = Nat.card E := by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_image_of_injective _ φ.injective).trans Finset.card_univ
  obtain ⟨z, hz, hx⟩ := Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card
    (mul_ne_zero (X_ne_zero none) hq) (S := S) (hS.symm ▸ hd)
  choose x _ hxz using fun i => Finset.mem_image.mp (hz i)
  have he : φ ∘ x = z := _root_.funext hxz
  rw [← he, map_mul, eval_X, mul_ne_zero_iff] at hx
  let v (i : I) := x (some i) / x none
  have hv := aeval_time_mul_div_ne_zero (φ ∘ x) hx.1 hx.2
  have hval (i : I) : (φ ∘ x) (some i) / (φ ∘ x) none = φ (v i) :=
    (map_div₀ φ _ _).symm
  exact ⟨v, by simpa only [hval] using hv⟩

omit [IsDomain R] [Algebra.FiniteType k R] [Fintype I] in
/-- A displacement avoiding the relation of a hypersurface also avoids that
hypersurface on any shifted prime component where time is transcendental. -/
private theorem not_mem_of_displacement_relation (t : R) (f : I → R) {b : R}
    (q : MvPolynomial (Option I) k)
    (hrel : aeval (fun i => i.elim t f) q ∈ (span {b}).radical) (v : I → k)
    (hv : aeval (fun i => i.elim (Polynomial.X : Polynomial k)
      (fun j => Polynomial.X * Polynomial.C (v j))) q ≠ 0)
    (p : Ideal R) (hp : p.IsPrime) (ht : Transcendental k (Ideal.Quotient.mk p t))
    (hf : ∀ i, f i - t * algebraMap k R (v i) ∈ p) : b ∉ p := by
  intro hb'
  have hzero : Ideal.Quotient.mk p (aeval (fun i : Option I => i.elim t f) q) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr <|
      (hp.radical_le_iff.mpr ((p.span_singleton_le_iff_mem).mpr hb')) hrel
  have he : (Ideal.Quotient.mkₐ k p).comp (aeval (fun i : Option I => i.elim t f)) =
      (Polynomial.aeval (Ideal.Quotient.mk p t)).comp
        (aeval (fun i : Option I => i.elim (Polynomial.X : Polynomial k)
          (fun j => Polynomial.X * Polynomial.C (v j)))) := by
    apply algHom_ext
    rintro (_ | i)
    · simp
    · have hf' := Ideal.Quotient.eq_zero_iff_mem.mpr (hf i)
      have hval : Ideal.Quotient.mk p (f i) =
          Ideal.Quotient.mk p t * algebraMap k (R ⧸ p) (v i) := by
        simpa only [map_sub, map_mul, Ideal.Quotient.mk_algebraMap, sub_eq_zero] using hf'
      simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, map_mul,
        Polynomial.aeval_X, Polynomial.aeval_C]
      exact hval
  apply ht
  refine ⟨_, hv, ?_⟩
  rw [← AlgHom.comp_apply, ← he]
  exact hzero

omit [IsDomain R] [Algebra.FiniteType k R] [Fintype I] in
/-- Over any finite subfield larger than the relation's degree plus one, a
displacement avoids the hypersurface on every time-dominant prime. -/
theorem exists_displacement_avoiding_of_card [Finite I] {E : Type*} [Field E] [Finite E]
    (φ : E →+* k) (t : R) (f : I → R) {b : R} (q : MvPolynomial (Option I) k) (hq : q ≠ 0)
    (hcard : q.totalDegree + 1 < Nat.card E)
    (hrel : aeval (fun i => i.elim t f) q ∈ (span {b}).radical) :
    ∃ v : I → E, ∀ p : Ideal R, p.IsPrime →
      Transcendental k (Ideal.Quotient.mk p t) →
      (∀ i, f i - t * algebraMap k R (φ (v i)) ∈ p) → b ∉ p := by
  obtain ⟨v, hv⟩ := exists_aeval_time_mul_ne_zero_of_card φ hq hcard
  exact ⟨v, not_mem_of_displacement_relation t f q hrel (φ ∘ v) hv⟩

/-- If time and the unshifted deformed functions are regular on an affine domain,
one choice of constant displacement avoids the prescribed hypersurface on every
prime component of the shifted equations where time is transcendental. -/
theorem exists_displacement_avoiding [Infinite k]
    (hR : ringKrullDim R ≤ Fintype.card (Option I)) (t : R) (f : I → R)
    {b : R} (hb : b ≠ 0) :
    ∃ v : I → k, ∀ p : Ideal R, p.IsPrime →
      Transcendental k (Ideal.Quotient.mk p t) →
      (∀ i, f i - t * algebraMap k R (v i) ∈ p) → b ∉ p := by
  obtain ⟨q, hq, hrel⟩ := exists_ne_zero_aeval_mem_span_singleton
    (k := k) hR (fun i : Option I => i.elim t f) hb
  obtain ⟨v, hv⟩ := exists_aeval_time_mul_ne_zero hq
  exact ⟨v, not_mem_of_displacement_relation t f q (le_radical hrel) v hv⟩

end MvPolynomial
