/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-!
# Height of a full-dimensional polynomial image ideal

When all coordinates except one are algebraically independent, localizing in
these coordinates sends the relation ideal to a prime ideal in a univariate
polynomial ring over a field. Its height is therefore at most one.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

open scoped nonZeroDivisors

namespace Polynomial

attribute [local instance] Polynomial.algebra in
/-- A prime ideal in a univariate polynomial ring that contains no nonzero
constant has height at most one. -/
private theorem height_le_one_of_constants {R : Type*} [CommRing R]
    (p : Ideal (Polynomial R)) [p.IsPrime] (hc : ∀ r, C r ∈ p → r = 0) : p.height ≤ 1 := by
  let f := (Ideal.Quotient.mk p).comp (C : R →+* Polynomial R)
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun r hr =>
    hc r (Ideal.Quotient.eq_zero_iff_mem.mp hr)
  have : IsDomain R := Function.Injective.isDomain f hinj
  let M := (nonZeroDivisors R).map (C : R →+* Polynomial R)
  let A := Polynomial (FractionRing R)
  have : IsLocalization M A := Polynomial.isLocalization (nonZeroDivisors R) (FractionRing R)
  have hd : Disjoint (M : Set (Polynomial R)) (p : Set (Polynomial R)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hp
    exact nonZeroDivisors.ne_zero hr (hc r hp)
  have h := IsLocalization.height_map_of_disjoint (S := A) M p hd
  have hprime := IsLocalization.isPrime_of_isPrime_disjoint M A p ‹p.IsPrime› hd
  have hle := Ideal.height_le_ringKrullDim_of_isPrime
    (I := p.map (algebraMap (Polynomial R) A))
  rw [h] at hle
  simpa [A, ringKrullDim_eq_zero_of_field] using hle

end Polynomial

namespace MvPolynomial

open Algebra Set

variable {K : Type*} [CommRing K] {ι : Type*}

/-- If omitting one coordinate leaves an algebraically independent family,
the relation ideal has height at most one. -/
theorem height_ker_aeval_le_one_of_independent_compl {B : Type*} [CommRing B] [IsDomain B]
    [Algebra K B] (Y : ι → B) (i : ι)
    (hi : AlgebraicIndependent K (fun j : {j // j ≠ i} => Y j)) :
    (RingHom.ker (aeval (R := K) Y).toRingHom).height ≤ 1 := by
  classical
  let A := adjoin K (range fun j : {j // j ≠ i} => Y j)
  let e := (renameEquiv K (Equiv.optionSubtypeNe i).symm).trans
    hi.mvPolynomialOptionEquivPolynomialAdjoin
  let φ := Polynomial.aeval (R := A) (Y i)
  let p := RingHom.ker φ.toRingHom
  have : p.IsPrime := RingHom.ker_isPrime φ.toRingHom
  have hp := Polynomial.height_le_one_of_constants p (fun r hr => by
    change φ (Polynomial.C r) = 0 at hr
    rw [Polynomial.aeval_C] at hr
    exact Subtype.ext hr)
  rw [← e.toRingEquiv.height_comap p] at hp
  have he : p.comap e.toRingEquiv = RingHom.ker (aeval (R := K) Y).toRingHom := by
    ext P
    change φ (e P) = 0 ↔ aeval Y P = 0
    have h := DFunLike.congr_fun (hi.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin (Y i))
      (rename (Equiv.optionSubtypeNe i).symm P)
    rw [aeval_rename] at h
    suffices φ (e P) = aeval Y P by rw [this]
    refine h.trans ?_
    congr 2
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [Equiv.optionSubtypeNe_symm_of_ne hj]
  rwa [he] at hp

variable [IsDomain K]

/-- Among `h + 1` coordinates that algebraically span the parameter ring,
some `h` coordinates are already algebraically independent. -/
private theorem exists_independent_compl_of_spanning {h : ℕ}
    (Y : Fin (h + 1) → MvPolynomial (Fin h) K)
    [Algebra.IsAlgebraic (adjoin K (range Y)) (MvPolynomial (Fin h) K)] :
    ∃ i : Fin (h + 1), AlgebraicIndependent K (fun j : {j // j ≠ i} => Y j) := by
  classical
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (range Y)
  let _ := ((Set.finite_range Y).subset hs).fintype
  have hcard : Fintype.card s = h := by
    have he := hb.lift_cardinalMk_eq (IsTranscendenceBasis.mvPolynomial (Fin h) K)
    simpa only [Cardinal.toNat_lift, Cardinal.toNat_mk, Nat.card_eq_fintype_card,
      Fintype.card_fin] using congrArg Cardinal.toNat he
  choose f hf using (fun z : s => hs z.property)
  have hinj : Function.Injective f := fun a b hab =>
    Subtype.ext ((hf a).symm.trans ((congrArg Y hab).trans (hf b)))
  let t := Finset.univ.image f
  have ht : t.card = h := (Finset.card_image_of_injective _ hinj).trans (by simpa using hcard)
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show tᶜ.card = 1 by simp [Finset.card_compl, ht])
  have hmem (j : {j // j ≠ i}) : (j : Fin (h + 1)) ∈ t := by
    by_contra hno
    have hji := Finset.mem_compl.mpr hno
    rw [hi, Finset.mem_singleton] at hji
    exact j.property hji
  choose g _ hg using (fun j : {j // j ≠ i} => Finset.mem_image.mp (hmem j))
  have he (j : {j // j ≠ i}) : (g j).val = Y j := (hf _).symm.trans (congrArg Y (hg j))
  have hgi : Function.Injective g := fun a b hab =>
    Subtype.ext ((hg a).symm.trans ((congrArg f hab).trans (hg b)))
  exact ⟨i, by simpa only [Function.comp_def, he] using hb.1.comp g hgi⟩

/-- The relation ideal of `h + 1` algebraically spanning output coordinates in
`h` input variables has height one. -/
theorem height_ker_aeval_eq_one_of_spanning {h : ℕ}
    (Y : Fin (h + 1) → MvPolynomial (Fin h) K)
    [Algebra.IsAlgebraic (adjoin K (range Y)) (MvPolynomial (Fin h) K)] :
    (RingHom.ker (aeval (R := K) Y).toRingHom).height = 1 := by
  obtain ⟨i, hi⟩ := exists_independent_compl_of_spanning Y
  refine le_antisymm (height_ker_aeval_le_one_of_independent_compl Y i hi) ?_
  rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  intro hz
  have hi := (algebraicIndependent_iff_ker_eq_bot (R := K) (x := Y)).2 hz
  have hcard := hi.lift_cardinalMk_le_trdeg
  simp only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast,
    Nat.cast_le] at hcard
  omega

end MvPolynomial
