/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import CslibFrontier.Computability.Communication.Rank
import CslibFrontier.Foundations.Combinatorics.InclusionExclusion
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Intersection
import Mathlib.Order.Interval.Finset.Nat

/-!
# Rank bounds from the overlap pattern of a rectangle cover

An accepting witness in a nondeterministic communication protocol specifies a rectangle.
The nonempty subsets of witnesses whose rectangles have a common input form
`intersectionFamily`. Inclusion-exclusion factors the communication matrix through this
family, so its rank is at most the number of such subsets, over every nontrivial commutative
ring. Keeping the actual overlap pattern can give a smaller bound than retaining only the
maximum number of witnesses on any input.

If there are `r` witnesses and every input has at most `a` accepting witnesses, this gives
`rank ≤ ∑ j ∈ Icc 1 a, r.choose j`. This is the inequality of
[GrolmuszTardos2003, Lemma 7, author manuscript p. 3], stated for a supplied cover rather than
the minimum cover size. Their rank is over the complex numbers and their `a` is positive.
The integral inclusion-exclusion identity proves the same bound over every nontrivial
commutative ring, including finite characteristic; the statement also covers `a = 0`.

The structural bound is attained for every finite family of nonempty sets closed under
nonempty subsets.
Take the inputs to be its members and accept exactly when they intersect. A coordinate is a
witness when it belongs to both inputs. The resulting overlap family is the original family,
and `Matrix.rank_intersectionMatrix` proves full rank. Thus information beyond the overlap
family is needed to improve this particular rank bound.

## Main definitions

* `Cslib.Communication.Nondeterministic.intersectionSupport`: distinct intersection rectangles
  with nonzero total inclusion-exclusion weight.

* `Cslib.Communication.Nondeterministic.intersectionFamily`: jointly feasible nonempty
  subsets of a cover's witnesses.

## Main results

* `Cslib.Communication.Nondeterministic.IsCover.rank_le_intersectionSupport`: an original
  refinement that takes account of both geometric coincidence and coefficient cancellation.

* `Cslib.Communication.Nondeterministic.IsCover.rank_le_intersectionFamily`: the structural
  rank bound.
* `Cslib.Communication.Nondeterministic.IsCover.rank_le_sum_choose_of_ambiguity`: the
  bounded-ambiguity corollary.
* `Cslib.Communication.Nondeterministic.exists_cover_with_rank_eq_card`: every family of
  nonempty sets closed under nonempty subsets attains the structural bound.

## References

* [V. Grolmusz and G. Tardos, *A Note on Non-Deterministic Communication Complexity with
  Few Witnesses*][GrolmuszTardos2003], Lemma 7, author manuscript p. 3
-/

public section

namespace Cslib.Communication.Nondeterministic

open Finset

variable {X Y κ R : Type*} [Fintype κ]

open Classical in
/-- Nonempty subsets of witnesses whose rectangles have a common input. -/
noncomputable def intersectionFamily (C : κ → Set X × Set Y) : Finset (Finset κ) :=
  univ.filter fun S => S.Nonempty ∧ ∃ x y, ∀ i ∈ S, x ∈ (C i).1 ∧ y ∈ (C i).2

/-- Membership in the overlap family means joint feasibility on one input pair. -/
@[simp] theorem mem_intersectionFamily {C : κ → Set X × Set Y} {S : Finset κ} :
    S ∈ intersectionFamily C ↔
      S.Nonempty ∧ ∃ x y, ∀ i ∈ S, x ∈ (C i).1 ∧ y ∈ (C i).2 := by
  classical
  simp [intersectionFamily]

open Classical in
/-- Keep one copy of each nonempty intersection rectangle whose combined inclusion-exclusion
coefficient survives in `R`. For example, three rectangles whose pairwise intersections all
equal their common intersection give it coefficient `-2`, which vanishes in characteristic two. -/
@[expose] noncomputable def intersectionSupport (R : Type*) [CommRing R]
    (C : κ → Set X × Set Y) : Finset (Set X × Set Y) :=
  let key := fun S : Finset κ => ({x | ∀ i ∈ S, x ∈ (C i).1}, {y | ∀ i ∈ S, y ∈ (C i).2})
  let D := intersectionFamily C
  (D.image key).filter fun P => (∑ S ∈ D with key S = P, (-1 : R) ^ (S.card + 1)) ≠ 0

open Classical in
private theorem IsCover.entry_eq_sum_intersectionFamily [CommRing R]
    {f : X → Y → Bool} {C : κ → Set X × Set Y}
    (hC : IsCover true (fun x y b => f x y = b) Set.univ Set.univ C) (x : X) (y : Y) :
    communicationMatrix R f x y = ∑ S ∈ intersectionFamily C,
      if (∀ i ∈ S, x ∈ (C i).1) ∧ ∀ i ∈ S, y ∈ (C i).2
      then (-1 : R) ^ (S.card + 1) else 0 := by
  classical
  let D := intersectionFamily C
  let W (x : X) (y : Y) := univ.filter fun i => x ∈ (C i).1 ∧ y ∈ (C i).2
  have hcover := isCover_fun_iff.mp hC
  have hf : f x y = true ↔ (W x y).Nonempty := by
    constructor
    · intro h
      obtain ⟨i, hi, hj⟩ := hcover.2 x (Set.mem_univ x) y (Set.mem_univ y) h
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi, hj⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨hi, hj⟩ := (mem_filter.mp hi).2
      exact hcover.1 i x (Set.mem_univ x) hi y (Set.mem_univ y) hj
  have hfilter :
      D.filter (fun S => (∀ i ∈ S, x ∈ (C i).1) ∧ ∀ i ∈ S, y ∈ (C i).2) =
        (W x y).powerset.erase ∅ := by
    ext S
    simp only [mem_filter, mem_erase, mem_powerset]
    constructor
    · rintro ⟨hS, hx, hy⟩
      exact ⟨(mem_intersectionFamily.mp hS).1.ne_empty,
        fun i hi => mem_filter.mpr ⟨mem_univ i, hx i hi, hy i hi⟩⟩
    · rintro ⟨hS, hsub⟩
      have hxy : ∀ i ∈ S, x ∈ (C i).1 ∧ y ∈ (C i).2 :=
        fun i hi => (mem_filter.mp (hsub hi)).2
      exact ⟨mem_intersectionFamily.mpr
        ⟨ne_empty_iff_nonempty.mp hS, x, y, hxy⟩,
        fun i hi => (hxy i hi).1, fun i hi => (hxy i hi).2⟩
  rw [communicationMatrix_apply, ← sum_filter, hfilter, sum_powerset_erase_neg_one_pow_card]
  simp only [← hf]

/-- Original refinement of the overlap bound. Equal rectangles contribute a single rank-one
term, and when its signed weight is zero that term can be omitted altogether. -/
theorem IsCover.rank_le_intersectionSupport [Finite Y] [CommRing R] [StrongRankCondition R]
    {f : X → Y → Bool} {C : κ → Set X × Set Y}
    (hC : IsCover true (fun x y b => f x y = b) Set.univ Set.univ C) :
    (communicationMatrix R f).rank ≤ (intersectionSupport R C).card := by
  classical
  let key := fun S : Finset κ => ({x | ∀ i ∈ S, x ∈ (C i).1}, {y | ∀ i ∈ S, y ∈ (C i).2})
  let D := intersectionFamily C
  let w (P : Set X × Set Y) := ∑ S ∈ D with key S = P, (-1 : R) ^ (S.card + 1)
  let E := (D.image key).filter fun P => w P ≠ 0
  let U : Matrix X E R := fun x P => if x ∈ P.val.1 then 1 else 0
  let V : Matrix E Y R := fun P y => if y ∈ P.val.2 then w P.val else 0
  have hUV : communicationMatrix R f = U * V := by
    ext x y
    rw [hC.entry_eq_sum_intersectionFamily, Matrix.mul_apply]
    simp only [U, V, ite_mul, one_mul, zero_mul, ← ite_and]
    change (∑ S ∈ D, if x ∈ (key S).1 ∧ y ∈ (key S).2 then
      (-1 : R) ^ (S.card + 1) else 0) =
      ∑ P : E, if x ∈ P.val.1 ∧ y ∈ P.val.2 then w P.val else 0
    rw [sum_coe_sort E (fun P => if x ∈ P.1 ∧ y ∈ P.2 then w P else 0)]
    rw [← sum_fiberwise_of_maps_to (fun S hS => mem_image_of_mem key hS)]
    refine Eq.trans ?_ (sum_subset (s₁ := E) (s₂ := D.image key)
      (f := fun P => if x ∈ P.1 ∧ y ∈ P.2 then w P else 0) (filter_subset ..) ?_).symm
    · refine sum_congr rfl fun P _ => ?_
      unfold w
      by_cases h : x ∈ P.1 ∧ y ∈ P.2
      · rw [if_pos h]
        exact sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2, if_pos h]
      · rw [if_neg h]
        exact sum_eq_zero fun S hS => by rw [(mem_filter.mp hS).2, if_neg h]
    · intro P hP hn
      have hw : w P = 0 := Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hP, h⟩)
      simp [hw]
  rw [hUV]
  exact (Matrix.rank_mul_le_left U V).trans
    ((Matrix.rank_le_card_width U).trans_eq (Fintype.card_coe E))

/-- A rectangle cover factors the communication matrix through its nonempty jointly feasible
witness subsets. This retains the overlap pattern instead of only its maximum cardinality. -/
theorem IsCover.rank_le_intersectionFamily [Finite Y] [CommRing R] [StrongRankCondition R]
    {f : X → Y → Bool} {C : κ → Set X × Set Y}
    (hC : IsCover true (fun x y b => f x y = b) Set.univ Set.univ C) :
    (communicationMatrix R f).rank ≤ (intersectionFamily C).card := by
  classical
  refine (hC.rank_le_intersectionSupport (R := R)).trans ?_
  unfold intersectionSupport
  exact (card_filter_le ..).trans card_image_le

open Classical in
/-- A cover with at most `a` witnesses on each input has rank at most the sum of the first
`a` nonconstant binomial coefficients. This extends [GrolmuszTardos2003, Lemma 7] to every
nontrivial commutative ring and to zero ambiguity. -/
theorem IsCover.rank_le_sum_choose_of_ambiguity [Finite Y] [CommRing R] [StrongRankCondition R]
    {f : X → Y → Bool} {C : κ → Set X × Set Y} {a : ℕ}
    (hC : IsCover true (fun x y b => f x y = b) Set.univ Set.univ C)
    (hamb : ∀ x y, (univ.filter fun i => x ∈ (C i).1 ∧ y ∈ (C i).2).card ≤ a) :
    (communicationMatrix R f).rank ≤ ∑ j ∈ Icc 1 a, (Fintype.card κ).choose j := by
  classical
  have hsub : intersectionFamily C ⊆
      (Icc 1 a).biUnion (fun j => (univ : Finset κ).powersetCard j) := by
    intro S hS
    obtain ⟨hne, x, y, hxy⟩ := mem_intersectionFamily.mp hS
    have hsize : S.card ≤ a :=
      (card_le_card (show S ⊆ univ.filter (fun i => x ∈ (C i).1 ∧ y ∈ (C i).2) from
        fun i hi => mem_filter.mpr ⟨mem_univ i, hxy i hi⟩)).trans (hamb x y)
    exact mem_biUnion.mpr ⟨S.card,
      mem_Icc.mpr ⟨Nat.succ_le_of_lt (card_pos.mpr hne), hsize⟩,
      mem_powersetCard.mpr ⟨subset_univ S, rfl⟩⟩
  exact hC.rank_le_intersectionFamily.trans ((card_le_card hsub).trans
    (card_biUnion_le.trans_eq (by simp)))

/-- Every finite family of nonempty sets closed under nonempty subsets is realized as the
overlap family of a cover whose communication matrix has full rank.
Thus the structural bound is exactly sharp. -/
theorem exists_cover_with_rank_eq_card [CommRing R] [Nontrivial R]
    (D : Finset (Finset κ)) (hnonempty : ∀ S ∈ D, S.Nonempty)
    (hdown : ∀ S ∈ D, ∀ U ⊆ S, U.Nonempty → U ∈ D) :
    ∃ (f : D → D → Bool) (C : κ → Set D × Set D),
      IsCover true (fun x y b => f x y = b) Set.univ Set.univ C ∧
        intersectionFamily C = D ∧ (communicationMatrix R f).rank = D.card := by
  classical
  let f (S T : D) : Bool := decide (S.val ∩ T.val).Nonempty
  let C (i : κ) : Set D × Set D := ({S | i ∈ S.val}, {T | i ∈ T.val})
  refine ⟨f, C, isCover_fun_iff.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i S _ hi T _ hj
    exact decide_eq_true (show (S.val ∩ T.val).Nonempty from ⟨i, mem_inter.mpr ⟨hi, hj⟩⟩)
  · intro S _ T _ h
    obtain ⟨i, hi⟩ : (S.val ∩ T.val).Nonempty := of_decide_eq_true h
    exact ⟨i, (mem_inter.mp hi).1, (mem_inter.mp hi).2⟩
  · ext S
    rw [mem_intersectionFamily]
    constructor
    · rintro ⟨hne, T, U, hTU⟩
      exact hdown T.val T.prop S (fun i hi => (hTU i hi).1) hne
    · intro hS
      exact ⟨hnonempty S hS, ⟨S, hS⟩, ⟨S, hS⟩, fun _ hi => ⟨hi, hi⟩⟩
  · have hm : communicationMatrix R f = Matrix.intersectionMatrix R D := by
      ext S T
      simp [communicationMatrix_apply, f, Matrix.intersectionMatrix]
    rw [hm]
    exact Matrix.rank_intersectionMatrix D hnonempty hdown

end Cslib.Communication.Nondeterministic
