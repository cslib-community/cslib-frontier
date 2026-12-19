/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Matroid.NashWilliamsAndRadoTransversal.FrankIntersection

import CslibFrontier.Algorithms.Lean.Matroid.Intersection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Rado's Matroid Transversal Theorems and Weighted Potential Duality

Unweighted defect min–max ([Rado1942]; [Ore1955]), Rado's matroid transversal `iff` criterion
([Rado1942]), and pure-`ℤ` (`assert_not_exists Real`) weighted Rado transversal potential duality
([Frank1981]; [Schrijver2003]), derived from unweighted and weighted two-matroid intersection.

## Main results

* `Cslib.Combinatorics.MatroidDuality.rado_partial_transversal_minmax`: Rado–Ore defect min–max
  theorem for finite families of finite sets in an arbitrary matroid `M`.
* `Cslib.Combinatorics.MatroidDuality.rado_transversal_iff`: Rado's (1942) matroid transversal
  criterion for a finite index type `ι`.
* `Cslib.Combinatorics.MatroidDuality.rado_weighted_transversal_duality`: pure-`ℤ` weak and strong
  potential duality between weighted `M`-independent partial transversals and potentials `(p, u)`.

## References

* [A. Frank, *A Weighted Matroid Intersection Algorithm*][Frank1981] (*J. Algorithms* 2(4), 1981,
  pp. 328–336)
* [Ø. Ore, *Graphs and Matching Theorems*][Ore1955] (*Duke Math. J.* 22, 1955, pp. 625–639)
* [R. Rado, *A Theorem on Independence Relations*][Rado1942] (*Quart. J. Math.* os-13(1), 1942,
  pp. 83–89)
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.MatroidDuality

open scoped BigOperators
open Cslib.Algorithms.Lean.Matroid (unitPartitionMatroid unitPartitionMatroid_indep_iff
  unitPartitionMatroid_eRk exists_commonIndep_card_eq_eRk_add_eRk)

universe u v

private theorem commonIndep_to_partialTransversal {E : Type u} {ι : Type v}
    (M : Matroid E) (A : ι → Finset E) {S : Finset (ι × E)}
    (hall : ∀ p ∈ S, p.snd ∈ A p.fst)
    (hinj₁ : Set.InjOn Prod.fst (S : Set (ι × E)))
    (h2 : (M.comap (Prod.snd : ι × E → E)).Indep (S : Set (ι × E))) :
    ∃ (J : Finset ι) (f : J → E),
      J.card = S.card ∧ Function.Injective f ∧ (∀ j : J, f j ∈ A j.val) ∧
      M.Indep (Set.range f) ∧
      ∀ w : ι → E → ℤ, (∑ j : J, w j.val (f j)) = ∑ p ∈ S, w p.fst p.snd := by
  classical
  rcases Matroid.comap_indep_iff.mp h2 with ⟨hindM, hinj₂⟩
  let J : Finset ι := S.image Prod.fst
  have hex (j : J) : ∃ p ∈ S, p.fst = j.val := Finset.mem_image.mp j.property
  let pairOf (j : J) : ι × E := (hex j).choose
  have hmem (j : J) : pairOf j ∈ S := (hex j).choose_spec.1
  have hfst (j : J) : (pairOf j).fst = j.val := (hex j).choose_spec.2
  have hpair_inj : Function.Injective pairOf := fun a b h =>
    Subtype.ext ((hfst a).symm.trans ((congrArg Prod.fst h).trans (hfst b)))
  have hrange : Set.range (fun j : J => (pairOf j).snd) = Prod.snd '' (S : Set (ι × E)) := by
    ext e
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨j, hj⟩ => ⟨pairOf j, hmem j, hj⟩, fun ⟨p, hpS, hp⟩ =>
      let j : J := ⟨p.fst, Finset.mem_image_of_mem Prod.fst hpS⟩
      ⟨j, (congrArg Prod.snd (hinj₁ (hmem j) hpS (hfst j))).trans hp⟩⟩
  refine ⟨J, fun j => (pairOf j).snd, Finset.card_image_of_injOn hinj₁,
    fun a b hab => hpair_inj (hinj₂ (hmem a) (hmem b) hab),
    fun j => hfst j ▸ hall (pairOf j) (hmem j), hrange ▸ hindM, fun w =>
      Finset.sum_bij (fun j _ => pairOf j) (fun j _ => hmem j) (fun _ _ _ _ h => hpair_inj h)
        (fun p hpS => ⟨⟨p.fst, Finset.mem_image_of_mem Prod.fst hpS⟩, Finset.mem_univ _,
          hinj₁ (hmem _) hpS (hfst _)⟩)
        (fun j _ => by rw [hfst j])⟩

private theorem rado_partial_transversal_weak {E : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid E) (A : ι → Finset E) (J : Finset ι) (f : J → E) (K : Finset ι)
    (hf_inj : Function.Injective f) (hfA : ∀ j : J, f j ∈ A j.val)
    (hInd : M.Indep (Set.range f)) :
    (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ K, (A i : Set E)) +
      ((Fintype.card ι - K.card : ℕ) : ℕ∞) := by
  classical
  let J₁ : Finset J := Finset.univ.filter fun j : J => j.val ∈ K
  let J₂ : Finset J := Finset.univ.filter fun j : J => j.val ∉ K
  have hsplit : J₁.card + J₂.card = J.card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset J)) fun j : J => j.val ∈ K
  have hJ₁_le : (J₁.card : ℕ∞) ≤ M.eRk (⋃ i ∈ K, (A i : Set E)) := by
    rw [← Finset.card_image_of_injective J₁ hf_inj, ← Set.encard_coe_eq_coe_finsetCard]
    refine (hInd.subset fun _ he => ?_).encard_le_eRk_of_subset fun _ he => ?_
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨j, rfl⟩
    · obtain ⟨j, hj₁, rfl⟩ := Finset.mem_image.mp he
      exact Set.mem_iUnion₂.mpr ⟨j.val, (Finset.mem_filter.mp hj₁).2, hfA j⟩
  have hJ₂_le : J₂.card ≤ Fintype.card ι - K.card := by
    rw [← Finset.card_compl, ← Finset.card_image_of_injective J₂ Subtype.val_injective]
    exact Finset.card_le_card fun _ hi => by
      obtain ⟨j, hj₂, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_compl.mpr (Finset.mem_filter.mp hj₂).2
  rw [← hsplit, Nat.cast_add]
  exact add_le_add hJ₁_le (Nat.cast_le.mpr hJ₂_le)

/-- **Rado–Ore Defect Matroid Transversal Min–Max Theorem** ([Rado1942]; [Ore1955];
[Schrijver2003]): for any matroid `M : Matroid E` (with arbitrary ground set `M.E`) and finite
family of finite sets `A : ι → Finset E`, the maximum domain size `J₀.card` of an injective
`M`-independent partial transversal `f : J₀ → E` (`f j ∈ A j.val`) equals
`min_{K ⊆ ι} (M.eRk (⋃ i ∈ K, A i) + (|ι| - |K|))`. -/
theorem rado_partial_transversal_minmax {E : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid E) (A : ι → Finset E) :
    (∀ (J : Finset ι) (f : J → E) (K : Finset ι),
      Function.Injective f → (∀ j : J, f j ∈ A j.val) →
      M.Indep (Set.range f) →
      (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ K, (A i : Set E)) +
        ((Fintype.card ι - K.card : ℕ) : ℕ∞)) ∧
    ∃ (J₀ K : Finset ι) (f : J₀ → E),
      Function.Injective f ∧ (∀ j : J₀, f j ∈ A j.val) ∧
      M.Indep (Set.range f) ∧
      (J₀.card : ℕ∞) = M.eRk (⋃ i ∈ K, (A i : Set E)) +
        ((Fintype.card ι - K.card : ℕ) : ℕ∞) := by
  classical
  refine ⟨fun J f K => rado_partial_transversal_weak M A J f K, ?_⟩
  let inc : Finset (ι × E) := Finset.univ.biUnion fun i => (A i).image (Prod.mk i)
  have hmem_inc : ∀ p : ι × E, p ∈ inc ↔ p.snd ∈ A p.fst := fun ⟨i, e⟩ => by
    simp only [inc, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, he, hi, heq⟩ => hi ▸ heq ▸ he, fun he => ⟨i, e, he, rfl, rfl⟩⟩
  obtain ⟨S, U, _, hmax, hsep⟩ := exists_commonIndep_card_eq_eRk_add_eRk
    (M.comap (Prod.snd : ι × E → E)) (unitPartitionMatroid (Prod.fst : ι × E → ι)) inc
  obtain ⟨J₀, f, hJ₀_card, hf_inj, hfA, hInd, _⟩ := commonIndep_to_partialTransversal M A
    (fun p hp => (hmem_inc p).mp (hmax.1 hp))
    (unitPartitionMatroid_indep_iff.mp hmax.2.1.indep_right) hmax.2.1.indep_left
  let K : Finset ι := Finset.univ.filter fun i => ∀ e ∈ A i, (i, e) ∈ U
  have hrk₁ : M.eRk (⋃ i ∈ K, (A i : Set E)) ≤ (M.comap Prod.snd).eRk (U : Set (ι × E)) := by
    rw [Matroid.eRk_comap]
    exact M.eRk_mono fun e he => by
      obtain ⟨i, hiK, heA⟩ := Set.mem_iUnion₂.mp he
      exact ⟨(i, e), (Finset.mem_filter.mp hiK).2 e heA, rfl⟩
  have hrk₂ : ((Fintype.card ι - K.card : ℕ) : ℕ∞) ≤
      (unitPartitionMatroid Prod.fst).eRk ((inc \ U : Finset (ι × E)) : Set (ι × E)) := by
    rw [← Finset.card_compl, ← Set.encard_coe_eq_coe_finsetCard, unitPartitionMatroid_eRk]
    refine Set.encard_mono fun i hiKc => ?_
    have hiK : i ∉ K := Finset.mem_compl.mp hiKc
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hiK
    obtain ⟨e, heA, heU⟩ := hiK
    exact ⟨(i, e), Finset.mem_sdiff.mpr ⟨(hmem_inc (i, e)).mpr heA, heU⟩, rfl⟩
  exact ⟨J₀, K, f, hf_inj, hfA, hInd,
    le_antisymm (rado_partial_transversal_weak M A J₀ f K hf_inj hfA hInd)
      ((add_le_add hrk₁ hrk₂).trans_eq (hsep.symm.trans (by rw [hJ₀_card])))⟩

/-- **Rado's Matroid Transversal Theorem** ([Rado1942]): for a finite index type `ι`, a matroid
`M : Matroid E` (with arbitrary ground set `M.E`), and a family `A : ι → Finset E`, `A` admits an
injective `M`-independent transversal `f : ι → E` (`∀ i, f i ∈ A i`) if and only if
`(J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, A i)` for every `J : Finset ι`. -/
theorem rado_transversal_iff {E : Type u} {ι : Type v} [Finite ι]
    (M : Matroid E) (A : ι → Finset E) :
    (∃ f : ι → E, Function.Injective f ∧ (∀ i : ι, f i ∈ A i) ∧ M.Indep (Set.range f)) ↔
      ∀ J : Finset ι, (J.card : ℕ∞) ≤ M.eRk (⋃ i ∈ J, (A i : Set E)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨f, hf_inj, hfA, hInd⟩ J
    rw [← Set.encard_coe_eq_coe_finsetCard, ← hf_inj.encard_image (J : Set ι)]
    exact (hInd.subset (Set.image_subset_range f _)).encard_le_eRk_of_subset
      fun _ ⟨i, hiJ, hi⟩ => hi ▸ Set.mem_iUnion₂.mpr ⟨i, hiJ, hfA i⟩
  · intro hall
    obtain ⟨J₀, K, f, hf_inj, hfA, hInd, hJ₀_eq⟩ := (rado_partial_transversal_minmax M A).2
    have hle : (Fintype.card ι : ℕ∞) ≤ (J₀.card : ℕ∞) := by
      rw [hJ₀_eq]
      conv_lhs => rw [← Nat.add_sub_cancel' (Finset.card_le_univ K), Nat.cast_add]
      exact add_le_add (hall K) le_rfl
    have hJ₀_univ : J₀ = Finset.univ :=
      Finset.eq_univ_of_card J₀ (le_antisymm (Finset.card_le_univ J₀) (Nat.cast_le.mp hle))
    have hrange : Set.range (fun i : ι => f ⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩) = Set.range f :=
      Set.ext fun _ => ⟨fun ⟨i, hi⟩ => ⟨⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩, hi⟩,
        fun ⟨j, hj⟩ => ⟨j.val, hj⟩⟩
    exact ⟨fun i => f ⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩,
      fun _ _ h => congrArg Subtype.val (hf_inj h),
      fun i => hfA ⟨i, hJ₀_univ ▸ Finset.mem_univ i⟩, hrange.symm ▸ hInd⟩

private def posSup {α : Type*} (S : Finset α) (f : α → ℤ) : ℤ :=
  (insert (0 : ℤ) (S.image f)).max' (Finset.insert_nonempty 0 _)

private theorem posSup_nonneg {α : Type*} (S : Finset α) (f : α → ℤ) : 0 ≤ posSup S f :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

private theorem le_posSup {α : Type*} {S : Finset α} {f : α → ℤ} {a : α} (ha : a ∈ S) :
    f a ≤ posSup S f :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f ha))

private theorem exists_mem_eq_posSup {α : Type*} {S : Finset α} {f : α → ℤ}
    (hpos : 0 < posSup S f) : ∃ a ∈ S, posSup S f = f a := by
  have hmem := (Finset.mem_insert.mp (Finset.max'_mem _ _)).resolve_left hpos.ne'
  obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
  exact ⟨a, ha, heq.symm⟩

private theorem sum_le_maxIndepWeight_of_pick {α β : Type*} [DecidableEq β]
    {N : Matroid β} [N.Finite] {T : Finset α} {f : α → ℤ} {w : β → ℤ}
    (hf : ∀ x ∈ T, 0 ≤ f x) (pick : {x // x ∈ T.filter fun x => 0 < f x} → β)
    (hinj : Function.Injective pick) (heq : ∀ x, w (pick x) = f x.val)
    (hind : N.Indep ((Finset.univ.image pick : Finset β) : Set β)) :
    ∑ x ∈ T, f x ≤ maxIndepWeight N w := by
  have hfilt : ∑ x ∈ T.filter fun x => 0 < f x, f x = ∑ x ∈ T, f x :=
    Finset.sum_subset (Finset.filter_subset _ T) fun x hxT hxnot =>
      le_antisymm (not_lt.mp fun h => hxnot (Finset.mem_filter.mpr ⟨hxT, h⟩)) (hf x hxT)
  have himg : ∑ q ∈ Finset.univ.image pick, w q = ∑ x ∈ T.filter fun x => 0 < f x, f x := by
    rw [Finset.sum_image fun _ _ _ _ h => hinj h, Finset.sum_congr rfl fun x _ => heq x]
    simpa only [Finset.univ_eq_attach] using (T.filter fun x => 0 < f x).sum_attach f
  rw [← hfilt, ← himg]
  exact sum_le_maxIndepWeight w hind

private theorem rado_weighted_weak {E : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid E) [M.Finite] (A : ι → Finset E) (w : ι → E → ℤ)
    (J' : Finset ι) (f' : J' → E) (p' : ι → ℤ) (u' : E → ℤ)
    (hf'_inj : Function.Injective f') (hf'A : ∀ j : J', f' j ∈ A j.val)
    (hInd' : M.Indep (Set.range f')) (hp'_nn : ∀ i : ι, 0 ≤ p' i)
    (hcov : ∀ i : ι, ∀ e ∈ A i, w i e ≤ p' i + u' e) :
    (∑ j : J', w j.val (f' j)) ≤ (∑ i : ι, p' i) + maxIndepWeight M u' := by
  classical
  have hstep : (∑ j : J', w j.val (f' j)) ≤ (∑ j : J', p' j.val) + ∑ j : J', u' (f' j) :=
    (Finset.sum_le_sum fun j _ => hcov j.val (f' j) (hf'A j)).trans_eq Finset.sum_add_distrib
  have hp_le : (∑ j : J', p' j.val) ≤ ∑ i : ι, p' i :=
    (by simpa only [Finset.univ_eq_attach] using J'.sum_attach p' :
      (∑ j : J', p' j.val) = ∑ i ∈ J', p' i).trans_le (Finset.sum_le_univ_sum_of_nonneg hp'_nn)
  have hu_le : (∑ j : J', u' (f' j)) ≤ maxIndepWeight M u' := by
    rw [← Finset.sum_image fun _ _ _ _ h => hf'_inj h]
    exact sum_le_maxIndepWeight u'
      (by simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hInd')
  linarith

/-- **Weighted Rado Transversal Pure-`ℤ` Potential Duality** ([Rado1942]; [Frank1981];
[Schrijver2003]): for a finite matroid `M : Matroid E` (with arbitrary ground set `M.E`), finite
family `A : ι → Finset E`, and arbitrary incidence weights `w : ι → E → ℤ`, weak and strong duality
hold between injective `M`-independent partial transversals and non-negative index potentials
`p : ι → ℤ` (`p ≥ 0`) paired with element potentials `u : E → ℤ` satisfying `w i e ≤ p i + u e`
for all `e ∈ A i`. -/
theorem rado_weighted_transversal_duality {E : Type u} {ι : Type v} [Fintype ι]
    (M : Matroid E) [M.Finite] (A : ι → Finset E) (w : ι → E → ℤ) :
    (∀ (J' : Finset ι) (f' : J' → E) (p' : ι → ℤ) (u' : E → ℤ),
      Function.Injective f' → (∀ j : J', f' j ∈ A j.val) → M.Indep (Set.range f') →
      (∀ i : ι, 0 ≤ p' i) → (∀ i : ι, ∀ e ∈ A i, w i e ≤ p' i + u' e) →
      (∑ j : J', w j.val (f' j)) ≤ (∑ i : ι, p' i) + maxIndepWeight M u') ∧
    ∃ (J : Finset ι) (f : J → E) (p : ι → ℤ) (u : E → ℤ),
      Function.Injective f ∧ (∀ j : J, f j ∈ A j.val) ∧ M.Indep (Set.range f) ∧
      (∀ i : ι, 0 ≤ p i) ∧ (∀ i : ι, ∀ e ∈ A i, w i e ≤ p i + u e) ∧
      (∑ j : J, w j.val (f j)) = (∑ i : ι, p i) + maxIndepWeight M u := by
  classical
  refine ⟨fun J' f' p' u' => rado_weighted_weak M A w J' f' p' u', ?_⟩
  let M₁ : Matroid (ι × E) :=
    (unitPartitionMatroid (Prod.fst : ι × E → ι)).restrict {q : ι × E | q.snd ∈ A q.fst}
  let M₂ : Matroid (ι × E) := M.comap (Prod.snd : ι × E → E)
  have : M₁.Finite := ⟨(Set.finite_iUnion fun i : ι => (A i).finite_toSet.image (Prod.mk i)).subset
    fun ⟨i, e⟩ he => Set.mem_iUnion.mpr ⟨i, e, he, rfl⟩⟩
  have : M₂.Finite := ⟨(Set.finite_univ.prod M.ground_finite).subset fun _ hq =>
    ⟨Set.mem_univ _, hq⟩⟩
  obtain ⟨S, w₁, w₂, hS₁, hS₂, hw_split, hS_opt⟩ :=
    (frank_maxWeight_eq_min_optSum M₁ M₂ fun q : ι × E => w q.1 q.2).2
  rcases Matroid.restrict_indep_iff.mp hS₁ with ⟨hS₁_part, hS₁_sub⟩
  obtain ⟨J, f, _, hf_inj, hfA, hInd, hf_sum⟩ := commonIndep_to_partialTransversal M A
    (fun _ hq => hS₁_sub hq) (unitPartitionMatroid_indep_iff.mp hS₁_part) hS₂
  let p (i : ι) : ℤ := posSup (A i) fun e => w₁ (i, e)
  let fib (e : E) : Finset ι := Finset.univ.filter fun i : ι => e ∈ A i
  let u (e : E) : ℤ := posSup (fib e) fun i => w₂ (i, e)
  have hcov (i : ι) (e : E) (heA : e ∈ A i) : w i e ≤ p i + u e := by
    have h1 : w₁ (i, e) ≤ p i := le_posSup heA
    have h2 : w₂ (i, e) ≤ u e := le_posSup (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heA⟩)
    linarith [hw_split (i, e)]
  have hp_sum_le : (∑ i : ι, p i) ≤ maxIndepWeight M₁ w₁ := by
    have hex (i : {x // x ∈ Finset.univ.filter fun i => 0 < p i}) :
        ∃ e ∈ A i.val, p i.val = w₁ (i.val, e) :=
      exists_mem_eq_posSup (Finset.mem_filter.mp i.property).2
    refine sum_le_maxIndepWeight_of_pick (fun i _ => posSup_nonneg _ _)
      (fun i => (i.val, (hex i).choose)) (fun _ _ h => Subtype.ext (congrArg Prod.fst h))
      (fun i => (hex i).choose_spec.2.symm) ?_
    rw [Matroid.restrict_indep_iff, unitPartitionMatroid_indep_iff]
    refine ⟨fun _ hq₁ _ hq₂ hfst => ?_, fun _ hq => ?_⟩
    · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq₂
      rw [Subtype.ext hfst]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      exact (hex i).choose_spec.1
  have hu_opt_le : maxIndepWeight M u ≤ maxIndepWeight M₂ w₂ :=
    maxIndepWeight_le_iff.mpr fun K hK => by
      have hex (e : {x // x ∈ K.filter fun e => 0 < u e}) :
          ∃ i ∈ fib e.val, u e.val = w₂ (i, e.val) :=
        exists_mem_eq_posSup (Finset.mem_filter.mp e.property).2
      refine sum_le_maxIndepWeight_of_pick (fun e _ => posSup_nonneg _ _)
        (fun e => ((hex e).choose, e.val)) (fun _ _ h => Subtype.ext (congrArg Prod.snd h))
        (fun e => (hex e).choose_spec.2.symm) ?_
      rw [Matroid.comap_indep_iff]
      refine ⟨hK.subset fun _ ⟨_, hq, he⟩ => ?_, fun _ hq₁ _ hq₂ hsnd => ?_⟩
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
        exact he ▸ (Finset.mem_filter.mp x.property).1
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq₁
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq₂
        rw [Subtype.ext hsnd]
  exact ⟨J, f, p, u, hf_inj, hfA, hInd, fun i => posSup_nonneg _ _, hcov,
    by linarith [rado_weighted_weak M A w J f p u hf_inj hfA hInd (fun i => posSup_nonneg _ _) hcov,
      hf_sum w]⟩

end Cslib.Combinatorics.MatroidDuality
