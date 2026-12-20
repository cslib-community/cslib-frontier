/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Simple Tabulation Exact `3`-Wise Independence and `4`-Tuple Dichotomy

Zero-`Real` finite counting characterizations of simple tabulation hashing ([PatrascuThorup2012])
over any finite additive commutative group `G`:

1. **Exact `k`-wise independence for `k ≤ 3`** (`isExactKWiseSimpleTab_of_le_three`): for `c ≥ 1`
   characters, every injective `j`-tuple (`j ≤ k`) of keys has exact uniform table fiber
   `|Tables| / |G| ^ j`.
2. **`4`-tuple `IsEvenQuad` dichotomy** (`simpleTab_fourTuple_dichotomy`): over any finite
   elementary abelian `2`-group, an injective `4`-tuple is uniformly `4`-wise independent when
   `¬ IsEvenQuad x` and collapses onto zero-sum outputs with uniform fiber `|Tables| / |G| ^ 3`
   when `IsEvenQuad x`.
3. **General `4`-wise classification** (`isExactFourWiseSimpleTab_iff`): over any finite
   `AddCommGroup G` with `|G| ≥ 2`, simple tabulation is `4`-wise independent iff
   `1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.simpleTabEvalGroup`: additive-group simple
  tabulation evaluation `∑ i : Fin c, T i (x i)`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsExactKWiseSimpleTab`: zero-`Real` exact
  `k`-wise uniformity predicate via fiber cardinalities.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsEvenQuad`: even-multiplicity
  (`XOR`-rectangle) predicate on `4`-tuples of keys.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.SimpleTabFourTupleDichotomy`: named `Prop`
  structure bundling the uniform non-even-quad branch and the zero-sum / `|G| ^ 3` even-quad branch.

## Main results

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactKWiseSimpleTab_of_le_three`: exact
  `k`-wise independence for `k ≤ 3` and `1 ≤ c`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.simpleTab_fourTuple_dichotomy`: exact
  `IsEvenQuad` `4`-tuple dichotomy over elementary abelian `2`-groups.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactFourWiseSimpleTab_iff`: exact `4`-wise
  classification `1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1)`.

## Implementation notes

* Evaluation on a fixed `k`-tuple `x` is an additive homomorphism `simpleTabHom x : (Fin c → α → G)
  →+ (Fin k → G)`, so uniform fiber cardinality follows immediately from surjectivity via
  `AddMonoidHom.card_filter_eq_mul_card_of_surjective`.
* Surjectivity is established uniformly via peeling (`exists_simpleTab_of_peeling`): whenever every
  nonempty subset of keys contains a key with a unique character in some coordinate, table entries
  can be adjusted inductively to hit any target `y : Fin k → G`.

## References

* [PatrascuThorup2012]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.Dictionary.CuckooAndTabulation

/-- Simple tabulation evaluation summing character-table lookups across `Fin c` in `G`. -/
@[expose] def simpleTabEvalGroup {c : ℕ} {α G : Type*} [AddCommGroup G]
    (T : Fin c → α → G) (x : Fin c → α) : G :=
  ∑ i : Fin c, T i (x i)

/-- Exact uniform `k`-wise independence expressed via zero-`Real` fiber cardinalities across all
tuple sizes `j ≤ k` (downward-closed so small key spaces cannot satisfy `k`-wise independence
vacuously when a smaller arity fails, e.g., the constant-`0` hash at `c = 0`). -/
@[expose] def IsExactKWiseSimpleTab (k c : ℕ) (α G : Type*)
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∀ j ≤ k, ∀ (x : Fin j → (Fin c → α)), Function.Injective x → ∀ y : Fin j → G,
    (Finset.univ.filter fun T : Fin c → α → G =>
      ∀ r : Fin j, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ j =
      Fintype.card (Fin c → α → G)

/-- Even-multiplicity (`XOR`-rectangle) predicate on four keys `x : Fin 4 → (Fin c → α)`. -/
@[expose] def IsEvenQuad {c : ℕ} {α : Type*} [DecidableEq α] (x : Fin 4 → (Fin c → α)) : Prop :=
  ∀ (i : Fin c) (a : α), Even (Finset.univ.filter fun r : Fin 4 => x r i = a).card

/-- Exact `4`-tuple independence dichotomy for simple tabulation over an elementary abelian
`2`-group: non-even quads are uniformly `4`-wise independent, while even quads satisfy the
zero-sum identity and are uniformly `3`-wise independent on zero-sum targets. -/
structure SimpleTabFourTupleDichotomy {c : ℕ} {α G : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : Fin 4 → (Fin c → α)) : Prop where
  /-- Non-even quads have exact uniform fiber `|Tables| / |G| ^ 4`. -/
  uniform_of_not_even :
    ¬ IsEvenQuad x → ∀ y : Fin 4 → G,
      (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ 4 =
        Fintype.card (Fin c → α → G)
  /-- On an even quad, every table's evaluations sum to `0`. -/
  sum_eq_zero_of_even :
    IsEvenQuad x → ∀ T : Fin c → α → G, ∑ r : Fin 4, simpleTabEvalGroup T (x r) = 0
  /-- On an even quad, fiber size is `|Tables| / |G| ^ 3` on zero-sum targets and `0` otherwise. -/
  fiber_of_even :
    IsEvenQuad x → ∀ y : Fin 4 → G,
      (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ 3 =
        if ∑ r : Fin 4, y r = 0 then Fintype.card (Fin c → α → G) else 0

section Peeling

variable {k c : ℕ} {α G : Type*}

private def simpleTabHom [AddCommGroup G]
    (x : Fin k → (Fin c → α)) : (Fin c → α → G) →+ (Fin k → G) where
  toFun T r := simpleTabEvalGroup T (x r)
  map_zero' := by
    ext r
    simp [simpleTabEvalGroup]
  map_add' T₁ T₂ := by
    ext r
    simp [simpleTabEvalGroup, Finset.sum_add_distrib]

private lemma exists_simpleTab_of_peeling [AddCommGroup G]
    (x : Fin k → (Fin c → α)) (S : Finset (Fin k))
    (hpeel : ∀ R ⊆ S, R.Nonempty →
      ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀)
    (y : Fin k → G) :
    ∃ T : Fin c → α → G, ∀ r ∈ S, simpleTabEvalGroup T (x r) = y r := by
  classical
  induction hn : S.card generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp hn
    exact ⟨0, fun _ hr => (Finset.notMem_empty _ hr).elim⟩
  | succ n ih =>
    -- Peel one key `r₀` with a unique character `(i₀, x r₀ i₀)` and match `S.erase r₀` first.
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r₀, hr₀, i₀, huniq⟩ := hpeel S Finset.Subset.rfl hne
    have hcard : (S.erase r₀).card = n := by
      rw [Finset.card_erase_of_mem hr₀, hn, Nat.add_sub_cancel]
    obtain ⟨T', hT'⟩ := ih (S.erase r₀)
      (fun R hR => hpeel R (hR.trans (Finset.erase_subset r₀ S))) hcard
    -- Adjust only table entry `(i₀, x r₀ i₀)` by `δ`, leaving all other keys in `S` unchanged.
    let δ : G := y r₀ - simpleTabEvalGroup T' (x r₀)
    let T : Fin c → α → G := fun i a =>
      if i = i₀ ∧ a = x r₀ i₀ then T' i a + δ else T' i a
    refine ⟨T, fun r hr => ?_⟩
    by_cases hrr : r = r₀
    · subst hrr
      have hsum : simpleTabEvalGroup T (x r) = simpleTabEvalGroup T' (x r) + δ := by
        unfold simpleTabEvalGroup
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ i ∈ Finset.univ.erase i₀, T i (x r i) =
            ∑ i ∈ Finset.univ.erase i₀, T' i (x r i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne_i : i ≠ i₀ := Finset.ne_of_mem_erase hi
          simp [T, hne_i]
        rw [hrest]
        simp only [T, and_self, ↓reduceIte]
        rw [add_right_comm]
      rw [hsum]
      simp [δ]
    · have hneq : x r i₀ ≠ x r₀ i₀ := huniq r hr hrr
      have hsame : simpleTabEvalGroup T (x r) = simpleTabEvalGroup T' (x r) := by
        unfold simpleTabEvalGroup
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i = i₀
        · subst hi
          simp [T, hneq]
        · simp [T, hi]
      rw [hsame]
      exact hT' r (Finset.mem_erase.mpr ⟨hrr, hr⟩)

private lemma exists_unique_coord_of_card_le_three
    (hc : 1 ≤ c) {x : Fin k → (Fin c → α)} (hinj : Function.Injective x)
    {R : Finset (Fin k)} (hne : R.Nonempty) (hcard : R.card ≤ 3) :
    ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀ := by
  have h1le : 1 ≤ R.card := Finset.card_pos.mpr hne
  by_cases h1 : R.card = 1
  · obtain ⟨r₀, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨r₀, Finset.mem_singleton_self r₀, ⟨0, hc⟩, fun r hr hne' => ?_⟩
    exact (hne' (Finset.mem_singleton.mp hr)).elim
  · by_cases h2 : R.card = 2
    · obtain ⟨r₀, r₁, hne01, rfl⟩ := Finset.card_eq_two.mp h2
      have hne_x : x r₀ ≠ x r₁ := fun h => hne01 (hinj h)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne_x
      refine ⟨r₀, Finset.mem_insert_self _ _, i₀, fun r hr hne' => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr1
      · exact (hne' rfl).elim
      · rw [Finset.mem_singleton.mp hr1]
        exact hi₀.symm
    · have h3 : R.card = 3 := by omega
      obtain ⟨r₀, r₁, r₂, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp h3
      have hne_x : x r₀ ≠ x r₁ := fun h => h01 (hinj h)
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne_x
      by_cases h20 : x r₂ i₀ = x r₀ i₀
      · refine ⟨r₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), i₀,
          fun r hr hne' => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hi₀
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · exact (hne' rfl).elim
          · rw [Finset.mem_singleton.mp hr'', h20]
            exact hi₀
      · refine ⟨r₀, Finset.mem_insert_self _ _, i₀, fun r hr hne' => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact (hne' rfl).elim
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · exact hi₀.symm
          · rw [Finset.mem_singleton.mp hr'']
            exact h20

private lemma filter_simpleTabHom_eq
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : Fin k → (Fin c → α)) (y : Fin k → G) :
    (Finset.univ.filter fun T : Fin c → α → G =>
      ∀ r : Fin k, simpleTabEvalGroup T (x r) = y r) =
    (Finset.univ.filter fun T : Fin c → α → G => simpleTabHom (G := G) x T = y) := by
  ext T
  simp [simpleTabHom, funext_iff]

end Peeling

/-- **Exact `k`-Wise Independence of Simple Tabulation for `k ≤ 3` and `1 ≤ c`**
([PatrascuThorup2012]) over every finite additive commutative group `G` (`hc : 1 ≤ c` excludes the
empty-sum failure at `k = 1, c = 0`). -/
theorem isExactKWiseSimpleTab_of_le_three {k c : ℕ} (hk : k ≤ 3) (hc : 1 ≤ c) (α G : Type*)
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsExactKWiseSimpleTab k c α G := by
  intro j hj x hinj y
  have hsurj : Function.Surjective (simpleTabHom (G := G) x) := by
    intro target
    obtain ⟨T, hT⟩ := exists_simpleTab_of_peeling x Finset.univ
      (fun R _ hne => exists_unique_coord_of_card_le_three hc hinj hne (by finset_card))
      target
    exact ⟨T, funext fun r => hT r (Finset.mem_univ r)⟩
  rw [filter_simpleTabHom_eq]
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    AddMonoidHom.card_filter_eq_mul_card_of_surjective (simpleTabHom (G := G) x) hsurj y

section FourTuple

variable {c : ℕ} {α G : Type*}

private lemma nsmul_eq_zero_of_even_of_add_self [AddCommGroup G]
    (hchar2 : ∀ g : G, g + g = 0) {n : ℕ} (hn : Even n) (g : G) : n • g = 0 := by
  rcases hn with ⟨m, rfl⟩
  rw [add_nsmul, hchar2]

/-- A non-even `4`-tuple has some coordinate value of odd multiplicity (`1` or `3`), yielding a
key whose character in that coordinate is unique among all four keys. -/
private lemma exists_unique_coord_of_not_isEvenQuad [DecidableEq α]
    {x : Fin 4 → (Fin c → α)} (hnotEven : ¬ IsEvenQuad x) :
    ∃ r₀ : Fin 4, ∃ i₀ : Fin c, ∀ r : Fin 4, r ≠ r₀ → x r i₀ ≠ x r₀ i₀ := by
  unfold IsEvenQuad at hnotEven
  push Not at hnotEven
  rcases hnotEven with ⟨i₀, a, ⟨m, hm⟩⟩
  let F := Finset.univ.filter fun r : Fin 4 => x r i₀ = a
  have hFcases : F.card = 1 ∨ (Finset.univ \ F).card = 1 := by
    change F.card = 2 * m + 1 at hm
    by_cases hF1 : F.card = 1
    · exact Or.inl hF1
    · exact Or.inr (by finset_card)
  rcases hFcases with hF1 | hFc
  · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hF1
    have hr₀F : r₀ ∈ F := hr₀ ▸ Finset.mem_singleton_self r₀
    have hxr₀ : x r₀ i₀ = a := (Finset.mem_filter.mp hr₀F).2
    refine ⟨r₀, i₀, fun r hne' heq => hne' ?_⟩
    have hrF : r ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq.trans hxr₀⟩
    exact Finset.mem_singleton.mp (hr₀ ▸ hrF)
  · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hFc
    have hr₀c : r₀ ∈ Finset.univ \ F := hr₀ ▸ Finset.mem_singleton_self r₀
    have hr₀notF : r₀ ∉ F := (Finset.mem_sdiff.mp hr₀c).2
    refine ⟨r₀, i₀, fun r hne' heq => hr₀notF ?_⟩
    have hrF : r ∈ F := by
      by_contra hrnotF
      exact hne' (Finset.mem_singleton.mp
        (hr₀ ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hrnotF⟩))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ r₀, heq.symm.trans (Finset.mem_filter.mp hrF).2⟩

/-- On an even quad over an elementary abelian `2`-group, every table evaluates to a zero-sum
`4`-tuple because each character lookup occurs an even number of times. -/
private lemma sum_simpleTabEvalGroup_eq_zero_of_isEvenQuad
    [Finite α] [DecidableEq α] [AddCommGroup G]
    (hchar2 : ∀ g : G, g + g = 0) {x : Fin 4 → (Fin c → α)} (heven : IsEvenQuad x)
    (T : Fin c → α → G) :
    ∑ r : Fin 4, simpleTabEvalGroup T (x r) = 0 := by
  have : Fintype α := Fintype.ofFinite α
  unfold simpleTabEvalGroup
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) (g := fun r => x r i)]
  refine Finset.sum_eq_zero fun a _ => ?_
  have hconst : ∑ r ∈ Finset.univ.filter fun r : Fin 4 => x r i = a, T i (x r i) =
      ∑ _r ∈ Finset.univ.filter fun r : Fin 4 => x r i = a, T i a :=
    Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
  rw [hconst, Finset.sum_const]
  exact nsmul_eq_zero_of_even_of_add_self hchar2 (heven i a) (T i a)

/-- **Exact `4`-Tuple Independence Dichotomy for Simple Tabulation** ([PatrascuThorup2012]):
over any finite elementary abelian `2`-group `G`, an injective `4`-tuple `x` has exact uniform
fiber `|Tables| / |G| ^ 4` when `¬ IsEvenQuad x`, and collapses onto `∑ r, y r = 0` with exact
fiber `|Tables| / |G| ^ 3` when `IsEvenQuad x`. -/
theorem simpleTab_fourTuple_dichotomy
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hchar2 : ∀ g : G, g + g = 0)
    {x : Fin 4 → (Fin c → α)} (hinj : Function.Injective x) :
    SimpleTabFourTupleDichotomy (G := G) x := by
  have hc : 1 ≤ c := by
    by_contra h0
    exact (by decide : (0 : Fin 4) ≠ 1) (hinj (funext fun i => absurd i.isLt (by omega)))
  refine ⟨?_, fun heven T => sum_simpleTabEvalGroup_eq_zero_of_isEvenQuad hchar2 heven T, ?_⟩
  · -- Non-even quad: peel the full `4`-element set once, then apply `≤ 3` peeling.
    intro hnotEven y
    have hpeel : ∀ R ⊆ (Finset.univ : Finset (Fin 4)), R.Nonempty →
        ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀ := by
      intro R _ hne
      by_cases hle3 : R.card ≤ 3
      · exact exists_unique_coord_of_card_le_three hc hinj hne hle3
      · have hRuniv : R = Finset.univ := by finset_card
        subst hRuniv
        obtain ⟨r₀, i₀, huniq⟩ := exists_unique_coord_of_not_isEvenQuad hnotEven
        exact ⟨r₀, Finset.mem_univ r₀, i₀, fun r _ => huniq r⟩
    have hsurj : Function.Surjective (simpleTabHom (G := G) x) := fun target => by
      obtain ⟨T, hT⟩ := exists_simpleTab_of_peeling x Finset.univ hpeel target
      exact ⟨T, funext fun r => hT r (Finset.mem_univ r)⟩
    rw [filter_simpleTabHom_eq]
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      AddMonoidHom.card_filter_eq_mul_card_of_surjective (simpleTabHom (G := G) x) hsurj y
  · -- Even quad: zero-sum targets reduce to the first three keys; non-zero-sum fibers are empty.
    intro heven y
    have hsumZero := sum_simpleTabEvalGroup_eq_zero_of_isEvenQuad (G := G) hchar2 heven
    by_cases hsumy : ∑ r : Fin 4, y r = 0
    · rw [ite_eq_left hsumy]
      have hflt :
          (Finset.univ.filter fun T : Fin c → α → G =>
            ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r) =
          (Finset.univ.filter fun T : Fin c → α → G =>
            ∀ r : Fin 3, simpleTabEvalGroup T (x r.castSucc) = y r.castSucc) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h r => h r.castSucc, fun h r => Fin.lastCases ?_ h r⟩
        have hT := hsumZero T
        rw [Fin.sum_univ_castSucc] at hT hsumy
        rw [Finset.sum_congr rfl fun i _ => h i] at hT
        exact add_left_cancel (hT.trans hsumy.symm)
      rw [hflt]
      exact isExactKWiseSimpleTab_of_le_three le_rfl hc α G 3 le_rfl
        (fun r => x r.castSucc) (hinj.comp (Fin.castSucc_injective 3)) (fun r => y r.castSucc)
    · rw [ite_eq_right hsumy]
      have hemp : (Finset.univ.filter fun T : Fin c → α → G =>
          ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T _ hT
        exact hsumy ((Finset.sum_congr rfl fun r _ => (hT r).symm).trans (hsumZero T))
      rw [hemp, Finset.card_empty, Nat.zero_mul]

/-- When `2 ≤ c` and `a₀ ≠ a₁`, the `2 × 2` rectangle in coordinates `0` and `1` forms an
injective `4`-tuple whose simple-tabulation outputs always satisfy the parallelogram identity. -/
private lemma exists_fourTuple_rect_relation [AddCommGroup G]
    (hc : 2 ≤ c) {a₀ a₁ : α} (hne_a : a₀ ≠ a₁) :
    ∃ x : Fin 4 → (Fin c → α),
      Function.Injective x ∧
      ∀ T : Fin c → α → G,
        simpleTabEvalGroup T (x 0) + simpleTabEvalGroup T (x 3) =
          simpleTabEvalGroup T (x 1) + simpleTabEvalGroup T (x 2) := by
  let x : Fin 4 → (Fin c → α) := fun r i =>
    match r.val with
    | 0 => a₀
    | 1 => if i.val = 0 then a₁ else a₀
    | 2 => if i.val = 1 then a₁ else a₀
    | _ => if i.val = 0 ∨ i.val = 1 then a₁ else a₀
  refine ⟨x, ?_, ?_⟩
  · intro r s hrs
    have h0 : x r ⟨0, by omega⟩ = x s ⟨0, by omega⟩ := congrFun hrs ⟨0, by omega⟩
    have h1 : x r ⟨1, by omega⟩ = x s ⟨1, by omega⟩ := congrFun hrs ⟨1, by omega⟩
    fin_cases r <;> fin_cases s <;> simp only [x, ↓reduceIte, or_false, or_true,
      Nat.one_ne_zero, Nat.zero_ne_one] at h0 h1 <;>
      first | rfl | exact (hne_a h0).elim | exact (hne_a h0.symm).elim |
        exact (hne_a h1).elim | exact (hne_a h1.symm).elim
  · intro T
    simp only [simpleTabEvalGroup, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change T i a₀ + T i (if i.val = 0 ∨ i.val = 1 then a₁ else a₀) =
      T i (if i.val = 0 then a₁ else a₀) + T i (if i.val = 1 then a₁ else a₀)
    by_cases h0 : i.val = 0
    · simp [h0, add_comm]
    · by_cases h1 : i.val = 1
      · simp [h1]
      · simp [h0, h1]

/-- **Exact `4`-Wise Classification** ([PatrascuThorup2012]): for any finite additive commutative
group `G` with `2 ≤ Fintype.card G`, simple tabulation on `Fin c → α` is `4`-wise independent iff
`1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1)`. In particular, `c = 0` fails (`1`-wise independence fails
since the empty sum is constantly `0`). -/
theorem isExactFourWiseSimpleTab_iff
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) :
    IsExactKWiseSimpleTab 4 c α G ↔ 1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1) := by
  constructor
  · -- Forward: `c = 0` fails at arity `1`; if `c ≥ 2` and `|α| ≥ 2`, the `2 × 2` rectangle fails.
    intro h4
    obtain ⟨g₁, g₂, hne_g⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card G)
    have hdom_pos : 0 < Fintype.card (Fin c → α → G) := by
      rw [Fintype.card_fun, Fintype.card_fun]
      exact Nat.pow_pos (Nat.pow_pos (by omega))
    have hc1 : 1 ≤ c := by
      by_contra hc0
      obtain rfl : c = 0 := by omega
      have h1 := h4 1 (by decide) (fun _ => Fin.elim0) (fun r s _ => Subsingleton.elim r s)
        (fun _ => g₁ - g₂)
      have hemp : (Finset.univ.filter fun T : Fin 0 → α → G =>
          ∀ r : Fin 1, simpleTabEvalGroup T Fin.elim0 = g₁ - g₂) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun T _ hT =>
          sub_ne_zero.mpr hne_g (by simpa [simpleTabEvalGroup] using (hT 0).symm)
      rw [hemp, Finset.card_empty, Nat.zero_mul] at h1
      omega
    refine ⟨hc1, ?_⟩
    by_contra h
    push Not at h
    rcases h with ⟨hc_ne1, hα2⟩
    obtain ⟨a₀, a₁, hne_a⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
    obtain ⟨x, hinj, hrect⟩ := exists_fourTuple_rect_relation (c := c) (G := G) (by omega) hne_a
    let y : Fin 4 → G := fun r => if r = 0 then g₁ - g₂ else 0
    have hemp : (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun T _ hT => by
        have hr := hrect T
        rw [hT 0, hT 1, hT 2, hT 3] at hr
        simp only [y, ↓reduceIte, Fin.reduceEq, add_zero] at hr
        exact sub_ne_zero.mpr hne_g hr
    have h4y := h4 4 le_rfl x hinj y
    rw [hemp, Finset.card_empty, Nat.zero_mul] at h4y
    omega
  · -- Backward: `c = 1` is a single lookup table (fully independent); `|α| ≤ 1` has `j ≤ 1`.
    rintro ⟨hc, rfl | hα1⟩ j hj x hinj y
    · have hsurj : Function.Surjective (simpleTabHom (G := G) x) := fun target => by
        obtain ⟨T, hT⟩ := exists_simpleTab_of_peeling x Finset.univ
          (fun R _ ⟨r₀, hr₀⟩ => ⟨r₀, hr₀, 0, fun r _ hne hEq =>
            hne (hinj (funext fun i => Subsingleton.elim i 0 ▸ hEq))⟩)
          target
        exact ⟨T, funext fun r => hT r (Finset.mem_univ r)⟩
      rw [filter_simpleTabHom_eq]
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        AddMonoidHom.card_filter_eq_mul_card_of_surjective (simpleTabHom (G := G) x) hsurj y
    · have hj1 : j ≤ 1 := by
        have hle : j ≤ Fintype.card α ^ c := by
          simpa only [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective x hinj
        exact hle.trans ((Nat.pow_le_pow_left hα1 c).trans_eq (one_pow c))
      exact isExactKWiseSimpleTab_of_le_three (by omega) hc α G j le_rfl x hinj y

end FourTuple

end Cslib.DataStructure.Dictionary.CuckooAndTabulation
