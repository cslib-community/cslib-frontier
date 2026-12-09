/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.ImprovedSunflower
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Antichain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wreath-product and hemi-icosahedron sunflower and spread lower bounds

The Erdős–Rado sunflower lemma (`Cslib.containsSunflower_of_forall_card_le`, [ErdosRado1960]) and
the Alweiss–Lovett–Wu–Zhang improved sunflower lemma
(`Cslib.containsSunflower_of_improvedSunflowerBound_lt`, [AlweissLovettWuZhang2021]) bound the
threshold for `p`-petal sunflowers and `κ`-spread families. The product-graph construction
`Cslib.Sunflower.graphFamily` (`CslibFrontier/Foundations/Combinatorics/Sunflower/LowerBound.lean`)
achieves `(p - 1) ^ w` sets without a `p`-sunflower (`2 ^ w` for `p = 3`, and spread `1` for `p = 2`
pairwise-intersecting families).

Following the wreath/substitution construction for `3`-sunflower-free set systems (after
[AbbottHansonSauer1972]), this module formalizes:

1. **Base designs (`hemiIcosahedron`, `doubleHemi`):** the `10`-block `2-(6, 3, 2)`
   hemi-icosahedron design on `Fin 6` (simultaneously pairwise intersecting and `3`-sunflower-free,
   `2`-spread) and its disjoint double `doubleHemi` of `20` triples on `Fin 12` (matching
   `f(3, 3) = 20`, `3`-sunflower-free).
2. **General wreath product (`wreath`):** substitution composition `wreath A B` replacing each
   element of a block of `A` by an independent block of `B`, preserving uniformity, pairwise
   intersection (`pairwiseIntersecting_wreath`), `3`-sunflower-freeness
   (`not_containsSunflower_three_wreath`), and spreadness via an exact link-counting factorization
   (`card_filter_wreath`, `isSpread_wreath_of_isSpread_outer`).
3. **Iterated hemi-icosahedron wreaths (`hemiWreath10`, `hemiWreath20`):** `3 ^ k`-uniform families
   of cardinalities `10 ^ ((3 ^ k - 1) / 2)` (simultaneously pairwise intersecting and
   `3`-sunflower-free) and `2 * 10 ^ ((3 ^ k - 1) / 2)` (`3`-sunflower-free), with exact
   tree-potential spread bounds (`hemiWreath10_link_potential`, `isSpread_hemiWreath10`,
   `isSpread_hemiWreath20`), sharpness (`not_isSpread_hemiWreath10_of_lt`,
   `not_isSpread_hemiWreath20_of_lt`), explicit witness `3 < hemiWreathSpread 2` (`20000 ^ (1 / 9)`
   at `w = 9`), and convergence `hemiWreathSpread k → √10` (`tendsto_hemiWreathSpread_sqrt_ten`).

## Source-to-Lean mapping

* `2-(6, 3, 2)` hemi-icosahedron `H₁₀` (`10` triples) ↦ `Cslib.Sunflower.hemiIcosahedron`
* Disjoint double `H₂₀ = H₁₀ ⊔ H₁₀` (`20` triples) ↦ `Cslib.Sunflower.doubleHemi`
* Wreath/substitution composition `A ∘ B` ↦ `Cslib.Sunflower.wreath`
* Iterated wreath `H₁₀^{∘ k}` ↦ `Cslib.Sunflower.hemiWreath10`
* Doubled iterated wreath `H₂₀ ∘ H₁₀^{∘ (k - 1)}` ↦ `Cslib.Sunflower.hemiWreath20`
* Exact spread threshold `(2 * 10 ^ ((3 ^ k - 1) / 2)) ^ (1 / 3 ^ k)` ↦
  `Cslib.Sunflower.hemiWreathSpread`

## References

* [P. Erdős, R. Rado, *Intersection theorems for systems of sets*][ErdosRado1960]
* [R. Alweiss, S. Lovett, K. Wu, J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [H. L. Abbott, D. Hanson, N. Sauer, *Intersection theorems for systems of
  sets*][AbbottHansonSauer1972]
-/

public section

namespace Cslib

namespace Sunflower

open Finset

/-! ### Pairwise-intersecting families and disjoint-union preservation -/

section PairwiseIntersecting

variable {α : Type*} [DecidableEq α]

/-- A set family is *pairwise intersecting* if every two members share at least one element. -/
@[expose] def PairwiseIntersecting (F : Finset (Finset α)) : Prop :=
  ∀ s ∈ F, ∀ t ∈ F, (s ∩ t).Nonempty

/-- Every member of a pairwise-intersecting family is nonempty. -/
theorem PairwiseIntersecting.nonempty_of_mem {F : Finset (Finset α)} (hF : PairwiseIntersecting F)
    {s : Finset α} (hs : s ∈ F) : s.Nonempty := by
  simpa only [inter_self] using hF s hs s hs

/-- Mapping a family along an injective embedding preserves `PairwiseIntersecting`. -/
theorem PairwiseIntersecting.image_map {β : Type*} [DecidableEq β] {F : Finset (Finset α)}
    (hF : PairwiseIntersecting F) (e : α ↪ β) :
    PairwiseIntersecting (F.image (Finset.map e)) := by
  intro s hs t ht
  obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hs
  obtain ⟨t₀, ht₀, rfl⟩ := mem_image.1 ht
  obtain ⟨x, hx⟩ := hF s₀ hs₀ t₀ ht₀
  obtain ⟨hxs, hxt⟩ := mem_inter.1 hx
  exact ⟨e x, mem_inter.2 ⟨mem_map.2 ⟨x, hxs, rfl⟩, mem_map.2 ⟨x, hxt, rfl⟩⟩⟩

/-- Mapping a family along an injective embedding preserves `¬ ContainsSunflower p`. -/
theorem not_containsSunflower_image_map {β : Type*} [DecidableEq β] {p : ℕ}
    {F : Finset (Finset α)} (hF : ¬ ContainsSunflower p F) (e : α ↪ β) :
    ¬ ContainsSunflower p (F.image (Finset.map e)) := by
  rintro ⟨S, hSF, hS, K, hK⟩
  have hinj : Function.Injective (Finset.map e) := Finset.map_injective e
  let S₀ : Finset (Finset α) := F.filter fun s => s.map e ∈ S
  have hS₀_img : S₀.image (Finset.map e) = S := by
    ext t
    simp only [S₀, mem_image, mem_filter]
    constructor
    · rintro ⟨s, ⟨-, hs⟩, rfl⟩; exact hs
    · intro ht
      obtain ⟨s, hsF, rfl⟩ := mem_image.1 (hSF ht)
      exact ⟨s, ⟨hsF, ht⟩, rfl⟩
  have hS₀_card : #S₀ = p := by
    rw [← card_image_of_injective S₀ hinj, hS₀_img, hS]
  let K₀ : Finset α := K.preimage e (e.injective.injOn)
  refine hF ⟨S₀, filter_subset _ _, hS₀_card, K₀, ?_, ?_⟩
  · intro s hs x hx
    have hmem : e x ∈ s.map e := hK.subset_of_mem (mem_filter.1 hs).2 (mem_preimage.1 hx)
    exact (mem_map' e).1 hmem
  · intro s hs t ht hne
    have hmap_ne : s.map e ≠ t.map e := fun h => hne (hinj h)
    have hinter : s.map e ∩ t.map e = K := hK.2 (mem_filter.1 hs).2 (mem_filter.1 ht).2 hmap_ne
    ext x
    simp only [K₀, mem_inter, mem_preimage, ← hinter, mem_map']

/-- The union of two disjointly supported pairwise-intersecting `3`-sunflower-free families
contains no `3`-sunflower. -/
theorem not_containsSunflower_three_union_of_disjoint {F₁ F₂ : Finset (Finset α)}
    (hdisj : ∀ s ∈ F₁, ∀ t ∈ F₂, Disjoint s t)
    (hI₁ : PairwiseIntersecting F₁) (hI₂ : PairwiseIntersecting F₂)
    (hSF₁ : ¬ ContainsSunflower 3 F₁) (hSF₂ : ¬ ContainsSunflower 3 F₂) :
    ¬ ContainsSunflower 3 (F₁ ∪ F₂) := by
  have hsplit : ∀ {a b c K : Finset α},
      a ∩ b = K → a ∩ c = K → a ∈ F₁ → b ∈ F₁ → c ∈ F₂ → False := by
    intro a b c K hab hac ha hb hc
    have hne : K.Nonempty := hab ▸ hI₁ a ha b hb
    have hemp : K = ∅ := hac ▸ disjoint_iff_inter_eq_empty.1 (hdisj a ha c hc)
    exact hne.ne_empty hemp
  have hsplit' : ∀ {a b c K : Finset α},
      a ∩ b = K → a ∩ c = K → a ∈ F₂ → b ∈ F₂ → c ∈ F₁ → False := by
    intro a b c K hab hac ha hb hc
    have hne : K.Nonempty := hab ▸ hI₂ a ha b hb
    have hemp : K = ∅ := hac ▸ disjoint_iff_inter_eq_empty.1 (hdisj c hc a ha).symm
    exact hne.ne_empty hemp
  rintro ⟨S, hSF, hS, K, hK⟩
  obtain ⟨s, t, u, hst, hsu, htu, rfl⟩ := card_eq_three.1 hS
  have hs : s ∈ ({s, t, u} : Finset (Finset α)) := by simp
  have ht : t ∈ ({s, t, u} : Finset (Finset α)) := by simp
  have hu : u ∈ ({s, t, u} : Finset (Finset α)) := by simp
  have hstK : s ∩ t = K := hK.2 hs ht hst
  have hsuK : s ∩ u = K := hK.2 hs hu hsu
  have htuK : t ∩ u = K := hK.2 ht hu htu
  rcases mem_union.1 (hSF hs) with hs₁ | hs₂ <;>
    rcases mem_union.1 (hSF ht) with ht₁ | ht₂ <;>
    rcases mem_union.1 (hSF hu) with hu₁ | hu₂
  · refine hSF₁ ⟨{s, t, u}, ?_, hS, K, hK⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · exact hsplit hstK hsuK hs₁ ht₁ hu₂
  · exact hsplit hsuK hstK hs₁ hu₁ ht₂
  · exact hsplit' htuK (inter_comm t s ▸ hstK) ht₂ hu₂ hs₁
  · exact hsplit htuK (inter_comm t s ▸ hstK) ht₁ hu₁ hs₂
  · exact hsplit' hsuK hstK hs₂ hu₂ ht₁
  · exact hsplit' hstK hsuK hs₂ ht₂ hu₁
  · refine hSF₂ ⟨{s, t, u}, ?_, hS, K, hK⟩
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption

end PairwiseIntersecting

/-! ### Base designs: `hemiIcosahedron` and `doubleHemi` -/

section BaseDesigns

/-- The `10`-block `2-(6, 3, 2)` hemi-icosahedron design on `Fin 6` (identifying `0..4` with
`ℤ/5` and `5` with `∞`): the five triples `{5, i, i + 1}` and five triples `{i, i + 2, i + 3}`
modulo `5`. Every vertex has degree `5`, every pair lies in `2` triples, any two triples intersect,
and the family contains no `3`-sunflower. -/
@[expose] def hemiIcosahedron : Finset (Finset (Fin 6)) :=
  { {0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5},
    {0, 2, 3}, {1, 3, 4}, {0, 2, 4}, {0, 1, 3}, {1, 2, 4} }

/-- The hemi-icosahedron has `10` blocks. -/
theorem card_hemiIcosahedron : #hemiIcosahedron = 10 := by decide

/-- Every block of `hemiIcosahedron` has cardinality `3`. -/
theorem card_of_mem_hemiIcosahedron : ∀ s ∈ hemiIcosahedron, #s = 3 := by decide

/-- Any two blocks of `hemiIcosahedron` intersect. -/
theorem pairwiseIntersecting_hemiIcosahedron : PairwiseIntersecting hemiIcosahedron := by
  unfold PairwiseIntersecting
  decide

private theorem hemiIcosahedron_deg_one :
    ∀ x : Fin 6, #(hemiIcosahedron.filter fun s => x ∈ s) = 5 := by decide

private theorem hemiIcosahedron_deg_two :
    ∀ x y : Fin 6, x ≠ y → #(hemiIcosahedron.filter fun s => x ∈ s ∧ y ∈ s) = 2 := by decide

/-- Every singleton subset of `Fin 6` lies in exactly `5` blocks of `hemiIcosahedron`. -/
private theorem card_filter_hemiIcosahedron_of_card_eq_one {T : Finset (Fin 6)} (hT : #T = 1) :
    #(hemiIcosahedron.filter fun s => T ⊆ s) = 5 := by
  obtain ⟨x, rfl⟩ := card_eq_one.1 hT
  simpa only [singleton_subset_iff] using hemiIcosahedron_deg_one x

/-- Every `2`-element subset of `Fin 6` lies in exactly `2` blocks of `hemiIcosahedron`. -/
private theorem card_filter_hemiIcosahedron_of_card_eq_two {T : Finset (Fin 6)} (hT : #T = 2) :
    #(hemiIcosahedron.filter fun s => T ⊆ s) = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hT
  have heq : (hemiIcosahedron.filter fun s => ({x, y} : Finset (Fin 6)) ⊆ s) =
      hemiIcosahedron.filter fun s => x ∈ s ∧ y ∈ s := by
    ext s
    simp [insert_subset_iff]
  rw [heq]
  exact hemiIcosahedron_deg_two x y hxy

/-- Every `3`-element subset of `Fin 6` lies in at most `1` block of `hemiIcosahedron`. -/
private theorem card_filter_hemiIcosahedron_le_one_of_card_eq_three {T : Finset (Fin 6)}
    (hT : #T = 3) :
    #(hemiIcosahedron.filter fun s => T ⊆ s) ≤ 1 := by
  have hsub : (hemiIcosahedron.filter fun s => T ⊆ s) ⊆ {T} := by
    intro s hs
    obtain ⟨hsH, hTs⟩ := mem_filter.1 hs
    exact mem_singleton.2 (eq_of_subset_of_card_le hTs
      (by rw [card_of_mem_hemiIcosahedron s hsH, hT])).symm
  exact (card_le_card hsub).trans (by simp)

/-- No subset of size at least `4` is contained in any block of `hemiIcosahedron`. -/
private theorem card_filter_hemiIcosahedron_eq_zero_of_four_le {T : Finset (Fin 6)} (hT : 4 ≤ #T) :
    #(hemiIcosahedron.filter fun s => T ⊆ s) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s hs hTs
  have hle := card_le_card hTs
  have hs3 := card_of_mem_hemiIcosahedron s hs
  omega

/-- `hemiIcosahedron` is `2`-spread. -/
theorem isSpread_two_hemiIcosahedron : IsSpread (2 : ℝ) hemiIcosahedron := by
  intro T
  rw [card_hemiIcosahedron]
  rcases lt_or_ge #T 4 with hlt | hge
  · interval_cases h : #T
    · rw [card_eq_zero.1 h]
      simp [card_hemiIcosahedron]
    · rw [card_filter_hemiIcosahedron_of_card_eq_one h]
      norm_num
    · rw [card_filter_hemiIcosahedron_of_card_eq_two h]
      norm_num
    · have hle := card_filter_hemiIcosahedron_le_one_of_card_eq_three h
      cast_linarith
  · rw [card_filter_hemiIcosahedron_eq_zero_of_four_le hge]
    norm_num

/-- `hemiIcosahedron` contains no `3`-sunflower: pairwise intersection rules out core size `0`,
the `6`-element ground set rules out core size `1` (which needs `1 + 3 * 2 = 7` elements), and pair
degree `2` rules out core size `2`. -/
theorem not_containsSunflower_three_hemiIcosahedron : ¬ ContainsSunflower 3 hemiIcosahedron := by
  rintro ⟨S, hSF, hS, K, hK⟩
  obtain ⟨s, t, u, hst, hsu, htu, rfl⟩ := card_eq_three.1 hS
  have hs : s ∈ ({s, t, u} : Finset (Finset (Fin 6))) := by simp
  have ht : t ∈ ({s, t, u} : Finset (Finset (Fin 6))) := by simp
  have hu : u ∈ ({s, t, u} : Finset (Finset (Fin 6))) := by simp
  have hsH : s ∈ hemiIcosahedron := hSF hs
  have htH : t ∈ hemiIcosahedron := hSF ht
  have huH : u ∈ hemiIcosahedron := hSF hu
  have hs3 : #s = 3 := card_of_mem_hemiIcosahedron s hsH
  have ht3 : #t = 3 := card_of_mem_hemiIcosahedron t htH
  have hu3 : #u = 3 := card_of_mem_hemiIcosahedron u huH
  have hstK : s ∩ t = K := hK.2 hs ht hst
  have hsuK : s ∩ u = K := hK.2 hs hu hsu
  have htuK : t ∩ u = K := hK.2 ht hu htu
  have hKpos : 1 ≤ #K := card_pos.2 (hstK ▸ pairwiseIntersecting_hemiIcosahedron s hsH t htH)
  have hKlt : #K < 3 := by
    by_contra hge
    have hKs : K = s := eq_of_subset_of_card_le (hK.subset_of_mem hs) (by omega)
    have hKt : K = t := eq_of_subset_of_card_le (hK.subset_of_mem ht) (by omega)
    exact hst (hKs.symm.trans hKt)
  interval_cases hKcard : #K
  · -- `#K = 1`: `s`, `t \ K`, `u \ K` are pairwise disjoint, requiring `7 > 6` points.
    have hd_st : Disjoint s (t \ K) := by
      rw [disjoint_left]
      intro x hxs hxt
      exact (mem_sdiff.1 hxt).2 (hstK ▸ mem_inter.2 ⟨hxs, (mem_sdiff.1 hxt).1⟩)
    have hd_su : Disjoint s (u \ K) := by
      rw [disjoint_left]
      intro x hxs hxu
      exact (mem_sdiff.1 hxu).2 (hsuK ▸ mem_inter.2 ⟨hxs, (mem_sdiff.1 hxu).1⟩)
    have hd_tu : Disjoint (t \ K) (u \ K) := by
      rw [disjoint_left]
      intro x hxt hxu
      exact (mem_sdiff.1 hxt).2 (htuK ▸ mem_inter.2 ⟨(mem_sdiff.1 hxt).1, (mem_sdiff.1 hxu).1⟩)
    have hcard_t : #(t \ K) = 2 := by
      rw [card_sdiff_of_subset (hK.subset_of_mem ht), ht3, hKcard]
    have hcard_u : #(u \ K) = 2 := by
      rw [card_sdiff_of_subset (hK.subset_of_mem hu), hu3, hKcard]
    have hcard_all : #(s ∪ (t \ K) ∪ (u \ K)) = 7 := by
      rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hd_su, hd_tu⟩),
        card_union_of_disjoint hd_st, hs3, hcard_t, hcard_u]
    have hle6 : #(s ∪ (t \ K) ∪ (u \ K)) ≤ 6 :=
      (card_le_univ _).trans_eq (Fintype.card_fin 6)
    omega
  · -- `#K = 2`: every pair lies in only `2 < 3` blocks.
    have hsub : ({s, t, u} : Finset (Finset (Fin 6))) ⊆
        hemiIcosahedron.filter fun x => K ⊆ x := fun x hx =>
      mem_filter.2 ⟨hSF hx, hK.subset_of_mem hx⟩
    have hle := card_le_card hsub
    rw [hS, card_filter_hemiIcosahedron_of_card_eq_two hKcard] at hle
    omega

/-- Left embedding `Fin 6 ↪ Fin 12` (`i ↦ i`). -/
private def fin6Left : Fin 6 ↪ Fin 12 where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Right embedding `Fin 6 ↪ Fin 12` (`i ↦ i + 6`). -/
private def fin6Right : Fin 6 ↪ Fin 12 where
  toFun i := ⟨i.val + 6, by omega⟩
  inj' i j h := Fin.ext (by
    have := congrArg Fin.val h
    dsimp at this
    omega)

@[simp]
private theorem fin6Left_val (i : Fin 6) : (fin6Left i).val = i.val := rfl

@[simp]
private theorem fin6Right_val (i : Fin 6) : (fin6Right i).val = i.val + 6 := rfl

/-- The `20`-block `3`-uniform family `H₂₀ = H₁₀ ⊔ H₁₀` on `Fin 12`, matching `f(3, 3) = 20`
without containing a `3`-sunflower. -/
def doubleHemi : Finset (Finset (Fin 12)) :=
  hemiIcosahedron.image (Finset.map fin6Left) ∪ hemiIcosahedron.image (Finset.map fin6Right)

private theorem disjoint_map_fin6Left_fin6Right (s t : Finset (Fin 6)) :
    Disjoint (s.map fin6Left) (t.map fin6Right) := by
  rw [disjoint_left]
  intro x hxL hxR
  obtain ⟨a, -, rfl⟩ := mem_map.1 hxL
  obtain ⟨b, -, hb⟩ := mem_map.1 hxR
  have hval := congrArg Fin.val hb
  simp only [fin6Left_val, fin6Right_val] at hval
  omega

/-- `doubleHemi` has `20` blocks. -/
theorem card_doubleHemi : #doubleHemi = 20 := by
  have hdisj : Disjoint (hemiIcosahedron.image (Finset.map fin6Left))
      (hemiIcosahedron.image (Finset.map fin6Right)) := by
    rw [disjoint_left]
    intro s hsL hsR
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hsL
    obtain ⟨b, hb, hab⟩ := mem_image.1 hsR
    have hne : (a.map fin6Left).Nonempty := by
      obtain ⟨x, hx⟩ := pairwiseIntersecting_hemiIcosahedron.nonempty_of_mem ha
      exact ⟨fin6Left x, mem_map.2 ⟨x, hx, rfl⟩⟩
    exact hne.ne_empty (disjoint_self.1 (hab ▸ disjoint_map_fin6Left_fin6Right a b))
  rw [doubleHemi, card_union_of_disjoint hdisj,
    card_image_of_injective _ (Finset.map_injective fin6Left),
    card_image_of_injective _ (Finset.map_injective fin6Right),
    card_hemiIcosahedron]

/-- Every block of `doubleHemi` has cardinality `3`. -/
theorem card_of_mem_doubleHemi {s : Finset (Fin 12)} (hs : s ∈ doubleHemi) : #s = 3 := by
  rcases mem_union.1 hs with hsL | hsR
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hsL
    rw [card_map]
    exact card_of_mem_hemiIcosahedron a ha
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hsR
    rw [card_map]
    exact card_of_mem_hemiIcosahedron a ha

/-- `doubleHemi` contains no `3`-sunflower. -/
theorem not_containsSunflower_three_doubleHemi : ¬ ContainsSunflower 3 doubleHemi :=
  not_containsSunflower_three_union_of_disjoint
    (fun s hs t ht => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hs
      obtain ⟨b, -, rfl⟩ := mem_image.1 ht
      exact disjoint_map_fin6Left_fin6Right a b)
    (pairwiseIntersecting_hemiIcosahedron.image_map fin6Left)
    (pairwiseIntersecting_hemiIcosahedron.image_map fin6Right)
    (not_containsSunflower_image_map not_containsSunflower_three_hemiIcosahedron fin6Left)
    (not_containsSunflower_image_map not_containsSunflower_three_hemiIcosahedron fin6Right)

private theorem card_filter_doubleHemi_of_half {T : Finset (Fin 12)} (hT : T.Nonempty)
    (e e' : Fin 6 ↪ Fin 12)
    (hdouble : doubleHemi = hemiIcosahedron.image (Finset.map e) ∪
      hemiIcosahedron.image (Finset.map e'))
    (hdisj : ∀ a b : Fin 6, e a ≠ e' b)
    (hrange : ∀ x ∈ T, ∃ a : Fin 6, e a = x) :
    ∃ T₀ : Finset (Fin 6), #T₀ = #T ∧
      #(doubleHemi.filter fun s => T ⊆ s) = #(hemiIcosahedron.filter fun s => T₀ ⊆ s) := by
  let T₀ : Finset (Fin 6) := T.preimage e e.injective.injOn
  have hmapT₀ : T₀.map e = T := by
    ext x
    simp only [T₀, mem_map, mem_preimage]
    exact ⟨fun ⟨_, ha, h⟩ => h ▸ ha, fun hx => by
      obtain ⟨a, rfl⟩ := hrange x hx
      exact ⟨a, hx, rfl⟩⟩
  refine ⟨T₀, by rw [← card_map e, hmapT₀], ?_⟩
  have hfilt : (doubleHemi.filter fun s => T ⊆ s) =
      (hemiIcosahedron.filter fun s => T₀ ⊆ s).image (Finset.map e) := by
    ext s
    simp only [hdouble, mem_filter, mem_union, mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, hTs⟩
      · exact ⟨a, ⟨ha, fun y hy => (mem_map' e).1 (hTs (mem_preimage.1 hy))⟩, rfl⟩
      · obtain ⟨x, hx⟩ := hT
        obtain ⟨a, rfl⟩ := hrange x hx
        obtain ⟨y, -, hy⟩ := mem_map.1 (hTs hx)
        exact absurd hy.symm (hdisj a y)
    · rintro ⟨a, ⟨ha, hT₀a⟩, rfl⟩
      exact ⟨Or.inl ⟨a, ha, rfl⟩, hmapT₀ ▸ map_subset_map.2 hT₀a⟩
  rw [hfilt, card_image_of_injective _ (Finset.map_injective e)]

private theorem card_filter_doubleHemi_le_of_nonempty {T : Finset (Fin 12)} (hT : T.Nonempty) :
    (∀ s ∈ doubleHemi, T ⊆ s → False) ∨
      ∃ T₀ : Finset (Fin 6), #T₀ = #T ∧
        #(doubleHemi.filter fun s => T ⊆ s) = #(hemiIcosahedron.filter fun s => T₀ ⊆ s) := by
  have hneLR : ∀ a b : Fin 6, fin6Left a ≠ fin6Right b := fun a b h => by
    have := congrArg Fin.val h; simp only [fin6Left_val, fin6Right_val] at this; omega
  by_cases hAllL : ∀ x ∈ T, x.val < 6
  · exact Or.inr (card_filter_doubleHemi_of_half hT fin6Left fin6Right rfl hneLR
      fun x hx => ⟨⟨x.val, hAllL x hx⟩, Fin.ext rfl⟩)
  · by_cases hAllR : ∀ x ∈ T, 6 ≤ x.val
    · exact Or.inr (card_filter_doubleHemi_of_half hT fin6Right fin6Left (union_comm _ _)
        (fun a b => (hneLR b a).symm)
        fun x hx => ⟨⟨x.val - 6, by omega⟩, Fin.ext (by have := hAllR x hx; simp; omega)⟩)
    · left
      push Not at hAllL hAllR
      obtain ⟨x, hxT, hx6⟩ := hAllL
      obtain ⟨y, hyT, hy6⟩ := hAllR
      intro s hs hTs
      rcases mem_union.1 hs with hsL | hsR
      · obtain ⟨a, -, rfl⟩ := mem_image.1 hsL
        obtain ⟨z, -, hz⟩ := mem_map.1 (hTs hxT)
        have hval := congrArg Fin.val hz
        simp only [fin6Left_val] at hval
        omega
      · obtain ⟨b, -, rfl⟩ := mem_image.1 hsR
        obtain ⟨z, -, hz⟩ := mem_map.1 (hTs hyT)
        have hval := congrArg Fin.val hz
        simp only [fin6Right_val] at hval
        omega

/-- Every singleton in `Fin 12` lies in at most `5` blocks of `doubleHemi`. -/
private theorem card_filter_doubleHemi_le_five_of_card_eq_one {T : Finset (Fin 12)} (hT : #T = 1) :
    #(doubleHemi.filter fun s => T ⊆ s) ≤ 5 := by
  have hne : T.Nonempty := card_pos.1 (by rw [hT]; omega)
  rcases card_filter_doubleHemi_le_of_nonempty hne with hzero | ⟨T₀, hcard, heq⟩
  · have : (doubleHemi.filter fun s => T ⊆ s) = ∅ :=
      filter_eq_empty_iff.2 fun s hs hTs => hzero s hs hTs
    simp [this]
  · rw [heq, card_filter_hemiIcosahedron_of_card_eq_one (hcard.trans hT)]

/-- Every `2`-element subset of `Fin 12` lies in at most `2` blocks of `doubleHemi`. -/
private theorem card_filter_doubleHemi_le_two_of_card_eq_two {T : Finset (Fin 12)} (hT : #T = 2) :
    #(doubleHemi.filter fun s => T ⊆ s) ≤ 2 := by
  have hne : T.Nonempty := card_pos.1 (by rw [hT]; omega)
  rcases card_filter_doubleHemi_le_of_nonempty hne with hzero | ⟨T₀, hcard, heq⟩
  · have : (doubleHemi.filter fun s => T ⊆ s) = ∅ :=
      filter_eq_empty_iff.2 fun s hs hTs => hzero s hs hTs
    simp [this]
  · rw [heq, card_filter_hemiIcosahedron_of_card_eq_two (hcard.trans hT)]

/-- Every `3`-element subset of `Fin 12` lies in at most `1` block of `doubleHemi`. -/
private theorem card_filter_doubleHemi_le_one_of_card_eq_three {T : Finset (Fin 12)} (hT : #T = 3) :
    #(doubleHemi.filter fun s => T ⊆ s) ≤ 1 := by
  have hsub : (doubleHemi.filter fun s => T ⊆ s) ⊆ {T} := by
    intro s hs
    obtain ⟨hsD, hTs⟩ := mem_filter.1 hs
    exact mem_singleton.2 (eq_of_subset_of_card_le hTs
      (by rw [card_of_mem_doubleHemi hsD, hT])).symm
  exact (card_le_card hsub).trans (by simp)

/-- No subset of size at least `4` is contained in any block of `doubleHemi`. -/
private theorem card_filter_doubleHemi_eq_zero_of_four_le {T : Finset (Fin 12)} (hT : 4 ≤ #T) :
    #(doubleHemi.filter fun s => T ⊆ s) = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro s hs hTs
  have hle := card_le_card hTs
  have hs3 := card_of_mem_doubleHemi hs
  omega

end BaseDesigns

/-! ### General wreath product and structural preservation -/

section Wreath

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Outer support of a subset of `α × β`: the set of active first coordinates. -/
@[expose] def outer (E : Finset (α × β)) : Finset α :=
  E.image Prod.fst

/-- Fiber slice of `E ⊆ α × β` above `a : α`. -/
@[expose] def slice (E : Finset (α × β)) (a : α) : Finset β :=
  (E.filter fun p => p.1 = a).image Prod.snd

omit [DecidableEq β] in
@[simp]
theorem mem_outer {E : Finset (α × β)} {a : α} : a ∈ outer E ↔ ∃ b : β, (a, b) ∈ E := by
  simp [outer]

@[simp]
theorem mem_slice {E : Finset (α × β)} {a : α} {b : β} : b ∈ slice E a ↔ (a, b) ∈ E := by
  simp [slice]

private theorem slice_nonempty_iff_mem_outer {E : Finset (α × β)} {a : α} :
    (slice E a).Nonempty ↔ a ∈ outer E := by
  simp [Finset.Nonempty]

private theorem slice_eq_empty_of_notMem_outer {E : Finset (α × β)} {a : α} (ha : a ∉ outer E) :
    slice E a = ∅ := by
  ext b
  simp only [mem_slice, notMem_empty, iff_false]
  intro h
  exact ha (mem_outer.2 ⟨b, h⟩)

private theorem slice_inter (E₁ E₂ : Finset (α × β)) (a : α) :
    slice (E₁ ∩ E₂) a = slice E₁ a ∩ slice E₂ a := by
  ext b
  simp

private theorem ext_of_slice {E₁ E₂ : Finset (α × β)} (h : ∀ a : α, slice E₁ a = slice E₂ a) :
    E₁ = E₂ := by
  ext ⟨a, b⟩
  simpa only [mem_slice] using Finset.ext_iff.1 (h a) b

private theorem card_eq_sum_card_slice (E : Finset (α × β)) :
    #E = ∑ a ∈ outer E, #(slice E a) := by
  have hbiU : E = (outer E).biUnion fun a => (slice E a).image (a, ·) := by
    ext ⟨a, b⟩
    simp only [mem_biUnion, mem_outer, mem_image, mem_slice]
    constructor
    · intro h
      exact ⟨a, ⟨b, h⟩, b, h, rfl⟩
    · rintro ⟨a', -, b', hb', heq⟩
      cases heq
      exact hb'
  conv_lhs => rw [hbiU]
  rw [card_biUnion]
  · refine sum_congr rfl fun a _ => ?_
    exact card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  · intro a _ a' _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨b, -, rfl⟩ := mem_image.1 hp
    obtain ⟨b', -, heq⟩ := mem_image.1 hp'
    exact hne (Prod.mk.inj heq).1.symm

/-- The block of `α × β` assembled from an outer set `S : Finset α` and a choice of inner blocks
`f : ∀ a ∈ S, Finset β`. -/
private def wreathBlock (S : Finset α) (f : ∀ a ∈ S, Finset β) : Finset (α × β) :=
  S.attach.biUnion fun a => (f a.val a.property).image (a.val, ·)

private theorem mem_wreathBlock {S : Finset α} {f : ∀ a ∈ S, Finset β} {p : α × β} :
    p ∈ wreathBlock S f ↔ ∃ ha : p.1 ∈ S, p.2 ∈ f p.1 ha := by
  rcases p with ⟨a, b⟩
  simp only [wreathBlock, mem_biUnion, mem_attach, true_and, mem_image, Subtype.exists]
  constructor
  · rintro ⟨a', ha', b', hb', heq⟩
    cases heq
    exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

private theorem slice_wreathBlock_of_mem {S : Finset α} {f : ∀ a ∈ S, Finset β} {a : α}
    (ha : a ∈ S) :
    slice (wreathBlock S f) a = f a ha := by
  ext b
  simp [mem_wreathBlock, ha]

private theorem slice_wreathBlock_of_notMem {S : Finset α} {f : ∀ a ∈ S, Finset β} {a : α}
    (ha : a ∉ S) :
    slice (wreathBlock S f) a = ∅ := by
  ext b
  simp [mem_wreathBlock, ha]

private theorem outer_wreathBlock {S : Finset α} {f : ∀ a ∈ S, Finset β}
    (hne : ∀ a (ha : a ∈ S), (f a ha).Nonempty) :
    outer (wreathBlock S f) = S := by
  ext a
  simp only [mem_outer, mem_wreathBlock]
  constructor
  · rintro ⟨-, ha, -⟩
    exact ha
  · intro ha
    obtain ⟨b, hb⟩ := hne a ha
    exact ⟨b, ha, hb⟩

private theorem wreathBlock_injective (S : Finset α) :
    Function.Injective (wreathBlock (β := β) S) := by
  intro f g h
  funext a ha
  have hs := congrArg (fun E => slice E a) h
  simpa only [slice_wreathBlock_of_mem ha] using hs

/-- The fiber of `wreath A B` above a single outer block `S`. -/
private def wreathFiber (S : Finset α) (B : Finset (Finset β)) : Finset (Finset (α × β)) :=
  (S.pi fun _ => B).image (wreathBlock S)

/-- Wreath (substitution) product `wreath A B` of set families `A` on `α` and `B` on `β`: each
element `a ∈ S ∈ A` is independently replaced by a block `B_a ∈ B` on `{a} × β`. -/
def wreath (A : Finset (Finset α)) (B : Finset (Finset β)) : Finset (Finset (α × β)) :=
  A.biUnion fun S => wreathFiber S B

/-- Membership characterization of `wreath A B` when every member of `B` is nonempty. -/
theorem mem_wreath_iff {A : Finset (Finset α)} {B : Finset (Finset β)}
    (hBne : ∀ b ∈ B, b.Nonempty) {E : Finset (α × β)} :
    E ∈ wreath A B ↔ outer E ∈ A ∧ ∀ a ∈ outer E, slice E a ∈ B := by
  simp only [wreath, wreathFiber, mem_biUnion, mem_image, mem_pi]
  constructor
  · rintro ⟨S, hSA, f, hfB, rfl⟩
    have hout : outer (wreathBlock S f) = S :=
      outer_wreathBlock fun a ha => hBne _ (hfB a ha)
    refine ⟨hout.symm ▸ hSA, fun a ha => ?_⟩
    rw [hout] at ha
    rw [slice_wreathBlock_of_mem ha]
    exact hfB a ha
  · rintro ⟨hA, hB⟩
    refine ⟨outer E, hA, fun a _ => slice E a, fun a ha => hB a ha, ?_⟩
    apply ext_of_slice
    intro a
    by_cases ha : a ∈ outer E
    · exact slice_wreathBlock_of_mem ha
    · rw [slice_wreathBlock_of_notMem ha, slice_eq_empty_of_notMem_outer ha]

/-- Every member of `wreath A B` has cardinality `wA * wB` when `A` is `wA`-uniform and `B` is
`wB`-uniform. -/
theorem card_of_mem_wreath {A : Finset (Finset α)} {B : Finset (Finset β)} {wA wB : ℕ}
    (hA : ∀ S ∈ A, #S = wA) (hB : ∀ b ∈ B, #b = wB)
    {E : Finset (α × β)} (hE : E ∈ wreath A B) : #E = wA * wB := by
  rcases Nat.eq_zero_or_pos wB with rfl | hwB
  · simp only [wreath, wreathFiber, mem_biUnion, mem_image, mem_pi] at hE
    obtain ⟨S, -, f, hfB, rfl⟩ := hE
    have hemp : wreathBlock S f = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨ha, hb⟩ := mem_wreathBlock.1 hp
      exact absurd (card_eq_zero.1 (hB _ (hfB p.1 ha)) ▸ hb) (notMem_empty _)
    simp [hemp]
  · have hBne : ∀ b ∈ B, b.Nonempty := fun b hb => card_pos.1 (by rw [hB b hb]; omega)
    obtain ⟨houter, hslice⟩ := (mem_wreath_iff hBne).1 hE
    rw [card_eq_sum_card_slice]
    calc ∑ a ∈ outer E, #(slice E a)
        = ∑ _a ∈ outer E, wB := sum_congr rfl fun a ha => hB _ (hslice a ha)
      _ = #(outer E) * wB := by simp
      _ = wA * wB := by rw [hA _ houter]

/-- Cardinality of `wreath A B`: `#A * (#B) ^ wA` when `A` is `wA`-uniform and every member of `B`
is nonempty. -/
theorem card_wreath {A : Finset (Finset α)} {B : Finset (Finset β)} {wA : ℕ}
    (hA : ∀ S ∈ A, #S = wA) (hBne : ∀ b ∈ B, b.Nonempty) :
    #(wreath A B) = #A * (#B) ^ wA := by
  rw [wreath, card_biUnion]
  · calc ∑ S ∈ A, #(wreathFiber S B)
        = ∑ S ∈ A, (#B) ^ wA := by
          refine sum_congr rfl fun S hS => ?_
          rw [wreathFiber, card_image_of_injective _ (wreathBlock_injective S), card_pi,
            prod_const, hA S hS]
      _ = #A * (#B) ^ wA := by simp
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro E hE₁ hE₂
    obtain ⟨f₁, hf₁, rfl⟩ := mem_image.1 hE₁
    obtain ⟨f₂, hf₂, heq⟩ := mem_image.1 hE₂
    have ho₁ : outer (wreathBlock S₁ f₁) = S₁ :=
      outer_wreathBlock fun a ha => hBne _ (mem_pi.1 hf₁ a ha)
    have ho₂ : outer (wreathBlock S₂ f₂) = S₂ :=
      outer_wreathBlock fun a ha => hBne _ (mem_pi.1 hf₂ a ha)
    exact hne (ho₁.symm.trans ((congrArg outer heq).symm.trans ho₂))

/-- Wreath product preserves pairwise intersection. -/
theorem pairwiseIntersecting_wreath {A : Finset (Finset α)} {B : Finset (Finset β)}
    (hA : PairwiseIntersecting A) (hB : PairwiseIntersecting B) :
    PairwiseIntersecting (wreath A B) := by
  have hBne : ∀ b ∈ B, b.Nonempty := fun b hb => hB.nonempty_of_mem hb
  intro E₁ hE₁ E₂ hE₂
  obtain ⟨ho₁, hs₁⟩ := (mem_wreath_iff hBne).1 hE₁
  obtain ⟨ho₂, hs₂⟩ := (mem_wreath_iff hBne).1 hE₂
  obtain ⟨a, ha⟩ := hA _ ho₁ _ ho₂
  obtain ⟨ha₁, ha₂⟩ := mem_inter.1 ha
  obtain ⟨b, hb⟩ := hB _ (hs₁ a ha₁) _ (hs₂ a ha₂)
  obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
  exact ⟨(a, b), mem_inter.2 ⟨mem_slice.1 hb₁, mem_slice.1 hb₂⟩⟩

private theorem containsSunflower_three_of_inter_eq {γ : Type*} [DecidableEq γ]
    {F : Finset (Finset γ)} {a b c K : Finset γ}
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h12 : a ∩ b = K) (h13 : a ∩ c = K) (h23 : b ∩ c = K) :
    ContainsSunflower 3 F := by
  refine ⟨{a, b, c}, ?_, card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩, K, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h12 ▸ inter_subset_left
    · exact h12 ▸ inter_subset_right
    · exact h13 ▸ inter_subset_right
  · intro x hx y hy hxy
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact h12
    · exact h13
    · rw [inter_comm]; exact h12
    · exact absurd rfl hxy
    · exact h23
    · rw [inter_comm]; exact h13
    · rw [inter_comm]; exact h23
    · exact absurd rfl hxy

/-- Wreath product preserves `¬ ContainsSunflower 3` whenever `B` is pairwise intersecting,
uniform (or more generally an antichain), and `3`-sunflower-free. -/
theorem not_containsSunflower_three_wreath {A : Finset (Finset α)} {B : Finset (Finset β)}
    (hA : ¬ ContainsSunflower 3 A) (hBI : PairwiseIntersecting B)
    (hBanti : IsAntichain (· ⊆ ·) (B : Set (Finset β))) (hB : ¬ ContainsSunflower 3 B) :
    ¬ ContainsSunflower 3 (wreath A B) := by
  have hBne : ∀ b ∈ B, b.Nonempty := fun b hb => hBI.nonempty_of_mem hb
  rintro ⟨S, hSF, hS, K, hK⟩
  obtain ⟨E₁, E₂, E₃, h12, h13, h23, rfl⟩ := card_eq_three.1 hS
  have hE₁ : E₁ ∈ ({E₁, E₂, E₃} : Finset (Finset (α × β))) := by simp
  have hE₂ : E₂ ∈ ({E₁, E₂, E₃} : Finset (Finset (α × β))) := by simp
  have hE₃ : E₃ ∈ ({E₁, E₂, E₃} : Finset (Finset (α × β))) := by simp
  obtain ⟨ho₁, hs₁⟩ := (mem_wreath_iff hBne).1 (hSF hE₁)
  obtain ⟨ho₂, hs₂⟩ := (mem_wreath_iff hBne).1 (hSF hE₂)
  obtain ⟨ho₃, hs₃⟩ := (mem_wreath_iff hBne).1 (hSF hE₃)
  have h12K : E₁ ∩ E₂ = K := hK.2 hE₁ hE₂ h12
  have h13K : E₁ ∩ E₃ = K := hK.2 hE₁ hE₃ h13
  have h23K : E₂ ∩ E₃ = K := hK.2 hE₂ hE₃ h23
  have hthird : ∀ {X Y Z : Finset (α × β)},
      (∀ a ∈ outer X, slice X a ∈ B) → (∀ a ∈ outer Y, slice Y a ∈ B) →
      X ∩ Y = K → X ∩ Z = K →
      ∀ a, a ∈ outer X → a ∈ outer Y → a ∈ outer Z := by
    intro X Y Z hX hY hXY hXZ a haX haY
    obtain ⟨b, hb⟩ : (slice K a).Nonempty := by
      rw [← hXY, slice_inter]
      exact hBI _ (hX a haX) _ (hY a haY)
    rw [← hXZ, slice_inter] at hb
    exact mem_outer.2 ⟨b, mem_slice.1 (mem_inter.1 hb).2⟩
  have hno_eq : ∀ {X Y Z : Finset (α × β)},
      (∀ a ∈ outer X, slice X a ∈ B) → (∀ a ∈ outer Y, slice Y a ∈ B) →
      (∀ a ∈ outer Z, slice Z a ∈ B) →
      X ≠ Y → X ∩ Y = K → X ∩ Z = K → Y ∩ Z = K → outer X = outer Y → False := by
    intro X Y Z hX hY hZ hXY_ne hXY hXZ hYZ hout
    have hex : ∃ a ∈ outer X, slice X a ≠ slice Y a := by
      by_contra hall
      push Not at hall
      exact hXY_ne (ext_of_slice fun a => by
        by_cases ha : a ∈ outer X
        · exact hall a ha
        · rw [slice_eq_empty_of_notMem_outer ha, slice_eq_empty_of_notMem_outer (hout ▸ ha)])
    obtain ⟨a, haX, hne_ab⟩ := hex
    have haY : a ∈ outer Y := hout ▸ haX
    have haZ : a ∈ outer Z := hthird hX hY hXY hXZ a haX haY
    have h12s : slice X a ∩ slice Y a = slice K a := by rw [← hXY, slice_inter]
    have h13s : slice X a ∩ slice Z a = slice K a := by rw [← hXZ, slice_inter]
    have h23s : slice Y a ∩ slice Z a = slice K a := by rw [← hYZ, slice_inter]
    have hne13 : slice X a ≠ slice Z a := fun h => by
      rw [← h, inter_self] at h13s
      exact hne_ab (hBanti.eq (hX a haX) (hY a haY) (h13s ▸ h12s ▸ inter_subset_right))
    have hne23 : slice Y a ≠ slice Z a := fun h => by
      rw [← h, inter_self] at h23s
      exact hne_ab (hBanti.eq (hY a haY) (hX a haX) (h23s ▸ h12s ▸ inter_subset_left)).symm
    exact hB (containsSunflower_three_of_inter_eq (hX a haX) (hY a haY) (hZ a haZ)
      hne_ab hne13 hne23 h12s h13s h23s)
  have ho12 : outer E₁ ≠ outer E₂ := fun h => hno_eq hs₁ hs₂ hs₃ h12 h12K h13K h23K h
  have ho13 : outer E₁ ≠ outer E₃ := fun h =>
    hno_eq hs₁ hs₃ hs₂ h13 h13K h12K (inter_comm E₂ E₃ ▸ h23K) h
  have ho23 : outer E₂ ≠ outer E₃ := fun h =>
    hno_eq hs₂ hs₃ hs₁ h23 h23K (inter_comm E₁ E₂ ▸ h12K) (inter_comm E₁ E₃ ▸ h13K) h
  have hA12_13 : outer E₁ ∩ outer E₃ = outer E₁ ∩ outer E₂ := by
    ext a
    simp only [mem_inter]
    exact ⟨fun ⟨h1, h3⟩ => ⟨h1, hthird hs₁ hs₃ h13K h12K a h1 h3⟩,
      fun ⟨h1, h2⟩ => ⟨h1, hthird hs₁ hs₂ h12K h13K a h1 h2⟩⟩
  have hA12_23 : outer E₂ ∩ outer E₃ = outer E₁ ∩ outer E₂ := by
    ext a
    simp only [mem_inter]
    exact ⟨fun ⟨h2, h3⟩ => ⟨hthird hs₂ hs₃ h23K (inter_comm E₁ E₂ ▸ h12K) a h2 h3, h2⟩,
      fun ⟨h1, h2⟩ => ⟨h2, hthird hs₁ hs₂ h12K h13K a h1 h2⟩⟩
  exact hA (containsSunflower_three_of_inter_eq ho₁ ho₂ ho₃ ho12 ho13 ho23 rfl hA12_13 hA12_23)

/-- Exact link-counting identity for `wreath A B`: for any `wA`-uniform outer family `A` and
nonempty-block inner family `B`, the number of wreath blocks containing `T` factorizes across
`outer T` and its slices. -/
theorem card_filter_wreath {A : Finset (Finset α)} {B : Finset (Finset β)} {wA : ℕ}
    (hA : ∀ S ∈ A, #S = wA) (hBne : ∀ b ∈ B, b.Nonempty) (T : Finset (α × β)) :
    #((wreath A B).filter fun E => T ⊆ E) =
      #(A.filter fun S => outer T ⊆ S) * (#B) ^ (wA - #(outer T)) *
        ∏ a ∈ outer T, #(B.filter fun b => slice T a ⊆ b) := by
  have hdecomp : ((wreath A B).filter fun E => T ⊆ E) =
      (A.filter fun S => outer T ⊆ S).biUnion fun S =>
        (S.pi fun a => if a ∈ outer T then B.filter (slice T a ⊆ ·) else B).image
          (wreathBlock S) := by
    ext E
    simp only [mem_filter, mem_biUnion, mem_image, mem_pi]
    constructor
    · rintro ⟨hEw, hTE⟩
      obtain ⟨hoE, hsE⟩ := (mem_wreath_iff hBne).1 hEw
      have hsub : outer T ⊆ outer E := image_subset_image hTE
      refine ⟨outer E, ⟨hoE, hsub⟩, fun a _ => slice E a, fun a ha => ?_, ?_⟩
      · split_ifs with haT
        · refine mem_filter.2 ⟨hsE a ha, fun b hb => ?_⟩
          exact mem_slice.2 (hTE (mem_slice.1 hb))
        · exact hsE a ha
      · apply ext_of_slice
        intro a
        by_cases ha : a ∈ outer E
        · exact slice_wreathBlock_of_mem ha
        · rw [slice_wreathBlock_of_notMem ha, slice_eq_empty_of_notMem_outer ha]
    · rintro ⟨S, ⟨hSA, hTS⟩, f, hf, rfl⟩
      have hfB : ∀ a (ha : a ∈ S), f a ha ∈ B := fun a ha => by
        have hfa := hf a ha
        split_ifs at hfa
        · exact (mem_filter.1 hfa).1
        · exact hfa
      have hout : outer (wreathBlock S f) = S :=
        outer_wreathBlock fun a ha => hBne _ (hfB a ha)
      refine ⟨(mem_wreath_iff hBne).2 ⟨hout.symm ▸ hSA, fun a ha => ?_⟩, ?_⟩
      · rw [hout] at ha
        rw [slice_wreathBlock_of_mem ha]
        exact hfB a ha
      · intro ⟨a, b⟩ hab
        have haT : a ∈ outer T := mem_outer.2 ⟨b, hab⟩
        have haS : a ∈ S := hTS haT
        have hfa := hf a haS
        simp only [haT, ↓reduceIte, mem_filter] at hfa
        exact mem_wreathBlock.2 ⟨haS, hfa.2 (mem_slice.2 hab)⟩
  rw [hdecomp, card_biUnion]
  · have hterm : ∀ S ∈ A.filter (outer T ⊆ ·),
        #((S.pi fun a => if a ∈ outer T then B.filter (slice T a ⊆ ·) else B).image
            (wreathBlock S)) =
          (#B) ^ (wA - #(outer T)) * ∏ a ∈ outer T, #(B.filter fun b => slice T a ⊆ b) := by
      intro S hS
      obtain ⟨hSA, hTS⟩ := mem_filter.1 hS
      rw [card_image_of_injective _ (wreathBlock_injective S), card_pi]
      rw [← Finset.prod_sdiff hTS]
      have hleft :
          ∏ a ∈ S \ outer T, #(if a ∈ outer T then B.filter (slice T a ⊆ ·) else B) =
            (#B) ^ (wA - #(outer T)) := by
        calc ∏ a ∈ S \ outer T, #(if a ∈ outer T then B.filter (slice T a ⊆ ·) else B)
            = ∏ _a ∈ S \ outer T, #B := prod_congr rfl fun a ha => by
                simp [(mem_sdiff.1 ha).2]
          _ = (#B) ^ #(S \ outer T) := prod_const _
          _ = (#B) ^ (wA - #(outer T)) := by rw [card_sdiff_of_subset hTS, hA S hSA]
      have hright :
          ∏ a ∈ outer T, #(if a ∈ outer T then B.filter (slice T a ⊆ ·) else B) =
            ∏ a ∈ outer T, #(B.filter fun b => slice T a ⊆ b) :=
        prod_congr rfl fun a ha => by simp [ha]
      rw [hleft, hright]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_assoc]
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro E hE₁ hE₂
    obtain ⟨f₁, hf₁, rfl⟩ := mem_image.1 hE₁
    obtain ⟨f₂, hf₂, heq⟩ := mem_image.1 hE₂
    have hf₁B : ∀ a (ha : a ∈ S₁), f₁ a ha ∈ B := fun a ha => by
      have hfa := mem_pi.1 hf₁ a ha
      split_ifs at hfa
      · exact (mem_filter.1 hfa).1
      · exact hfa
    have hf₂B : ∀ a (ha : a ∈ S₂), f₂ a ha ∈ B := fun a ha => by
      have hfa := mem_pi.1 hf₂ a ha
      split_ifs at hfa
      · exact (mem_filter.1 hfa).1
      · exact hfa
    have ho₁ : outer (wreathBlock S₁ f₁) = S₁ :=
      outer_wreathBlock fun a ha => hBne _ (hf₁B a ha)
    have ho₂ : outer (wreathBlock S₂ f₂) = S₂ :=
      outer_wreathBlock fun a ha => hBne _ (hf₂B a ha)
    exact hne (ho₁.symm.trans ((congrArg outer heq).symm.trans ho₂))

/-- General tree-potential spread bound for wreath products: if the outer `wA`-uniform family `A`
is `C`-spread and the inner family `B` satisfies `κ ^ #S * #(B_S) ≤ C * #B` on every nonempty
subset `S`, then `wreath A B` is `κ`-spread. -/
theorem isSpread_wreath_of_isSpread_outer {A : Finset (Finset α)} {B : Finset (Finset β)}
    {wA : ℕ} {κ C : ℝ} (hκ : 0 ≤ κ)
    (hA : ∀ S ∈ A, #S = wA) (hBne : ∀ b ∈ B, b.Nonempty)
    (hAspread : IsSpread C A)
    (hBchild : ∀ S : Finset β, S.Nonempty → κ ^ #S * #(B.filter fun b => S ⊆ b) ≤ C * #B) :
    IsSpread κ (wreath A B) := by
  intro T
  rw [card_filter_wreath hA hBne T, card_wreath hA hBne]
  by_cases hle : #(outer T) ≤ wA
  · have hpow : κ ^ #T = ∏ a ∈ outer T, κ ^ #(slice T a) := by
      rw [card_eq_sum_card_slice, prod_pow_eq_pow_sum]
    push_cast
    rw [hpow]
    have hprod :
        (∏ a ∈ outer T, κ ^ #(slice T a)) *
            ∏ a ∈ outer T, (#(B.filter fun b => slice T a ⊆ b) : ℝ) ≤
          (C * (#B : ℝ)) ^ #(outer T) := by
      rw [← prod_mul_distrib]
      calc ∏ a ∈ outer T, κ ^ #(slice T a) * (#(B.filter fun b => slice T a ⊆ b) : ℝ)
          ≤ ∏ _a ∈ outer T, (C * (#B : ℝ)) :=
            prod_le_prod₀ (fun a _ => mul_nonneg (pow_nonneg hκ _) (Nat.cast_nonneg _))
              (fun a ha => hBchild (slice T a) (slice_nonempty_iff_mem_outer.2 ha))
        _ = (C * (#B : ℝ)) ^ #(outer T) := prod_const _
    have hAbound : C ^ #(outer T) * (#(A.filter fun S => outer T ⊆ S) : ℝ) ≤ (#A : ℝ) :=
      hAspread (outer T)
    calc (∏ a ∈ outer T, κ ^ #(slice T a)) *
            ((#(A.filter fun S => outer T ⊆ S) : ℝ) * (#B : ℝ) ^ (wA - #(outer T)) *
              ∏ a ∈ outer T, (#(B.filter fun b => slice T a ⊆ b) : ℝ))
        = (#(A.filter fun S => outer T ⊆ S) : ℝ) * (#B : ℝ) ^ (wA - #(outer T)) *
            ((∏ a ∈ outer T, κ ^ #(slice T a)) *
              ∏ a ∈ outer T, (#(B.filter fun b => slice T a ⊆ b) : ℝ)) := by ring
      _ ≤ (#(A.filter fun S => outer T ⊆ S) : ℝ) * (#B : ℝ) ^ (wA - #(outer T)) *
            (C * (#B : ℝ)) ^ #(outer T) := by
          exact mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = (C ^ #(outer T) * (#(A.filter fun S => outer T ⊆ S) : ℝ)) *
            ((#B : ℝ) ^ (wA - #(outer T)) * (#B : ℝ) ^ #(outer T)) := by
          rw [mul_pow]; ring
      _ = (C ^ #(outer T) * (#(A.filter fun S => outer T ⊆ S) : ℝ)) * (#B : ℝ) ^ wA := by
          rw [← pow_add, Nat.sub_add_cancel hle]
      _ ≤ (#A : ℝ) * (#B : ℝ) ^ wA :=
          mul_le_mul_of_nonneg_right hAbound (by positivity)
  · have hemp : (A.filter fun S => outer T ⊆ S) = ∅ := by
      rw [filter_eq_empty_iff]
      intro S hS hTS
      have := card_le_card hTS
      have := hA S hS
      omega
    simp only [hemp, card_empty, Nat.cast_zero, zero_mul, mul_zero]
    positivity

/-- Every wreath product with a `wA`-uniform outer family preserves `κ`-spreadness of the inner
family (special case `C = 1` of `isSpread_wreath_of_isSpread_outer`). -/
theorem isSpread_wreath {A : Finset (Finset α)} {B : Finset (Finset β)} {wA : ℕ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hA : ∀ S ∈ A, #S = wA) (hBne : ∀ b ∈ B, b.Nonempty) (hB : IsSpread κ B) :
    IsSpread κ (wreath A B) :=
  isSpread_wreath_of_isSpread_outer (C := 1) hκ hA hBne
    (fun U => by
      simp only [one_pow, one_mul]
      exact_mod_cast card_filter_le A (U ⊆ ·))
    (fun S _ => by simpa only [one_mul] using hB S)

end Wreath

/-! ### Iterated hemi-icosahedron wreath families and exact spread bounds -/

section IteratedHemiWreath

/-- Ground vertex type for the `k`-fold iterated hemi-icosahedron wreath (`6 ^ k` vertices). -/
@[expose] def HemiVert : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin 6 × HemiVert k

instance instDecidableEqHemiVert : ∀ k, DecidableEq (HemiVert k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqProd (Fin 6) (HemiVert k) _ (instDecidableEqHemiVert k)

instance instFintypeHemiVert : ∀ k, Fintype (HemiVert k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd (Fin 6) (HemiVert k) _ (instFintypeHemiVert k)

/-- `HemiVert k` has cardinality `6 ^ k`. -/
theorem card_hemiVert : ∀ k : ℕ, Fintype.card (HemiVert k) = 6 ^ k
  | 0 => by
      change Fintype.card Unit = 1
      exact Fintype.card_unit
  | k + 1 => by
      change Fintype.card (Fin 6 × HemiVert k) = 6 ^ (k + 1)
      rw [Fintype.card_prod, Fintype.card_fin, card_hemiVert k, pow_succ']

/-- Ground vertex type for the doubled hemi-icosahedron wreath (`2 * 6 ^ k` vertices for `k ≥ 1`).
-/
abbrev DoubleHemiVert (k : ℕ) : Type := Fin 12 × HemiVert (k - 1)

/-- `DoubleHemiVert k` has cardinality `2 * 6 ^ k` for `1 ≤ k`. -/
theorem card_doubleHemiVert {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DoubleHemiVert k) = 2 * 6 ^ k := by
  rw [Fintype.card_prod, Fintype.card_fin, card_hemiVert (k - 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel, pow_succ']
  ring

/-- The `k`-fold iterated hemi-icosahedron wreath `H₁₀^{∘ k}` on `6 ^ k` vertices:
`3 ^ k`-uniform, of cardinality `10 ^ ((3 ^ k - 1) / 2)`, simultaneously pairwise intersecting and
`3`-sunflower-free. -/
def hemiWreath10 : ∀ k : ℕ, Finset (Finset (HemiVert k))
  | 0 => {{()}}
  | k + 1 => wreath hemiIcosahedron (hemiWreath10 k)

/-- Equational lemma for the base case `hemiWreath10 0`. -/
theorem hemiWreath10_zero : hemiWreath10 0 = {{()}} := by rfl

/-- Equational lemma for the inductive step `hemiWreath10 (k + 1)`. -/
theorem hemiWreath10_succ (k : ℕ) :
    hemiWreath10 (k + 1) = wreath hemiIcosahedron (hemiWreath10 k) := by rfl

/-- The doubled hemi-icosahedron wreath `H₂₀ ∘ H₁₀^{∘ (k - 1)}` for `k ≥ 1`:
`3 ^ k`-uniform, of cardinality `2 * 10 ^ ((3 ^ k - 1) / 2)`, and `3`-sunflower-free. -/
def hemiWreath20 (k : ℕ) : Finset (Finset (DoubleHemiVert k)) :=
  wreath doubleHemi (hemiWreath10 (k - 1))

/-- Equational lemma for `hemiWreath20 k`. -/
theorem hemiWreath20_eq (k : ℕ) :
    hemiWreath20 k = wreath doubleHemi (hemiWreath10 (k - 1)) := by rfl

private theorem two_mul_three_pow_pred_div_two (k : ℕ) :
    2 * ((3 ^ k - 1) / 2) = 3 ^ k - 1 := by
  have hodd : 3 ^ k % 2 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  omega

private theorem three_pow_succ_pred_div_two (k : ℕ) :
    (3 ^ (k + 1) - 1) / 2 = 1 + 3 * ((3 ^ k - 1) / 2) := by
  have h2 := two_mul_three_pow_pred_div_two k
  have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
  omega

private theorem isAntichain_of_uniform {γ : Type*}
    {F : Finset (Finset γ)} {w : ℕ} (hF : ∀ s ∈ F, #s = w) :
    IsAntichain (· ⊆ ·) (F : Set (Finset γ)) := by
  intro s hs t ht hne hsub
  exact hne (eq_of_subset_of_card_le hsub (by rw [hF s hs, hF t ht]))

/-- Every block of `hemiWreath10 k` has cardinality `3 ^ k`. -/
theorem card_of_mem_hemiWreath10 :
    ∀ (k : ℕ) {s : Finset (HemiVert k)}, s ∈ hemiWreath10 k → #s = 3 ^ k
  | 0, s, hs => by
      simp only [hemiWreath10, mem_singleton] at hs
      subst hs
      exact card_singleton ()
  | k + 1, s, hs => by
      change s ∈ wreath hemiIcosahedron (hemiWreath10 k) at hs
      have hcard := card_of_mem_wreath card_of_mem_hemiIcosahedron
        (fun b hb => card_of_mem_hemiWreath10 k hb) hs
      rw [pow_succ']
      exact hcard

/-- `hemiWreath10 k` is pairwise intersecting for every `k`. -/
theorem pairwiseIntersecting_hemiWreath10 : ∀ k : ℕ, PairwiseIntersecting (hemiWreath10 k)
  | 0 => by
      intro s hs t ht
      simp only [hemiWreath10, mem_singleton] at hs ht
      subst hs; subst ht
      exact ⟨(), mem_inter.2 ⟨mem_singleton_self (), mem_singleton_self ()⟩⟩
  | k + 1 =>
      pairwiseIntersecting_wreath pairwiseIntersecting_hemiIcosahedron
        (pairwiseIntersecting_hemiWreath10 k)

/-- `hemiWreath10 k` has cardinality `10 ^ ((3 ^ k - 1) / 2)`. -/
theorem card_hemiWreath10 : ∀ k : ℕ, #(hemiWreath10 k) = 10 ^ ((3 ^ k - 1) / 2)
  | 0 => by simp [hemiWreath10]
  | k + 1 => by
      change #(wreath hemiIcosahedron (hemiWreath10 k)) = 10 ^ ((3 ^ (k + 1) - 1) / 2)
      rw [card_wreath card_of_mem_hemiIcosahedron
        (fun b hb => (pairwiseIntersecting_hemiWreath10 k).nonempty_of_mem hb),
        card_hemiIcosahedron, card_hemiWreath10 k, three_pow_succ_pred_div_two k, pow_add,
        pow_one, ← pow_mul, mul_comm 3]

/-- `hemiWreath10 k` contains no `3`-sunflower for any `k`. -/
theorem not_containsSunflower_three_hemiWreath10 :
    ∀ k : ℕ, ¬ ContainsSunflower 3 (hemiWreath10 k)
  | 0 => by
      rintro ⟨S, hSF, hS, -⟩
      have hle := card_le_card hSF
      rw [hS, card_hemiWreath10 0] at hle
      norm_num at hle
  | k + 1 =>
      not_containsSunflower_three_wreath not_containsSunflower_three_hemiIcosahedron
        (pairwiseIntersecting_hemiWreath10 k)
        (isAntichain_of_uniform fun b hb => card_of_mem_hemiWreath10 k hb)
        (not_containsSunflower_three_hemiWreath10 k)

/-- Every block of `hemiWreath20 k` has cardinality `3 ^ k` for `1 ≤ k`. -/
theorem card_of_mem_hemiWreath20 {k : ℕ} (hk : 1 ≤ k) {s : Finset (DoubleHemiVert k)}
    (hs : s ∈ hemiWreath20 k) : #s = 3 ^ k := by
  have hcard := card_of_mem_wreath (fun _ hb => card_of_mem_doubleHemi hb)
    (fun _ hb => card_of_mem_hemiWreath10 (k - 1) hb) hs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel, pow_succ'] using hcard

/-- `hemiWreath20 k` has cardinality `2 * 10 ^ ((3 ^ k - 1) / 2)` for `1 ≤ k`. -/
theorem card_hemiWreath20 {k : ℕ} (hk : 1 ≤ k) :
    #(hemiWreath20 k) = 2 * 10 ^ ((3 ^ k - 1) / 2) := by
  rw [hemiWreath20, card_wreath (fun _ hb => card_of_mem_doubleHemi hb)
    (fun b hb => (pairwiseIntersecting_hemiWreath10 (k - 1)).nonempty_of_mem hb),
    card_doubleHemi, card_hemiWreath10 (k - 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rw [three_pow_succ_pred_div_two m, pow_add, pow_one, ← pow_mul, mul_comm 3]
  ring

/-- `hemiWreath20 k` contains no `3`-sunflower for any `k`. -/
theorem not_containsSunflower_three_hemiWreath20 (k : ℕ) :
    ¬ ContainsSunflower 3 (hemiWreath20 k) :=
  not_containsSunflower_three_wreath not_containsSunflower_three_doubleHemi
    (pairwiseIntersecting_hemiWreath10 (k - 1))
    (isAntichain_of_uniform fun _ hb => card_of_mem_hemiWreath10 (k - 1) hb)
    (not_containsSunflower_three_hemiWreath10 (k - 1))

private theorem sum_card_slice_sub_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset (α × β)) :
    ∑ a ∈ outer T, (#(slice T a) - 1) = #T - #(outer T) := by
  have hadd : (∑ a ∈ outer T, (#(slice T a) - 1)) + #(outer T) = #T := by
    calc (∑ a ∈ outer T, (#(slice T a) - 1)) + #(outer T)
        = ∑ a ∈ outer T, ((#(slice T a) - 1) + 1) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ = ∑ a ∈ outer T, #(slice T a) := sum_congr rfl fun a ha => by
            have hpos : 1 ≤ #(slice T a) := card_pos.2 (slice_nonempty_iff_mem_outer.2 ha)
            omega
      _ = #T := (card_eq_sum_card_slice T).symm
  omega

private theorem slice_prod_potential_step {γ : Type*} [DecidableEq γ] {m : ℕ}
    (T : Finset (γ × HemiVert m))
    (hpot : ∀ S : Finset (HemiVert m), S.Nonempty →
      (#((hemiWreath10 m).filter fun b => S ⊆ b)) ^ 2 * 10 ^ (#S - 1) ≤ (#(hemiWreath10 m)) ^ 2 ∧
      (#S < 3 ^ m → 5 * (#((hemiWreath10 m).filter fun b => S ⊆ b)) ^ 2 * 10 ^ (#S - 1) ≤
        2 * (#(hemiWreath10 m)) ^ 2)) :
    let U := outer T
    let P := ∏ i ∈ U, #((hemiWreath10 m).filter fun b => slice T i ⊆ b)
    let N₀ := #(hemiWreath10 m)
    #U ≤ #T ∧
      P ^ 2 * 10 ^ (#T - #U) ≤ (N₀ ^ 2) ^ #U ∧
      (#U = 3 → #T < 3 ^ (m + 1) → 5 * (P ^ 2 * 10 ^ (#T - #U)) ≤ 2 * (N₀ ^ 2) ^ 3) := by
  intro U P N₀
  have hleT : #U ≤ #T := by
    have hsum : #T = ∑ i ∈ U, #(slice T i) := card_eq_sum_card_slice T
    have h1 : ∑ _i ∈ U, 1 ≤ ∑ i ∈ U, #(slice T i) :=
      sum_le_sum fun i hi => card_pos.2 (slice_nonempty_iff_mem_outer.2 hi)
    simp only [sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hprod_eq : P ^ 2 * 10 ^ (#T - #U) =
      ∏ i ∈ U, (#((hemiWreath10 m).filter fun b => slice T i ⊆ b)) ^ 2 *
        10 ^ (#(slice T i) - 1) := by
    rw [show #T - #U = ∑ i ∈ U, (#(slice T i) - 1) from (sum_card_slice_sub_one T).symm,
      ← prod_pow_eq_pow_sum, show P ^ 2 = ∏ i ∈ U,
        (#((hemiWreath10 m).filter fun b => slice T i ⊆ b)) ^ 2 from
        (prod_pow U 2 _).symm, ← prod_mul_distrib]
  have hprod_base : P ^ 2 * 10 ^ (#T - #U) ≤ (N₀ ^ 2) ^ #U := by
    rw [hprod_eq, ← prod_const]
    exact prod_le_prod fun i hi => (hpot (slice T i) (slice_nonempty_iff_mem_outer.2 hi)).1
  refine ⟨hleT, hprod_base, fun hc hlt => ?_⟩
  have hex_child : ∃ i₀ ∈ U, #(slice T i₀) < 3 ^ m := by
    by_contra hall
    push Not at hall
    have hsum_ge : 3 ^ (m + 1) ≤ #T := by
      calc 3 ^ (m + 1) = 3 * 3 ^ m := by ring
        _ = #U * 3 ^ m := by rw [hc]
        _ = ∑ _i ∈ U, 3 ^ m := by simp
        _ ≤ ∑ i ∈ U, #(slice T i) := sum_le_sum hall
        _ = #T := (card_eq_sum_card_slice T).symm
    omega
  obtain ⟨i₀, hi₀, hi₀_lt⟩ := hex_child
  rw [hprod_eq, ← mul_prod_erase U _ hi₀]
  have h1 := (hpot (slice T i₀) (slice_nonempty_iff_mem_outer.2 hi₀)).2 hi₀_lt
  have h2 : ∏ i ∈ U.erase i₀,
      (#((hemiWreath10 m).filter fun b => slice T i ⊆ b)) ^ 2 *
        10 ^ (#(slice T i) - 1) ≤ (N₀ ^ 2) ^ 2 := by
    have hcard_er : #(U.erase i₀) = 2 := by rw [card_erase_of_mem hi₀, hc]
    calc ∏ i ∈ U.erase i₀,
          (#((hemiWreath10 m).filter fun b => slice T i ⊆ b)) ^ 2 *
            10 ^ (#(slice T i) - 1)
        ≤ ∏ _i ∈ U.erase i₀, N₀ ^ 2 := prod_le_prod fun i hi =>
          (hpot (slice T i) (slice_nonempty_iff_mem_outer.2 (mem_of_mem_erase hi))).1
      _ = (N₀ ^ 2) ^ 2 := by rw [prod_const, hcard_er]
  have hmul := Nat.mul_le_mul h1 h2
  calc 5 * ((#((hemiWreath10 m).filter fun b => slice T i₀ ⊆ b)) ^ 2 * 10 ^ (#(slice T i₀) - 1) *
          ∏ i ∈ U.erase i₀,
            (#((hemiWreath10 m).filter fun b => slice T i ⊆ b)) ^ 2 *
              10 ^ (#(slice T i) - 1))
      = (5 * (#((hemiWreath10 m).filter fun b => slice T i₀ ⊆ b)) ^ 2 * 10 ^ (#(slice T i₀) - 1)) *
          ∏ i ∈ U.erase i₀,
            (#((hemiWreath10 m).filter fun b => slice T i ⊆ b)) ^ 2 *
              10 ^ (#(slice T i) - 1) := by ring
    _ ≤ (2 * N₀ ^ 2) * (N₀ ^ 2) ^ 2 := hmul
    _ = 2 * (N₀ ^ 2) ^ 3 := by ring

/-- Exact integer tree-potential bound for `hemiWreath10 k`: for every nonempty subset `T`,
`M(T) ^ 2 * 10 ^ (#T - 1) ≤ N ^ 2`, and whenever `#T < 3 ^ k` (any non-full subtree) there is a
strict `5 / 2` surplus `5 * M(T) ^ 2 * 10 ^ (#T - 1) ≤ 2 * N ^ 2`. -/
theorem hemiWreath10_link_potential :
    ∀ (k : ℕ) (T : Finset (HemiVert k)), T.Nonempty →
      (#((hemiWreath10 k).filter fun E => T ⊆ E)) ^ 2 * 10 ^ (#T - 1) ≤
          (#(hemiWreath10 k)) ^ 2 ∧
      (#T < 3 ^ k →
        5 * (#((hemiWreath10 k).filter fun E => T ⊆ E)) ^ 2 * 10 ^ (#T - 1) ≤
          2 * (#(hemiWreath10 k)) ^ 2)
  | 0, T, hT => by
      have hTpos : 1 ≤ #T := card_pos.2 hT
      have hTle : #T ≤ 1 := (card_le_univ T).trans_eq (card_hemiVert 0)
      have hT1 : #T = 1 := by omega
      refine ⟨?_, fun hlt => by simp only [pow_zero] at hlt; omega⟩
      rw [hT1]
      simp only [Nat.sub_self, pow_zero, mul_one]
      exact Nat.pow_le_pow_left (card_filter_le _ _) 2
  | k + 1, T, hT => by
      change Finset (Fin 6 × HemiVert k) at T
      let U : Finset (Fin 6) := outer T
      let M : ℕ := #((wreath hemiIcosahedron (hemiWreath10 k)).filter fun E => T ⊆ E)
      let N : ℕ := #(wreath hemiIcosahedron (hemiWreath10 k))
      let N₀ : ℕ := #(hemiWreath10 k)
      let a : ℕ := #(hemiIcosahedron.filter fun S => U ⊆ S)
      let P : ℕ := ∏ i ∈ U, #((hemiWreath10 k).filter fun b => slice T i ⊆ b)
      change M ^ 2 * 10 ^ (#T - 1) ≤ N ^ 2 ∧
        (#T < 3 ^ (k + 1) → 5 * M ^ 2 * 10 ^ (#T - 1) ≤ 2 * N ^ 2)
      have hBne : ∀ b ∈ hemiWreath10 k, b.Nonempty := fun b hb =>
        (pairwiseIntersecting_hemiWreath10 k).nonempty_of_mem hb
      have hM : M = a * N₀ ^ (3 - #U) * P :=
        card_filter_wreath card_of_mem_hemiIcosahedron hBne T
      have hNsq : N ^ 2 = 100 * N₀ ^ 6 := by
        have hN : N = 10 * N₀ ^ 3 := by
          rw [show N = #(wreath hemiIcosahedron (hemiWreath10 k)) from rfl,
            card_wreath card_of_mem_hemiIcosahedron hBne, card_hemiIcosahedron]
        rw [hN]
        ring
      have hUpos : 1 ≤ #U := by
        obtain ⟨⟨x, y⟩, hxy⟩ := hT
        exact card_pos.2 ⟨x, mem_outer.2 ⟨y, hxy⟩⟩
      obtain ⟨hleT, hprod_base, hprod_sur⟩ :=
        slice_prod_potential_step T (hemiWreath10_link_potential k)
      rcases lt_or_ge #U 4 with hUlt | hUge
      · interval_cases hc : #U
        · dsimp only [a] at hM
          rw [card_filter_hemiIcosahedron_of_card_eq_one hc] at hM
          rw [pow_one] at hprod_base
          have hbound : M ^ 2 * 10 ^ (#T - 1) ≤ 25 * N₀ ^ 6 := by
            calc M ^ 2 * 10 ^ (#T - 1)
                = 25 * N₀ ^ 4 * (P ^ 2 * 10 ^ (#T - 1)) := by
                    rw [hM]
                    ring
              _ ≤ 25 * N₀ ^ 4 * N₀ ^ 2 := Nat.mul_le_mul_left _ hprod_base
              _ = 25 * N₀ ^ 6 := by ring
          refine ⟨by omega, fun _ => ?_⟩
          rw [mul_assoc]
          omega
        · dsimp only [a] at hM
          rw [card_filter_hemiIcosahedron_of_card_eq_two hc] at hM
          have hexp : 10 ^ (#T - 1) = 10 * 10 ^ (#T - 2) := by
            rw [← pow_succ', show (#T - 2) + 1 = #T - 1 by omega]
          have hbound : M ^ 2 * 10 ^ (#T - 1) ≤ 40 * N₀ ^ 6 := by
            calc M ^ 2 * 10 ^ (#T - 1)
                = 40 * N₀ ^ 2 * (P ^ 2 * 10 ^ (#T - 2)) := by
                    rw [hM, hexp]
                    ring
              _ ≤ 40 * N₀ ^ 2 * (N₀ ^ 2) ^ 2 := Nat.mul_le_mul_left _ hprod_base
              _ = 40 * N₀ ^ 6 := by ring
          refine ⟨by omega, fun _ => ?_⟩
          rw [mul_assoc]
          omega
        · have hMle : M ≤ P := by
            rw [hM]
            simp only [Nat.sub_self, pow_zero, mul_one]
            exact (Nat.mul_le_mul_right P
              (card_filter_hemiIcosahedron_le_one_of_card_eq_three hc)).trans_eq (one_mul P)
          have hexp : 10 ^ (#T - 1) = 100 * 10 ^ (#T - 3) := by
            rw [show #T - 1 = (#T - 3) + 2 by omega, pow_add]
            ring
          refine ⟨?_, fun hlt => ?_⟩
          · calc M ^ 2 * 10 ^ (#T - 1)
                ≤ P ^ 2 * 10 ^ (#T - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMle 2)
              _ = 100 * (P ^ 2 * 10 ^ (#T - 3)) := by
                    rw [hexp]
                    ring
              _ ≤ 100 * (N₀ ^ 2) ^ 3 := Nat.mul_le_mul_left _ hprod_base
              _ = N ^ 2 := by
                    rw [hNsq]
                    ring
          · calc 5 * M ^ 2 * 10 ^ (#T - 1)
                ≤ 5 * P ^ 2 * 10 ^ (#T - 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hMle 2))
              _ = 100 * (5 * (P ^ 2 * 10 ^ (#T - 3))) := by
                    rw [hexp]
                    ring
              _ ≤ 100 * (2 * (N₀ ^ 2) ^ 3) := Nat.mul_le_mul_left _ (hprod_sur rfl hlt)
              _ = 2 * N ^ 2 := by
                    rw [hNsq]
                    ring
      · have hM0 : M = 0 := by
          dsimp only [a] at hM
          rw [hM, card_filter_hemiIcosahedron_eq_zero_of_four_le hUge]
          simp
        simp [hM0]

/-- The exact spread threshold `(2 * 10 ^ ((3 ^ k - 1) / 2)) ^ (1 / 3 ^ k)` attained by
`hemiWreath20 k` (`k ≥ 1`) and by `hemiWreath10 (k + 1)` (`k ≥ 0`). -/
@[expose] noncomputable def hemiWreathSpread (k : ℕ) : ℝ :=
  ((2 * 10 ^ ((3 ^ k - 1) / 2) : ℕ) : ℝ) ^ ((1 : ℝ) / (3 ^ k : ℝ))

/-- `hemiWreathSpread k` is strictly positive for all `k`. -/
theorem hemiWreathSpread_pos (k : ℕ) : 0 < hemiWreathSpread k := by
  unfold hemiWreathSpread
  positivity

/-- Raising `hemiWreathSpread k` to the `3 ^ k`-th power recovers `2 * 10 ^ ((3 ^ k - 1) / 2)`. -/
theorem hemiWreathSpread_pow (k : ℕ) :
    (hemiWreathSpread k) ^ (3 ^ k) = ((2 * 10 ^ ((3 ^ k - 1) / 2) : ℕ) : ℝ) := by
  unfold hemiWreathSpread
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hne : ((3 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have hexp : ((1 : ℝ) / (3 ^ k : ℝ)) * ((3 ^ k : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [hexp, Real.rpow_one]

/-- Exact squared formula `(hemiWreathSpread k) ^ 2 = (2 / 5) ^ (1 / 3 ^ k) * 10`. -/
theorem hemiWreathSpread_sq_eq (k : ℕ) :
    (hemiWreathSpread k) ^ 2 = (2 / 5 : ℝ) ^ ((1 : ℝ) / (3 ^ k : ℝ)) * 10 := by
  have hpow : ((hemiWreathSpread k) ^ 2) ^ (3 ^ k) =
      ((2 / 5 : ℝ) ^ ((1 : ℝ) / (3 ^ k : ℝ)) * 10) ^ (3 ^ k) := by
    have h1 : ((hemiWreathSpread k) ^ 2) ^ (3 ^ k) = ((hemiWreathSpread k) ^ (3 ^ k)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
    rw [h1, hemiWreathSpread_pow, mul_pow, ← Real.rpow_natCast ((2 / 5 : ℝ) ^ _),
      ← Real.rpow_mul (by norm_num)]
    have hexp : ((1 : ℝ) / (3 ^ k : ℝ)) * ((3 ^ k : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_one]
    have h2 := two_mul_three_pow_pred_div_two k
    have h3pos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    have hpow10 : (10 : ℝ) ^ (3 ^ k) = 10 * (10 : ℝ) ^ (3 ^ k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel h3pos]
    push_cast
    rw [mul_pow, ← pow_mul, mul_comm ((3 ^ k - 1) / 2) 2, h2, hpow10]
    ring
  have hne : 3 ^ k ≠ 0 := by positivity
  have hpos1 : 0 ≤ (hemiWreathSpread k) ^ 2 := by positivity
  have hpos2 : 0 ≤ (2 / 5 : ℝ) ^ ((1 : ℝ) / (3 ^ k : ℝ)) * 10 := by positivity
  exact le_antisymm
    (le_of_pow_le_pow_left₀ hne hpos2 hpow.le)
    (le_of_pow_le_pow_left₀ hne hpos1 hpow.ge)

/-- `(hemiWreathSpread k) ^ 2 ≤ 10` for all `k` (equivalently `hemiWreathSpread k ≤ √10`). -/
theorem hemiWreathSpread_sq_le_ten (k : ℕ) : (hemiWreathSpread k) ^ 2 ≤ 10 := by
  rw [hemiWreathSpread_sq_eq]
  have hle : (2 / 5 : ℝ) ^ ((1 : ℝ) / (3 ^ k : ℝ)) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  linarith

private theorem hemiWreathSpread_pow_mul_le_of_sq {k s : ℕ} {M B : ℝ}
    (hB : 0 ≤ B) (hsq : M ^ 2 * (10 : ℝ) ^ s ≤ B ^ 2) :
    (hemiWreathSpread k) ^ s * M ≤ B := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hB ?_
  calc ((hemiWreathSpread k) ^ s * M) ^ 2
      = ((hemiWreathSpread k) ^ 2) ^ s * M ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm s 2, pow_mul]
    _ ≤ (10 : ℝ) ^ s * M ^ 2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (hemiWreathSpread_sq_le_ten k) s) (by positivity)
    _ = M ^ 2 * (10 : ℝ) ^ s := mul_comm _ _
    _ ≤ B ^ 2 := hsq

/-- **Exact spread of `hemiWreath10 k` (`k ≥ 1`):** the `3 ^ k`-uniform, pairwise-intersecting,
`3`-sunflower-free family `hemiWreath10 k` is `hemiWreathSpread (k - 1)`-spread. -/
theorem isSpread_hemiWreath10 {k : ℕ} (hk : 1 ≤ k) :
    IsSpread (hemiWreathSpread (k - 1)) (hemiWreath10 k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  change IsSpread (hemiWreathSpread m) (wreath hemiIcosahedron (hemiWreath10 m))
  refine isSpread_wreath_of_isSpread_outer (C := 2) (hemiWreathSpread_pos m).le
    card_of_mem_hemiIcosahedron
    (fun b hb => (pairwiseIntersecting_hemiWreath10 m).nonempty_of_mem hb)
    isSpread_two_hemiIcosahedron ?_
  intro S hSne
  rcases lt_trichotomy #S (3 ^ m) with hlt | heq | hgt
  · have hsur := (hemiWreath10_link_potential m S hSne).2 hlt
    have hSpos : 1 ≤ #S := card_pos.2 hSne
    refine hemiWreathSpread_pow_mul_le_of_sq (by positivity) ?_
    have hcast : (5 : ℝ) * (#((hemiWreath10 m).filter fun b => S ⊆ b) : ℝ) ^ 2 *
        (10 : ℝ) ^ (#S - 1) ≤ 2 * (#(hemiWreath10 m) : ℝ) ^ 2 := by
      exact_mod_cast hsur
    have hpow10 : (10 : ℝ) ^ #S = 10 * (10 : ℝ) ^ (#S - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hSpos]
    rw [hpow10]
    linarith
  · have hle1 : #((hemiWreath10 m).filter fun b => S ⊆ b) ≤ 1 := by
      have hsub : ((hemiWreath10 m).filter fun b => S ⊆ b) ⊆ {S} := by
        intro b hb
        obtain ⟨hbF, hSb⟩ := mem_filter.1 hb
        exact mem_singleton.2 (eq_of_subset_of_card_le hSb
          (by rw [card_of_mem_hemiWreath10 m hbF, heq])).symm
      exact (card_le_card hsub).trans (by simp)
    rw [heq, hemiWreathSpread_pow, card_hemiWreath10 m]
    have hle1' : (#((hemiWreath10 m).filter fun b => S ⊆ b) : ℝ) ≤ 1 := by exact_mod_cast hle1
    have hpow_eq : ((2 * 10 ^ ((3 ^ m - 1) / 2) : ℕ) : ℝ) =
        2 * ((10 ^ ((3 ^ m - 1) / 2) : ℕ) : ℝ) := by push_cast; ring
    rw [hpow_eq]
    nlinarith [show (0 : ℝ) ≤ ((10 ^ ((3 ^ m - 1) / 2) : ℕ) : ℝ) by positivity]
  · have hemp : ((hemiWreath10 m).filter fun b => S ⊆ b) = ∅ := by
      rw [filter_eq_empty_iff]
      intro b hb hSb
      have := card_le_card hSb
      have := card_of_mem_hemiWreath10 m hb
      omega
    simp only [hemp, card_empty, Nat.cast_zero, mul_zero]
    positivity

private theorem hemiWreath20_succ_nonfull_sq_bound (m : ℕ)
    (T : Finset (Fin 12 × HemiVert m)) (hTne : T.Nonempty) (hTlt : #T < 3 ^ (m + 1)) :
    (#((wreath doubleHemi (hemiWreath10 m)).filter fun E => T ⊆ E)) ^ 2 * 10 ^ #T ≤
      (#(wreath doubleHemi (hemiWreath10 m))) ^ 2 := by
  let U : Finset (Fin 12) := outer T
  let M : ℕ := #((wreath doubleHemi (hemiWreath10 m)).filter fun E => T ⊆ E)
  let N : ℕ := #(wreath doubleHemi (hemiWreath10 m))
  let N₀ : ℕ := #(hemiWreath10 m)
  let a : ℕ := #(doubleHemi.filter fun S => U ⊆ S)
  let P : ℕ := ∏ i ∈ U, #((hemiWreath10 m).filter fun b => slice T i ⊆ b)
  change M ^ 2 * 10 ^ #T ≤ N ^ 2
  have hBne : ∀ b ∈ hemiWreath10 m, b.Nonempty := fun b hb =>
    (pairwiseIntersecting_hemiWreath10 m).nonempty_of_mem hb
  have hM : M = a * N₀ ^ (3 - #U) * P :=
    card_filter_wreath (fun _ hb => card_of_mem_doubleHemi hb) hBne T
  have hNsq : N ^ 2 = 400 * N₀ ^ 6 := by
    have hN : N = 20 * N₀ ^ 3 := by
      rw [show N = #(wreath doubleHemi (hemiWreath10 m)) from rfl,
        card_wreath (fun _ hb => card_of_mem_doubleHemi hb) hBne, card_doubleHemi]
    rw [hN]
    ring
  have hUpos : 1 ≤ #U := by
    obtain ⟨⟨x, y⟩, hxy⟩ := hTne
    exact card_pos.2 ⟨x, mem_outer.2 ⟨y, hxy⟩⟩
  obtain ⟨hleT, hprod_base, hprod_sur⟩ :=
    slice_prod_potential_step T (hemiWreath10_link_potential m)
  rcases lt_or_ge #U 4 with hUlt | hUge
  · interval_cases hc : #U
    · have hMle : M ≤ 5 * N₀ ^ 2 * P := by
        rw [hM]
        exact Nat.mul_le_mul_right P
          (Nat.mul_le_mul_right (N₀ ^ 2) (card_filter_doubleHemi_le_five_of_card_eq_one hc))
      have hexp : 10 ^ #T = 10 * 10 ^ (#T - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      calc M ^ 2 * 10 ^ #T
          ≤ (5 * N₀ ^ 2 * P) ^ 2 * 10 ^ #T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMle 2)
        _ = 250 * N₀ ^ 4 * (P ^ 2 * 10 ^ (#T - 1)) := by rw [hexp]; ring
        _ ≤ 250 * N₀ ^ 4 * (N₀ ^ 2) ^ 1 := Nat.mul_le_mul_left _ hprod_base
        _ ≤ 400 * N₀ ^ 6 := by
            have : 250 * N₀ ^ 4 * (N₀ ^ 2) ^ 1 = 250 * N₀ ^ 6 := by ring
            omega
        _ = N ^ 2 := hNsq.symm
    · have hMle : M ≤ 2 * N₀ * P := by
        rw [hM, show 3 - 2 = 1 from rfl, pow_one]
        exact Nat.mul_le_mul_right P
          (Nat.mul_le_mul_right N₀ (card_filter_doubleHemi_le_two_of_card_eq_two hc))
      have hexp : 10 ^ #T = 100 * 10 ^ (#T - 2) := by
        conv_lhs => rw [show #T = (#T - 2) + 2 by omega]
        rw [pow_add]
        ring
      calc M ^ 2 * 10 ^ #T
          ≤ (2 * N₀ * P) ^ 2 * 10 ^ #T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMle 2)
        _ = 400 * N₀ ^ 2 * (P ^ 2 * 10 ^ (#T - 2)) := by rw [hexp]; ring
        _ ≤ 400 * N₀ ^ 2 * (N₀ ^ 2) ^ 2 := Nat.mul_le_mul_left _ hprod_base
        _ = N ^ 2 := by rw [hNsq]; ring
    · have hMle : M ≤ P := by
        rw [hM]
        simp only [Nat.sub_self, pow_zero, mul_one]
        exact (Nat.mul_le_mul_right P
          (card_filter_doubleHemi_le_one_of_card_eq_three hc)).trans_eq (one_mul P)
      have hexp : 10 ^ #T = 1000 * 10 ^ (#T - 3) := by
        conv_lhs => rw [show #T = (#T - 3) + 3 by omega]
        rw [pow_add]
        ring
      calc M ^ 2 * 10 ^ #T
          ≤ P ^ 2 * 10 ^ #T := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMle 2)
        _ = 200 * (5 * (P ^ 2 * 10 ^ (#T - 3))) := by rw [hexp]; ring
        _ ≤ 200 * (2 * (N₀ ^ 2) ^ 3) := Nat.mul_le_mul_left _ (hprod_sur rfl hTlt)
        _ = N ^ 2 := by rw [hNsq]; ring
  · have hM0 : M = 0 := by
      dsimp only [a] at hM
      rw [hM, card_filter_doubleHemi_eq_zero_of_four_le hUge]
      simp
    simp [hM0]

private theorem hemiWreath20_nonfull_sq_bound {k : ℕ} (hk : 1 ≤ k)
    (T : Finset (DoubleHemiVert k)) (hTne : T.Nonempty) (hTlt : #T < 3 ^ k) :
    (#((hemiWreath20 k).filter fun E => T ⊆ E)) ^ 2 * 10 ^ #T ≤ (#(hemiWreath20 k)) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact hemiWreath20_succ_nonfull_sq_bound m T hTne hTlt

/-- **Exact spread of `hemiWreath20 k` (`k ≥ 1`):** the `3 ^ k`-uniform `3`-sunflower-free family
`hemiWreath20 k` of cardinality `2 * 10 ^ ((3 ^ k - 1) / 2)` is `hemiWreathSpread k`-spread. -/
theorem isSpread_hemiWreath20 {k : ℕ} (hk : 1 ≤ k) :
    IsSpread (hemiWreathSpread k) (hemiWreath20 k) := by
  intro T
  by_cases hT : T = ∅
  · subst hT
    simp
  · have hTne : T.Nonempty := ne_empty_iff_nonempty.1 hT
    rcases lt_trichotomy #T (3 ^ k) with hlt | heq | hgt
    · refine hemiWreathSpread_pow_mul_le_of_sq (by positivity) ?_
      exact_mod_cast hemiWreath20_nonfull_sq_bound hk T hTne hlt
    · have hle1 : #((hemiWreath20 k).filter fun E => T ⊆ E) ≤ 1 := by
        have hsub : ((hemiWreath20 k).filter fun E => T ⊆ E) ⊆ {T} := by
          intro E hE
          obtain ⟨hEF, hTE⟩ := mem_filter.1 hE
          exact mem_singleton.2 (eq_of_subset_of_card_le hTE
            (by rw [card_of_mem_hemiWreath20 hk hEF, heq])).symm
        exact (card_le_card hsub).trans (by simp)
      rw [heq, hemiWreathSpread_pow, card_hemiWreath20 hk]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by exact_mod_cast hle1)
    · have hemp : ((hemiWreath20 k).filter fun E => T ⊆ E) = ∅ := by
        rw [filter_eq_empty_iff]
        intro E hE hTE
        have := card_le_card hTE
        have := card_of_mem_hemiWreath20 hk hE
        omega
      simp only [hemp, card_empty, Nat.cast_zero, mul_zero]
      positivity

/-- Sharpness of `isSpread_hemiWreath20`: no `κ > hemiWreathSpread k` makes `hemiWreath20 k`
`κ`-spread (attained at any full edge `E ∈ hemiWreath20 k`). -/
theorem not_isSpread_hemiWreath20_of_lt {k : ℕ} (hk : 1 ≤ k) {κ : ℝ}
    (hκ : hemiWreathSpread k < κ) : ¬ IsSpread κ (hemiWreath20 k) := by
  intro hsp
  have hne : (hemiWreath20 k).Nonempty := by
    rw [← card_pos, card_hemiWreath20 hk]
    positivity
  obtain ⟨E, hE⟩ := hne
  have h1 : 1 ≤ #((hemiWreath20 k).filter fun S => E ⊆ S) :=
    card_pos.2 ⟨E, mem_filter.2 ⟨hE, Subset.rfl⟩⟩
  have h1' : (1 : ℝ) ≤ (#((hemiWreath20 k).filter fun S => E ⊆ S) : ℝ) := by exact_mod_cast h1
  have hT := hsp E
  rw [card_of_mem_hemiWreath20 hk hE, card_hemiWreath20 hk] at hT
  have hpow_lt : (hemiWreathSpread k) ^ (3 ^ k) < κ ^ (3 ^ k) :=
    pow_lt_pow_left₀ hκ (hemiWreathSpread_pos k).le (by positivity)
  rw [hemiWreathSpread_pow] at hpow_lt
  have hκpos : 0 ≤ κ ^ (3 ^ k) := pow_nonneg ((hemiWreathSpread_pos k).le.trans hκ.le) _
  nlinarith

/-- Sharpness of `isSpread_hemiWreath10`: no `κ > hemiWreathSpread (k - 1)` makes
`hemiWreath10 k` (`k ≥ 1`) `κ`-spread (attained at a single-child full subtree of size
`3 ^ (k - 1)`). -/
theorem not_isSpread_hemiWreath10_of_lt {k : ℕ} (hk : 1 ≤ k) {κ : ℝ}
    (hκ : hemiWreathSpread (k - 1) < κ) : ¬ IsSpread κ (hemiWreath10 k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel] at hκ ⊢
  intro hsp
  have hne : (hemiWreath10 m).Nonempty := by
    rw [← card_pos, card_hemiWreath10 m]
    positivity
  obtain ⟨E₀, hE₀⟩ := hne
  let T : Finset (Fin 6 × HemiVert m) := E₀.image ((0 : Fin 6), ·)
  have hTcard : #T = 3 ^ m := by
    rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2,
      card_of_mem_hemiWreath10 m hE₀]
  have hE₀ne : E₀.Nonempty := (pairwiseIntersecting_hemiWreath10 m).nonempty_of_mem hE₀
  have houterT : outer T = {0} := by
    ext x
    simp only [T, mem_outer, mem_image, Prod.mk.injEq, mem_singleton]
    constructor
    · rintro ⟨_, _, -, rfl, -⟩; rfl
    · rintro rfl
      obtain ⟨y, hy⟩ := hE₀ne
      exact ⟨y, y, hy, rfl, rfl⟩
  have hsliceT : slice T 0 = E₀ := by
    ext y
    simp [T]
  have hBne : ∀ b ∈ hemiWreath10 m, b.Nonempty := fun b hb =>
    (pairwiseIntersecting_hemiWreath10 m).nonempty_of_mem hb
  have hfilt := card_filter_wreath (A := hemiIcosahedron) (B := hemiWreath10 m)
    card_of_mem_hemiIcosahedron hBne T
  rw [houterT, card_singleton, prod_singleton, hsliceT,
    card_filter_hemiIcosahedron_of_card_eq_one (card_singleton 0)] at hfilt
  have h1 : 1 ≤ #((hemiWreath10 m).filter fun b => E₀ ⊆ b) :=
    card_pos.2 ⟨E₀, mem_filter.2 ⟨hE₀, Subset.rfl⟩⟩
  have hfilt_ge : 5 * (#(hemiWreath10 m)) ^ 2 ≤
      #((hemiWreath10 (m + 1)).filter fun E => T ⊆ E) := by
    change 5 * (#(hemiWreath10 m)) ^ 2 ≤ #((wreath hemiIcosahedron (hemiWreath10 m)).filter _)
    rw [hfilt]
    exact Nat.le_mul_of_pos_right _ h1
  have hcard_succ : #(hemiWreath10 (m + 1)) = 10 * (#(hemiWreath10 m)) ^ 3 := by
    change #(wreath hemiIcosahedron (hemiWreath10 m)) = 10 * (#(hemiWreath10 m)) ^ 3
    rw [card_wreath card_of_mem_hemiIcosahedron hBne, card_hemiIcosahedron]
  have hT : κ ^ #T * (#((hemiWreath10 (m + 1)).filter fun S => T ⊆ S) : ℝ) ≤
      (#(hemiWreath10 (m + 1)) : ℝ) := hsp T
  rw [hTcard, hcard_succ] at hT
  have hfilt_ge' : (5 : ℝ) * (#(hemiWreath10 m) : ℝ) ^ 2 ≤
      (#((hemiWreath10 (m + 1)).filter fun E => T ⊆ E) : ℝ) := by exact_mod_cast hfilt_ge
  have hNpos : (0 : ℝ) < (#(hemiWreath10 m) : ℝ) := by
    rw [card_hemiWreath10 m]; positivity
  have hκpos : 0 < κ ^ (3 ^ m) := pow_pos ((hemiWreathSpread_pos m).trans hκ) _
  have hle2N : κ ^ (3 ^ m) ≤ 2 * (#(hemiWreath10 m) : ℝ) := by
    have hmul : κ ^ (3 ^ m) * (5 * (#(hemiWreath10 m) : ℝ) ^ 2) ≤
        10 * (#(hemiWreath10 m) : ℝ) ^ 3 := by
      calc κ ^ (3 ^ m) * (5 * (#(hemiWreath10 m) : ℝ) ^ 2)
          ≤ κ ^ (3 ^ m) * (#((hemiWreath10 (m + 1)).filter fun E => T ⊆ E) : ℝ) :=
            mul_le_mul_of_nonneg_left hfilt_ge' hκpos.le
        _ ≤ ((10 * (#(hemiWreath10 m)) ^ 3 : ℕ) : ℝ) := hT
        _ = 10 * (#(hemiWreath10 m) : ℝ) ^ 3 := by push_cast; ring
    have hfac : (0 : ℝ) < 5 * (#(hemiWreath10 m) : ℝ) ^ 2 := by positivity
    nlinarith
  have hpow_lt : (hemiWreathSpread m) ^ (3 ^ m) < κ ^ (3 ^ m) :=
    pow_lt_pow_left₀ hκ (hemiWreathSpread_pos m).le (by positivity)
  rw [hemiWreathSpread_pow] at hpow_lt
  rw [card_hemiWreath10 m] at hle2N
  cast_linarith

/-- Explicit numerical beat over `graphFamily` (`κ = 2` for `p = 3`, `κ = 1` for `p = 2`):
at `k = 2` (`w = 9`), `hemiWreathSpread 2 = 20000 ^ (1 / 9) > 3`. -/
theorem three_lt_hemiWreathSpread_two : (3 : ℝ) < hemiWreathSpread 2 := by
  have hpow : (3 : ℝ) ^ (3 ^ 2) < (hemiWreathSpread 2) ^ (3 ^ 2) := by
    rw [hemiWreathSpread_pow]
    norm_num
  by_contra hle
  push Not at hle
  have := pow_le_pow_left₀ (hemiWreathSpread_pos 2).le hle (3 ^ 2)
  linarith

/-- The exact spread threshold `hemiWreathSpread k` converges to `√10` as `k → ∞`. -/
theorem tendsto_hemiWreathSpread_sqrt_ten :
    Filter.Tendsto hemiWreathSpread Filter.atTop (nhds (Real.sqrt 10)) := by
  have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (3 ^ k : ℝ)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun k : ℕ => (3 : ℝ) ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hcomp := tendsto_inv_atTop_zero.comp hpow
    exact hcomp.congr fun k => by simp only [Function.comp_apply, one_div]
  have hrpow :
      Filter.Tendsto (fun k : ℕ => (2 / 5 : ℝ) ^ ((1 : ℝ) / (3 ^ k : ℝ))) Filter.atTop
        (nhds 1) := by
    have hcont : ContinuousAt (fun x : ℝ => (2 / 5 : ℝ) ^ x) 0 :=
      Real.continuousAt_const_rpow (by norm_num)
    have hcomp := hcont.tendsto.comp hinv
    rw [Real.rpow_zero] at hcomp
    exact hcomp.congr fun k => rfl
  have hsq : Filter.Tendsto (fun k : ℕ => (hemiWreathSpread k) ^ 2) Filter.atTop (nhds 10) := by
    have hmul := hrpow.mul_const (10 : ℝ)
    simp only [one_mul] at hmul
    exact hmul.congr fun k => (hemiWreathSpread_sq_eq k).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 10).comp hsq
  exact hsqrt.congr fun k => Real.sqrt_sq (hemiWreathSpread_pos k).le

end IteratedHemiWreath

end Sunflower

end Cslib
