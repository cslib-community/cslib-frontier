/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality
import CslibFrontier.Foundations.BooleanAnalysis.LocalExtrema
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Probability.KLocality.Energy
import CslibFrontier.Probability.KLocality.Exposure
import Mathlib.Data.Fintype.Sigma

/-!
# Quantitative direct products for nonlocal supports

Take a law whose support is a Cartesian product of nonempty Boolean relations,
each of size at most `q`. The masses need not factor. Suppose none of the
uniform laws on these relations is local at order `k + 1`.

Fix the hidden bits in an exposing energy of a lift. At a zero, each block
admits some replacement by another allowed letter which raises the energy.
Otherwise the restriction to that block alone would expose its whole relation.
Index the letters by residues modulo `q`, allowing repetitions. Reflections
of one residue at a time reach all replacements. Applied to the negative of
the energy, the score bound for commuting involutions limits how many words
each hidden string can cover.

## Main results

* `Cslib.BitString.card_le_of_localizationComplexity_product_le` bounds the number of blocks by
  `4 ^ (d - 1) * (q ^ 2 * 2 ^ m) ^ d` where `d = 2 ^ k` and `m` is the bit budget.
  Thus the cost grows at least logarithmically for fixed order and alphabet.
  No independence or separation of the hidden bits by block is required.
* `Cslib.BitString.IsKLocal.support_ncard_product_le` bounds the number of supported pairs
  of visible and hidden words, counting every extension.
* `Cslib.BitString.support_ncard_le_of_localizationComplexity_le` gives a density bound even
  when some product words are missing. For equal factor sizes, keeping a fraction `ρ` loses at
  most `log₂(1/ρ)` bits from the full product lower bound. The distribution still has to be
  supported inside the product.

This is an original quantitative direct-product bound in the localization-complexity framework of
[Schlesinger and Grochow][SchlesingerGrochow2026].
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF LocalExtrema Finset Function

variable {J ι : Type*} {q k m l : ℕ}

section Reflections

variable [DecidableEq J]

private def reflectBlock (d : Fin q) (j : J) (x : J → Fin q) : J → Fin q :=
  update x j (d - x j)

private theorem reflectBlock_involutive [NeZero q] (d : Fin q) (j : J) :
    Involutive (reflectBlock d j) := by
  intro x
  simp only [reflectBlock, update_self, sub_sub_cancel, update_idem, update_eq_self]

private theorem reflectBlock_commute (d : Fin q) (i j : J) :
    Function.Commute (reflectBlock d i) (reflectBlock d j) := by
  by_cases h : i = j
  · rw [h]
  intro x
  simp only [reflectBlock, update_of_ne h, update_of_ne (Ne.symm h), update_comm h]

variable [Fintype J]

private theorem interactions_of_mem_lowDegree (u : J → Fin q → ι → Bool)
    {E : (J × ι → Bool) → ℝ} (he : E ∈ lowDegree ℝ (J × ι) k) (d : Fin q) :
    (fun x : J → Fin q => E (fun ji => u ji.1 (x ji.1) ji.2)) ∈
      interactions (reflectBlock d) univ k := by
  induction he using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s, hs, rfl⟩ := hg
    apply Submodule.subset_span
    refine ⟨s.image Prod.fst, card_image_le.trans hs, fun i _ hi x => ?_⟩
    refine prod_congr rfl fun ji hj => ?_
    have h : ji.1 ≠ i := fun h => hi (mem_image.mpr ⟨ji, hj, h⟩)
    simp only [reflectBlock, update_of_ne h]
  | zero => exact Submodule.zero_mem _
  | add g h _ _ hg hh => exact Submodule.add_mem _ hg hh
  | smul a g _ hg => exact Submodule.smul_mem _ a hg

private theorem card_le_score [NeZero q] (f : (J → Fin q) → ℝ) (x : J → Fin q)
    (hx : f x = 0) (hn : ∀ z, 0 ≤ f z) (hr : ∀ j, ∃ a, 0 < f (update x j a)) :
    (Fintype.card J : ℝ) ≤ ∑ d, score (reflectBlock d) univ (fun z => -f z) x := by
  simp only [score, hx, neg_zero, zero_sub, neg_neg]
  rw [sum_comm]
  have hj (j : J) : 1 ≤ ∑ d, Real.sign (f (reflectBlock d j x)) := by
    obtain ⟨a, ha⟩ := hr j
    have h : 0 < f (reflectBlock (a + x j) j x) := by
      simpa only [reflectBlock, add_sub_cancel_right] using ha
    rw [← Real.sign_of_pos h]
    refine single_le_sum (f := fun d => Real.sign (f (reflectBlock d j x))) ?_ (mem_univ _)
    intro d _
    rcases (hn (reflectBlock d j x)).eq_or_lt with e | e
    · rw [← e, Real.sign_zero]
    rw [Real.sign_of_pos e]
    exact zero_le_one
  simpa using sum_le_sum (s := univ) fun j _ => hj j

end Reflections

variable [Finite ι] {S : J → Finset (ι → Bool)} {hs : ∀ j, (S j).Nonempty}

private theorem exists_raise [DecidableEq J]
    (h : ∀ j, ¬IsKLocal k (uniformOfFinset (S j) (hs j)))
    (u : ∀ j, Fin q → ↥(S j)) (hu : ∀ j, Surjective (u j))
    {E : ((J × ι ⊕ Fin l) → Bool) → ℝ} (hd : E ∈ lowDegree ℝ (J × ι ⊕ Fin l) k)
    (hn : ∀ z, 0 ≤ E z) (hout : ∀ z, E z = 0 → ∀ j, (fun i => z (.inl (j, i))) ∈ S j)
    (y : BitString l) (x : J → Fin q) (j : J) :
    ∃ a, 0 < E (Sum.elim (fun ji : J × ι =>
      (u ji.1 (update x j a ji.1)).val ji.2) y) := by
  let φ (b : ι → Bool) :=
    Sum.elim (fun ji : J × ι => if ji.1 = j then b ji.2 else (u ji.1 (x ji.1)).val ji.2) y
  by_contra! hle
  refine h j (isKLocal_uniformOfFinset_of_energy (S j) (hs j) (E := fun b => E (φ b))
    ?_ (fun _ => hn _) fun b => ⟨?_, ?_⟩)
  · refine comp_mem_lowDegree (φ := φ) ?_ hd
    rintro (⟨t, i⟩ | i)
    · by_cases ht : t = j
      · simpa only [φ, Sum.elim_inl, ite_eq_left ht] using bitVal_mem_lowDegree (R := ℝ) i
      simpa only [φ, Sum.elim_inl, ite_eq_right ht] using
        const_mem_lowDegree (ι := ι) 1 (bitVal ℝ ((u t (x t)).val i))
    exact const_mem_lowDegree 1 (bitVal ℝ (y i))
  · exact fun hb => by simpa only [φ, Sum.elim_inl, ite_true] using hout _ hb j
  · intro hb
    obtain ⟨a, ha⟩ := hu j ⟨b, hb⟩
    have heq : φ b =
        Sum.elim (fun ji : J × ι => (u ji.1 (update x j a ji.1)).val ji.2) y := by
      refine congrArg (fun g => Sum.elim g y) (funext fun ⟨t, i⟩ => ?_)
      rcases eq_or_ne t j with rfl | ht
      · simp only [ite_true, update_self, ha]
      · simp only [ite_eq_right ht, update_of_ne ht]
    exact le_antisymm (heq ▸ hle a) (hn _)

private def readBlocks (u : ∀ j, Fin q → ↥(S j)) (x : J → Fin q) (ji : J × ι) : Bool :=
  (u ji.1 (x ji.1)).val ji.2

private theorem exists_scores [Fintype J] [DecidableEq J] [NeZero q]
    (h : ∀ j, ¬IsKLocal (k + 1) (uniformOfFinset (S j) (hs j)))
    (hsize : ∀ j, (S j).card ≤ q) {r : PMF (J × ι ⊕ Fin l → Bool)}
    (hr : IsKLocal (k + 1) r)
    (hout : ∀ w ∈ r.support, ∀ j, (fun i => w (.inl (j, i))) ∈ S j) :
    ∃ (u : ∀ j, Fin q → ↥(S j)) (F : BitString l → (J → Fin q) → ℝ),
      (∀ j, Surjective (u j)) ∧ (∀ d y, F y ∈ interactions (reflectBlock d) univ (k + 1)) ∧
      ∀ x y, Sum.elim (readBlocks u x) y ∈ r.support →
        (Fintype.card J : ℝ) ≤ ∑ d, score (reflectBlock d) univ (F y) x := by
  classical
  have letter (j) : ∃ u : Fin q → ↥(S j), Surjective u := by
    have : Nonempty ↥(S j) := nonempty_coe_sort.mpr (hs j)
    obtain ⟨e⟩ : Nonempty (↥(S j) ↪ Fin q) :=
      Embedding.nonempty_of_card_le (by simpa using hsize j)
    exact ⟨invFun e, invFun_surjective e.injective⟩
  choose u hu using letter
  obtain ⟨E, hd, hn, hz, _⟩ := hr.exists_support_energy
  let f (y : BitString l) (x : J → Fin q) := E (Sum.elim (readBlocks u x) y)
  have hf (d : Fin q) (y : BitString l) :
      (fun x => -f y x) ∈ interactions (reflectBlock d) univ (k + 1) := by
    refine Submodule.neg_mem _ (interactions_of_mem_lowDegree (fun j a => (u j a).val)
      (E := fun b => E (Sum.elim b y)) (comp_mem_lowDegree ?_ hd) d)
    rintro (i | i)
    · exact bitVal_mem_lowDegree i
    exact const_mem_lowDegree 1 (bitVal ℝ (y i))
  refine ⟨u, fun y x => -f y x, hu, hf, fun x y hy => ?_⟩
  exact card_le_score _ _ ((hz _).mpr hy) (fun _ => hn _)
    (exists_raise h u hu hd hn (fun w hw => hout w ((hz w).mp hw)) y x)

/-- **Counting all extensions.** The joint support counts each pair of a visible
word and one of its possible hidden strings. Only containment in the product
of allowed visible letters is needed. For equal alphabet sizes, its fraction
of all possible pairs decays at least as the reciprocal of the `2 ^ k`-th
root of the number of blocks, with a constant independent of the hidden length. -/
theorem IsKLocal.support_ncard_product_le [Finite J] {r : PMF (J × ι ⊕ Fin l → Bool)}
    (hr : IsKLocal (k + 1) r)
    (h : ∀ j, ¬IsKLocal (k + 1) (uniformOfFinset (S j) (hs j)))
    (hsize : ∀ j, (S j).card ≤ q)
    (hout : ∀ w ∈ r.support, ∀ j, (fun i => w (.inl (j, i))) ∈ S j) :
    Nat.card J * r.support.ncard ^ (2 ^ k) ≤
      4 ^ (2 ^ k - 1) * (q ^ 2 * 2 ^ l * q ^ Nat.card J) ^ (2 ^ k) := by
  classical
  let := Fintype.ofFinite J
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j₀⟩⟩
  · simp
  have : NeZero q := ⟨(lt_of_lt_of_le (card_pos.mpr (hs j₀)) (hsize j₀)).ne'⟩
  obtain ⟨u, F, hu, hF, hx⟩ := exists_scores h hsize hr hout
  let X (y : BitString l) := univ.filter fun x => Sum.elim (readBlocks u x) y ∈ r.support
  have hb := sum_card_pow_le reflectBlock F reflectBlock_involutive reflectBlock_commute
    hF X (fun y x hmem => hx x y (mem_filter.mp hmem).2)
  have hc : r.support.ncard ≤ ∑ y, (X y).card := by
    let g (a : Σ y, ↥(X y)) : ↥r.support :=
      ⟨Sum.elim (readBlocks u a.2.val) a.1, (mem_filter.mp a.2.property).2⟩
    have hg : Surjective g := by
      rintro ⟨w, hw⟩
      choose x he using fun j => hu j ⟨_, hout w hw j⟩
      have ew : Sum.elim (readBlocks u x) (w ∘ Sum.inr) = w := by
        have hrb : readBlocks u x = w ∘ Sum.inl :=
          funext fun ⟨j, i⟩ => congrFun (congrArg Subtype.val (he j)) i
        rw [hrb, Sum.elim_comp_inl_inr]
      exact ⟨⟨w ∘ Sum.inr, x, mem_filter.mpr ⟨mem_univ _, ew.symm ▸ hw⟩⟩, Subtype.ext ew⟩
    have hgcard := Nat.card_le_card_of_surjective g hg
    rw [Nat.card_coe_set_eq, Nat.card_sigma] at hgcard
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hgcard
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hb
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)).trans hb

/-- **Direct products with deletions.** The visible support can be any subset
of the product. The bound charges the actual number of supported words.
No assumptions on the masses of retained words are needed. -/
theorem support_ncard_le_of_localizationComplexity_le [Finite J]
    (h : ∀ j, ¬IsKLocal (k + 1) (uniformOfFinset (S j) (hs j)))
    (hsize : ∀ j, (S j).card ≤ q) {p : PMF (J × ι → Bool)}
    (hout : ∀ x ∈ p.support, ∀ j, (fun i => x (j, i)) ∈ S j)
    (hm : localizationComplexity (k + 1) p ≤ m) :
    Nat.card J * p.support.ncard ^ (2 ^ k) ≤
      4 ^ (2 ^ k - 1) * (q ^ 2 * 2 ^ m * q ^ Nat.card J) ^ (2 ^ k) := by
  obtain ⟨l, hl, r, hr, rfl⟩ := localizationComplexity_le_iff.mp hm
  rw [PMF.support_map] at hout ⊢
  have hb := hr.support_ncard_product_le h hsize (fun w hw => hout _ ⟨w, hw, rfl⟩)
  refine le_trans ?_ (le_trans hb ?_)
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Set.ncard_image_le (Set.toFinite _)) _)
  gcongr

/-- **Quantitative direct product.** Each factor may have its own nonlocal support,
of size at most `q`. With order `k + 1` and budget `m`, the number of factors
is at most `4 ^ (2 ^ k - 1) * (q ^ 2 * 2 ^ m) ^ (2 ^ k)`. -/
theorem card_le_of_localizationComplexity_product_le [Finite J]
    (h : ∀ j, ¬IsKLocal (k + 1) (uniformOfFinset (S j) (hs j)))
    (hsize : ∀ j, (S j).card ≤ q) {p : PMF (J × ι → Bool)}
    (hp : ∀ x, x ∈ p.support ↔ ∀ j, (fun i => x (j, i)) ∈ S j)
    (hm : localizationComplexity (k + 1) p ≤ m) :
    Nat.card J ≤ 4 ^ (2 ^ k - 1) * (q ^ 2 * 2 ^ m) ^ (2 ^ k) := by
  classical
  let := Fintype.ofFinite J
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j₀⟩⟩
  · simp
  have : NeZero q := ⟨(lt_of_lt_of_le (card_pos.mpr (hs j₀)) (hsize j₀)).ne'⟩
  obtain ⟨l, hl, r, hr, rfl⟩ := localizationComplexity_le_iff.mp hm
  rw [PMF.support_map] at hp
  obtain ⟨u, F, _, hF, hscore⟩ := exists_scores h hsize hr
    (fun w hw => (hp _).mp ⟨w, hw, rfl⟩)
  have hx (x : J → Fin q) : ∃ y, (Fintype.card J : ℝ) ≤
      ∑ d, score (reflectBlock d) univ (F y) x := by
    obtain ⟨z, hmem, he⟩ := (hp (readBlocks u x)).mpr fun j => (u j (x j)).property
    exact ⟨z ∘ Sum.inr, hscore _ _ (by simpa only [← he, Sum.elim_comp_inl_inr] using hmem)⟩
  have hb := card_le_of_cover reflectBlock F reflectBlock_involutive reflectBlock_commute hF hx
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hb
  exact hb.trans (by gcongr)

end Cslib.BitString
