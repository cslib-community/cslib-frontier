/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.KLocality.Exposure
import CslibFrontier.Foundations.BooleanAnalysis.LocalExtrema
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Probability.KLocality.Energy
import Mathlib.Algebra.Group.Fin.Basic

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

* `card_le_of_localizationComplexity_product_le` bounds the number of blocks by
  `4 ^ (d - 1) * (q ^ 2 * 2 ^ m) ^ d` where `d = 2 ^ k` and m is the bit budget.
  Thus the cost grows at least logarithmically for fixed order and alphabet.
  No independence or separation of the hidden bits by block is required.

This is a direct argument in the framework of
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
  apply h j
  apply isKLocal_uniformOfFinset_of_energy (S j) (hs j) (E := fun b => E (φ b)) _
    (fun b => hn _)
  · intro b
    constructor
    · intro hb
      simpa only [φ, Sum.elim_inl, ite_true] using hout _ hb j
    intro hb
    obtain ⟨a, ha⟩ := hu j ⟨b, hb⟩
    have heq : φ b =
        Sum.elim (fun ji : J × ι => (u ji.1 (update x j a ji.1)).val ji.2) y := by
      unfold φ
      congr 1
      funext ⟨t, i⟩
      by_cases ht : t = j
      · subst t
        simp only [update_self, ha, ite_true]
      simp only [update_of_ne ht, ite_eq_right ht]
    rw [heq]
    exact le_antisymm (hle a) (hn _)
  apply comp_mem_lowDegree (φ := φ) _ hd
  rintro (⟨t, i⟩ | i)
  · by_cases ht : t = j
    · simpa only [φ, Sum.elim_inl, ite_eq_left ht] using bitVal_mem_lowDegree (R := ℝ) i
    simpa only [φ, Sum.elim_inl, ite_eq_right ht] using
      const_mem_lowDegree (ι := ι) 1 (bitVal ℝ ((u t (x t)).val i))
  exact const_mem_lowDegree 1 (bitVal ℝ (y i))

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
  cases isEmpty_or_nonempty J with
  | inl hJ => simp
  | inr hJ =>
    have : NeZero q :=
      ⟨(lt_of_lt_of_le (card_pos.mpr (hs hJ.some)) (hsize hJ.some)).ne'⟩
    have letter (j) : ∃ u : Fin q → ↥(S j), Surjective u := by
      have : Nonempty ↥(S j) := nonempty_coe_sort.mpr (hs j)
      obtain ⟨e⟩ : Nonempty (↥(S j) ↪ Fin q) :=
        Embedding.nonempty_of_card_le (by simpa using hsize j)
      exact ⟨invFun e, invFun_surjective e.injective⟩
    choose u hu using letter
    obtain ⟨l, hl, r, hr, rfl⟩ := localizationComplexity_le_iff.mp hm
    obtain ⟨E, hd, hn, hz, _⟩ := hr.exists_support_energy
    rw [PMF.support_map] at hp
    let v (x : J → Fin q) (ji : J × ι) := (u ji.1 (x ji.1)).val ji.2
    let f (y : BitString l) (x : J → Fin q) := E (Sum.elim (v x) y)
    have hf (d : Fin q) (y : BitString l) :
        (fun x => -f y x) ∈ interactions (reflectBlock d) univ (k + 1) := by
      apply Submodule.neg_mem _ (x := f y)
      apply interactions_of_mem_lowDegree (fun j a => (u j a).val)
        (E := fun b => E (Sum.elim b y)) _ d
      apply comp_mem_lowDegree (φ := fun b => Sum.elim b y) _ hd
      rintro (i | i)
      · exact bitVal_mem_lowDegree i
      exact const_mem_lowDegree 1 (bitVal ℝ (y i))
    have hx (x : J → Fin q) :
        ∃ y, (Fintype.card J : ℝ) ≤ ∑ d, score (reflectBlock d) univ (fun z => -f y z) x := by
      obtain ⟨z, hmem, he⟩ := (hp (v x)).mpr fun j => (u j (x j)).property
      refine ⟨z ∘ Sum.inr, card_le_score _ _ ?_ (fun _ => hn _) ?_⟩
      · unfold f
        rw [← he, hz]
        convert hmem using 1
        funext i
        cases i <;> rfl
      exact exists_raise h u hu hd hn (fun w hw => (hp _).mp ⟨w, (hz w).mp hw, rfl⟩) _ x
    have hb := card_le_of_cover reflectBlock (fun y x => -f y x)
      reflectBlock_involutive reflectBlock_commute hf hx
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] at hb
    exact hb.trans (by gcongr)

end Cslib.BitString
