/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.AlternatingForms
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonClassification
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.SymplecticFrames
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Ring

/-!
# Sloane–Berlekamp Exact Weight Enumerator of `RM(2, n)` and Quadratic Bent Count

This module establishes the complete weight enumerator of the second-order binary Reed–Muller code
`RM(2, n)` (Sloane–Berlekamp 1970) and deduces the exact count of quadratic bent functions on
`2 * k` bits.

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.sloaneBerlekampCount`: exact count of codewords in `RM(2, n)`
  of weight `2 ^ (n - 1) - 2 ^ (n - 1 - h)` (and equally `2 ^ (n - 1) + 2 ^ (n - 1 - h)`).

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.card_rm2_weight_sloaneBerlekamp`: exact counts of non-balanced,
  non-constant `RM(2, n)` codewords.
* `Cslib.BooleanAnalysis.DicksonBent.card_rm2_weight_balanced`: exact count of balanced codewords
  of weight `2 ^ (n - 1)` in `RM(2, n)`.
* `Cslib.BooleanAnalysis.DicksonBent.exists_quadratic_weight_iff`: complete characterization of the
  weight spectrum of `RM(2, n)`.
* `Cslib.BooleanAnalysis.DicksonBent.card_quadratic_bent`: exact count
  `2 ^ (k ^ 2 + k + 1) * ∏ j ∈ range k, (2 ^ (2 * j + 1) - 1)` of quadratic bent functions on
  `2 * k` bits.

## Implementation notes

* The weight count `card_rm2_weight_sloaneBerlekamp` partitions `RM(2, n)` codewords of weight
  `2 ^ (n - 1) ∓ 2 ^ (n - 1 - h)` by their polar form `quadPolarForm f`: `halfRank_of_weight_eq`
  shows every such form has radical cardinality `2 ^ (n - 2 * h)`, and each fiber has constant
  cardinality `2 ^ (2 * h)` by `card_fiber_weight_of_alt`.
* `card_quadratic_bent` identifies quadratic bent functions on `2 * k` bits as the disjoint union
  of the `h = k` non-balanced weight classes `2 ^ (2 * k - 1) ∓ 2 ^ (k - 1)`, then simplifies the
  resulting ratio in `sloaneBerlekampCount (2 * k) k`.
-/

assert_not_exists Real

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

public section

/-! ### Exact count of alternating forms and `RM(2, n)` weight enumerator -/

/-- The Sloane–Berlekamp count of codewords in `RM(2, n)` of weight `2 ^ (n - 1) - 2 ^ (n - 1 - h)`
(and equally of weight `2 ^ (n - 1) + 2 ^ (n - 1 - h)`). -/
@[expose] def sloaneBerlekampCount (n h : ℕ) : ℕ :=
  2 ^ (h * (h + 1)) * ((∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) /
    (∏ j ∈ range h, (4 ^ (j + 1) - 1)))

private theorem prod_four_pow_sub_one_pos (h : ℕ) :
    0 < ∏ j ∈ range h, (4 ^ (j + 1) - 1) :=
  Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun j _ =>
    Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide : 1 < 4) (Nat.succ_ne_zero j))

private def altFormsOfRad (n h : ℕ) :
    Finset ((Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2) :=
  univ.filter fun B =>
    IsAltSymBilin B ∧
    (univ.filter fun u : Fin n → ZMod 2 => ∀ w, B u w = 0).card = 2 ^ (n - 2 * h)

private theorem card_altBilin_eq {n h : ℕ} (hh : 2 * h ≤ n) :
    (altFormsOfRad n h).card =
      2 ^ (h * (h - 1)) * ((∏ i ∈ range (2 * h), (2 ^ (n - i) - 1)) /
        (∏ j ∈ range h, (4 ^ (j + 1) - 1))) := by
  have hfac := sloaneBerlekamp_double_count_factor hh
  have hdvd := sloaneBerlekamp_den_dvd_num hh
  apply Nat.eq_of_mul_eq_mul_right (prod_four_pow_sub_one_pos h)
  rw [altFormsOfRad, hfac, mul_assoc, Nat.div_mul_cancel hdvd]

private theorem halfRank_of_weight_eq {n h : ℕ} (hh1 : 1 ≤ h) (hhn : 2 * h ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : boolAlgDeg f ≤ 2)
    (hwt : boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ∨
      boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h)) :
    (univ.filter fun u : Fin n → ZMod 2 => ∀ w, quadPolarForm f u w = 0).card =
      2 ^ (n - 2 * h) := by
  obtain ⟨⟨h', ε, c⟩, ⟨hv, heq⟩, _⟩ := existsUnique_dicksonNormalForm f hf
  obtain ⟨hrank, _, hwf_fn⟩ := dickson_invariants_and_weight hf hv heq
  have hn : 1 ≤ n := by omega
  have hwf := hwf_fn hn
  have h2pos : 0 < 2 ^ (n - 1 - h) := Nat.pow_pos (by omega)
  have hle : 2 ^ (n - 1 - h) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  -- Non-balanced weight forces `ε = false` and uniquely determines the half-rank `h' = h`.
  have hε : ε = false := by
    cases hε' : ε
    · rfl
    · exfalso
      rw [hε'] at hwf
      simp only [↓reduceIte] at hwf
      rcases hwt with h1 | h2 <;> omega
  subst hε
  simp only [Bool.false_eq_true, ↓reduceIte] at hwf
  have hh'_le : 2 * h' ≤ n := by omega
  have hle' : 2 ^ (n - 1 - h') ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2pos' : 0 < 2 ^ (n - 1 - h') := Nat.pow_pos (by omega)
  have hpow_eq : 2 ^ (n - 1 - h') = 2 ^ (n - 1 - h) := by
    by_cases hc : c = 0
    · simp only [hc, ↓reduceIte] at hwf
      rcases hwt with h1 | h2 <;> omega
    · simp only [hc, ↓reduceIte] at hwf
      rcases hwt with h1 | h2 <;> omega
  have hexp_eq : n - 1 - h' = n - 1 - h := Nat.pow_right_injective (by omega : 1 < 2) hpow_eq
  have hh'_eq : h' = h := by omega
  subst h'
  have hfr : Module.finrank (ZMod 2) (polarRadical f hf) = n - 2 * h := by omega
  classical
  have hcard := card_submodule_eq_pow_finrank (polarRadical f hf)
  rw [hfr] at hcard
  simpa [polarRadical] using hcard

/-- **Sloane–Berlekamp theorem (1970):** exact closed-form counts for every non-balanced,
non-constant weight of the second-order binary Reed–Muller code `RM(2, n)`. -/
theorem card_rm2_weight_sloaneBerlekamp {n h : ℕ} (hh1 : 1 ≤ h) (hhn : 2 * h ≤ n) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h)).card =
      sloaneBerlekampCount n h ∧
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h)).card =
      sloaneBerlekampCount n h := by
  have hAB_card := card_altBilin_eq hhn
  have hexp_mul : 2 ^ (2 * h) * 2 ^ (h * (h - 1)) = 2 ^ (h * (h + 1)) := by
    rw [← pow_add]
    congr 1
    zify [hh1]
    ring
  -- Fiber the weight-`w` codewords over `altFormsOfRad n h` via `quadPolarForm`.
  have hcount : ∀ (w : ℕ),
      (w = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ∨ w = 2 ^ (n - 1) + 2 ^ (n - 1 - h)) →
      (∀ B ∈ altFormsOfRad n h, (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧ boolHammingWeight f = w).card = 2 ^ (2 * h)) →
      (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = w).card = sloaneBerlekampCount n h := by
    intro w hw hfib
    have hpart : (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
        boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = w).card =
        ∑ B ∈ altFormsOfRad n h, (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
          boolAlgDeg f ≤ 2 ∧ quadPolarForm f = B ∧ boolHammingWeight f = w).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun f _ => ⟨quadPolarForm f, f⟩) ?_ ?_ ?_
      · intro f hf
        rcases (mem_filter.mp hf).2 with ⟨hdeg, hwt⟩
        rw [Finset.mem_sigma]
        refine ⟨mem_filter.mpr ⟨mem_univ _, quadPolarForm_isAltSymBilin hdeg,
            halfRank_of_weight_eq hh1 hhn hdeg
              (hw.imp (fun h' => hwt.trans h') (fun h' => hwt.trans h'))⟩,
          mem_filter.mpr ⟨mem_univ _, hdeg, rfl, hwt⟩⟩
      · intro _ _ _ _ h'
        exact eq_of_heq (Sigma.ext_iff.mp h').2
      · rintro ⟨B, f⟩ hp
        have hp' := Finset.mem_sigma.mp hp
        rcases (mem_filter.mp hp'.2).2 with ⟨hdeg, hpol, hwt⟩
        exact ⟨f, mem_filter.mpr ⟨mem_univ _, hdeg, hwt⟩, Sigma.ext hpol HEq.rfl⟩
    rw [hpart, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, hAB_card]
    unfold sloaneBerlekampCount
    rw [← hexp_mul]
    ring
  refine ⟨hcount _ (Or.inl rfl) fun B hB =>
      (card_fiber_weight_of_alt hh1 hhn B (mem_filter.mp hB).2.1 (mem_filter.mp hB).2.2).1,
    hcount _ (Or.inr rfl) fun B hB =>
      (card_fiber_weight_of_alt hh1 hhn B (mem_filter.mp hB).2.1 (mem_filter.mp hB).2.2).2⟩

private theorem boolHammingWeight_mem_quadratic_spectrum {n : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : boolAlgDeg f ≤ 2) :
    boolHammingWeight f = 0 ∨ boolHammingWeight f = 2 ^ (n - 1) ∨
    boolHammingWeight f = 2 ^ n ∨
    ∃ h : ℕ, 1 ≤ h ∧ 2 * h ≤ n ∧
      (boolHammingWeight f = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ∨
       boolHammingWeight f = 2 ^ (n - 1) + 2 ^ (n - 1 - h)) := by
  obtain ⟨⟨h, ε, c⟩, ⟨hv, heq⟩, _⟩ := existsUnique_dicksonNormalForm f hf
  obtain ⟨_, _, hwf_fn⟩ := dickson_invariants_and_weight hf hv heq
  have hwf := hwf_fn hn
  cases hε : ε
  · simp only [hε, Bool.false_eq_true, ↓reduceIte] at hwf
    have h2h : 2 * h ≤ n := hv.two_mul_le
    by_cases hh0 : h = 0
    · subst hh0
      rcases ZMod.eq_zero_or_one c with rfl | rfl
      · left
        simpa using hwf
      · right
        right
        left
        have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := (mul_pow_sub_one (by omega) 2).symm
        simpa [two_mul] using hwf.trans (by omega : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n)
    · right
      right
      right
      refine ⟨h, by omega, h2h, ?_⟩
      rcases ZMod.eq_zero_or_one c with rfl | rfl
      · left
        simpa using hwf
      · right
        simpa using hwf
  · right
    left
    simpa [hε] using hwf

private def rm2Code (n : ℕ) : Finset ((Fin n → ZMod 2) → ZMod 2) :=
  univ.filter fun f => boolAlgDeg f ≤ 2

private def rm2OfWeight (n w : ℕ) : Finset ((Fin n → ZMod 2) → ZMod 2) :=
  (rm2Code n).filter fun f => boolHammingWeight f = w

/-- Exact count of balanced (`weight = 2 ^ (n - 1)`) codewords in `RM(2, n)` (`1 ≤ n`). -/
theorem card_rm2_weight_balanced {n : ℕ} (hn : 1 ≤ n) :
    (univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (n - 1)).card =
      2 ^ (1 + n + n.choose 2) - 2 -
        2 * ∑ h ∈ (range (n / 2)).map ⟨Nat.succ, Nat.succ_injective⟩,
          sloaneBerlekampCount n h := by
  set Hset := (range (n / 2)).map ⟨Nat.succ, Nat.succ_injective⟩
  let nbWt (p : ℕ × Bool) : ℕ :=
    if p.snd then 2 ^ (n - 1) + 2 ^ (n - 1 - p.fst) else 2 ^ (n - 1) - 2 ^ (n - 1 - p.fst)
  have hW_eq : ∀ w, rm2OfWeight n w = univ.filter fun f : (Fin n → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = w := fun w => by
    ext f
    simp [rm2OfWeight, rm2Code]
  -- Step 1: Count the two constant codewords (weights `0` and `2 ^ n`).
  have hW0 : (rm2OfWeight n 0).card = 1 := by
    have hsing : rm2OfWeight n 0 = {fun _ => 0} := by
      ext f
      simp only [rm2OfWeight, rm2Code, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun ⟨_, h0⟩ => funext fun x => by_contra fun hne => by
          have : 0 < boolHammingWeight f :=
            Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
          omega,
        fun hf => ⟨by
          rw [hf, boolAlgDeg_const]
          exact Nat.zero_le 2, by simp [hf, boolHammingWeight]⟩⟩
    rw [hsing, Finset.card_singleton]
  have hWn : (rm2OfWeight n (2 ^ n)).card = 1 := by
    have hsing : rm2OfWeight n (2 ^ n) = {fun _ => 1} := by
      ext f
      simp only [rm2OfWeight, rm2Code, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun ⟨_, hfull⟩ => funext fun x => by
          have hall : (univ.filter fun y : Fin n → ZMod 2 => f y ≠ 0) = univ :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (by simpa [boolHammingWeight, Fintype.card_pi] using hfull.ge)
          have hx : x ∈ univ.filter fun y : Fin n → ZMod 2 => f y ≠ 0 := hall.symm ▸ mem_univ x
          exact ZMod.eq_one_of_ne_zero (mem_filter.mp hx).2,
        fun hf => ⟨by
          rw [hf, boolAlgDeg_const]
          exact Nat.zero_le 2,
          by simp [hf, boolHammingWeight, Fintype.card_pi, Fintype.card_fin]⟩⟩
    rw [hsing, Finset.card_singleton]
  -- Step 2: Partition `rm2Code n` over `{0, 2 ^ n, 2 ^ (n - 1)}` and the `±` non-balanced weights.
  have hH_mem : ∀ h ∈ Hset, 1 ≤ h ∧ 2 * h ≤ n := fun h hh => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hh
    have := mem_range.mp hk
    dsimp only [Function.Embedding.coeFn_mk]
    exact ⟨Nat.succ_pos k, by omega⟩
  have h2pow_gt : ∀ h ∈ Hset, 0 < 2 ^ (n - 1 - h) ∧ 2 ^ (n - 1 - h) < 2 ^ (n - 1) := fun h hh => by
    obtain ⟨_, _⟩ := hH_mem h hh
    exact ⟨Nat.pow_pos (by omega), Nat.pow_lt_pow_right (by omega) (by omega)⟩
  set Nset : Finset ℕ := (Hset ×ˢ (univ : Finset Bool)).image nbWt
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := (mul_pow_sub_one (by omega) 2).symm
  have hdisj_base : Disjoint ({0, 2 ^ n, 2 ^ (n - 1)} : Finset ℕ) Nset := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨⟨h, b⟩, hp, rfl⟩ := Finset.mem_image.mp h2
    have g := h2pow_gt h (Finset.mem_product.mp hp).1
    simp only [mem_insert, mem_singleton] at h1
    cases b <;> simp only [nbWt, Bool.false_eq_true, ↓reduceIte] at h1 <;>
      rcases h1 with h' | h' | h' <;> omega
  have hinj : Set.InjOn nbWt (Hset ×ˢ (univ : Finset Bool) : Finset (ℕ × Bool)) := by
    rintro ⟨h₁, b₁⟩ hp₁ ⟨h₂, b₂⟩ hp₂ heq
    have hh₁ := (Finset.mem_product.mp (Finset.mem_coe.mp hp₁)).1
    have hh₂ := (Finset.mem_product.mp (Finset.mem_coe.mp hp₂)).1
    have g₁ := h2pow_gt h₁ hh₁
    have g₂ := h2pow_gt h₂ hh₂
    have b1 := (hH_mem h₁ hh₁).2
    have b2 := (hH_mem h₂ hh₂).2
    cases b₁ <;> cases b₂ <;> simp only [nbWt, Bool.false_eq_true, ↓reduceIte] at heq <;>
      first
      | omega
      | (have hexp := Nat.pow_right_injective (by omega : 1 < 2)
          (by omega : 2 ^ (n - 1 - h₁) = 2 ^ (n - 1 - h₂))
         exact Prod.ext (by omega) rfl)
  have htot : (rm2Code n).card = ∑ w ∈ ({0, 2 ^ n, 2 ^ (n - 1)} : Finset ℕ) ∪ Nset,
      (rm2OfWeight n w).card := by
    rw [← Finset.card_biUnion fun w₁ _ w₂ _ hne => Finset.disjoint_left.mpr fun f h₁ h₂ =>
      hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)]
    congr 1
    ext f
    simp only [Finset.mem_biUnion, rm2OfWeight, mem_filter]
    refine ⟨fun hf => ⟨boolHammingWeight f, ?_, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
    rcases boolHammingWeight_mem_quadratic_spectrum hn (mem_filter.mp hf).2 with
      h0 | hmid | hn' | ⟨h, hh1, h2h, hlo | hhi⟩
    · exact mem_union_left _ (by simp [h0])
    · exact mem_union_left _ (by simp [hmid])
    · exact mem_union_left _ (by simp [hn'])
    · exact mem_union_right _ (Finset.mem_image.mpr ⟨(h, false),
        Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨h - 1, mem_range.mpr (by omega),
          Nat.sub_add_cancel hh1⟩, mem_univ _⟩, hlo.symm⟩)
    · exact mem_union_right _ (Finset.mem_image.mpr ⟨(h, true),
        Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨h - 1, mem_range.mpr (by omega),
          Nat.sub_add_cancel hh1⟩, mem_univ _⟩, hhi.symm⟩)
  -- Step 3: Evaluate both sums and solve for the balanced count.
  have hsum_nb : ∑ w ∈ Nset, (rm2OfWeight n w).card = 2 * ∑ h ∈ Hset, sloaneBerlekampCount n h := by
    rw [Finset.sum_image hinj, Finset.sum_product, two_mul, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun h hh => ?_
    have hc := card_rm2_weight_sloaneBerlekamp (hH_mem h hh).1 (hH_mem h hh).2
    simp [nbWt, hW_eq, hc.1, hc.2]
  have hsum_base : ∑ w ∈ ({0, 2 ^ n, 2 ^ (n - 1)} : Finset ℕ), (rm2OfWeight n w).card =
      2 + (rm2OfWeight n (2 ^ (n - 1))).card := by
    have h0n : (0 : ℕ) ≠ 2 ^ n := (Nat.pow_pos (by omega : 0 < 2)).ne
    have h0m : (0 : ℕ) ≠ 2 ^ (n - 1) := (Nat.pow_pos (by omega : 0 < 2)).ne
    have hnm : (2 : ℕ) ^ n ≠ 2 ^ (n - 1) :=
      (Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : n - 1 < n)).ne'
    rw [Finset.sum_insert (by simp [h0n, h0m]), Finset.sum_insert (by simp [hnm]),
      Finset.sum_singleton, hW0, hWn]
    omega
  rw [Finset.sum_union hdisj_base, hsum_base, hsum_nb] at htot
  rw [show (rm2Code n).card = 2 ^ (1 + n + n.choose 2) from card_boolAlgDeg_le_two n] at htot
  rw [← hW_eq]
  omega

/-- Complete weight-spectrum characterization of `RM(2, n)` (`1 ≤ n`). -/
theorem exists_quadratic_weight_iff {n w : ℕ} (hn : 1 ≤ n) :
    (∃ f : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = w) ↔
      w = 0 ∨ w = 2 ^ (n - 1) ∨ w = 2 ^ n ∨
      ∃ h : ℕ, 1 ≤ h ∧ 2 * h ≤ n ∧
        (w = 2 ^ (n - 1) - 2 ^ (n - 1 - h) ∨ w = 2 ^ (n - 1) + 2 ^ (n - 1 - h)) := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact boolHammingWeight_mem_quadratic_spectrum hn hf
  · rintro (rfl | rfl | rfl | ⟨h, hh1, hhn, rfl | rfl⟩)
    · refine ⟨dicksonNormalForm n 0 false 0, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      simpa using dicksonNormalForm_weight (n := n) (h := 0) (ε := false) (c := 0)
        ⟨by simp, by simp⟩ hn
    · refine ⟨dicksonNormalForm n 0 true 0, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      simpa using dicksonNormalForm_weight (n := n) (h := 0) (ε := true) (c := 0)
        ⟨by
          simp
          omega, fun _ => rfl⟩ hn
    · refine ⟨dicksonNormalForm n 0 false 1, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      have h2n : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
        have : 2 ^ n = 2 * 2 ^ (n - 1) := (mul_pow_sub_one (by omega) 2).symm
        omega
      simpa [h2n] using dicksonNormalForm_weight (n := n) (h := 0) (ε := false) (c := 1)
        ⟨by simp, by simp⟩ hn
    · refine ⟨dicksonNormalForm n h false 0, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      simpa using dicksonNormalForm_weight (n := n) (h := h) (ε := false) (c := 0)
        ⟨by
          simp
          omega, by simp⟩ hn
    · refine ⟨dicksonNormalForm n h false 1, boolAlgDeg_dicksonNormalForm_le _ _ _ _, ?_⟩
      simpa using dicksonNormalForm_weight (n := n) (h := h) (ε := false) (c := 1)
        ⟨by
          simp
          omega, by simp⟩ hn

/-- Exact count of quadratic bent functions on `2 * k` bits (`1 ≤ k`). -/
theorem card_quadratic_bent {k : ℕ} (hk : 1 ≤ k) :
    (univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ IsBent f).card =
      2 ^ (k ^ 2 + k + 1) * ∏ j ∈ range k, (2 ^ (2 * j + 1) - 1) := by
  have h2k : 1 ≤ 2 * k := by omega
  set Wlo := univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
    boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (2 * k - 1) - 2 ^ (2 * k - 1 - k)
  set Whi := univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
    boolAlgDeg f ≤ 2 ∧ boolHammingWeight f = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1 - k)
  -- Step 1: Identify quadratic bent functions as the disjoint union of the two `h = k` classes.
  have hpart : (univ.filter fun f : (Fin (2 * k) → ZMod 2) → ZMod 2 =>
      boolAlgDeg f ≤ 2 ∧ IsBent f) = Wlo ∪ Whi := by
    ext f
    simp only [Wlo, Whi, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hf, hbent⟩
      obtain ⟨⟨h, ε, c⟩, ⟨hv, heq⟩, _⟩ := existsUnique_dicksonNormalForm f hf
      obtain ⟨hrank, _, hwf_fn⟩ := dickson_invariants_and_weight hf hv heq
      obtain ⟨_, _, _, hbent_iff⟩ := quadratic_boolWalshSum_spectrum hf hrank
      have hbot : polarRadical f hf = ⊥ := hbent_iff.mp hbent
      rw [hbot, finrank_bot, add_zero] at hrank
      have hhk : h = k := by omega
      subst hhk
      have hε : ε = false := by
        cases hε' : ε
        · rfl
        · exfalso
          have hle := hv.rank_le
          rw [hε'] at hle
          simp at hle
      have hwf := hwf_fn h2k
      rw [hε] at hwf
      simp only [Bool.false_eq_true, ↓reduceIte] at hwf
      rcases ZMod.eq_zero_or_one c with rfl | rfl
      · left
        exact ⟨hf, by simpa using hwf⟩
      · right
        exact ⟨hf, by simpa using hwf⟩
    · intro hmem
      have hpair : boolAlgDeg f ≤ 2 ∧
          (boolHammingWeight f = 2 ^ (2 * k - 1) - 2 ^ (2 * k - 1 - k) ∨
            boolHammingWeight f = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1 - k)) := by
        rcases hmem with ⟨hf, hwt⟩ | ⟨hf, hwt⟩
        · exact ⟨hf, Or.inl hwt⟩
        · exact ⟨hf, Or.inr hwt⟩
      obtain ⟨hf, hwt_or⟩ := hpair
      refine ⟨hf, ?_⟩
      classical
      have hrad := halfRank_of_weight_eq hk (le_refl (2 * k)) hf hwt_or
      have hfr0 : Module.finrank (ZMod 2) (polarRadical f hf) = 0 :=
        finrank_eq_of_card_submodule (polarRadical f hf) (by simpa [polarRadical] using hrad)
      have hrank : 2 * k + Module.finrank (ZMod 2) (polarRadical f hf) = 2 * k := by omega
      obtain ⟨_, _, _, hbent_iff⟩ := quadratic_boolWalshSum_spectrum hf hrank
      exact hbent_iff.mpr (Submodule.finrank_eq_zero.mp hfr0)
  have hdisj : Disjoint Wlo Whi := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    have e1 := (mem_filter.mp h1).2.2
    have e2 := (mem_filter.mp h2).2.2
    have hpos : 0 < 2 ^ (2 * k - 1 - k) := Nat.pow_pos (by omega)
    have hle : 2 ^ (2 * k - 1 - k) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- Step 2: Sum both `h = k` classes and cancel even-exponent factors against `4 ^ (j + 1) - 1`.
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    (card_rm2_weight_sloaneBerlekamp hk (le_refl (2 * k))).1,
    (card_rm2_weight_sloaneBerlekamp hk (le_refl (2 * k))).2]
  unfold sloaneBerlekampCount
  have hnum_split : (∏ i ∈ range (2 * k), (2 ^ (2 * k - i) - 1)) =
      (∏ j ∈ range k, (4 ^ (j + 1) - 1)) * (∏ j ∈ range k, (2 ^ (2 * j + 1) - 1)) := by
    have hrev : (∏ i ∈ range (2 * k), (2 ^ (2 * k - i) - 1)) =
        ∏ i ∈ range (2 * k), (2 ^ (i + 1) - 1) := by
      rw [← Finset.prod_range_reflect (fun i => 2 ^ (i + 1) - 1) (2 * k)]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hilt := mem_range.mp hi
      congr 2
      omega
    rw [hrev]
    clear hrev hk h2k Wlo Whi hpart hdisj
    induction k with
    | zero => simp
    | succ m ih =>
      have hm2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hm2, Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ,
        Finset.prod_range_succ]
      have h4 : 4 ^ (m + 1) = 2 ^ (2 * m + 1 + 1) := by
        calc 4 ^ (m + 1) = (2 ^ 2) ^ (m + 1) := rfl
          _ = 2 ^ (2 * (m + 1)) := (pow_mul 2 2 (m + 1)).symm
          _ = 2 ^ (2 * m + 1 + 1) := congrArg (2 ^ ·) (by omega)
      rw [h4]
      ring
  rw [hnum_split, Nat.mul_div_cancel_left _ (prod_four_pow_sub_one_pos k)]
  have hexp : k ^ 2 + k + 1 = k * (k + 1) + 1 := by ring
  rw [hexp, pow_succ]
  ring

end

end Cslib.BooleanAnalysis.DicksonBent
