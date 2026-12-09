/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.ProductResilient.Interior
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-cube classification of product `(k - 2)`-resilient Boolean functions

Characterizes all `k`-variable Boolean functions (`k ≥ 3`) that are product `(k - 2)`-resilient at
some point `p ∈ [0, 1]^k` of the closed unit cube (including boundary faces `p_i ∈ {0, 1}`).

## Main results

* `Cslib.BitString.not_isProductResilient_of_two_le_boundary`: rules out two or more boundary
  coordinates `p_i ∈ {0, 1}`.
* `Cslib.BitString.isProductResilient_closed_iff`: `f` is product `(k - 2)`-resilient at some
  `p ∈ [0, 1]^k` if and only if some `1`-variable restriction `f|_{x_i = β}` equals
  `parityOn (univ.erase i)` or its negation.
-/

public section

namespace Cslib.BitString

open Finset Cslib.Probability.PMF
open scoped BigOperators unitInterval

private lemma hasRestriction_npn {k : ℕ} {f g : BooleanFunction k} (hnpn : NpnEquiv f g)
    (hg : ∃ (i : Fin k) (β b : Bool), ∀ y : BitString k,
      y i = β → g y = (b ^^ parityOn (univ.erase i) y)) :
    ∃ (i : Fin k) (β b : Bool), ∀ x : BitString k,
      x i = β → f x = (b ^^ parityOn (univ.erase i) x) := by
  obtain ⟨π, a, b₀, hfg⟩ := hnpn
  obtain ⟨i₀, β₀, bg, hgy⟩ := hg
  refine ⟨π i₀, a i₀ ^^ β₀, b₀ ^^ bg ^^ parityOn (univ.erase i₀) a, fun x hx => ?_⟩
  let xπ : BitString k := fun j => x (π j)
  let y : BitString k := fun j => a j ^^ xπ j
  have hyi : y i₀ = β₀ := by
    dsimp only [y, xπ]
    rw [hx]
    cases a i₀ <;> cases β₀ <;> rfl
  have hL : (univ.erase i₀).map π.toEmbedding = univ.erase (π i₀) := by
    ext r
    simp only [mem_map, Equiv.coe_toEmbedding, mem_erase, mem_univ, and_true, ne_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩ heq
      exact hj (π.injective heq)
    · intro hr
      refine ⟨π.symm r, fun heq => hr ?_, π.apply_symm_apply r⟩
      rw [← heq, π.apply_symm_apply]
  have hy_add : y = a + xπ := funext fun j => (Bool.add_eq_xor (a j) (xπ j)).symm
  have hpar : parityOn (univ.erase i₀) y =
      (parityOn (univ.erase i₀) a ^^ parityOn (univ.erase (π i₀)) x) := by
    rw [hy_add, parityOn_add]
    congr 1
    simp only [parityOn_eq_sum]
    rw [← hL, sum_map]
    rfl
  rw [hfg x, show (fun j => a j ^^ x (π j)) = y from rfl, hgy y hyi, hpar]
  cases b₀ <;> cases bg <;> cases parityOn (univ.erase i₀) a <;>
    cases parityOn (univ.erase (π i₀)) x <;> rfl

private lemma canonical_hasRestriction {k : ℕ} (hk : 3 ≤ k) {f : BooleanFunction k}
    (hf : NpnEquiv f (parity k) ∨ NpnEquiv f (paddedParity k) ∨ NpnEquiv f (goldreichPred2 k)) :
    ∃ (i : Fin k) (β b : Bool), ∀ x : BitString k,
      x i = β → f x = (b ^^ parityOn (univ.erase i) x) := by
  rcases hf with h | h | h
  · refine hasRestriction_npn h ⟨⟨0, by omega⟩, false, false, fun x hx => ?_⟩
    rw [Bool.false_xor, parity, parityOn_eq_xor_erase (mem_univ (⟨0, by omega⟩ : Fin k)), hx,
      Bool.false_xor]
  · refine hasRestriction_npn h ⟨⟨k - 1, by omega⟩, false, false, fun x _ => ?_⟩
    rw [Bool.false_xor]
    dsimp only [paddedParity]
    congr 1
    ext j
    have hj := j.isLt
    simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, and_true]
    change j.val + 1 < k ↔ j.val ≠ k - 1
    omega
  · refine hasRestriction_npn h ⟨⟨k - 1, by omega⟩, true, false, fun x hx => ?_⟩
    rw [Bool.false_xor]
    dsimp only [goldreichPred2]
    let i₁ : Fin k := ⟨k - 2, by omega⟩
    let i₂ : Fin k := ⟨k - 1, by omega⟩
    have hi1_val : i₁.val = k - 2 := rfl
    have hi2_val : i₂.val = k - 1 := rfl
    have hdec : decide (∀ j : Fin k, k ≤ j.val + 2 → x j = true) = x i₁ := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · intro hall; exact hall i₁ (by rw [hi1_val]; omega)
      · intro hx1 j hj
        have hlt := j.isLt
        have hj12 : j = i₁ ∨ j = i₂ := by
          simp only [Fin.ext_iff, hi1_val, hi2_val]
          omega
        rcases hj12 with rfl | rfl
        · exact hx1
        · exact hx
    let L : Finset (Fin k) := univ.filter fun j : Fin k => j.val + 2 < k
    have hi1L : i₁ ∉ L := by simp only [L, mem_filter, hi1_val]; omega
    have hLins : insert i₁ L = univ.filter (fun j => j.val + 1 < k) := by
      ext j
      have hlt := j.isLt
      simp only [mem_insert, L, mem_filter, mem_univ, true_and, Fin.ext_iff, hi1_val]
      omega
    have hL' : univ.filter (fun j : Fin k => j.val + 1 < k) = univ.erase i₂ := by
      ext j
      have hlt := j.isLt
      simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, hi2_val, and_true]
      omega
    rw [hdec, Bool.xor_comm, ← parityOn_insert hi1L, hLins, hL']

/-- Product `(k - 2)`-resilience is impossible when two or more coordinates satisfy
`p_i ∈ {0, 1}`. -/
theorem not_isProductResilient_of_two_le_boundary {k : ℕ} {f : BooleanFunction k}
    {p : Fin k → I} (hres : IsProductResilient p (k - 2) f)
    (hB : 2 ≤ (univ.filter fun i : Fin k => (p i : ℝ) = 0 ∨ (p i : ℝ) = 1).card) : False := by
  let B : Finset (Fin k) := univ.filter fun i : Fin k => (p i : ℝ) = 0 ∨ (p i : ℝ) = 1
  let R : Finset (Fin k) := univ \ B
  have hB2 : 2 ≤ B.card := hB
  have hR_le : R.card ≤ k - 2 := by
    dsimp only [R]
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
    omega
  let x₀ : BitString k := fun i => decide ((p i : ℝ) = 1)
  have hind (x : BitString k) :
      ∑ T ∈ R.powerset, chi ℝ T x₀ * chi ℝ T x =
        if ∀ i ∈ R, x i = x₀ i then (2 : ℝ) ^ R.card else 0 := by
    have hprod :
        ∑ T ∈ R.powerset, chi ℝ T x₀ * chi ℝ T x =
          ∏ i ∈ R, (1 + signVal (x₀ i) * signVal (x i)) := by
      rw [prod_one_add]
      refine sum_congr rfl fun T _ => ?_
      simp only [chi_eq_prod_signVal, ← prod_mul_distrib]
    have hterm (i : Fin k) :
        1 + signVal (x₀ i) * signVal (x i) = if x i = x₀ i then (2 : ℝ) else 0 := by
      cases hx0 : x₀ i <;> cases hx : x i <;> norm_num
    rw [hprod]
    simp_rw [hterm]
    split_ifs with h
    · rw [prod_congr rfl (fun i hi => ite_eq_left (h i hi)), prod_const]
    · push Not at h
      obtain ⟨i, hiR, hne⟩ := h
      exact prod_eq_zero hiR (ite_eq_right hne)
  have hsum0 :
      ∑ T ∈ R.powerset,
        chi ℝ T x₀ * prodBernoulliAvg (fun i => (p i : ℝ)) (fun x => signVal (f x) * chi ℝ T x) =
        0 :=
    sum_eq_zero fun T hT => by
      have hTle : T.card ≤ k - 2 := (card_le_card (mem_powerset.mp hT)).trans hR_le
      rw [(isProductResilient_iff_prodBernoulliAvg p (k - 2) f).mp hres T hTle, mul_zero]
  have hrewrite :
      ∑ T ∈ R.powerset,
        chi ℝ T x₀ * prodBernoulliAvg (fun i => (p i : ℝ)) (fun x => signVal (f x) * chi ℝ T x) =
        ∑ x : BitString k,
          prodBernoulliWeight (fun i => (p i : ℝ)) x *
            (signVal (f x) * (if ∀ i ∈ R, x i = x₀ i then (2 : ℝ) ^ R.card else 0)) := by
    calc ∑ T ∈ R.powerset,
          chi ℝ T x₀ * prodBernoulliAvg (fun i => (p i : ℝ)) (fun x => signVal (f x) * chi ℝ T x)
        = ∑ T ∈ R.powerset, ∑ x : BitString k,
            prodBernoulliWeight (fun i => (p i : ℝ)) x *
              (signVal (f x) * (chi ℝ T x₀ * chi ℝ T x)) :=
          sum_congr rfl fun T _ => by
            dsimp only [prodBernoulliAvg]
            rw [mul_sum]
            refine sum_congr rfl fun x _ => by ring
      _ = ∑ x : BitString k, ∑ T ∈ R.powerset,
            prodBernoulliWeight (fun i => (p i : ℝ)) x *
              (signVal (f x) * (chi ℝ T x₀ * chi ℝ T x)) := sum_comm
      _ = ∑ x : BitString k,
            prodBernoulliWeight (fun i => (p i : ℝ)) x *
              (signVal (f x) * (if ∀ i ∈ R, x i = x₀ i then (2 : ℝ) ^ R.card else 0)) :=
          sum_congr rfl fun x _ => by
            rw [← mul_sum, ← mul_sum, hind x]
  rw [hrewrite] at hsum0
  have hsingle :
      (∑ x : BitString k,
        prodBernoulliWeight (fun i => (p i : ℝ)) x *
          (signVal (f x) * (if ∀ i ∈ R, x i = x₀ i then (2 : ℝ) ^ R.card else 0))) =
        prodBernoulliWeight (fun i => (p i : ℝ)) x₀ *
          (signVal (f x₀) * (if ∀ i ∈ R, x₀ i = x₀ i then (2 : ℝ) ^ R.card else 0)) := by
    refine sum_eq_single x₀ (fun x _ hx => ?_) (fun h => absurd (mem_univ x₀) h)
    have hdiff : ∃ i, x i ≠ x₀ i := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨i, hi⟩ := hdiff
    by_cases hiR : i ∈ R
    · have hnot : ¬ (∀ j ∈ R, x j = x₀ j) := fun hall => hi (hall i hiR)
      simp only [hnot, ↓reduceIte, mul_zero]
    · have hiB : i ∈ B := by
        by_contra hnot
        exact hiR (mem_sdiff.mpr ⟨mem_univ i, hnot⟩)
      have hbi := (mem_filter.mp hiB).2
      have hw0 : prodBernoulliWeight (fun j => (p j : ℝ)) x = 0 := by
        refine prod_eq_zero (mem_univ i) ?_
        rcases hbi with h0 | h1
        · have hx0i : x₀ i = false := by dsimp only [x₀]; rw [h0]; norm_num
          have hxi : x i = true := by cases hxx : x i <;> simp_all
          simp [hxi, h0]
        · have hx0i : x₀ i = true := by dsimp only [x₀]; rw [h1]; norm_num
          have hxi : x i = false := by cases hxx : x i <;> simp_all
          simp [hxi, h1]
      rw [hw0, zero_mul]
  rw [hsingle, ite_eq_left (fun _ _ => rfl)] at hsum0
  have hwpos : 0 < prodBernoulliWeight (fun i => (p i : ℝ)) x₀ := by
    refine prod_pos fun i _ => ?_
    by_cases hiB : i ∈ B
    · rcases (mem_filter.mp hiB).2 with h0 | h1
      · have hx0i : x₀ i = false := by dsimp only [x₀]; rw [h0]; norm_num
        dsimp only
        rw [hx0i]
        simp only [Bool.false_eq_true, ↓reduceIte, h0]
        norm_num
      · have hx0i : x₀ i = true := by dsimp only [x₀]; rw [h1]; norm_num
        dsimp only
        rw [hx0i]
        simp only [↓reduceIte, h1]
        norm_num
    · have hne0 : (p i : ℝ) ≠ 0 := fun h => hiB (mem_filter.mpr ⟨mem_univ i, Or.inl h⟩)
      have hne1 : (p i : ℝ) ≠ 1 := fun h => hiB (mem_filter.mpr ⟨mem_univ i, Or.inr h⟩)
      have hp0 : 0 < (p i : ℝ) := lt_of_le_of_ne (p i).property.1 hne0.symm
      have hp1 : (p i : ℝ) < 1 := lt_of_le_of_ne (p i).property.2 hne1
      split_ifs <;> linarith
  have hsign : signVal (f x₀) ≠ 0 := by cases f x₀ <;> norm_num
  have hpow : (0 : ℝ) < (2 : ℝ) ^ R.card := by positivity
  rcases mul_eq_zero.mp hsum0 with h1 | h2
  · exact hwpos.ne' h1
  · exact mul_ne_zero hsign hpow.ne' h2

private lemma mem_Ioo_of_not_zero_or_one (u : I) (hnot : ¬ ((u : ℝ) = 0 ∨ (u : ℝ) = 1)) :
    (u : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  push Not at hnot
  exact ⟨lt_of_le_of_ne u.property.1 hnot.1.symm, lt_of_le_of_ne u.property.2 hnot.2⟩

private lemma restriction_of_one_boundary {k : ℕ} {f : BooleanFunction k}
    {p : Fin k → I} (hres : IsProductResilient p (k - 2) f) {i₀ : Fin k}
    (hB : univ.filter (fun i : Fin k => (p i : ℝ) = 0 ∨ (p i : ℝ) = 1) = {i₀}) :
    ∃ (β b : Bool), ∀ x : BitString k, x i₀ = β → f x = (b ^^ parityOn (univ.erase i₀) x) := by
  let β : Bool := decide ((p i₀ : ℝ) = 1)
  have hpi₀ : (p i₀ : ℝ) = 0 ∨ (p i₀ : ℝ) = 1 := by
    have hm : i₀ ∈ univ.filter (fun i : Fin k => (p i : ℝ) = 0 ∨ (p i : ℝ) = 1) := by
      rw [hB]; exact mem_singleton_self i₀
    exact (mem_filter.mp hm).2
  let ι := {j : Fin k // j ≠ i₀}
  let lift : (ι → Bool) → BitString k := fun y j => if hj : j = i₀ then β else y ⟨j, hj⟩
  have hlift_i0 (y : ι → Bool) : lift y i₀ = β := by simp [lift]
  have hlift_eq (x : BitString k) (hx : x i₀ = β) : lift (fun j : ι => x j.val) = x := by
    funext j
    dsimp only [lift]
    split_ifs with hj
    · exact hj ▸ hx.symm
    · rfl
  have hp_Ioo (j : ι) : (p j.val : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine mem_Ioo_of_not_zero_or_one (p j.val) fun h => ?_
    have hjB : j.val ∈ univ.filter (fun i : Fin k => (p i : ℝ) = 0 ∨ (p i : ℝ) = 1) :=
      mem_filter.mpr ⟨mem_univ _, h⟩
    rw [hB] at hjB
    simp [j.property] at hjB
  have havg_eq (T : Finset ι) :
      prodBernoulliAvg (fun j : ι => (p j.val : ℝ)) (fun y => signVal (f (lift y)) * chi ℝ T y) =
        prodBernoulliAvg (fun j : Fin k => (p j : ℝ))
          (fun x => signVal (f x) * chi ℝ (T.map (Function.Embedding.subtype _)) x) := by
    dsimp only [prodBernoulliAvg]
    rw [← sum_filter_add_sum_filter_not (univ : Finset (BitString k)) (fun x => x i₀ = β)]
    have hother :
        ∑ x ∈ univ.filter (fun x : BitString k => ¬ x i₀ = β),
          prodBernoulliWeight (fun j : Fin k => (p j : ℝ)) x *
            (signVal (f x) * chi ℝ (T.map (Function.Embedding.subtype _)) x) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have hne : x i₀ ≠ β := (mem_filter.mp hx).2
      have hw0 : prodBernoulliWeight (fun j : Fin k => (p j : ℝ)) x = 0 := by
        refine prod_eq_zero (mem_univ i₀) ?_
        rcases hpi₀ with h0 | h1
        · have hβ : β = false := by simp [β, h0]
          have hxi : x i₀ = true := by cases hxx : x i₀ <;> simp_all
          simp [hxi, h0]
        · have hβ : β = true := by simp [β, h1]
          have hxi : x i₀ = false := by cases hxx : x i₀ <;> simp_all
          simp [hxi, h1]
      rw [hw0, zero_mul]
    rw [hother, add_zero]
    refine sum_bij (fun y _ => lift y) ?_ ?_ ?_ ?_
    · intro y _
      exact mem_filter.mpr ⟨mem_univ _, hlift_i0 y⟩
    · intro y₁ _ y₂ _ heq
      funext j
      have hj := congrFun heq j.val
      dsimp only [lift] at hj
      simpa only [j.property, ↓reduceDIte] using hj
    · intro x hx
      refine ⟨fun j : ι => x j.val, mem_univ _, hlift_eq x (mem_filter.mp hx).2⟩
    · intro y _
      have hw :
          prodBernoulliWeight (fun j : ι => (p j.val : ℝ)) y =
            prodBernoulliWeight (fun j : Fin k => (p j : ℝ)) (lift y) := by
        dsimp only [prodBernoulliWeight]
        rw [← mul_prod_erase (univ : Finset (Fin k)) _ (mem_univ i₀)]
        have hi0_fac : (if lift y i₀ then (p i₀ : ℝ) else 1 - (p i₀ : ℝ)) = 1 := by
          rw [hlift_i0]
          rcases hpi₀ with h0 | h1
          · simp [β, h0]
          · simp [β, h1]
        rw [hi0_fac, one_mul]
        refine prod_bij (fun (j : ι) _ => j.val) ?_ ?_ ?_ ?_
        · intro j _; exact mem_erase.mpr ⟨j.property, mem_univ _⟩
        · intro j₁ _ j₂ _ h; exact Subtype.ext h
        · intro j hj; exact ⟨⟨j, (mem_erase.mp hj).1⟩, mem_univ _, rfl⟩
        · intro j _
          dsimp only [lift]
          simp only [j.property, ↓reduceDIte]
          rfl
      have hchi : chi ℝ T y = chi ℝ (T.map (Function.Embedding.subtype _)) (lift y) := by
        simp only [chi_eq_prod_signVal, prod_map, Function.Embedding.coe_subtype]
        refine prod_congr rfl fun j _ => ?_
        dsimp only [lift]
        simp only [j.property, ↓reduceDIte]
        rfl
      rw [hw, hchi]
  have horth : ∀ T : Finset ι, T.card + 1 ≤ Fintype.card ι →
      prodBernoulliAvg (fun j : ι => (p j.val : ℝ))
        (fun y => signVal (f (lift y)) * chi ℝ T y) = 0 := by
    intro T hT
    have hcard_ι : Fintype.card ι = k - 1 := by
      have heq : Fintype.card ι = (univ.erase i₀).card :=
        Fintype.card_of_subtype (univ.erase i₀) fun j => by simp
      rw [heq, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
    have hTle : (T.map (Function.Embedding.subtype _)).card ≤ k - 2 := by
      rw [card_map]
      omega
    rw [havg_eq T]
    exact (isProductResilient_iff_prodBernoulliAvg p (k - 2) f).mp hres _ hTle
  obtain ⟨b, hb⟩ := eq_top_of_orthog hp_Ioo horth
  let μ : ι → ℝ := fun j => 1 - 2 * (p j.val : ℝ)
  have hμ_zero : ∀ j₀ : ι, μ j₀ = 0 := fun j₀ => by
    let y₀ : ι → Bool := fun _ => false
    let y₁ : ι → Bool := Function.update y₀ j₀ true
    have h0 := congrArg abs (hb y₀)
    have h1 := congrArg abs (hb y₁)
    have hs0 : |signVal (f (lift y₀))| = 1 := by cases f (lift y₀) <;> norm_num
    have hs1 : |signVal (f (lift y₁))| = 1 := by cases f (lift y₁) <;> norm_num
    rw [hs0, abs_mul, abs_prod] at h0
    rw [hs1, abs_mul, abs_prod] at h1
    rw [← mul_prod_erase univ _ (mem_univ j₀)] at h0 h1
    have hrest :
        (∏ j ∈ univ.erase j₀, |signVal (y₀ j) - μ j|) =
          ∏ j ∈ univ.erase j₀, |signVal (y₁ j) - μ j| :=
      prod_congr rfl fun j hj => by
        have hne : j ≠ j₀ := (mem_erase.mp hj).1
        simp [y₁, Function.update_of_ne hne]
    rw [← hrest] at h1
    have hf0 : |signVal (y₀ j₀) - μ j₀| = 1 - μ j₀ := by
      have hle : μ j₀ ≤ 1 := by linarith [(hp_Ioo j₀).1]
      simp [y₀, abs_of_nonneg (by linarith : 0 ≤ 1 - μ j₀)]
    have hf1 : |signVal (y₁ j₀) - μ j₀| = 1 + μ j₀ := by
      have hge : -1 ≤ μ j₀ := by linarith [(hp_Ioo j₀).2]
      have heq : y₁ j₀ = true := Function.update_self j₀ true y₀
      rw [heq, signVal_true, show (-1 - μ j₀) = -(1 + μ j₀) by ring, abs_neg,
        abs_of_nonneg (by linarith : 0 ≤ 1 + μ j₀)]
    rw [hf0] at h0
    rw [hf1] at h1
    have hPne : |b| * ∏ j ∈ univ.erase j₀, |signVal (y₀ j) - μ j| ≠ 0 := by
      intro hz
      rw [mul_left_comm, hz, mul_zero] at h0
      norm_num at h0
    have heq_fac : (1 - μ j₀) = 1 + μ j₀ := by
      have hmul :
          (|b| * ∏ j ∈ univ.erase j₀, |signVal (y₀ j) - μ j|) * (1 - μ j₀) =
            (|b| * ∏ j ∈ univ.erase j₀, |signVal (y₀ j) - μ j|) * (1 + μ j₀) := by
        linarith
      exact mul_left_cancel₀ hPne hmul
    linarith
  have hb_sign : ∀ y : ι → Bool, signVal (f (lift y)) = b * ∏ j : ι, signVal (y j) := fun y => by
    rw [hb y]
    congr 1
    refine prod_congr rfl fun j _ => by
      change signVal (y j) - μ j = signVal (y j)
      rw [hμ_zero j, sub_zero]
  let c₀ : Bool := f (lift (fun _ => false))
  have hbc : b = signVal c₀ := by
    have h0 := hb_sign (fun _ => false)
    simp only [signVal_false, prod_const_one, mul_one] at h0
    exact h0.symm
  refine ⟨β, c₀, fun x hx => ?_⟩
  let y : ι → Bool := fun j => x j.val
  have hsign : signVal (f x) = signVal (c₀ ^^ parityOn (univ.erase i₀) x) := by
    conv_lhs => rw [← hlift_eq x hx]
    rw [hb_sign y, hbc, signVal_xor]
    congr 1
    rw [parityOn_eq_sum]
    have hsum_eq : ∑ j ∈ univ.erase i₀, x j = ∑ j : ι, y j :=
      (sum_bij (fun (j : ι) _ => j.val)
        (fun j _ => mem_erase.mpr ⟨j.property, mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, (mem_erase.mp hj).1⟩, mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsum_eq]
    have hprod_sign (s : Finset ι) (z : ι → Bool) :
        ∏ j ∈ s, signVal (z j) = signVal (∑ j ∈ s, z j) := by
      induction s using Finset.induction_on with
      | empty => simp only [prod_empty, sum_empty]; rfl
      | insert a s ha ih =>
        rw [prod_insert ha, sum_insert ha, ih, Bool.add_eq_xor, signVal_xor]
    exact hprod_sign univ y
  cases hfx : f x <;> cases hpx : (c₀ ^^ parityOn (univ.erase i₀) x)
  · rfl
  · rw [hfx, hpx] at hsign; norm_num at hsign
  · rw [hfx, hpx] at hsign; norm_num at hsign
  · rfl

/-- **Closed-cube `[0, 1]^k` classification** (`k ≥ 3`): `f : BooleanFunction k` is product
`(k - 2)`-resilient at some `p ∈ [0, 1]^k` (including boundary faces) if and only if some
one-variable restriction `f|_{x_i = β}` equals `parityOn (univ.erase i)` or its negation. -/
theorem isProductResilient_closed_iff {k : ℕ} (hk : 3 ≤ k) (f : BooleanFunction k) :
    (∃ p : Fin k → I, IsProductResilient p (k - 2) f) ↔
      ∃ (i : Fin k) (β b : Bool), ∀ x : BitString k,
        x i = β → f x = (b ^^ parityOn (univ.erase i) x) := by
  constructor
  · rintro ⟨p, hres⟩
    let B : Finset (Fin k) := univ.filter fun i : Fin k => (p i : ℝ) = 0 ∨ (p i : ℝ) = 1
    by_cases hB2 : 2 ≤ B.card
    · exact False.elim (not_isProductResilient_of_two_le_boundary hres hB2)
    · by_cases hB0 : B.card = 0
      · have hpIoo : ∀ i, (p i : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := fun i =>
          mem_Ioo_of_not_zero_or_one (p i) fun h => by
            have : i ∈ B := mem_filter.mpr ⟨mem_univ i, h⟩
            have : 0 < B.card := card_pos.mpr ⟨i, this⟩
            omega
        have hnpn := (isProductResilient_interior_iff_npn hk f).mp ⟨p, hpIoo, hres⟩
        exact canonical_hasRestriction hk hnpn
      · have hB1 : B.card = 1 := by omega
        obtain ⟨i₀, hBeq⟩ := card_eq_one.mp hB1
        obtain ⟨β, b, hres1⟩ := restriction_of_one_boundary hres hBeq
        exact ⟨i₀, β, b, hres1⟩
  · rintro ⟨i, β, b, hrest⟩
    let p : Fin k → I := fun j =>
      if j = i then (if β then 1 else 0) else ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨p, (isProductResilient_iff_prodBernoulliAvg p (k - 2) f).mpr fun T hT => ?_⟩
    have hnot : ¬ univ.erase i ⊆ T := fun hsub => by
      have hcard := (card_le_card hsub).trans hT
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨j, hj_mem, hjT⟩ := not_subset.mp hnot
    have hji : j ≠ i := (mem_erase.mp hj_mem).1
    have hpj : (p j : ℝ) = 1 / 2 := by simp [p, hji]
    rw [prodBernoulliAvg_eq_update _ j, hpj]
    have hsum0 :
        prodBernoulliAvg (fun r => (p r : ℝ))
            (fun x => signVal (f (Function.update x j false)) *
              chi ℝ T (Function.update x j false)) +
          prodBernoulliAvg (fun r => (p r : ℝ))
            (fun x => signVal (f (Function.update x j true)) *
              chi ℝ T (Function.update x j true)) =
          0 := by
      rw [← prodBernoulliAvg_add]
      dsimp only [prodBernoulliAvg]
      refine sum_eq_zero fun x _ => ?_
      by_cases hx : x i = β
      · have hxf : (Function.update x j false) i = β := by
          rw [Function.update_of_ne hji.symm, hx]
        have hxt : (Function.update x j true) i = β := by
          rw [Function.update_of_ne hji.symm, hx]
        rw [hrest _ hxf, hrest _ hxt]
        have hpar :
            parityOn (univ.erase i) (Function.update x j true) =
              !parityOn (univ.erase i) (Function.update x j false) := by
          have hxnot :
              Function.update x j true =
                Function.update (Function.update x j false) j (!Function.update x j false j) := by
            simp
          rw [hxnot]
          exact parityOn_update_not hj_mem (Function.update x j false)
        have hchi_f : chi ℝ T (Function.update x j false) = chi ℝ T x :=
          chi_update_of_notMem hjT x false
        have hchi_t : chi ℝ T (Function.update x j true) = chi ℝ T x :=
          chi_update_of_notMem hjT x true
        rw [hpar, hchi_f, hchi_t, signVal_xor, signVal_xor, signVal_not]
        ring
      · have hw0 : prodBernoulliWeight (fun r => (p r : ℝ)) x = 0 := by
          refine prod_eq_zero (mem_univ i) ?_
          have hpi : p i = if β then 1 else 0 := by simp [p]
          cases hβ : β <;> cases hxi : x i <;> simp_all
        rw [hw0, zero_mul]
    linarith

end Cslib.BitString
