/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init

import CslibFrontier.Foundations.Combinatorics.Hypergeometric.ChvatalTail
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chvátal–Hoeffding Concentration for Sampling Without Replacement

Exponential moment-generating function dominance and tail bounds for the hypergeometric
distribution (uniform `K`-element subsets of a finite domain), together with a union bound
guaranteeing simultaneous uncorruptedness across families of large subsets.

## Main results

  Bernoulli MGF bound `1 - p + p * exp t ≤ exp (p * t + t ^ 2 / 8)` for `p ∈ [0, 1]`, `t ≥ 0`.
* `Cslib.Hypergeometric.hypergeometric_mgf_le_binomial`: MGF dominance
  of sampling without replacement by independent Bernoulli trials.
* `Cslib.Hypergeometric.hypergeometric_upper_tail_le`: exponential upper
  tail bound for `|A ∩ S|` over uniform `K`-subsets `S`.
* `Cslib.Hypergeometric.single_subset_noise_tail`: single-subset tail
  bound for uncorrupted elements outside a uniform `K`-subset.
* `Cslib.Hypergeometric.uniform_subset_uncorrupted_fraction_union_bound`:
  simultaneous `(1/2 + ε/2)` uncorrupted-fraction guarantee over families of at most `|X|` subsets.
-/

public section

namespace Cslib.Hypergeometric

/-! ### Elementary binomial and falling-factorial helpers -/

private lemma sum_powerset_pow_card {α : Type*} (B : Finset α) (y : ℝ) :
    ∑ T ∈ B.powerset, y ^ T.card = (1 + y) ^ B.card := by
  classical
  induction B using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro T₁ hT₁ T₂ hT₂ heq
        have h1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
        have h2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
        have := congrArg (fun u => Finset.erase u a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
      have hcard : ∀ T ∈ s.powerset, y ^ (insert a T).card = y * y ^ T.card := fun T hT => by
        have hna : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem hna, pow_succ']
      rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum, ih, Finset.card_insert_of_notMem ha,
        pow_succ]
      ring
    · rw [Finset.disjoint_left]
      intro T hT hT'
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT'
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a U))

private lemma card_powersetCard_filter_subset {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (T : Finset X) :
    (((Finset.univ : Finset X).powersetCard K).filter (fun S => T ⊆ S)).card =
      if T.card ≤ K then (Fintype.card X - T.card).choose (K - T.card) else 0 := by
  split_ifs with hTK
  · have hbij : (((Finset.univ : Finset X).powersetCard K).filter (fun S => T ⊆ S)).card =
        ((Finset.univ \ T).powersetCard (K - T.card)).card := by
      refine Finset.card_bij (fun S _ => S \ T) ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hS.2, hS.1.2]
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, heq]
      · intro U hU
        rw [Finset.mem_powersetCard] at hU
        refine ⟨U ∪ T, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard]
          have hdisj : Disjoint U T := by
            rw [Finset.disjoint_left]
            intro x hx
            exact (Finset.mem_sdiff.mp (hU.1 hx)).2
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hU.2]
          omega
        · have hdisj : Disjoint U T := by
            rw [Finset.disjoint_left]
            intro x hx
            exact (Finset.mem_sdiff.mp (hU.1 hx)).2
          exact Finset.union_sdiff_cancel_right hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
      Finset.card_univ]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS hTS
    rw [Finset.mem_powersetCard] at hS
    have := Finset.card_le_card hTS
    omega

private lemma succ_mul_choose_eq_choose_mul_succ (a b : ℕ) :
    (a + 1) * a.choose b = (a + 1).choose (b + 1) * (b + 1) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b => simp [Nat.choose_eq_zero_of_lt]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      have h1 := ih b
      have h2 := ih (b + 1)
      simp only [Nat.choose_succ_succ] at h1 h2 ⊢
      linarith

private lemma choose_sub_mul_descFactorial (N K i : ℕ) (hK : K ≤ N) (hi : i ≤ K) :
    (N - i).choose (K - i) * N.descFactorial i = N.choose K * K.descFactorial i := by
  induction i with
  | zero => simp
  | succ j ih =>
    have hjK : j ≤ K := Nat.le_of_succ_le hi
    have hstep := ih hjK
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hchoose : (N - (j + 1)).choose (K - (j + 1)) * (N - j) =
        (N - j).choose (K - j) * (K - j) := by
      have h1 : N - j = (N - (j + 1)) + 1 := by omega
      have h2 : K - j = (K - (j + 1)) + 1 := by omega
      rw [h1, h2]
      have := succ_mul_choose_eq_choose_mul_succ (N - (j + 1)) (K - (j + 1))
      linarith
    calc (N - (j + 1)).choose (K - (j + 1)) * ((N - j) * N.descFactorial j)
        = ((N - (j + 1)).choose (K - (j + 1)) * (N - j)) * N.descFactorial j := by ring
      _ = ((N - j).choose (K - j) * (K - j)) * N.descFactorial j := by rw [hchoose]
      _ = (K - j) * ((N - j).choose (K - j) * N.descFactorial j) := by ring
      _ = (K - j) * (N.choose K * K.descFactorial j) := by rw [hstep]
      _ = N.choose K * ((K - j) * K.descFactorial j) := by ring

private lemma descFactorial_mul_pow_le {N K : ℕ} (hK : K ≤ N) (i : ℕ) :
    (K.descFactorial i : ℝ) * (N : ℝ) ^ i ≤ (K : ℝ) ^ i * (N.descFactorial i : ℝ) := by
  induction i with
  | zero => simp
  | succ j ih =>
    by_cases hj : j ≤ K
    · have hjN : j ≤ N := hj.trans hK
      have hstep : ((K - j : ℕ) : ℝ) * (N : ℝ) ≤ (K : ℝ) * ((N - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub hj, Nat.cast_sub hjN]
        have hKN : (K : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hK
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
        pow_succ', pow_succ']
      have hnonneg1 : (0 : ℝ) ≤ (K.descFactorial j : ℝ) * (N : ℝ) ^ j := by positivity
      have hnonneg2 : (0 : ℝ) ≤ (K : ℝ) * ((N - j : ℕ) : ℝ) := by positivity
      calc ((K - j : ℕ) : ℝ) * (K.descFactorial j : ℝ) * ((N : ℝ) * (N : ℝ) ^ j)
          = (((K - j : ℕ) : ℝ) * (N : ℝ)) * ((K.descFactorial j : ℝ) * (N : ℝ) ^ j) := by ring
        _ ≤ ((K : ℝ) * ((N - j : ℕ) : ℝ)) * ((K : ℝ) ^ j * (N.descFactorial j : ℝ)) :=
            mul_le_mul hstep ih hnonneg1 hnonneg2
        _ = (K : ℝ) * (K : ℝ) ^ j * (((N - j : ℕ) : ℝ) * (N.descFactorial j : ℝ)) := by ring
    · have hzero : K.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hzero, Nat.cast_zero, zero_mul]
      positivity

/-! ### Chvátal–Hoeffding hypergeometric tail bound -/

/-- **Chvátal's MGF comparison for sampling without replacement**: for any population `X` of size
`N > 0`, sample size `K ≤ N`, fixed subset `A ⊆ X`, and `t ≥ 0`, the sum of `exp (t * |A ∩ S|)`
over all `K`-element subsets `S` is at most `C(N, K) * (1 - K / N + (K / N) * exp t) ^ |A|`. -/
theorem hypergeometric_mgf_le_binomial {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} (hK : K ≤ Fintype.card X) (hN : 0 < Fintype.card X) (A : Finset X)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) ≤
      (((Finset.univ : Finset X).powersetCard K).card : ℝ) *
        (1 - (K : ℝ) / (Fintype.card X : ℝ) +
          ((K : ℝ) / (Fintype.card X : ℝ)) * Real.exp t) ^ A.card := by
  set N := Fintype.card X with hN_def
  set y : ℝ := Real.exp t - 1 with hy_def
  have hy_nonneg : 0 ≤ y := sub_nonneg.mpr (Real.one_le_exp ht)
  have h1y : 1 + y = Real.exp t := by ring
  have hexp_eq : ∀ S : Finset X,
      Real.exp (t * ((A ∩ S).card : ℝ)) = ∑ T ∈ (A ∩ S).powerset, y ^ T.card := fun S => by
    rw [sum_powerset_pow_card, h1y, ← Real.exp_natCast_mul, mul_comm]
  have hswap :
      ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) =
        ∑ T ∈ A.powerset, y ^ T.card *
          ((((Finset.univ : Finset X).powersetCard K).filter fun S => T ⊆ S).card : ℝ) := by
    calc ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ))
        = ∑ S ∈ (Finset.univ : Finset X).powersetCard K, ∑ T ∈ (A ∩ S).powerset, y ^ T.card :=
          Finset.sum_congr rfl fun S _ => hexp_eq S
      _ = ∑ S ∈ (Finset.univ : Finset X).powersetCard K,
            ∑ T ∈ A.powerset, if T ⊆ S then y ^ T.card else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext T
          simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
      _ = ∑ T ∈ A.powerset,
            ∑ S ∈ (Finset.univ : Finset X).powersetCard K, if T ⊆ S then y ^ T.card else 0 :=
          Finset.sum_comm
      _ = ∑ T ∈ A.powerset, y ^ T.card *
            ((((Finset.univ : Finset X).powersetCard K).filter fun S => T ⊆ S).card : ℝ) := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hgroup :
      ∑ T ∈ A.powerset, y ^ T.card *
          ((((Finset.univ : Finset X).powersetCard K).filter fun S => T ⊆ S).card : ℝ) =
        ∑ i ∈ Finset.range (A.card + 1),
          (A.card.choose i : ℝ) * y ^ i *
            (if i ≤ K then ((N - i).choose (K - i) : ℝ) else 0) := by
    have hdecomp :
        A.powerset = (Finset.range (A.card + 1)).biUnion (fun i => A.powersetCard i) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · intro hT
        exact ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card hT), hT, rfl⟩
      · rintro ⟨_, _, hT, _⟩
        exact hT
    rw [hdecomp, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ T ∈ A.powersetCard i, y ^ T.card *
          ((((Finset.univ : Finset X).powersetCard K).filter fun S => T ⊆ S).card : ℝ) =
            y ^ i * (if i ≤ K then ((N - i).choose (K - i) : ℝ) else 0) := fun T hT => by
        rw [Finset.mem_powersetCard] at hT
        rw [card_powersetCard_filter_subset, hT.2, hN_def]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      ring
    · intro i _ j _ hij
      change Disjoint (A.powersetCard i) (A.powersetCard j)
      rw [Finset.disjoint_left]
      intro T hTi hTj
      rw [Finset.mem_powersetCard] at hTi hTj
      exact hij (hTi.2.symm.trans hTj.2)
  have hterm_le : ∀ i ∈ Finset.range (A.card + 1),
      (A.card.choose i : ℝ) * y ^ i *
          (if i ≤ K then ((N - i).choose (K - i) : ℝ) else 0) ≤
        (N.choose K : ℝ) * ((A.card.choose i : ℝ) * (((K : ℝ) / (N : ℝ)) * y) ^ i) := by
    intro i hi
    have hiA : i ≤ A.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hiN : i ≤ N := hiA.trans (Finset.card_le_univ A)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    split_ifs with hiK
    · have hdesc_pos : (0 : ℝ) < (N.descFactorial i : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hiN)
      have hchoose_eq :
          ((N - i).choose (K - i) : ℝ) * (N.descFactorial i : ℝ) =
            (N.choose K : ℝ) * (K.descFactorial i : ℝ) := by
        exact_mod_cast choose_sub_mul_descFactorial N K i hK hiK
      have hratio :
          ((N - i).choose (K - i) : ℝ) ≤ (N.choose K : ℝ) * ((K : ℝ) / (N : ℝ)) ^ i := by
        have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ i := pow_pos hN_pos i
        rw [div_pow, ← mul_div_assoc, le_div_iff₀ hNpow_pos]
        have hmul := descFactorial_mul_pow_le hK i
        have hcalc : ((N - i).choose (K - i) : ℝ) * (N : ℝ) ^ i * (N.descFactorial i : ℝ) ≤
            (N.choose K : ℝ) * (K : ℝ) ^ i * (N.descFactorial i : ℝ) := by
          calc ((N - i).choose (K - i) : ℝ) * (N : ℝ) ^ i * (N.descFactorial i : ℝ)
              = (((N - i).choose (K - i) : ℝ) * (N.descFactorial i : ℝ)) * (N : ℝ) ^ i := by ring
            _ = ((N.choose K : ℝ) * (K.descFactorial i : ℝ)) * (N : ℝ) ^ i := by rw [hchoose_eq]
            _ = (N.choose K : ℝ) * ((K.descFactorial i : ℝ) * (N : ℝ) ^ i) := by ring
            _ ≤ (N.choose K : ℝ) * ((K : ℝ) ^ i * (N.descFactorial i : ℝ)) :=
                mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
            _ = (N.choose K : ℝ) * (K : ℝ) ^ i * (N.descFactorial i : ℝ) := by ring
        exact le_of_mul_le_mul_right hcalc hdesc_pos
      have hc_nonneg : 0 ≤ (A.card.choose i : ℝ) * y ^ i := by positivity
      calc (A.card.choose i : ℝ) * y ^ i * ((N - i).choose (K - i) : ℝ)
          ≤ (A.card.choose i : ℝ) * y ^ i * ((N.choose K : ℝ) * ((K : ℝ) / (N : ℝ)) ^ i) :=
            mul_le_mul_of_nonneg_left hratio hc_nonneg
        _ = (N.choose K : ℝ) * ((A.card.choose i : ℝ) * (((K : ℝ) / (N : ℝ)) * y) ^ i) := by
            rw [mul_pow]; ring
    · simp only [mul_zero]
      positivity
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [← Finset.mul_sum] at hsum_le
  have hbinom :
      ∑ i ∈ Finset.range (A.card + 1),
          (A.card.choose i : ℝ) * (((K : ℝ) / (N : ℝ)) * y) ^ i =
        (1 + ((K : ℝ) / (N : ℝ)) * y) ^ A.card := by
    rw [add_comm 1, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hcardΩ : ((Finset.univ : Finset X).powersetCard K).card = N.choose K := by
    simp [Finset.card_powersetCard, hN_def]
  have hlin : 1 + (K : ℝ) / (N : ℝ) * y =
      1 - (K : ℝ) / (N : ℝ) + (K : ℝ) / (N : ℝ) * Real.exp t := by
    rw [hy_def]; ring
  rw [hswap, hgroup, hcardΩ]
  calc ∑ i ∈ Finset.range (A.card + 1),
          (A.card.choose i : ℝ) * y ^ i * (if i ≤ K then ((N - i).choose (K - i) : ℝ) else 0)
      ≤ (N.choose K : ℝ) * ∑ i ∈ Finset.range (A.card + 1),
          (A.card.choose i : ℝ) * (((K : ℝ) / (N : ℝ)) * y) ^ i := hsum_le
    _ = (N.choose K : ℝ) * (1 - (K : ℝ) / (N : ℝ) + (K : ℝ) / (N : ℝ) * Real.exp t) ^ A.card := by
        rw [hbinom, hlin]

/-- **Chvátal–Hoeffding hypergeometric upper tail inequality**: for `K ≤ N = |X|` with `N > 0`,
any subset `A ⊆ X`, and any deviation `η ≥ 0`, the fraction of `K`-element subsets `S` satisfying
`|A ∩ S| ≥ (K / N + η) * |A|` is at most `exp (-2 * η ^ 2 * |A|)`. -/
theorem hypergeometric_upper_tail_le {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} (hK : K ≤ Fintype.card X) (hN : 0 < Fintype.card X) (A : Finset X)
    {η : ℝ} (hη : 0 ≤ η) :
    ((((Finset.univ : Finset X).powersetCard K).filter fun S =>
        ((K : ℝ) / (Fintype.card X : ℝ) + η) * (A.card : ℝ) ≤ ((A ∩ S).card : ℝ)).card : ℝ) ≤
      (((Finset.univ : Finset X).powersetCard K).card : ℝ) *
        Real.exp (-2 * η ^ 2 * (A.card : ℝ)) := by
  set N := Fintype.card X
  set p : ℝ := (K : ℝ) / (N : ℝ)
  set t : ℝ := 4 * η
  have ht : 0 ≤ t := by positivity
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (Nat.cast_pos.mpr hN)]
    exact Nat.cast_le.mpr hK
  set B := ((Finset.univ : Finset X).powersetCard K).filter fun S =>
    (p + η) * (A.card : ℝ) ≤ ((A ∩ S).card : ℝ)
  have hmarkov :
      (B.card : ℝ) * Real.exp (t * ((p + η) * (A.card : ℝ))) ≤
        ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) := by
    calc (B.card : ℝ) * Real.exp (t * ((p + η) * (A.card : ℝ)))
        = ∑ _S ∈ B, Real.exp (t * ((p + η) * (A.card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ B, Real.exp (t * ((A ∩ S).card : ℝ)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hcond := (Finset.mem_filter.mp hS).2
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcond ht)
      _ ≤ ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            (Real.exp_pos _).le
  have hmgf := hypergeometric_mgf_le_binomial hK hN A ht
  have hhoeff :
      (1 - p + p * Real.exp t) ^ A.card ≤ Real.exp ((p * t + t ^ 2 / 8) * (A.card : ℝ)) := by
    have h1 := bernoulli_mgf_le_exp hp0 hp1 ht
    have hbase : 0 ≤ 1 - p + p * Real.exp t := by
      have : 0 < Real.exp t := Real.exp_pos t
      nlinarith
    calc (1 - p + p * Real.exp t) ^ A.card
        ≤ (Real.exp (p * t + t ^ 2 / 8)) ^ A.card := pow_le_pow_left₀ hbase h1 A.card
      _ = Real.exp ((p * t + t ^ 2 / 8) * (A.card : ℝ)) := by
          rw [← Real.exp_natCast_mul, mul_comm]
  have hcombined :
      (B.card : ℝ) * Real.exp (t * ((p + η) * (A.card : ℝ))) ≤
        (((Finset.univ : Finset X).powersetCard K).card : ℝ) *
          Real.exp ((p * t + t ^ 2 / 8) * (A.card : ℝ)) :=
    hmarkov.trans (hmgf.trans (mul_le_mul_of_nonneg_left hhoeff (Nat.cast_nonneg _)))
  have hpos : 0 < Real.exp (t * ((p + η) * (A.card : ℝ))) := Real.exp_pos _
  rw [← le_div_iff₀ hpos, mul_div_assoc, ← Real.exp_sub] at hcombined
  convert hcombined using 2
  congr 1
  dsimp [t]
  ring

/-- Single-subset concentration under uniform `K`-subset sampling without replacement: for
`K ≤ (1/2 - ε) * N` and `ε > 0`, the fraction of `K`-element subsets `S` leaving at most a
`(1/2 + ε/2)`-fraction of `A` outside `S` is at most `exp (-ε^2 * |A| / 2)`. -/
theorem single_subset_noise_tail {X : Type*} [Fintype X] [DecidableEq X]
    {K : ℕ} (hK : K ≤ Fintype.card X) (hN : 0 < Fintype.card X) (A : Finset X)
    {ε : ℝ} (hε : 0 < ε) (hK_frac : (K : ℝ) / (Fintype.card X : ℝ) ≤ 1 / 2 - ε) :
    ((((Finset.univ : Finset X).powersetCard K).filter fun S =>
        ((A.filter (· ∉ S)).card : ℝ) ≤ (1 / 2 + ε / 2) * (A.card : ℝ)).card : ℝ) ≤
      (((Finset.univ : Finset X).powersetCard K).card : ℝ) *
        Real.exp (-ε ^ 2 * (A.card : ℝ) / 2) := by
  have hsub :
      (((Finset.univ : Finset X).powersetCard K).filter fun S =>
        ((A.filter (· ∉ S)).card : ℝ) ≤ (1 / 2 + ε / 2) * (A.card : ℝ)) ⊆
      (((Finset.univ : Finset X).powersetCard K).filter fun S =>
        ((K : ℝ) / (Fintype.card X : ℝ) + ε / 2) * (A.card : ℝ) ≤ ((A ∩ S).card : ℝ)) := by
    intro S hS
    simp only [Finset.mem_filter] at hS ⊢
    refine ⟨hS.1, ?_⟩
    have hpart : (A.filter (· ∉ S)).card + (A ∩ S).card = A.card := by
      have h1 : A ∩ S = A.filter (· ∈ S) := by
        ext x; simp [Finset.mem_inter, Finset.mem_filter]
      rw [h1, add_comm]
      exact Finset.card_filter_add_card_filter_not (s := A) (p := (· ∈ S))
    have hpartR : ((A.filter (· ∉ S)).card : ℝ) + ((A ∩ S).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hpart
    have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hS.2]
  have hcard := Finset.card_le_card hsub
  have htail := hypergeometric_upper_tail_le hK hN A (η := ε / 2) (by positivity)
  have hexp_eq : -2 * (ε / 2) ^ 2 * (A.card : ℝ) = -ε ^ 2 * (A.card : ℝ) / 2 := by ring
  rw [hexp_eq] at htail
  exact (Nat.cast_le.mpr hcard).trans htail

/-- **Simultaneous hypergeometric uncorrupted-fraction union bound**: given a finite domain `X` of
size `N = sigmaCard ^ pNum` (`sigmaCard ≥ 1`) and a family of subsets `(S_i)_{i ∈ I}` with
`|I| ≤ N` and every `|S_i| ≥ 16 * pNum * log sigmaCard / ε^2` (for `0 < ε ≤ 1/2`), at least a
`(1 - 1 / N)`-fraction of all `⌊(1/2 - ε) * N⌋`-element subsets `C ⊆ X` leave strictly more than a
`(1/2 + ε/2)`-fraction of every `S_i` outside `C`. -/
theorem uniform_subset_uncorrupted_fraction_union_bound {X I : Type*} [Fintype X] [DecidableEq X]
    [Fintype I]
    {pNum sigmaCard : ℕ} (hN_eq : Fintype.card X = sigmaCard ^ pNum)
    (hSigma : 1 ≤ sigmaCard) (hI : Fintype.card I ≤ Fintype.card X)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (S : I → Finset X)
    (hsize : ∀ i : I, 16 * (pNum : ℝ) * Real.log (sigmaCard : ℝ) / ε ^ 2 ≤ ((S i).card : ℝ)) :
    let N := Fintype.card X
    let K := Nat.floor ((1 / 2 - ε) * (N : ℝ))
    let Ω := (Finset.univ : Finset X).powersetCard K
    let good := Ω.filter fun C =>
      ∀ i : I, (1 / 2 + ε / 2) * ((S i).card : ℝ) < (((S i).filter (· ∉ C)).card : ℝ)
    (1 - (1 : ℝ) / (N : ℝ)) * (Ω.card : ℝ) ≤ (good.card : ℝ) := by
  intro N K Ω good
  have hN_pos : 0 < N := by
    dsimp [N]
    rw [hN_eq]
    exact Nat.pos_of_ne_zero (pow_ne_zero pNum (by omega))
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hK_le_real : (K : ℝ) ≤ (1 / 2 - ε) * (N : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg N))
  have hK_le : K ≤ N := by
    have : (K : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast this
  have hK_frac : (K : ℝ) / (N : ℝ) ≤ 1 / 2 - ε :=
    (div_le_iff₀ hN_posR).mpr hK_le_real
  let bad_i : I → Finset (Finset X) := fun i =>
    Ω.filter fun C =>
      (((S i).filter (· ∉ C)).card : ℝ) ≤ (1 / 2 + ε / 2) * ((S i).card : ℝ)
  let bad := Finset.univ.biUnion bad_i
  have hbad_compl : good.card + bad.card = Ω.card := by
    have hbad_eq : bad = Ω.filter fun C =>
        ¬(∀ i : I, (1 / 2 + ε / 2) * ((S i).card : ℝ) < (((S i).filter (· ∉ C)).card : ℝ)) := by
      ext C
      simp only [bad, bad_i, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        not_forall, not_lt]
      constructor
      · rintro ⟨i, hC, hi⟩
        exact ⟨hC, i, hi⟩
      · rintro ⟨hC, i, hi⟩
        exact ⟨i, hC, hi⟩
    rw [hbad_eq]
    exact Finset.card_filter_add_card_filter_not (s := Ω) _
  have hbad_i_le : ∀ i : I, ((bad_i i).card : ℝ) ≤ (Ω.card : ℝ) / ((N : ℝ) ^ 2) := fun i => by
    have htail := single_subset_noise_tail hK_le hN_pos (S i) hε0 hK_frac
    have hexp_le : Real.exp (-ε ^ 2 * ((S i).card : ℝ) / 2) ≤ 1 / (N : ℝ) ^ 2 := by
      have hlogN : Real.log (N : ℝ) = (pNum : ℝ) * Real.log (sigmaCard : ℝ) := by
        dsimp [N]
        rw [hN_eq, Nat.cast_pow, Real.log_pow]
      have hlog_nonneg : 0 ≤ Real.log (sigmaCard : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr hSigma)
      have hbound : 2 * Real.log (N : ℝ) ≤ ε ^ 2 * ((S i).card : ℝ) / 2 := by
        have h1 := hsize i
        have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε0
        have h2 : 16 * (pNum : ℝ) * Real.log (sigmaCard : ℝ) ≤ ε ^ 2 * ((S i).card : ℝ) := by
          have := (div_le_iff₀ hεsq).mp h1
          linarith
        rw [hlogN]
        nlinarith [mul_nonneg (Nat.cast_nonneg pNum) hlog_nonneg]
      have hexp_N2 : Real.exp (-(2 * Real.log (N : ℝ))) = 1 / (N : ℝ) ^ 2 := by
        rw [Real.exp_neg, show (2 : ℝ) * Real.log (N : ℝ) = ((2 : ℕ) : ℝ) * Real.log (N : ℝ) by
          norm_num, Real.exp_natCast_mul, Real.exp_log hN_posR, one_div]
      rw [← hexp_N2]
      apply Real.exp_le_exp.mpr
      linarith
    calc ((bad_i i).card : ℝ)
        ≤ (Ω.card : ℝ) * Real.exp (-ε ^ 2 * ((S i).card : ℝ) / 2) := htail
      _ ≤ (Ω.card : ℝ) * (1 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)
      _ = (Ω.card : ℝ) / (N : ℝ) ^ 2 := by ring
  have hbad_le : (bad.card : ℝ) ≤ (Ω.card : ℝ) / (N : ℝ) := by
    have hunion : (bad.card : ℝ) ≤ ∑ i : I, ((bad_i i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (bad.card : ℝ)
        ≤ ∑ i : I, ((bad_i i).card : ℝ) := hunion
      _ ≤ ∑ _i : I, ((Ω.card : ℝ) / (N : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => hbad_i_le i
      _ = (Fintype.card I : ℝ) * ((Ω.card : ℝ) / (N : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (N : ℝ) * ((Ω.card : ℝ) / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hI) (by positivity)
      _ = (Ω.card : ℝ) / (N : ℝ) := by
          field_simp [ne_of_gt hN_posR]
  have hgood_eq : (good.card : ℝ) = (Ω.card : ℝ) - (bad.card : ℝ) := by
    have : (good.card : ℝ) + (bad.card : ℝ) = (Ω.card : ℝ) := by exact_mod_cast hbad_compl
    linarith
  have hrew : (1 - 1 / (N : ℝ)) * (Ω.card : ℝ) = (Ω.card : ℝ) - (Ω.card : ℝ) / (N : ℝ) := by ring
  rw [hgood_eq, hrew]
  linarith

end Cslib.Hypergeometric
