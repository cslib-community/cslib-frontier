/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init

import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import CslibFrontier.Foundations.Data.Nat.Choose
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
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNK_pos : (0 : ℝ) < (N.choose K : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hK)
  have hexp_eq : ∀ S ∈ (Finset.univ : Finset X).powersetCard K,
      Real.exp (t * ((A ∩ S).card : ℝ)) =
        ∑ j ∈ Finset.range (A.card + 1), (((A ∩ S).card.choose j : ℕ) : ℝ) * y ^ j := by
    intro S _
    rw [show t * ((A ∩ S).card : ℝ) = ((A ∩ S).card : ℝ) * t by ring,
      Real.exp_natCast_mul, ← h1y, add_comm, add_pow]
    have hle : (A ∩ S).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle))]
    · refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
    · intro j _ hj
      have hgt : (A ∩ S).card < j := by
        simp only [Finset.mem_range] at hj; omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  have hswap :
      ∑ S ∈ (Finset.univ : Finset X).powersetCard K, Real.exp (t * ((A ∩ S).card : ℝ)) =
        ∑ j ∈ Finset.range (A.card + 1),
          (∑ S ∈ (Finset.univ : Finset X).powersetCard K, (((A ∩ S).card.choose j : ℕ) : ℝ)) *
            y ^ j := by
    rw [Finset.sum_congr rfl hexp_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hterm_le : ∀ j ∈ Finset.range (A.card + 1),
      (∑ S ∈ (Finset.univ : Finset X).powersetCard K, (((A ∩ S).card.choose j : ℕ) : ℝ)) * y ^ j ≤
        (N.choose K : ℝ) * ((A.card.choose j : ℝ) * (((K : ℝ) / (N : ℝ)) * y) ^ j) := by
    intro j hj
    have hjA : j ≤ A.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjN : j ≤ N := hjA.trans (Finset.card_le_univ A)
    by_cases hjK : j ≤ K
    · have hcount :
          ∑ S ∈ (Finset.univ : Finset X).powersetCard K, (((A ∩ S).card.choose j : ℕ) : ℝ) =
            (A.card.choose j : ℝ) * ((N - j).choose (K - j) : ℝ) := by
        have hnat := Cslib.sum_choose_card_inter_powersetCard (Finset.subset_univ A) hjK
        rw [Finset.card_univ] at hnat
        simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg (Nat.cast (R := ℝ)) hnat
      have hmul_choose :
          (N.choose K : ℝ) * (K.choose j : ℝ) =
            (N.choose j : ℝ) * ((N - j).choose (K - j) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := N) hjK
      have hNj_pos : (0 : ℝ) < (N.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hjN)
      have hratio : ((N - j).choose (K - j) : ℝ) ≤ (N.choose K : ℝ) * ((K : ℝ) / (N : ℝ)) ^ j := by
        have hdiv : ((N - j).choose (K - j) : ℝ) / (N.choose K : ℝ) =
            (K.choose j : ℝ) / (N.choose j : ℝ) := by
          rw [div_eq_div_iff hNK_pos.ne' hNj_pos.ne']
          linarith
        rw [← div_le_iff₀' hNK_pos, hdiv]
        exact Nat.choose_div_choose_le_pow hK hN j hjN
      rw [hcount]
      calc (A.card.choose j : ℝ) * ((N - j).choose (K - j) : ℝ) * y ^ j
          ≤ (A.card.choose j : ℝ) * ((N.choose K : ℝ) * ((K : ℝ) / (N : ℝ)) ^ j) * y ^ j := by
            gcongr
        _ = (N.choose K : ℝ) * ((A.card.choose j : ℝ) * (((K : ℝ) / (N : ℝ)) * y) ^ j) := by
            rw [mul_pow]; ring
    · have hzero : ∀ S ∈ (Finset.univ : Finset X).powersetCard K,
          (A ∩ S).card.choose j = 0 := fun S hS => by
        apply Nat.choose_eq_zero_of_lt
        have hSc : S.card = K := (Finset.mem_powersetCard.mp hS).2
        have hle : (A ∩ S).card ≤ K := (Finset.card_le_card Finset.inter_subset_right).trans_eq hSc
        omega
      rw [Finset.sum_eq_zero fun S hS => by simp [hzero S hS], zero_mul]
      positivity
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [← hswap, ← Finset.mul_sum] at hsum_le
  have hbinom : ∑ j ∈ Finset.range (A.card + 1),
      (A.card.choose j : ℝ) * (((K : ℝ) / (N : ℝ)) * y) ^ j =
        (1 - (K : ℝ) / (N : ℝ) + ((K : ℝ) / (N : ℝ)) * Real.exp t) ^ A.card := by
    rw [show 1 - (K : ℝ) / (N : ℝ) + ((K : ℝ) / (N : ℝ)) * Real.exp t =
        ((K : ℝ) / (N : ℝ)) * y + 1 by dsimp only [y]; ring, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm]
  rw [hbinom] at hsum_le
  rw [Finset.card_powersetCard, Finset.card_univ]
  exact hsum_le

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
