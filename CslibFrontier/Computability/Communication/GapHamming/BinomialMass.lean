/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Nat.Choose.Central
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Central Binomial Mass for Near-Orthogonal Pairs

This module proves an elementary constant lower bound `Pr_{(x, y) ~ U}[|⟨x, y⟩| ≤ √n / 8] ≥ 1 / 256`
for all `256 ≤ n` (`uniform_signInner_small_ge`) by combining a central binomial lower bound
(`Nat.sixteen_pow_le_mul_centralBinom_sq`), a Bernoulli ratio bound for shifted binomial
coefficients `C(n, ⌊n / 2⌋ + j)` (`0 ≤ j ≤ ⌊√n⌋ / 32`), and translation invariance
`(x, y) ↦ (x, x + y)` with `Cslib.BitString.weightLayer` / `Cslib.BitString.card_weightLayer`.

## Main results

* `Cslib.Communication.uniform_signInner_small_ge`: uniform YES-mass lower bound
  `1 / 256 ≤ Pr[|⟨x, y⟩| ≤ √n / 8]` (`256 ≤ n`).

## References

* [A. A. Sherstov, *The Communication Complexity of Gap Hamming Distance*][Sherstov2012]
-/

public section

namespace Cslib.Communication

open BitString Finset Probability Real
open scoped BigOperators

/-- Lower bound on the middle binomial coefficient: `2 ^ n / (4 * √n) ≤ C(n, ⌊n / 2⌋)`. -/
private theorem choose_half_ge_div_sqrt {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ n / (4 * Real.sqrt n) ≤ (n.choose (n / 2) : ℝ) := by
  set m := n / 2
  have hcb_m : ((4 ^ m : ℕ) : ℝ) ^ 2 ≤ ((4 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := by
    have h := Nat.sixteen_pow_le_mul_centralBinom_sq m
    rw [Nat.centralBinom_eq_two_mul_choose, show (16 : ℕ) ^ m = (4 ^ m) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num] at h
    exact_mod_cast h
  have h4m_le : ((4 * m + 1 : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
    have : 4 * m + 1 ≤ 4 * n := by omega
    exact_mod_cast this
  have h2m_choose : (2 : ℝ) ^ (2 * m) / (2 * Real.sqrt n) ≤ ((2 * m).choose m : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hsq : ((2 : ℝ) ^ (2 * m)) ^ 2 ≤ (((2 * m).choose m : ℝ) * (2 * Real.sqrt n)) ^ 2 := by
      have h4eq : ((4 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]
        norm_num
      rw [← h4eq]
      calc ((4 ^ m : ℕ) : ℝ) ^ 2
          ≤ ((4 * m + 1 : ℕ) : ℝ) * ((2 * m).choose m : ℝ) ^ 2 := hcb_m
        _ ≤ (4 * (n : ℝ)) * ((2 * m).choose m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right h4m_le (sq_nonneg _)
        _ = (((2 * m).choose m : ℝ) * (2 * Real.sqrt n)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
            ring
    exact le_of_sq_le_sq hsq (by positivity)
  rcases Nat.even_or_odd' n with ⟨m', rfl | rfl⟩
  · have hm_eq : m = m' := by omega
    rw [hm_eq] at h2m_choose ⊢
    have hdiv : (2 : ℝ) ^ (2 * m') / (4 * Real.sqrt ((2 * m' : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (2 * m') / (2 * Real.sqrt ((2 * m' : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [Real.sqrt_nonneg ((2 * m' : ℕ) : ℝ)])
    exact hdiv.trans h2m_choose
  · have hm_eq : m = m' := by omega
    rw [hm_eq]
    have hchR : ((2 * m').choose m' : ℝ) ≤ ((2 * m' + 1).choose m' : ℝ) := by
      exact_mod_cast Nat.choose_le_choose m' (Nat.le_succ _)
    have hpow : (2 : ℝ) ^ (2 * m' + 1) / (4 * Real.sqrt ((2 * m' + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (2 * m') / (2 * Real.sqrt ((2 * m' + 1 : ℕ) : ℝ)) := by
      rw [pow_succ]
      ring
    rw [hpow]
    exact (hm_eq ▸ h2m_choose).trans hchR

/-- Single-step ratio lower bound `(n - (m + j)) / (m + j + 1) ≥ 1 - (2 * r + 1) / m`. -/
private theorem choose_shift_step_ge {n j : ℕ} (hn : 256 ≤ n) (hj : j ≤ Nat.sqrt n / 32) :
    1 - ((2 * ((Nat.sqrt n / 32 : ℕ) : ℝ) + 1) / (n / 2 : ℕ)) ≤
      ((n - (n / 2 + j) : ℕ) : ℝ) / ((n / 2 + j + 1 : ℕ) : ℝ) := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  have hmj_le : m + j ≤ n := by
    have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hmj_pos : (0 : ℝ) < (m + j + 1 : ℕ) := by positivity
  rw [le_div_iff₀ hmj_pos]
  have hsub : ((n - (m + j) : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) - (j : ℝ) := by
    rw [Nat.cast_sub hmj_le]
    push_cast
    ring
  rw [hsub]
  have hnm : (m : ℝ) ≤ (n : ℝ) - m := by cast_linarith [show 2 * m ≤ n by omega]
  have h1 : 2 * (j : ℝ) + 1 ≤ ((2 * (r : ℝ) + 1) / m) * ((m + j + 1 : ℕ) : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm_pos]
    cast_nlinarith [hj]
  cast_linarith [hnm, h1]

/-- Bernoulli lower bound on binomial coefficients shifted by `j ≤ ⌊√n⌋ / 32` from `⌊n / 2⌋`. -/
private theorem choose_shift_ratio_ge {n : ℕ} (hn : 256 ≤ n) :
    ∀ j : ℕ, j ≤ Nat.sqrt n / 32 →
      (1 - ((j : ℝ) * (2 * (Nat.sqrt n / 32 : ℕ) + 1) / (n / 2 : ℕ))) * (n.choose (n / 2) : ℝ) ≤
        (n.choose (n / 2 + j) : ℝ) := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  have h1024 : 1024 * r ^ 2 ≤ n := by
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hr2 : 32 * r ≤ Nat.sqrt n := Nat.mul_div_le _ 32
    nlinarith
  have hm2 : n ≤ 2 * m + 1 := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1m_nn : 0 ≤ 1 - ((2 * (r : ℝ) + 1) / m) := by
    rw [sub_nonneg, div_le_one hm_pos]
    have : 2 * r + 1 ≤ m := by nlinarith
    exact_mod_cast this
  intro j
  induction j with
  | zero =>
      intro _
      simp
  | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep_nat : (m + j + 1) * n.choose (m + j + 1) = (n - (m + j)) * n.choose (m + j) := by
        have := Nat.choose_succ_right_eq n (m + j)
        linarith
      have hstepR : ((m + j + 1 : ℕ) : ℝ) * (n.choose (m + j + 1) : ℝ) =
          ((n - (m + j) : ℕ) : ℝ) * (n.choose (m + j) : ℝ) := by exact_mod_cast hstep_nat
      have hmj_pos : (0 : ℝ) < (m + j + 1 : ℕ) := by positivity
      have hprod_ge :
          (1 - ((j + 1 : ℕ) : ℝ) * (2 * r + 1) / m) ≤
            (1 - ((2 * (r : ℝ) + 1) / m)) * (1 - ((j : ℝ) * (2 * r + 1) / m)) := by
        have hnn : 0 ≤ ((2 * (r : ℝ) + 1) / m) * ((j : ℝ) * (2 * r + 1) / m) := by positivity
        have hexp :
            (1 - ((2 * (r : ℝ) + 1) / m)) * (1 - ((j : ℝ) * (2 * r + 1) / m)) -
            (1 - ((j + 1 : ℕ) : ℝ) * (2 * r + 1) / m) =
            ((2 * (r : ℝ) + 1) / m) * ((j : ℝ) * (2 * r + 1) / m) := by
          push_cast
          ring
        linarith
      calc (1 - ((j + 1 : ℕ) : ℝ) * (2 * r + 1) / m) * (n.choose m : ℝ)
          ≤ (1 - ((2 * (r : ℝ) + 1) / m)) *
              ((1 - ((j : ℝ) * (2 * r + 1) / m)) * (n.choose m : ℝ)) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hprod_ge (Nat.cast_nonneg _)
        _ ≤ (1 - ((2 * (r : ℝ) + 1) / m)) * (n.choose (m + j) : ℝ) :=
            mul_le_mul_of_nonneg_left hprev h1m_nn
        _ ≤ (((n - (m + j) : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) * (n.choose (m + j) : ℝ) :=
            mul_le_mul_of_nonneg_right (choose_shift_step_ge hn (by omega)) (Nat.cast_nonneg _)
        _ = (n.choose (m + (j + 1)) : ℝ) := by
            rw [show m + (j + 1) = m + j + 1 by omega, div_mul_eq_mul_div, ← hstepR,
              mul_div_cancel_left₀ _ hmj_pos.ne']

/-- Every shifted binomial coefficient `C(n, ⌊n / 2⌋ + j)` (`j ≤ ⌊√n⌋ / 32`) is at least half the
middle binomial coefficient. -/
private theorem choose_shift_ge_half {n j : ℕ} (hn : 256 ≤ n) (hj : j ≤ Nat.sqrt n / 32) :
    (n.choose (n / 2) : ℝ) / 2 ≤ (n.choose (n / 2 + j) : ℝ) := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  have h1 := choose_shift_ratio_ge hn j hj
  have h2r : 2 * r * (2 * r + 1) ≤ m := by
    have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hr2 : 32 * r ≤ Nat.sqrt n := Nat.mul_div_le _ 32
    have hm2 : n ≤ 2 * m + 1 := by omega
    have h1024 : 1024 * r ^ 2 ≤ n := by nlinarith
    nlinarith
  have hle_half : (j : ℝ) * (2 * r + 1) / m ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
    have hnat : 2 * j * (2 * r + 1) ≤ m :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hj)).trans h2r
    cast_linarith [hnat]
  nlinarith [Nat.cast_nonneg (α := ℝ) (n.choose m)]

/-- Counting strings `z : BitString n` with `|n - 2 * weight z| ≤ √n / 8` by summing exact weight
slices `n / 2 + j` for `0 ≤ j ≤ ⌊√n⌋ / 32`. -/
private theorem sum_choose_le_card_weight_near_half {n : ℕ} (hn : 256 ≤ n) :
    ∑ j ∈ range (Nat.sqrt n / 32 + 1), n.choose (n / 2 + j) ≤
      #{z : BitString n | |((n : ℝ) - 2 * (weight z : ℝ))| ≤ Real.sqrt n / 8} := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  have hsub : (range (r + 1)).biUnion (fun j => weightLayer n (m + j)) ⊆
      univ.filter fun z : BitString n => |((n : ℝ) - 2 * (weight z : ℝ))| ≤ Real.sqrt n / 8 := by
    intro z hz
    rcases mem_biUnion.mp hz with ⟨j, hj, hzF⟩
    rw [mem_weightLayer] at hzF
    simp only [mem_filter, mem_univ, true_and, hzF]
    have hj_le : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsqrt_ge : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
      exact_mod_cast Nat.sqrt_le n
    have h16 : (16 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
      cast_linarith [hn]
    have h32r : (32 * r : ℝ) ≤ Real.sqrt n := by
      have hdiv : 32 * r ≤ Nat.sqrt n := Nat.mul_div_le _ 32
      cast_linarith [hdiv, hsqrt_ge]
    have hm2_1 : 2 * m ≤ n := by omega
    have hm2_2 : n ≤ 2 * m + 1 := by omega
    rw [abs_le]
    constructor <;> cast_linarith [hm2_1, hm2_2, hj_le, h16, h32r]
  have hdisj : Set.PairwiseDisjoint (↑(range (r + 1))) (fun j => weightLayer n (m + j)) := by
    intro i _ j _ hne
    exact Finset.disjoint_left.mpr fun z hzi hzj => by
      rw [mem_weightLayer] at hzi hzj
      exact hne (by omega)
  calc ∑ j ∈ range (r + 1), n.choose (m + j)
      = ∑ j ∈ range (r + 1), #(weightLayer n (m + j)) :=
          sum_congr rfl fun _ _ => (card_weightLayer n _).symm
    _ = #((range (r + 1)).biUnion (fun j => weightLayer n (m + j))) := (card_biUnion hdisj).symm
    _ ≤ _ := card_le_card hsub

/-- Translation invariance via `(x, y) ↦ (x, x + y)`: pairs `(x, y)` with `|⟨x, y⟩| ≤ √n / 8`
number `2 ^ n` times the single-string slices with `|n - 2 * weight z| ≤ √n / 8`. -/
private theorem card_pair_abs_signInner_le_eq (n : ℕ) :
    #{q : BitString n × BitString n | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8} =
      2 ^ n * #{z : BitString n | |((n : ℝ) - 2 * (weight z : ℝ))| ≤ Real.sqrt n / 8} := by
  let S := univ.filter fun z : BitString n =>
    |((n : ℝ) - 2 * (weight z : ℝ))| ≤ Real.sqrt n / 8
  have hadd_cancel : ∀ x y : BitString n, x + (x + y) = y := fun x y => by
    funext i
    simp only [Pi.add_apply, Bool.add_eq_xor]
    cases x i <;> cases y i <;> rfl
  have hbij : #{q : BitString n × BitString n | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8} =
      #((univ : Finset (BitString n)) ×ˢ S) := by
    refine card_nbij' (fun q => (q.1, q.1 + q.2)) (fun p => (p.1, p.1 + p.2)) ?_ ?_ ?_ ?_
    · intro q hq
      have hq' : |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8 := (mem_filter.mp hq).2
      rw [signInner_eq_card_sub_two_mul_hammingDist, Fintype.card_fin,
        hammingDist_eq_weight_add] at hq'
      exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by simpa using hq'⟩⟩
    · intro p hp
      have hp' : |((n : ℝ) - 2 * (weight p.2 : ℝ))| ≤ Real.sqrt n / 8 :=
        (mem_filter.mp (mem_product.mp hp).2).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [signInner_eq_card_sub_two_mul_hammingDist, Fintype.card_fin,
        hammingDist_eq_weight_add, hadd_cancel]
      simpa using hp'
    · intro q _
      exact Prod.ext rfl (hadd_cancel q.1 q.2)
    · intro p _
      exact Prod.ext rfl (hadd_cancel p.1 p.2)
  rw [hbij, card_product, card_univ, BitString.card]

/-- Elementary lower bound on the uniform near-orthogonal probability: for all `256 ≤ n`,
`Pr_{(x, y) ~ U}[|⟨x, y⟩| ≤ √n / 8] ≥ 1 / 256`. -/
theorem uniform_signInner_small_ge {n : ℕ} (hn : 256 ≤ n) :
    (1 / 256 : ℝ) ≤
      ((PMF.uniformOfFintype (BitString n × BitString n)).toOuterMeasure
        {q | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8}).toReal := by
  set m := n / 2
  set r := Nat.sqrt n / 32
  have hmid_ge : (2 : ℝ) ^ n / (4 * Real.sqrt n) ≤ (n.choose m : ℝ) :=
    choose_half_ge_div_sqrt (by omega)
  have hz_card :
      (2 : ℝ) ^ n / 256 ≤
        (#{z : BitString n | |((n : ℝ) - 2 * (weight z : ℝ))| ≤ Real.sqrt n / 8} : ℝ) := by
    have hsumR :
        ∑ j ∈ range (r + 1), (n.choose (m + j) : ℝ) ≤
          (#{z : BitString n | |((n : ℝ) - 2 * (weight z : ℝ))| ≤ Real.sqrt n / 8} : ℝ) := by
      exact_mod_cast sum_choose_le_card_weight_near_half hn
    have hr1 : Real.sqrt n / 32 ≤ (r : ℝ) + 1 := by
      have hsq_lt : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity), sq]
        exact_mod_cast Nat.lt_succ_sqrt n
      have hdiv : Nat.sqrt n + 1 ≤ 32 * (r + 1) := by omega
      cast_linarith [hsq_lt, hdiv]
    have hlb : (2 : ℝ) ^ n / 256 ≤ ∑ j ∈ range (r + 1), (n.choose (m + j) : ℝ) := by
      calc (2 : ℝ) ^ n / 256
          = (Real.sqrt n / 32) * (((2 : ℝ) ^ n / (4 * Real.sqrt n)) / 2) := by
              have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by positivity)
              field_simp
              ring
        _ ≤ ((r : ℝ) + 1) * ((n.choose m : ℝ) / 2) :=
              mul_le_mul hr1 (div_le_div_of_nonneg_right hmid_ge (by norm_num))
                (by positivity) (by positivity)
        _ = ∑ _j ∈ range (r + 1), ((n.choose m : ℝ) / 2) := by
              rw [sum_const, card_range, nsmul_eq_mul]
              push_cast
              rfl
        _ ≤ ∑ j ∈ range (r + 1), (n.choose (m + j) : ℝ) :=
              sum_le_sum fun j hj => choose_shift_ge_half hn (Nat.lt_succ_iff.mp (mem_range.mp hj))
    exact hlb.trans hsumR
  rw [PMF.toOuterMeasure_apply_toReal]
  have hcard_prod : (Fintype.card (BitString n × BitString n) : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [Fintype.card_prod, BitString.card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpt (q : BitString n × BitString n) :
      ((PMF.uniformOfFintype (BitString n × BitString n)) q).toReal =
        1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
    rw [PMF.uniformOfFintype_apply_toReal, hcard_prod, one_div]
  refine le_trans ?_ (le_of_eq (by
    have hconst :
        (#{q : BitString n × BitString n | |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8} : ℝ) /
          ((2 : ℝ) ^ n * (2 : ℝ) ^ n) =
        ∑ q ∈ univ.filter (fun q : BitString n × BitString n =>
            |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8),
          (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ n)) := by
      rw [sum_const, nsmul_eq_mul, one_div, div_eq_mul_inv]
    refine hconst.trans ?_
    rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    rw [hpt q]
    by_cases h : |(signInner q.1 q.2 : ℝ)| ≤ Real.sqrt n / 8 <;> simp [h]))
  rw [card_pair_abs_signInner_le_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [hz_card, pow_pos (by norm_num : (0 : ℝ) < 2) n]

end Cslib.Communication
