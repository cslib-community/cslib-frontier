/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Init
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Coin
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.PMF.Coin.Complement
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority-vote amplification for independent biased coins

Given `n` independent identically distributed draws from `Cslib.Probability.PMF.coin p` with
`p ∈ [0, 1]`, the Hamming weight `Cslib.BitString.weight v` is binomially distributed with
parameters `(n, p)` (`iid_coin_weight_toReal`). Comparing strict majority (`n / 2 < weight v`, i.e.,
`Cslib.strictMajority n v = true`) against strict minority (`2 * weight v < n`) via binomial
reflection `k ↦ n - k` yields strict advantage whenever `1 / 2 < p` and `0 < n`:

* `iid_coin_strictMinority_lt_strictMajority`: strict minority has strictly smaller probability than
  strict majority for all `n > 0` when `1 / 2 < p`.
* `half_lt_iid_coin_strictMajority_odd`: on any odd number `2 * m + 1` of flips, strict majority
  exceeds `1 / 2` whenever `1 / 2 < p`.
* `half_lt_iid_coin_strictMajority_add_half_tie`: breaking ties fairly yields success probability
  strictly above `1 / 2` for every `n > 0` whenever `1 / 2 < p`.
* `one_sub_exp_le_iid_coin_strictMajority`: Hoeffding exponential lower bound ([Hoeffding1963])
  `1 - exp (-2 * n * (p - 1 / 2) ^ 2)` on strict majority for `1 / 2 ≤ p` and all `n : ℕ`.
* `tendsto_iid_coin_strictMajority`: Condorcet asymptotic amplification — strict majority
  converges to `1` as `n → ∞` when `1 / 2 < p`.
* `iid_coin_fair_strictMajority_le_half`, `iid_coin_fair_tieBreak_eq_half`, and
  `iid_coin_fair_strictMajority_odd`: symmetry at fair bias `p = 1 / 2`.

## References

* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963]
-/

public section

namespace Cslib.Probability.PMF

open Finset Filter
open scoped Topology unitInterval

private theorem iid_coin_toReal_eq_bernoulliWeight (p : I) (n : ℕ) (v : Fin n → Bool) :
    ((iid (coin p) n) v).toReal = Cslib.BitString.bernoulliWeight (p : ℝ) v := by
  rw [iid_apply, ENNReal.toReal_prod, Cslib.BitString.bernoulliWeight]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact coin_apply_toReal p (v i)

/-- Under `iid (coin p) n`, any predicate on Hamming weight has real-valued probability equal to
the corresponding filtered sum of binomial weights. -/
theorem iid_coin_weight_toReal (p : I) (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((iid (coin p) n).toOuterMeasure {v | P (Cslib.BitString.weight v)}).toReal =
      ∑ k ∈ range (n + 1) with P k, (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
  rw [toOuterMeasure_toReal_eq_sum_ite]
  have havg :
      ∑ v : Fin n → Bool,
          ((iid (coin p) n) v).toReal * (if v ∈ {v | P (Cslib.BitString.weight v)} then 1 else 0) =
        Cslib.BitString.bernoulliAverage (p : ℝ)
          (fun v : Fin n → Bool => if P (Cslib.BitString.weight v) then (1 : ℝ) else 0) := by
    rw [Cslib.BitString.bernoulliAverage]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [iid_coin_toReal_eq_bernoulliWeight]
    simp only [Set.mem_ofPred_eq]
  rw [havg, Cslib.BitString.bernoulliAverage_comp_weight (p : ℝ)
    (fun k => if P k then (1 : ℝ) else 0), Fintype.card_fin, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

private theorem iid_coin_strictMajority_toReal (p : I) (n : ℕ) :
    ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = true}).toReal =
      ∑ k ∈ range (n + 1) with n / 2 < k,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
  have hev : {v : Fin n → Bool | Cslib.strictMajority n v = true} =
      {v : Fin n → Bool | n / 2 < Cslib.BitString.weight v} := by
    ext v
    exact Cslib.strictMajority_eq_true_iff
  rw [hev]
  exact iid_coin_weight_toReal p n (fun k => n / 2 < k)

private theorem iid_coin_strictMinority_toReal (p : I) (n : ℕ) :
    ((iid (coin p) n).toOuterMeasure {v | 2 * Cslib.BitString.weight v < n}).toReal =
      ∑ k ∈ range (n + 1) with 2 * k < n,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) :=
  iid_coin_weight_toReal p n (fun k => 2 * k < n)

private theorem iid_coin_tie_toReal (p : I) (n : ℕ) :
    ((iid (coin p) n).toOuterMeasure {v | 2 * Cslib.BitString.weight v = n}).toReal =
      ∑ k ∈ range (n + 1) with 2 * k = n,
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) :=
  iid_coin_weight_toReal p n (fun k => 2 * k = n)

private theorem iid_coin_tie_odd_toReal (p : I) (m : ℕ) :
    ((iid (coin p) (2 * m + 1)).toOuterMeasure
      {v | 2 * Cslib.BitString.weight v = 2 * m + 1}).toReal = 0 := by
  rw [iid_coin_tie_toReal]
  exact Finset.sum_eq_zero fun k hk => by
    rw [Finset.mem_filter] at hk
    omega

private theorem map_not_iid_coin (p : I) (n : ℕ) :
    (iid (coin p) n).map (fun v i => !v i) = iid (coin (σ p)) n := by
  rw [← iid_map, coin_map_not]

private theorem iid_coin_strictMinority_toReal_eq_symm (p : I) (n : ℕ) :
    ((iid (coin p) n).toOuterMeasure {v | 2 * Cslib.BitString.weight v < n}).toReal =
      ((iid (coin (σ p)) n).toOuterMeasure {v | Cslib.strictMajority n v = true}).toReal := by
  have hev : {v : Fin n → Bool | 2 * Cslib.BitString.weight v < n} =
      (fun v : Fin n → Bool => fun i => !v i) ⁻¹'
        {w : Fin n → Bool | Cslib.strictMajority n w = true} := by
    ext v
    have hw := Cslib.BitString.weight_not v
    rw [Fintype.card_fin] at hw
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Cslib.strictMajority_eq_true_iff,
      hw]
    have hle : Cslib.BitString.weight v ≤ n := Cslib.BitString.weight_le_length v
    omega
  rw [hev, ← _root_.PMF.toOuterMeasure_map_apply, map_not_iid_coin]

private theorem sum_strictMajority_add_tie_add_strictMinority (p : I) (n : ℕ) :
    ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = true}).toReal +
      ((iid (coin p) n).toOuterMeasure {v | 2 * Cslib.BitString.weight v = n}).toReal +
      ((iid (coin p) n).toOuterMeasure {v | 2 * Cslib.BitString.weight v < n}).toReal = 1 := by
  rw [iid_coin_strictMajority_toReal, iid_coin_tie_toReal, iid_coin_strictMinority_toReal]
  let f : ℕ → ℝ := fun k => (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k)
  change (∑ k ∈ range (n + 1) with n / 2 < k, f k) +
      (∑ k ∈ range (n + 1) with 2 * k = n, f k) +
      (∑ k ∈ range (n + 1) with 2 * k < n, f k) = 1
  have hdisj1 : Disjoint (range (n + 1) |>.filter fun k => n / 2 < k)
      (range (n + 1) |>.filter fun k => 2 * k = n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_filter] at hk1 hk2
    omega
  have hdisj2 : Disjoint ((range (n + 1) |>.filter fun k => n / 2 < k) ∪
      (range (n + 1) |>.filter fun k => 2 * k = n))
      (range (n + 1) |>.filter fun k => 2 * k < n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hk1
    rw [Finset.mem_filter] at hk2
    rcases hk1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hunion : ((range (n + 1) |>.filter fun k => n / 2 < k) ∪
      (range (n + 1) |>.filter fun k => 2 * k = n)) ∪
      (range (n + 1) |>.filter fun k => 2 * k < n) = range (n + 1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
    · intro hk
      rcases lt_trichotomy (2 * k) n with hlt | heq | hgt
      · exact Or.inr ⟨hk, hlt⟩
      · exact Or.inl (Or.inr ⟨hk, heq⟩)
      · exact Or.inl (Or.inl ⟨hk, by omega⟩)
  rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
  exact Cslib.sum_choose_mul_pow_eq_one n (p : ℝ)

private theorem strictMinority_eq_reflected_sum (p : I) (n : ℕ) :
    ((iid (coin p) n).toOuterMeasure {v | 2 * Cslib.BitString.weight v < n}).toReal =
      ∑ k ∈ range (n + 1) with n / 2 < k,
        (n.choose k : ℝ) * (p : ℝ) ^ (n - k) * (1 - p) ^ k := by
  rw [iid_coin_strictMinority_toReal]
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨n - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp hk.1
    rw [Nat.choose_symm hk_le, Nat.sub_sub_self hk_le]

/-- If `1 / 2 < p` and `0 < n`, strict minority (`2 * weight < n`) is strictly less likely than
strict majority (`n / 2 < weight`). -/
theorem iid_coin_strictMinority_lt_strictMajority {p : I} (hp : 1 / 2 < (p : ℝ))
    {n : ℕ} (hn : 0 < n) :
    ((iid (coin p) n).toOuterMeasure {v | 2 * Cslib.BitString.weight v < n}).toReal <
      ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = true}).toReal := by
  rw [strictMinority_eq_reflected_sum, iid_coin_strictMajority_toReal]
  have h1mp : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
  have hlt : 1 - (p : ℝ) < (p : ℝ) := by linarith
  have hle : ∀ k ∈ (range (n + 1) |>.filter fun k => n / 2 < k),
      (n.choose k : ℝ) * (p : ℝ) ^ (n - k) * (1 - p) ^ k ≤
        (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hnk : n - k < k := by omega
    have hexp : n - k + (2 * k - n) = k := by omega
    have hpow : (1 - (p : ℝ)) ^ (2 * k - n) ≤ (p : ℝ) ^ (2 * k - n) :=
      pow_le_pow_left₀ h1mp hlt.le _
    have hLHS : (n.choose k : ℝ) * (p : ℝ) ^ (n - k) * (1 - p) ^ k =
        ((n.choose k : ℝ) * (p : ℝ) ^ (n - k) * (1 - p) ^ (n - k)) *
          (1 - (p : ℝ)) ^ (2 * k - n) := by
      have h1mk : (1 - (p : ℝ)) ^ k =
          (1 - (p : ℝ)) ^ (n - k) * (1 - (p : ℝ)) ^ (2 * k - n) := by
        rw [← pow_add, hexp]
      rw [h1mk]
      ring
    have hRHS : (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) =
        ((n.choose k : ℝ) * (p : ℝ) ^ (n - k) * (1 - p) ^ (n - k)) *
          (p : ℝ) ^ (2 * k - n) := by
      have hkpow : (p : ℝ) ^ k = (p : ℝ) ^ (n - k) * (p : ℝ) ^ (2 * k - n) := by
        rw [← pow_add, hexp]
      rw [hkpow]
      ring
    rw [hLHS, hRHS]
    refine mul_le_mul_of_nonneg_left hpow ?_
    have hp0 : 0 ≤ (p : ℝ) := p.property.1
    positivity
  refine Finset.sum_lt_sum hle ⟨n, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self n), by omega⟩
  · have hpow : (1 - (p : ℝ)) ^ n < (p : ℝ) ^ n := pow_lt_pow_left₀ hlt h1mp hn.ne'
    simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_mul]
    exact hpow

/-- Breaking exact ties with a fair `1 / 2` weight yields success probability strictly above `1 / 2`
for every sample count `0 < n` whenever `1 / 2 < p`. -/
theorem half_lt_iid_coin_strictMajority_add_half_tie {p : I} (hp : 1 / 2 < (p : ℝ))
    {n : ℕ} (hn : 0 < n) :
    1 / 2 < ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = true}).toReal +
      ((iid (coin p) n).toOuterMeasure {v | 2 * Cslib.BitString.weight v = n}).toReal / 2 := by
  have hsum := sum_strictMajority_add_tie_add_strictMinority p n
  have hlt := iid_coin_strictMinority_lt_strictMajority hp hn
  linarith

/-- On any odd number `2 * m + 1` of flips with bias `1 / 2 < p`, strict majority exceeds
`1 / 2`. -/
theorem half_lt_iid_coin_strictMajority_odd {p : I} (hp : 1 / 2 < (p : ℝ)) (m : ℕ) :
    1 / 2 < ((iid (coin p) (2 * m + 1)).toOuterMeasure
      {v | Cslib.strictMajority (2 * m + 1) v = true}).toReal := by
  simpa only [iid_coin_tie_odd_toReal, zero_div, add_zero] using
    half_lt_iid_coin_strictMajority_add_half_tie hp (Nat.succ_pos (2 * m))

/-- At fair bias `p = 1 / 2`, breaking ties with weight `1 / 2` gives exactly `1 / 2`. -/
theorem iid_coin_fair_tieBreak_eq_half {p : I} (hp : (p : ℝ) = 1 / 2) (n : ℕ) :
    ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = true}).toReal +
      ((iid (coin p) n).toOuterMeasure {v | 2 * Cslib.BitString.weight v = n}).toReal / 2 =
      1 / 2 := by
  have hsym : σ p = p := Subtype.ext (by rw [unitInterval.coe_symm_eq, hp]; norm_num)
  have hmin := iid_coin_strictMinority_toReal_eq_symm p n
  rw [hsym] at hmin
  linarith [sum_strictMajority_add_tie_add_strictMinority p n]

/-- At fair bias `p = 1 / 2`, strict majority has probability at most `1 / 2` for every `n`. -/
theorem iid_coin_fair_strictMajority_le_half {p : I} (hp : (p : ℝ) = 1 / 2) (n : ℕ) :
    ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = true}).toReal ≤ 1 / 2 := by
  have hfair := iid_coin_fair_tieBreak_eq_half hp n
  have hnn : 0 ≤ ((iid (coin p) n).toOuterMeasure
      {v | 2 * Cslib.BitString.weight v = n}).toReal := ENNReal.toReal_nonneg
  linarith

/-- At fair bias `p = 1 / 2`, strict majority of an odd number `2 * m + 1` of flips has exact
probability `1 / 2`. -/
theorem iid_coin_fair_strictMajority_odd {p : I} (hp : (p : ℝ) = 1 / 2) (m : ℕ) :
    ((iid (coin p) (2 * m + 1)).toOuterMeasure
      {v | Cslib.strictMajority (2 * m + 1) v = true}).toReal = 1 / 2 := by
  simpa only [iid_coin_tie_odd_toReal, zero_div, add_zero] using
    iid_coin_fair_tieBreak_eq_half hp (2 * m + 1)

/-- Exponential Hoeffding lower bound for strict majority of `n` independent `coin p` flips
with bias `1 / 2 ≤ p`: `P(strictMajority n) ≥ 1 - exp (-2 * n * (p - 1 / 2) ^ 2)`. -/
theorem one_sub_exp_le_iid_coin_strictMajority {p : I} (hp : 1 / 2 ≤ (p : ℝ)) (n : ℕ) :
    1 - Real.exp (-2 * (n : ℝ) * ((p : ℝ) - 1 / 2) ^ 2) ≤
      ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = true}).toReal := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, sub_self]
    exact ENNReal.toReal_nonneg
  have hcompl :
      ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = true}).toReal +
        ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = false}).toReal = 1 := by
    have heq : {v : Fin n → Bool | Cslib.strictMajority n v = true}ᶜ =
        {v : Fin n → Bool | Cslib.strictMajority n v = false} := by
      ext v
      simp
    rw [← heq]
    exact toOuterMeasure_toReal_add_compl (iid (coin p) n) _
  have hfail :
      ((iid (coin p) n).toOuterMeasure {v | Cslib.strictMajority n v = false}).toReal =
        ∑ k ∈ range (n + 1) with k ≤ n / 2,
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
    have hev : {v : Fin n → Bool | Cslib.strictMajority n v = false} =
        {v : Fin n → Bool | Cslib.BitString.weight v ≤ n / 2} := by
      ext v
      exact Cslib.strictMajority_eq_false_iff
    rw [hev]
    exact iid_coin_weight_toReal p n (fun k => k ≤ n / 2)
  let t : ℝ := (n : ℝ) * ((p : ℝ) - 1 / 2)
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp)
  have hsub :
      ∑ k ∈ range (n + 1) with k ≤ n / 2,
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) ≤
        ∑ k ∈ range (n + 1) with t ≤ (n : ℝ) * (p : ℝ) - ((k : ℕ) : ℝ),
          (n.choose k : ℝ) * (p : ℝ) ^ k * (1 - p) ^ (n - k) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => ?_)
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      have hk_real : (k : ℝ) ≤ (n : ℝ) / 2 :=
        (le_div_iff₀ zero_lt_two).mpr (by exact_mod_cast (by omega : k * 2 ≤ n))
      dsimp only [t]
      linarith
    · have hp0 : 0 ≤ (p : ℝ) := p.property.1
      have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.property.2
      positivity
  have hhoeff := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n (Nat.pos_of_ne_zero hn)
    p.property.1 p.property.2 ht0
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hexp_eq : -2 * t ^ 2 / (n : ℝ) = -2 * (n : ℝ) * ((p : ℝ) - 1 / 2) ^ 2 := by
    dsimp only [t]
    field_simp
  rw [hexp_eq] at hhoeff
  linarith

/-- As the number of independent biased coin flips tends to infinity (`1 / 2 < p`), the
probability of a strict majority converges to `1`. -/
theorem tendsto_iid_coin_strictMajority {p : I} (hp : 1 / 2 < (p : ℝ)) :
    Tendsto (fun n : ℕ => ((iid (coin p) n).toOuterMeasure
      {v | Cslib.strictMajority n v = true}).toReal) atTop (𝓝 1) := by
  let r : ℝ := Real.exp (-2 * ((p : ℝ) - 1 / 2) ^ 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr <| by
    have hsq : 0 < ((p : ℝ) - 1 / 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp)
    linarith
  have hlim : Tendsto (fun n : ℕ => 1 - r ^ n) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have hbound := one_sub_exp_le_iid_coin_strictMajority hp.le n
    have hexp : Real.exp (-2 * (n : ℝ) * ((p : ℝ) - 1 / 2) ^ 2) = r ^ n := by
      dsimp only [r]
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rwa [hexp] at hbound
  · exact Eventually.of_forall fun n => by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one (iid (coin p) n) _)

end Cslib.Probability.PMF
