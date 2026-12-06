/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.WalshRigidity
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic non-rigidity of Sylvester–Hadamard matrices (Alman–Williams)

This module completes the asymptotic estimates for the rank cutoff and off-band binomial tails of
`WalshRigidity.lean`, proving qualitative non-rigidity of Sylvester–Hadamard matrices following
[Alman and Williams][AlmanWilliams2017] over **every** field `K` (of arbitrary characteristic,
including `ZMod 2`, `ZMod p`, `ℚ`, `ℝ`, and `ℂ`).

**Scope note on the rank-drop exponent:** the explicit exponent `Matrix.almanWilliamsRankDrop ε`
proved here scales as `Θ(ε⁴)` as `ε → 0⁺` (from `η = Θ(ε²)` and `δ = η / 4`, giving `δ² / log 2`),
which is quantitatively weaker than the `Θ(ε² / log (1 / ε))` exponent in [AlmanWilliams2017],
while remaining strictly positive for every `ε > 0` and sufficient to refute Valiant's
`(δ N, N ^ (1 + ε))`-rigidity criterion [Valiant1977] [Lokam2009].

* For every `ε > 0`, `Matrix.almanWilliamsRankDrop ε ∈ (0, 1)` (scaling as `Θ(ε⁴)`) satisfies:
  for all sufficiently large `n`, there is a matrix `B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K` of
  rank at most `(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)` differing from
  `Matrix.sylvesterHadamard K n` in at most `(2 : ℝ) ^ (ε * n)` entries in **every** row
  (`Matrix.eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow`), and hence total rigidity at
  most `(2 : ℝ) ^ ((1 + ε) * n)`
  (`Matrix.eventually_rigidity_sylvesterHadamard_le_rpow`).
* Consequently, over **every** field `K`, `Matrix.sylvesterHadamard K n` fails Valiant's
  `(δ N, N ^ (1 + ε))`-rigidity property for all `δ > 0` and `ε > 0`
  (`Matrix.eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow`), and specifically violates
  the rigidity hypothesis `N * 2 ^ (log₂ N / k) < A.rigidity (N / e)` of Valiant's asymptotic
  linear-circuit criterion (`Cslib.Circuits.Circuit.Computes.mul_log_log_lt_size`) for all positive
  constants `k, e` (`Matrix.eventually_rigidity_sylvesterHadamard_div_lt`).

## Proof overview

Fix `0 < ε` and set `η = min (1 / 16) ((min ε 1 * log 2 / 16) ^ 2)` and `δ = η / 4`.
On the `2 ^ n × 2 ^ n` Walsh–Hadamard matrix indexed by subsets of `Fin n`:

1. **Rank cutoff and outer-weight Hoeffding bounds:**
   Choosing central Hamming band `[lo, hi] = [⌈(1/2 - δ) n⌉₊, ⌊(1/2 + δ) n⌋₊]`, overlap start
   `k = ⌈(η / 2) n⌉₊`, and polynomial degree cutoff `t = ⌊(1/2 - η) n⌋₊`, unbiased Hoeffding bounds
   (`Cslib.sum_filter_le_mul_sub_choose_mul_pow_le` and
   `Cslib.sum_filter_le_abs_sub_choose_mul_pow_le` at `p = 1 / 2`) give
   `∑_{j < t} C(n, j) + 2 · bad ≤ 5 · 2 ^ n · exp (-2 δ² n)`.
2. **Central off-band entropy bound:**
   For every central row weight `a ∈ [lo, hi]` (`n / 4 ≤ a` and `n / 4 ≤ n - a`), any central column
   `j + b ∈ [lo, hi]` with `j < k` satisfies `j ≤ 4 η a` and `(n - a) - b ≤ 4 η (n - a)`, while any
   central column with `j ≥ k + t` (for `4 / η ≤ n`) satisfies `a - j ≤ 4 η a` and
   `b ≤ 4 η (n - a)`. Applying `Nat.choose_symm` and the Hamming-ball binary entropy bound
   `Cslib.sum_choose_le_exp_mul_binEntropy` bounds every central row's off-band sum by
   `2 · exp (a · h(4 η)) · exp ((n - a) · h(4 η)) = 2 · exp (n · h(4 η))`, where `a` cancels
   identically. Using `h(y) ≤ 4 √y` (`binEntropy_le_four_mul_sqrt`) gives
   `h(4 η) ≤ (ε / 2) log 2`, so per-row edits are at most `2 · 2 ^ ((ε / 2) n) ≤ 2 ^ (ε n)`.

## Main definitions

* `Matrix.almanWilliamsRankDrop`: explicit positive rank-drop exponent in `(0, 1)` as a function
  of `ε`.

## Main results

* `Matrix.exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le`: finite-threshold parametric
  per-row low-rank approximation for `Matrix.sylvesterHadamard` from any `binEntropy (4 * η)` bound.
* `Matrix.eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow`: qualitative per-row low-rank
  approximation after [AlmanWilliams2017] over every field (with `Θ(ε⁴)` rank drop).
* `Matrix.eventually_rigidity_sylvesterHadamard_le_rpow`: qualitative rigidity upper bound after
  [AlmanWilliams2017] over every field (with `Θ(ε⁴)` rank drop).
* `Matrix.eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow`: failure of `(δ N, N^(1+ε))`
  rigidity for Sylvester–Hadamard matrices over every field.
* `Matrix.eventually_rigidity_sylvesterHadamard_div_lt`: eventual refutation of the exact integer
  rigidity hypothesis of Valiant's log-depth criterion for Sylvester–Hadamard matrices.

## References

* [J. Alman and R. Williams, *Probabilistic Rank and Matrix Rigidity*][AlmanWilliams2017]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Matrix

open Filter Finset Real

private theorem sqrt_exp_one_le_two : Real.sqrt (exp 1) ≤ 2 := by
  have hexp_half : exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ exp (-1 / 2 : ℝ) := by linarith [add_one_le_exp (-1 / 2 : ℝ)]
    have hmul : (1 / 2 : ℝ) * exp (1 / 2 : ℝ) ≤ exp (-1 / 2 : ℝ) * exp (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    rw [← exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, exp_zero] at hmul
    linarith
  have hexp1 : exp 1 ≤ 4 := by
    calc exp (1 : ℝ) = exp ((1 / 2 : ℝ) + 1 / 2) := by ring_nf
      _ = exp (1 / 2 : ℝ) * exp (1 / 2 : ℝ) := exp_add _ _
      _ ≤ 2 * 2 := mul_le_mul hexp_half hexp_half (exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  calc Real.sqrt (exp 1) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hexp1
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Elementary square-root upper bound `binEntropy y ≤ 4 * √y` for `0 ≤ y ≤ 1 / 2`. -/
private theorem binEntropy_le_four_mul_sqrt {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    binEntropy y ≤ 4 * Real.sqrt y := by
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp
  have hy_lt1 : y < 1 := by linarith
  have h1 := Cslib.binEntropy_le_mul_log_exp_one_div hy_pos hy_lt1
  set z := Real.sqrt (exp 1 / y)
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (div_pos (exp_pos 1) hy_pos)
  have hz_sq : z ^ 2 = exp 1 / y := Real.sq_sqrt (div_nonneg (exp_pos 1).le hy_pos.le)
  have hlog : log (exp 1 / y) ≤ 2 * z := by
    rw [← hz_sq, log_pow]
    cast_linarith [log_le_sub_one_of_pos hz_pos]
  have hyz : y * z = Real.sqrt (exp 1) * Real.sqrt y := by
    have hdiv : z = Real.sqrt (exp 1) / Real.sqrt y := Real.sqrt_div (exp_pos 1).le y
    rw [hdiv]
    field_simp [(Real.sqrt_pos.mpr hy_pos).ne']
    linarith [Real.sq_sqrt hy_pos.le]
  calc binEntropy y ≤ y * log (exp 1 / y) := h1
    _ ≤ y * (2 * z) := mul_le_mul_of_nonneg_left hlog hy_pos.le
    _ = 2 * (y * z) := by ring
    _ = 2 * (Real.sqrt (exp 1) * Real.sqrt y) := by rw [hyz]
    _ ≤ 2 * (2 * Real.sqrt y) := by
        gcongr
        exact sqrt_exp_one_le_two
    _ = 4 * Real.sqrt y := by ring

/-- Explicit positive rank-drop exponent (scaling as `Θ(ε⁴)` as `ε → 0⁺`, weaker than the
`Θ(ε² / log (1 / ε))` dependence in [AlmanWilliams2017]): for `ε > 0`, setting
`η = min (1 / 16) ((min ε 1 * log 2 / 16) ^ 2)` and `δ = η / 4`, the Walsh–Hadamard matrix
`sylvesterHadamard K n` drops to rank at most `2 ^ ((1 - almanWilliamsRankDrop ε) * n)` after at
most `2 ^ (ε * n)` changes per row for all sufficiently large `n`. -/
@[expose] noncomputable def almanWilliamsRankDrop (ε : ℝ) : ℝ :=
  let η := min (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2)
  (η / 4) ^ 2 / log 2

/-- `almanWilliamsRankDrop ε` is strictly positive whenever `0 < ε`. -/
theorem almanWilliamsRankDrop_pos {ε : ℝ} (hε : 0 < ε) : 0 < almanWilliamsRankDrop ε := by
  unfold almanWilliamsRankDrop
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
  have hη : 0 < min (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2) :=
    lt_min (by norm_num) (by positivity)
  positivity

/-- `almanWilliamsRankDrop ε` is strictly less than `1`, so `1 - almanWilliamsRankDrop ε > 0`. -/
theorem almanWilliamsRankDrop_lt_one (ε : ℝ) : almanWilliamsRankDrop ε < 1 := by
  unfold almanWilliamsRankDrop
  set η := min (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2)
  have hη_le : η ≤ 1 / 16 := min_le_left _ _
  have hlog : (1 / 2 : ℝ) ≤ log 2 := by
    have h := add_one_le_exp (-log 2)
    rw [exp_neg, exp_log two_pos] at h
    norm_num at h
    linarith
  have hlog_pos : 0 < log 2 := lt_of_lt_of_le (by norm_num) hlog
  rw [div_lt_one hlog_pos]
  have hη0 : 0 ≤ η := le_min (by norm_num) (sq_nonneg _)
  have hsq : (η / 4) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  linarith

private theorem choose_eq_two_pow_mul_half_pow {n j : ℕ} (hjn : j ≤ n) :
    (n.choose j : ℝ) =
      (2 : ℝ) ^ n * ((n.choose j : ℝ) * (1 / 2 : ℝ) ^ j * (1 - 1 / 2 : ℝ) ^ (n - j)) := by
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc (n.choose j : ℝ), ← pow_add,
    Nat.add_sub_cancel' hjn, mul_comm (n.choose j : ℝ), ← mul_assoc, ← mul_pow,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]

/-- Lower-tail Hoeffding bound for unweighted binomial sums: if `(t : ℝ) ≤ (1 / 2 - γ) * n` with
`0 ≤ γ` and `1 ≤ n`, then `∑ j : Fin t, C(n, j) ≤ 2 ^ n * exp (-2 γ² n)`. -/
private theorem sum_choose_fin_le_two_pow_mul_exp {n t : ℕ} {γ : ℝ}
    (hn : 1 ≤ n) (hγ : 0 ≤ γ) (ht : (t : ℝ) ≤ (1 / 2 - γ) * n) :
    (∑ j : Fin t, (n.choose j : ℝ)) ≤ (2 : ℝ) ^ n * exp (-2 * γ ^ 2 * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have htn : t ≤ n := by
    have : (t : ℝ) ≤ n := ht.trans (by nlinarith)
    exact_mod_cast this
  rw [Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ)) t]
  rw [sum_congr rfl fun j hj => choose_eq_two_pow_mul_half_pow ((mem_range.mp hj).le.trans htn),
    ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : range t ⊆
      (range (n + 1)).filter (fun k => γ * n ≤ (n : ℝ) * (1 / 2) - (k : ℝ)) := by
    intro k hk
    have hkt : k < t := mem_range.mp hk
    refine mem_filter.mpr ⟨mem_range.mpr (hkt.trans_le (htn.trans (Nat.le_succ n))), ?_⟩
    cast_linarith [hkt.le]
  have hhoeff := Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n (p := 1 / 2) (t := γ * n)
    (by norm_num) (by norm_num) (by positivity)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity).trans ?_
  refine hhoeff.trans_eq ?_
  congr 1
  field_simp [hn_pos.ne']

/-- Two-sided Hoeffding bound for the outer-weight count `bad` outside
`[⌈(1/2 - δ) n⌉₊, ⌊(1/2 + δ) n⌋₊]`. -/
private theorem sum_bad_choose_le_two_mul_two_pow_mul_exp {n : ℕ} {δ : ℝ}
    (hn : 1 ≤ n) (hδ0 : 0 ≤ δ) :
    let lo := ⌈(1 / 2 - δ) * (n : ℝ)⌉₊
    let hi := ⌊(1 / 2 + δ) * (n : ℝ)⌋₊
    ((∑ a ∈ range (n + 1), if lo ≤ a ∧ a ≤ hi then 0 else n.choose a : ℕ) : ℝ) ≤
      2 * (2 : ℝ) ^ n * exp (-2 * δ ^ 2 * n) := by
  intro lo hi
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfilter : ((∑ a ∈ range (n + 1), if lo ≤ a ∧ a ≤ hi then 0 else n.choose a : ℕ) : ℝ) =
      ∑ a ∈ (range (n + 1)).filter (fun a => ¬(lo ≤ a ∧ a ≤ hi)), (n.choose a : ℝ) := by
    rw [Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [hfilter,
    sum_congr rfl fun a ha =>
      choose_eq_two_pow_mul_half_pow (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ha).1)),
    ← mul_sum]
  have hsub : (range (n + 1)).filter (fun a => ¬(lo ≤ a ∧ a ≤ hi)) ⊆
      (range (n + 1)).filter (fun a => δ * n ≤ |(a : ℝ) - (n : ℝ) * (1 / 2)|) := by
    intro a ha
    obtain ⟨har, hnot⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨har, ?_⟩
    by_contra! hlt
    rw [abs_lt] at hlt
    exact hnot ⟨Nat.ceil_le.mpr (by linarith), (Nat.le_floor_iff (by positivity)).mpr (by linarith)⟩
  have hhoeff := Cslib.sum_filter_le_abs_sub_choose_mul_pow_le n (p := 1 / 2) (t := δ * n)
    (by norm_num) (by norm_num) (by positivity)
  have hle := (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity).trans hhoeff
  calc (2 : ℝ) ^ n * ∑ x ∈ (range (n + 1)).filter (fun a => ¬(lo ≤ a ∧ a ≤ hi)),
          (n.choose x : ℝ) * (1 / 2) ^ x * (1 - 1 / 2) ^ (n - x)
      ≤ (2 : ℝ) ^ n * (2 * exp (-2 * (δ * n) ^ 2 / n)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * (2 : ℝ) ^ n * exp (-2 * δ ^ 2 * n) := by
        rw [show -2 * (δ * (n : ℝ)) ^ 2 / n = -2 * δ ^ 2 * n by field_simp [hn_pos.ne']]
        ring

private theorem sum_range_succ_reflect (f : ℕ → ℕ) (m : ℕ) :
    (∑ j ∈ range (m + 1), f (m - j)) = ∑ j ∈ range (m + 1), f j := by
  simpa [Nat.succ_sub_succ_eq_sub] using Finset.sum_range_reflect f (m + 1)

private theorem sum_if_le_le_sum_range (N R : ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ range N, if x ≤ R then f x else 0) ≤ ∑ x ∈ range (R + 1), f x := by
  rw [← sum_filter]
  refine sum_le_sum_of_subset fun x hx => ?_
  simp only [mem_filter, mem_range] at hx ⊢
  omega

private theorem double_sum_ite_le_prod_choose {A B rA rB : ℕ} (P : ℕ → ℕ → Prop)
    [∀ i j, Decidable (P i j)] (hP : ∀ i ≤ A, ∀ j ≤ B, P i j → i ≤ rA ∧ j ≤ rB) :
    (∑ i ∈ range (A + 1), ∑ j ∈ range (B + 1), if P i j then A.choose i * B.choose j else 0) ≤
      (∑ i ∈ range (rA + 1), A.choose i) * (∑ j ∈ range (rB + 1), B.choose j) := by
  have hinner : ∀ i ∈ range (A + 1),
      (∑ j ∈ range (B + 1), if P i j then A.choose i * B.choose j else 0) ≤
        if i ≤ rA then A.choose i * ∑ j ∈ range (rB + 1), B.choose j else 0 := by
    intro i hi
    have hiA : i ≤ A := Nat.lt_succ_iff.mp (mem_range.mp hi)
    by_cases hir : i ≤ rA
    · rw [ite_eq_left hir, mul_sum]
      refine (sum_le_sum (g := fun j => if j ≤ rB then A.choose i * B.choose j else 0)
        fun j hj => ?_).trans (sum_if_le_le_sum_range _ _ _)
      have hjB : j ≤ B := Nat.lt_succ_iff.mp (mem_range.mp hj)
      by_cases hp : P i j
      · rw [ite_eq_left hp, ite_eq_left (hP i hiA j hjB hp).2]
      · rw [ite_eq_right hp]
        exact Nat.zero_le _
    · rw [ite_eq_right hir]
      refine Nat.le_zero.mpr (sum_eq_zero fun j hj => ?_)
      exact ite_eq_right fun hp => hir (hP i hiA j (Nat.lt_succ_iff.mp (mem_range.mp hj)) hp).1
  exact (sum_le_sum hinner).trans ((sum_if_le_le_sum_range _ _ _).trans_eq (sum_mul _ _ _).symm)

/-- Lower-overlap (`j < k`) half of the central-row off-band binomial sum. -/
private theorem central_row_off_band_low_le {n a : ℕ} {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16) (hn_pos : (0 : ℝ) < n)
    (han : a ≤ n)
    (ha_lb : (1 / 2 - η / 4) * (n : ℝ) ≤ a)
    (ha_ub : (a : ℝ) ≤ (1 / 2 + η / 4) * (n : ℝ)) :
    let lo := ⌈(1 / 2 - η / 4) * (n : ℝ)⌉₊
    let hi := ⌊(1 / 2 + η / 4) * (n : ℝ)⌋₊
    let k := ⌈(η / 2) * (n : ℝ)⌉₊
    (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ j < k then a.choose j * (n - a).choose b else 0) ≤
    (∑ j ∈ range (⌊4 * η * (a : ℝ)⌋₊ + 1), a.choose j) *
      (∑ c ∈ range (⌊4 * η * ((n - a : ℕ) : ℝ)⌋₊ + 1), (n - a).choose c) := by
  intro lo hi k
  have ha_ge_qtr : (n : ℝ) / 4 ≤ a := by nlinarith
  have hna_ge_qtr : (n : ℝ) / 4 ≤ ((n - a : ℕ) : ℝ) := by rw [Nat.cast_sub han]; nlinarith
  have hrefl :
      (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if lo ≤ j + b ∧ j + b ≤ hi ∧ j < k then a.choose j * (n - a).choose b else 0) =
      ∑ j ∈ range (a + 1), ∑ c ∈ range (n - a + 1),
        if lo ≤ j + (n - a - c) ∧ j + (n - a - c) ≤ hi ∧ j < k
        then a.choose j * (n - a).choose c else 0 := by
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_range_succ_reflect (fun b =>
      if lo ≤ j + b ∧ j + b ≤ hi ∧ j < k then a.choose j * (n - a).choose b else 0) (n - a)]
    refine sum_congr rfl fun c hc => ?_
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hc))]
  rw [hrefl]
  refine double_sum_ite_le_prod_choose
    (fun j c => lo ≤ j + (n - a - c) ∧ j + (n - a - c) ≤ hi ∧ j < k) fun j _ c hcle h => ?_
  have hj_lt : (j : ℝ) < (η / 2) * n := by
    by_contra! hge
    exact Nat.not_le_of_gt h.2.2 (Nat.ceil_le.mpr hge)
  have hjb_lb : (1 / 2 - η / 4) * (n : ℝ) ≤ ((j + (n - a - c) : ℕ) : ℝ) := Nat.ceil_le.mp h.1
  rw [Nat.cast_add, Nat.cast_sub hcle, Nat.cast_sub han] at hjb_lb
  exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by nlinarith),
    (Nat.le_floor_iff (by positivity)).mpr (by nlinarith)⟩

/-- Upper-overlap (`k + t ≤ j`) half of the central-row off-band binomial sum. -/
private theorem central_row_off_band_high_le {n a : ℕ} {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16) (hn : 4 / η ≤ (n : ℝ))
    (han : a ≤ n)
    (ha_lb : (1 / 2 - η / 4) * (n : ℝ) ≤ a)
    (ha_ub : (a : ℝ) ≤ (1 / 2 + η / 4) * (n : ℝ)) :
    let lo := ⌈(1 / 2 - η / 4) * (n : ℝ)⌉₊
    let hi := ⌊(1 / 2 + η / 4) * (n : ℝ)⌋₊
    let k := ⌈(η / 2) * (n : ℝ)⌉₊
    let t := ⌊(1 / 2 - η) * (n : ℝ)⌋₊
    (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ k + t ≤ j then a.choose j * (n - a).choose b else 0) ≤
    (∑ j ∈ range (⌊4 * η * (a : ℝ)⌋₊ + 1), a.choose j) *
      (∑ b ∈ range (⌊4 * η * ((n - a : ℕ) : ℝ)⌋₊ + 1), (n - a).choose b) := by
  intro lo hi k t
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have h1_le_ηn : 4 ≤ η * (n : ℝ) := (div_le_iff₀' hη_pos).mp hn
  have ha_ge_qtr : (n : ℝ) / 4 ≤ a := by nlinarith
  have hna_ge_qtr : (n : ℝ) / 4 ≤ ((n - a : ℕ) : ℝ) := by rw [Nat.cast_sub han]; nlinarith
  have hkt_lb : (1 / 2 - 3 * η / 4) * (n : ℝ) ≤ ((k + t : ℕ) : ℝ) := by
    have hk_lb : (η / 2) * (n : ℝ) ≤ k := Nat.le_ceil _
    have ht_lb : (1 / 2 - η) * (n : ℝ) - 1 ≤ t := (Nat.sub_one_lt_floor _).le
    rw [Nat.cast_add]
    nlinarith
  have hrefl :
      (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if lo ≤ j + b ∧ j + b ≤ hi ∧ k + t ≤ j then a.choose j * (n - a).choose b else 0) =
      ∑ j' ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if lo ≤ (a - j') + b ∧ (a - j') + b ≤ hi ∧ k + t ≤ a - j'
        then a.choose j' * (n - a).choose b else 0 := by
    rw [← sum_range_succ_reflect (fun j => ∑ b ∈ range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ k + t ≤ j then a.choose j * (n - a).choose b else 0) a]
    refine sum_congr rfl fun j' hj' => sum_congr rfl fun b _ => ?_
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hj'))]
  rw [hrefl]
  refine double_sum_ite_le_prod_choose
    (fun j' b => lo ≤ (a - j') + b ∧ (a - j') + b ≤ hi ∧ k + t ≤ a - j') fun j' hj'a b _ h => ?_
  have haj_lb : (1 / 2 - 3 * η / 4) * (n : ℝ) ≤ ((a - j' : ℕ) : ℝ) :=
    hkt_lb.trans (Nat.cast_le.mpr h.2.2)
  have hjb_ub : (((a - j') + b : ℕ) : ℝ) ≤ (1 / 2 + η / 4) * (n : ℝ) :=
    (Nat.le_floor_iff (by positivity)).mp h.2.1
  rw [Nat.cast_add] at hjb_ub
  rw [Nat.cast_sub hj'a] at haj_lb hjb_ub
  exact ⟨(Nat.le_floor_iff (by positivity)).mpr (by nlinarith),
    (Nat.le_floor_iff (by positivity)).mpr (by nlinarith)⟩

/-- Uniform entropy bound on each central row's off-band binomial sum: when `0 < η ≤ 1 / 16`,
`δ = η / 4`, and `4 / η ≤ n`, every central row weight `a ∈ [lo, hi]` has off-band sum at most
`2 * exp (n * binEntropy (4 * η))`. -/
private theorem central_row_off_band_sum_le {n a : ℕ} {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16) (hn : 4 / η ≤ (n : ℝ))
    (han : a ≤ n)
    (hlo_a : ⌈(1 / 2 - η / 4) * (n : ℝ)⌉₊ ≤ a)
    (ha_hi : a ≤ ⌊(1 / 2 + η / 4) * (n : ℝ)⌋₊) :
    let lo := ⌈(1 / 2 - η / 4) * (n : ℝ)⌉₊
    let hi := ⌊(1 / 2 + η / 4) * (n : ℝ)⌋₊
    let k := ⌈(η / 2) * (n : ℝ)⌉₊
    let t := ⌊(1 / 2 - η) * (n : ℝ)⌋₊
    ((∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
      then a.choose j * (n - a).choose b else 0 : ℕ) : ℝ) ≤
      2 * exp ((n : ℝ) * binEntropy (4 * η)) := by
  intro lo hi k t
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have ha_lb : (1 / 2 - η / 4) * (n : ℝ) ≤ a := Nat.ceil_le.mp hlo_a
  have ha_ub : (a : ℝ) ≤ (1 / 2 + η / 4) * (n : ℝ) := (Nat.le_floor_iff (by positivity)).mp ha_hi
  let rA := ⌊4 * η * (a : ℝ)⌋₊
  let rB := ⌊4 * η * ((n - a : ℕ) : ℝ)⌋₊
  let prodCap : ℕ :=
    (∑ j ∈ range (rA + 1), a.choose j) * (∑ c ∈ range (rB + 1), (n - a).choose c)
  have hS1 := central_row_off_band_low_le hη_pos hη_le hn_pos han ha_lb ha_ub
  have hS2 := central_row_off_band_high_le hη_pos hη_le hn han ha_lb ha_ub
  have hsplit : (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
      then a.choose j * (n - a).choose b else 0) ≤ 2 * prodCap := by
    have hadd : (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
        then a.choose j * (n - a).choose b else 0) ≤
        (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
          if lo ≤ j + b ∧ j + b ≤ hi ∧ j < k then a.choose j * (n - a).choose b else 0) +
        (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
          if lo ≤ j + b ∧ j + b ≤ hi ∧ k + t ≤ j then a.choose j * (n - a).choose b else 0) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun b _ => ?_
      by_cases hlo : lo ≤ j + b <;> by_cases hhi : j + b ≤ hi <;>
        by_cases h1 : j < k <;> by_cases h2 : k + t ≤ j <;> simp [hlo, hhi, h1, h2]
    exact hadd.trans ((Nat.add_le_add hS1 hS2).trans_eq (two_mul prodCap).symm)
  have hentA := Cslib.sum_choose_le_exp_mul_binEntropy (n := a) (r := rA)
    (by positivity) (by linarith) (Nat.floor_le (by positivity))
  have hentB := Cslib.sum_choose_le_exp_mul_binEntropy (n := n - a) (r := rB)
    (by positivity) (by linarith) (Nat.floor_le (by positivity))
  have hprodR : (prodCap : ℝ) ≤ exp ((n : ℝ) * binEntropy (4 * η)) := by
    dsimp only [prodCap]
    rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_sum]
    calc (∑ j ∈ range (rA + 1), (a.choose j : ℝ)) *
            (∑ c ∈ range (rB + 1), ((n - a).choose c : ℝ))
        ≤ exp ((a : ℝ) * binEntropy (4 * η)) * exp (((n - a : ℕ) : ℝ) * binEntropy (4 * η)) :=
          mul_le_mul hentA hentB (by positivity) (exp_pos _).le
      _ = exp ((a : ℝ) * binEntropy (4 * η) + ((n - a : ℕ) : ℝ) * binEntropy (4 * η)) :=
          (exp_add _ _).symm
      _ = exp ((n : ℝ) * binEntropy (4 * η)) := by rw [Nat.cast_sub han]; ring_nf
  have hcast : ((∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
      then a.choose j * (n - a).choose b else 0 : ℕ) : ℝ) ≤ 2 * (prodCap : ℝ) := by
    exact_mod_cast hsplit
  linarith

private theorem edits_floor_le_two_rpow {ε η : ℝ} {n : ℕ}
    (hε_pos : 0 < ε) (hent_bound : binEntropy (4 * η) ≤ (ε / 2) * log 2)
    (hn_2ε : 2 / ε ≤ (n : ℝ)) :
    (⌊2 * exp ((n : ℝ) * binEntropy (4 * η))⌋₊ : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) := by
  have h1 : (⌊2 * exp ((n : ℝ) * binEntropy (4 * η))⌋₊ : ℝ) ≤
      2 * exp ((n : ℝ) * binEntropy (4 * η)) := Nat.floor_le (by positivity)
  have h2 : exp ((n : ℝ) * binEntropy (4 * η)) ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos two_pos]
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hent_bound (Nat.cast_nonneg n)])
  have h1_le_exp : (1 : ℝ) ≤ (ε / 2) * (n : ℝ) := by
    have := (div_le_iff₀' hε_pos).mp hn_2ε
    linarith
  have htwo_le : (2 : ℝ) ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two h1_le_exp
  calc (⌊2 * exp ((n : ℝ) * binEntropy (4 * η))⌋₊ : ℝ)
      ≤ 2 * (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := h1.trans (by linarith)
    _ ≤ (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) * (2 : ℝ) ^ ((ε / 2) * (n : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ (ε * (n : ℝ)) := by
        rw [← Real.rpow_add two_pos]
        ring_nf

private theorem four_div_le_of_log5_div_sq {η : ℝ} {n : ℕ}
    (hη_pos : 0 < η) (hη_le16 : η ≤ 1 / 16) (hn_log5 : 16 * log 5 / η ^ 2 ≤ (n : ℝ)) :
    4 / η ≤ (n : ℝ) := by
  have hexp1 : exp 1 < 5 := by
    have hsq : Real.sqrt (exp 1) ^ 2 ≤ 2 ^ 2 := by
      gcongr
      exact sqrt_exp_one_le_two
    rw [Real.sq_sqrt (exp_pos 1).le] at hsq
    linarith
  have hlog5 : (1 : ℝ) < log 5 := (lt_log_iff_exp_lt (by norm_num)).mpr hexp1
  calc 4 / η = (4 * η) / η ^ 2 := by
        field_simp [hη_pos.ne']
    _ ≤ 16 * log 5 / η ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg η)
    _ ≤ (n : ℝ) := hn_log5

private theorem derived_bounds_of_binEntropy_le {ε η : ℝ} {n : ℕ}
    (hη_pos : 0 < η) (hη_le16 : η ≤ 1 / 16)
    (hent_bound : binEntropy (4 * η) ≤ (ε / 2) * log 2)
    (hn_log5 : 16 * log 5 / η ^ 2 ≤ (n : ℝ)) :
    0 < ε ∧ 4 / η ≤ (n : ℝ) ∧ 2 / ε ≤ (n : ℝ) := by
  have hn_4η : 4 / η ≤ (n : ℝ) := four_div_le_of_log5_div_sq hη_pos hη_le16 hn_log5
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  have h4η_pos : 0 < 4 * η := by positivity
  have hterm2_nonneg : 0 ≤ negMulLog (1 - 4 * η) :=
    negMulLog_nonneg (by linarith) (by linarith)
  have hlog_ge : 2 * log 2 ≤ -log (4 * η) := by
    have h4_le : (2 : ℝ) ^ 2 ≤ (4 * η)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) h4η_pos]
      linarith
    have h := log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 2) h4_le
    rw [log_pow, log_inv] at h
    simpa only [Nat.cast_ofNat] using h
  have hbin_ge : 8 * η * log 2 ≤ binEntropy (4 * η) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]
    nlinarith
  have h16η_le_ε : 16 * η ≤ ε := by nlinarith
  have hε_pos : 0 < ε := by linarith
  have hn_2ε : 2 / ε ≤ (n : ℝ) := by
    calc 2 / ε ≤ 2 / (16 * η) := by gcongr
      _ ≤ 4 / η := by
          rw [div_le_div_iff₀ (by positivity) hη_pos]
          linarith
      _ ≤ (n : ℝ) := hn_4η
  exact ⟨hε_pos, hn_4η, hn_2ε⟩

private theorem rank_cutoff_le_two_rpow {η : ℝ} {n : ℕ}
    (hη_pos : 0 < η) (hη_le16 : η ≤ 1 / 16)
    (hn_log5 : 16 * log 5 / η ^ 2 ≤ (n : ℝ)) :
    let δ : ℝ := η / 4
    let lo := ⌈(1 / 2 - δ) * (n : ℝ)⌉₊
    let hi := ⌊(1 / 2 + δ) * (n : ℝ)⌋₊
    let t := ⌊(1 / 2 - η) * (n : ℝ)⌋₊
    let bad := ∑ a ∈ range (n + 1), if lo ≤ a ∧ a ≤ hi then 0 else n.choose a
    (((∑ j : Fin t, n.choose j) + 2 * bad : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((1 - δ ^ 2 / log 2) * (n : ℝ)) := by
  intro δ lo hi t bad
  have hn1 : 1 ≤ n := by
    have hn_4η := four_div_le_of_log5_div_sq hη_pos hη_le16 hn_log5
    have h4 : (4 : ℝ) ≤ 4 / η := (le_div_iff₀ hη_pos).mpr (by linarith)
    exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  have hδ_pos : 0 < δ := by positivity
  have ht_ub : (t : ℝ) ≤ (1 / 2 - δ) * (n : ℝ) := by
    have hfl : (t : ℝ) ≤ (1 / 2 - η) * (n : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - η) (Nat.cast_nonneg n))
    have hδ_le : δ ≤ η := by
      dsimp only [δ]
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hr1 := sum_choose_fin_le_two_pow_mul_exp hn1 hδ_pos.le ht_ub
  have hr2 := sum_bad_choose_le_two_mul_two_pow_mul_exp hn1 hδ_pos.le
  have hr_sum : (((∑ j : Fin t, n.choose j) + 2 * bad : ℕ) : ℝ) ≤
      5 * (2 : ℝ) ^ n * exp (-2 * δ ^ 2 * (n : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hlog5_le : log 5 ≤ δ ^ 2 * (n : ℝ) := by
    have hmul : 16 * log 5 ≤ η ^ 2 * (n : ℝ) :=
      (div_le_iff₀' (by positivity : 0 < η ^ 2)).mp hn_log5
    dsimp only [δ]
    linarith
  have h5_le : (5 : ℝ) ≤ exp (δ ^ 2 * (n : ℝ)) := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 5)]
    exact exp_le_exp.mpr hlog5_le
  have hexp_eq : (2 : ℝ) ^ n * exp (-δ ^ 2 * (n : ℝ)) =
      (2 : ℝ) ^ ((1 - δ ^ 2 / log 2) * (n : ℝ)) := by
    rw [← Real.rpow_natCast 2 n, Real.rpow_def_of_pos two_pos, ← exp_add,
      Real.rpow_def_of_pos two_pos]
    congr 1
    field_simp [hlog2_pos.ne']
    ring
  calc (((∑ j : Fin t, n.choose j) + 2 * bad : ℕ) : ℝ)
      ≤ 5 * ((2 : ℝ) ^ n * exp (-2 * δ ^ 2 * (n : ℝ))) := by linarith
    _ ≤ exp (δ ^ 2 * (n : ℝ)) * ((2 : ℝ) ^ n * exp (-2 * δ ^ 2 * (n : ℝ))) := by gcongr
    _ = (2 : ℝ) ^ n * (exp (δ ^ 2 * (n : ℝ)) * exp (-2 * δ ^ 2 * (n : ℝ))) := by ring
    _ = (2 : ℝ) ^ n * exp (-δ ^ 2 * (n : ℝ)) := by
        rw [← exp_add]
        congr 2
        ring
    _ = (2 : ℝ) ^ ((1 - δ ^ 2 / log 2) * (n : ℝ)) := hexp_eq

/-- Finite-threshold parametric per-row low-rank approximation for `Matrix.sylvesterHadamard`
[AlmanWilliams2017]: given `0 < η ≤ 1 / 16` and `ε` satisfying
`binEntropy (4 * η) ≤ (ε / 2) * log 2`, for every dimension `n` with `16 * log 5 / η ^ 2 ≤ n`,
there exists `B` of rank at most `2 ^ ((1 - ((η / 4) ^ 2 / log 2)) * n)` differing from
`Matrix.sylvesterHadamard K n` in at most `2 ^ (ε * n)` entries in every row, yielding rigidity
at most `⌊2 ^ ((1 + ε) * n)⌋₊`. -/
theorem exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le
    (K : Type*) [Field K] {ε η : ℝ}
    (hη_pos : 0 < η) (hη_le16 : η ≤ 1 / 16)
    (hent_bound : binEntropy (4 * η) ≤ (ε / 2) * log 2)
    {n : ℕ} (hn_log5 : 16 * log 5 / η ^ 2 ≤ (n : ℝ)) :
    let c := (η / 4) ^ 2 / log 2
    (sylvesterHadamard K n).rigidity ⌊(2 : ℝ) ^ ((1 - c) * (n : ℝ))⌋₊ ≤
      ⌊(2 : ℝ) ^ ((1 + ε) * (n : ℝ))⌋₊ ∧
    ∃ B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K,
      (B.rank : ℝ) ≤ (2 : ℝ) ^ ((1 - c) * (n : ℝ)) ∧
      ∀ x : Fin (2 ^ n),
        (({y | sylvesterHadamard K n x y ≠ B x y} : Set (Fin (2 ^ n))).ncard : ℝ) ≤
          (2 : ℝ) ^ (ε * (n : ℝ)) := by
  dsimp only
  obtain ⟨hε_pos, hn_4η, hn_2ε⟩ :=
    derived_bounds_of_binEntropy_le hη_pos hη_le16 hent_bound hn_log5
  set δ : ℝ := η / 4
  set c : ℝ := δ ^ 2 / log 2
  set lo := ⌈(1 / 2 - δ) * (n : ℝ)⌉₊
  set hi := ⌊(1 / 2 + δ) * (n : ℝ)⌋₊
  set k := ⌈(η / 2) * (n : ℝ)⌉₊
  set t := ⌊(1 / 2 - η) * (n : ℝ)⌋₊
  set edits := ⌊2 * exp ((n : ℝ) * binEntropy (4 * η))⌋₊
  have hrow : ∀ a ≤ n, lo ≤ a → a ≤ hi →
      (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
        then a.choose j * (n - a).choose b else 0) ≤ edits := fun a han hloa hahi =>
    Nat.le_floor (central_row_off_band_sum_le hη_pos hη_le16 hn_4η han hloa hahi)
  obtain ⟨hrig_raw, B, hBrank, hBrows⟩ :=
    exists_rank_le_sylvesterHadamard_row_edits_le_of_row_sum_le K n lo hi k t edits hrow
  have hedits_le : (edits : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
    edits_floor_le_two_rpow hε_pos hent_bound hn_2ε
  have hr_le := rank_cutoff_le_two_rpow hη_pos hη_le16 hn_log5
  have hrig_final :
      (sylvesterHadamard K n).rigidity ⌊(2 : ℝ) ^ ((1 - c) * (n : ℝ))⌋₊ ≤
        ⌊(2 : ℝ) ^ ((1 + ε) * (n : ℝ))⌋₊ := by
    refine (((sylvesterHadamard K n).rigidity_antitone (Nat.le_floor hr_le)).trans hrig_raw).trans
      (Nat.le_floor ?_)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc (2 : ℝ) ^ n * (edits : ℝ)
        ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (ε * (n : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ ((n : ℝ) + ε * (n : ℝ)) := by
          rw [← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]
      _ = (2 : ℝ) ^ ((1 + ε) * (n : ℝ)) := by ring_nf
  refine ⟨hrig_final, B, ?_, fun x => ?_⟩
  · exact (by exact_mod_cast hBrank : (B.rank : ℝ) ≤ _).trans hr_le
  · exact (by exact_mod_cast hBrows x : _ ≤ (edits : ℝ)).trans hedits_le

/-- **Per-row low-rank approximation of Sylvester–Hadamard matrices** (qualitative form after
[AlmanWilliams2017]): over **every** field `K` (of arbitrary characteristic) and for **every**
`0 < ε`, eventually for all `n : ℕ`, there exists `B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K` of
rank at most `(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)` that differs from
`Matrix.sylvesterHadamard K n` in at most `(2 : ℝ) ^ (ε * n)` entries in **every** row, while
bounding `(sylvesterHadamard K n).rigidity ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)⌋₊ ≤
  ⌊(2 : ℝ) ^ ((1 + ε) * n)⌋₊`. Note that `almanWilliamsRankDrop ε` scales as `Θ(ε⁴)` rather than
the paper's `Θ(ε² / log (1 / ε))`. -/
theorem eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow
    (K : Type*) [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (sylvesterHadamard K n).rigidity ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)⌋₊ ≤
        ⌊(2 : ℝ) ^ ((1 + ε) * n)⌋₊ ∧
      ∃ B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K,
        (B.rank : ℝ) ≤ (2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n) ∧
        ∀ x : Fin (2 ^ n),
          (({y | sylvesterHadamard K n x y ≠ B x y} : Set (Fin (2 ^ n))).ncard : ℝ) ≤
            (2 : ℝ) ^ (ε * n) := by
  set ε₀ : ℝ := min ε 1
  have hε₀_pos : 0 < ε₀ := lt_min hε zero_lt_one
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hlog2_pos : 0 < log 2 := log_pos one_lt_two
  set η : ℝ := min (1 / 16 : ℝ) ((ε₀ * log 2 / 16) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le16 : η ≤ 1 / 16 := min_le_left _ _
  have hη_le_sq : η ≤ (ε₀ * log 2 / 16) ^ 2 := min_le_right _ _
  have hent_bound : binEntropy (4 * η) ≤ (ε / 2) * log 2 := by
    have hb := binEntropy_le_four_mul_sqrt (y := 4 * η) (by positivity) (by linarith)
    have hsqrt : Real.sqrt (4 * η) ≤ ε₀ * log 2 / 8 := by
      have h4 : 4 * η ≤ (ε₀ * log 2 / 8) ^ 2 := by
        calc 4 * η ≤ 4 * ((ε₀ * log 2 / 16) ^ 2) := by linarith
          _ = (ε₀ * log 2 / 8) ^ 2 := by ring
      exact (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq (by positivity))
    nlinarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (16 * log 5 / η ^ 2)
  refine eventually_atTop.mpr ⟨N₁, fun n hn => ?_⟩
  have hn_gt : 16 * log 5 / η ^ 2 < n := lt_of_lt_of_le hN₁ (by exact_mod_cast hn)
  exact exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le K hη_pos hη_le16
    hent_bound hn_gt.le

/-- **Rigidity upper bound for Sylvester–Hadamard matrices** (qualitative form after
[AlmanWilliams2017]): over **every** field `K` and for **every** `0 < ε`, eventually for all
`n : ℕ`, `((sylvesterHadamard K n).rigidity ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)⌋₊ : ℝ)
  ≤ (2 : ℝ) ^ ((1 + ε) * n)` (with `almanWilliamsRankDrop ε = Θ(ε⁴)` rather than
`Θ(ε² / log (1 / ε))`). -/
theorem eventually_rigidity_sylvesterHadamard_le_rpow
    (K : Type*) [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((sylvesterHadamard K n).rigidity
        ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * n) := by
  refine (eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow K hε).mono fun n hn => ?_
  exact (by exact_mod_cast hn.1 : _ ≤ (⌊(2 : ℝ) ^ ((1 + ε) * n)⌋₊ : ℝ)).trans
    (Nat.floor_le (by positivity))

/-- **Failure of Valiant's `(δ N, N ^ (1 + ε))`-rigidity on Sylvester–Hadamard matrices:**
over **every** field `K` and for **every** `0 < δ` and `0 < ε`, eventually for all `n : ℕ`,
`((sylvesterHadamard K n).rigidity ⌊δ * (2 ^ n : ℝ)⌋₊ : ℝ) < (2 : ℝ) ^ ((1 + ε) * n)`. -/
theorem eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow
    (K : Type*) [Field K] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((sylvesterHadamard K n).rigidity ⌊δ * (2 ^ n : ℝ)⌋₊ : ℝ) < (2 : ℝ) ^ ((1 + ε) * n) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hc_pos : 0 < almanWilliamsRankDrop (ε / 2) := almanWilliamsRankDrop_pos hε2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (-Real.logb 2 δ / almanWilliamsRankDrop (ε / 2)))
  filter_upwards [eventually_rigidity_sylvesterHadamard_le_rpow K hε2,
    eventually_ge_atTop N₀] with n haw hn
  have hn_gt : max 1 (-Real.logb 2 δ / almanWilliamsRankDrop (ε / 2)) < n :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast hn)
  have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have hlog_lt : -Real.logb 2 δ < almanWilliamsRankDrop (ε / 2) * n :=
    (div_lt_iff₀' hc_pos).mp (lt_of_le_of_lt (le_max_right _ _) hn_gt)
  have hr_le : ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop (ε / 2)) * n)⌋₊ ≤ ⌊δ * (2 ^ n : ℝ)⌋₊ := by
    refine Nat.floor_mono ?_
    have hδ_rpow : δ = (2 : ℝ) ^ (Real.logb 2 δ) :=
      (Real.rpow_logb two_pos (by norm_num) hδ).symm
    rw [hδ_rpow, ← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hmon : ((sylvesterHadamard K n).rigidity ⌊δ * (2 ^ n : ℝ)⌋₊ : ℝ) ≤
      ((sylvesterHadamard K n).rigidity
        ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop (ε / 2)) * n)⌋₊ : ℝ) :=
    Nat.cast_le.mpr ((sylvesterHadamard K n).rigidity_antitone hr_le)
  have hstrict : (2 : ℝ) ^ ((1 + ε / 2) * n) < (2 : ℝ) ^ ((1 + ε) * n) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
  exact hmon.trans_lt (haw.trans_lt hstrict)

private theorem one_div_two_mul_le_nat_div {m d : ℕ} (hd : 0 < d) (hm : 2 * (d : ℝ) < (m : ℝ)) :
    (1 : ℝ) / (2 * (d : ℝ)) * (m : ℝ) ≤ ((m / d : ℕ) : ℝ) := by
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
  cast_nlinarith [Nat.div_add_mod m d, Nat.mod_lt m hd, hd]

/-- **Eventual refutation of Valiant's log-depth rigidity hypothesis on Sylvester–Hadamard:**
for all positive integer parameters `k, e` and **every** field `K`, eventually for all `n : ℕ`,
`(sylvesterHadamard K n).rigidity (2 ^ n / e) < 2 ^ n * 2 ^ (Nat.log 2 (2 ^ n) / k)` (directly
negating the rigidity premise of `Cslib.Circuits.Circuit.Computes.mul_log_log_lt_size`). -/
theorem eventually_rigidity_sylvesterHadamard_div_lt
    (K : Type*) [Field K] {k e : ℕ} (hk : 0 < k) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      (sylvesterHadamard K n).rigidity (2 ^ n / e) < 2 ^ n * 2 ^ (Nat.log 2 (2 ^ n) / k) := by
  have hδ : (0 : ℝ) < 1 / (2 * (e : ℝ)) := by positivity
  have hε : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (2 * (e : ℝ)) (2 * (k : ℝ)))
  filter_upwards [eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow K hδ hε,
    eventually_ge_atTop N₁] with n hrig hn
  have hn_gt : max (2 * (e : ℝ)) (2 * (k : ℝ)) < n := lt_of_lt_of_le hN₁ (by exact_mod_cast hn)
  have h2e_lt : 2 * (e : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn_gt
  have h2k_lt : 2 * (k : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn_gt
  have h2n_gt : 2 * (e : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
    have hn_le_2n : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    linarith
  have hdiv_ge : ⌊1 / (2 * (e : ℝ)) * (2 ^ n : ℝ)⌋₊ ≤ 2 ^ n / e := by
    have hlt := one_div_two_mul_le_nat_div he h2n_gt
    rw [Nat.cast_pow, Nat.cast_ofNat] at hlt
    exact_mod_cast (Nat.floor_le (by positivity)).trans hlt
  have hmon := (sylvesterHadamard K n).rigidity_antitone hdiv_ge
  rw [Nat.log_pow one_lt_two n]
  have hnk_ge := one_div_two_mul_le_nat_div hk h2k_lt
  have hrhs_ge : (2 : ℝ) ^ ((1 + 1 / (2 * (k : ℝ))) * n) ≤ ((2 ^ n * 2 ^ (n / k) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 (n / k), ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hltR : ((sylvesterHadamard K n).rigidity (2 ^ n / e) : ℝ) <
      ((2 ^ n * 2 ^ (n / k) : ℕ) : ℝ) :=
    (by exact_mod_cast hmon : _ ≤ _).trans_lt (hrig.trans_le hrhs_ge)
  exact_mod_cast hltR

end Matrix
