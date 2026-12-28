/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.Noise
import CslibFrontier.Foundations.BooleanAnalysis.Polarization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-1 weight of nonnegative functions via positivity of `T_ρ`

This module formalizes [O'Donnell, Exercise 2.57][ODonnell2014], bounding the degree-1 Fourier
coefficients of nonnegative and `{0, 1}`-valued Boolean-cube functions using the positivity of the
noise operator `T_ρ`, and deducing a degree-2 weight bound and the `I[f] ≥ 3 - o(1)` /
`MaxInf[f] ≥ 3 / n - o(1 / n)` lower bounds for unbiased Boolean functions:

* **Part (a)** (`BitString.mul_sum_abs_fourierCoeff_singleton_le_expect_add_sum`): for any
  `g : (ι → Bool) → ℝ` with `g ≥ 0` and `ρ ∈ [0, 1]`,
  `ρ ∑_j |ĝ(j)| ≤ 𝔼[g] + ∑_{k=2}^{|ι|} ρ^k ‖g^{=k}‖_∞`.
* **Part (b)** (`BitString.abs_levelPart_le_sqrt_expect_mul_choose`,
  `BitString.sup'_abs_levelPart_le_sqrt_expect_mul_choose`,
  `BitString.mul_sum_abs_fourierCoeff_singleton_le_expect_add_two_mul`): for `{0, 1}`-valued `g`,
  `‖g^{=k}‖_∞ ≤ √(𝔼[g] · C(|ι|, k))`, and for `0 ≤ ρ ≤ 1 / (2 √|ι|)`,
  `ρ ∑_j |ĝ(j)| ≤ 𝔼[g] + 2 ρ^2 √(𝔼[g]) |ι|`.
* **Part (c)** (`BitString.abs_fourierCoeff_singleton_le_expect`,
  `BitString.sum_abs_fourierCoeff_singleton_le_of_zero_one`,
  `BitString.levelWeight_one_le_of_zero_one`): for `{0, 1}`-valued `g` with `𝔼[g] ≤ 1/4`,
  `∑_j |ĝ(j)| ≤ 2 √2 · 𝔼[g]^{3/4} √|ι|` and `W^1[g] ≤ 2 √2 · 𝔼[g]^{7/4} √|ι|` (the latter also
  holds unconditionally for all `{0, 1}`-valued `g`,
  `BitString.levelWeight_one_le_of_zero_one_unconditional`).
* **Part (d)** (`BitString.levelWeight_two_signVal_le_of_monotone`): for monotone Boolean `f` with
  `∀ i, Inf_i[f] ≤ δ`, `W^2[f] ≤ √2 · δ^{3/4} · I[f] · √|ι|`.
* **Part (e)** (`BitString.three_div_le_totalInfluence_of_monotone_of_expect_eq_zero`,
  `BitString.three_div_le_totalInfluence_of_expect_eq_zero`,
  `BitString.eventually_three_sub_le_totalInfluence_of_expect_eq_zero`,
  `BitString.exists_three_div_le_influence_of_expect_eq_zero`,
  `BitString.eventually_exists_three_sub_div_le_influence_of_expect_eq_zero`): using
  monotonization (`Polarization.monotonizeBool`, Exercise 2.52) to remove the monotonicity
  hypothesis, every unbiased Boolean function `f` with `∀ i, Inf_i[f] ≤ δ` satisfies
  `3 / (1 + 2 δ + √2 δ^{3/4} √|ι|) ≤ I[f]`; consequently `MaxInf[f] ≤ o(n^{-2/3})` implies
  `I[f] ≥ 3 - o(1)`, and every unbiased `f` on `n` bits satisfies `MaxInf[f] ≥ 3 / n - o(1 / n)`.

## Main results

* `Cslib.BitString.mul_sum_abs_fourierCoeff_singleton_le_expect_add_sum`: Exercise 2.57(a).
* `Cslib.BitString.abs_levelPart_le_sqrt_expect_mul_choose`,
  `Cslib.BitString.sup'_abs_levelPart_le_sqrt_expect_mul_choose`,
  `Cslib.BitString.mul_sum_abs_fourierCoeff_singleton_le_expect_add_two_mul`: Exercise 2.57(b).
* `Cslib.BitString.abs_fourierCoeff_singleton_le_expect`,
  `Cslib.BitString.sum_abs_fourierCoeff_singleton_le_of_zero_one`,
  `Cslib.BitString.levelWeight_one_le_of_zero_one`: Exercise 2.57(c).
* `Cslib.BitString.levelWeight_two_signVal_le_of_monotone`: Exercise 2.57(d).
* `Cslib.BitString.three_div_le_totalInfluence_of_monotone_of_expect_eq_zero`,
  `Cslib.BitString.three_div_le_totalInfluence_of_expect_eq_zero`,
  `Cslib.BitString.eventually_three_sub_le_totalInfluence_of_expect_eq_zero`,
  `Cslib.BitString.exists_three_div_le_influence_of_expect_eq_zero`,
  `Cslib.BitString.eventually_exists_three_sub_div_le_influence_of_expect_eq_zero`:
  Exercise 2.57(e).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §2.6, Exercise 2.57, p. 67.
-/

public section

namespace Cslib.BitString

open Filter Finset Real Topology
open scoped BigOperators

section PartsABC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem noiseOp_eq_sum_levelPart (ρ : ℝ) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    noiseOp ρ g x = ∑ k ∈ range (Fintype.card ι + 1), ρ ^ k * levelPart k g x := by
  rw [noiseOp_eq_sum]
  have hmaps : ∀ S ∈ (univ : Finset (Finset ι)), #S ∈ range (Fintype.card ι + 1) :=
    fun S _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ S))
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k _ => ?_
  rw [levelPart, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [(mem_filter.1 hS).2, mul_assoc]

private theorem levelPart_zero (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    levelPart 0 g x = 𝔼 y, g y := by
  rw [levelPart, sum_eq_single ∅]
  · simp [fourierCoeff_empty]
  · intro S hS hne
    exfalso
    exact hne (card_eq_zero.1 (mem_filter.1 hS).2)
  · simp

/-- **Exercise 2.57(a)**: for any nonnegative `g : (ι → Bool) → ℝ` and `ρ ∈ [0, 1]`,
`ρ ∑_j |ĝ(j)| ≤ 𝔼[g] + ∑_{k=2}^{|ι|} ρ^k ‖g^{=k}‖_∞` [O'Donnell, Exercise 2.57(a)][ODonnell2014].
-/
theorem mul_sum_abs_fourierCoeff_singleton_le_expect_add_sum {g : (ι → Bool) → ℝ}
    (hg : ∀ x, 0 ≤ g x) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ * ∑ j : ι, |fourierCoeff g {j}| ≤
      (𝔼 x, g x) + ∑ k ∈ Icc 2 (Fintype.card ι),
        ρ ^ k * univ.sup' univ_nonempty fun x => |levelPart k g x| := by
  let x₀ : ι → Bool := fun j => decide (0 ≤ fourierCoeff g {j})
  have h0 : 0 ≤ noiseOp ρ g x₀ := noiseOp_nonneg (by linarith) hρ1 hg x₀
  rw [noiseOp_eq_sum_levelPart] at h0
  have hdeg1 : levelPart 1 g x₀ = -(∑ j : ι, |fourierCoeff g {j}|) := by
    rw [levelPart_one, ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : 0 ≤ fourierCoeff g {j}
    · simp [x₀, hj, signVal, abs_of_nonneg hj]
    · simp [x₀, hj, signVal, abs_of_neg (lt_of_not_ge hj)]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    rw [hcard, Fintype.sum_empty, mul_zero, Icc_eq_empty (by omega), sum_empty, add_zero]
    exact expect_nonneg fun x _ => hg x
  · have hsplit : range (Fintype.card ι + 1) =
        insert 0 (insert 1 (Icc 2 (Fintype.card ι))) := by
      ext k
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hsplit, sum_insert (by simp), sum_insert (by simp), pow_zero, one_mul, pow_one,
      levelPart_zero, hdeg1, mul_neg] at h0
    have htail : ∑ k ∈ Icc 2 (Fintype.card ι), ρ ^ k * levelPart k g x₀ ≤
        ∑ k ∈ Icc 2 (Fintype.card ι),
          ρ ^ k * univ.sup' univ_nonempty fun x => |levelPart k g x| := by
      refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ0 k)
      exact (le_abs_self _).trans (le_sup' (fun x => |levelPart k g x|) (mem_univ x₀))
    linarith

/-- **Exercise 2.57(b), pointwise `L^∞` bound on `g^{=k}`**: for `{0, 1}`-valued `g`,
`|g^{=k}(x)| ≤ √(𝔼[g] · C(|ι|, k))` [O'Donnell, Exercise 2.57(b)][ODonnell2014]. -/
theorem abs_levelPart_le_sqrt_expect_mul_choose {g : (ι → Bool) → ℝ}
    (hg : ∀ x, g x = 0 ∨ g x = 1) (k : ℕ) (x : ι → Bool) :
    |levelPart k g x| ≤ √((𝔼 y, g y) * (Fintype.card ι).choose k) := by
  have hg_sq (y : ι → Bool) : g y ^ 2 = g y := by rcases hg y with h | h <;> simp [h]
  have hWk : levelWeight k g ≤ 𝔼 y, g y := by
    calc levelWeight k g
        ≤ ∑ j ∈ range (Fintype.card ι + 1), levelWeight j g := by
          by_cases hk : k ≤ Fintype.card ι
          · exact single_le_sum (fun j _ => levelWeight_nonneg j g) (mem_range.2 (by omega))
          · rw [levelWeight_eq_zero_of_card_lt (by omega)]
            exact sum_nonneg fun j _ => levelWeight_nonneg j g
      _ = 𝔼 y, g y ^ 2 := sum_levelWeight g
      _ = 𝔼 y, g y := expect_congr rfl fun y _ => hg_sq y
  have hcs : levelPart k g x ^ 2 ≤ ((Fintype.card ι).choose k : ℝ) * levelWeight k g := by
    rw [levelPart, levelWeight]
    have hsq := sq_sum_le_card_mul_sum_sq (s := univ.filter fun S : Finset ι => #S = k)
      (f := fun S => fourierCoeff g S * chi ℝ S x)
    have hcard : #(univ.filter fun S : Finset ι => #S = k) = (Fintype.card ι).choose k := by
      have heq : (univ.filter fun S : Finset ι => #S = k) = powersetCard k (univ : Finset ι) := by
        ext S
        simp [mem_powersetCard]
      rw [heq, card_powersetCard, card_univ]
    rw [hcard] at hsq
    refine hsq.trans_eq ?_
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [mul_pow, sq (chi ℝ S x), chi_mul_self, mul_one]
  have hbound : |levelPart k g x| ^ 2 ≤ (𝔼 y, g y) * (Fintype.card ι).choose k := by
    rw [sq_abs]
    calc levelPart k g x ^ 2
        ≤ ((Fintype.card ι).choose k : ℝ) * levelWeight k g := hcs
      _ ≤ ((Fintype.card ι).choose k : ℝ) * (𝔼 y, g y) :=
          mul_le_mul_of_nonneg_left hWk (Nat.cast_nonneg _)
      _ = (𝔼 y, g y) * (Fintype.card ι).choose k := mul_comm _ _
  exact le_sqrt_of_sq_le hbound

/-- **Exercise 2.57(b), `L^∞` norm bound on `g^{=k}`**: for `{0, 1}`-valued `g`,
`‖g^{=k}‖_∞ ≤ √(𝔼[g] · C(|ι|, k))` [O'Donnell, Exercise 2.57(b)][ODonnell2014]. -/
theorem sup'_abs_levelPart_le_sqrt_expect_mul_choose {g : (ι → Bool) → ℝ}
    (hg : ∀ x, g x = 0 ∨ g x = 1) (k : ℕ) :
    (univ.sup' univ_nonempty fun x => |levelPart k g x|) ≤
      √((𝔼 y, g y) * (Fintype.card ι).choose k) :=
  sup'_le _ _ fun x _ => abs_levelPart_le_sqrt_expect_mul_choose hg k x

private theorem choose_le_pow (n k : ℕ) : n.choose k ≤ n ^ k := by
  have hdesc : n.choose k * k.factorial = n.descFactorial k := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  have hle : n.choose k ≤ n.descFactorial k :=
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)).trans_eq hdesc
  exact hle.trans (Nat.descFactorial_le_pow n k)

private theorem sum_Icc_two_pow_le_two_mul_sq {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ Icc 2 n, r ^ k ≤ 2 * r ^ 2 := by
  have hsub : (1 - r) * ∑ k ∈ Icc 2 n, r ^ k ≤ r ^ 2 := by
    rcases lt_or_ge n 2 with hlt | hge
    · simp [Icc_eq_empty (by omega : ¬2 ≤ n), sq_nonneg]
    · have hshift : ∑ k ∈ Icc 2 n, r ^ k = r ^ 2 * ∑ j ∈ range (n - 1), r ^ j := by
        rw [mul_sum]
        refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Icc] at hk₁ hk₂; omega
        · intro j hj; refine ⟨j + 2, ?_, by omega⟩; simp only [mem_Icc, mem_range] at hj ⊢; omega
        · intro k hk; simp only [mem_Icc] at hk; rw [← pow_add, Nat.add_sub_cancel' hk.1]
      have hprod : (1 - r) * ∑ k ∈ Icc 2 n, r ^ k = r ^ 2 * (1 - r ^ (n - 1)) := by
        calc (1 - r) * ∑ k ∈ Icc 2 n, r ^ k
            = r ^ 2 * ((∑ j ∈ range (n - 1), r ^ j) * (1 - r)) := by rw [hshift]; ring
          _ = r ^ 2 * (1 - r ^ (n - 1)) := by rw [geom_sum_mul_neg]
      have hpow0 : 0 ≤ r ^ (n - 1) := pow_nonneg hr0 _
      nlinarith [sq_nonneg r]
  nlinarith

/-- **Exercise 2.57(b), geometric tail bound**: for `{0, 1}`-valued `g` on `n = |ι| ≥ 1` bits and
`0 ≤ ρ ≤ 1 / (2 √n)`, `ρ ∑_j |ĝ(j)| ≤ 𝔼[g] + 2 ρ^2 √(𝔼[g]) n`
[O'Donnell, Exercise 2.57(b)][ODonnell2014]. -/
theorem mul_sum_abs_fourierCoeff_singleton_le_expect_add_two_mul {g : (ι → Bool) → ℝ}
    (hg : ∀ x, g x = 0 ∨ g x = 1) (hn : 1 ≤ Fintype.card ι) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / (2 * √(Fintype.card ι : ℝ))) :
    ρ * ∑ j : ι, |fourierCoeff g {j}| ≤
      (𝔼 x, g x) + 2 * ρ ^ 2 * √(𝔼 x, g x) * Fintype.card ι := by
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rcases hg x with h | h <;> linarith
  have hδ0 : 0 ≤ 𝔼 x, g x := expect_nonneg fun x _ => hg0 x
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 hn
  have hsqrt1 : 1 ≤ √(Fintype.card ι : ℝ) := by simpa using sqrt_le_sqrt hn1
  have hρ1 : ρ ≤ 1 := hρ.trans (by rw [div_le_one (by positivity)]; linarith)
  have hbase := mul_sum_abs_fourierCoeff_singleton_le_expect_add_sum hg0 hρ0 hρ1
  set r : ℝ := ρ * √(Fintype.card ι : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hρ (sqrt_nonneg (Fintype.card ι : ℝ))
    have hpos : 0 < √(Fintype.card ι : ℝ) := by linarith
    refine this.trans_eq ?_
    field_simp
  have hterm (k : ℕ) : ρ ^ k * (univ.sup' univ_nonempty fun x => |levelPart k g x|) ≤
      √(𝔼 x, g x) * r ^ k := by
    have hsqrt_pow : √((Fintype.card ι : ℝ) ^ k) = √(Fintype.card ι : ℝ) ^ k := by
      rw [← rpow_natCast, sqrt_eq_rpow, ← rpow_mul (Nat.cast_nonneg _), mul_comm,
        rpow_mul (Nat.cast_nonneg _), ← sqrt_eq_rpow, rpow_natCast]
    calc ρ ^ k * (univ.sup' univ_nonempty fun x => |levelPart k g x|)
        ≤ ρ ^ k * √((𝔼 x, g x) * (Fintype.card ι).choose k) :=
          mul_le_mul_of_nonneg_left (sup'_abs_levelPart_le_sqrt_expect_mul_choose hg k)
            (pow_nonneg hρ0 k)
      _ ≤ ρ ^ k * √((𝔼 x, g x) * (Fintype.card ι : ℝ) ^ k) := by
          gcongr
          exact_mod_cast choose_le_pow (Fintype.card ι) k
      _ = √(𝔼 x, g x) * r ^ k := by
          rw [sqrt_mul hδ0, hsqrt_pow, mul_pow]
          ring
  have hgeom := sum_Icc_two_pow_le_two_mul_sq hr0 hr_half (Fintype.card ι)
  have htail : ∑ k ∈ Icc 2 (Fintype.card ι),
      ρ ^ k * (univ.sup' univ_nonempty fun x => |levelPart k g x|) ≤
      2 * ρ ^ 2 * √(𝔼 x, g x) * Fintype.card ι := by
    calc ∑ k ∈ Icc 2 (Fintype.card ι),
          ρ ^ k * (univ.sup' univ_nonempty fun x => |levelPart k g x|)
        ≤ ∑ k ∈ Icc 2 (Fintype.card ι), √(𝔼 x, g x) * r ^ k := sum_le_sum fun k _ => hterm k
      _ = √(𝔼 x, g x) * ∑ k ∈ Icc 2 (Fintype.card ι), r ^ k := (mul_sum _ _ _).symm
      _ ≤ √(𝔼 x, g x) * (2 * r ^ 2) := mul_le_mul_of_nonneg_left hgeom (sqrt_nonneg _)
      _ = 2 * ρ ^ 2 * √(𝔼 x, g x) * Fintype.card ι := by
          simp only [r, mul_pow, sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
          ring
  linarith

/-- **Exercise 2.57(c) hint**: for any nonnegative `g : (ι → Bool) → ℝ`, `|ĝ(j)| ≤ 𝔼[g]`
[O'Donnell, Exercise 2.57(c)][ODonnell2014]. -/
theorem abs_fourierCoeff_singleton_le_expect {g : (ι → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x) (j : ι) :
    |fourierCoeff g {j}| ≤ 𝔼 x, g x := by
  rw [fourierCoeff]
  refine (abs_expect_le _ _).trans ?_
  refine expect_le_expect fun x _ => ?_
  rw [abs_mul, abs_chi, mul_one, abs_of_nonneg (hg x)]

/-- **Exercise 2.57(c), degree-1 `ℓ^1` bound**: for `{0, 1}`-valued `g` with `𝔼[g] ≤ 1/4`,
`∑_j |ĝ(j)| ≤ 2 √2 · (𝔼[g])^{3/4} √|ι|` [O'Donnell, Exercise 2.57(c)][ODonnell2014]. -/
theorem sum_abs_fourierCoeff_singleton_le_of_zero_one {g : (ι → Bool) → ℝ}
    (hg : ∀ x, g x = 0 ∨ g x = 1) (hδ : (𝔼 x, g x) ≤ 1 / 4) :
    ∑ j : ι, |fourierCoeff g {j}| ≤
      2 * √2 * (𝔼 x, g x) ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rcases hg x with h | h <;> linarith
  set δ : ℝ := 𝔼 x, g x
  have hδ0 : 0 ≤ δ := expect_nonneg fun x _ => hg0 x
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hn
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    simp
  rcases hδ0.eq_or_lt with hδz | hδpos
  · have hzero : ∀ j : ι, fourierCoeff g {j} = 0 := fun j => by
      have h : |fourierCoeff g {j}| ≤ δ := abs_fourierCoeff_singleton_le_expect hg0 j
      rw [← hδz] at h
      exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
    simp only [hzero, abs_zero, sum_const_zero]
    positivity
  let ρ : ℝ := δ ^ (1 / 4 : ℝ) / (√2 * √(Fintype.card ι : ℝ))
  have hρ0 : 0 < ρ := by positivity
  have hδ14 : δ ^ (1 / 4 : ℝ) ≤ 1 / √2 := by
    have h1 : δ ^ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 4 : ℝ) :=
      rpow_le_rpow hδ0 hδ (by norm_num)
    refine h1.trans_eq ?_
    have h4 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
    conv_lhs => arg 1; rw [h4]
    rw [← rpow_mul (by norm_num : (0 : ℝ) ≤ 2), show (-2 : ℝ) * (1 / 4 : ℝ) = -(1 / 2 : ℝ) by
      norm_num, rpow_neg (by norm_num), ← sqrt_eq_rpow, one_div]
  have hρ_le : ρ ≤ 1 / (2 * √(Fintype.card ι : ℝ)) := by
    have hpos : 0 < √2 * √(Fintype.card ι : ℝ) := by positivity
    calc ρ = δ ^ (1 / 4 : ℝ) / (√2 * √(Fintype.card ι : ℝ)) := rfl
      _ ≤ (1 / √2) / (√2 * √(Fintype.card ι : ℝ)) := div_le_div_of_nonneg_right hδ14 hpos.le
      _ = 1 / (2 * √(Fintype.card ι : ℝ)) := by
          rw [div_div, ← mul_assoc, mul_self_sqrt (by norm_num)]
  have hmain := mul_sum_abs_fourierCoeff_singleton_le_expect_add_two_mul hg hn hρ0.le hρ_le
  have hsq_term : 2 * ρ ^ 2 * √δ * Fintype.card ι = δ := by
    have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hn
    have hρ2 : ρ ^ 2 = √δ / (2 * Fintype.card ι) := by
      simp only [ρ, div_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_sqrt hn_pos.le]
      rw [← rpow_natCast (δ ^ (1 / 4 : ℝ)) 2, ← rpow_mul hδ0, sqrt_eq_rpow]
      norm_num
    rw [hρ2]
    have hmul : √δ * √δ = δ := mul_self_sqrt hδ0
    field_simp
    linarith
  have hbound : ρ * ∑ j : ι, |fourierCoeff g {j}| ≤ 2 * δ := by linarith
  have hdiv : 2 * δ / ρ = 2 * √2 * δ ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by
    simp only [ρ, div_div_eq_mul_div]
    have hpow : δ / δ ^ (1 / 4 : ℝ) = δ ^ (3 / 4 : ℝ) := by
      rw [show δ / δ ^ (1 / 4 : ℝ) = δ ^ (1 : ℝ) / δ ^ (1 / 4 : ℝ) by rw [rpow_one],
        ← rpow_sub hδpos]
      norm_num
    calc 2 * δ * (√2 * √(Fintype.card ι : ℝ)) / δ ^ (1 / 4 : ℝ)
        = 2 * √2 * (δ / δ ^ (1 / 4 : ℝ)) * √(Fintype.card ι : ℝ) := by ring
      _ = 2 * √2 * δ ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by rw [hpow]
  calc ∑ j : ι, |fourierCoeff g {j}|
      ≤ 2 * δ / ρ := (le_div_iff₀' hρ0).2 hbound
    _ = 2 * √2 * δ ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ) := hdiv

/-- **Exercise 2.57(c), degree-1 Fourier weight bound**: for `{0, 1}`-valued `g` with `𝔼[g] ≤ 1/4`,
`W^1[g] ≤ 2 √2 · (𝔼[g])^{7/4} √|ι|` [O'Donnell, Exercise 2.57(c)][ODonnell2014]. -/
theorem levelWeight_one_le_of_zero_one {g : (ι → Bool) → ℝ} (hg : ∀ x, g x = 0 ∨ g x = 1)
    (hδ : (𝔼 x, g x) ≤ 1 / 4) :
    levelWeight 1 g ≤ 2 * √2 * (𝔼 x, g x) ^ (7 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by
  have hg0 : ∀ x, 0 ≤ g x := fun x => by rcases hg x with h | h <;> linarith
  set δ : ℝ := 𝔼 x, g x
  have hδ0 : 0 ≤ δ := expect_nonneg fun x _ => hg0 x
  have h1 : levelWeight 1 g ≤ δ * ∑ j : ι, |fourierCoeff g {j}| := by
    rw [levelWeight_one, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (abs_fourierCoeff_singleton_le_expect hg0 j) (abs_nonneg _)
  have h2 := mul_le_mul_of_nonneg_left (sum_abs_fourierCoeff_singleton_le_of_zero_one hg hδ) hδ0
  refine (h1.trans h2).trans_eq ?_
  rcases hδ0.eq_or_lt with hδz | hδpos
  · simp [← hδz, zero_rpow (by norm_num : (7 / 4 : ℝ) ≠ 0)]
  · have hmul : δ * δ ^ (3 / 4 : ℝ) = δ ^ (7 / 4 : ℝ) := by
      rw [show δ * δ ^ (3 / 4 : ℝ) = δ ^ (1 : ℝ) * δ ^ (3 / 4 : ℝ) by rw [rpow_one],
        ← rpow_add hδpos]
      norm_num
    calc δ * (2 * √2 * δ ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ))
        = 2 * √2 * (δ * δ ^ (3 / 4 : ℝ)) * √(Fintype.card ι : ℝ) := by ring
      _ = 2 * √2 * δ ^ (7 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by rw [hmul]

/-- Unconditional version of Exercise 2.57(c)'s `W^1` bound for `{0, 1}`-valued functions:
when `𝔼[g] > 1/4` and `|ι| ≥ 1`, `2 √2 · (𝔼[g])^{3/4} √|ι| > 1`, so Parseval `W^1[g] ≤ 𝔼[g]`
already implies `W^1[g] ≤ 2 √2 · (𝔼[g])^{7/4} √|ι|`. -/
theorem levelWeight_one_le_of_zero_one_unconditional {g : (ι → Bool) → ℝ}
    (hg : ∀ x, g x = 0 ∨ g x = 1) :
    levelWeight 1 g ≤ 2 * √2 * (𝔼 x, g x) ^ (7 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by
  rcases le_or_gt (𝔼 x, g x) (1 / 4) with hle | hgt
  · exact levelWeight_one_le_of_zero_one hg hle
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hn
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    simp [levelWeight_one]
  have hδ0 : 0 < 𝔼 x, g x := by linarith
  have hsqrt1 : 1 ≤ √(Fintype.card ι : ℝ) := by
    simpa using sqrt_le_sqrt (Nat.one_le_cast (α := ℝ).2 hn)
  have hW1 : levelWeight 1 g ≤ 𝔼 x, g x := by
    have hg_sq (y : ι → Bool) : g y ^ 2 = g y := by rcases hg y with h | h <;> simp [h]
    calc levelWeight 1 g
        ≤ ∑ k ∈ range (Fintype.card ι + 1), levelWeight k g :=
          single_le_sum (fun k _ => levelWeight_nonneg k g) (mem_range.2 (by omega))
      _ = 𝔼 y, g y ^ 2 := sum_levelWeight g
      _ = 𝔼 y, g y := expect_congr rfl fun y _ => hg_sq y
  have hfac : 1 ≤ 2 * √2 * (𝔼 x, g x) ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by
    have h4 : (1 / 4 : ℝ) ^ (3 / 4 : ℝ) ≤ (𝔼 x, g x) ^ (3 / 4 : ℝ) :=
      rpow_le_rpow (by norm_num) hgt.le (by norm_num)
    have hconst : 2 * √2 * (1 / 4 : ℝ) ^ (3 / 4 : ℝ) = 1 := by
      have h23 : 2 * √2 = (2 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num),
          rpow_one]
      have h14 : (1 / 4 : ℝ) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
        norm_num
      rw [h23, h14, ← rpow_add (by norm_num)]
      norm_num
    calc (1 : ℝ) = (2 * √2 * (1 / 4 : ℝ) ^ (3 / 4 : ℝ)) * 1 := by rw [hconst, one_mul]
      _ ≤ (2 * √2 * (𝔼 x, g x) ^ (3 / 4 : ℝ)) * √(Fintype.card ι : ℝ) := by gcongr
  have hmul : (𝔼 x, g x) * (𝔼 x, g x) ^ (3 / 4 : ℝ) = (𝔼 x, g x) ^ (7 / 4 : ℝ) := by
    rw [show (𝔼 x, g x) * (𝔼 x, g x) ^ (3 / 4 : ℝ) =
        (𝔼 x, g x) ^ (1 : ℝ) * (𝔼 x, g x) ^ (3 / 4 : ℝ) by rw [rpow_one], ← rpow_add hδ0]
    norm_num
  calc levelWeight 1 g
      ≤ 𝔼 x, g x := hW1
    _ ≤ (𝔼 x, g x) * (2 * √2 * (𝔼 x, g x) ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ)) :=
        le_mul_of_one_le_right hδ0.le hfac
    _ = 2 * √2 * ((𝔼 x, g x) * (𝔼 x, g x) ^ (3 / 4 : ℝ)) * √(Fintype.card ι : ℝ) := by ring
    _ = 2 * √2 * (𝔼 x, g x) ^ (7 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by rw [hmul]

end PartsABC

section PartsDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem two_mul_levelWeight_two_eq_sum_levelWeight_one_derivative
    (f : (ι → Bool) → ℝ) :
    2 * levelWeight 2 f = ∑ i : ι, levelWeight 1 (derivative i f) := by
  have hside (i : ι) :
      levelWeight 1 (derivative i f) = ∑ S with #S = 2 ∧ i ∈ S, fourierCoeff f S ^ 2 := by
    rw [levelWeight_one]
    have hsplit : ∑ j : ι, fourierCoeff (derivative i f) {j} ^ 2 =
        ∑ j ∈ univ.erase i, fourierCoeff f {i, j} ^ 2 := by
      rw [← add_sum_erase _ _ (mem_univ i), fourierCoeff_derivative,
        ite_eq_left (mem_singleton_self i), zero_pow two_ne_zero, zero_add]
      refine sum_congr rfl fun j hj => ?_
      rw [fourierCoeff_derivative,
        ite_eq_right (by simpa [ne_comm] using ne_of_mem_erase hj)]
    rw [hsplit]
    refine Finset.sum_bij (fun j _ => ({i, j} : Finset ι)) ?_ ?_ ?_ ?_
    · intro j hj
      have hne : j ≠ i := ne_of_mem_erase hj
      simp [mem_filter, card_pair hne.symm]
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ ≠ i := ne_of_mem_erase hj₁
      have h2 : j₂ ≠ i := ne_of_mem_erase hj₂
      have hm : j₁ ∈ ({i, j₂} : Finset ι) := heq ▸ mem_insert_of_mem (mem_singleton_self j₁)
      simpa [h1] using hm
    · intro S hS
      obtain ⟨hcard, hiS⟩ := (mem_filter.1 hS).2
      have herase : #(S.erase i) = 1 := by rw [card_erase_of_mem hiS, hcard]
      obtain ⟨j, hj⟩ := card_eq_one.1 herase
      have hji : j ≠ i := by
        intro h
        subst h
        have : j ∈ S.erase j := hj ▸ mem_singleton_self j
        exact (mem_erase.1 this).1 rfl
      refine ⟨j, mem_erase.2 ⟨hji, mem_univ j⟩, ?_⟩
      rw [← insert_erase hiS, hj]
    · intro _ _; rfl
  simp_rw [hside, sum_filter]
  rw [sum_comm, levelWeight, mul_sum, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases hS : #S = 2
  · simp [hS, sum_ite_mem]
  · simp [hS]

omit [Fintype ι] in
private theorem derivative_signVal_zero_or_one {f : (ι → Bool) → Bool} (hf : Monotone f)
    (i : ι) (x : ι → Bool) :
    derivative i (fun y => signVal (f y)) x = 0 ∨ derivative i (fun y => signVal (f y)) x = 1 := by
  have hmono : f (Function.update x i false) ≤ f (Function.update x i true) :=
    hf fun j => by
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
  rw [derivative]
  cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true)
  · left; norm_num [signVal]
  · right; norm_num [signVal]
  · rw [h0, h1] at hmono; exact absurd hmono (by decide)
  · left; norm_num [signVal]

/-- **Exercise 2.57(d)**: if `f : (ι → Bool) → Bool` is monotone and every coordinate has influence
at most `δ`, then `W^2[f] ≤ √2 · δ^{3/4} · I[f] · √|ι|` [O'Donnell, Exercise 2.57(d)][ODonnell2014].
-/
theorem levelWeight_two_signVal_le_of_monotone {f : (ι → Bool) → Bool} (hf : Monotone f)
    {δ : ℝ} (hδ : ∀ i : ι, influence i (fun x => signVal (f x)) ≤ δ) :
    levelWeight 2 (fun x => signVal (f x)) ≤
      √2 * δ ^ (3 / 4 : ℝ) * totalInfluence (fun x => signVal (f x)) *
        √(Fintype.card ι : ℝ) := by
  have htwo := two_mul_levelWeight_two_eq_sum_levelWeight_one_derivative (fun x => signVal (f x))
  have hsum : ∑ i : ι, levelWeight 1 (derivative i (fun x => signVal (f x))) ≤
      2 * (√2 * δ ^ (3 / 4 : ℝ) * totalInfluence (fun x => signVal (f x)) *
        √(Fintype.card ι : ℝ)) := by
    rw [totalInfluence, mul_sum, sum_mul, mul_sum]
    refine sum_le_sum fun i _ => ?_
    set g := derivative i (fun x => signVal (f x))
    have hg01 : ∀ x, g x = 0 ∨ g x = 1 := derivative_signVal_zero_or_one hf i
    have hexp : 𝔼 x, g x = influence i (fun x => signVal (f x)) := by
      rw [influence]
      refine expect_congr rfl fun x _ => ?_
      change g x = g x ^ 2
      rcases hg01 x with h | h <;> simp [h]
    have hinf0 : 0 ≤ influence i (fun x => signVal (f x)) := influence_nonneg i _
    have hW1 := levelWeight_one_le_of_zero_one_unconditional hg01
    rw [hexp] at hW1
    have hpow : influence i (fun x => signVal (f x)) ^ (7 / 4 : ℝ) ≤
        δ ^ (3 / 4 : ℝ) * influence i (fun x => signVal (f x)) := by
      rcases hinf0.eq_or_lt with hz | hpos
      · simp [← hz, zero_rpow (by norm_num : (7 / 4 : ℝ) ≠ 0)]
      · have hsplit : influence i (fun x => signVal (f x)) ^ (7 / 4 : ℝ) =
            influence i (fun x => signVal (f x)) ^ (3 / 4 : ℝ) *
              influence i (fun x => signVal (f x)) := by
          rw [show influence i (fun x => signVal (f x)) ^ (3 / 4 : ℝ) *
                influence i (fun x => signVal (f x)) =
              influence i (fun x => signVal (f x)) ^ (3 / 4 : ℝ) *
                influence i (fun x => signVal (f x)) ^ (1 : ℝ) by rw [rpow_one],
            ← rpow_add hpos]
          norm_num
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (rpow_le_rpow hinf0 (hδ i) (by norm_num)) hinf0
    calc levelWeight 1 g
        ≤ 2 * √2 * influence i (fun x => signVal (f x)) ^ (7 / 4 : ℝ) *
            √(Fintype.card ι : ℝ) := hW1
      _ ≤ 2 * √2 * (δ ^ (3 / 4 : ℝ) * influence i (fun x => signVal (f x))) *
            √(Fintype.card ι : ℝ) := by gcongr
      _ = 2 * (√2 * δ ^ (3 / 4 : ℝ) * influence i (fun x => signVal (f x)) *
            √(Fintype.card ι : ℝ)) := by ring
  linarith

private theorem three_sub_levelWeights_le_totalInfluence {f : (ι → Bool) → Bool}
    (hbal : 𝔼 x, signVal (f x) = 0) :
    3 - 2 * levelWeight 1 (fun x => signVal (f x)) - levelWeight 2 (fun x => signVal (f x)) ≤
      totalInfluence (fun x => signVal (f x)) := by
  have hpars := sum_fourierCoeff_sq_signVal f
  rw [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, levelWeight, levelWeight]
  have h0 : fourierCoeff (fun x => signVal (f x)) ∅ = 0 := by
    rw [fourierCoeff_empty, hbal]
  have hdiff : ∑ S : Finset ι,
      ((#S : ℝ) + (if #S = 1 then (2 : ℝ) else 0) + (if #S = 2 then (1 : ℝ) else 0)) *
        fourierCoeff (fun x => signVal (f x)) S ^ 2 ≥ 3 := by
    calc ∑ S : Finset ι,
          ((#S : ℝ) + (if #S = 1 then (2 : ℝ) else 0) + (if #S = 2 then (1 : ℝ) else 0)) *
            fourierCoeff (fun x => signVal (f x)) S ^ 2
        ≥ ∑ S : Finset ι, (3 : ℝ) * fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
          refine sum_le_sum fun S _ => ?_
          rcases Nat.eq_zero_or_pos #S with hS0 | hSpos
          · rw [card_eq_zero.1 hS0, h0, zero_pow two_ne_zero, mul_zero, mul_zero]
          · rcases eq_or_ne #S 1 with h1 | h1
            · simp [h1]; linarith
            · rcases eq_or_ne #S 2 with h2 | h2
              · simp [h2]; linarith
              · have hge3 : (3 : ℝ) ≤ #S := by exact_mod_cast (by omega : 3 ≤ #S)
                simp only [h1, h2, ite_false, add_zero]
                exact mul_le_mul_of_nonneg_right hge3 (sq_nonneg _)
      _ = 3 := by rw [← mul_sum, hpars, mul_one]
  have hexpand : ∑ S : Finset ι,
      ((#S : ℝ) + (if #S = 1 then (2 : ℝ) else 0) + (if #S = 2 then (1 : ℝ) else 0)) *
        fourierCoeff (fun x => signVal (f x)) S ^ 2 =
      (∑ S : Finset ι, (#S : ℝ) * fourierCoeff (fun x => signVal (f x)) S ^ 2) +
      2 * (∑ S with #S = 1, fourierCoeff (fun x => signVal (f x)) S ^ 2) +
      (∑ S with #S = 2, fourierCoeff (fun x => signVal (f x)) S ^ 2) := by
    simp_rw [add_mul, sum_add_distrib, sum_filter, mul_sum]
    congr 1
    · congr 1
      refine sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    · refine sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
  linarith

/-- **Exercise 2.57(e) (explicit finite lower bound for monotone unbiased functions)**:
if `f` is monotone, unbiased (`𝔼[f] = 0`), and `∀ i, Inf_i[f] ≤ δ`, then
`3 / (1 + 2 δ + √2 δ^{3/4} √|ι|) ≤ I[f]` [O'Donnell, Exercise 2.57(e)][ODonnell2014]. -/
theorem three_div_le_totalInfluence_of_monotone_of_expect_eq_zero {f : (ι → Bool) → Bool}
    (hf : Monotone f) (hbal : 𝔼 x, signVal (f x) = 0) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ i : ι, influence i (fun x => signVal (f x)) ≤ δ) :
    3 / (1 + 2 * δ + √2 * δ ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ)) ≤
      totalInfluence (fun x => signVal (f x)) := by
  have hden : 0 < 1 + 2 * δ + √2 * δ ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  have hI3 := three_sub_levelWeights_le_totalInfluence hbal
  have hW1 : levelWeight 1 (fun x => signVal (f x)) ≤
      δ * totalInfluence (fun x => signVal (f x)) := by
    rw [levelWeight_one, totalInfluence, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← influence_eq_fourierCoeff_singleton_of_monotone hf i, sq]
    exact mul_le_mul_of_nonneg_right (hδ i) (influence_nonneg i _)
  have hW2 := levelWeight_two_signVal_le_of_monotone hf hδ
  linarith

/-- **Exercise 2.57(e) (explicit finite lower bound for ALL unbiased Boolean functions)**:
using monotonization (`Polarization.monotonizeBool`, Exercise 2.52) to drop the monotonicity
assumption, every unbiased `f : (ι → Bool) → Bool` with `∀ i, Inf_i[f] ≤ δ` satisfies
`3 / (1 + 2 δ + √2 δ^{3/4} √|ι|) ≤ I[f]` [O'Donnell, Exercise 2.57(e)][ODonnell2014]. -/
theorem three_div_le_totalInfluence_of_expect_eq_zero {f : (ι → Bool) → Bool}
    (hbal : 𝔼 x, signVal (f x) = 0) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ i : ι, influence i (fun x => signVal (f x)) ≤ δ) :
    3 / (1 + 2 * δ + √2 * δ ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ)) ≤
      totalInfluence (fun x => signVal (f x)) := by
  let g := monotonizeBool f
  have hg_sign : (fun x => signVal (g x)) = monotonize (fun x => signVal (f x)) :=
    funext (signVal_monotonizeBool f)
  have hg_bal : 𝔼 x, signVal (g x) = 0 := by
    rw [hg_sign, expect_monotonize, hbal]
  have hg_inf (i : ι) : influence i (fun x => signVal (g x)) ≤ δ := by
    rw [hg_sign]
    exact (influence_monotonize_le i (fun x => signVal (f x))).trans (hδ i)
  have htot : totalInfluence (fun x => signVal (g x)) ≤
      totalInfluence (fun x => signVal (f x)) := by
    rw [hg_sign]
    exact totalInfluence_monotonize_le (fun x => signVal (f x))
  exact (three_div_le_totalInfluence_of_monotone_of_expect_eq_zero
    (monotone_monotonizeBool f) hg_bal hδ0 hg_inf).trans htot

/-- **Exercise 2.57(e), asymptotic total-influence lower bound (without monotonicity)**:
if `δ n = o(n^{-2/3})`, then for every `ε > 0`, eventually in `n`, every unbiased
`f : BooleanFunction n` with `∀ i, Inf_i[f] ≤ δ n` satisfies `3 - ε ≤ I[f]`
[O'Donnell, Exercise 2.57(e)][ODonnell2014]. -/
theorem eventually_three_sub_le_totalInfluence_of_expect_eq_zero {δ : ℕ → ℝ}
    (hδ0 : ∀ᶠ n in atTop, 0 ≤ δ n)
    (hδ : Tendsto (fun n : ℕ => δ n * (n : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : BooleanFunction n,
      (𝔼 x, signVal (f x) = 0) →
      (∀ i : Fin n, influence i (fun x => signVal (f x)) ≤ δ n) →
      3 - ε ≤ totalInfluence (fun x => signVal (f x)) := by
  have hδ_zero : Tendsto δ atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
    have hmul := hδ.mul hpow
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [mul_assoc, ← rpow_add hn0, add_neg_cancel, rpow_zero, mul_one]
  have hrpow : Tendsto (fun n : ℕ => (δ n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)] using
      (continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 4)).tendsto 0 |>.comp hδ
  have herr : Tendsto (fun n : ℕ => 2 * δ n + √2 * (δ n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ))
      atTop (𝓝 0) := by
    simpa using (hδ_zero.const_mul 2).add (hrpow.const_mul √2)
  filter_upwards [hδ0, eventually_ge_atTop 1,
      herr.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with n hnδ hn1 hsmall
    f hbal hinf
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hrewrite : δ n ^ (3 / 4 : ℝ) * √(n : ℝ) =
      (δ n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
    rw [mul_rpow hnδ (rpow_nonneg hn0.le _), ← rpow_mul hn0.le, sqrt_eq_rpow]
    norm_num
  have hmain := three_div_le_totalInfluence_of_expect_eq_zero hbal hnδ hinf
  rw [Fintype.card_fin, mul_assoc √2, hrewrite] at hmain
  refine le_trans ?_ hmain
  rw [le_div_iff₀ (by positivity)]
  have hsmall' : 2 * δ n + √2 * (δ n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) < ε / 3 := hsmall
  have herr0 : 0 ≤ 2 * δ n + √2 * (δ n * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by positivity
  nlinarith

/-- **Exercise 2.57(e), explicit finite `MaxInf` lower bound (without monotonicity)**:
for every nonempty finite coordinate type `ι` and every unbiased `f : (ι → Bool) → Bool`, some
coordinate has influence at least
`3 / (|ι| * (1 + 6 / |ι| + √2 (3 / |ι|)^{3/4} √|ι|))` [O'Donnell, Exercise 2.57(e)][ODonnell2014].
-/
theorem exists_three_div_le_influence_of_expect_eq_zero [Nonempty ι] {f : (ι → Bool) → Bool}
    (hbal : 𝔼 x, signVal (f x) = 0) :
    ∃ i : ι,
      3 / ((Fintype.card ι : ℝ) *
          (1 + 6 / Fintype.card ι +
            √2 * (3 / Fintype.card ι) ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ))) ≤
        influence i (fun x => signVal (f x)) := by
  have hn0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set D : ℝ := 1 + 6 / Fintype.card ι +
    √2 * (3 / Fintype.card ι) ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ)
  have hD1 : 1 ≤ D := by
    have : 0 ≤ 6 / (Fintype.card ι : ℝ) +
        √2 * (3 / Fintype.card ι) ^ (3 / 4 : ℝ) * √(Fintype.card ι : ℝ) := by positivity
    linarith
  have hD0 : 0 < D := by linarith
  by_cases hbig : ∃ i : ι, 3 / (Fintype.card ι : ℝ) ≤ influence i (fun x => signVal (f x))
  · obtain ⟨i, hi⟩ := hbig
    refine ⟨i, le_trans ?_ hi⟩
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (le_mul_of_one_le_right hn0.le hD1)
  · push Not at hbig
    have hinf : ∀ i : ι, influence i (fun x => signVal (f x)) ≤ 3 / (Fintype.card ι : ℝ) :=
      fun i => (hbig i).le
    have htot := three_div_le_totalInfluence_of_expect_eq_zero hbal (by positivity) hinf
    rw [show 2 * (3 / (Fintype.card ι : ℝ)) = 6 / Fintype.card ι by ring] at htot
    by_contra hall
    push Not at hall
    have hsum : totalInfluence (fun x => signVal (f x)) < 3 / D := by
      rw [totalInfluence]
      calc ∑ i : ι, influence i (fun x => signVal (f x))
          < ∑ _i : ι, 3 / ((Fintype.card ι : ℝ) * D) :=
            sum_lt_sum_of_nonempty univ_nonempty fun i _ => hall i
        _ = 3 / D := by
            simp only [sum_const, card_univ, nsmul_eq_mul]
            field_simp
    linarith

/-- **Exercise 2.57(e), `MaxInf[f] ≥ 3/n - o(1/n)` (without monotonicity)**:
for every `ε > 0`, eventually in `n`, every unbiased `f : BooleanFunction n` has a coordinate
with influence at least `(3 - ε) / n` [O'Donnell, Exercise 2.57(e)][ODonnell2014]. -/
theorem eventually_exists_three_sub_div_le_influence_of_expect_eq_zero {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : BooleanFunction n,
      (𝔼 x, signVal (f x) = 0) →
      ∃ i : Fin n, (3 - ε) / n ≤ influence i (fun x => signVal (f x)) := by
  have h1 : Tendsto (fun n : ℕ => (6 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => √2 * (3 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    simpa using hpow.const_mul (√2 * (3 : ℝ) ^ (3 / 4 : ℝ))
  have herr := h1.add h2
  rw [add_zero] at herr
  filter_upwards [eventually_ge_atTop 1,
      herr.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3))] with n hn1 hsmall f hbal
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  obtain ⟨i, hi⟩ := exists_three_div_le_influence_of_expect_eq_zero hbal
  refine ⟨i, le_trans ?_ hi⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hpow : (3 / (n : ℝ)) ^ (3 / 4 : ℝ) * √(n : ℝ) =
      (3 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [div_rpow (by norm_num) hn0.le, sqrt_eq_rpow, div_mul_eq_mul_div,
      mul_div_assoc, ← rpow_sub hn0]
    norm_num
  rw [Fintype.card_fin, mul_assoc √2, hpow]
  set E : ℝ := 6 / (n : ℝ) + √2 * (3 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))
  have hE0 : 0 ≤ E := by positivity
  have hE_lt : E < ε / 3 := hsmall
  rw [show 1 + 6 / (n : ℝ) + √2 * ((3 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) = 1 + E by
    simp only [E]; ring]
  rw [div_le_div_iff₀ hn0 (by positivity)]
  have hnum : (3 - ε) * (1 + E) ≤ 3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hnum hn0.le]

end PartsDE

end Cslib.BitString
