/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityOddLowerBound
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chan–Diakonikolas–Valiant–Valiant optimal closeness testing lower bound

This module proves the **Chan–Diakonikolas–Valiant–Valiant** matching sample-complexity lower bound
`Ω(max(n ^ (2 / 3) * ε ^ (-4 / 3), √n * ε ^ (-2)))` for testing closeness of two unknown
distributions over any finite domain `α` of size `n ≥ 2` (`IsClosenessTester`)
[ChanDiakonikolasValiantValiant2014, Paninski2008], matching the optimal flattening-based upper
bound (`Cslib.DistributionTesting.exists_isClosenessTester_closenessFlatteningTester`).

## Proof overview

1. **Poissonization and fixed-sample coupling:**
   Independent coordinatewise Poisson counts with rates `k * w a` have the exact law of the
   empirical histogram of `N ~ Poisson(k * ∑ w)` i.i.d. draws from the normalized distribution
   `w / ∑ w`. Unwrapping the first `k'` samples from a uniformly random ordering of the histogram
   couples any fixed-sample closeness tester `T` to a histogram-level rule whose acceptance
   probability agrees with `acceptProb₂ T` up to Chebyshev lower-tail probability
   `4 / (k * ∑ w₁) + 4 / (k * ∑ w₂)`.
2. **Paired heavy–light Poissonized mixture on `Fin m × Bool`:**
   Each pair `j : Fin m` independently draws `z j : Option Bool`:
   * `none` (heavy, probability `r = k / (2 m)`): both elements `(j, false)` and `(j, true)` receive
     weight `a = 1 / k` in both `w₁` and `w₂`.
   * `some σ` (light, probability `(1 - r) / 2` for each `σ : Bool`): `w₁` places weight
     `ℓ = 4 ε / m` on `(j, σ)` and `0` on `(j, !σ)`. Under `H₀` (`eq = true`), `w₂ = w₁`; under
     `H₁` (`eq = false`), `w₂` places weight `ℓ` on `(j, !σ)` and `0` on `(j, σ)`.
   Because both `w₁` and `w₂` place identical total weight (`2 a` or `ℓ`) on every pair `j`, their
   total weights agree identically (`∑ w₁ = ∑ w₂`).
3. **Closed-form single-pair Hellinger/χ² bound:**
   Under independent Poissonization with rate `k`, the heavy component cancels identically in
   `P₀ - P₁`, and all `0`- and `1`-sided light configurations cancel by `σ`-symmetry. Only the four
   cross-collision quadrants (`u ≥ 1, v ≥ 1`) survive, yielding
   `2 * hellingerSq P₀ P₁ ≤ 220 * δ ^ 4 / r` for `δ = k * ℓ ∈ [0, 1]`, and hence
   `2 * hellingerSq (piFin P₀) (piFin P₁) ≤ 220 * m * δ ^ 4 / r` by subadditivity over `piFin`.
4. **Chebyshev concentration, domain transport, and unified `max` form:**
   On the heavy-count event `k / 4 ≤ H(z) ≤ 3 k / 4` (probability `≥ 1 - 8 / k`), the common total
   weight lies in `[1 / 2, 5 / 2]` and under `H₁` the normalized distributions satisfy
   `dist p₁ p₂ ≥ ε`. Comparing the resulting acceptance gap `> 3 / 10` against `√(2 * h²) < 1 / 10`
   (using data processing of Hellinger distance) forces `m ^ 2 ≤ 10 ^ 10 * k' ^ 3 * ε ^ 4` (with
   `k' < 2000` discharged by `card_le_of_isClosenessTester`). Restricting along an embedding
   `Fin (n / 2) × Bool ↪ α` yields `card_sq_le_of_isClosenessTester` for all `n ≥ 2` (even and odd),
   and combining with `card_le_of_isClosenessTester` gives `max_le_of_isClosenessTester`.

## Main results

* `Cslib.DistributionTesting.card_sq_le_of_isClosenessTester`:
  `(Fintype.card α : ℝ) ^ 2 ≤ 9 * 10 ^ 10 * k ^ 3 * ε ^ 4` for all `2 ≤ Fintype.card α` and
  `ε ≤ 1 / 4`.
* `Cslib.DistributionTesting.max_le_of_isClosenessTester`:
  `max ((Fintype.card α : ℝ) ^ (2 / 3 : ℝ) / ε ^ (4 / 3 : ℝ)) (Real.sqrt (Fintype.card α) / ε ^ 2)
    ≤ 4500 * k` for all `2 ≤ Fintype.card α` and `ε ≤ 1 / 4`.

## References

* [S.-O. Chan, I. Diakonikolas, G. Valiant, and P. Valiant, *Optimal Algorithms for Testing
  Closeness of Discrete Distributions*][ChanDiakonikolasValiantValiant2014]
* [L. Paninski, *A coincidence-based test for uniformity given very sparsely sampled discrete
  data*][Paninski2008]
* [C. L. Canonne, *A Survey on Distribution Testing: Your Data is Big. But is it
  Blue?*][Canonne2020]
* [C. L. Canonne, *Topics and Techniques in Distribution Testing*][Canonne2022]
-/

public section

namespace Cslib.DistributionTesting

open Cslib.Probability.PMF Finset
open scoped BigOperators Cslib.Probability.PMF ENNReal

/-! ### Part 1: Discrete Poissonization and fixed-sample coupling -/

section Poissonization

/-- Discrete Poisson distribution with nonnegative real rate `r` on `ℕ`. -/
private noncomputable def poissonPMF (r : ℝ) (hr : 0 ≤ r) : PMF ℕ :=
  ⟨fun n => ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)), by
    have hsum : HasSum (fun n : ℕ => Real.exp (-r) * r ^ n / (n.factorial : ℝ)) 1 := by
      have h1 := (NormedSpace.expSeries_div_hasSum_exp r).mul_left (Real.exp (-r))
      have h2 : Real.exp (-r) * Real.exp r = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h3 : HasSum (fun n : ℕ => Real.exp (-r) * (r ^ n / (n.factorial : ℝ))) 1 := by
        simpa only [← Real.exp_eq_exp_ℝ, h2] using h1
      simpa only [mul_div_assoc] using h3
    have htsum : ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable, hsum.tsum_eq,
        ENNReal.ofReal_one]
    have hhs : HasSum (fun n : ℕ => ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ)))
        (∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ))) :=
      CompleteLattice.summable.hasSum
    rwa [htsum] at hhs⟩

private theorem poissonPMF_apply_toReal (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (poissonPMF r hr n).toReal = Real.exp (-r) * r ^ n / (n.factorial : ℝ) :=
  ENNReal.toReal_ofReal (by positivity)

private theorem poissonPMF_zero : poissonPMF 0 le_rfl = PMF.pure 0 := by
  ext n
  cases n with
  | zero =>
    rw [PMF.pure_apply]
    simp only [↓reduceIte]
    change ENNReal.ofReal (Real.exp (-0) * 0 ^ 0 / ((0 : ℕ).factorial : ℝ)) = 1
    norm_num
  | succ n =>
    rw [PMF.pure_apply]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    change ENNReal.ofReal (Real.exp (-0) * 0 ^ (n + 1) / (((n + 1 : ℕ).factorial) : ℝ)) = 0
    simp

private theorem poissonPMF_apply_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < (poissonPMF r hr.le n).toReal := by
  rw [poissonPMF_apply_toReal]
  positivity

private theorem hasSum_poissonPMF_mul_nat (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * (n : ℝ)) r := by
  have h1 : HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * r) r := by
    have h0 := (summable_toReal (poissonPMF r hr)).hasSum.mul_right r
    rwa [tsum_toReal, one_mul] at h0
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  convert h1 using 1
  funext n
  rw [poissonPMF_apply_toReal, poissonPMF_apply_toReal, Nat.factorial_succ]
  push_cast
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne, hfac]
  ring

private theorem hasSum_poissonPMF_mul_falling2 (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * ((n : ℝ) * ((n : ℝ) - 1))) (r ^ 2) := by
  have h1 : HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * r ^ 2) (r ^ 2) := by
    have h0 := (summable_toReal (poissonPMF r hr)).hasSum.mul_right (r ^ 2)
    rwa [tsum_toReal, one_mul] at h0
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    sub_self, zero_mul, mul_zero, add_zero, sub_zero]
  convert h1 using 1
  funext n
  rw [poissonPMF_apply_toReal, poissonPMF_apply_toReal, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  have hne1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hne2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne1, hne2, hfac]
  ring

private theorem hasSum_poissonPMF_sq_sub (r : ℝ) (hr : 0 ≤ r) :
    HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * ((n : ℝ) - r) ^ 2) r := by
  have h0 : HasSum (fun n : ℕ => (poissonPMF r hr n).toReal * r ^ 2) (r ^ 2) := by
    have h := (summable_toReal (poissonPMF r hr)).hasSum.mul_right (r ^ 2)
    rwa [tsum_toReal, one_mul] at h
  have h1 := (hasSum_poissonPMF_mul_nat r hr).mul_right (1 - 2 * r)
  have h2 := hasSum_poissonPMF_mul_falling2 r hr
  have hcomb := (h2.add h1).add h0
  have heq : (fun n : ℕ => (poissonPMF r hr n).toReal * ((n : ℝ) - r) ^ 2) =
      fun n => (poissonPMF r hr n).toReal * ((n : ℝ) * ((n : ℝ) - 1)) +
        (poissonPMF r hr n).toReal * (n : ℝ) * (1 - 2 * r) +
        (poissonPMF r hr n).toReal * r ^ 2 := by
    funext n
    ring
  rw [heq]
  convert hcomb using 1
  ring

/-- Chebyshev lower-tail bound for `poissonPMF`: if `0 < r` and `k ≤ r / 2`, then
`Pr[N < k] ≤ 4 / r`. -/
private theorem sum_range_poissonPMF_le_four_div {r : ℝ} (hr : 0 < r) {k : ℕ}
    (hk : (k : ℝ) ≤ r / 2) :
    ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal ≤ 4 / r := by
  have hvar := hasSum_poissonPMF_sq_sub r hr.le
  have hle_var : ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal * ((n : ℝ) - r) ^ 2 ≤ r :=
    hvar.summable.sum_le_tsum (Finset.range k) (fun n _ => by positivity) |>.trans_eq hvar.tsum_eq
  have hlow : (r / 2) ^ 2 * ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal ≤
      ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal * ((n : ℝ) - r) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnlt : (n : ℝ) < r / 2 := by
      have := Finset.mem_range.1 hn
      cast_linarith
    have hsq : (r / 2) ^ 2 ≤ ((n : ℝ) - r) ^ 2 := by nlinarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
  have hquad : (r / 2) ^ 2 * ∑ n ∈ Finset.range k, (poissonPMF r hr.le n).toReal ≤ r :=
    hlow.trans hle_var
  rw [le_div_iff₀ hr]
  nlinarith

/-- Normalized finite probability distribution from nonnegative weights with positive total sum. -/
private noncomputable def normWeightPMF {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a / ∑ b, w b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => div_nonneg (hw a) hS.le, ← Finset.sum_div,
      div_self hS.ne', ENNReal.ofReal_one])

private theorem normWeightPMF_apply_toReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) (a : α) :
    (normWeightPMF w hw hS a).toReal = w a / ∑ b, w b :=
  ENNReal.toReal_ofReal (div_nonneg (hw a) hS.le)

/-- Independent coordinatewise Poisson histogram `c : α → ℕ` with rates `k * w a`. -/
private noncomputable def poissonHist {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (k : ℝ) (hk : 0 ≤ k) : PMF (α → ℕ) :=
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  (piFin fun i : Fin (Fintype.card α) =>
    poissonPMF (k * w (e.symm i)) (mul_nonneg hk (hw _))).map (fun f a => f (e a))

private theorem poissonHist_apply {α : Type*} [Fintype α] (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (k : ℝ) (hk : 0 ≤ k) (c : α → ℕ) :
    poissonHist w hw k hk c = ∏ a, poissonPMF (k * w a) (mul_nonneg hk (hw a)) (c a) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  change ((piFin fun i : Fin (Fintype.card α) =>
    poissonPMF (k * w (e.symm i)) (mul_nonneg hk (hw _))).map (fun f a => f (e a))) c = _
  have hmap : ((piFin fun i : Fin (Fintype.card α) =>
      poissonPMF (k * w (e.symm i)) (mul_nonneg hk (hw _))).map (fun f a => f (e a))) c =
      (piFin fun i : Fin (Fintype.card α) =>
        poissonPMF (k * w (e.symm i)) (mul_nonneg hk (hw _))) (fun i => c (e.symm i)) := by
    rw [PMF.map_apply, tsum_eq_single (fun i => c (e.symm i))]
    · simp [e.symm_apply_apply]
    · intro f hf
      simp only [ite_eq_right_iff]
      intro hfc
      exact absurd (by
        funext i
        simpa [e.apply_symm_apply] using congrFun hfc.symm (e.symm i)) hf
  rw [hmap, piFin_apply]
  exact Fintype.prod_equiv e.symm _ _ fun i => rfl

private theorem card_filter_eq_occurrenceCount {α : Type*} [DecidableEq α] {N : ℕ}
    (x : Fin N → α) (a : α) :
    (Finset.univ.filter fun i : Fin N => x i = a).card = occurrenceCount x a := by
  have hR : ((Finset.univ.filter fun i : Fin N => x i = a).card : ℝ) = occurrenceCount x a := by
    rw [occurrenceCount_eq_sum, Finset.sum_boole]
  exact_mod_cast hR

private theorem card_histFiber_slice_eq {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (c : α → ℕ) (a₀ : α) (hpos : 0 < c a₀) :
    ((Finset.univ.filter fun x : Fin (N + 1) → α => ∀ a, occurrenceCount x a = c a).filter
      fun x => x 0 = a₀).card =
    (Finset.univ.filter fun y : Fin N → α =>
      ∀ a, occurrenceCount y a = Function.update c a₀ (c a₀ - 1) a).card := by
  refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxF, hx0⟩ := Finset.mem_filter.1 hx
    have hxocc := (Finset.mem_filter.1 hxF).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ?_⟩
    have hcons := occurrenceCount_cons (x 0) (Fin.tail x) a
    rw [Fin.cons_self_tail, hx0] at hcons
    have hconsN : occurrenceCount x a =
        (if a₀ = a then 1 else 0) + occurrenceCount (Fin.tail x) a := by
      exact_mod_cast hcons
    have hca := hxocc a
    by_cases ha : a = a₀
    · subst ha
      simp only [↓reduceIte, Function.update_self] at hconsN ⊢
      omega
    · simp only [Ne.symm ha, ↓reduceIte, zero_add, Function.update_of_ne ha] at hconsN ⊢
      omega
  · intro x₁ hx₁ x₂ hx₂ htail
    funext i
    refine Fin.cases ?_ (fun j => congrFun htail j) i
    exact (Finset.mem_filter.1 hx₁).2.trans (Finset.mem_filter.1 hx₂).2.symm
  · intro y hy
    have hyocc := (Finset.mem_filter.1 hy).2
    refine ⟨Fin.cons a₀ y, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun a => ?_⟩, by simp⟩, by simp⟩
    have hconsN : occurrenceCount (Fin.cons a₀ y) a =
        (if a₀ = a then 1 else 0) + occurrenceCount y a := by
      exact_mod_cast occurrenceCount_cons a₀ y a
    rw [hconsN, hyocc a]
    by_cases ha : a = a₀
    · subst ha
      simp only [↓reduceIte, Function.update_self]
      omega
    · simp only [Ne.symm ha, ↓reduceIte, zero_add, Function.update_of_ne ha]

private theorem prod_factorial_eq_mul_update_pred {α : Type*} [Fintype α] [DecidableEq α]
    (c : α → ℕ) (a₀ : α) (hpos : 0 < c a₀) :
    ∏ a, (c a).factorial = c a₀ * ∏ a, (Function.update c a₀ (c a₀ - 1) a).factorial := by
  rw [← Finset.mul_prod_erase Finset.univ (fun a => (c a).factorial) (Finset.mem_univ a₀),
    ← Finset.mul_prod_erase Finset.univ
      (fun a => (Function.update c a₀ (c a₀ - 1) a).factorial) (Finset.mem_univ a₀)]
  have her : ∏ a ∈ Finset.univ.erase a₀, (Function.update c a₀ (c a₀ - 1) a).factorial =
      ∏ a ∈ Finset.univ.erase a₀, (c a).factorial :=
    Finset.prod_congr rfl fun a ha => by
      rw [Function.update_of_ne (Finset.mem_erase.1 ha).1]
  rw [her, Function.update_self, ← mul_assoc, Nat.mul_factorial_pred hpos.ne']

/-- Multinomial fiber cardinality: the number of `N`-tuples with empirical histogram `c`
satisfies `#{x | occurrenceCount x = c} * ∏ a, (c a)! = N!`. -/
private theorem card_histFiber_mul_prod_factorial {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (N : ℕ) (c : α → ℕ), ∑ a, c a = N →
      (Finset.univ.filter fun x : Fin N → α => ∀ a, occurrenceCount x a = c a).card *
        ∏ a, (c a).factorial = N.factorial
  | 0, c, hsum => by
    have hc0 : ∀ a, c a = 0 := fun a =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)).trans hsum.le)
    have hfilt : (Finset.univ.filter fun x : Fin 0 → α => ∀ a, occurrenceCount x a = c a) =
        Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro a
      rw [hc0 a, ← card_filter_eq_occurrenceCount]
      simp
    rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero, one_mul]
    simp [hc0]
  | N + 1, c, hsum => by
    let F := Finset.univ.filter fun x : Fin (N + 1) → α => ∀ a, occurrenceCount x a = c a
    have hpart : F.card = ∑ a₀ : α, (F.filter fun x => x 0 = a₀).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp
      · intro a₁ _ a₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hslice (a₀ : α) :
        (F.filter fun x => x 0 = a₀).card * ∏ a, (c a).factorial = c a₀ * N.factorial := by
      rcases Nat.eq_zero_or_pos (c a₀) with h0 | hpos
      · have hemp : (F.filter fun x => x 0 = a₀) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨hxF, hx0⟩ := Finset.mem_filter.1 hx
          have hocc := (Finset.mem_filter.1 hxF).2 a₀
          have h1 : 1 ≤ occurrenceCount x a₀ := by
            rw [← card_filter_eq_occurrenceCount]
            exact Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩⟩
          omega
        simp [hemp, h0]
      · let c' : α → ℕ := Function.update c a₀ (c a₀ - 1)
        have hsum' : ∑ a, c' a = N := by
          have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ a₀)
          have h2 := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ a₀)
          have her : ∑ a ∈ Finset.univ.erase a₀, c' a = ∑ a ∈ Finset.univ.erase a₀, c a :=
            Finset.sum_congr rfl fun a ha =>
              Function.update_of_ne (Finset.mem_erase.1 ha).1 _ _
          have hc'a : c' a₀ = c a₀ - 1 := Function.update_self a₀ _ c
          omega
        rw [card_histFiber_slice_eq c a₀ hpos, prod_factorial_eq_mul_update_pred c a₀ hpos,
          ← mul_assoc, mul_comm _ (c a₀), mul_assoc,
          card_histFiber_mul_prod_factorial N c' hsum']
    calc F.card * ∏ a, (c a).factorial
        = ∑ a₀ : α, (F.filter fun x => x 0 = a₀).card * ∏ a, (c a).factorial := by
          rw [hpart, Finset.sum_mul]
      _ = ∑ a₀ : α, c a₀ * N.factorial := Finset.sum_congr rfl fun a₀ _ => hslice a₀
      _ = (∑ a₀ : α, c a₀) * N.factorial := (Finset.sum_mul _ _ _).symm
      _ = (N + 1) * N.factorial := by rw [hsum]
      _ = (N + 1).factorial := (Nat.factorial_succ N).symm

private theorem histFiber_nonempty {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℕ) :
    Nonempty { x : Fin (∑ a, c a) → α // ∀ a, occurrenceCount x a = c a } := by
  have hmul := card_histFiber_mul_prod_factorial (∑ a, c a) c rfl
  have hpos : 0 < (Finset.univ.filter fun x : Fin (∑ a, c a) → α =>
      ∀ a, occurrenceCount x a = c a).card := by
    by_contra h0
    have h0' : (Finset.univ.filter fun x : Fin (∑ a, c a) → α =>
        ∀ a, occurrenceCount x a = c a).card = 0 := by omega
    rw [h0', zero_mul] at hmul
    exact (Nat.factorial_ne_zero _) hmul.symm
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
  exact ⟨⟨x, (Finset.mem_filter.1 hx).2⟩⟩

private theorem iid_apply_eq_prod_pow {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {N : ℕ} (x : Fin N → α) :
    iid p N x = ∏ a : α, (p a) ^ occurrenceCount x a := by
  rw [iid_apply]
  have hpart : ∏ i : Fin N, p (x i) =
      ∏ a : α, ∏ i ∈ Finset.univ.filter (fun i : Fin N => x i = a), p (x i) := by
    rw [← Finset.prod_biUnion]
    · congr 1
      ext i
      simp
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  rw [hpart]
  refine Finset.prod_congr rfl fun a _ => ?_
  calc ∏ i ∈ Finset.univ.filter (fun i : Fin N => x i = a), p (x i)
      = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => x i = a), p a :=
        Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    _ = (p a) ^ occurrenceCount x a := by
        rw [Finset.prod_const, card_filter_eq_occurrenceCount]

private theorem poissonHist_apply_toReal_eq {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (k : ℝ) (hk : 0 ≤ k) (c : α → ℕ) :
    (poissonHist w hw k hk c).toReal =
      Real.exp (-(k * ∑ a, w a)) * k ^ (∑ a, c a) * ∏ a, (w a ^ c a / ((c a).factorial : ℝ)) := by
  rw [poissonHist_apply, ENNReal.toReal_prod]
  have hpt (a : α) :
      (poissonPMF (k * w a) (mul_nonneg hk (hw a)) (c a)).toReal =
        (Real.exp (-(k * w a)) * k ^ c a) * (w a ^ c a / ((c a).factorial : ℝ)) := by
    rw [poissonPMF_apply_toReal, mul_pow]
    ring
  simp_rw [hpt, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    ← Finset.mul_sum, Finset.prod_pow_eq_pow_sum]

/-- Exact Poissonization identity: independent coordinatewise `Poisson(k * w a)` counts have the
exact law of the empirical histogram of `N ~ Poisson(k * ∑ w)` i.i.d. draws from
`normWeightPMF w`. -/
private theorem poissonHist_eq_bind_iid {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) (k : ℝ) (hk : 0 ≤ k) :
    poissonHist w hw k hk =
      (poissonPMF (k * ∑ a, w a) (mul_nonneg hk hS.le)).bind fun N =>
        (iid (normWeightPMF w hw hS) N).map (fun x => occurrenceCount x) := by
  ext c
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  set S : ℝ := ∑ a, w a with hS_def
  set N₀ : ℕ := ∑ a, c a with hN₀_def
  rw [bind_apply_toReal_tsum, tsum_eq_single N₀]
  · rw [poissonPMF_apply_toReal, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
    have hterm (x : Fin N₀ → α) (inst : Decidable (c = occurrenceCount x)) :
        (@ite _ (c = occurrenceCount x) inst (iid (normWeightPMF w hw hS) N₀ x) 0).toReal =
          if ∀ a, occurrenceCount x a = c a then (∏ a, w a ^ c a) / S ^ N₀ else 0 := by
      split_ifs with h1 h2 h2
      · rw [iid_apply_eq_prod_pow, ENNReal.toReal_prod]
        simp_rw [ENNReal.toReal_pow, normWeightPMF_apply_toReal, h2, div_pow,
          Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
        rfl
      · exact absurd (fun a => congrFun h1.symm a) h2
      · exact absurd (funext fun a => (h2 a).symm) h1
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hmultR : ((Finset.univ.filter fun x : Fin N₀ → α =>
        ∀ a, occurrenceCount x a = c a).card : ℝ) * ∏ a, ((c a).factorial : ℝ) =
        (N₀.factorial : ℝ) := by
      exact_mod_cast card_histFiber_mul_prod_factorial N₀ c rfl
    have hfac_ne : (N₀.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N₀)
    have hprod_ne : (∏ a : α, ((c a).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (c a))
    have hcard_eq : ((Finset.univ.filter fun x : Fin N₀ → α =>
        ∀ a, occurrenceCount x a = c a).card : ℝ) =
        (N₀.factorial : ℝ) / ∏ a, ((c a).factorial : ℝ) :=
      eq_div_of_mul_eq hprod_ne hmultR
    rw [poissonHist_apply_toReal_eq, hcard_eq, Finset.prod_div_distrib, mul_pow,
      ← hS_def, ← hN₀_def]
    field_simp [hS.ne', hfac_ne, hprod_ne]
  · intro N hN
    suffices ((iid (normWeightPMF w hw hS) N).map (fun x => occurrenceCount x) c) = 0 by
      simp [this]
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
    intro x
    simp only [ite_eq_right_iff]
    intro hcx
    have hsum_eq : N₀ = N := by
      rw [hN₀_def, hcx]
      exact sum_occurrenceCount x
    exact absurd hsum_eq.symm hN

/-- Order-unwrapping kernel: if a histogram `c : α → ℕ` has total count `N = ∑ a, c a ≥ k'`, draw
a uniformly random `N`-tuple with histogram `c` and return its first `k'` samples; otherwise return
`none`. -/
private noncomputable def samplePrefix {α : Type*} [Fintype α] [DecidableEq α]
    (k' : ℕ) (c : α → ℕ) : PMF (Option (Fin k' → α)) :=
  if h : k' ≤ ∑ a, c a then
    letI : Nonempty { x : Fin (∑ a, c a) → α // ∀ a, occurrenceCount x a = c a } :=
      histFiber_nonempty c
    (uniformOfFintype { x : Fin (∑ a, c a) → α // ∀ a, occurrenceCount x a = c a }).map
      fun x => some fun i : Fin k' => x.val ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  else
    PMF.pure none

private theorem iid_map_take {α : Type*} {N k' : ℕ} (h : k' ≤ N) (p : PMF α) :
    (iid p N).map (fun x : Fin N → α => fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt h⟩) =
      iid p k' := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  ext y
  have h1 : (iid p (k' + r)).map (fun x : Fin (k' + r) → α =>
      fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k' r)⟩) =
      ((iid p k').bind fun x₁ => (iid p r).map fun x₂ => Fin.append x₁ x₂).map
        (fun x : Fin (k' + r) → α =>
          fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k' r)⟩) := by
    congr 1
    ext x
    rw [PMF.bind_apply, tsum_eq_single (fun i : Fin k' => x (Fin.castAdd r i))]
    · rw [PMF.map_apply, tsum_eq_single (fun j : Fin r => x (Fin.natAdd k' j))]
      · have happ : Fin.append (fun i : Fin k' => x (Fin.castAdd r i))
            (fun j : Fin r => x (Fin.natAdd k' j)) = x := by
          funext t
          refine Fin.addCases (fun i => by simp) (fun j => by simp) t
        simp only [happ, ↓reduceIte, iid_apply, Fin.prod_univ_add]
      · intro x₂ hx₂
        simp only [ite_eq_right_iff]
        intro hEq
        have hright : x₂ = fun j : Fin r => x (Fin.natAdd k' j) := by
          funext j
          simpa [Fin.append_right] using congrFun hEq.symm (Fin.natAdd k' j)
        exact absurd hright hx₂
    · intro x₁ hx₁
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro x₂
      simp only [ite_eq_right_iff]
      intro hEq
      have hleft : x₁ = fun i : Fin k' => x (Fin.castAdd r i) := by
        funext i
        simpa [Fin.append_left] using congrFun hEq.symm (Fin.castAdd r i)
      exact absurd hleft hx₁
  rw [h1, PMF.map_bind]
  have hinner (x₁ : Fin k' → α) :
      ((iid p r).map fun x₂ => Fin.append x₁ x₂).map
        (fun x : Fin (k' + r) → α =>
          fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k' r)⟩) =
        PMF.pure x₁ := by
    rw [PMF.map_comp]
    have hconst : (fun x : Fin (k' + r) → α =>
        fun i : Fin k' => x ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_add_right k' r)⟩) ∘
        (fun x₂ => Fin.append x₁ x₂) = Function.const _ x₁ := by
      funext x₂ i
      change Fin.append x₁ x₂ (Fin.castAdd r i) = x₁ i
      exact Fin.append_left x₁ x₂ i
    rw [hconst, PMF.map_const]
  simp only [hinner, PMF.bind_pure]

private theorem occurrenceCount_comp_cast {α : Type*} [DecidableEq α] {M N : ℕ}
    (h : M = N) (z : Fin N → α) (a : α) :
    occurrenceCount (z ∘ Fin.cast h) a = occurrenceCount z a := by
  have hR : (occurrenceCount (z ∘ Fin.cast h) a : ℝ) = occurrenceCount z a := by
    simp only [occurrenceCount_eq_sum]
    exact Equiv.sum_comp (finCongr h) fun i => if z i = a then (1 : ℝ) else 0
  exact_mod_cast hR

private theorem samplePrefix_occurrenceCount_some {α : Type*} [Fintype α] [DecidableEq α]
    {N k' : ℕ} (h : k' ≤ N) (x : Fin N → α) (y : Fin k' → α) :
    samplePrefix k' (occurrenceCount x) (some y) =
      (((Finset.univ.filter fun z : Fin N → α => occurrenceCount z = occurrenceCount x).filter
          fun z => (fun i : Fin k' => z ⟨i.val, lt_of_lt_of_le i.isLt h⟩) = y).card : ℝ≥0∞) /
        ((Finset.univ.filter fun z : Fin N → α => occurrenceCount z = occurrenceCount x).card :
          ℝ≥0∞) := by
  let take (z : Fin N → α) : Fin k' → α := fun i => z ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  let fiber : Finset (Fin N → α) :=
    Finset.univ.filter fun z => occurrenceCount z = occurrenceCount x
  have hsum : ∑ a, occurrenceCount x a = N := sum_occurrenceCount x
  have hk_le : k' ≤ ∑ a, occurrenceCount x a := hsum.symm ▸ h
  let : Nonempty { z : Fin (∑ a, occurrenceCount x a) → α //
      ∀ a, occurrenceCount z a = occurrenceCount x a } := histFiber_nonempty _
  let heq_sub : { z : Fin (∑ a, occurrenceCount x a) → α //
      ∀ a, occurrenceCount z a = occurrenceCount x a } ≃ { z : Fin N → α // z ∈ fiber } :=
    { toFun := fun ⟨z, hz⟩ => ⟨z ∘ Fin.cast hsum.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        funext fun a => (occurrenceCount_comp_cast hsum.symm z a).trans (hz a)⟩⟩
      invFun := fun ⟨z, hz⟩ => ⟨z ∘ Fin.cast hsum, fun a =>
        (occurrenceCount_comp_cast hsum z a).trans (congrFun (Finset.mem_filter.1 hz).2 a)⟩
      left_inv := fun ⟨z, _⟩ => Subtype.ext (funext fun i => by simp)
      right_inv := fun ⟨z, _⟩ => Subtype.ext (funext fun i => by simp) }
  unfold samplePrefix
  simp only [hk_le, ↓reduceDIte]
  rw [PMF.map_apply, tsum_fintype]
  refine (Fintype.sum_equiv heq_sub _
    (fun z : { z : Fin N → α // z ∈ fiber } =>
      if y = take z.val then (Fintype.card { z : Fin N → α // z ∈ fiber } : ℝ≥0∞)⁻¹ else 0)
    fun z => ?_).trans ?_
  · simp only [Option.some.injEq, uniformOfFintype_apply, Fintype.card_congr heq_sub]
    have htake : (fun i : Fin k' => z.val ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩) =
        take (heq_sub z).val := by
      funext i
      dsimp only [take, heq_sub, Function.comp]
      congr 1
    rw [htake]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, Fintype.card_coe]
    congr 2
    refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
    · intro z hz
      exact Finset.mem_filter.2 ⟨z.property, (Finset.mem_filter.1 hz).2.symm⟩
    · intro z₁ _ z₂ _ hEq
      exact Subtype.ext hEq
    · intro z hz
      obtain ⟨hzf, hzy⟩ := Finset.mem_filter.1 hz
      exact ⟨⟨z, hzf⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hzy.symm⟩, rfl⟩

private theorem iid_mul_samplePrefix_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (p : PMF α) {N k' : ℕ} (h : k' ≤ N) (x : Fin N → α) (y : Fin k' → α) :
    iid p N x * samplePrefix k' (occurrenceCount x) (some y) =
      ∑ z : Fin N → α,
        if z ∈ (Finset.univ.filter fun u : Fin N → α => occurrenceCount u = occurrenceCount x) ∧
            (fun i : Fin k' => z ⟨i.val, lt_of_lt_of_le i.isLt h⟩) = y then
          iid p N z /
            ((Finset.univ.filter fun u : Fin N → α => occurrenceCount u = occurrenceCount z).card :
              ℝ≥0∞)
        else 0 := by
  let take (z : Fin N → α) : Fin k' → α := fun i => z ⟨i.val, lt_of_lt_of_le i.isLt h⟩
  let fiber (u : Fin N → α) : Finset (Fin N → α) :=
    Finset.univ.filter fun z => occurrenceCount z = occurrenceCount u
  rw [samplePrefix_occurrenceCount_some h x y]
  have hconst : ∀ z ∈ (fiber x).filter fun z => take z = y,
      iid p N z / ((fiber z).card : ℝ≥0∞) = iid p N x / ((fiber x).card : ℝ≥0∞) := by
    intro z hz
    have hzf : z ∈ fiber x := (Finset.mem_filter.1 hz).1
    have hfeq : fiber z = fiber x := by
      ext u
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, (Finset.mem_filter.1 hzf).2]
    have hiid : iid p N x = iid p N z := by
      rw [iid_apply_eq_prod_pow, iid_apply_eq_prod_pow, (Finset.mem_filter.1 hzf).2]
    rw [← hiid, hfeq]
  have hfilt : (Finset.univ.filter fun z : Fin N → α => z ∈ fiber x ∧ take z = y) =
      (fiber x).filter fun z => take z = y := by
    ext z
    simp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_congr rfl hconst,
    Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Unwrapping the empirical histogram of `N ≥ k'` i.i.d. samples recovers `k'` exact i.i.d.
samples. -/
private theorem iid_map_occurrenceCount_bind_samplePrefix_of_le {α : Type*} [Fintype α]
    [DecidableEq α] (p : PMF α) {N k' : ℕ} (h : k' ≤ N) :
    ((iid p N).map (fun x => occurrenceCount x)).bind (samplePrefix k') =
      (iid p k').map Option.some := by
  rw [PMF.bind_map]
  ext o
  cases o with
  | none =>
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun _ => by simp), PMF.bind_apply,
      tsum_eq_zero_iff.mpr]
    intro x
    have hk_le : k' ≤ ∑ a, occurrenceCount x a := (sum_occurrenceCount x).symm ▸ h
    have h0 : samplePrefix k' (occurrenceCount x) none = 0 := by
      unfold samplePrefix
      simp only [hk_le, ↓reduceDIte]
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      intro z
      simp
    dsimp only [Function.comp]
    rw [h0, mul_zero]
  | some y =>
    have hRHS : ((iid p k').map Option.some) (some y) = iid p k' y := by simp [PMF.map_apply]
    rw [hRHS, ← iid_map_take h p, PMF.map_apply, tsum_fintype, PMF.bind_apply, tsum_fintype]
    let fiber (x : Fin N → α) : Finset (Fin N → α) :=
      Finset.univ.filter fun z => occurrenceCount z = occurrenceCount x
    have hfiber_pos (x : Fin N → α) : ((fiber x).card : ℝ≥0∞) ≠ 0 := by
      have hmem : x ∈ fiber x := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      exact Nat.cast_ne_zero.mpr (Finset.card_pos.2 ⟨x, hmem⟩).ne'
    dsimp only [Function.comp]
    simp_rw [iid_mul_samplePrefix_eq_sum p h _ y]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hzy
    · have htake : (fun i : Fin k' => z ⟨i.val, lt_of_lt_of_le i.isLt h⟩) = y := hzy.symm
      simp only [htake, and_true]
      have hfilt : (Finset.univ.filter fun x : Fin N → α => z ∈ fiber x) = fiber z := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, eq_comm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_div_cancel (hfiber_pos z) (ENNReal.natCast_ne_top _)]
    · have hne : (fun i : Fin k' => z ⟨i.val, lt_of_lt_of_le i.isLt h⟩) ≠ y :=
        fun hEq => hzy hEq.symm
      exact Finset.sum_eq_zero fun x _ => by simp [hne]

private theorem iid_map_occurrenceCount_bind_samplePrefix_of_lt {α : Type*} [Fintype α]
    [DecidableEq α] (p : PMF α) {N k' : ℕ} (h : N < k') :
    ((iid p N).map (fun x => occurrenceCount x)).bind (samplePrefix k') = PMF.pure none := by
  rw [PMF.bind_map]
  have hpt (x : Fin N → α) : samplePrefix k' (occurrenceCount x) = PMF.pure none := by
    have hnot : ¬ k' ≤ ∑ a, occurrenceCount x a := by
      rw [sum_occurrenceCount]
      omega
    unfold samplePrefix
    simp only [hnot, ↓reduceDIte]
  change (iid p N).bind (fun x => samplePrefix k' (occurrenceCount x)) = PMF.pure none
  simp_rw [hpt]
  exact PMF.bind_const _ _

/-- Histogram-level randomized decision rule induced by a fixed-sample `k'`-closeness tester `T`.
It unwraps `k'` prefix samples from each histogram when both have total count `≥ k'` and runs `T`,
returning `false` otherwise. -/
private noncomputable def poissonClosenessRule {α : Type*} [Fintype α] [DecidableEq α] {k' : ℕ}
    (T : (Fin k' → α) → (Fin k' → α) → PMF Bool) (c₁ c₂ : α → ℕ) : PMF Bool :=
  (samplePrefix k' c₁).bind fun ox =>
    (samplePrefix k' c₂).bind fun oy =>
      match ox, oy with
      | some x, some y => T x y
      | _, _ => PMF.pure false

private theorem tsum_ite_le_poissonPMF (r : ℝ) (hr : 0 ≤ r) (k' : ℕ) :
    ∑' N : ℕ, (if k' ≤ N then (poissonPMF r hr N).toReal else 0) =
      1 - ∑ n ∈ Finset.range k', (poissonPMF r hr n).toReal := by
  have hs1 : Summable fun N : ℕ => if N < k' then (poissonPMF r hr N).toReal else 0 :=
    (summable_toReal (poissonPMF r hr)).of_nonneg_of_le
      (fun _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  have hs2 : Summable fun N : ℕ => if k' ≤ N then (poissonPMF r hr N).toReal else 0 :=
    (summable_toReal (poissonPMF r hr)).of_nonneg_of_le
      (fun _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl])
      (fun _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
  have hadd := hs1.tsum_add hs2
  have hpt : (fun N : ℕ => (if N < k' then (poissonPMF r hr N).toReal else 0) +
      (if k' ≤ N then (poissonPMF r hr N).toReal else 0)) =
      fun N => (poissonPMF r hr N).toReal := by
    funext N
    by_cases hN : N < k'
    · simp [hN, Nat.not_le.2 hN]
    · simp [hN, Nat.le_of_not_lt hN]
  have hfin : ∑' N : ℕ, (if N < k' then (poissonPMF r hr N).toReal else 0) =
      ∑ n ∈ Finset.range k', (poissonPMF r hr n).toReal := by
    rw [tsum_eq_sum (s := Finset.range k')]
    · exact Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.1 hn]
    · intro n hn
      rw [Finset.mem_range] at hn
      simp [hn]
  rw [hpt, hfin, tsum_toReal] at hadd
  linarith

private theorem poissonHist_bind_samplePrefix_some {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hS : 0 < ∑ a, w a) (k : ℝ) (hk : 0 ≤ k) (k' : ℕ)
    (x : Fin k' → α) :
    (((poissonHist w hw k hk).bind (samplePrefix k')) (some x)).toReal =
      (1 - ∑ n ∈ Finset.range k',
        (poissonPMF (k * ∑ a, w a) (mul_nonneg hk hS.le) n).toReal) *
        (iid (normWeightPMF w hw hS) k' x).toReal := by
  set r : ℝ := k * ∑ a, w a
  have hr : 0 ≤ r := mul_nonneg hk hS.le
  set p := normWeightPMF w hw hS
  have hPeq : (poissonHist w hw k hk).bind (samplePrefix k') =
      (poissonPMF r hr).bind fun N =>
        if k' ≤ N then (iid p k').map Option.some else PMF.pure none := by
    rw [poissonHist_eq_bind_iid w hw hS k hk, PMF.bind_bind]
    congr 1 with N : 1
    split_ifs with h
    · exact iid_map_occurrenceCount_bind_samplePrefix_of_le p h
    · exact iid_map_occurrenceCount_bind_samplePrefix_of_lt p (Nat.lt_of_not_ge h)
  rw [hPeq, bind_apply_toReal_tsum]
  have hpt : (fun N : ℕ => (poissonPMF r hr N).toReal *
      ((if k' ≤ N then (iid p k').map Option.some else PMF.pure none) (some x)).toReal) =
      fun N => (if k' ≤ N then (poissonPMF r hr N).toReal else 0) * (iid p k' x).toReal := by
    funext N
    split_ifs with hN
    · simp [PMF.map_apply]
    · simp
  rw [hpt, tsum_mul_right, tsum_ite_le_poissonPMF]

private theorem poissonClosenessRule_bind_eq_mul_acceptProb₂ {α : Type*} [Fintype α] [DecidableEq α]
    {k' : ℕ} (T : (Fin k' → α) → (Fin k' → α) → PMF Bool)
    (w₁ w₂ : α → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a)
    (hS₁ : 0 < ∑ a, w₁ a) (hS₂ : 0 < ∑ a, w₂ a) {k : ℝ} (hk : 0 ≤ k) :
    (((poissonHist w₁ hw₁ k hk).bind fun c₁ =>
        (poissonHist w₂ hw₂ k hk).bind fun c₂ => poissonClosenessRule T c₁ c₂) true).toReal =
      (1 - ∑ n ∈ Finset.range k',
          (poissonPMF (k * ∑ a, w₁ a) (mul_nonneg hk hS₁.le) n).toReal) *
      (1 - ∑ n ∈ Finset.range k',
          (poissonPMF (k * ∑ a, w₂ a) (mul_nonneg hk hS₂.le) n).toReal) *
        acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂) := by
  set P₁ := (poissonHist w₁ hw₁ k hk).bind (samplePrefix k')
  set P₂ := (poissonHist w₂ hw₂ k hk).bind (samplePrefix k')
  have hbind : ((poissonHist w₁ hw₁ k hk).bind fun c₁ =>
      (poissonHist w₂ hw₂ k hk).bind fun c₂ => poissonClosenessRule T c₁ c₂) =
      P₁.bind fun ox => P₂.bind fun oy => match ox, oy with
        | some x, some y => T x y
        | _, _ => PMF.pure false := by
    simp only [poissonClosenessRule, P₁, P₂, PMF.bind_bind]
    congr 1 with c₁ : 1
    rw [PMF.bind_comm]
  rw [hbind, bind_apply_toReal, Fintype.sum_option]
  have hnone_top : (P₂.bind (fun oy => match (none : Option (Fin k' → α)), oy with
        | some x, some y => T x y
        | _, _ => PMF.pure false) true).toReal = 0 := by
    rw [bind_apply_toReal]
    refine Finset.sum_eq_zero fun oy _ => ?_
    cases oy <;> simp
  have hsome_inner (x : Fin k' → α) :
      (P₂.bind (fun oy => match some x, oy with
        | some x, some y => T x y
        | _, _ => PMF.pure false) true).toReal =
      ∑ y : Fin k' → α, (P₂ (some y)).toReal * (T x y true).toReal := by
    rw [bind_apply_toReal, Fintype.sum_option]
    simp
  rw [hnone_top, mul_zero, zero_add]
  simp_rw [hsome_inner, acceptProb₂_eq_sum]
  set q₁ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₁ a) (mul_nonneg hk hS₁.le) n).toReal
  set q₂ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₂ a) (mul_nonneg hk hS₂.le) n).toReal
  have hpt (x : Fin k' → α) :
      (P₁ (some x)).toReal * ∑ y : Fin k' → α, (P₂ (some y)).toReal * (T x y true).toReal =
        (1 - q₁) * (1 - q₂) *
        ∑ y : Fin k' → α, (iid (normWeightPMF w₁ hw₁ hS₁) k' x).toReal *
          (iid (normWeightPMF w₂ hw₂ hS₂) k' y).toReal * (T x y true).toReal := by
    have hP₁ : (P₁ (some x)).toReal = (1 - q₁) * (iid (normWeightPMF w₁ hw₁ hS₁) k' x).toReal :=
      poissonHist_bind_samplePrefix_some w₁ hw₁ hS₁ k hk k' x
    have hP₂ (y : Fin k' → α) :
        (P₂ (some y)).toReal = (1 - q₂) * (iid (normWeightPMF w₂ hw₂ hS₂) k' y).toReal :=
      poissonHist_bind_samplePrefix_some w₂ hw₂ hS₂ k hk k' y
    rw [hP₁, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hP₂ y]
    ring
  simp_rw [hpt, ← Finset.mul_sum]

/-- Poissonized coupling bound for closeness testers: running `poissonClosenessRule T` on
independent `poissonHist` histograms of `(w₁, w₂)` at rate `k` agrees with `acceptProb₂ T` on the
normalized distributions `(normWeightPMF w₁, normWeightPMF w₂)` up to the Chebyshev lower-tail
failure probability `4 / (k * ∑ w₁) + 4 / (k * ∑ w₂)`. -/
private theorem abs_poissonClosenessRule_sub_acceptProb₂_le {α : Type*} [Fintype α] [DecidableEq α]
    {k' : ℕ} (T : (Fin k' → α) → (Fin k' → α) → PMF Bool)
    (w₁ w₂ : α → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a)
    (hS₁ : 0 < ∑ a, w₁ a) (hS₂ : 0 < ∑ a, w₂ a) {k : ℝ} (hk : 0 < k)
    (hk₁ : (k' : ℝ) ≤ k * (∑ a, w₁ a) / 2) (hk₂ : (k' : ℝ) ≤ k * (∑ a, w₂ a) / 2) :
    |(((poissonHist w₁ hw₁ k hk.le).bind fun c₁ =>
        (poissonHist w₂ hw₂ k hk.le).bind fun c₂ =>
          poissonClosenessRule T c₁ c₂) true).toReal -
      acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂)| ≤
      4 / (k * ∑ a, w₁ a) + 4 / (k * ∑ a, w₂ a) := by
  rw [poissonClosenessRule_bind_eq_mul_acceptProb₂ T w₁ w₂ hw₁ hw₂ hS₁ hS₂ hk.le]
  set q₁ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₁ a) (mul_nonneg hk.le hS₁.le) n).toReal
  set q₂ := ∑ n ∈ Finset.range k',
    (poissonPMF (k * ∑ a, w₂ a) (mul_nonneg hk.le hS₂.le) n).toReal
  have hq_bounds (r : ℝ) (hr : 0 < r) :
      0 ≤ ∑ n ∈ Finset.range k', (poissonPMF r hr.le n).toReal ∧
      ∑ n ∈ Finset.range k', (poissonPMF r hr.le n).toReal ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, ?_⟩
    have := (summable_toReal (poissonPMF r hr.le)).sum_le_tsum (Finset.range k')
      (fun _ _ => ENNReal.toReal_nonneg)
    rwa [tsum_toReal] at this
  have ⟨hq₁_nn, hq₁_le1⟩ := hq_bounds (k * ∑ a, w₁ a) (mul_pos hk hS₁)
  have ⟨hq₂_nn, hq₂_le1⟩ := hq_bounds (k * ∑ a, w₂ a) (mul_pos hk hS₂)
  have hq₁_tail : q₁ ≤ 4 / (k * ∑ a, w₁ a) :=
    sum_range_poissonPMF_le_four_div (mul_pos hk hS₁) (by linarith)
  have hq₂_tail : q₂ ≤ 4 / (k * ∑ a, w₂ a) :=
    sum_range_poissonPMF_le_four_div (mul_pos hk hS₂) (by linarith)
  have hacc0 : 0 ≤ acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂) :=
    acceptProb₂_nonneg _ _ _
  have hacc1 : acceptProb₂ T (normWeightPMF w₁ hw₁ hS₁) (normWeightPMF w₂ hw₂ hS₂) ≤ 1 :=
    acceptProb₂_le_one _ _ _
  have hprod_le : (1 - q₁) * (1 - q₂) ≤ 1 := by nlinarith
  have hprod_ge : 1 - (q₁ + q₂) ≤ (1 - q₁) * (1 - q₂) := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- Equivalence reorganizing a pair of histograms on `Fin m × Bool` into per-pair 4-tuples of
counts `Fin m → (ℕ × ℕ) × (ℕ × ℕ)`. -/
private def pairHistEquiv (m : ℕ) :
    ((Fin m × Bool → ℕ) × (Fin m × Bool → ℕ)) ≃ (Fin m → (ℕ × ℕ) × (ℕ × ℕ)) where
  toFun
    | (c₁, c₂) => fun j => ((c₁ (j, false), c₁ (j, true)), (c₂ (j, false), c₂ (j, true)))
  invFun h :=
    (fun ⟨j, b⟩ => match h j with | ((x₀, x₁), _) => if b then x₁ else x₀,
     fun ⟨j, b⟩ => match h j with | (_, (y₀, y₁)) => if b then y₁ else y₀)
  left_inv
    | (c₁, c₂) => by ext ⟨j, b⟩ <;> cases b <;> rfl
  right_inv h := by
    funext j
    rfl

private theorem bind4_pmf_apply {α β γ δ : Type*} (p₀ : PMF α) (p₁ : PMF β) (q₀ : PMF γ)
    (q₁ : PMF δ) (a₀ : α) (a₁ : β) (b₀ : γ) (b₁ : δ) :
    (p₀.bind fun x₀ => p₁.bind fun x₁ => q₀.bind fun y₀ =>
      q₁.map fun y₁ => ((x₀, x₁), (y₀, y₁))) ((a₀, a₁), (b₀, b₁)) =
      p₀ a₀ * p₁ a₁ * q₀ b₀ * q₁ b₁ := by
  rw [PMF.bind_apply, tsum_eq_single a₀]
  · rw [PMF.bind_apply, tsum_eq_single a₁]
    · rw [PMF.bind_apply, tsum_eq_single b₀]
      · rw [PMF.map_apply, tsum_eq_single b₁]
        · simp [mul_assoc]
        · intro y₁ hy₁
          simp [Prod.ext_iff, Ne.symm hy₁]
      · intro y₀ hy₀
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
        intro y₁
        simp [Prod.ext_iff, Ne.symm hy₀]
    · intro x₁ hx₁
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro y₀
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro y₁
      simp [Prod.ext_iff, Ne.symm hx₁]
  · intro x₀ hx₀
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro x₁
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y₀
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y₁
    simp [Prod.ext_iff, Ne.symm hx₀]

/-- Paired independent `poissonHist` laws on `Fin m × Bool` factor through `pairHistEquiv m` into
an independent `piFin` product over `Fin m`. -/
private theorem poissonHist_pair_map_equiv {m : ℕ}
    (w₁ w₂ : Fin m × Bool → ℝ) (hw₁ : ∀ a, 0 ≤ w₁ a) (hw₂ : ∀ a, 0 ≤ w₂ a)
    (k : ℝ) (hk : 0 ≤ k) :
    ((poissonHist w₁ hw₁ k hk).bind fun c₁ =>
      (poissonHist w₂ hw₂ k hk).map fun c₂ => pairHistEquiv m (c₁, c₂)) =
    piFin fun j : Fin m =>
      (poissonPMF (k * w₁ (j, false)) (mul_nonneg hk (hw₁ _))).bind fun x₀ =>
      (poissonPMF (k * w₁ (j, true)) (mul_nonneg hk (hw₁ _))).bind fun x₁ =>
      (poissonPMF (k * w₂ (j, false)) (mul_nonneg hk (hw₂ _))).bind fun y₀ =>
      (poissonPMF (k * w₂ (j, true)) (mul_nonneg hk (hw₂ _))).map fun y₁ =>
        ((x₀, x₁), (y₀, y₁)) := by
  ext h
  set c₁ := ((pairHistEquiv m).symm h).1
  set c₂ := ((pairHistEquiv m).symm h).2
  have hLHS : ((poissonHist w₁ hw₁ k hk).bind fun d₁ =>
      (poissonHist w₂ hw₂ k hk).map fun d₂ => pairHistEquiv m (d₁, d₂)) h =
      poissonHist w₁ hw₁ k hk c₁ * poissonHist w₂ hw₂ k hk c₂ := by
    rw [PMF.bind_apply, tsum_eq_single c₁]
    · rw [PMF.map_apply, tsum_eq_single c₂]
      · simp [c₁, c₂]
      · intro d₂ hd₂
        simp only [ite_eq_right_iff]
        intro hEq
        have := congrArg (pairHistEquiv m).symm hEq
        simp only [Equiv.symm_apply_apply] at this
        exact absurd (congrArg Prod.snd this.symm) hd₂
    · intro d₁ hd₁
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro d₂
      simp only [ite_eq_right_iff]
      intro hEq
      have := congrArg (pairHistEquiv m).symm hEq
      simp only [Equiv.symm_apply_apply] at this
      exact absurd (congrArg Prod.fst this.symm) hd₁
  rw [hLHS, poissonHist_apply, poissonHist_apply, Fintype.prod_prod_type, Fintype.prod_prod_type,
    piFin_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.prod_bool, Fintype.prod_bool]
  rcases hj : h j with ⟨⟨a₀, a₁⟩, ⟨b₀, b₁⟩⟩
  rw [bind4_pmf_apply]
  have hc₁ : c₁ (j, true) = a₁ ∧ c₁ (j, false) = a₀ := by simp [c₁, pairHistEquiv, hj]
  have hc₂ : c₂ (j, true) = b₁ ∧ c₂ (j, false) = b₀ := by simp [c₂, pairHistEquiv, hj]
  rw [hc₁.1, hc₁.2, hc₂.1, hc₂.2]
  ring

end Poissonization

/-! ### Part 2: Countable-type Hellinger helpers -/

section CountableHellinger

/-- Tensorization of the Bhattacharyya coefficient over `piFin` on an arbitrary coordinate type. -/
private theorem bhattacharyya_piFin {α : Type*} :
    ∀ {m : ℕ} (p q : Fin m → PMF α),
      bhattacharyya (piFin p) (piFin q) = ∏ i, bhattacharyya (p i) (q i)
  | 0, _, _ => by
    rw [Fin.prod_univ_zero, bhattacharyya_eq_tsum, tsum_eq_single Fin.elim0]
    · simp [piFin]
    · intro x hx
      exact absurd (Subsingleton.elim x Fin.elim0) hx
  | m + 1, p, q => by
    rw [Fin.prod_univ_succ, ← bhattacharyya_piFin (fun j => p j.succ) (fun j => q j.succ),
      bhattacharyya_eq_tsum, bhattacharyya_eq_tsum, bhattacharyya_eq_tsum]
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => α).tsum_eq]
    have hpt : ∀ x : α × (Fin m → α),
        Real.sqrt (((piFin p (Fin.cons x.1 x.2)).toReal) * ((piFin q (Fin.cons x.1 x.2)).toReal)) =
          Real.sqrt ((p 0 x.1).toReal * (q 0 x.1).toReal) *
            Real.sqrt (((piFin (fun j => p j.succ) x.2).toReal) *
              ((piFin (fun j => q j.succ) x.2).toReal)) := fun ⟨a, v⟩ => by
      simp only [piFin_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ENNReal.toReal_mul]
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      congr 1
      ring
    have hprod_sum : Summable fun x : α × (Fin m → α) =>
        Real.sqrt ((p 0 x.1).toReal * (q 0 x.1).toReal) *
          Real.sqrt (((piFin (fun j => p j.succ) x.2).toReal) *
            ((piFin (fun j => q j.succ) x.2).toReal)) := by
      have h0 := (summable_sqrt_toReal_mul (piFin p) (piFin q)).comp_injective
        (Fin.consEquiv fun _ : Fin (m + 1) => α).injective
      simpa only [Function.comp_def, Fin.consEquiv_apply, hpt] using h0
    simp_rw [Fin.consEquiv_apply, hpt]
    exact (Summable.tsum_mul_tsum (summable_sqrt_toReal_mul (p 0) (q 0))
      (summable_sqrt_toReal_mul (piFin fun j => p j.succ) (piFin fun j => q j.succ))
      hprod_sum).symm

/-- Subadditivity of squared Hellinger distance over `piFin` on an arbitrary coordinate type. -/
private theorem hellingerSq_piFin_le_sum {α : Type*} :
    ∀ {m : ℕ} (p q : Fin m → PMF α),
      hellingerSq (piFin p) (piFin q) ≤ ∑ i, hellingerSq (p i) (q i)
  | 0, _, _ => by
    simp [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_piFin]
  | m + 1, p, q => by
    have hih := hellingerSq_piFin_le_sum (fun j : Fin m => p j.succ) (fun j => q j.succ)
    simp_rw [hellingerSq_eq_one_sub_bhattacharyya] at hih ⊢
    rw [bhattacharyya_piFin, Fin.prod_univ_succ, Fin.sum_univ_succ, ← bhattacharyya_piFin]
    have h0 := bhattacharyya_nonneg (p 0) (q 0)
    have h1 := bhattacharyya_le_one (p 0) (q 0)
    have ht0 := bhattacharyya_nonneg (piFin fun j => p j.succ) (piFin fun j => q j.succ)
    have ht1 := bhattacharyya_le_one (piFin fun j => p j.succ) (piFin fun j => q j.succ)
    nlinarith

/-- Distinguishing advantage of a Boolean kernel on an arbitrary input type is at most
`√(2 * hellingerSq p q)` by data processing of Hellinger distance. -/
private theorem abs_bind_bool_sub_le_sqrt_two_mul_hellingerSq {α : Type*}
    (p q : PMF α) (K : α → PMF Bool) :
    |((p.bind K) true).toReal - ((q.bind K) true).toReal| ≤
      Real.sqrt (2 * hellingerSq p q) := by
  rw [← dist_bool]
  calc dist (p.bind K) (q.bind K)
      ≤ Real.sqrt 2 * hellingerDist (p.bind K) (q.bind K) :=
        dist_le_sqrt_two_mul_hellingerDist _ _
    _ ≤ Real.sqrt 2 * hellingerDist p q :=
        mul_le_mul_of_nonneg_left (hellingerDist_bind_le p q K) (Real.sqrt_nonneg 2)
    _ = Real.sqrt (2 * hellingerSq p q) := by
        rw [hellingerDist_eq_sqrt_hellingerSq, ← Real.sqrt_mul (by norm_num)]

/-- Pointwise χ² upper bound on squared Hellinger distance for arbitrary types. -/
private theorem two_mul_hellingerSq_le_tsum_sq_div {α : Type*} (p q : PMF α)
    (hq : ∀ a, (p a).toReal ≠ 0 → 0 < (q a).toReal)
    (hsum : Summable fun a => ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal) :
    2 * hellingerSq p q ≤ ∑' a, ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal := by
  have hpt (a : α) : (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 ≤
      ((p a).toReal - (q a).toReal) ^ 2 / (q a).toReal := by
    by_cases hqa : (q a).toReal = 0
    · have hpa : (p a).toReal = 0 := by
        by_contra hne
        linarith [hq a hne]
      simp [hpa, hqa]
    · have hqpos : 0 < (q a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hqa)
      rw [le_div_iff₀ hqpos]
      have hdiff : (p a).toReal - (q a).toReal =
          (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) *
            (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) := by
        nlinarith [Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := p a)),
          Real.mul_self_sqrt hqpos.le]
      have hge : (q a).toReal ≤ (Real.sqrt (p a).toReal + Real.sqrt (q a).toReal) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (p a).toReal, Real.sqrt_nonneg (q a).toReal,
          Real.mul_self_sqrt hqpos.le]
      rw [hdiff, mul_pow]
      exact mul_le_mul_of_nonneg_left hge (sq_nonneg _)
  rw [hellingerSq_eq_tsum]
  have h2 : 2 * ((∑' a, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2) / 2) =
      ∑' a, (Real.sqrt (p a).toReal - Real.sqrt (q a).toReal) ^ 2 := by ring
  rw [h2]
  exact (hsum.of_nonneg_of_le (fun _ => sq_nonneg _) hpt).tsum_le_tsum hpt hsum

end CountableHellinger

/-! ### Part 3: Domain restriction and paired heavy–light prior -/

private theorem pos_of_isClosenessTester {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    {T : (Fin k → α) → (Fin k → α) → PMF Bool} {ε : ℝ} (hT : IsClosenessTester T ε) :
    0 < ε := by
  by_contra h
  push Not at h
  let p : PMF α := PMF.pure (Classical.arbitrary α)
  have hacc := hT.accept p
  have hrej := hT.reject p p (by simpa [dist_self] using h)
  linarith

private theorem isClosenessTester_comap_embedding {α β : Type*} [Fintype α] [Fintype β]
    {k : ℕ} {T : (Fin k → β) → (Fin k → β) → PMF Bool} {ε : ℝ}
    (hT : IsClosenessTester T ε) (e : α ↪ β) :
    IsClosenessTester (fun x y => T (fun i => e (x i)) (fun i => e (y i))) ε where
  accept p := by
    have heq : acceptProb₂ (fun x y => T (fun i => e (x i)) (fun i => e (y i))) p p =
        acceptProb₂ T (p.map e) (p.map e) := by
      simp only [acceptProb₂_eq, iid_map, PMF.bind_map]
      rfl
    rw [heq]
    exact hT.accept (p.map e)
  reject p q hpq := by
    have heq : acceptProb₂ (fun x y => T (fun i => e (x i)) (fun i => e (y i))) p q =
        acceptProb₂ T (p.map e) (q.map e) := by
      simp only [acceptProb₂_eq, iid_map, PMF.bind_map]
      rfl
    rw [heq]
    exact hT.reject (p.map e) (q.map e)
      (by rwa [Cslib.Probability.PMF.dist_map_of_injective p q e.injective])

/-- Per-pair prior on `Option Bool`: `none` (heavy) with probability `r`, and `some false` /
`some true` (light) each with probability `(1 - r) / 2`. -/
private noncomputable def pairPrior (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : PMF (Option Bool) :=
  PMF.ofFintype
    (fun s => match s with | none => ENNReal.ofReal r | some _ => ENNReal.ofReal ((1 - r) / 2))
    (by
      rw [Fintype.sum_option, Fintype.sum_bool, ← ENNReal.ofReal_add (by linarith) (by linarith),
        ← ENNReal.ofReal_add hr0 (by linarith)]
      have h1 : r + ((1 - r) / 2 + (1 - r) / 2) = 1 := by ring
      rw [h1, ENNReal.ofReal_one])

private theorem pairPrior_none_toReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (pairPrior r hr0 hr1 none).toReal = r := by
  simp [pairPrior, ENNReal.toReal_ofReal hr0]

private theorem pairPrior_some_toReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (b : Bool) :
    (pairPrior r hr0 hr1 (some b)).toReal = (1 - r) / 2 := by
  simp [pairPrior, ENNReal.toReal_ofReal (show 0 ≤ (1 - r) / 2 by linarith)]

/-- Unnormalized weight of the first distribution on one pair `(false, true)`. -/
private def pairW₁ (a ℓ : ℝ) : Option Bool → Bool → ℝ
  | none, _ => a
  | some σ, b => if b = σ then ℓ else 0

/-- Unnormalized weight of the second distribution on one pair `(false, true)`: equal to `pairW₁`
when `eq = true` (`H₀`), and flipped on light pairs when `eq = false` (`H₁`). -/
private def pairW₂ (a ℓ : ℝ) (eq : Bool) : Option Bool → Bool → ℝ
  | none, _ => a
  | some σ, b => if b = (if eq then σ else !σ) then ℓ else 0

private theorem pairW₁_nonneg {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (s : Option Bool) (b : Bool) :
    0 ≤ pairW₁ a ℓ s b := by
  cases s with
  | none => exact ha
  | some σ =>
    simp only [pairW₁]
    split_ifs <;> [exact hℓ; exact le_rfl]

private theorem pairW₂_nonneg {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (eq : Bool)
    (s : Option Bool) (b : Bool) : 0 ≤ pairW₂ a ℓ eq s b := by
  cases s with
  | none => exact ha
  | some σ =>
    simp only [pairW₂]
    split_ifs <;> linarith

private theorem pairW₂_true_eq (a ℓ : ℝ) (s : Option Bool) (b : Bool) :
    pairW₂ a ℓ true s b = pairW₁ a ℓ s b := by
  cases s <;> simp [pairW₁, pairW₂]

/-- Full unnormalized weights on `Fin m × Bool` induced by pair states `z : Fin m → Option Bool`. -/
private def cdvvW₁ {m : ℕ} (a ℓ : ℝ) (z : Fin m → Option Bool) : Fin m × Bool → ℝ :=
  fun p => pairW₁ a ℓ (z p.1) p.2

private def cdvvW₂ {m : ℕ} (a ℓ : ℝ) (eq : Bool) (z : Fin m → Option Bool) : Fin m × Bool → ℝ :=
  fun p => pairW₂ a ℓ eq (z p.1) p.2

private theorem cdvvW₁_nonneg {m : ℕ} {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ)
    (z : Fin m → Option Bool) (p : Fin m × Bool) : 0 ≤ cdvvW₁ a ℓ z p :=
  pairW₁_nonneg ha hℓ (z p.1) p.2

private theorem cdvvW₂_nonneg {m : ℕ} {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (eq : Bool)
    (z : Fin m → Option Bool) (p : Fin m × Bool) : 0 ≤ cdvvW₂ a ℓ eq z p :=
  pairW₂_nonneg ha hℓ eq (z p.1) p.2

/-- Number of heavy pairs in `z : Fin m → Option Bool`. -/
private def heavyCount {m : ℕ} (z : Fin m → Option Bool) : ℕ :=
  #{j : Fin m | z j = none}

private theorem card_filter_ne_none {m : ℕ} (z : Fin m → Option Bool) :
    #{j : Fin m | ¬ z j = none} = m - heavyCount z := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => z j = none)
  simp only [card_univ, Fintype.card_fin] at h
  have : heavyCount z = #{j : Fin m | z j = none} := rfl
  omega

/-- Exact total weight formula for `cdvvW₁` and `cdvvW₂`: both equal
`heavyCount z * (2 * a) + (m - heavyCount z) * ℓ`. -/
private theorem sum_cdvvW₁_eq {m : ℕ} (a ℓ : ℝ) (z : Fin m → Option Bool) :
    ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p =
      (heavyCount z : ℝ) * (2 * a) + ((m - heavyCount z : ℕ) : ℝ) * ℓ := by
  rw [Fintype.sum_prod_type]
  have hpair (j : Fin m) : ∑ b : Bool, cdvvW₁ a ℓ z (j, b) =
      if z j = none then 2 * a else ℓ := by
    rw [Fintype.sum_bool]
    cases hz : z j with
    | none =>
      simp [cdvvW₁, pairW₁, hz]
      ring
    | some σ => cases σ <;> simp [cdvvW₁, pairW₁, hz]
  simp_rw [hpair, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, card_filter_ne_none]
  rfl

private theorem sum_cdvvW₂_eq {m : ℕ} (a ℓ : ℝ) (eq : Bool) (z : Fin m → Option Bool) :
    ∑ p : Fin m × Bool, cdvvW₂ a ℓ eq z p = ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  cases hz : z j with
  | none => simp [cdvvW₁, cdvvW₂, pairW₁, pairW₂, hz]
  | some σ => cases eq <;> cases σ <;> simp [cdvvW₁, cdvvW₂, pairW₁, pairW₂, hz]

/-- Under `H₁` (`eq = false`), the statistical distance between the normalized weights is
`((m - heavyCount z) * ℓ) / S`. -/
private theorem dist_normWeightPMF_cdvv_false {m : ℕ} {a ℓ : ℝ} (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ)
    (z : Fin m → Option Bool)
    (hS₁ : 0 < ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p)
    (hS₂ : 0 < ∑ p : Fin m × Bool, cdvvW₂ a ℓ false z p) :
    dist (normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha hℓ z) hS₁)
      (normWeightPMF (cdvvW₂ a ℓ false z) (cdvvW₂_nonneg ha hℓ false z) hS₂) =
      ((m - heavyCount z : ℕ) : ℝ) * ℓ / ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p := by
  set S := ∑ p : Fin m × Bool, cdvvW₁ a ℓ z p
  have hS_eq : ∑ p : Fin m × Bool, cdvvW₂ a ℓ false z p = S := sum_cdvvW₂_eq a ℓ false z
  rw [dist_eq, Fintype.sum_prod_type]
  have hpair (j : Fin m) :
      ∑ b : Bool,
        |(normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha hℓ z) hS₁ (j, b)).toReal -
          (normWeightPMF (cdvvW₂ a ℓ false z) (cdvvW₂_nonneg ha hℓ false z) hS₂ (j, b)).toReal| =
        if z j = none then 0 else 2 * (ℓ / S) := by
    have hS₁_eq : ∑ b, cdvvW₁ a ℓ z b = S := rfl
    rw [Fintype.sum_bool]
    simp only [normWeightPMF_apply_toReal, hS_eq, hS₁_eq]
    cases hz : z j with
    | none => simp [cdvvW₁, cdvvW₂, pairW₁, pairW₂, hz]
    | some σ =>
      cases σ <;> simp [cdvvW₁, cdvvW₂, pairW₁, pairW₂, hz,
        abs_of_nonneg (div_nonneg hℓ hS₁.le)] <;> ring
  simp_rw [hpair, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, zero_add,
    card_filter_ne_none]
  ring

/-- Single-pair Poissonized 4-tuple kernel given pair state `s : Option Bool`. -/
private noncomputable def pairPoissonKernel (a ℓ k : ℝ) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (eq : Bool) (s : Option Bool) : PMF ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (poissonPMF (k * pairW₁ a ℓ s false) (mul_nonneg hk (pairW₁_nonneg ha hℓ s false))).bind fun x₀ =>
  (poissonPMF (k * pairW₁ a ℓ s true) (mul_nonneg hk (pairW₁_nonneg ha hℓ s true))).bind fun x₁ =>
  (poissonPMF (k * pairW₂ a ℓ eq s false) (mul_nonneg hk (pairW₂_nonneg ha hℓ eq s false))).bind
    fun y₀ =>
  (poissonPMF (k * pairW₂ a ℓ eq s true) (mul_nonneg hk (pairW₂_nonneg ha hℓ eq s true))).map
    fun y₁ => ((x₀, x₁), (y₀, y₁))

private theorem pairPoissonKernel_apply (a ℓ k : ℝ) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (eq : Bool) (s : Option Bool) (x₀ x₁ y₀ y₁ : ℕ) :
    pairPoissonKernel a ℓ k ha hℓ hk eq s ((x₀, x₁), (y₀, y₁)) =
      poissonPMF (k * pairW₁ a ℓ s false) (mul_nonneg hk (pairW₁_nonneg ha hℓ s false)) x₀ *
      poissonPMF (k * pairW₁ a ℓ s true) (mul_nonneg hk (pairW₁_nonneg ha hℓ s true)) x₁ *
      poissonPMF (k * pairW₂ a ℓ eq s false) (mul_nonneg hk (pairW₂_nonneg ha hℓ eq s false)) y₀ *
      poissonPMF (k * pairW₂ a ℓ eq s true) (mul_nonneg hk (pairW₂_nonneg ha hℓ eq s true)) y₁ :=
  bind4_pmf_apply _ _ _ _ x₀ x₁ y₀ y₁

/-- Single-pair marginal Poissonized 4-tuple distribution under prior `pairPrior r`. -/
private noncomputable def singlePairHist (r a ℓ k : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k) (eq : Bool) : PMF ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (pairPrior r hr0 hr1).bind (pairPoissonKernel a ℓ k ha hℓ hk eq)

/-- Product prior over `Fin m → Option Bool` via `piFin`. -/
private noncomputable def cdvvPrior (m : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    PMF (Fin m → Option Bool) :=
  piFin fun _ : Fin m => pairPrior r hr0 hr1

/-- Product factorization of the mixture of paired Poissonized histograms into `piFin` of
`singlePairHist`. -/
private theorem cdvvPrior_bind_poissonHist_eq_piFin (m : ℕ) (r a ℓ k : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k) (eq : Bool) :
    ((cdvvPrior m r hr0 hr1).bind fun z =>
      (poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha hℓ z) k hk).bind fun c₁ =>
      (poissonHist (cdvvW₂ a ℓ eq z) (cdvvW₂_nonneg ha hℓ eq z) k hk).map fun c₂ =>
        pairHistEquiv m (c₁, c₂)) =
    piFin fun _ : Fin m => singlePairHist r a ℓ k hr0 hr1 ha hℓ hk eq := by
  ext h
  rw [PMF.bind_apply]
  have hfac (z : Fin m → Option Bool) :
      ((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha hℓ z) k hk).bind fun c₁ =>
        (poissonHist (cdvvW₂ a ℓ eq z) (cdvvW₂_nonneg ha hℓ eq z) k hk).map fun c₂ =>
          pairHistEquiv m (c₁, c₂)) =
      piFin fun j : Fin m => pairPoissonKernel a ℓ k ha hℓ hk eq (z j) :=
    poissonHist_pair_map_equiv (cdvvW₁ a ℓ z) (cdvvW₂ a ℓ eq z)
      (cdvvW₁_nonneg ha hℓ z) (cdvvW₂_nonneg ha hℓ eq z) k hk
  simp_rw [hfac]
  rw [tsum_fintype, piFin_apply]
  have hterm (z : Fin m → Option Bool) :
      cdvvPrior m r hr0 hr1 z *
        (piFin fun j : Fin m => pairPoissonKernel a ℓ k ha hℓ hk eq (z j)) h =
      ∏ j : Fin m, pairPrior r hr0 hr1 (z j) * pairPoissonKernel a ℓ k ha hℓ hk eq (z j) (h j) := by
    rw [cdvvPrior, piFin_apply, piFin_apply, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j s =>
    pairPrior r hr0 hr1 s * pairPoissonKernel a ℓ k ha hℓ hk eq s (h j))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [singlePairHist, PMF.bind_apply, tsum_fintype]

/-! ### Part 4: Single-pair Hellinger/χ² bound -/

private theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

private theorem tsum_pow_succ_div_factorial (x : ℝ) :
    (∑' n : ℕ, x ^ (n + 1) / ((n + 1).factorial : ℝ)) = Real.exp x - 1 := by
  have hsum : Summable fun n : ℕ => x ^ n / (n.factorial : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp x).summable
  have h := hsum.tsum_eq_zero_add
  rw [(NormedSpace.expSeries_div_hasSum_exp x).tsum_eq, ← Real.exp_eq_exp_ℝ] at h
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  linarith

private theorem summable_and_tsum_prod_pow_succ_div_factorial {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun p : ℕ × ℕ => (x ^ (p.1 + 1) / ((p.1 + 1).factorial : ℝ)) *
        (x ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ))) ∧
    (∑' p : ℕ × ℕ, (x ^ (p.1 + 1) / ((p.1 + 1).factorial : ℝ)) *
        (x ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ))) = (Real.exp x - 1) ^ 2 := by
  have hsf : Summable fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    (summable_nat_add_iff 1).2 (NormedSpace.expSeries_div_hasSum_exp x).summable
  have hnn : ∀ n : ℕ, 0 ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ) := fun _ => by positivity
  have hmul : Summable fun p : ℕ × ℕ =>
      (x ^ (p.1 + 1) / ((p.1 + 1).factorial : ℝ)) *
        (x ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ)) :=
    hsf.mul_of_nonneg hsf hnn hnn
  refine ⟨hmul, ?_⟩
  rw [hmul.tsum_prod' (fun u => hsf.mul_left (x ^ (u + 1) / ((u + 1).factorial : ℝ)))]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right, tsum_pow_succ_div_factorial x]
  ring

private theorem singlePairHist_apply_toReal {r a ℓ k : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) (eq : Bool) (x₀ x₁ y₀ y₁ : ℕ) :
    (singlePairHist r a ℓ k hr0 hr1 ha hℓ hk eq ((x₀, x₁), (y₀, y₁))).toReal =
      r * ((poissonPMF 1 zero_le_one x₀).toReal * (poissonPMF 1 zero_le_one x₁).toReal *
          (poissonPMF 1 zero_le_one y₀).toReal * (poissonPMF 1 zero_le_one y₁).toReal) +
      ((1 - r) / 2) *
        ((poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x₀).toReal * (if x₁ = 0 then 1 else 0) *
          (if eq then (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₀).toReal * (if y₁ = 0 then 1 else 0)
           else (if y₀ = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₁).toReal) +
         (if x₀ = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x₁).toReal *
          (if eq then (if y₀ = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₁).toReal
           else (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₀).toReal *
             (if y₁ = 0 then 1 else 0))) := by
  rw [singlePairHist, bind_apply_toReal, Fintype.sum_option, Fintype.sum_bool]
  simp only [pairPrior_none_toReal hr0 hr1, pairPrior_some_toReal hr0 hr1,
    pairPoissonKernel_apply, ENNReal.toReal_mul, pairW₁, pairW₂]
  have hzero (n : ℕ) : (poissonPMF (k * 0) (mul_nonneg hk le_rfl) n).toReal =
      if n = 0 then 1 else 0 := by
    have : k * 0 = 0 := mul_zero k
    simp only [this, poissonPMF_zero, PMF.pure_apply]
    split_ifs <;> simp
  have hka_fn (n : ℕ) :
      (poissonPMF (k * a) (mul_nonneg hk ha) n).toReal = (poissonPMF 1 zero_le_one n).toReal := by
    simp [hka]
  cases eq <;> simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    Bool.true_eq_false, hzero, hka_fn] <;> ring

private theorem singlePairHist_false_ge_heavy {r a ℓ k : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) (x₀ x₁ y₀ y₁ : ℕ) :
    r * ((poissonPMF 1 zero_le_one x₀).toReal * (poissonPMF 1 zero_le_one x₁).toReal *
        (poissonPMF 1 zero_le_one y₀).toReal * (poissonPMF 1 zero_le_one y₁).toReal) ≤
      (singlePairHist r a ℓ k hr0 hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal := by
  rw [singlePairHist_apply_toReal hr0 hr1 ha hℓ hk hka false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1r : 0 ≤ (1 - r) / 2 := by linarith
  have hite (n : ℕ) : (0 : ℝ) ≤ if n = 0 then 1 else 0 := by split_ifs <;> norm_num
  have hp (n : ℕ) : 0 ≤ (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) n).toReal := ENNReal.toReal_nonneg
  have hlight_nn : 0 ≤ ((1 - r) / 2) *
      ((poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x₀).toReal * (if x₁ = 0 then (1 : ℝ) else 0) *
        ((if y₀ = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₁).toReal) +
       (if x₀ = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x₁).toReal *
        ((poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₀).toReal * (if y₁ = 0 then 1 else 0))) := by
    positivity
  linarith

private theorem singlePairHist_sub_eq {r a ℓ k : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) (x₀ x₁ y₀ y₁ : ℕ) :
    (singlePairHist r a ℓ k hr0 hr1 ha hℓ hk true ((x₀, x₁), (y₀, y₁))).toReal -
      (singlePairHist r a ℓ k hr0 hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal =
      ((1 - r) / 2) *
        ((poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x₀).toReal * (if x₁ = 0 then 1 else 0) -
          (if x₀ = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x₁).toReal) *
        ((poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₀).toReal * (if y₁ = 0 then 1 else 0) -
          (if y₀ = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₁).toReal) := by
  rw [singlePairHist_apply_toReal hr0 hr1 ha hℓ hk hka true,
    singlePairHist_apply_toReal hr0 hr1 ha hℓ hk hka false]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Pointwise upper bound on the surviving cross-collision quadrants of `singlePairHist`. -/
private noncomputable def quadTerm (r δ : ℝ) (u v : ℕ) : ℝ :=
  (Real.exp 4 / (4 * r)) * ((δ ^ 2) ^ u / (u.factorial : ℝ)) *
    ((δ ^ 2) ^ v / (v.factorial : ℝ))

private noncomputable def quadBound (r δ : ℝ) : (ℕ × ℕ) × (ℕ × ℕ) → ℝ
  | ((u + 1, 0), (v + 1, 0)) => quadTerm r δ (u + 1) (v + 1)
  | ((0, u + 1), (0, v + 1)) => quadTerm r δ (u + 1) (v + 1)
  | ((u + 1, 0), (0, v + 1)) => quadTerm r δ (u + 1) (v + 1)
  | ((0, u + 1), (v + 1, 0)) => quadTerm r δ (u + 1) (v + 1)
  | _ => 0

private def quadEmbed : Fin 4 × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ)
  | (0, (u, v)) => ((u + 1, 0), (v + 1, 0))
  | (1, (u, v)) => ((0, u + 1), (0, v + 1))
  | (2, (u, v)) => ((u + 1, 0), (0, v + 1))
  | (3, (u, v)) => ((0, u + 1), (v + 1, 0))

private theorem quadEmbed_injective : Function.Injective quadEmbed := by
  rintro ⟨i, u₁, v₁⟩ ⟨j, u₂, v₂⟩ h
  fin_cases i <;> fin_cases j <;> simp only [quadEmbed, Prod.mk.injEq] at h
  all_goals rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  all_goals first | omega | exact congrArg₂ Prod.mk rfl (Prod.ext (by omega) (by omega))

private theorem quadBound_summable_and_tsum {r δ : ℝ} (hr0 : 0 < r) :
    Summable (quadBound r δ) ∧
      ∑' t, quadBound r δ t = (Real.exp 4 / r) * (Real.exp (δ ^ 2) - 1) ^ 2 := by
  obtain ⟨hmul_sum, hmul_tsum⟩ := summable_and_tsum_prod_pow_succ_div_factorial (sq_nonneg δ)
  let g : Fin 4 × (ℕ × ℕ) → ℝ := fun ⟨_, u, v⟩ =>
    (Real.exp 4 / (4 * r)) *
      (((δ ^ 2) ^ (u + 1) / ((u + 1).factorial : ℝ)) *
        ((δ ^ 2) ^ (v + 1) / ((v + 1).factorial : ℝ)))
  have hcomp : ∀ p : Fin 4 × (ℕ × ℕ), quadBound r δ (quadEmbed p) = g p := by
    rintro ⟨i, u, v⟩
    fin_cases i <;> simp only [quadEmbed, quadBound, quadTerm, g] <;> ring
  have hvanish (t : (ℕ × ℕ) × (ℕ × ℕ)) (ht : t ∉ Set.range quadEmbed) : quadBound r δ t = 0 := by
    rcases t with ⟨⟨x₀, x₁⟩, ⟨y₀, y₁⟩⟩
    rcases x₀ with _ | u <;> rcases x₁ with _ | u' <;>
      rcases y₀ with _ | v <;> rcases y₁ with _ | v'
    all_goals try rfl
    · exact absurd ⟨(1, (u', v')), rfl⟩ ht
    · exact absurd ⟨(3, (u', v)), rfl⟩ ht
    · exact absurd ⟨(2, (u, v')), rfl⟩ ht
    · exact absurd ⟨(0, (u, v)), rfl⟩ ht
  have hsum_g : Summable g := by
    have hg_nn : ∀ p : Fin 4 × (ℕ × ℕ), 0 ≤ g p := fun ⟨_, _, _⟩ => by
      dsimp only [g]
      positivity
    rw [summable_prod_of_nonneg hg_nn]
    exact ⟨fun _ => hmul_sum.mul_left _, Summable.of_finite⟩
  have hsum_q : Summable (quadBound r δ) :=
    (quadEmbed_injective.summable_iff hvanish).1
      (by simpa only [Function.comp_def, hcomp] using hsum_g)
  have hsupp : Function.support (quadBound r δ) ⊆ Set.range quadEmbed := fun t ht => by
    by_contra hnot
    exact ht (hvanish t hnot)
  refine ⟨hsum_q, ?_⟩
  rw [← quadEmbed_injective.tsum_eq hsupp]
  simp_rw [hcomp]
  rw [hsum_g.tsum_prod' (fun _ => hmul_sum.mul_left _), tsum_fintype]
  simp_rw [g, tsum_mul_left, hmul_tsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

private theorem singlePairHist_quad_step {r a ℓ k : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) {x₀ x₁ y₀ y₁ u v : ℕ}
    (habs : |(singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true ((x₀, x₁), (y₀, y₁))).toReal -
        (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal| =
      ((1 - r) / 2) * ((poissonPMF (k * ℓ) (mul_nonneg hk hℓ) (u + 1)).toReal *
        (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) (v + 1)).toReal))
    (hprod : (poissonPMF 1 zero_le_one x₀).toReal * (poissonPMF 1 zero_le_one x₁).toReal *
        (poissonPMF 1 zero_le_one y₀).toReal * (poissonPMF 1 zero_le_one y₁).toReal =
      (poissonPMF 1 zero_le_one (u + 1)).toReal * (poissonPMF 1 zero_le_one 0).toReal *
        (poissonPMF 1 zero_le_one (v + 1)).toReal * (poissonPMF 1 zero_le_one 0).toReal) :
    ((singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true ((x₀, x₁), (y₀, y₁))).toReal -
      (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal) ^ 2 /
      (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal ≤
      quadTerm r (k * ℓ) (u + 1) (v + 1) := by
  set δ := k * ℓ
  have hδ0 : 0 ≤ δ := mul_nonneg hk hℓ
  have hnum : ((singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true ((x₀, x₁), (y₀, y₁))).toReal -
      (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal) ^ 2 ≤
      (1 / 4) * ((δ ^ (u + 1) / ((u + 1).factorial : ℝ)) *
        (δ ^ (v + 1) / ((v + 1).factorial : ℝ))) ^ 2 := by
    rw [← sq_abs, habs, mul_pow]
    have h1r : ((1 - r) / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hp_le (n : ℕ) : (poissonPMF δ hδ0 n).toReal ≤ δ ^ n / (n.factorial : ℝ) := by
      rw [poissonPMF_apply_toReal, mul_div_assoc]
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (by linarith))
    have hsq_le := pow_le_pow_left₀ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (mul_le_mul (hp_le (u + 1)) (hp_le (v + 1)) ENNReal.toReal_nonneg (by positivity)) 2
    exact mul_le_mul h1r hsq_le (sq_nonneg _) (by norm_num)
  have hden : r * (Real.exp (-4) / (((u + 1).factorial : ℝ) * ((v + 1).factorial : ℝ))) ≤
      (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal := by
    have hge := singlePairHist_false_ge_heavy hr0.le hr1 ha hℓ hk hka x₀ x₁ y₀ y₁
    rw [hprod] at hge
    have hexp : Real.exp (-1 : ℝ) * Real.exp (-1) * Real.exp (-1) * Real.exp (-1) =
        Real.exp (-4) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have haux : (poissonPMF 1 zero_le_one (u + 1)).toReal * (poissonPMF 1 zero_le_one 0).toReal *
        (poissonPMF 1 zero_le_one (v + 1)).toReal * (poissonPMF 1 zero_le_one 0).toReal =
        Real.exp (-4) / (((u + 1).factorial : ℝ) * ((v + 1).factorial : ℝ)) := by
      simp only [poissonPMF_apply_toReal, one_pow, mul_one, Nat.factorial_zero, Nat.cast_one,
        div_one]
      rw [← hexp]
      ring
    rwa [haux] at hge
  calc ((singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true ((x₀, x₁), (y₀, y₁))).toReal -
          (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal) ^ 2 /
          (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal
      ≤ ((1 / 4) * ((δ ^ (u + 1) / ((u + 1).factorial : ℝ)) *
          (δ ^ (v + 1) / ((v + 1).factorial : ℝ))) ^ 2) /
        (r * (Real.exp (-4) / (((u + 1).factorial : ℝ) * ((v + 1).factorial : ℝ)))) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = quadTerm r δ (u + 1) (v + 1) := by
        dsimp only [quadTerm]
        have hfu : ((u + 1).factorial : ℝ) ≠ 0 := by positivity
        have hfv : ((v + 1).factorial : ℝ) ≠ 0 := by positivity
        rw [Real.exp_neg 4, ← pow_mul, ← pow_mul, mul_comm 2 (u + 1), mul_comm 2 (v + 1),
          pow_mul, pow_mul]
        field_simp

private theorem singlePairHist_chi_le_quadBound {r a ℓ k : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) (t : (ℕ × ℕ) × (ℕ × ℕ)) :
    ((singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true t).toReal -
      (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false t).toReal) ^ 2 /
      (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false t).toReal ≤
      quadBound r (k * ℓ) t := by
  rcases t with ⟨⟨x₀, x₁⟩, ⟨y₀, y₁⟩⟩
  have hdiff := singlePairHist_sub_eq hr0.le hr1 ha hℓ hk hka x₀ x₁ y₀ y₁
  have habs_fac (a b : ℕ) :
      |(poissonPMF (k * ℓ) (mul_nonneg hk hℓ) a).toReal * (if b = 0 then (1 : ℝ) else 0) -
        (if a = 0 then 1 else 0) * (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) b).toReal| =
      if a = 0 ∧ b ≠ 0 then (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) b).toReal
      else if a ≠ 0 ∧ b = 0 then (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) a).toReal
      else 0 := by
    rcases a with _ | a' <;> rcases b with _ | b' <;>
      simp [abs_of_nonneg ENNReal.toReal_nonneg]
  have habs_sub :
      |(singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true ((x₀, x₁), (y₀, y₁))).toReal -
        (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false ((x₀, x₁), (y₀, y₁))).toReal| =
      ((1 - r) / 2) *
        ((if x₀ = 0 ∧ x₁ ≠ 0 then (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x₁).toReal
          else if x₀ ≠ 0 ∧ x₁ = 0 then (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) x₀).toReal
          else 0) *
         (if y₀ = 0 ∧ y₁ ≠ 0 then (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₁).toReal
          else if y₀ ≠ 0 ∧ y₁ = 0 then (poissonPMF (k * ℓ) (mul_nonneg hk hℓ) y₀).toReal
          else 0)) := by
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (1 - r) / 2 by linarith),
      habs_fac x₀ x₁, habs_fac y₀ y₁, mul_assoc]
  rcases x₀ with _ | u <;> rcases x₁ with _ | u' <;>
    rcases y₀ with _ | v <;> rcases y₁ with _ | v'
  all_goals try
    rw [hdiff]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_mul, mul_zero,
      mul_one, one_mul, sub_self, sq, zero_div, quadBound, le_refl]
    done
  · change _ ≤ quadTerm r (k * ℓ) (u' + 1) (v' + 1)
    exact singlePairHist_quad_step hr0 hr1 ha hℓ hk hka (u := u') (v := v')
      (by simpa only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        and_true, true_and, ↓reduceIte] using habs_sub) (by ring)
  · change _ ≤ quadTerm r (k * ℓ) (u' + 1) (v + 1)
    exact singlePairHist_quad_step hr0 hr1 ha hℓ hk hka (u := u') (v := v)
      (by simpa only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        and_true, true_and, false_and, ↓reduceIte] using habs_sub) (by ring)
  · change _ ≤ quadTerm r (k * ℓ) (u + 1) (v' + 1)
    exact singlePairHist_quad_step hr0 hr1 ha hℓ hk hka (u := u) (v := v')
      (by simpa only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        and_true, true_and, false_and, ↓reduceIte] using habs_sub) (by ring)
  · change _ ≤ quadTerm r (k * ℓ) (u + 1) (v + 1)
    exact singlePairHist_quad_step hr0 hr1 ha hℓ hk hka (u := u) (v := v)
      (by simpa only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
        and_true, true_and, false_and, ↓reduceIte] using habs_sub) rfl

/-- Single-pair Hellinger/χ² bound: when `k * a = 1`, `0 < r ≤ 1`, and `δ = k * ℓ ∈ [0, 1]`,
`2 * hellingerSq (singlePairHist ... true) (singlePairHist ... false) ≤ 220 * δ ^ 4 / r`. -/
private theorem two_mul_hellingerSq_singlePairHist_le {r a ℓ k : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (ha : 0 ≤ a) (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hka : k * a = 1) (hδ1 : k * ℓ ≤ 1) :
    2 * hellingerSq (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true)
        (singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false) ≤
      220 * (k * ℓ) ^ 4 / r := by
  set P₀ := singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk true
  set P₁ := singlePairHist r a ℓ k hr0.le hr1 ha hℓ hk false
  set δ := k * ℓ
  have hδ0 : 0 ≤ δ := mul_nonneg hk hℓ
  have hP₁_pos : ∀ t, 0 < (P₁ t).toReal := fun ⟨⟨x₀, x₁⟩, ⟨y₀, y₁⟩⟩ =>
    lt_of_lt_of_le
      (mul_pos hr0 (mul_pos (mul_pos (mul_pos (poissonPMF_apply_pos one_pos x₀)
        (poissonPMF_apply_pos one_pos x₁)) (poissonPMF_apply_pos one_pos y₀))
        (poissonPMF_apply_pos one_pos y₁)))
      (singlePairHist_false_ge_heavy hr0.le hr1 ha hℓ hk hka x₀ x₁ y₀ y₁)
  obtain ⟨hsum_g, htsum_g⟩ := quadBound_summable_and_tsum (δ := δ) hr0
  have hpt := singlePairHist_chi_le_quadBound hr0 hr1 ha hℓ hk hka
  have hsum_chi : Summable fun t => ((P₀ t).toReal - (P₁ t).toReal) ^ 2 / (P₁ t).toReal :=
    Summable.of_nonneg_of_le (fun t => div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) hpt hsum_g
  have hhell := (two_mul_hellingerSq_le_tsum_sq_div P₀ P₁ (fun t _ => hP₁_pos t) hsum_chi).trans
    ((hsum_chi.tsum_le_tsum hpt hsum_g).trans_eq htsum_g)
  have hexp_δ : Real.exp (δ ^ 2) - 1 ≤ 2 * δ ^ 2 :=
    exp_sub_one_le_two_mul (sq_nonneg δ) (by nlinarith)
  have hexp_nn : 0 ≤ Real.exp (δ ^ 2) - 1 := by linarith [Real.one_le_exp (sq_nonneg δ)]
  have hexp4 : Real.exp 4 ≤ 55 := by
    have h1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    rw [h4]
    calc (Real.exp 1) ^ 4 ≤ (272 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
      _ ≤ 55 := by norm_num
  have hsq : (Real.exp (δ ^ 2) - 1) ^ 2 ≤ (2 * δ ^ 2) ^ 2 :=
    pow_le_pow_left₀ hexp_nn hexp_δ 2
  calc 2 * hellingerSq P₀ P₁
      ≤ (Real.exp 4 / r) * (Real.exp (δ ^ 2) - 1) ^ 2 := hhell
    _ ≤ (Real.exp 4 / r) * (2 * δ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (4 * Real.exp 4) * δ ^ 4 / r := by ring
    _ ≤ 220 * δ ^ 4 / r := by
        gcongr
        linarith

/-! ### Part 5: Chebyshev concentration of `heavyCount` under `cdvvPrior` -/

private theorem cdvvPrior_succ_toReal {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (z : Fin (n + 1) → Option Bool) :
    (cdvvPrior (n + 1) r hr0 hr1 z).toReal =
      (pairPrior r hr0 hr1 (z 0)).toReal *
        (cdvvPrior n r hr0 hr1 (fun j => z j.succ)).toReal := by
  simp only [cdvvPrior, piFin_apply, Fin.prod_univ_succ, ENNReal.toReal_mul]

private theorem heavyCount_succ_cast {n : ℕ} (z : Fin (n + 1) → Option Bool) :
    (heavyCount z : ℝ) =
      (if z 0 = none then (1 : ℝ) else 0) + (heavyCount (fun j : Fin n => z j.succ) : ℝ) := by
  have hnat : heavyCount z =
      (if z 0 = none then 1 else 0) + heavyCount (fun j : Fin n => z j.succ) := by
    simp only [heavyCount, card_filter, Fin.sum_univ_succ]
  rw [hnat, Nat.cast_add]
  split_ifs <;> simp

private theorem sum_cdvvPrior_heavyCount_mean (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∀ n : ℕ, ∑ z : Fin n → Option Bool,
        (cdvvPrior n r hr0 hr1 z).toReal * ((heavyCount z : ℝ) - (n : ℝ) * r) = 0
  | 0 => by simp [heavyCount]
  | n + 1 => by
    let e : (Fin (n + 1) → Option Bool) ≃ Option Bool × (Fin n → Option Bool) :=
      (Fin.consEquiv fun _ : Fin (n + 1) => Option Bool).symm
    rw [Fintype.sum_equiv e _ (fun p =>
      (pairPrior r hr0 hr1 p.1).toReal * (cdvvPrior n r hr0 hr1 p.2).toReal *
        (((if p.1 = none then (1 : ℝ) else 0) - r) + ((heavyCount p.2 : ℝ) - (n : ℝ) * r)))]
    · rw [Fintype.sum_prod_type]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ s : Option Bool, ∑ z : Fin n → Option Bool,
          (pairPrior r hr0 hr1 s).toReal * (cdvvPrior n r hr0 hr1 z).toReal *
            ((if s = none then (1 : ℝ) else 0) - r) = 0 := by
        have hinner (s : Option Bool) :
            ∑ z : Fin n → Option Bool,
              (pairPrior r hr0 hr1 s).toReal * (cdvvPrior n r hr0 hr1 z).toReal *
                ((if s = none then (1 : ℝ) else 0) - r) =
            (pairPrior r hr0 hr1 s).toReal * ((if s = none then (1 : ℝ) else 0) - r) := by
          have : ∀ z : Fin n → Option Bool,
              (pairPrior r hr0 hr1 s).toReal * (cdvvPrior n r hr0 hr1 z).toReal *
                ((if s = none then (1 : ℝ) else 0) - r) =
              (cdvvPrior n r hr0 hr1 z).toReal *
                ((pairPrior r hr0 hr1 s).toReal * ((if s = none then (1 : ℝ) else 0) - r)) :=
            fun _ => by ring
          simp_rw [this, ← Finset.sum_mul, sum_toReal, one_mul]
        simp_rw [hinner, Fintype.sum_option, Fintype.sum_bool,
          pairPrior_none_toReal hr0 hr1, pairPrior_some_toReal hr0 hr1]
        simp
        ring
      have h2 : ∑ s : Option Bool, ∑ z : Fin n → Option Bool,
          (pairPrior r hr0 hr1 s).toReal * (cdvvPrior n r hr0 hr1 z).toReal *
            ((heavyCount z : ℝ) - (n : ℝ) * r) = 0 := by
        have hinner (s : Option Bool) :
            ∑ z : Fin n → Option Bool,
              (pairPrior r hr0 hr1 s).toReal * (cdvvPrior n r hr0 hr1 z).toReal *
                ((heavyCount z : ℝ) - (n : ℝ) * r) = 0 := by
          have : ∀ z : Fin n → Option Bool,
              (pairPrior r hr0 hr1 s).toReal * (cdvvPrior n r hr0 hr1 z).toReal *
                ((heavyCount z : ℝ) - (n : ℝ) * r) =
              (pairPrior r hr0 hr1 s).toReal *
                ((cdvvPrior n r hr0 hr1 z).toReal * ((heavyCount z : ℝ) - (n : ℝ) * r)) :=
            fun _ => by ring
          simp_rw [this, ← Finset.mul_sum, sum_cdvvPrior_heavyCount_mean r hr0 hr1 n, mul_zero]
        simp [hinner]
      linarith
    · intro z
      change (cdvvPrior (n + 1) r hr0 hr1 z).toReal *
          ((heavyCount z : ℝ) - ((n + 1 : ℕ) : ℝ) * r) =
        (pairPrior r hr0 hr1 (z 0)).toReal *
          (cdvvPrior n r hr0 hr1 (fun j => z j.succ)).toReal *
          (((if z 0 = none then (1 : ℝ) else 0) - r) +
            ((heavyCount (fun j : Fin n => z j.succ) : ℝ) - (n : ℝ) * r))
      rw [cdvvPrior_succ_toReal, heavyCount_succ_cast]
      push_cast
      ring

/-- Exact second central moment of `heavyCount` under `cdvvPrior m r`:
`∑ z, P(z) * (heavyCount z - m * r) ^ 2 = m * r * (1 - r)`. -/
private theorem sum_cdvvPrior_heavyCount_var :
    ∀ (m : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1),
      ∑ z : Fin m → Option Bool,
        (cdvvPrior m r hr0 hr1 z).toReal * ((heavyCount z : ℝ) - (m : ℝ) * r) ^ 2 =
        (m : ℝ) * r * (1 - r)
  | 0, _, _, _ => by simp [heavyCount]
  | m + 1, r, hr0, hr1 => by
    let e : (Fin (m + 1) → Option Bool) ≃ Option Bool × (Fin m → Option Bool) :=
      (Fin.consEquiv fun _ : Fin (m + 1) => Option Bool).symm
    rw [Fintype.sum_equiv e _ (fun p =>
      (pairPrior r hr0 hr1 p.1).toReal * (cdvvPrior m r hr0 hr1 p.2).toReal *
        (((if p.1 = none then (1 : ℝ) else 0) - r) + ((heavyCount p.2 : ℝ) - (m : ℝ) * r)) ^ 2)]
    · rw [Fintype.sum_prod_type]
      have hexpand (s : Option Bool) (z : Fin m → Option Bool) :
          (pairPrior r hr0 hr1 s).toReal * (cdvvPrior m r hr0 hr1 z).toReal *
            (((if s = none then (1 : ℝ) else 0) - r) + ((heavyCount z : ℝ) - (m : ℝ) * r)) ^ 2 =
          (cdvvPrior m r hr0 hr1 z).toReal *
            ((pairPrior r hr0 hr1 s).toReal * ((if s = none then (1 : ℝ) else 0) - r) ^ 2) +
          2 * ((pairPrior r hr0 hr1 s).toReal * ((if s = none then (1 : ℝ) else 0) - r)) *
            ((cdvvPrior m r hr0 hr1 z).toReal * ((heavyCount z : ℝ) - (m : ℝ) * r)) +
          (pairPrior r hr0 hr1 s).toReal *
            ((cdvvPrior m r hr0 hr1 z).toReal * ((heavyCount z : ℝ) - (m : ℝ) * r) ^ 2) := by
        ring
      have hinner (s : Option Bool) :
          ∑ z : Fin m → Option Bool,
            (pairPrior r hr0 hr1 s).toReal * (cdvvPrior m r hr0 hr1 z).toReal *
              (((if s = none then (1 : ℝ) else 0) - r) + ((heavyCount z : ℝ) - (m : ℝ) * r)) ^ 2 =
            (pairPrior r hr0 hr1 s).toReal * ((if s = none then (1 : ℝ) else 0) - r) ^ 2 +
            (pairPrior r hr0 hr1 s).toReal * ((m : ℝ) * r * (1 - r)) := by
        simp_rw [hexpand s, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          sum_toReal, one_mul, sum_cdvvPrior_heavyCount_mean r hr0 hr1 m, mul_zero, add_zero,
          sum_cdvvPrior_heavyCount_var m r hr0 hr1]
      simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
      have hvar1 : ∑ s : Option Bool,
          (pairPrior r hr0 hr1 s).toReal * ((if s = none then (1 : ℝ) else 0) - r) ^ 2 =
          r * (1 - r) := by
        rw [Fintype.sum_option, Fintype.sum_bool]
        simp only [pairPrior_none_toReal hr0 hr1, pairPrior_some_toReal hr0 hr1,
          ↓reduceIte, reduceCtorEq]
        ring
      rw [hvar1]
      push_cast
      ring
    · intro z
      change (cdvvPrior (m + 1) r hr0 hr1 z).toReal *
          ((heavyCount z : ℝ) - ((m + 1 : ℕ) : ℝ) * r) ^ 2 =
        (pairPrior r hr0 hr1 (z 0)).toReal * (cdvvPrior m r hr0 hr1 (fun j => z j.succ)).toReal *
          (((if z 0 = none then (1 : ℝ) else 0) - r) +
            ((heavyCount (fun j : Fin m => z j.succ) : ℝ) - (m : ℝ) * r)) ^ 2
      rw [cdvvPrior_succ_toReal, heavyCount_succ_cast]
      push_cast
      ring

/-- Chebyshev tail on `heavyCount` under `cdvvPrior m r` with `m * r = k / 2`:
the probability that `heavyCount z ∉ [k / 4, 3 * k / 4]` is at most `8 / k`. -/
private theorem sum_cdvvPrior_bad_le {m : ℕ} {r k : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hk : 0 < k) (hmr : (m : ℝ) * r = k / 2) :
    ∑ z : Fin m → Option Bool,
      (if (k / 4 ≤ (heavyCount z : ℝ) ∧ (heavyCount z : ℝ) ≤ 3 * k / 4) then 0
       else (cdvvPrior m r hr0 hr1 z).toReal) ≤ 8 / k := by
  have hvar := sum_cdvvPrior_heavyCount_var m r hr0 hr1
  have hvar_le : (m : ℝ) * r * (1 - r) ≤ k / 2 := by nlinarith
  have hpt (z : Fin m → Option Bool) :
      (k ^ 2 / 16) *
        (if (k / 4 ≤ (heavyCount z : ℝ) ∧ (heavyCount z : ℝ) ≤ 3 * k / 4) then 0
         else (cdvvPrior m r hr0 hr1 z).toReal) ≤
      (cdvvPrior m r hr0 hr1 z).toReal * ((heavyCount z : ℝ) - (m : ℝ) * r) ^ 2 := by
    split_ifs with h
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    · rw [hmr]
      have hsq : k ^ 2 / 16 ≤ ((heavyCount z : ℝ) - k / 2) ^ 2 := by
        rw [not_and_or, not_le, not_le] at h
        rcases h with hlt | hgt <;> nlinarith
      nlinarith [ENNReal.toReal_nonneg (a := cdvvPrior m r hr0 hr1 z)]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ univ) => hpt z
  rw [← Finset.mul_sum, hvar] at hsum
  have h1 : (k ^ 2 / 16) *
      ∑ z : Fin m → Option Bool,
        (if (k / 4 ≤ (heavyCount z : ℝ) ∧ (heavyCount z : ℝ) ≤ 3 * k / 4) then 0
         else (cdvvPrior m r hr0 hr1 z).toReal) ≤ k / 2 := hsum.trans hvar_le
  have hk2 : 0 < k ^ 2 / 16 := by positivity
  rw [le_div_iff₀ hk]
  nlinarith

/-! ### Part 6: Main CDVV closeness testing lower bounds -/

/-- Bounds satisfied on the good heavy-count event `k / 4 ≤ heavyCount z ≤ 3 * k / 4`. -/
private structure CdvvGoodBounds {m : ℕ} (k' : ℕ) (k ε a ℓ : ℝ)
    (z : Fin m → Option Bool) : Prop where
  sum_ge : (1 / 2 : ℝ) ≤ ∑ p, cdvvW₁ a ℓ z p
  sum_le : ∑ p, cdvvW₁ a ℓ z p ≤ 5 / 2
  k'_le : (k' : ℝ) ≤ k * (∑ p, cdvvW₁ a ℓ z p) / 2
  tail_le : 4 / (k * ∑ p, cdvvW₁ a ℓ z p) + 4 / (k * ∑ p, cdvvW₁ a ℓ z p) ≤ 1 / 500
  dist_ge : ε ≤ ((m - heavyCount z : ℕ) : ℝ) * ℓ / ∑ p, cdvvW₁ a ℓ z p

private theorem cdvvGoodBounds_of_heavyCount {m k' : ℕ} {ε : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hk'_ge : (2000 : ℝ) ≤ (k' : ℝ)) (hm_large : (20000000 : ℝ) * (k' : ℝ) < (m : ℝ))
    (z : Fin m → Option Bool)
    (hlo : 4 * (k' : ℝ) / 4 ≤ (heavyCount z : ℝ))
    (hhi : (heavyCount z : ℝ) ≤ 3 * (4 * (k' : ℝ)) / 4) :
    CdvvGoodBounds k' (4 * (k' : ℝ)) ε (1 / (4 * (k' : ℝ))) (4 * ε / (m : ℝ)) z := by
  set k : ℝ := 4 * (k' : ℝ)
  set a : ℝ := 1 / k
  set ℓ : ℝ := 4 * ε / (m : ℝ)
  have hk_pos : 0 < k := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hS := sum_cdvvW₁_eq a ℓ z
  have h2a : (heavyCount z : ℝ) * (2 * a) = 2 * (heavyCount z : ℝ) / k := by
    dsimp only [a]
    ring
  have hlight_nn : 0 ≤ ((m - heavyCount z : ℕ) : ℝ) * ℓ := by positivity
  have hS_ge : (1 / 2 : ℝ) ≤ ∑ p, cdvvW₁ a ℓ z p := by
    rw [hS, h2a]
    have h1 : (1 / 2 : ℝ) ≤ 2 * (heavyCount z : ℝ) / k := by
      rw [le_div_iff₀ hk_pos]
      linarith
    linarith
  have hlight_le : ((m - heavyCount z : ℕ) : ℝ) * ℓ ≤ 4 * ε := by
    have hle : ((m - heavyCount z : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m _
    calc ((m - heavyCount z : ℕ) : ℝ) * ℓ ≤ (m : ℝ) * (4 * ε / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hle hℓ0
      _ = 4 * ε := by field_simp
  have hS_le : ∑ p, cdvvW₁ a ℓ z p ≤ 5 / 2 := by
    rw [hS, h2a]
    have h1 : 2 * (heavyCount z : ℝ) / k ≤ 3 / 2 := by
      rw [div_le_iff₀ hk_pos]
      linarith
    linarith
  have htail : 4 / (k * ∑ p, cdvvW₁ a ℓ z p) + 4 / (k * ∑ p, cdvvW₁ a ℓ z p) ≤ 1 / 500 := by
    have hks : (4000 : ℝ) ≤ k * ∑ p, cdvvW₁ a ℓ z p := by nlinarith
    have h1 : 4 / (k * ∑ p, cdvvW₁ a ℓ z p) ≤ 4 / 4000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hks
    linarith
  have hdist_ge : ε ≤ ((m - heavyCount z : ℕ) : ℝ) * ℓ / ∑ p, cdvvW₁ a ℓ z p := by
    have hH_le_m : heavyCount z ≤ m := (card_filter_le _ _).trans_eq (by simp)
    have hsub_ge : (3 / 4 : ℝ) * (m : ℝ) ≤ (m : ℝ) - (heavyCount z : ℝ) := by linarith
    rw [le_div_iff₀ (by linarith : 0 < ∑ p, cdvvW₁ a ℓ z p), Nat.cast_sub hH_le_m]
    have hnum : 3 * ε ≤ ((m : ℝ) - (heavyCount z : ℝ)) * ℓ := by
      calc 3 * ε = ((3 / 4 : ℝ) * (m : ℝ)) * (4 * ε / (m : ℝ)) := by field_simp
        _ ≤ ((m : ℝ) - (heavyCount z : ℝ)) * ℓ := mul_le_mul_of_nonneg_right hsub_ge hℓ0
    nlinarith
  exact ⟨hS_ge, hS_le, by nlinarith, htail, hdist_ge⟩

private theorem cdvv_mix_bind_eq {m k' : ℕ} {r a ℓ k : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hk0 : 0 ≤ k)
    (T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool) (eq : Bool) :
    ((piFin fun _ : Fin m => singlePairHist r a ℓ k hr0 hr1 ha0 hℓ0 hk0 eq).bind
      (fun h => let p := (pairHistEquiv m).symm h; poissonClosenessRule T p.1 p.2) true).toReal =
      ∑ z : Fin m → Option Bool, (cdvvPrior m r hr0 hr1 z).toReal *
        (((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) k hk0).bind fun c₁ =>
          (poissonHist (cdvvW₂ a ℓ eq z) (cdvvW₂_nonneg ha0 hℓ0 eq z) k hk0).bind fun c₂ =>
            poissonClosenessRule T c₁ c₂) true).toReal := by
  rw [← cdvvPrior_bind_poissonHist_eq_piFin m r a ℓ k hr0 hr1 ha0 hℓ0 hk0 eq, PMF.bind_bind,
    bind_apply_toReal]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 2
  rw [PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => p true) ?_
  congr 1
  funext c₁
  rw [PMF.bind_map]
  congr 1
  funext c₂
  simp

private theorem cdvv_good_coup {m k' : ℕ} {ε k a ℓ : ℝ} (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hk : 0 < k)
    (T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool)
    (eq : Bool) (z : Fin m → Option Bool) (hb : CdvvGoodBounds k' k ε a ℓ z) :
    ∃ (hS₁ : 0 < ∑ p, cdvvW₁ a ℓ z p) (hS₂ : 0 < ∑ p, cdvvW₂ a ℓ eq z p),
      |(((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) k hk.le).bind fun c₁ =>
          (poissonHist (cdvvW₂ a ℓ eq z) (cdvvW₂_nonneg ha0 hℓ0 eq z) k hk.le).bind
            fun c₂ => poissonClosenessRule T c₁ c₂) true).toReal -
        acceptProb₂ T
          (normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) hS₁)
          (normWeightPMF (cdvvW₂ a ℓ eq z) (cdvvW₂_nonneg ha0 hℓ0 eq z) hS₂)| ≤ 1 / 500 := by
  have hS₁ : 0 < ∑ p, cdvvW₁ a ℓ z p := by linarith [hb.sum_ge]
  have hS₂ : 0 < ∑ p, cdvvW₂ a ℓ eq z p := by rwa [sum_cdvvW₂_eq]
  refine ⟨hS₁, hS₂, ?_⟩
  have hk'_le₂ : (k' : ℝ) ≤ k * (∑ p, cdvvW₂ a ℓ eq z p) / 2 := by
    rw [sum_cdvvW₂_eq]
    exact hb.k'_le
  have hcoup := abs_poissonClosenessRule_sub_acceptProb₂_le T
    (cdvvW₁ a ℓ z) (cdvvW₂ a ℓ eq z) (cdvvW₁_nonneg ha0 hℓ0 z)
    (cdvvW₂_nonneg ha0 hℓ0 eq z) hS₁ hS₂ hk hb.k'_le hk'_le₂
  rw [sum_cdvvW₂_eq] at hcoup
  exact hcoup.trans hb.tail_le

private theorem cdvv_mix_accept_ge {m k' : ℕ} {r a ℓ k ε : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hk : 0 < k)
    {T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool}
    (hT : IsClosenessTester T ε)
    {Good : (Fin m → Option Bool) → Prop} [DecidablePred Good]
    (hbad : ∑ z : Fin m → Option Bool,
      (if Good z then 0 else (cdvvPrior m r hr0 hr1 z).toReal) ≤ 1 / 1000)
    (hGood : ∀ z, Good z → CdvvGoodBounds k' k ε a ℓ z) :
    2 / 3 - 1 / 100 ≤
      ((piFin fun _ : Fin m => singlePairHist r a ℓ k hr0 hr1 ha0 hℓ0 hk.le true).bind
        (fun h => let p := (pairHistEquiv m).symm h; poissonClosenessRule T p.1 p.2)
          true).toReal := by
  rw [cdvv_mix_bind_eq hr0 hr1 ha0 hℓ0 hk.le T true]
  have hpt (z : Fin m → Option Bool) :
      (2 / 3 - 1 / 500) * (cdvvPrior m r hr0 hr1 z).toReal -
        (if Good z then 0 else (cdvvPrior m r hr0 hr1 z).toReal) ≤
      (cdvvPrior m r hr0 hr1 z).toReal *
        (((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) k hk.le).bind fun c₁ =>
          (poissonHist (cdvvW₂ a ℓ true z) (cdvvW₂_nonneg ha0 hℓ0 true z) k hk.le).bind
            fun c₂ => poissonClosenessRule T c₁ c₂) true).toReal := by
    by_cases hz : Good z
    · simp only [hz, ↓reduceIte, sub_zero]
      obtain ⟨hS₁, hS₂, hcoup⟩ := cdvv_good_coup ha0 hℓ0 hk T true z (hGood z hz)
      have hnorm_eq :
          normWeightPMF (cdvvW₂ a ℓ true z) (cdvvW₂_nonneg ha0 hℓ0 true z) hS₂ =
            normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) hS₁ := by
        ext p
        rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          normWeightPMF_apply_toReal, normWeightPMF_apply_toReal, sum_cdvvW₂_eq]
        simp [cdvvW₁, cdvvW₂, pairW₂_true_eq]
      have hacc := hT.accept (normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) hS₁)
      rw [hnorm_eq, abs_le] at hcoup
      have hge : 2 / 3 - 1 / 500 ≤
          (((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) k hk.le).bind fun c₁ =>
            (poissonHist (cdvvW₂ a ℓ true z) (cdvvW₂_nonneg ha0 hℓ0 true z) k hk.le).bind
              fun c₂ => poissonClosenessRule T c₁ c₂) true).toReal := by linarith
      exact (mul_le_mul_of_nonneg_right hge ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    · simp only [hz, ↓reduceIte]
      have hnn : 0 ≤ (cdvvPrior m r hr0 hr1 z).toReal := ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ (((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) k hk.le).bind
          fun c₁ => (poissonHist (cdvvW₂ a ℓ true z)
            (cdvvW₂_nonneg ha0 hℓ0 true z) k hk.le).bind
            fun c₂ => poissonClosenessRule T c₁ c₂) true).toReal := ENNReal.toReal_nonneg
      nlinarith
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ univ) => hpt z
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_toReal, mul_one] at hsum
  linarith

private theorem cdvv_mix_accept_le {m k' : ℕ} {r a ℓ k ε : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (hℓ0 : 0 ≤ ℓ) (hk : 0 < k)
    {T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool}
    (hT : IsClosenessTester T ε)
    {Good : (Fin m → Option Bool) → Prop} [DecidablePred Good]
    (hbad : ∑ z : Fin m → Option Bool,
      (if Good z then 0 else (cdvvPrior m r hr0 hr1 z).toReal) ≤ 1 / 1000)
    (hGood : ∀ z, Good z → CdvvGoodBounds k' k ε a ℓ z) :
    ((piFin fun _ : Fin m => singlePairHist r a ℓ k hr0 hr1 ha0 hℓ0 hk.le false).bind
      (fun h => let p := (pairHistEquiv m).symm h; poissonClosenessRule T p.1 p.2) true).toReal ≤
      1 / 3 + 1 / 100 := by
  rw [cdvv_mix_bind_eq hr0 hr1 ha0 hℓ0 hk.le T false]
  have hpt (z : Fin m → Option Bool) :
      (cdvvPrior m r hr0 hr1 z).toReal *
        (((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) k hk.le).bind fun c₁ =>
          (poissonHist (cdvvW₂ a ℓ false z) (cdvvW₂_nonneg ha0 hℓ0 false z) k hk.le).bind
            fun c₂ => poissonClosenessRule T c₁ c₂) true).toReal ≤
      (1 / 3 + 1 / 500) * (cdvvPrior m r hr0 hr1 z).toReal +
        (if Good z then 0 else (cdvvPrior m r hr0 hr1 z).toReal) := by
    by_cases hz : Good z
    · simp only [hz, ↓reduceIte, add_zero]
      obtain ⟨hS₁, hS₂, hcoup⟩ := cdvv_good_coup ha0 hℓ0 hk T false z (hGood z hz)
      have hfar : ε ≤ dist (normWeightPMF (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) hS₁)
          (normWeightPMF (cdvvW₂ a ℓ false z) (cdvvW₂_nonneg ha0 hℓ0 false z) hS₂) := by
        rw [dist_normWeightPMF_cdvv_false ha0 hℓ0 z hS₁ hS₂]
        exact (hGood z hz).dist_ge
      have hrej := hT.reject _ _ hfar
      rw [abs_le] at hcoup
      have hle : (((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) k hk.le).bind fun c₁ =>
            (poissonHist (cdvvW₂ a ℓ false z) (cdvvW₂_nonneg ha0 hℓ0 false z) k hk.le).bind
              fun c₂ => poissonClosenessRule T c₁ c₂) true).toReal ≤ 1 / 3 + 1 / 500 := by linarith
      exact (mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg).trans_eq (mul_comm _ _)
    · simp only [hz, ↓reduceIte]
      have hle1 : (((poissonHist (cdvvW₁ a ℓ z) (cdvvW₁_nonneg ha0 hℓ0 z) k hk.le).bind
          fun c₁ => (poissonHist (cdvvW₂ a ℓ false z)
            (cdvvW₂_nonneg ha0 hℓ0 false z) k hk.le).bind
            fun c₂ => poissonClosenessRule T c₁ c₂) true).toReal ≤ 1 := toReal_apply_le_one _ true
      nlinarith [ENNReal.toReal_nonneg (a := cdvvPrior m r hr0 hr1 z)]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ univ) => hpt z
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_toReal, mul_one] at hsum
  linarith

private theorem card_sq_le_of_isClosenessTester_prod_small {m k' : ℕ} {ε : ℝ}
    (hunif : (2 * m : ℝ) ≤ 810 * (k' : ℝ) ^ 2 * ε ^ 4)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hk' : k' < 2000) :
    (m : ℝ) ^ 2 ≤ (10 ^ 10 : ℝ) * (k' : ℝ) ^ 3 * ε ^ 4 := by
  have hm_le : (m : ℝ) ≤ 405 * (k' : ℝ) ^ 2 * ε ^ 4 := by linarith
  have hm_le2 : (m : ℝ) ≤ 2 * (k' : ℝ) ^ 2 := by
    have hε4 : ε ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hε0.le hε1 4
    nlinarith
  have hk'_le : (k' : ℝ) ≤ 2000 := by exact_mod_cast hk'.le
  calc (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := sq (m : ℝ)
    _ ≤ (405 * (k' : ℝ) ^ 2 * ε ^ 4) * (2 * (k' : ℝ) ^ 2) :=
        mul_le_mul hm_le hm_le2 (by positivity) (by positivity)
    _ = 810 * (k' : ℝ) * ((k' : ℝ) ^ 3 * ε ^ 4) := by ring
    _ ≤ 810 * 2000 * ((k' : ℝ) ^ 3 * ε ^ 4) := by gcongr
    _ ≤ (10 ^ 10 : ℝ) * (k' : ℝ) ^ 3 * ε ^ 4 := by
        have : 0 ≤ (k' : ℝ) ^ 3 * ε ^ 4 := by positivity
        nlinarith

private theorem cdvv_hellinger_lt_one_tenth {m k' : ℕ} {ε : ℝ}
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hε0 : 0 < ε) (hk'_pos : (0 : ℝ) < (k' : ℝ))
    (hr1 : 4 * (k' : ℝ) / (2 * (m : ℝ)) ≤ 1)
    (hδ1 : 4 * (k' : ℝ) * (4 * ε / (m : ℝ)) ≤ 1)
    (hlt : (10 ^ 10 : ℝ) * (k' : ℝ) ^ 3 * ε ^ 4 < (m : ℝ) ^ 2) :
    let k : ℝ := 4 * (k' : ℝ)
    let a : ℝ := 1 / k
    let ℓ : ℝ := 4 * ε / (m : ℝ)
    let r : ℝ := k / (2 * (m : ℝ))
    have ha0 : 0 ≤ a := by positivity
    have hℓ0 : 0 ≤ ℓ := by positivity
    have hr0 : 0 < r := by positivity
    have hk_pos : 0 < k := by positivity
    Real.sqrt (2 * hellingerSq
      (piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le true)
      (piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le false)) <
      1 / 10 := by
  intro k a ℓ r ha0 hℓ0 hr0 hk_pos
  set M₀ := piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le true
  set M₁ := piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le false
  have hka : k * a = 1 := by
    dsimp only [a]
    field_simp
  have hsub : hellingerSq M₀ M₁ ≤ (m : ℝ) *
      hellingerSq (singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le true)
        (singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le false) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      hellingerSq_piFin_le_sum
        (fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le true)
        (fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le false)
  have hsingle := two_mul_hellingerSq_singlePairHist_le hr0 hr1 ha0 hℓ0 hk_pos.le hka hδ1
  have hsimp : 220 * (m : ℝ) * (k * ℓ) ^ 4 / r =
      7208960 * (k' : ℝ) ^ 3 * ε ^ 4 / (m : ℝ) ^ 2 := by
    dsimp only [r, ℓ, k]
    have hk'0 : (k' : ℝ) ≠ 0 := hk'_pos.ne'
    have hm0 : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp
    ring
  have hpi : 2 * hellingerSq M₀ M₁ ≤ 7208960 * (k' : ℝ) ^ 3 * ε ^ 4 / (m : ℝ) ^ 2 := by
    rw [← hsimp]
    calc 2 * hellingerSq M₀ M₁
        ≤ 2 * ((m : ℝ) * hellingerSq
            (singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le true)
            (singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le false)) := by linarith
      _ = (m : ℝ) * (2 * hellingerSq _ _) := by ring
      _ ≤ (m : ℝ) * (220 * (k * ℓ) ^ 4 / r) := mul_le_mul_of_nonneg_left hsingle hm_pos.le
      _ = 220 * (m : ℝ) * (k * ℓ) ^ 4 / r := by ring
  have hlt_frac : 7208960 * (k' : ℝ) ^ 3 * ε ^ 4 / (m : ℝ) ^ 2 < (1 / 10 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ (sq_pos_of_pos hm_pos)]
    nlinarith
  have hnn : 0 ≤ 2 * hellingerSq M₀ M₁ := mul_nonneg zero_le_two (hellingerSq_nonneg M₀ M₁)
  calc Real.sqrt (2 * hellingerSq M₀ M₁)
      < Real.sqrt ((1 / 10 : ℝ) ^ 2) := Real.sqrt_lt_sqrt hnn (hpi.trans_lt hlt_frac)
    _ = 1 / 10 := Real.sqrt_sq (by norm_num)

/-- CDVV `n ^ 2 ≤ C * k ^ 3 * ε ^ 4` bound on the paired domain `Fin m × Bool` (`1 ≤ m`). -/
private theorem card_sq_le_of_isClosenessTester_prod {m k' : ℕ} (hm : 1 ≤ m)
    {T : (Fin k' → Fin m × Bool) → (Fin k' → Fin m × Bool) → PMF Bool} {ε : ℝ}
    (hT : IsClosenessTester T ε) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    (m : ℝ) ^ 2 ≤ (10 ^ 10 : ℝ) * (k' : ℝ) ^ 3 * ε ^ 4 := by
  have hunif : (2 * m : ℝ) ≤ 810 * (k' : ℝ) ^ 2 * ε ^ 4 := by
    have h2m : 2 ≤ Fintype.card (Fin m × Bool) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      omega
    have h := card_le_of_isClosenessTester (α := Fin m × Bool) h2m hT (by linarith)
    simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm] using h
  by_cases hk'_small : k' < 2000
  · exact card_sq_le_of_isClosenessTester_prod_small hunif hε0 hε1 hk'_small
  push Not at hk'_small
  by_contra hlt
  push Not at hlt
  have hk'_real : (2000 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_small
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_large : (20000000 : ℝ) * (k' : ℝ) < (m : ℝ) := by
    have h1 : (2 * (m : ℝ)) * ((10 ^ 10 : ℝ) * (k' : ℝ)) ≤
        (810 * (k' : ℝ) ^ 2 * ε ^ 4) * ((10 ^ 10 : ℝ) * (k' : ℝ)) :=
      mul_le_mul_of_nonneg_right hunif (by positivity)
    nlinarith
  set k : ℝ := 4 * (k' : ℝ)
  have hk_pos : 0 < k := by positivity
  set a : ℝ := 1 / k
  set ℓ : ℝ := 4 * ε / (m : ℝ)
  set r : ℝ := k / (2 * (m : ℝ))
  have ha0 : 0 ≤ a := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hδ1 : k * ℓ ≤ 1 := by
    rw [show k * ℓ = 16 * (k' : ℝ) * ε / (m : ℝ) by ring, div_le_one hm_pos]
    nlinarith
  have hmr : (m : ℝ) * r = k / 2 := by
    dsimp only [r]
    field_simp
  let Good (z : Fin m → Option Bool) : Prop :=
    k / 4 ≤ (heavyCount z : ℝ) ∧ (heavyCount z : ℝ) ≤ 3 * k / 4
  have hbad : ∑ z : Fin m → Option Bool,
      (if Good z then 0 else (cdvvPrior m r hr0.le hr1 z).toReal) ≤ 1 / 1000 :=
    (sum_cdvvPrior_bad_le hr0.le hr1 hk_pos hmr).trans (by
      rw [div_le_div_iff₀ hk_pos (by norm_num)]
      linarith)
  have hGood (z : Fin m → Option Bool) (hz : Good z) : CdvvGoodBounds k' k ε a ℓ z :=
    cdvvGoodBounds_of_heavyCount hm_pos hε0 hε1 hk'_real hm_large z hz.1 hz.2
  let K : (Fin m → (ℕ × ℕ) × (ℕ × ℕ)) → PMF Bool := fun h =>
    let p := (pairHistEquiv m).symm h
    poissonClosenessRule T p.1 p.2
  let M₀ := piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le true
  let M₁ := piFin fun _ : Fin m => singlePairHist r a ℓ k hr0.le hr1 ha0 hℓ0 hk_pos.le false
  have hM₀ := cdvv_mix_accept_ge hr0.le hr1 ha0 hℓ0 hk_pos hT hbad hGood
  have hM₁ := cdvv_mix_accept_le hr0.le hr1 ha0 hℓ0 hk_pos hT hbad hGood
  have hgap : (3 / 10 : ℝ) < |(M₀.bind K true).toReal - (M₁.bind K true).toReal| :=
    (by linarith : (3 / 10 : ℝ) < (M₀.bind K true).toReal - (M₁.bind K true).toReal).trans_le
      (le_abs_self _)
  have hdist := abs_bind_bool_sub_le_sqrt_two_mul_hellingerSq M₀ M₁ K
  have hsqrt_lt := cdvv_hellinger_lt_one_tenth hm_pos hε0 (by linarith) hr1 hδ1 hlt
  linarith [hgap, hdist, hsqrt_lt]

/-- **Chan–Diakonikolas–Valiant–Valiant closeness testing lower bound (`n ^ (2 / 3)`)**:
on any finite domain `α` of size `n ≥ 2` (even or odd), every `k`-sample closeness tester with
proximity `ε ≤ 1 / 4` satisfies `n ^ 2 ≤ 9 * 10 ^ 10 * k ^ 3 * ε ^ 4`
[ChanDiakonikolasValiantValiant2014]. -/
theorem card_sq_le_of_isClosenessTester {α : Type*} [Fintype α] (h2 : 2 ≤ Fintype.card α)
    {k : ℕ} {T : (Fin k → α) → (Fin k → α) → PMF Bool} {ε : ℝ}
    (hT : IsClosenessTester T ε) (hε1 : ε ≤ 1 / 4) :
    (Fintype.card α : ℝ) ^ 2 ≤ (9 * 10 ^ 10 : ℝ) * (k : ℝ) ^ 3 * ε ^ 4 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hε0 : 0 < ε := pos_of_isClosenessTester hT
  set m := Fintype.card α / 2
  have hm1 : 1 ≤ m := by omega
  have hcard_le : Fintype.card (Fin m × Bool) ≤ Fintype.card α := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  let e : Fin m × Bool ↪ α :=
    (Fintype.equivFin (Fin m × Bool)).toEmbedding.trans
      ((Fin.castLEEmb hcard_le).trans (Fintype.equivFin α).symm.toEmbedding)
  have hT' := isClosenessTester_comap_embedding hT e
  have hprod := card_sq_le_of_isClosenessTester_prod hm1 hT' hε0 hε1
  have hn_le_3m : (Fintype.card α : ℝ) ≤ 3 * (m : ℝ) := by
    have : Fintype.card α ≤ 3 * m := by omega
    exact_mod_cast this
  calc (Fintype.card α : ℝ) ^ 2
      ≤ (3 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_3m 2
    _ = 9 * (m : ℝ) ^ 2 := by ring
    _ ≤ 9 * ((10 ^ 10 : ℝ) * (k : ℝ) ^ 3 * ε ^ 4) := by linarith
    _ = (9 * 10 ^ 10 : ℝ) * (k : ℝ) ^ 3 * ε ^ 4 := by ring

/-- **Matching optimal closeness testing lower bound (`Ω(max(n ^ (2/3) / ε ^ (4/3), √n / ε²))`)**:
on any finite domain `α` of size `n ≥ 2` (even or odd), every `k`-sample closeness tester with
proximity `ε ≤ 1 / 4` satisfies `max (n ^ (2 / 3) / ε ^ (4 / 3)) (√n / ε ^ 2) ≤ 4500 * k`,
matching `Cslib.DistributionTesting.exists_isClosenessTester_closenessFlatteningTester` up to a
universal constant [ChanDiakonikolasValiantValiant2014, Paninski2008]. -/
theorem max_le_of_isClosenessTester {α : Type*} [Fintype α] (h2 : 2 ≤ Fintype.card α)
    {k : ℕ} {T : (Fin k → α) → (Fin k → α) → PMF Bool} {ε : ℝ}
    (hT : IsClosenessTester T ε) (hε1 : ε ≤ 1 / 4) :
    max ((Fintype.card α : ℝ) ^ (2 / 3 : ℝ) / ε ^ (4 / 3 : ℝ))
        (Real.sqrt (Fintype.card α) / ε ^ 2) ≤ 4500 * (k : ℝ) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hε0 : 0 < ε := pos_of_isClosenessTester hT
  refine max_le ?_ ?_
  · have hsq := card_sq_le_of_isClosenessTester h2 hT hε1
    have h3 : ((Fintype.card α : ℝ) ^ (2 / 3 : ℝ) / ε ^ (4 / 3 : ℝ)) ^ (3 : ℕ) ≤
        (4500 * (k : ℝ)) ^ (3 : ℕ) := by
      rw [div_pow, ← Real.rpow_natCast ((Fintype.card α : ℝ) ^ _),
        ← Real.rpow_natCast (ε ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul hε0.le]
      have hexp1 : (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) := by norm_num
      have hexp2 : (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) := by norm_num
      rw [hexp1, hexp2, Real.rpow_natCast, Real.rpow_natCast, div_le_iff₀ (pow_pos hε0 4)]
      calc (Fintype.card α : ℝ) ^ 2
          ≤ (9 * 10 ^ 10 : ℝ) * (k : ℝ) ^ 3 * ε ^ 4 := hsq
        _ ≤ (4500 : ℝ) ^ 3 * (k : ℝ) ^ 3 * ε ^ 4 := by
            have : (0 : ℝ) ≤ (k : ℝ) ^ 3 * ε ^ 4 := by positivity
            nlinarith
        _ = (4500 * (k : ℝ)) ^ (3 : ℕ) * ε ^ 4 := by ring
    by_contra hlt
    push Not at hlt
    have hpow : (4500 * (k : ℝ)) ^ (3 : ℕ) <
        ((Fintype.card α : ℝ) ^ (2 / 3 : ℝ) / ε ^ (4 / 3 : ℝ)) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  · have hunif := card_le_of_isClosenessTester h2 hT (by linarith)
    have h2' : (Real.sqrt (Fintype.card α) / ε ^ 2) ^ (2 : ℕ) ≤ (4500 * (k : ℝ)) ^ (2 : ℕ) := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, div_le_iff₀ (by positivity)]
      calc (Fintype.card α : ℝ)
          ≤ 810 * (k : ℝ) ^ 2 * ε ^ 4 := hunif
        _ ≤ (4500 * (k : ℝ)) ^ (2 : ℕ) * ε ^ (2 * 2) := by
            have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * ε ^ 4 := by positivity
            have : ε ^ (2 * 2) = ε ^ 4 := by norm_num
            rw [this]
            nlinarith
    by_contra hlt
    push Not at hlt
    have hpow : (4500 * (k : ℝ)) ^ (2 : ℕ) < (Real.sqrt (Fintype.card α) / ε ^ 2) ^ (2 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith

end Cslib.DistributionTesting
