/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.MachineLearning.StatisticalQuery.VStat.Defs

import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Query Bad-Set Bounds for `VSTAT` and Bernoulli `VSTAT`

Proves the per-query cardinality bounds on the set of distributions in a family `F : ι → PMF X`
rejecting the reference mean `PMF.expect D₀ f` under true-variance `VSTAT(N)` (`card_vstat_bad_le`)
and Bernoulli-variance `VSTAT(N)` (`card_vstatBernoulli_bad_le`), given `HasSignedSDA D₀ F γ d`.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.card_vstat_bad_le`: at most `4 |ι| / d` distributions
  reject `PMF.expect D₀ f` under true-variance `VSTAT(N)` when `2 (N + 1) γ + (N γ)² ≤ 1`.
* `Cslib.MachineLearning.StatisticalQuery.card_vstatBernoulli_bad_le`: at most `2 |ι| / d`
  distributions reject `PMF.expect D₀ f` under Bernoulli-variance `VSTAT(N)` when `2 N γ ≤ 1`.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

section BadSet

variable {X : Type} [Fintype X]

/-! ### Average-correlation Cauchy–Schwarz bounds -/

/-- Signed average correlation formula equals the `L²(D₀)` squared norm of the average relative
density. -/
private theorem signedAvgCorr_real_eq_expect_sq {ι : Type*} (D₀ : PMF X) (F : ι → PMF X)
    {A : Finset ι} :
    (∑ i ∈ A, ∑ j ∈ A, innerD0 D₀ (relDensity D₀ (F i)) (relDensity D₀ (F j))) /
        (A.card : ℝ) ^ 2 =
      ∑ x, (D₀ x).toReal * ((∑ i ∈ A, relDensity D₀ (F i) x) / (A.card : ℝ)) ^ 2 := by
  sum_ring [innerD0_apply, div_pow]

/-- The real signed average correlation is nonnegative. -/
private theorem signedAvgCorr_real_nonneg {ι : Type*} (D₀ : PMF X) (F : ι → PMF X)
    {A : Finset ι} :
    0 ≤ (∑ i ∈ A, ∑ j ∈ A, innerD0 D₀ (relDensity D₀ (F i)) (relDensity D₀ (F j))) /
        (A.card : ℝ) ^ 2 := by
  rw [signedAvgCorr_real_eq_expect_sq D₀ F]
  exact sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Extracting both support inclusion and the real correlation bound from
`signedAvgCorr D₀ F A ≤ ENNReal.ofReal γ`. -/
private theorem signedAvgCorr_le_ofReal_elim {ι : Type*} {D₀ : PMF X} {F : ι → PMF X}
    {A : Finset ι} {γ : ℝ} (hγ : 0 ≤ γ) (h : signedAvgCorr D₀ F A ≤ ENNReal.ofReal γ) :
    (∀ i ∈ A, (F i).support ⊆ D₀.support) ∧
      (∑ i ∈ A, ∑ j ∈ A, innerD0 D₀ (relDensity D₀ (F i)) (relDensity D₀ (F j))) /
          (A.card : ℝ) ^ 2 ≤ γ := by
  have hsupp : ∀ i ∈ A, (F i).support ⊆ D₀.support := fun i hi => by
    by_contra hnot
    have htop := signedAvgCorr_eq_top_iff.mpr ⟨i, hi, hnot⟩
    rw [htop] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  rw [signedAvgCorr_eq_ofReal hsupp, ENNReal.ofReal_le_ofReal_iff hγ] at h
  exact ⟨hsupp, h⟩

/-- Averaged difference of expectations against the average relative density over a nonempty
subfamily `A` supported inside `D₀.support`. -/
private theorem avg_pmfExpect_sub_sq_le {ι : Type*} {D₀ : PMF X} {F : ι → PMF X}
    {A : Finset ι} (hA : A.Nonempty) (hsupp : ∀ i ∈ A, (F i).support ⊆ D₀.support) (g : X → ℝ) :
    ((∑ i ∈ A, (PMF.expect (F i) g - PMF.expect D₀ g)) / (A.card : ℝ)) ^ 2 ≤
      PMF.inner D₀ g g *
        ((∑ i ∈ A, ∑ j ∈ A, innerD0 D₀ (relDensity D₀ (F i)) (relDensity D₀ (F j))) /
          (A.card : ℝ) ^ 2) := by
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  let h : X → ℝ := fun x => (∑ i ∈ A, relDensity D₀ (F i) x) / (A.card : ℝ)
  have hmean :
      (∑ i ∈ A, (PMF.expect (F i) g - PMF.expect D₀ g)) / (A.card : ℝ) = PMF.inner D₀ g h := by
    have hsum_eq : ∑ i ∈ A, (PMF.expect (F i) g - PMF.expect D₀ g) =
        ∑ i ∈ A, PMF.inner D₀ g (relDensity D₀ (F i)) :=
      sum_congr rfl fun i hi => by
        rw [show relDensity D₀ (F i) = PMF.relDensity D₀ (F i) from
          funext (relDensity_apply D₀ (F i))]
        exact PMF.expect_sub_eq_inner_relDensity (hsupp i hi) g
    rw [hsum_eq]
    sum_ring [PMF.inner, h]
  have hhh : PMF.inner D₀ h h =
      (∑ i ∈ A, ∑ j ∈ A, innerD0 D₀ (relDensity D₀ (F i)) (relDensity D₀ (F j))) /
        (A.card : ℝ) ^ 2 := by
    rw [signedAvgCorr_real_eq_expect_sq D₀ F]
    exact sum_congr rfl fun _ _ => by simp [h, sq]
  rw [hmean, ← hhh]
  exact PMF.inner_sq_le D₀ g h

/-- Squared averaged expectation shift over a subfamily with `signedAvgCorr ≤ γ` is at most
`PMF.variance D₀ f * γ`. -/
private theorem sq_avg_expect_sub_le_variance_mul {ι : Type*} {D₀ : PMF X} {F : ι → PMF X}
    {A : Finset ι} {γ : ℝ} (hA : A.Nonempty) (hγ : 0 ≤ γ)
    (hcorr : signedAvgCorr D₀ F A ≤ ENNReal.ofReal γ) (f : X → ℝ) :
    ((∑ i ∈ A, (PMF.expect (F i) f - PMF.expect D₀ f)) / (A.card : ℝ)) ^ 2 ≤
      PMF.variance D₀ f * γ := by
  obtain ⟨hsupp, hreal⟩ := signedAvgCorr_le_ofReal_elim hγ hcorr
  set μ₀ := PMF.expect D₀ f
  have hcs := avg_pmfExpect_sub_sq_le hA hsupp (fun x => f x - μ₀)
  have hnorm : PMF.inner D₀ (fun x => f x - μ₀) (fun x => f x - μ₀) = PMF.variance D₀ f := by
    simp only [PMF.inner, μ₀, PMF.variance, sq]
  have heq : ∑ i ∈ A, (PMF.expect (F i) (fun x => f x - μ₀) - PMF.expect D₀ (fun x => f x - μ₀)) =
      ∑ i ∈ A, (PMF.expect (F i) f - μ₀) :=
    sum_congr rfl fun _ _ => by
      simp only [PMF.expect_sub, PMF.expect_const, sub_sub_sub_cancel_right, μ₀]
  rw [hnorm, heq] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hreal (PMF.variance_nonneg D₀ f))

/-- If the averaged second central moment `E_{F i}[(f - μ₀)²]` over `B` is strictly below `U`
and `signedAvgCorr D₀ F B ≤ γ`, then `Var_{D₀}[f] < 2 U + γ`. -/
private theorem variance_lt_of_avg_second_moment_lt {ι : Type*} {D₀ : PMF X} {F : ι → PMF X}
    {B : Finset ι} {γ U : ℝ} (hB : B.Nonempty) (hγ : 0 ≤ γ)
    (hcorr : signedAvgCorr D₀ F B ≤ ENNReal.ofReal γ) (f : VStatQuery X)
    (hUB : (∑ i ∈ B, PMF.expect (F i) (fun x => (f x - PMF.expect D₀ f) ^ 2)) / (B.card : ℝ) < U) :
    PMF.variance D₀ f < 2 * U + γ := by
  obtain ⟨hsupp, hreal⟩ := signedAvgCorr_le_ofReal_elim hγ hcorr
  set μ₀ := PMF.expect D₀ f
  set σ₀ := PMF.variance D₀ f
  have hσ₀_nn : 0 ≤ σ₀ := PMF.variance_nonneg D₀ f
  set g2 : X → ℝ := fun x => (f x - μ₀) ^ 2
  set UB := (∑ i ∈ B, PMF.expect (F i) g2) / (B.card : ℝ)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hμ₀ := pmfExpect_mem_Icc D₀ f
  have hg2_norm : PMF.inner D₀ g2 g2 ≤ σ₀ := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have habs : |f x - μ₀| ≤ 1 := abs_le.mpr ⟨by linarith [f.nonneg x, hμ₀.2],
      by linarith [f.le_one x, hμ₀.1]⟩
    have hsq1 : (f x - μ₀) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (f x - μ₀)]
    nlinarith [sq_nonneg (f x - μ₀)]
  have hdiff_sq : (σ₀ - UB) ^ 2 ≤ σ₀ * γ := by
    have heq : UB - σ₀ = (∑ i ∈ B, (PMF.expect (F i) g2 - PMF.expect D₀ g2)) / (B.card : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hBpos.ne']; rfl
    rw [← neg_sub, neg_sq, heq]
    exact (avg_pmfExpect_sub_sq_le hB hsupp g2).trans
      (mul_le_mul hg2_norm hreal (signedAvgCorr_real_nonneg D₀ F) (PMF.variance_nonneg D₀ f))
  have hlin : σ₀ - UB ≤ (σ₀ + γ) / 2 := by
    by_cases hsign : σ₀ - UB ≤ 0
    · linarith [PMF.variance_nonneg D₀ f]
    · have hpos' : 0 ≤ σ₀ - UB := le_of_not_ge hsign
      nlinarith [sq_nonneg ((σ₀ - γ) / 2)]
  linarith

/-! ### Median split and flip-symmetry helpers -/

/-- Median split of a finite set along a real-valued key: any finite set `S` of cardinality `r ≥ 1`
splits into subsets `B, T ⊆ S` of cardinalities at least `r / 2` separated by a threshold `M`. -/
private theorem exists_median_split {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (key : ι → ℝ) :
    ∃ M : ℝ, ∃ B T : Finset ι,
      B ⊆ S ∧ T ⊆ S ∧ B.Nonempty ∧ T.Nonempty ∧
      S.card ≤ 2 * B.card ∧ S.card ≤ 2 * T.card ∧
      (∀ i ∈ B, key i ≤ M) ∧ (∀ i ∈ T, M ≤ key i) := by
  classical
  let le : ι → ι → Bool := fun a b => decide (key a ≤ key b)
  let L : List ι := S.toList.mergeSort le
  have hperm : L.Perm S.toList := List.mergeSort_perm S.toList le
  have hlen : L.length = S.card := by rw [hperm.length_eq, Finset.length_toList]
  have hpos : 0 < L.length := by rw [hlen]; exact hS.card_pos
  have hnodup : L.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hsorted : L.Pairwise (fun a b => key a ≤ key b) :=
    (List.pairwise_mergeSort (le := le)
      (fun _ _ _ hab hbc => by
        simp only [le, decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      S.toList).imp fun h => by simpa only [le, decide_eq_true_eq] using h
  let k := (L.length - 1) / 2
  have hklt : k < L.length := by omega
  refine ⟨key L[k], (L.take (k + 1)).toFinset, (L.drop k).toFinset,
    fun x hx =>
      Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))),
    fun x hx =>
      Finset.mem_toList.mp (hperm.mem_iff.mp (List.mem_of_mem_drop (List.mem_toFinset.mp hx))),
    ⟨L[0], List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩)⟩,
    ⟨L[k], List.mem_toFinset.mpr (List.mem_drop_iff_getElem.mpr ⟨0, by omega, by simp⟩)⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, min_eq_left (by omega), ← hlen]
    omega
  · rw [List.toFinset_card_of_nodup hnodup.drop, List.length_drop, ← hlen]; omega
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hx)
    rcases (show j ≤ k by omega).eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted j k (by omega) hklt hlt
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp (List.mem_toFinset.mp hx)
    rcases Nat.eq_zero_or_pos j with rfl | hposj
    · simp
    · exact List.pairwise_iff_getElem.mp hsorted k (k + j) hklt (by omega) (by omega)

/-- Flip a `[0, 1]`-valued query `f` to `1 - f`. -/
private def VStatQuery.flip (f : VStatQuery X) : VStatQuery X where
  toFun x := 1 - f x
  mem_Icc' x := ⟨by linarith [f.le_one x], by linarith [f.nonneg x]⟩

private theorem pmfExpect_flip (D : PMF X) (f : VStatQuery X) :
    PMF.expect D f.flip = 1 - PMF.expect D f := by
  change PMF.expect D (fun x => 1 - f x) = _
  rw [PMF.expect_sub, PMF.expect_const]

private theorem variance_flip (D : PMF X) (f : VStatQuery X) :
    PMF.variance D f.flip = PMF.variance D f := by
  simp only [PMF.variance, pmfExpect_flip]
  refine sum_congr rfl fun x _ => ?_
  change (D x).toReal * ((1 - f x) - (1 - PMF.expect D f)) ^ 2 = _
  ring

/-- A flip-invariant tolerance converts a uniform one-sided bound into a two-sided `Set.ncard`
bound. -/
private theorem card_bad_le_of_one_sided {ι : Type*} [Finite ι]
    (D₀ : PMF X) (F : ι → PMF X) (tol : ι → VStatQuery X → ℝ)
    (htol : ∀ i g, tol i g.flip = tol i g) (f : VStatQuery X) (d : ℕ) {b : ℝ}
    (hside : ∀ g : VStatQuery X,
      ({i : ι | tol i g < PMF.expect (F i) g - PMF.expect D₀ g}.ncard : ℝ) * (d : ℝ) ≤ b) :
    ({i : ι | ¬ |PMF.expect D₀ f - PMF.expect (F i) f| ≤ tol i f}.ncard : ℝ) * (d : ℝ) ≤
      2 * b := by
  let side (g : VStatQuery X) : Set ι := {i | tol i g < PMF.expect (F i) g - PMF.expect D₀ g}
  let bad : Set ι := {i | ¬ |PMF.expect D₀ f - PMF.expect (F i) f| ≤ tol i f}
  have hcover : bad ⊆ side f ∪ side f.flip := fun i hi => by
    rcases lt_abs.mp (not_le.mp hi) with h | h
    · exact Or.inr (by simp only [side, Set.mem_ofPred_eq, htol, pmfExpect_flip]; linarith)
    · exact Or.inl (by simp only [side, Set.mem_ofPred_eq]; linarith)
  have hcard : (bad.ncard : ℝ) ≤ ((side f).ncard : ℝ) + ((side f.flip).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hcover (Set.toFinite _)).trans
      (Set.ncard_union_le (side f) (side f.flip))
  calc (bad.ncard : ℝ) * (d : ℝ)
      ≤ ((side f).ncard + (side f.flip).ncard) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg d)
    _ = (side f).ncard * (d : ℝ) + (side f.flip).ncard * (d : ℝ) := add_mul _ _ _
    _ ≤ b + b := add_le_add (hside f) (hside f.flip)
    _ = 2 * b := (two_mul b).symm

/-! ### Single-query bad-set bounds for `VSTAT(N)` and Bernoulli `VSTAT(N)` -/

/-- Single-query bad-set bound for the variance-based `VSTAT(N)` oracle via median splitting:
at most `2 m / d` distributions in `F` reject `PMF.expect D₀ f` on the upper side, whenever
`2 (N + 1) γ + (N γ)² ≤ 1`. -/
private theorem card_vstat_bad_pos_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ N : ℝ} {d : ℕ}
    (hN : 0 < N) (hcond : 2 * (N + 1) * γ + (N * γ) ^ 2 ≤ 1)
    (hsda : HasSignedSDA D₀ F γ d) (f : VStatQuery X) :
    ({i : ι | max (1 / N) (Real.sqrt (PMF.variance (F i) f / N)) <
        PMF.expect (F i) f - PMF.expect D₀ f}.ncard : ℝ) * (d : ℝ) ≤
      2 * (Fintype.card ι : ℝ) := by
  classical
  set S : Finset ι := (univ : Finset ι).filter fun i =>
    max (1 / N) (Real.sqrt (PMF.variance (F i) f / N)) < PMF.expect (F i) f - PMF.expect D₀ f
  have hncard : {i : ι | max (1 / N) (Real.sqrt (PMF.variance (F i) f / N)) <
      PMF.expect (F i) f - PMF.expect D₀ f}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [S]
  rw [hncard]
  by_contra hgt; push Not at hgt
  have hcardpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSpos : 0 < S.card := by
    by_contra h0; have : S.card = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at hgt; linarith
  obtain ⟨M, B, T, hBS, hTS, hBne, hTne, hBcard, hTcard, hBmax, hTmin⟩ :=
    exists_median_split S (Finset.card_pos.mp hSpos) (fun i => PMF.expect (F i) f - PMF.expect D₀ f)
  have ⟨hγ, hBenn⟩ := (hasSignedSDA_iff _ _ _ _).mp hsda B (by cast_nlinarith) hBne
  have hTenn := ((hasSignedSDA_iff _ _ _ _).mp hsda T (by cast_nlinarith) hTne).2
  have hmemS (i : ι) (hi : i ∈ S) :=
    lt_of_max_sqrt_div_lt hN (PMF.variance_nonneg (F i) f) (mem_filter.mp hi).2
  have hMgt : 1 / N < M :=
    let ⟨i0, hi0⟩ := hBne
    lt_of_lt_of_le (hmemS i0 (hBS hi0)).1 (hBmax i0 hi0)
  have hMpos : 0 < M := lt_trans (one_div_pos.mpr hN) hMgt
  have hUB_lt : (∑ i ∈ B, PMF.expect (F i) (fun x => (f x - PMF.expect D₀ f) ^ 2)) /
      (B.card : ℝ) < (N + 1) * M ^ 2 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hBne.card_pos), ← mul_comm (B.card : ℝ), ← nsmul_eq_mul,
      ← sum_const]
    refine sum_lt_sum_of_nonempty hBne fun i hi => ?_
    have ⟨h1, h2⟩ := hmemS i (hBS hi)
    have hpos_d : 0 < PMF.expect (F i) f - PMF.expect D₀ f := lt_trans (one_div_pos.mpr hN) h1
    rw [pmfExpect_sub_sq]
    nlinarith [pow_le_pow_left₀ hpos_d.le (hBmax i hi) 2]
  have hσ₀_le := variance_lt_of_avg_second_moment_lt hBne hγ hBenn f hUB_lt
  have hM_le_T : M ≤ (∑ i ∈ T, (PMF.expect (F i) f - PMF.expect D₀ f)) / (T.card : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hTne.card_pos), ← mul_comm (T.card : ℝ), ← nsmul_eq_mul,
      ← sum_const]
    exact sum_le_sum hTmin
  have hM_sq_le : M ^ 2 ≤ PMF.variance D₀ f * γ :=
    (pow_le_pow_left₀ hMpos.le hM_le_T 2).trans (sq_avg_expect_sub_le_variance_mul hTne hγ hTenn f)
  have h1_lt_NM : 1 < N * M := by linarith [(div_lt_iff₀ hN).mp hMgt]
  have hγsq : γ ^ 2 ≤ (N * γ) ^ 2 * M ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ (N * M) ^ 2 by nlinarith) (sq_nonneg γ)]
  rcases hγ.eq_or_lt with rfl | hγpos
  · nlinarith [mul_zero (PMF.variance D₀ f)]
  · nlinarith [mul_lt_mul_of_pos_right hσ₀_le hγpos, mul_le_mul_of_nonneg_right hcond (sq_nonneg M)]

/-- Single-query two-sided bad-set bound for variance-based `VSTAT(N)`: at most `4 m / d`
distributions in `F` reject `PMF.expect D₀ f`. -/
theorem card_vstat_bad_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ N : ℝ} {d : ℕ}
    (hN : 0 < N) (hcond : 2 * (N + 1) * γ + (N * γ) ^ 2 ≤ 1)
    (hsda : HasSignedSDA D₀ F γ d) (f : VStatQuery X) :
    ({i : ι | ¬ vstatValid (F i) N f (PMF.expect D₀ f)}.ncard : ℝ) * (d : ℝ) ≤
      4 * (Fintype.card ι : ℝ) := by
  let tol (i : ι) (g : VStatQuery X) := max (1 / N) (Real.sqrt (PMF.variance (F i) g / N))
  have h := card_bad_le_of_one_sided D₀ F tol (fun i g => by simp only [tol, variance_flip]) f d
    (card_vstat_bad_pos_le hN hcond hsda)
  simpa only [vstatValid_iff, ← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] using h

/-- Single-query one-sided bad-set bound for Bernoulli-variance `VSTAT(N)`. -/
private theorem card_vstatBernoulli_bad_pos_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ N : ℝ} {d : ℕ}
    (hN : 0 < N) (hcond : 2 * N * γ ≤ 1)
    (hsda : HasSignedSDA D₀ F γ d) (g : VStatQuery X) :
    ({i : ι | vstatTol (PMF.expect (F i) g) N <
        PMF.expect (F i) g - PMF.expect D₀ g}.ncard : ℝ) * (d : ℝ) ≤
      (Fintype.card ι : ℝ) := by
  classical
  set S : Finset ι := (univ : Finset ι).filter fun i =>
    vstatTol (PMF.expect (F i) g) N < PMF.expect (F i) g - PMF.expect D₀ g
  have hncard : {i : ι | vstatTol (PMF.expect (F i) g) N <
      PMF.expect (F i) g - PMF.expect D₀ g}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext i; simp [S]
  rw [hncard]
  by_contra hgt; push Not at hgt
  have hcardpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hSne : S.Nonempty := Finset.card_pos.mp <| by
    by_contra h0; have : S.card = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at hgt; linarith
  have ⟨hγ, hSenn⟩ := (hasSignedSDA_iff _ _ _ _).mp hsda S (by linarith) hSne
  set μ₀ := PMF.expect D₀ g
  have hμ₀ := pmfExpect_mem_Icc D₀ g
  have hμ₀_prod_nn : 0 ≤ μ₀ * (1 - μ₀) := mul_nonneg hμ₀.1 (sub_nonneg.mpr hμ₀.2)
  have havg_gt : Real.sqrt (μ₀ * (1 - μ₀) / (2 * N)) <
      (∑ i ∈ S, (PMF.expect (F i) g - μ₀)) / (S.card : ℝ) := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hSne.card_pos), ← mul_comm (S.card : ℝ), ← nsmul_eq_mul,
      ← sum_const]
    refine sum_lt_sum_of_nonempty hSne fun i hi => ?_
    have hμi := pmfExpect_mem_Icc (F i) g
    exact sqrt_div_two_lt_of_vstatTol_lt hN hμ₀.1 hμ₀.2 hμi.1 hμi.2 (mem_filter.mp hi).2
  have hsq_lt : μ₀ * (1 - μ₀) / (2 * N) <
      ((∑ i ∈ S, (PMF.expect (F i) g - μ₀)) / (S.card : ℝ)) ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg hμ₀_prod_nn (by positivity))]
    exact pow_lt_pow_left₀ havg_gt (Real.sqrt_nonneg _) two_ne_zero
  have hupper : ((∑ i ∈ S, (PMF.expect (F i) g - μ₀)) / (S.card : ℝ)) ^ 2 ≤ μ₀ * (1 - μ₀) * γ :=
    (sq_avg_expect_sub_le_variance_mul hSne hγ hSenn g).trans
      (mul_le_mul_of_nonneg_right (variance_le_mul_one_sub D₀ g) hγ)
  have hdiv_le : μ₀ * (1 - μ₀) * γ ≤ μ₀ * (1 - μ₀) / (2 * N) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- Single-query bad-set bound for Bernoulli-variance `VSTAT(N)`: at most `2 m / d` distributions
in `F` reject `PMF.expect D₀ f` whenever `2 N γ ≤ 1`. -/
theorem card_vstatBernoulli_bad_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ N : ℝ} {d : ℕ}
    (hN : 0 < N) (hcond : 2 * N * γ ≤ 1)
    (hsda : HasSignedSDA D₀ F γ d) (f : VStatQuery X) :
    ({i : ι | ¬ vstatBernoulliValid (F i) N f (PMF.expect D₀ f)}.ncard : ℝ) * (d : ℝ) ≤
      2 * (Fintype.card ι : ℝ) := by
  let tol (i : ι) (g : VStatQuery X) := vstatTol (PMF.expect (F i) g) N
  have h := card_bad_le_of_one_sided D₀ F tol
    (fun i g => by simp only [tol, pmfExpect_flip, vstatTol_one_sub]) f d
    (card_vstatBernoulli_bad_pos_le hN hcond hsda)
  simpa only [vstatBernoulliValid_iff] using h

end BadSet

end Cslib.MachineLearning.StatisticalQuery
