/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.FingerprintingCodes
import CslibFrontier.Probability.Azuma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fingerprinting-code lower bounds for approximate differential privacy

This module establishes the **Bun–Ullman–Vadhan** [BunUllmanVadhan2018] and **Steinke–Ullman**
[SteinkeUllman2017] sample-complexity and accuracy lower bounds for `(ε, δ)`-differentially private
one-way marginals (`Cslib.Privacy.oneWayMarginals`, building on Tardos's fingerprinting codes
[Tardos2008] and the exact finite Beta-binomial code law in
`CslibFrontier.Privacy.DifferentialPrivacy.FingerprintingCodes`).

Whereas the packing lower bound of `CslibFrontier.Privacy.DifferentialPrivacy.Packing`
[DworkRoth2014] requires pure `(ε, 0)`-differential privacy and yields `n = Ω(|κ| / ε)`,
fingerprinting codes apply to approximate `(ε, δ)`-differential privacy for `δ = O(1 / n)` and
prove the optimal `n = Ω(√|κ| / (α ε))` tradeoff:

1. **Master expected-error bound**
   (`DifferentiallyPrivate.sqrt_card_mul_le_of_expected_error`):
   combining `DifferentiallyPrivate.tsum_toReal_mul_signed_le` with the out-of-sample sign symmetry
   `fingerprintingCodePMF_replaced_pos_eq_neg`, `L¹` bound
   `fingerprintingCodePMF_replaced_abs_le_sqrt`, and in-sample correlation lower bound
   `fingerprintingCodePMF_sum_score_ge` gives, for every `ε ≥ 0` and finite `δ`,
   `√|κ| · (1 / 6 - γ / 2 - (1 + exp (-ε)) · n · δ) ≤ n · (exp ε - exp (-ε)) / 2`.
2. **High-probability constant-error `Ω(√|κ| / ε)` bound**
   (`DifferentiallyPrivate.sqrt_card_mul_le_of_oneWayMarginals_prob`,
   `DifferentiallyPrivate.sqrt_card_le_of_oneWayMarginals`):
   clamping answers to `[0, 1]` converts per-query `(α, β)` high-probability accuracy on
   `oneWayMarginals` into expected clipped error at most `α + β`, yielding
   `√|κ| ≤ 36 · n · ε` whenever `0 ≤ ε ≤ 1`, `α + β ≤ 1 / 6`, and `n · δ ≤ 1 / 48`.
3. **Deterministic padding and small-error `Ω(√|κ| / (α ε))` scaling**
   (`DifferentiallyPrivate.sqrt_card_mul_le_of_oneWayMarginals_unnormalized`,
   `DifferentiallyPrivate.sqrt_card_le_of_oneWayMarginals_unnormalized`,
   `DifferentiallyPrivate.sqrt_card_le_of_oneWayMarginals_small_error`,
   `DifferentiallyPrivate.exists_error_gt_of_oneWayMarginals`):
   embedding an `m`-row dataset into `n` rows by padding with `n - m` all-`false` rows preserves
   `HammingAdjacent` and leaves `oneWayMarginals` unchanged. Choosing `m = max 1 ⌈12 E⌉₊` upgrades
   unnormalized error `E ≤ n / 12` to `√|κ| ≤ 36 · (12 E + 1) · ε`; combining with the single-row
   differential-privacy lower bound `1 / 2 ≤ α · n` gives `√|κ| ≤ 504 · α · n · ε`
   (`n = Ω(√|κ| / (α ε))`) for `α ≤ 1 / 12`.

## Main results

* `Cslib.Privacy.DifferentiallyPrivate.sqrt_card_mul_le_of_expected_error`: master expected-error
  fingerprinting bound on an arbitrary nonempty finite row index `ι`.
* `Cslib.Privacy.DifferentiallyPrivate.sqrt_card_mul_le_of_oneWayMarginals_prob`: general
  `(α, β, ε, δ)` high-probability per-query bound on `oneWayMarginals`.
* `Cslib.Privacy.DifferentiallyPrivate.sqrt_card_le_of_oneWayMarginals`: constant-error
  `√|κ| ≤ 36 · |ι| · ε` lower bound for `(ε, δ)`-DP one-way marginals.
* `Cslib.Privacy.DifferentiallyPrivate.sqrt_card_mul_le_of_oneWayMarginals_unnormalized`: padded
  `m`-row unnormalized-error bound for arbitrary `1 ≤ m ≤ |ι|`.
* `Cslib.Privacy.DifferentiallyPrivate.sqrt_card_le_of_oneWayMarginals_unnormalized`: unnormalized
  error lower bound `√|κ| ≤ 36 · (12 E + 1) · ε` for `E ≤ |ι| / 12`.
* `Cslib.Privacy.DifferentiallyPrivate.sqrt_card_le_of_oneWayMarginals_small_error`: small-error
  sample-complexity lower bound `√|κ| ≤ 504 · α · |ι| · ε` under per-query accuracy.
* `Cslib.Privacy.DifferentiallyPrivate.exists_error_gt_of_oneWayMarginals`: existential inaccuracy
  witness when `36 · (12 α |ι| + 1) · ε < √|κ|`.

## References

* [M. Bun, J. Ullman, S. Vadhan, *Fingerprinting Codes and the Price of Approximate Differential
  Privacy*][BunUllmanVadhan2018]
* [C. Dwork, A. Roth, *The Algorithmic Foundations of Differential Privacy*][DworkRoth2014]
* [T. Steinke, J. Ullman, *Between Pure and Approximate Differential Privacy*][SteinkeUllman2017]
* [G. Tardos, *Optimal Probabilistic Fingerprint Codes*][Tardos2008]
-/

open scoped ENNReal BigOperators

public section

namespace Cslib.Privacy

/-! ### Private analytic and clamping helpers -/

section Helpers

private theorem exp_sub_exp_neg_div_two_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (Real.exp ε - Real.exp (-ε)) / 2 ≤ 3 / 2 * ε := by
  have hlow : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
  have hb := Real.exp_bound (x := ε) (by rw [abs_of_nonneg hε0]; exact hε1) (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one, sq_abs] at hb
  norm_num [Nat.factorial] at hb
  have h1 := (abs_le.mp hb).2
  nlinarith

private def clipUnit (t : ℝ) : ℝ :=
  max 0 (min 1 t)

private theorem clipUnit_nonneg (t : ℝ) : 0 ≤ clipUnit t :=
  le_max_left _ _

private theorem clipUnit_le_one (t : ℝ) : clipUnit t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem abs_clipUnit_le_one (t : ℝ) : |clipUnit t| ≤ 1 := by
  rw [abs_of_nonneg (clipUnit_nonneg t)]
  exact clipUnit_le_one t

private theorem abs_clipUnit_sub_le {t u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |clipUnit t - u| ≤ |t - u| := by
  unfold clipUnit
  rcases le_total t 0 with ht0 | ht0
  · rw [min_eq_right (ht0.trans zero_le_one), max_eq_left ht0,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht0]
    · rw [min_eq_left ht1, max_eq_right zero_le_one,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

private theorem abs_clipUnit_sub_le_one {t u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |clipUnit t - u| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [clipUnit_nonneg t, clipUnit_le_one t]

private theorem oneWayMarginals_div_card_nonneg {ι κ : Type*} [Fintype ι]
    (x : ι → κ → Bool) (j : κ) :
    0 ≤ oneWayMarginals x j / (Fintype.card ι : ℝ) := by
  rw [oneWayMarginals_apply]
  positivity

private theorem oneWayMarginals_div_card_le_one {ι κ : Type*} [Fintype ι]
    (x : ι → κ → Bool) (j : κ) :
    oneWayMarginals x j / (Fintype.card ι : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos), oneWayMarginals_apply]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

private theorem tsum_clipUnit_error_le_of_toOuterMeasure {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (μ : PMF (κ → ℝ)) (x : ι → κ → Bool) (j : κ) {α β : ℝ} (hα : 0 ≤ α)
    (hp : ENNReal.ofReal (1 - β) ≤
      μ.toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ α * (Fintype.card ι : ℝ)}) :
    ∑' a, (μ a).toReal *
        |clipUnit (a j / (Fintype.card ι : ℝ)) - oneWayMarginals x j / (Fintype.card ι : ℝ)| ≤
      α + β := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu0 := oneWayMarginals_div_card_nonneg x j
  have hu1 := oneWayMarginals_div_card_le_one x j
  set f : (κ → ℝ) → ℝ := fun a =>
    |clipUnit (a j / (Fintype.card ι : ℝ)) - oneWayMarginals x j / (Fintype.card ι : ℝ)|
  have hf_le_one : ∀ a, f a ≤ 1 := fun a => abs_clipUnit_sub_le_one hu0 hu1
  have hsum_f : Summable fun a => (μ a).toReal * f a :=
    Probability.PMF.summable_toReal_mul_of_abs_le μ f (C := 1) fun a _ => by
      rw [abs_of_nonneg (abs_nonneg _)]
      exact hf_le_one a
  rcases le_or_gt 1 β with hβ1 | hβ1
  · calc ∑' a, (μ a).toReal * f a
        ≤ ∑' a, (μ a).toReal * 1 :=
          Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hf_le_one a)
            ENNReal.toReal_nonneg) hsum_f ((Probability.PMF.summable_toReal μ).mul_right 1)
      _ = 1 := by rw [tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]
      _ ≤ α + β := by linarith
  · set S : Set (κ → ℝ) := {a | |a j - oneWayMarginals x j| ≤ α * (Fintype.card ι : ℝ)}
    have hpt : ∀ a, f a ≤ α + Sᶜ.indicator (fun _ => (1 : ℝ)) a := fun a => by
      by_cases ha : a ∈ S
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ha), add_zero]
        calc f a ≤ |a j / (Fintype.card ι : ℝ) - oneWayMarginals x j / (Fintype.card ι : ℝ)| :=
              abs_clipUnit_sub_le hu0 hu1
          _ = |a j - oneWayMarginals x j| / (Fintype.card ι : ℝ) := by
              rw [← sub_div, abs_div, abs_of_pos hn_pos]
          _ ≤ α := (div_le_iff₀ hn_pos).mpr ha
      · rw [Set.indicator_of_mem ha]
        linarith [hf_le_one a]
    have hsum_ind : Summable fun a => (μ a).toReal * Sᶜ.indicator (fun _ => (1 : ℝ)) a :=
      Probability.PMF.summable_toReal_mul_of_abs_le μ _ (C := 1) fun a _ => by
        by_cases ha : a ∈ Sᶜ <;> simp [ha]
    have hind_eq : ∑' a, (μ a).toReal * Sᶜ.indicator (fun _ => (1 : ℝ)) a =
        (μ.toOuterMeasure Sᶜ).toReal := by
      rw [Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
        ENNReal.tsum_toReal_eq fun a => ENNReal.mul_ne_top (μ.apply_ne_top a)
          (by by_cases ha : a ∈ Sᶜ <;> simp [ha])]
      exact tsum_congr fun a => by by_cases ha : a ∈ Sᶜ <;> simp [ha]
    have hcompl_le : (μ.toOuterMeasure Sᶜ).toReal ≤ β := by
      have hS : 1 - β ≤ (μ.toOuterMeasure S).toReal := by
        simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - β)] using
          ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top μ S) hp
      linarith [Probability.PMF.toOuterMeasure_toReal_add_compl μ S]
    calc ∑' a, (μ a).toReal * f a
        ≤ ∑' a, ((μ a).toReal * α + (μ a).toReal * Sᶜ.indicator (fun _ => (1 : ℝ)) a) :=
          Summable.tsum_le_tsum (fun a => by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg) hsum_f
            (((Probability.PMF.summable_toReal μ).mul_right α).add hsum_ind)
      _ = α + (μ.toOuterMeasure Sᶜ).toReal := by
          rw [((Probability.PMF.summable_toReal μ).mul_right α).tsum_add hsum_ind,
            tsum_mul_right, Probability.PMF.tsum_toReal, one_mul, hind_eq]
      _ ≤ α + β := by linarith

private theorem fingerprinting_pos_add_neg_eq_abs {n : ℕ} {κ R : Type*} [Fintype κ]
    (M : (Fin n → κ → Bool) → PMF R) (proj : R → κ → ℝ) (hproj : ∀ r j, |proj r j| ≤ 1)
    (i : Fin n) (V : κ → BitString (n + 2)) :
    (∑' r, (M (fingerprintingReplaced V i) r).toReal * max (fingerprintingScore V i (proj r)) 0) +
        (∑' r, (M (fingerprintingReplaced V i) r).toReal *
          max (-fingerprintingScore V i (proj r)) 0) =
      ∑' r, (M (fingerprintingReplaced V i) r).toReal * |fingerprintingScore V i (proj r)| := by
  have hsum_pos : Summable fun r => (M (fingerprintingReplaced V i) r).toReal *
      max (fingerprintingScore V i (proj r)) 0 :=
    Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := (Fintype.card κ : ℝ)) fun r _ => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (abs_fingerprintingScore_le V i (hproj r)))
        (Nat.cast_nonneg _)
  have hsum_neg : Summable fun r => (M (fingerprintingReplaced V i) r).toReal *
      max (-fingerprintingScore V i (proj r)) 0 :=
    Probability.PMF.summable_toReal_mul_of_abs_le _ _ (C := (Fintype.card κ : ℝ)) fun r _ => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans (abs_fingerprintingScore_le V i (hproj r)))
        (Nat.cast_nonneg _)
  rw [← hsum_pos.tsum_add hsum_neg]
  refine tsum_congr fun r => ?_
  rw [← mul_add]
  congr 1
  rcases le_total 0 (fingerprintingScore V i (proj r)) with hs | hs
  · rw [max_eq_left hs, max_eq_right (by linarith), add_zero, abs_of_nonneg hs]
  · rw [max_eq_right hs, max_eq_left (by linarith), zero_add, abs_of_nonpos hs]

private theorem fingerprinting_per_user_dp_upper {n : ℕ} {κ R : Type*} [Fintype κ] [DecidableEq κ]
    {M : (Fin n → κ → Bool) → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hε : 0 ≤ ε) (hδ : δ ≠ ⊤)
    (proj : R → κ → ℝ) (hproj : ∀ r j, |proj r j| ≤ 1) (i : Fin n) :
    ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
        (∑' r, (M (fingerprintingDataset V) r).toReal * fingerprintingScore V i (proj r)) ≤
      ((Real.exp ε - Real.exp (-ε)) / 2) * Real.sqrt (Fintype.card κ : ℝ) +
        (1 + Real.exp (-ε)) * δ.toReal * (Fintype.card κ : ℝ) := by
  set P : ℝ := ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
      (∑' r, (M (fingerprintingReplaced V i) r).toReal * max (fingerprintingScore V i (proj r)) 0)
  set N : ℝ := ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
      (∑' r, (M (fingerprintingReplaced V i) r).toReal *
        max (-fingerprintingScore V i (proj r)) 0)
  set A : ℝ := ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
      (∑' r, (M (fingerprintingReplaced V i) r).toReal * |fingerprintingScore V i (proj r)|)
  have hPN : P = N := fingerprintingCodePMF_replaced_pos_eq_neg M proj i
  have hPA : P + N = A := by
    simp only [P, N, A, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [← mul_add, fingerprinting_pos_add_neg_eq_abs M proj hproj i V]
  have hA_le : A ≤ Real.sqrt (Fintype.card κ : ℝ) :=
    fingerprintingCodePMF_replaced_abs_le_sqrt M proj hproj i
  have hdp_sum :
      ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
          (∑' r, (M (fingerprintingDataset V) r).toReal * fingerprintingScore V i (proj r)) ≤
        Real.exp ε * P - Real.exp (-ε) * N +
          (1 + Real.exp (-ε)) * δ.toReal * (Fintype.card κ : ℝ) := by
    calc ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
            (∑' r, (M (fingerprintingDataset V) r).toReal * fingerprintingScore V i (proj r))
        ≤ ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
            (Real.exp ε * (∑' r, (M (fingerprintingReplaced V i) r).toReal *
                max (fingerprintingScore V i (proj r)) 0) -
              Real.exp (-ε) * (∑' r, (M (fingerprintingReplaced V i) r).toReal *
                max (-fingerprintingScore V i (proj r)) 0) +
              (1 + Real.exp (-ε)) * δ.toReal * (Fintype.card κ : ℝ)) := by
          refine Finset.sum_le_sum fun V _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have hadj := hammingAdjacent_fingerprintingDataset_replaced V i
          exact hM.tsum_toReal_mul_signed_le hδ hadj hadj.symm
            fun r => abs_fingerprintingScore_le V i (hproj r)
      _ = Real.exp ε * P - Real.exp (-ε) * N +
            (1 + Real.exp (-ε)) * δ.toReal * (Fintype.card κ : ℝ) := by
          simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.sum_mul, Probability.PMF.sum_toReal (fingerprintingCodePMF n κ), one_mul]
          have hP : ∑ V, (fingerprintingCodePMF n κ V).toReal * (Real.exp ε *
              (∑' r, (M (fingerprintingReplaced V i) r).toReal *
                max (fingerprintingScore V i (proj r)) 0)) = Real.exp ε * P := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          have hN : ∑ V, (fingerprintingCodePMF n κ V).toReal * (Real.exp (-ε) *
              (∑' r, (M (fingerprintingReplaced V i) r).toReal *
                max (-fingerprintingScore V i (proj r)) 0)) = Real.exp (-ε) * N := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hP, hN]
  have hsinh_nn : 0 ≤ (Real.exp ε - Real.exp (-ε)) / 2 := by
    have : Real.exp (-ε) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcomb : Real.exp ε * P - Real.exp (-ε) * N = ((Real.exp ε - Real.exp (-ε)) / 2) * A := by
    have hP_eq : P = A / 2 := by linarith
    have hN_eq : N = A / 2 := by linarith
    rw [hP_eq, hN_eq]
    ring
  have hmul_le : ((Real.exp ε - Real.exp (-ε)) / 2) * A ≤
      ((Real.exp ε - Real.exp (-ε)) / 2) * Real.sqrt (Fintype.card κ : ℝ) :=
    mul_le_mul_of_nonneg_left hA_le hsinh_nn
  linarith

private def padDataset {ι κ : Type*} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι)) (m : ℕ)
    (y : Fin m → κ → Bool) : ι → κ → Bool :=
  fun i => if h : (e i : ℕ) < m then y ⟨(e i : ℕ), h⟩ else fun _ => false

private theorem hammingAdjacent_padDataset {ι κ : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) (m : ℕ) {y y' : Fin m → κ → Bool}
    (hyy' : HammingAdjacent y y') :
    HammingAdjacent (padDataset e m y) (padDataset e m y') := by
  intro i₁ hi₁ i₂ hi₂
  have h1 : (e i₁ : ℕ) < m := by
    by_contra h
    exact hi₁ (by simp [padDataset, h])
  have h2 : (e i₂ : ℕ) < m := by
    by_contra h
    exact hi₂ (by simp [padDataset, h])
  have hy₁ : y ⟨(e i₁ : ℕ), h1⟩ ≠ y' ⟨(e i₁ : ℕ), h1⟩ := by simpa [padDataset, h1] using hi₁
  have hy₂ : y ⟨(e i₂ : ℕ), h2⟩ ≠ y' ⟨(e i₂ : ℕ), h2⟩ := by simpa [padDataset, h2] using hi₂
  have hfin : (⟨(e i₁ : ℕ), h1⟩ : Fin m) = ⟨(e i₂ : ℕ), h2⟩ := hyy' hy₁ hy₂
  exact e.injective (Fin.ext (congrArg (Fin.val (n := m)) hfin))

private theorem oneWayMarginals_padDataset {ι κ : Type*} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) {m : ℕ} (hmn : m ≤ Fintype.card ι)
    (y : Fin m → κ → Bool) (j : κ) :
    oneWayMarginals (padDataset e m y) j = oneWayMarginals y j := by
  rw [oneWayMarginals_apply, oneWayMarginals_apply]
  congr 1
  refine Finset.card_bij (fun i _ => ⟨(e i : ℕ), by
      by_contra h
      have hi := (Finset.mem_filter.mp ‹_›).2
      simp [padDataset, h] at hi⟩)
    (fun i hi => by
      have hlt : (e i : ℕ) < m := by
        by_contra h
        have hi' := (Finset.mem_filter.mp hi).2
        simp [padDataset, h] at hi'
      simpa [padDataset, hlt] using (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ heq => e.injective (Fin.ext (congrArg (Fin.val (n := m)) heq)))
    (fun r hr => ?_)
  refine ⟨e.symm (Fin.castLE hmn r),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by simp)⟩
  have hlt : ((e (e.symm (Fin.castLE hmn r)) : Fin (Fintype.card ι)) : ℕ) < m := by simp [r.isLt]
  simpa [padDataset, hlt] using (Finset.mem_filter.mp hr).2

private theorem one_half_le_of_oneWayMarginals_dp {ι κ : Type*} [Fintype ι] [Nonempty ι]
    {M : (ι → κ → Bool) → PMF (κ → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : δ ≠ ⊤)
    {α β : ℝ} (hβ : β ≤ 1 / 12) (hδ_small : (Fintype.card ι : ℝ) * δ.toReal ≤ 1 / 48)
    (hp : ∀ x j, ENNReal.ofReal (1 - β) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ α * (Fintype.card ι : ℝ)})
    (j₀ : κ) :
    1 / 2 ≤ α * (Fintype.card ι : ℝ) := by
  classical
  by_contra! hlt
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let x₀ : ι → κ → Bool := fun _ _ => false
  let x₁ : ι → κ → Bool := Function.update x₀ i₀ (fun _ => true)
  have hm0 : oneWayMarginals x₀ j₀ = 0 := by simp [oneWayMarginals_apply, x₀]
  have hm1 : oneWayMarginals x₁ j₀ = 1 := by
    rw [oneWayMarginals_apply]
    have hfilt : Finset.univ.filter (fun i => x₁ i j₀ = true) = {i₀} := by
      ext i
      by_cases hi : i = i₀ <;> simp [x₁, x₀, hi]
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  set S₀ : Set (κ → ℝ) := {a | |a j₀ - oneWayMarginals x₀ j₀| ≤ α * (Fintype.card ι : ℝ)}
  set S₁ : Set (κ → ℝ) := {a | |a j₀ - oneWayMarginals x₁ j₀| ≤ α * (Fintype.card ι : ℝ)}
  have hsub : S₁ ⊆ S₀ᶜ := fun a ha1 ha0 => by
    have h0 : |a j₀ - 0| ≤ α * (Fintype.card ι : ℝ) := by simpa [S₀, hm0] using ha0
    have h1 : |a j₀ - 1| ≤ α * (Fintype.card ι : ℝ) := by simpa [S₁, hm1] using ha1
    rw [abs_le] at h0 h1
    linarith
  have h11 : ENNReal.ofReal (11 / 12) ≤ ENNReal.ofReal (1 - β) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hS0 : 11 / 12 ≤ ((M x₀).toOuterMeasure S₀).toReal := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 11 / 12)] using
      ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) (h11.trans (hp x₀ j₀))
  have hS1_x0 : ((M x₀).toOuterMeasure S₁).toReal ≤ 1 / 12 := by
    have hle : ((M x₀).toOuterMeasure S₁).toReal ≤ ((M x₀).toOuterMeasure S₀ᶜ).toReal :=
      ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
        ((M x₀).toOuterMeasure.mono hsub)
    linarith [Probability.PMF.toOuterMeasure_toReal_add_compl (M x₀) S₀]
  have hS1_x1 : 11 / 12 ≤ ((M x₁).toOuterMeasure S₁).toReal := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 11 / 12)] using
      ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) (h11.trans (hp x₁ j₀))
  have hdp := hM (hammingAdjacent_update x₀ i₀ (fun _ => true)).symm S₁
  have hrhs_ne : ENNReal.ofReal (Real.exp ε) * (M x₀).toOuterMeasure S₁ + δ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Probability.PMF.toOuterMeasure_ne_top _ _), hδ⟩
  have hdp_real := ENNReal.toReal_mono hrhs_ne hdp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Probability.PMF.toOuterMeasure_ne_top _ _)) hδ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at hdp_real
  have hexp4 : Real.exp ε ≤ 4 := by
    have h1 := exp_sub_exp_neg_div_two_le hε0 hε1
    have h2 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hδ1 : δ.toReal ≤ 1 / 48 := by
    have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have hδnn : 0 ≤ δ.toReal := ENNReal.toReal_nonneg
    nlinarith
  have h0nn : 0 ≤ ((M x₀).toOuterMeasure S₁).toReal := ENNReal.toReal_nonneg
  nlinarith

end Helpers

namespace DifferentiallyPrivate

/-! ### Master expected-error fingerprinting bounds -/

section Master

private theorem sqrt_card_mul_le_of_expected_error_fin {n : ℕ} (hn : 1 ≤ n)
    {κ R : Type*} [Fintype κ]
    {M : (Fin n → κ → Bool) → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hε : 0 ≤ ε) (hδ : δ ≠ ⊤)
    (proj : R → κ → ℝ) (hproj : ∀ r j, |proj r j| ≤ 1)
    {γ : ℝ} (hγ : ∀ x j,
      ∑' r, (M x r).toReal * |proj r j - oneWayMarginals x j / (n : ℝ)| ≤ γ) :
    Real.sqrt (Fintype.card κ : ℝ) *
        (1 / 6 - γ / 2 - (1 + Real.exp (-ε)) * (n : ℝ) * δ.toReal) ≤
      (n : ℝ) * ((Real.exp ε - Real.exp (-ε)) / 2) := by
  classical
  have hsinh_nn : 0 ≤ (Real.exp ε - Real.exp (-ε)) / 2 := by
    have : Real.exp (-ε) ≤ Real.exp ε := Real.exp_le_exp.mpr (by linarith)
    linarith
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hk0 | hkpos
  · rw [hk0, Nat.cast_zero, Real.sqrt_zero, zero_mul]
    positivity
  have hlb := fingerprintingCodePMF_sum_score_ge hn M proj hproj hγ
  have hub :
      ∑ i : Fin n, ∑ V : κ → BitString (n + 2), (fingerprintingCodePMF n κ V).toReal *
          (∑' r, (M (fingerprintingDataset V) r).toReal * fingerprintingScore V i (proj r)) ≤
        (n : ℝ) * (((Real.exp ε - Real.exp (-ε)) / 2) * Real.sqrt (Fintype.card κ : ℝ) +
          (1 + Real.exp (-ε)) * δ.toReal * (Fintype.card κ : ℝ)) := by
    calc _ ≤ ∑ _i : Fin n, (((Real.exp ε - Real.exp (-ε)) / 2) *
            Real.sqrt (Fintype.card κ : ℝ) +
            (1 + Real.exp (-ε)) * δ.toReal * (Fintype.card κ : ℝ)) :=
          Finset.sum_le_sum fun i _ => fingerprinting_per_user_dp_upper hM hε hδ proj hproj i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card κ : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hkpos)
  have hsq_k : Real.sqrt (Fintype.card κ : ℝ) * Real.sqrt (Fintype.card κ : ℝ) =
      (Fintype.card κ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hfactor : Real.sqrt (Fintype.card κ : ℝ) *
      (Real.sqrt (Fintype.card κ : ℝ) *
        (1 / 6 - γ / 2 - (1 + Real.exp (-ε)) * (n : ℝ) * δ.toReal)) ≤
      Real.sqrt (Fintype.card κ : ℝ) * ((n : ℝ) * ((Real.exp ε - Real.exp (-ε)) / 2)) := by
    have hraw : (Fintype.card κ : ℝ) * (1 / 6 - γ / 2) ≤
        (n : ℝ) * (((Real.exp ε - Real.exp (-ε)) / 2) * Real.sqrt (Fintype.card κ : ℝ) +
          (1 + Real.exp (-ε)) * δ.toReal * (Fintype.card κ : ℝ)) := hlb.trans hub
    rw [← mul_assoc, hsq_k]
    linarith
  exact le_of_mul_le_mul_left hfactor hsqrt_pos

/-- **Master expected-error fingerprinting bound on an arbitrary nonempty finite row type `ι`**
[BunUllmanVadhan2018] [SteinkeUllman2017]: if an `(ε, δ)`-differentially private mechanism `M`
(with `0 ≤ ε`, `δ ≠ ⊤`) and bounded estimator `|proj r j| ≤ 1` achieves expected normalized error
at most `γ` on every one-way marginal of every dataset on `ι`, then
`√|κ| · (1 / 6 - γ / 2 - (1 + exp (-ε)) · |ι| · δ) ≤ |ι| · (exp ε - exp (-ε)) / 2`. -/
theorem sqrt_card_mul_le_of_expected_error {ι κ R : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] {M : (ι → κ → Bool) → PMF R} {ε : ℝ} {δ : ℝ≥0∞}
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hε : 0 ≤ ε) (hδ : δ ≠ ⊤)
    (proj : R → κ → ℝ) (hproj : ∀ r j, |proj r j| ≤ 1)
    {γ : ℝ} (hγ : ∀ x j,
      ∑' r, (M x r).toReal * |proj r j - oneWayMarginals x j / (Fintype.card ι : ℝ)| ≤ γ) :
    Real.sqrt (Fintype.card κ : ℝ) *
        (1 / 6 - γ / 2 - (1 + Real.exp (-ε)) * (Fintype.card ι : ℝ) * δ.toReal) ≤
      (Fintype.card ι : ℝ) * ((Real.exp ε - Real.exp (-ε)) / 2) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let lift : (Fin (Fintype.card ι) → κ → Bool) → (ι → κ → Bool) := fun x i => x (e i)
  have hlift_adj : ∀ ⦃x y : Fin (Fintype.card ι) → κ → Bool⦄,
      HammingAdjacent x y → HammingAdjacent (lift x) (lift y) := by
    intro x y hxy i₁ hi₁ i₂ hi₂
    exact e.injective (hxy hi₁ hi₂)
  have hlift_marg : ∀ (x : Fin (Fintype.card ι) → κ → Bool) (j : κ),
      oneWayMarginals (lift x) j = oneWayMarginals x j := fun x j => by
    rw [oneWayMarginals_apply, oneWayMarginals_apply]
    exact_mod_cast Finset.card_equiv e fun _ => by simp [lift]
  have hM' : DifferentiallyPrivate HammingAdjacent (M ∘ lift) ε δ := hM.comp lift hlift_adj
  refine hM'.sqrt_card_mul_le_of_expected_error_fin Fintype.card_pos hε hδ proj hproj fun x j => ?_
  simpa only [Function.comp_apply, hlift_marg] using hγ (lift x) j

end Master

/-! ### High-probability constant-error `Ω(√|κ| / ε)` lower bounds -/

section ConstantError

variable {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
  {M : (ι → κ → Bool) → PMF (κ → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}

/-- **General `(α, β, ε, δ)` high-probability fingerprinting bound for one-way marginals**
[BunUllmanVadhan2018] [SteinkeUllman2017]: if an `(ε, δ)`-differentially private mechanism answers
each one-way marginal within additive error `α · |ι|` with probability at least `1 - β`, then
`√|κ| · (1 / 6 - (α + β) / 2 - (1 + exp (-ε)) · |ι| · δ) ≤ |ι| · (exp ε - exp (-ε)) / 2`. -/
theorem sqrt_card_mul_le_of_oneWayMarginals_prob
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hε : 0 ≤ ε) (hδ : δ ≠ ⊤)
    {α β : ℝ} (hα : 0 ≤ α)
    (hp : ∀ x j, ENNReal.ofReal (1 - β) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ α * (Fintype.card ι : ℝ)}) :
    Real.sqrt (Fintype.card κ : ℝ) *
        (1 / 6 - (α + β) / 2 - (1 + Real.exp (-ε)) * (Fintype.card ι : ℝ) * δ.toReal) ≤
      (Fintype.card ι : ℝ) * ((Real.exp ε - Real.exp (-ε)) / 2) :=
  hM.sqrt_card_mul_le_of_expected_error hε hδ
    (fun a j => clipUnit (a j / (Fintype.card ι : ℝ)))
    (fun _ _ => abs_clipUnit_le_one _)
    (fun x j => tsum_clipUnit_error_le_of_toOuterMeasure (M x) x j hα (hp x j))

/-- **Constant-error `(ε, δ)`-DP one-way marginals lower bound (`n = Ω(√|κ| / ε)`)**
[BunUllmanVadhan2018] [SteinkeUllman2017]: for `0 ≤ ε ≤ 1`, `0 ≤ α`, `α + β ≤ 1 / 6`, and
`|ι| · δ ≤ 1 / 48`, any `(ε, δ)`-differentially private mechanism answering every one-way marginal
within additive error `α · |ι|` with probability at least `1 - β` satisfies
`√|κ| ≤ 36 · |ι| · ε`. -/
theorem sqrt_card_le_of_oneWayMarginals
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : δ ≠ ⊤)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α + β ≤ 1 / 6)
    (hδ_small : (Fintype.card ι : ℝ) * δ.toReal ≤ 1 / 48)
    (hp : ∀ x j, ENNReal.ofReal (1 - β) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ α * (Fintype.card ι : ℝ)}) :
    Real.sqrt (Fintype.card κ : ℝ) ≤ 36 * (Fintype.card ι : ℝ) * ε := by
  have hmain := hM.sqrt_card_mul_le_of_oneWayMarginals_prob hε0 hδ hα hp
  have hexp_neg : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcoeff : 1 / 24 ≤
      1 / 6 - (α + β) / 2 - (1 + Real.exp (-ε)) * (Fintype.card ι : ℝ) * δ.toReal := by
    have hδ_nn : 0 ≤ (Fintype.card ι : ℝ) * δ.toReal := by positivity
    nlinarith
  have hsinh : (Real.exp ε - Real.exp (-ε)) / 2 ≤ 3 / 2 * ε :=
    exp_sub_exp_neg_div_two_le hε0 hε1
  have hsqrt_nn : 0 ≤ Real.sqrt (Fintype.card κ : ℝ) := Real.sqrt_nonneg _
  have hn_nn : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  nlinarith

end ConstantError

/-! ### Deterministic padding and small-error `Ω(√|κ| / (α ε))` lower bounds -/

section SmallError

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {M : (ι → κ → Bool) → PMF (κ → ℝ)} {ε : ℝ} {δ : ℝ≥0∞}

/-- **Padded unnormalized-error fingerprinting bound** [BunUllmanVadhan2018] [SteinkeUllman2017]:
for any active block size `1 ≤ m ≤ |ι|`, padding `m`-row datasets with `|ι| - m` all-`false` rows
leaves `oneWayMarginals` unchanged and preserves `HammingAdjacent`, yielding
`√|κ| · (1 / 6 - (E / m + β) / 2 - (1 + exp (-ε)) · m · δ) ≤ m · (exp ε - exp (-ε)) / 2`. -/
theorem sqrt_card_mul_le_of_oneWayMarginals_unnormalized
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ) (hε : 0 ≤ ε) (hδ : δ ≠ ⊤)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card ι)
    {E β : ℝ} (hE : 0 ≤ E)
    (hp : ∀ x j, ENNReal.ofReal (1 - β) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ E}) :
    Real.sqrt (Fintype.card κ : ℝ) *
        (1 / 6 - (E / (m : ℝ) + β) / 2 - (1 + Real.exp (-ε)) * (m : ℝ) * δ.toReal) ≤
      (m : ℝ) * ((Real.exp ε - Real.exp (-ε)) / 2) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
  have hM' : DifferentiallyPrivate HammingAdjacent (M ∘ padDataset e m) ε δ :=
    hM.comp (padDataset e m) (fun _ _ h => hammingAdjacent_padDataset e m h)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hres := hM'.sqrt_card_mul_le_of_oneWayMarginals_prob hε hδ
    (α := E / (m : ℝ)) (div_nonneg hE hm_pos.le) fun y j => by
      simpa only [Function.comp_apply, oneWayMarginals_padDataset e hmn, Fintype.card_fin,
        div_mul_cancel₀ E hm_pos.ne'] using hp (padDataset e m y) j
  simpa only [Fintype.card_fin] using hres

/-- **Unnormalized error lower bound for `(ε, δ)`-DP one-way marginals** [BunUllmanVadhan2018]
[SteinkeUllman2017]: for `1 ≤ |ι|`, `0 ≤ ε ≤ 1`, `0 ≤ E ≤ |ι| / 12`, `β ≤ 1 / 12`, and
`|ι| · δ ≤ 1 / 48`, any `(ε, δ)`-differentially private mechanism answering every one-way marginal
within additive error `E` with probability at least `1 - β` satisfies
`√|κ| ≤ 36 · (12 E + 1) · ε`. -/
theorem sqrt_card_le_of_oneWayMarginals_unnormalized [Nonempty ι]
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : δ ≠ ⊤)
    {E β : ℝ} (hE0 : 0 ≤ E) (hEn : 12 * E ≤ (Fintype.card ι : ℝ)) (hβ : β ≤ 1 / 12)
    (hδ_small : (Fintype.card ι : ℝ) * δ.toReal ≤ 1 / 48)
    (hp : ∀ x j, ENNReal.ofReal (1 - β) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ E}) :
    Real.sqrt (Fintype.card κ : ℝ) ≤ 36 * (12 * E + 1) * ε := by
  set m : ℕ := max 1 ⌈12 * E⌉₊
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmn : m ≤ Fintype.card ι := max_le Fintype.card_pos (Nat.ceil_le.mpr hEn)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have h12E_le_m : 12 * E ≤ (m : ℝ) :=
    (Nat.le_ceil (12 * E)).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hm_le : (m : ℝ) ≤ 12 * E + 1 := by
    rcases le_total 1 ⌈12 * E⌉₊ with h | h
    · rw [show m = ⌈12 * E⌉₊ from max_eq_right h]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    · rw [show m = 1 from max_eq_left h, Nat.cast_one]
      linarith
  have hmain := hM.sqrt_card_mul_le_of_oneWayMarginals_unnormalized hε0 hδ hm1 hmn hE0 hp
  have hEm : E / (m : ℝ) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 12)]
    linarith
  have hmδ : (m : ℝ) * δ.toReal ≤ 1 / 48 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) ENNReal.toReal_nonneg).trans hδ_small
  have hexp_neg : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hcoeff : 1 / 24 ≤
      1 / 6 - (E / (m : ℝ) + β) / 2 - (1 + Real.exp (-ε)) * (m : ℝ) * δ.toReal := by
    have hmδ_nn : 0 ≤ (m : ℝ) * δ.toReal := by positivity
    nlinarith
  have hsinh : (Real.exp ε - Real.exp (-ε)) / 2 ≤ 3 / 2 * ε :=
    exp_sub_exp_neg_div_two_le hε0 hε1
  have hsqrt_nn : 0 ≤ Real.sqrt (Fintype.card κ : ℝ) := Real.sqrt_nonneg _
  have hle_m : Real.sqrt (Fintype.card κ : ℝ) ≤ 36 * (m : ℝ) * ε := by nlinarith
  nlinarith

/-- **Small-error `(ε, δ)`-DP one-way marginals sample-complexity lower bound
(`n = Ω(√|κ| / (α ε))`)** [BunUllmanVadhan2018] [SteinkeUllman2017]: for `1 ≤ |ι|`, `0 ≤ ε ≤ 1`,
`0 ≤ α ≤ 1 / 12`, `β ≤ 1 / 12`, and `|ι| · δ ≤ 1 / 48`, any `(ε, δ)`-differentially private
mechanism answering every one-way marginal within additive error `α · |ι|` with probability at
least `1 - β` satisfies `√|κ| ≤ 504 · α · |ι| · ε`. -/
theorem sqrt_card_le_of_oneWayMarginals_small_error [Nonempty ι]
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : δ ≠ ⊤)
    {α β : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 12) (hβ : β ≤ 1 / 12)
    (hδ_small : (Fintype.card ι : ℝ) * δ.toReal ≤ 1 / 48)
    (hp : ∀ x j, ENNReal.ofReal (1 - β) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ α * (Fintype.card ι : ℝ)}) :
    Real.sqrt (Fintype.card κ : ℝ) ≤ 504 * α * (Fintype.card ι : ℝ) * ε := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨j₀⟩⟩
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, Real.sqrt_zero]
    positivity
  · have hlow := one_half_le_of_oneWayMarginals_dp hM hε0 hε1 hδ hβ hδ_small hp j₀
    have hEn : 12 * (α * (Fintype.card ι : ℝ)) ≤ (Fintype.card ι : ℝ) := by
      have hn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h := hM.sqrt_card_le_of_oneWayMarginals_unnormalized hε0 hε1 hδ
      (mul_nonneg hα0 (Nat.cast_nonneg _)) hEn hβ hδ_small hp
    nlinarith

/-- **Existential inaccuracy witness for `(ε, δ)`-DP one-way marginals** [BunUllmanVadhan2018]
[SteinkeUllman2017]: whenever `36 · (12 α |ι| + 1) · ε < √|κ|` (with `0 ≤ ε ≤ 1`,
`0 ≤ α ≤ 1 / 12`, `|ι| · δ ≤ 1 / 48`), every `(ε, δ)`-differentially private mechanism incurs
`ℓ∞` error exceeding `α · |ι|` with probability strictly greater than `1 / 12` on some dataset. -/
theorem exists_error_gt_of_oneWayMarginals [Nonempty ι]
    (hM : DifferentiallyPrivate HammingAdjacent M ε δ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ : δ ≠ ⊤)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 12)
    (hδ_small : (Fintype.card ι : ℝ) * δ.toReal ≤ 1 / 48)
    (hk : 36 * (12 * α * (Fintype.card ι : ℝ) + 1) * ε < Real.sqrt (Fintype.card κ : ℝ)) :
    ∃ x : ι → κ → Bool, ENNReal.ofReal (1 / 12) <
      (M x).toOuterMeasure {a | ∃ j, α * (Fintype.card ι : ℝ) < |a j - oneWayMarginals x j|} := by
  by_contra! hcon
  have hacc : ∀ x j, ENNReal.ofReal (1 - 1 / 12) ≤
      (M x).toOuterMeasure {a | |a j - oneWayMarginals x j| ≤ α * (Fintype.card ι : ℝ)} := by
    intro x j
    set S : Set (κ → ℝ) := {a | ∃ j', α * (Fintype.card ι : ℝ) < |a j' - oneWayMarginals x j'|}
    have hS : ((M x).toOuterMeasure S).toReal ≤ 1 / 12 := by
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 12)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcon x)
    have hcompl : ENNReal.ofReal (1 - 1 / 12) ≤ (M x).toOuterMeasure Sᶜ := by
      rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top (M x) Sᶜ)]
      exact ENNReal.ofReal_le_ofReal
        (by linarith [Probability.PMF.toOuterMeasure_toReal_add_compl (M x) S])
    refine hcompl.trans ((M x).toOuterMeasure.mono fun a ha => ?_)
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_lt] at ha
    exact ha j
  have hEn : 12 * (α * (Fintype.card ι : ℝ)) ≤ (Fintype.card ι : ℝ) := by
    have hn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hle := hM.sqrt_card_le_of_oneWayMarginals_unnormalized hε0 hε1 hδ
    (mul_nonneg hα0 (Nat.cast_nonneg _)) hEn le_rfl hδ_small hacc
  linarith

end SmallError

end DifferentiallyPrivate

end Cslib.Privacy
