/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# Random-Threshold Score Distinguishing and Second-Moment Random-Function PRG Security

This module provides two general probabilistic engines powering the non-adaptive black-box PRF
impossibility proof of Alon, Dinur, and Venkitasubramaniam [AlonDinurVenkitasubramaniam2026]:

1. **Random-threshold score-comparison contraction (Lemma 4 engine, pp. 23–24):**
   For an acceptance threshold `θ` sampled uniformly from `[a, b]` (`a < b`), the acceptance
   probability `thresholdAcceptProb a b x = max 0 (min 1 ((x - a) / (b - a)))` equals the exact
   normalized interval integral `(b - a)⁻¹ * ∫ θ in a..b, if θ ≤ x then 1 else 0`
   (`intervalIntegral_thresholdAcceptProb`). It is `(b - a)⁻¹`-Lipschitz
   (`abs_thresholdAcceptProb_sub_le`), contracts finite-supremum score differences
   (`abs_thresholdAcceptProb_sup'_sub_le`), and transfers high-probability pointwise score
   agreement into an expected acceptance-probability gap `≤ η + δ / (b - a)`
   (`expected_abs_thresholdAcceptProb_sub_le`), specializing on `[4/5, 1]` to `η + 5 * δ`.

2. **Adaptive oracle query trees and second-moment random-function PRG security (Lemma 1
   analysis and second-moment replacement, pp. 11–12):**
   In [AlonDinurVenkitasubramaniam2026], the proof of Lemma 1 asserts the intermediate bound
   `E_G[|Pr_s[C^G(G(s)) = 1] - Pr_y[C^G(y) = 1]|] ≤ 2^{-3n/4}` by pulling the absolute value
   outside `E_G`. That intermediate inequality is false even for a `0`-query distinguisher
   `C(y) = y_0` on both `Bool`-valued functions (`zeroQueryDistinguisher`) and length-expanding
   functions `G : Fin (2 ^ n) → (Fin (n + r) → Bool)` (`zeroQueryFirstBitDistinguisher`), which
   has second moment `1 / (4 * N)`, fourth moment `(3 * N - 2) / (16 * N^3)`, and therefore
   `E_G[|D(G)|] ≥ 1 / (2 * √(3 * N)) > 2^{-3n/4}` for every `N = 2^n` with `n ≥ 8`
   (`zeroQuery_avgFun_abs_prgAdv_ge`, `zeroQuery_refutes_three_quarters`,
   `zeroQueryFirstBit_refutes_three_quarters`).

   Over arbitrary finite `S, Y`, elementary 1-point and 2-point oracle resampling involutions on
   adaptive query trees `OracleTree S Y Bool` yield:
   * Signed expected advantage: `|E_G[prgAdv T G]| ≤ q / |S|` (`abs_avgFun_prgAdv_le`).
   * Second-moment security: `E_G[(prgAdv T G)^2] ≤ (8 * q + 1) / |S|` (`avgFun_prgAdv_sq_le`),
     lifting by Jensen/Cauchy–Schwarz to finite randomized mixtures `mixPrgAdv w T`
     (`avgFun_mix_prgAdv_sq_le`).
   * High-probability security: `Pr_G[|prgAdv T G| ≥ ε] ≤ (8 * q + 1) / (ε^2 * |S|)`
     (`prob_abs_prgAdv_ge_le`, and `prob_abs_mix_prgAdv_ge_le` for randomized distinguishers), with
     `|S| = 2^n`, `q ≤ 2^(n/4)` specializations (`prob_abs_prgAdv_ge_le_two_pow`,
     `prob_abs_mix_prgAdv_ge_le_two_pow`).

   **Tail-exponent precision:** At Lemma 1's literal `ε = 2^(-n/4)` and `q = 2^(n/4)`,
   second-moment Markov yields bad-oracle probability `≤ 9 * 2^(-n/4)` (rather than literal
   Lemma 1's `2^(-n/2)`), whereas at Theorem 5 Step 4's inverse-polynomial threshold
   `ε = 1 / (3 * n^γ)` (Eq. (2), p. 20) it yields `≤ 81 * n^(2 * γ) * 2^(-3n/4) → 0`, beating both
   `2^(-n/2)` and `< 1/4` for all sufficiently large `n` and cleanly discharging Step 4 of
   Theorem 5 for randomized reductions.

## Main definitions

* `Cslib.Probability.RandomThresholdDistinguisher.thresholdAcceptProb`: probability that a uniform
  threshold `θ ∈ [a, b]` falls at or below `x`.
* `Cslib.Probability.RandomThresholdDistinguisher.OracleTree`: adaptive oracle decision trees over
  oracle domain `S` and codomain `Y`, with `eval`, `queries`, and `depth`.
* `Cslib.Probability.RandomThresholdDistinguisher.avgFun`,
  `Cslib.Probability.RandomThresholdDistinguisher.probFun`,
  `Cslib.Probability.RandomThresholdDistinguisher.realAcceptProb`,
  `Cslib.Probability.RandomThresholdDistinguisher.idealAcceptProb`,
  `Cslib.Probability.RandomThresholdDistinguisher.prgAdv`,
  `Cslib.Probability.RandomThresholdDistinguisher.mixPrgAdv`: uniform expectation, uniform event
  probability, and deterministic/randomized PRG distinguishing advantage of query-tree families.
* `Cslib.Probability.RandomThresholdDistinguisher.zeroQueryDistinguisher`,
  `Cslib.Probability.RandomThresholdDistinguisher.zeroQueryFirstBitDistinguisher`: the `0`-query
  single-bit and first-bit distinguishers on `Bool` and `Fin m → Bool`.

## Main results

* `Cslib.Probability.RandomThresholdDistinguisher.intervalIntegral_thresholdAcceptProb`: exact
  equivalence between `thresholdAcceptProb a b x` and the uniform interval integral over `[a, b]`.
* `Cslib.Probability.RandomThresholdDistinguisher.abs_thresholdAcceptProb_sub_le`,
  `Cslib.Probability.RandomThresholdDistinguisher.abs_thresholdAcceptProb_sup'_sub_le`,
  `Cslib.Probability.RandomThresholdDistinguisher.expected_abs_thresholdAcceptProb_sub_le`,
  `expected_abs_thresholdAcceptProb_four_fifths_sub_le`:
  Lipschitz contraction and tail-to-expectation transfer for random-threshold score distinguishers.
* `Cslib.Probability.RandomThresholdDistinguisher.OracleTree.eval_eq_of_eqOn_queries`,
  `Cslib.Probability.RandomThresholdDistinguisher.OracleTree.queries_eq_of_eqOn_queries`,
  `Cslib.Probability.RandomThresholdDistinguisher.OracleTree.card_queries_le_depth`:
  oracle-agreement and query-count properties of adaptive decision trees.
* `Cslib.Probability.RandomThresholdDistinguisher.abs_avgFun_prgAdv_le`,
  `Cslib.Probability.RandomThresholdDistinguisher.avgFun_prgAdv_sq_le`,
  `Cslib.Probability.RandomThresholdDistinguisher.prob_abs_prgAdv_ge_le`,
  `Cslib.Probability.RandomThresholdDistinguisher.prob_abs_prgAdv_ge_le_two_pow`,
  `Cslib.Probability.RandomThresholdDistinguisher.avgFun_mix_prgAdv_sq_le`,
  `Cslib.Probability.RandomThresholdDistinguisher.prob_abs_mix_prgAdv_ge_le`,
  `Cslib.Probability.RandomThresholdDistinguisher.prob_abs_mix_prgAdv_ge_le_two_pow`:
  signed expectation, second-moment, and high-probability PRG security of random functions against
  deterministic and finite-mixture randomized adaptive `q`-query distinguishers.
* `Cslib.Probability.RandomThresholdDistinguisher.zeroQuery_avgFun_prgAdv_sq`,
  `Cslib.Probability.RandomThresholdDistinguisher.zeroQuery_avgFun_prgAdv_pow_four`,
  `Cslib.Probability.RandomThresholdDistinguisher.zeroQuery_avgFun_abs_prgAdv_ge`,
  `Cslib.Probability.RandomThresholdDistinguisher.zeroQuery_refutes_three_quarters`,
  `Cslib.Probability.RandomThresholdDistinguisher.avgFun_abs_prgAdv_prod_fst`,
  `Cslib.Probability.RandomThresholdDistinguisher.zeroQueryFirstBit_avgFun_abs_eq`,
  `Cslib.Probability.RandomThresholdDistinguisher.zeroQueryFirstBit_refutes_three_quarters`:
  exact second and fourth moments, product/bit-vector marginalization, and Cauchy–Schwarz lower
  bounds refuting the preprint's intermediate `2^{-3n/4}` expected-absolute-advantage claim for
  all `n ≥ 8` on both `Bool`-valued and length-expanding `Fin (n + r) → Bool` oracles.

## References

* [B. Alon, I. Dinur, M. Venkitasubramaniam, *Lower Bounds on Black-Box Constructions of
  Pseudorandom Functions*, Section 3.2 Lemma 1 (pp. 11–12) and Section 4 Lemma 4
  (pp. 23–24)][AlonDinurVenkitasubramaniam2026]
-/

@[expose] public section

namespace Cslib.Probability.RandomThresholdDistinguisher

open Finset

/-! ### Part A: Random-Threshold Score Comparison and Tail-to-Expectation Transfer -/

section RandomThreshold

/-- Probability that a threshold `θ` drawn uniformly from `[a, b]` satisfies `θ ≤ x`:
clamps `(x - a) / (b - a)` to `[0, 1]`. -/
noncomputable def thresholdAcceptProb (a b x : ℝ) : ℝ :=
  max 0 (min 1 ((x - a) / (b - a)))

/-- `thresholdAcceptProb a b x` is always nonnegative. -/
theorem thresholdAcceptProb_nonneg (a b x : ℝ) : 0 ≤ thresholdAcceptProb a b x :=
  le_max_left _ _

scoped grind_pattern thresholdAcceptProb_nonneg => thresholdAcceptProb a b x

/-- `thresholdAcceptProb a b x` is always at most `1`. -/
theorem thresholdAcceptProb_le_one (a b x : ℝ) : thresholdAcceptProb a b x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

scoped grind_pattern thresholdAcceptProb_le_one => thresholdAcceptProb a b x

/-- When `x ≤ a` and `a < b`, the acceptance probability is `0`. -/
theorem thresholdAcceptProb_eq_zero_of_le {a b x : ℝ} (hab : a < b) (hxa : x ≤ a) :
    thresholdAcceptProb a b x = 0 := by
  have hdiv : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp only [thresholdAcceptProb, max_eq_left_iff]
  exact (min_le_right _ _).trans hdiv

/-- When `b ≤ x` and `a < b`, the acceptance probability is `1`. -/
theorem thresholdAcceptProb_eq_one_of_le {a b x : ℝ} (hab : a < b) (hbx : b ≤ x) :
    thresholdAcceptProb a b x = 1 := by
  have hdiv : 1 ≤ (x - a) / (b - a) := by
    rw [one_le_div (by linarith)]
    linarith
  simp only [thresholdAcceptProb, min_eq_left hdiv, max_eq_right zero_le_one]

/-- On `[a, b]` with `a < b`, `thresholdAcceptProb a b x = (x - a) / (b - a)`. -/
theorem thresholdAcceptProb_eq_div_of_mem_Icc {a b x : ℝ} (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    thresholdAcceptProb a b x = (x - a) / (b - a) := by
  have h0 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have h1 : (x - a) / (b - a) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  simp only [thresholdAcceptProb, min_eq_right h1, max_eq_right h0]

/-- At the left endpoint `a < b`, `thresholdAcceptProb a b a = 0`. -/
@[simp, scoped grind =]
theorem thresholdAcceptProb_left {a b : ℝ} (hab : a < b) : thresholdAcceptProb a b a = 0 :=
  thresholdAcceptProb_eq_zero_of_le hab le_rfl

/-- At the right endpoint `a < b`, `thresholdAcceptProb a b b = 1`. -/
@[simp, scoped grind =]
theorem thresholdAcceptProb_right {a b : ℝ} (hab : a < b) : thresholdAcceptProb a b b = 1 :=
  thresholdAcceptProb_eq_one_of_le hab le_rfl

/-- For `a < b`, `thresholdAcceptProb a b` is monotone in its threshold argument `x`. -/
theorem thresholdAcceptProb_mono {a b x y : ℝ} (hab : a < b) (hxy : x ≤ y) :
    thresholdAcceptProb a b x ≤ thresholdAcceptProb a b y := by
  unfold thresholdAcceptProb
  have hdiv : (x - a) / (b - a) ≤ (y - a) / (b - a) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact max_le_max_left 0 (min_le_min_left 1 hdiv)

/-- Exact continuous uniform `[a, b]` integral representation of `thresholdAcceptProb`:
`(b - a)⁻¹ * ∫ θ in a..b, (if θ ≤ x then 1 else 0) = thresholdAcceptProb a b x`. -/
theorem intervalIntegral_thresholdAcceptProb {a b : ℝ} (hab : a < b) (x : ℝ) :
    (b - a)⁻¹ * ∫ θ in a..b, (if θ ≤ x then (1 : ℝ) else 0) = thresholdAcceptProb a b x := by
  have hba_ne : b - a ≠ 0 := by linarith
  by_cases hxa : x ≤ a
  · rw [thresholdAcceptProb_eq_zero_of_le hab hxa]
    have hcongr : ∫ θ in a..b, (if θ ≤ x then (1 : ℝ) else 0) = ∫ _ in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
      rw [Set.uIoc_of_le hab.le] at hθ
      exact ite_eq_right_iff.2 fun h => absurd (le_trans h hxa) (not_le.2 hθ.1)
    rw [hcongr, intervalIntegral.integral_zero, mul_zero]
  · by_cases hbx : b ≤ x
    · rw [thresholdAcceptProb_eq_one_of_le hab hbx]
      have hcongr : ∫ θ in a..b, (if θ ≤ x then (1 : ℝ) else 0) = ∫ _ in a..b, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ => ?_)
        rw [Set.uIoc_of_le hab.le] at hθ
        exact ite_eq_left_iff.2 fun h => absurd (le_trans hθ.2 hbx) h
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hba_ne]
    · push Not at hxa hbx
      rw [thresholdAcceptProb_eq_div_of_mem_Icc hab hxa.le hbx.le]
      have heq1 : Set.EqOn (fun _ : ℝ => (1 : ℝ)) (fun θ => if θ ≤ x then (1 : ℝ) else 0)
          (Set.uIoc a x) := fun θ hθ => by
        rw [Set.uIoc_of_le hxa.le] at hθ
        exact (ite_eq_left_iff.2 fun h => absurd hθ.2 h).symm
      have heq2 : Set.EqOn (fun _ : ℝ => (0 : ℝ)) (fun θ => if θ ≤ x then (1 : ℝ) else 0)
          (Set.uIoc x b) := fun θ hθ => by
        rw [Set.uIoc_of_le hbx.le] at hθ
        exact (ite_eq_right_iff.2 fun h => absurd h (not_le.2 hθ.1)).symm
      have hint1 : IntervalIntegrable (fun θ : ℝ => if θ ≤ x then (1 : ℝ) else 0)
          MeasureTheory.volume a x :=
        IntervalIntegrable.congr heq1 intervalIntegrable_const
      have hint2 : IntervalIntegrable (fun θ : ℝ => if θ ≤ x then (1 : ℝ) else 0)
          MeasureTheory.volume x b :=
        IntervalIntegrable.congr heq2 intervalIntegrable_const
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      have hI1 : ∫ θ in a..x, (if θ ≤ x then (1 : ℝ) else 0) = x - a := by
        rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ =>
          (heq1 hθ).symm), intervalIntegral.integral_const, smul_eq_mul, mul_one]
      have hI2 : ∫ θ in x..b, (if θ ≤ x then (1 : ℝ) else 0) = 0 := by
        rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun θ hθ =>
          (heq2 hθ).symm), intervalIntegral.integral_zero]
      rw [← hsplit, hI1, hI2, add_zero, div_eq_inv_mul]

/-- **Lipschitz contraction of random-threshold acceptance probability:** for `a < b`,
`|thresholdAcceptProb a b x - thresholdAcceptProb a b y| ≤ |x - y| / (b - a)`. -/
theorem abs_thresholdAcceptProb_sub_le {a b : ℝ} (hab : a < b) (x y : ℝ) :
    |thresholdAcceptProb a b x - thresholdAcceptProb a b y| ≤ |x - y| / (b - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v => by
    rw [max_comm 0 u, max_comm 0 v]
    exact abs_max_sub_max_le_abs u v 0
  have hmin : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := fun u v => by
    have h1 : min 1 u = -max (-u) (-1) := by rw [← min_neg_neg, neg_neg, neg_neg, min_comm]
    have h2 : min 1 v = -max (-v) (-1) := by rw [← min_neg_neg, neg_neg, neg_neg, min_comm]
    rw [h1, h2, neg_sub_neg, abs_sub_comm]
    simpa only [neg_sub_neg, abs_sub_comm] using abs_max_sub_max_le_abs (-u) (-v) (-1)
  calc |thresholdAcceptProb a b x - thresholdAcceptProb a b y|
      ≤ |min 1 ((x - a) / (b - a)) - min 1 ((y - a) / (b - a))| := hmax _ _
    _ ≤ |(x - a) / (b - a) - (y - a) / (b - a)| := hmin _ _
    _ = |(x - y) / (b - a)| := by congr 1; ring
    _ = |x - y| / (b - a) := by rw [abs_div, abs_of_pos hba]

/-- Supremum of a real-valued score function is `1`-Lipschitz in the uniform norm on a nonempty
finite set `K`. -/
theorem abs_sup'_sub_sup'_le {κ : Type*} {K : Finset κ} (hK : K.Nonempty) (s₁ s₂ : κ → ℝ) :
    |K.sup' hK s₁ - K.sup' hK s₂| ≤ K.sup' hK (fun k => |s₁ k - s₂ k|) := by
  have hdir : ∀ f g : κ → ℝ,
      K.sup' hK f - K.sup' hK g ≤ K.sup' hK (fun k => |f k - g k|) := by
    intro f g
    rw [sub_le_iff_le_add]
    refine sup'_le hK _ fun k hk => ?_
    have h1 : g k ≤ K.sup' hK g := le_sup' g hk
    have h2 : |f k - g k| ≤ K.sup' hK (fun j => |f j - g j|) :=
      le_sup' (fun j => |f j - g j|) hk
    linarith [le_abs_self (f k - g k)]
  rw [abs_sub_le_iff]
  refine ⟨hdir s₁ s₂, ?_⟩
  have hsym := hdir s₂ s₁
  have hcongr : K.sup' hK (fun k => |s₂ k - s₁ k|) = K.sup' hK (fun k => |s₁ k - s₂ k|) :=
    sup'_congr hK rfl fun k _ => abs_sub_comm (s₂ k) (s₁ k)
  linarith

/-- **Finite-supremum score comparison:** the random-threshold acceptance probability difference
between maximal scores over a nonempty finite key set `K` is bounded by the maximal per-key score
gap divided by `b - a`. -/
theorem abs_thresholdAcceptProb_sup'_sub_le {κ : Type*} {K : Finset κ} (hK : K.Nonempty)
    {a b : ℝ} (hab : a < b) (s₁ s₂ : κ → ℝ) :
    |thresholdAcceptProb a b (K.sup' hK s₁) - thresholdAcceptProb a b (K.sup' hK s₂)| ≤
      K.sup' hK (fun k => |s₁ k - s₂ k|) / (b - a) :=
  (abs_thresholdAcceptProb_sub_le hab _ _).trans
    (div_le_div_of_nonneg_right (abs_sup'_sub_sup'_le hK s₁ s₂) (sub_nonneg.2 hab.le))

/-- **Tail-to-expectation transfer (Lemma 4 engine, `arXiv:2608.14501v1`, pp. 23–24).**
Over any finite probability space `(Ω, w)` (`w ≥ 0`, `∑ w = 1`), if the bad event
`∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|` has total weight at most `η`, then the expected difference in
random-threshold acceptance probabilities is at most `η + δ / (b - a)`. -/
theorem expected_abs_thresholdAcceptProb_sub_le {Ω κ : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    {K : Finset κ} (hK : K.Nonempty) (s₁ s₂ : Ω → κ → ℝ)
    {a b δ η : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    (hbad : (Finset.univ.filter (fun ω => ∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|)).sum w ≤ η) :
    ∑ ω, w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
        thresholdAcceptProb a b (K.sup' hK (s₂ ω))| ≤
      η + δ / (b - a) := by
  classical
  let P : Ω → Prop := fun ω => ∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P)
    (f := fun ω => w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
      thresholdAcceptProb a b (K.sup' hK (s₂ ω))|)).symm
  rw [hsplit]
  have hbad_part :
      ∑ ω ∈ Finset.univ.filter P,
          w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
            thresholdAcceptProb a b (K.sup' hK (s₂ ω))| ≤ η := by
    calc ∑ ω ∈ Finset.univ.filter P,
            w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
              thresholdAcceptProb a b (K.sup' hK (s₂ ω))|
        ≤ ∑ ω ∈ Finset.univ.filter P, w ω * 1 := by
          refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (hw_nonneg ω)
          rw [abs_sub_le_iff]
          constructor <;> linarith [thresholdAcceptProb_nonneg a b (K.sup' hK (s₁ ω)),
            thresholdAcceptProb_le_one a b (K.sup' hK (s₁ ω)),
            thresholdAcceptProb_nonneg a b (K.sup' hK (s₂ ω)),
            thresholdAcceptProb_le_one a b (K.sup' hK (s₂ ω))]
      _ = (Finset.univ.filter P).sum w := by simp only [mul_one]
      _ ≤ η := hbad
  have hgood_part :
      ∑ ω ∈ Finset.univ.filter (fun ω => ¬ P ω),
          w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
            thresholdAcceptProb a b (K.sup' hK (s₂ ω))| ≤ δ / (b - a) := by
    have hdiv_nonneg : 0 ≤ δ / (b - a) := div_nonneg hδ (sub_nonneg.2 hab.le)
    calc ∑ ω ∈ Finset.univ.filter (fun ω => ¬ P ω),
            w ω * |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
              thresholdAcceptProb a b (K.sup' hK (s₂ ω))|
        ≤ ∑ ω ∈ Finset.univ.filter (fun ω => ¬ P ω), w ω * (δ / (b - a)) := by
          refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hw_nonneg ω)
          have hnotP : ¬ P ω := (mem_filter.1 hω).2
          have hsup : K.sup' hK (fun k => |s₁ ω k - s₂ ω k|) ≤ δ := by
            refine sup'_le hK _ fun k hk => ?_
            exact le_of_not_ge fun hge => hnotP ⟨k, hk, hge⟩
          exact (abs_thresholdAcceptProb_sup'_sub_le hK hab (s₁ ω) (s₂ ω)).trans
            (div_le_div_of_nonneg_right hsup (sub_nonneg.2 hab.le))
      _ = (Finset.univ.filter (fun ω => ¬ P ω)).sum w * (δ / (b - a)) := by rw [← sum_mul]
      _ ≤ (∑ ω, w ω) * (δ / (b - a)) := by
          refine mul_le_mul_of_nonneg_right ?_ hdiv_nonneg
          exact sum_le_univ_sum_of_nonneg hw_nonneg
      _ = δ / (b - a) := by rw [hw_sum, one_mul]
  linarith

/-- Uniform-measure specialization of `expected_abs_thresholdAcceptProb_sub_le`. -/
theorem avg_abs_thresholdAcceptProb_sub_le {Ω κ : Type*} [Fintype Ω] [Nonempty Ω]
    {K : Finset κ} (hK : K.Nonempty) (s₁ s₂ : Ω → κ → ℝ)
    {a b δ η : ℝ} (hab : a < b) (hδ : 0 ≤ δ)
    (hbad : (Fintype.card Ω : ℝ)⁻¹ *
        ((Finset.univ.filter (fun ω => ∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|)).card : ℝ) ≤ η) :
    (Fintype.card Ω : ℝ)⁻¹ *
        ∑ ω, |thresholdAcceptProb a b (K.sup' hK (s₁ ω)) -
          thresholdAcceptProb a b (K.sup' hK (s₂ ω))| ≤
      η + δ / (b - a) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hw_sum : ∑ _ω : Ω, (Fintype.card Ω : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_ne]
  have hbad' : (Finset.univ.filter (fun ω => ∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|)).sum
      (fun _ => (Fintype.card Ω : ℝ)⁻¹) ≤ η := by
    rw [sum_const, nsmul_eq_mul, mul_comm]
    exact hbad
  have hres := expected_abs_thresholdAcceptProb_sub_le
    (w := fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹)
    (fun _ => inv_nonneg.2 hcard_pos.le) hw_sum hK s₁ s₂ hab hδ hbad'
  simpa only [← mul_sum] using hres

/-- Specialization of `expected_abs_thresholdAcceptProb_sub_le` to `[a, b] = [4/5, 1]`, yielding
`≤ η + 5 * δ` as in Lemma 4 of `arXiv:2608.14501v1` (pp. 23–24). -/
theorem expected_abs_thresholdAcceptProb_four_fifths_sub_le {Ω κ : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw_nonneg : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω, w ω = 1)
    {K : Finset κ} (hK : K.Nonempty) (s₁ s₂ : Ω → κ → ℝ)
    {δ η : ℝ} (hδ : 0 ≤ δ)
    (hbad : (Finset.univ.filter (fun ω => ∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|)).sum w ≤ η) :
    ∑ ω, w ω * |thresholdAcceptProb (4 / 5) 1 (K.sup' hK (s₁ ω)) -
        thresholdAcceptProb (4 / 5) 1 (K.sup' hK (s₂ ω))| ≤
      η + 5 * δ := by
  have h := expected_abs_thresholdAcceptProb_sub_le hw_nonneg hw_sum hK s₁ s₂
    (a := 4 / 5) (b := 1) (by norm_num) hδ hbad
  have h5 : δ / ((1 : ℝ) - 4 / 5) = 5 * δ := by ring
  linarith

/-- Uniform-measure specialization on `[4/5, 1]`, yielding `≤ η + 5 * δ`. -/
theorem avg_abs_thresholdAcceptProb_four_fifths_sub_le {Ω κ : Type*} [Fintype Ω] [Nonempty Ω]
    {K : Finset κ} (hK : K.Nonempty) (s₁ s₂ : Ω → κ → ℝ)
    {δ η : ℝ} (hδ : 0 ≤ δ)
    (hbad : (Fintype.card Ω : ℝ)⁻¹ *
        ((Finset.univ.filter (fun ω => ∃ k ∈ K, δ ≤ |s₁ ω k - s₂ ω k|)).card : ℝ) ≤ η) :
    (Fintype.card Ω : ℝ)⁻¹ *
        ∑ ω, |thresholdAcceptProb (4 / 5) 1 (K.sup' hK (s₁ ω)) -
          thresholdAcceptProb (4 / 5) 1 (K.sup' hK (s₂ ω))| ≤
      η + 5 * δ := by
  have h := avg_abs_thresholdAcceptProb_sub_le hK s₁ s₂ (a := 4 / 5) (b := 1) (by norm_num) hδ hbad
  have h5 : δ / ((1 : ℝ) - 4 / 5) = 5 * δ := by ring
  linarith

end RandomThreshold

/-! ### Part B: Adaptive Oracle Query Trees and Random-Function PRG Second-Moment Security -/

/-- An adaptive oracle decision tree making queries in `S`, receiving answers in `Y`, and
returning a value in `α`. -/
inductive OracleTree (S Y α : Type*) : Type _
  /-- Return a value without making further oracle queries. -/
  | ret : α → OracleTree S Y α
  /-- Query the oracle at `s : S` and branch on the answer `Y`. -/
  | query : S → (Y → OracleTree S Y α) → OracleTree S Y α

/-- Evaluate an adaptive oracle tree against oracle `G : S → Y`. -/
def OracleTree.eval {S Y α : Type*} : OracleTree S Y α → (S → Y) → α
  | .ret a, _ => a
  | .query s k, G => (k (G s)).eval G

/-- Simplification of `eval` on a `ret` leaf. -/
@[simp]
theorem OracleTree.eval_ret {S Y α : Type*} (a : α) (G : S → Y) :
    (OracleTree.ret a : OracleTree S Y α).eval G = a :=
  rfl

/-- Simplification of `eval` on a `query` node. -/
@[simp]
theorem OracleTree.eval_query {S Y α : Type*} (s : S) (k : Y → OracleTree S Y α) (G : S → Y) :
    (OracleTree.query s k).eval G = (k (G s)).eval G :=
  rfl

/-- Set of oracle inputs queried while evaluating `t` against `G`. -/
def OracleTree.queries {S Y α : Type*} [DecidableEq S] : OracleTree S Y α → (S → Y) → Finset S
  | .ret _, _ => ∅
  | .query s k, G => insert s ((k (G s)).queries G)

/-- Simplification of `queries` on a `ret` leaf. -/
@[simp]
theorem OracleTree.queries_ret {S Y α : Type*} [DecidableEq S] (a : α) (G : S → Y) :
    (OracleTree.ret a : OracleTree S Y α).queries G = ∅ :=
  rfl

/-- Simplification of `queries` on a `query` node. -/
@[simp]
theorem OracleTree.queries_query {S Y α : Type*} [DecidableEq S] (s : S)
    (k : Y → OracleTree S Y α) (G : S → Y) :
    (OracleTree.query s k).queries G = insert s ((k (G s)).queries G) :=
  rfl

/-- Worst-case query depth of an adaptive oracle tree over a finite codomain `Y`. -/
def OracleTree.depth {S Y α : Type*} [Fintype Y] : OracleTree S Y α → ℕ
  | .ret _ => 0
  | .query _ k => 1 + Finset.univ.sup (fun y => (k y).depth)

/-- Simplification of `depth` on a `ret` leaf. -/
@[simp]
theorem OracleTree.depth_ret {S Y α : Type*} [Fintype Y] (a : α) :
    (OracleTree.ret a : OracleTree S Y α).depth = 0 :=
  rfl

/-- Simplification of `depth` on a `query` node. -/
@[simp]
theorem OracleTree.depth_query {S Y α : Type*} [Fintype Y] (s : S) (k : Y → OracleTree S Y α) :
    (OracleTree.query s k).depth = 1 + Finset.univ.sup (fun y => (k y).depth) :=
  rfl

attribute [scoped grind =] OracleTree.eval_ret OracleTree.eval_query
  OracleTree.queries_ret OracleTree.queries_query
  OracleTree.depth_ret OracleTree.depth_query

/-- The number of distinct queries made by `t` on oracle `G` is at most `t.depth`. -/
theorem OracleTree.card_queries_le_depth {S Y α : Type*} [DecidableEq S] [Fintype Y]
    (t : OracleTree S Y α) (G : S → Y) :
    (t.queries G).card ≤ t.depth := by
  induction t with
  | ret a => simp
  | query s k ih =>
    have hbranch : (k (G s)).depth ≤ Finset.univ.sup (fun y => (k y).depth) :=
      Finset.le_sup (f := fun y => (k y).depth) (Finset.mem_univ (G s))
    calc (insert s ((k (G s)).queries G)).card
        ≤ ((k (G s)).queries G).card + 1 := card_insert_le _ _
      _ ≤ (k (G s)).depth + 1 := Nat.add_le_add_right (ih (G s)) 1
      _ ≤ Finset.univ.sup (fun y => (k y).depth) + 1 := Nat.add_le_add_right hbranch 1
      _ = (OracleTree.query s k).depth := by rw [depth_query, Nat.add_comm]

scoped grind_pattern OracleTree.card_queries_le_depth => t.queries G

namespace OracleTree

/-- **Oracle agreement for evaluation:** if `G` and `G'` agree on every point queried by `t` under
`G`, then `t.eval G = t.eval G'`. -/
theorem eval_eq_of_eqOn_queries {S Y α : Type*} [DecidableEq S]
    (t : OracleTree S Y α) {G G' : S → Y} (h : ∀ s ∈ t.queries G, G s = G' s) :
    t.eval G = t.eval G' := by
  induction t with
  | ret a => rfl
  | query s k ih =>
    have hs : G s = G' s := h s (mem_insert_self s _)
    rw [eval_query, eval_query, ← hs]
    exact ih (G s) fun x hx => h x (mem_insert_of_mem hx)

/-- **Oracle agreement for query sets:** if `G` and `G'` agree on every point queried by `t` under
`G`, then `t.queries G = t.queries G'`. -/
theorem queries_eq_of_eqOn_queries {S Y α : Type*} [DecidableEq S]
    (t : OracleTree S Y α) {G G' : S → Y} (h : ∀ s ∈ t.queries G, G s = G' s) :
    t.queries G = t.queries G' := by
  induction t with
  | ret a => rfl
  | query s k ih =>
    have hs : G s = G' s := h s (mem_insert_self s _)
    rw [queries_query, queries_query, ← hs]
    congr 1
    exact ih (G s) fun x hx => h x (mem_insert_of_mem hx)

/-- Updating `G` at an unqueried point `s ∉ t.queries G` preserves `t.eval`. -/
theorem eval_update_of_notMem {S Y α : Type*} [DecidableEq S]
    (t : OracleTree S Y α) {G : S → Y} {s : S} {y : Y} (hs : s ∉ t.queries G) :
    t.eval (Function.update G s y) = t.eval G := by
  refine (t.eval_eq_of_eqOn_queries fun x hx => ?_).symm
  have hxs : x ≠ s := fun heq => hs (heq ▸ hx)
  rw [Function.update_of_ne hxs]

/-- Updating `G` at two unqueried points preserves `t.eval`. -/
theorem eval_update_update_of_notMem {S Y α : Type*} [DecidableEq S]
    (t : OracleTree S Y α) {G : S → Y} {s₁ s₂ : S} {y₁ y₂ : Y}
    (hs₁ : s₁ ∉ t.queries G) (hs₂ : s₂ ∉ t.queries G) :
    t.eval (Function.update (Function.update G s₁ y₁) s₂ y₂) = t.eval G := by
  refine (t.eval_eq_of_eqOn_queries fun x hx => ?_).symm
  have hx₁ : x ≠ s₁ := fun heq => hs₁ (heq ▸ hx)
  have hx₂ : x ≠ s₂ := fun heq => hs₂ (heq ▸ hx)
  rw [Function.update_of_ne hx₂, Function.update_of_ne hx₁]

end OracleTree

section RandomFunctionPRG

variable {S Y : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Y] [Nonempty Y]

/-- Uniform expectation of `f : (S → Y) → ℝ` over all functions `G : S → Y`. -/
noncomputable def avgFun (f : (S → Y) → ℝ) : ℝ :=
  (Fintype.card (S → Y) : ℝ)⁻¹ * ∑ G : S → Y, f G

/-- Uniform probability of an event `P` over all functions `G : S → Y`. -/
noncomputable def probFun (P : (S → Y) → Prop) [DecidablePred P] : ℝ :=
  (Fintype.card (S → Y) : ℝ)⁻¹ * ((Finset.univ.filter P).card : ℝ)

/-- Real acceptance probability `Pr_{s ← S}[(T (G s)).eval G = true]` of a query-tree family `T`
on oracle `G`. -/
noncomputable def realAcceptProb (T : Y → OracleTree S Y Bool) (G : S → Y) : ℝ :=
  (Fintype.card S : ℝ)⁻¹ * ∑ s : S, if (T (G s)).eval G then (1 : ℝ) else 0

/-- Ideal acceptance probability `Pr_{y ← Y}[(T y).eval G = true]` of a query-tree family `T` on
oracle `G`. -/
noncomputable def idealAcceptProb (T : Y → OracleTree S Y Bool) (G : S → Y) : ℝ :=
  (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, if (T y).eval G then (1 : ℝ) else 0

/-- PRG distinguishing advantage `realAcceptProb T G - idealAcceptProb T G` of `T` against `G`. -/
noncomputable def prgAdv (T : Y → OracleTree S Y Bool) (G : S → Y) : ℝ :=
  realAcceptProb T G - idealAcceptProb T G

/-- Real `{0, 1}` indicator of a Boolean. -/
private def indBool (b : Bool) : ℝ := if b then 1 else 0

private theorem indBool_nonneg (b : Bool) : 0 ≤ indBool b := by
  cases b <;> norm_num [indBool]

private theorem indBool_le_one (b : Bool) : indBool b ≤ 1 := by
  cases b <;> norm_num [indBool]

private theorem abs_indBool_sub_le_one (b₁ b₂ : Bool) : |indBool b₁ - indBool b₂| ≤ 1 := by
  cases b₁ <;> cases b₂ <;> norm_num [indBool]

private theorem abs_indBool_mul_sub_le_one (a₁ a₂ b₁ b₂ : Bool) :
    |indBool a₁ * indBool a₂ - indBool b₁ * indBool b₂| ≤ 1 := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num [indBool]

/-- One-point oracle resampling involution `(G, y) ↦ (Function.update G s y, G s)`. -/
private def swapOne (s : S) : (S → Y) × Y ≃ (S → Y) × Y where
  toFun p := (Function.update p.1 s p.2, p.1 s)
  invFun p := (Function.update p.1 s p.2, p.1 s)
  left_inv p := by
    ext x
    · simp only [Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self]
  right_inv p := by
    ext x
    · simp only [Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self]

/-- Two-point oracle resampling involution for distinct points `s₁ ≠ s₂`:
`(G, y₁, y₂) ↦ (Function.update (Function.update G s₁ y₁) s₂ y₂, G s₁, G s₂)`. -/
private def swapTwo {s₁ s₂ : S} (hne : s₁ ≠ s₂) :
    (S → Y) × (Y × Y) ≃ (S → Y) × (Y × Y) where
  toFun p := (Function.update (Function.update p.1 s₁ p.2.1) s₂ p.2.2, (p.1 s₁, p.1 s₂))
  invFun p := (Function.update (Function.update p.1 s₁ p.2.1) s₂ p.2.2, (p.1 s₁, p.1 s₂))
  left_inv p := by
    refine Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_)
    · by_cases hx₂ : x = s₂
      · subst hx₂; simp only [Function.update_self]
      · by_cases hx₁ : x = s₁
        · subst hx₁; simp only [Function.update_of_ne hx₂, Function.update_self]
        · simp only [Function.update_of_ne hx₂, Function.update_of_ne hx₁]
    · simp only [Function.update_of_ne hne, Function.update_self]
    · simp only [Function.update_self]
  right_inv p := by
    refine Prod.ext (funext fun x => ?_) (Prod.ext ?_ ?_)
    · by_cases hx₂ : x = s₂
      · subst hx₂; simp only [Function.update_self]
      · by_cases hx₁ : x = s₁
        · subst hx₁; simp only [Function.update_of_ne hx₂, Function.update_self]
        · simp only [Function.update_of_ne hx₂, Function.update_of_ne hx₁]
    · simp only [Function.update_of_ne hne, Function.update_self]
    · simp only [Function.update_self]

omit [Nonempty S] in
/-- Sum of the membership indicator of `Q : Finset S` over `S` equals `Q.card`. -/
private theorem sum_mem_indicator (Q : Finset S) :
    ∑ s : S, (if s ∈ Q then (1 : ℝ) else 0) = (Q.card : ℝ) := by
  rw [Finset.sum_boole]
  congr 1
  exact congrArg Finset.card (by ext s; simp)

omit [Fintype S] [Nonempty S] [Nonempty Y] in
/-- Union of query sets of two depth-`≤ q` trees has cardinality at most `2 * q`. -/
private theorem card_union_queries_le (T : Y → OracleTree S Y Bool) {q : ℕ}
    (hq : ∀ y, (T y).depth ≤ q) (G : S → Y) (y₁ y₂ : Y) :
    ((((T y₁).queries G ∪ (T y₂).queries G).card : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
  have hnat : ((T y₁).queries G ∪ (T y₂).queries G).card ≤ 2 * q := by
    calc ((T y₁).queries G ∪ (T y₂).queries G).card
        ≤ ((T y₁).queries G).card + ((T y₂).queries G).card := card_union_le _ _
      _ ≤ (T y₁).depth + (T y₂).depth :=
        Nat.add_le_add ((T y₁).card_queries_le_depth G) ((T y₂).card_queries_le_depth G)
      _ ≤ q + q := Nat.add_le_add (hq y₁) (hq y₂)
      _ = 2 * q := by ring
  exact_mod_cast hnat

omit [Nonempty S] in
/-- One-point resampling identity for any observable `φ : (S → Y) → Y → ℝ` evaluated at
`(G, G s)`. -/
private theorem sum_resamp_one (s : S) (φ : (S → Y) → Y → ℝ) :
    ∑ G : S → Y, φ G (G s) =
      (Fintype.card Y : ℝ)⁻¹ * ∑ G : S → Y, ∑ y : Y, φ (Function.update G s y) y := by
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Y)
  have h1 : (Fintype.card Y : ℝ) * ∑ G : S → Y, φ G (G s) =
      ∑ p : (S → Y) × Y, φ p.1 (p.1 s) := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun G _ => ?_
    dsimp only
    rw [sum_const, card_univ, nsmul_eq_mul]
  have h2 := Equiv.sum_comp (swapOne s) (fun p : (S → Y) × Y => φ p.1 (p.1 s))
  rw [← h2, Fintype.sum_prod_type] at h1
  have h3 : ∑ G : S → Y, ∑ y : Y, φ (swapOne s (G, y)).1 ((swapOne s (G, y)).1 s) =
      ∑ G : S → Y, ∑ y : Y, φ (Function.update G s y) y :=
    sum_congr rfl fun G _ => sum_congr rfl fun y _ => by
      simp only [swapOne, Equiv.coe_fn_mk, Function.update_self]
  rw [h3] at h1
  rw [← h1, inv_mul_cancel_left₀ hY_ne]

omit [Nonempty S] in
/-- Two-point resampling identity for `s₁ ≠ s₂` and any `φ : (S → Y) → Y → Y → ℝ`. -/
private theorem sum_resamp_two {s₁ s₂ : S} (hne : s₁ ≠ s₂) (φ : (S → Y) → Y → Y → ℝ) :
    ∑ G : S → Y, φ G (G s₁) (G s₂) =
      (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
        ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
          φ (Function.update (Function.update G s₁ y₁) s₂ y₂) y₁ y₂ := by
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Y)
  have h1 : (Fintype.card Y : ℝ) * (Fintype.card Y : ℝ) * ∑ G : S → Y, φ G (G s₁) (G s₂) =
      ∑ p : (S → Y) × (Y × Y), φ p.1 (p.1 s₁) (p.1 s₂) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [mul_sum]
    refine sum_congr rfl fun G _ => ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  have h2 := Equiv.sum_comp (swapTwo hne)
    (fun p : (S → Y) × (Y × Y) => φ p.1 (p.1 s₁) (p.1 s₂))
  rw [← h2, Fintype.sum_prod_type] at h1
  simp_rw [Fintype.sum_prod_type] at h1
  have h3 : ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
      φ (swapTwo hne (G, (y₁, y₂))).1 ((swapTwo hne (G, (y₁, y₂))).1 s₁)
        ((swapTwo hne (G, (y₁, y₂))).1 s₂) =
      ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
        φ (Function.update (Function.update G s₁ y₁) s₂ y₂) y₁ y₂ :=
    sum_congr rfl fun G _ => sum_congr rfl fun y₁ _ => sum_congr rfl fun y₂ _ => by
      simp only [swapTwo, Equiv.coe_fn_mk, Function.update_of_ne hne, Function.update_self]
  rw [h3] at h1
  rw [← h1]
  field_simp [hY_ne]

/-- **Signed expected PRG advantage:** for any `q`-query adaptive distinguisher family
`T : Y → OracleTree S Y Bool`, `|E_G[prgAdv T G]| ≤ q / |S|`. -/
theorem abs_avgFun_prgAdv_le (T : Y → OracleTree S Y Bool) {q : ℕ}
    (hq : ∀ y, (T y).depth ≤ q) :
    |avgFun (prgAdv T)| ≤ (q : ℝ) / (Fintype.card S : ℝ) := by
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α := Y)
  have hF_pos : (0 : ℝ) < (Fintype.card (S → Y) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := S → Y)
  let c : ℝ := (Fintype.card (S → Y) : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹
  have hc_nonneg : 0 ≤ c := by positivity
  have hreal : avgFun (realAcceptProb T) =
      c * ∑ G : S → Y, ∑ y : Y, ∑ s : S, indBool ((T y).eval (Function.update G s y)) := by
    unfold avgFun realAcceptProb
    change (Fintype.card (S → Y) : ℝ)⁻¹ *
        ∑ G : S → Y, (Fintype.card S : ℝ)⁻¹ * ∑ s : S, indBool ((T (G s)).eval G) = _
    rw [← mul_sum, Finset.sum_comm]
    have hrew : ∑ s : S, ∑ G : S → Y, indBool ((T (G s)).eval G) =
        (Fintype.card Y : ℝ)⁻¹ *
          ∑ G : S → Y, ∑ y : Y, ∑ s : S, indBool ((T y).eval (Function.update G s y)) := by
      trans ∑ s : S, (Fintype.card Y : ℝ)⁻¹ *
          ∑ G : S → Y, ∑ y : Y, indBool ((T y).eval (Function.update G s y))
      · exact sum_congr rfl fun s _ =>
          sum_resamp_one s (fun G y => indBool ((T y).eval G))
      · rw [← mul_sum]; congr 1
        rw [Finset.sum_comm]
        exact sum_congr rfl fun G _ => Finset.sum_comm
    rw [hrew]; dsimp only [c]; ring
  have hideal : avgFun (idealAcceptProb T) =
      c * ∑ G : S → Y, ∑ y : Y, ∑ _s : S, indBool ((T y).eval G) := by
    unfold avgFun idealAcceptProb
    change (Fintype.card (S → Y) : ℝ)⁻¹ *
        ∑ G : S → Y, (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, indBool ((T y).eval G) = _
    have hS : ∀ (G : S → Y) (y : Y),
        indBool ((T y).eval G) =
          (Fintype.card S : ℝ)⁻¹ * ∑ _s : S, indBool ((T y).eval G) := fun G y => by
      rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hS_pos)]
    simp_rw [← mul_sum]
    conv_lhs =>
      rw [show (∑ G : S → Y, ∑ y : Y, indBool ((T y).eval G)) =
        ∑ G : S → Y, ∑ y : Y, (Fintype.card S : ℝ)⁻¹ * ∑ _s : S, indBool ((T y).eval G)
        from sum_congr rfl fun G _ => sum_congr rfl fun y _ => hS G y]
    simp_rw [← mul_sum]; dsimp only [c]; ring
  have hsub : avgFun (prgAdv T) = avgFun (realAcceptProb T) - avgFun (idealAcceptProb T) := by
    unfold avgFun prgAdv
    rw [Finset.sum_sub_distrib, mul_sub]
  have hinner : ∀ (G : S → Y) (y : Y),
      ∑ s : S, |indBool ((T y).eval (Function.update G s y)) - indBool ((T y).eval G)| ≤
        (q : ℝ) := by
    intro G y
    calc ∑ s : S, |indBool ((T y).eval (Function.update G s y)) - indBool ((T y).eval G)|
        ≤ ∑ s : S, if s ∈ (T y).queries G then (1 : ℝ) else 0 := by
          refine sum_le_sum fun s _ => ?_
          by_cases hs : s ∈ (T y).queries G
          · simp only [hs, ite_true]; exact abs_indBool_sub_le_one _ _
          · simp only [hs, ite_false, OracleTree.eval_update_of_notMem (T y) hs, sub_self, abs_zero]
            exact le_rfl
      _ = (((T y).queries G).card : ℝ) := sum_mem_indicator _
      _ ≤ (q : ℝ) := by exact_mod_cast ((T y).card_queries_le_depth G).trans (hq y)
  rw [hsub, hreal, hideal, ← mul_sub, abs_mul, abs_of_nonneg hc_nonneg]
  simp only [← Finset.sum_sub_distrib]
  calc c * |∑ G : S → Y, ∑ y : Y, ∑ s : S,
            (indBool ((T y).eval (Function.update G s y)) - indBool ((T y).eval G))|
      ≤ c * ∑ G : S → Y, ∑ y : Y, ∑ s : S,
            |indBool ((T y).eval (Function.update G s y)) - indBool ((T y).eval G)| := by
        refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun G _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ c * ∑ _G : S → Y, ∑ _y : Y, (q : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun G _ => sum_le_sum fun y _ => hinner G y) hc_nonneg
    _ = (q : ℝ) / (Fintype.card S : ℝ) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, c]
        field_simp [ne_of_gt hF_pos, ne_of_gt hS_pos, ne_of_gt hY_pos]

omit [Nonempty S] in
/-- Cross-term resampling representation of `E_G[realAcceptProb T G * idealAcceptProb T G]`. -/
private theorem avgFun_real_mul_ideal_eq (T : Y → OracleTree S Y Bool) :
    avgFun (fun G => realAcceptProb T G * idealAcceptProb T G) =
      (Fintype.card (S → Y) : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ *
        (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
        ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, ∑ s : S,
          indBool ((T y₁).eval (Function.update G s y₁)) *
            indBool ((T y₂).eval (Function.update G s y₁)) := by
  unfold avgFun realAcceptProb idealAcceptProb
  have hexp : ∀ G : S → Y,
      ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, indBool ((T (G s)).eval G)) *
        ((Fintype.card Y : ℝ)⁻¹ * ∑ y₂ : Y, indBool ((T y₂).eval G)) =
      (Fintype.card S : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
        ∑ s : S, ∑ y₂ : Y, indBool ((T (G s)).eval G) * indBool ((T y₂).eval G) := by
    intro G
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  change (Fintype.card (S → Y) : ℝ)⁻¹ * ∑ G : S → Y,
      ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, indBool ((T (G s)).eval G)) *
        ((Fintype.card Y : ℝ)⁻¹ * ∑ y₂ : Y, indBool ((T y₂).eval G)) = _
  simp_rw [hexp]
  rw [← mul_sum]
  have hcomm1 : ∑ G : S → Y, ∑ s : S, ∑ y₂ : Y,
      indBool ((T (G s)).eval G) * indBool ((T y₂).eval G) =
      ∑ s : S, ∑ y₂ : Y, ∑ G : S → Y,
        indBool ((T (G s)).eval G) * indBool ((T y₂).eval G) := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm1]
  have hrew : ∑ s : S, ∑ y₂ : Y, ∑ G : S → Y,
      indBool ((T (G s)).eval G) * indBool ((T y₂).eval G) =
      (Fintype.card Y : ℝ)⁻¹ *
        ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, ∑ s : S,
          indBool ((T y₁).eval (Function.update G s y₁)) *
            indBool ((T y₂).eval (Function.update G s y₁)) := by
    trans ∑ s : S, ∑ y₂ : Y, (Fintype.card Y : ℝ)⁻¹ *
        ∑ G : S → Y, ∑ y₁ : Y,
          indBool ((T y₁).eval (Function.update G s y₁)) *
            indBool ((T y₂).eval (Function.update G s y₁))
    · exact sum_congr rfl fun s _ => sum_congr rfl fun y₂ _ =>
        sum_resamp_one s (fun G y₁ => indBool ((T y₁).eval G) * indBool ((T y₂).eval G))
    · simp_rw [← mul_sum]; congr 1
      rw [Finset.sum_comm]
      have h1 : ∀ y₂ : Y,
          ∑ s : S, ∑ G : S → Y, ∑ y₁ : Y,
            indBool ((T y₁).eval (Function.update G s y₁)) *
              indBool ((T y₂).eval (Function.update G s y₁)) =
          ∑ G : S → Y, ∑ y₁ : Y, ∑ s : S,
            indBool ((T y₁).eval (Function.update G s y₁)) *
              indBool ((T y₂).eval (Function.update G s y₁)) := fun y₂ => by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun _ _ => Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hrew]; ring

omit [Nonempty S] [Nonempty Y] in
/-- Expanded representation of `E_G[(idealAcceptProb T G)^2]` over `(G, y₁, y₂)`. -/
private theorem avgFun_ideal_sq_eq (T : Y → OracleTree S Y Bool) :
    avgFun (fun G => (idealAcceptProb T G) ^ 2) =
      (Fintype.card (S → Y) : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
        ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
          indBool ((T y₁).eval G) * indBool ((T y₂).eval G) := by
  unfold avgFun idealAcceptProb
  have hexp : ∀ G : S → Y,
      ((Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, indBool ((T y).eval G)) ^ 2 =
      (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
        ∑ y₁ : Y, ∑ y₂ : Y, indBool ((T y₁).eval G) * indBool ((T y₂).eval G) := fun G => by
    rw [sq, mul_mul_mul_comm, Finset.sum_mul_sum]
  change (Fintype.card (S → Y) : ℝ)⁻¹ *
      ∑ G : S → Y, ((Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, indBool ((T y).eval G)) ^ 2 = _
  simp_rw [hexp]
  rw [← mul_sum]; ring

/-- Cross-term bound for the second moment of `prgAdv`:
`|E_G[realAcceptProb T G * idealAcceptProb T G] - E_G[(idealAcceptProb T G)^2]| ≤ 2 * q / |S|`. -/
private theorem abs_avgFun_real_mul_ideal_sub_ideal_sq_le (T : Y → OracleTree S Y Bool) {q : ℕ}
    (hq : ∀ y, (T y).depth ≤ q) :
    |avgFun (fun G => realAcceptProb T G * idealAcceptProb T G) -
        avgFun (fun G => (idealAcceptProb T G) ^ 2)| ≤
      (2 * (q : ℝ)) / (Fintype.card S : ℝ) := by
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α := Y)
  have hF_pos : (0 : ℝ) < (Fintype.card (S → Y) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := S → Y)
  let c : ℝ := (Fintype.card (S → Y) : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ *
      (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹
  have hc_nonneg : 0 ≤ c := by positivity
  have hideal : avgFun (fun G => (idealAcceptProb T G) ^ 2) =
      c * ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, ∑ _s : S,
        indBool ((T y₁).eval G) * indBool ((T y₂).eval G) := by
    rw [avgFun_ideal_sq_eq]
    have hS : ∀ (G : S → Y) (y₁ y₂ : Y),
        indBool ((T y₁).eval G) * indBool ((T y₂).eval G) =
          (Fintype.card S : ℝ)⁻¹ * ∑ _s : S,
            (indBool ((T y₁).eval G) * indBool ((T y₂).eval G)) := fun G y₁ y₂ => by
      rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (ne_of_gt hS_pos)]
    conv_lhs =>
      rw [show (∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
          indBool ((T y₁).eval G) * indBool ((T y₂).eval G)) =
        ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, (Fintype.card S : ℝ)⁻¹ *
          ∑ _s : S, (indBool ((T y₁).eval G) * indBool ((T y₂).eval G))
        from sum_congr rfl fun G _ => sum_congr rfl fun y₁ _ =>
          sum_congr rfl fun y₂ _ => hS G y₁ y₂]
    simp_rw [← mul_sum]; dsimp only [c]; ring
  have hinner : ∀ (G : S → Y) (y₁ y₂ : Y),
      ∑ s : S,
          |indBool ((T y₁).eval (Function.update G s y₁)) *
              indBool ((T y₂).eval (Function.update G s y₁)) -
            indBool ((T y₁).eval G) * indBool ((T y₂).eval G)| ≤ 2 * (q : ℝ) := by
    intro G y₁ y₂
    set Q := (T y₁).queries G ∪ (T y₂).queries G
    calc ∑ s : S,
            |indBool ((T y₁).eval (Function.update G s y₁)) *
                indBool ((T y₂).eval (Function.update G s y₁)) -
              indBool ((T y₁).eval G) * indBool ((T y₂).eval G)|
        ≤ ∑ s : S, if s ∈ Q then (1 : ℝ) else 0 := by
          refine sum_le_sum fun s _ => ?_
          by_cases hs : s ∈ Q
          · simp only [hs, ite_true]; exact abs_indBool_mul_sub_le_one _ _ _ _
          · have hs₁ : s ∉ (T y₁).queries G := fun h => hs (mem_union_left _ h)
            have hs₂ : s ∉ (T y₂).queries G := fun h => hs (mem_union_right _ h)
            simp only [hs, ite_false, OracleTree.eval_update_of_notMem (T y₁) hs₁,
              OracleTree.eval_update_of_notMem (T y₂) hs₂, sub_self, abs_zero]
            exact le_rfl
      _ = (Q.card : ℝ) := sum_mem_indicator Q
      _ ≤ 2 * (q : ℝ) := card_union_queries_le T hq G y₁ y₂
  rw [avgFun_real_mul_ideal_eq, hideal]
  change |c * _ - c * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hc_nonneg]
  simp only [← Finset.sum_sub_distrib]
  calc c * |∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, ∑ s : S,
            (indBool ((T y₁).eval (Function.update G s y₁)) *
                indBool ((T y₂).eval (Function.update G s y₁)) -
              indBool ((T y₁).eval G) * indBool ((T y₂).eval G))|
      ≤ c * ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, ∑ s : S,
            |indBool ((T y₁).eval (Function.update G s y₁)) *
                indBool ((T y₂).eval (Function.update G s y₁)) -
              indBool ((T y₁).eval G) * indBool ((T y₂).eval G)| := by
        refine mul_le_mul_of_nonneg_left ?_ hc_nonneg
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun G _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun y₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun y₂ _ => Finset.abs_sum_le_sum_abs _ _)))
    _ ≤ c * ∑ _G : S → Y, ∑ _y₁ : Y, ∑ _y₂ : Y, (2 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun G _ => sum_le_sum fun y₁ _ => sum_le_sum fun y₂ _ => hinner G y₁ y₂)
          hc_nonneg
    _ = (2 * (q : ℝ)) / (Fintype.card S : ℝ) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, c]
        field_simp [ne_of_gt hF_pos, ne_of_gt hS_pos, ne_of_gt hY_pos]

omit [Nonempty S] in
/-- Diagonal pair bound for the real-vs-ideal second moment: `|realPair s s - idealSq| ≤ 1`. -/
private theorem abs_realPair_diag_sub_idealSq_le (T : Y → OracleTree S Y Bool) (s : S) :
    |avgFun (fun G => indBool ((T (G s)).eval G) * indBool ((T (G s)).eval G)) -
        avgFun (fun G => (idealAcceptProb T G) ^ 2)| ≤ 1 := by
  have hF_pos : (0 : ℝ) < (Fintype.card (S → Y) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := S → Y)
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α := Y)
  have h0r : 0 ≤ avgFun (fun G => indBool ((T (G s)).eval G) * indBool ((T (G s)).eval G)) :=
    mul_nonneg (inv_nonneg.2 hF_pos.le)
      (sum_nonneg fun G _ => mul_nonneg (indBool_nonneg _) (indBool_nonneg _))
  have hr1 : avgFun (fun G => indBool ((T (G s)).eval G) * indBool ((T (G s)).eval G)) ≤ 1 := by
    unfold avgFun
    calc (Fintype.card (S → Y) : ℝ)⁻¹ *
            ∑ G : S → Y, indBool ((T (G s)).eval G) * indBool ((T (G s)).eval G)
        ≤ (Fintype.card (S → Y) : ℝ)⁻¹ * ∑ _G : S → Y, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun G _ => ?_) (inv_nonneg.2 hF_pos.le)
          have h := indBool_le_one ((T (G s)).eval G)
          have h0 := indBool_nonneg ((T (G s)).eval G)
          nlinarith
      _ = 1 := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (ne_of_gt hF_pos)]
  have h0i : 0 ≤ avgFun (fun G => (idealAcceptProb T G) ^ 2) :=
    mul_nonneg (inv_nonneg.2 hF_pos.le) (sum_nonneg fun G _ => sq_nonneg _)
  have hi1 : avgFun (fun G => (idealAcceptProb T G) ^ 2) ≤ 1 := by
    unfold avgFun
    have hprob : ∀ G : S → Y, (idealAcceptProb T G) ^ 2 ≤ 1 := fun G => by
      have h0 : 0 ≤ idealAcceptProb T G :=
        mul_nonneg (inv_nonneg.2 hY_pos.le) (sum_nonneg fun y _ => indBool_nonneg _)
      have h1 : idealAcceptProb T G ≤ 1 := by
        unfold idealAcceptProb
        calc (Fintype.card Y : ℝ)⁻¹ * ∑ y : Y, indBool ((T y).eval G)
            ≤ (Fintype.card Y : ℝ)⁻¹ * ∑ _y : Y, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => indBool_le_one _)
                (inv_nonneg.2 hY_pos.le)
          _ = 1 := by
              rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (ne_of_gt hY_pos)]
      nlinarith
    calc (Fintype.card (S → Y) : ℝ)⁻¹ * ∑ G : S → Y, (idealAcceptProb T G) ^ 2
        ≤ (Fintype.card (S → Y) : ℝ)⁻¹ * ∑ _G : S → Y, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun G _ => hprob G) (inv_nonneg.2 hF_pos.le)
      _ = 1 := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ (ne_of_gt hF_pos)]
  rw [abs_sub_le_iff]
  constructor <;> linarith

omit [Nonempty S] in
/-- Off-diagonal (`s₁ ≠ s₂`) resampling bound comparing `realPair s₁ s₂` with `idealSq`. -/
private theorem abs_realPair_offDiag_sub_idealSq_le (T : Y → OracleTree S Y Bool)
    {s₁ s₂ : S} (hne : s₁ ≠ s₂) :
    |avgFun (fun G => indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G)) -
        avgFun (fun G => (idealAcceptProb T G) ^ 2)| ≤
      (Fintype.card (S → Y) : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ *
        ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
          ((if s₁ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0) +
            (if s₂ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0)) := by
  let d : ℝ := (Fintype.card (S → Y) : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹
  have hd_nonneg : 0 ≤ d := by positivity
  have hr_eq : avgFun (fun G => indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G)) =
      d * ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
        indBool ((T y₁).eval (Function.update (Function.update G s₁ y₁) s₂ y₂)) *
          indBool ((T y₂).eval (Function.update (Function.update G s₁ y₁) s₂ y₂)) := by
    unfold avgFun
    rw [sum_resamp_two hne (fun G y₁ y₂ => indBool ((T y₁).eval G) * indBool ((T y₂).eval G))]
    dsimp only [d]; ring
  rw [hr_eq, avgFun_ideal_sq_eq]
  change |d * _ - d * _| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg hd_nonneg]
  simp only [← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ hd_nonneg
  refine ((Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun G _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun y₁ _ => Finset.abs_sum_le_sum_abs _ _))).trans ?_
  refine sum_le_sum fun G _ => sum_le_sum fun y₁ _ => sum_le_sum fun y₂ _ => ?_
  set Q := (T y₁).queries G ∪ (T y₂).queries G
  by_cases hs₁ : s₁ ∈ Q
  · have h2 : 0 ≤ if s₂ ∈ Q then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    simp only [hs₁, ite_true]
    linarith [abs_indBool_mul_sub_le_one
      ((T y₁).eval (Function.update (Function.update G s₁ y₁) s₂ y₂))
      ((T y₂).eval (Function.update (Function.update G s₁ y₁) s₂ y₂))
      ((T y₁).eval G) ((T y₂).eval G)]
  · by_cases hs₂ : s₂ ∈ Q
    · simp only [hs₁, hs₂, ite_false, ite_true, zero_add]
      exact abs_indBool_mul_sub_le_one _ _ _ _
    · have hs₁₁ : s₁ ∉ (T y₁).queries G := fun h => hs₁ (mem_union_left _ h)
      have hs₁₂ : s₁ ∉ (T y₂).queries G := fun h => hs₁ (mem_union_right _ h)
      have hs₂₁ : s₂ ∉ (T y₁).queries G := fun h => hs₂ (mem_union_left _ h)
      have hs₂₂ : s₂ ∉ (T y₂).queries G := fun h => hs₂ (mem_union_right _ h)
      simp only [hs₁, hs₂, ite_false, add_zero,
        OracleTree.eval_update_update_of_notMem (T y₁) hs₁₁ hs₂₁,
        OracleTree.eval_update_update_of_notMem (T y₂) hs₁₂ hs₂₂, sub_self, abs_zero]
      exact le_rfl

omit [Nonempty S] [Nonempty Y] in
/-- Pairwise expansion of `E_G[(realAcceptProb T G)^2]` into pair averages. -/
private theorem avgFun_real_sq_eq (T : Y → OracleTree S Y Bool) :
    avgFun (fun G => (realAcceptProb T G) ^ 2) =
      (Fintype.card S : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ *
        ∑ s₁ : S, ∑ s₂ : S,
          avgFun (fun G => indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G)) := by
  unfold avgFun realAcceptProb
  have hexp : ∀ G : S → Y,
      ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, indBool ((T (G s)).eval G)) ^ 2 =
      (Fintype.card S : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ *
        ∑ s₁ : S, ∑ s₂ : S, indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G) :=
    fun G => by rw [sq, mul_mul_mul_comm, Finset.sum_mul_sum]
  change (Fintype.card (S → Y) : ℝ)⁻¹ *
      ∑ G : S → Y, ((Fintype.card S : ℝ)⁻¹ * ∑ s : S, indBool ((T (G s)).eval G)) ^ 2 = _
  simp_rw [hexp]
  rw [← mul_sum]
  have hcomm : ∑ G : S → Y, ∑ s₁ : S, ∑ s₂ : S,
      indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G) =
      ∑ s₁ : S, ∑ s₂ : S, ∑ G : S → Y,
        indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G) := by
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hcomm]
  simp_rw [← mul_sum]; ring

omit [Nonempty S] [Nonempty Y] in
/-- Total query-hit count across all ordered pairs `(s₁, s₂) ∈ S × S` for a fixed `(G, y₁, y₂)`. -/
private theorem sum_pair_query_indicator_le (T : Y → OracleTree S Y Bool) {q : ℕ}
    (hq : ∀ y, (T y).depth ≤ q) (G : S → Y) (y₁ y₂ : Y) :
    ∑ s₁ : S, ∑ s₂ : S,
        ((if s₁ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0) +
          (if s₂ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0)) ≤
      4 * (q : ℝ) * (Fintype.card S : ℝ) := by
  set Q := (T y₁).queries G ∪ (T y₂).queries G
  have hS_nn : (0 : ℝ) ≤ (Fintype.card S : ℝ) := by positivity
  have hQ : (Q.card : ℝ) ≤ 2 * (q : ℝ) := card_union_queries_le T hq G y₁ y₂
  have hsumQ : ∑ s : S, (if s ∈ Q then (1 : ℝ) else 0) = (Q.card : ℝ) := sum_mem_indicator Q
  have h2sum :
      ∑ s₁ : S, ∑ s₂ : S,
        ((if s₁ ∈ Q then (1 : ℝ) else 0) + (if s₂ ∈ Q then (1 : ℝ) else 0)) =
      2 * (Q.card : ℝ) * (Fintype.card S : ℝ) := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ s₁ : S, ∑ _s₂ : S, (if s₁ ∈ Q then (1 : ℝ) else 0) =
        (Q.card : ℝ) * (Fintype.card S : ℝ) := by
      simp_rw [sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_sum, hsumQ, mul_comm]
    have h2 : ∑ _s₁ : S, ∑ s₂ : S, (if s₂ ∈ Q then (1 : ℝ) else 0) =
        (Fintype.card S : ℝ) * (Q.card : ℝ) := by
      simp_rw [hsumQ, sum_const, card_univ, nsmul_eq_mul]
    rw [h1, h2]; ring
  rw [h2sum]
  nlinarith

/-- Sum of pair discrepancies `|realPair s₁ s₂ - idealSq|` over all `(s₁, s₂) ∈ S × S`. -/
private theorem sum_abs_realPair_sub_idealSq_le (T : Y → OracleTree S Y Bool) {q : ℕ}
    (hq : ∀ y, (T y).depth ≤ q) :
    ∑ s₁ : S, ∑ s₂ : S,
        |avgFun (fun G => indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G)) -
          avgFun (fun G => (idealAcceptProb T G) ^ 2)| ≤
      (Fintype.card S : ℝ) * (4 * (q : ℝ) + 1) := by
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos (α := Y)
  have hF_pos : (0 : ℝ) < (Fintype.card (S → Y) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := S → Y)
  let d : ℝ := (Fintype.card (S → Y) : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹
  have hd_nn : 0 ≤ d := by positivity
  have hpt : ∀ s₁ s₂ : S,
      |avgFun (fun G => indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G)) -
          avgFun (fun G => (idealAcceptProb T G) ^ 2)| ≤
      (if s₁ = s₂ then (1 : ℝ) else 0) +
        d * ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
          ((if s₁ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0) +
            (if s₂ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0)) := by
    intro s₁ s₂
    by_cases heq : s₁ = s₂
    · subst heq
      simp only [ite_true]
      have hnn : 0 ≤ d * ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
          ((if s₁ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0) +
            (if s₁ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0)) :=
        mul_nonneg hd_nn (sum_nonneg fun G _ => sum_nonneg fun y₁ _ => sum_nonneg fun y₂ _ =>
          add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      linarith [abs_realPair_diag_sub_idealSq_le T s₁]
    · simp only [heq, ite_false, zero_add]
      exact abs_realPair_offDiag_sub_idealSq_le T heq
  have hswap5 : ∀ f : S → S → (S → Y) → Y → Y → ℝ,
      ∑ s₁ : S, ∑ s₂ : S, ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, f s₁ s₂ G y₁ y₂ =
      ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, ∑ s₁ : S, ∑ s₂ : S, f s₁ s₂ G y₁ y₂ := by
    intro f
    have h1 : ∀ s₁ : S,
        ∑ s₂ : S, ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, f s₁ s₂ G y₁ y₂ =
        ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, ∑ s₂ : S, f s₁ s₂ G y₁ y₂ := fun s₁ => by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  calc ∑ s₁ : S, ∑ s₂ : S,
          |avgFun (fun G => indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G)) -
            avgFun (fun G => (idealAcceptProb T G) ^ 2)|
      ≤ ∑ s₁ : S, ∑ s₂ : S,
          ((if s₁ = s₂ then (1 : ℝ) else 0) +
            d * ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y,
              ((if s₁ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0) +
                (if s₂ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0))) :=
        sum_le_sum fun s₁ _ => sum_le_sum fun s₂ _ => hpt s₁ s₂
    _ = (∑ s₁ : S, ∑ s₂ : S, if s₁ = s₂ then (1 : ℝ) else 0) +
          d * ∑ G : S → Y, ∑ y₁ : Y, ∑ y₂ : Y, ∑ s₁ : S, ∑ s₂ : S,
            ((if s₁ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0) +
              (if s₂ ∈ (T y₁).queries G ∪ (T y₂).queries G then (1 : ℝ) else 0)) := by
        conv_lhs =>
          arg 2
          ext s₁
          rw [Finset.sum_add_distrib, ← mul_sum]
        rw [Finset.sum_add_distrib, ← mul_sum, hswap5]
    _ ≤ (Fintype.card S : ℝ) +
          d * ∑ _G : S → Y, ∑ _y₁ : Y, ∑ _y₂ : Y, (4 * (q : ℝ) * (Fintype.card S : ℝ)) := by
        have hdiag_sum : ∑ s₁ : S, ∑ s₂ : S, (if s₁ = s₂ then (1 : ℝ) else 0) =
            (Fintype.card S : ℝ) := by
          simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
        rw [hdiag_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sum_le_sum fun G _ => sum_le_sum fun y₁ _ => sum_le_sum fun y₂ _ =>
            sum_pair_query_indicator_le T hq G y₁ y₂) hd_nn)
    _ = (Fintype.card S : ℝ) * (4 * (q : ℝ) + 1) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, d]
        field_simp [ne_of_gt hF_pos, ne_of_gt hY_pos]
        ring

/-- Diagonal-and-off-diagonal bound for `E_G[(realAcceptProb T G)^2]` minus
`E_G[(idealAcceptProb T G)^2]`: at most `(4 * q + 1) / |S|`. -/
private theorem abs_avgFun_real_sq_sub_ideal_sq_le (T : Y → OracleTree S Y Bool) {q : ℕ}
    (hq : ∀ y, (T y).depth ≤ q) :
    |avgFun (fun G => (realAcceptProb T G) ^ 2) -
        avgFun (fun G => (idealAcceptProb T G) ^ 2)| ≤
      (4 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
  have hS2_nn : 0 ≤ (Fintype.card S : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ := by positivity
  let idealSq : ℝ := avgFun (fun G => (idealAcceptProb T G) ^ 2)
  have hideal_rep : idealSq =
      (Fintype.card S : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ * ∑ _s₁ : S, ∑ _s₂ : S, idealSq := by
    simp only [sum_const, card_univ, nsmul_eq_mul]; field_simp [ne_of_gt hS_pos]
  change |avgFun (fun G => (realAcceptProb T G) ^ 2) - idealSq| ≤ _
  rw [avgFun_real_sq_eq, hideal_rep, ← mul_sub, abs_mul, abs_of_nonneg hS2_nn]
  simp only [← Finset.sum_sub_distrib]
  calc (Fintype.card S : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ *
          |∑ s₁ : S, ∑ s₂ : S,
            (avgFun (fun G => indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G)) -
              idealSq)|
      ≤ (Fintype.card S : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ *
          ∑ s₁ : S, ∑ s₂ : S,
            |avgFun (fun G => indBool ((T (G s₁)).eval G) * indBool ((T (G s₂)).eval G)) -
              idealSq| := by
        refine mul_le_mul_of_nonneg_left ?_ hS2_nn
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (Fintype.card S : ℝ)⁻¹ * (Fintype.card S : ℝ)⁻¹ *
          ((Fintype.card S : ℝ) * (4 * (q : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (sum_abs_realPair_sub_idealSq_le T hq) hS2_nn
    _ = (4 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by
        field_simp [ne_of_gt hS_pos]

/-- **Second-moment random-function PRG security:** for any `q`-query adaptive distinguisher family
`T : Y → OracleTree S Y Bool`, `E_G[(prgAdv T G)^2] ≤ (8 * q + 1) / |S|`.

This provides a sound second-moment replacement for the flawed `E_G[|X - Y|] ≤ |E_G[X] - E_G[Y]|`
step in Lemma 1 of `arXiv:2608.14501v1` (pp. 11–12). -/
theorem avgFun_prgAdv_sq_le (T : Y → OracleTree S Y Bool) {q : ℕ}
    (hq : ∀ y, (T y).depth ≤ q) :
    avgFun (fun G => (prgAdv T G) ^ 2) ≤ (8 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by
  have hexpand : avgFun (fun G => (prgAdv T G) ^ 2) =
      (avgFun (fun G => (realAcceptProb T G) ^ 2) - avgFun (fun G => (idealAcceptProb T G) ^ 2)) -
        2 * (avgFun (fun G => realAcceptProb T G * idealAcceptProb T G) -
          avgFun (fun G => (idealAcceptProb T G) ^ 2)) := by
    unfold avgFun prgAdv
    have hpt : ∀ G : S → Y, (realAcceptProb T G - idealAcceptProb T G) ^ 2 =
        ((realAcceptProb T G) ^ 2 - (idealAcceptProb T G) ^ 2) -
          2 * (realAcceptProb T G * idealAcceptProb T G - (idealAcceptProb T G) ^ 2) := fun G => by
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← mul_sum]
    rw [Finset.sum_sub_distrib]; ring
  have h1 := abs_avgFun_real_sq_sub_ideal_sq_le T hq
  have h2 := abs_avgFun_real_mul_ideal_sub_ideal_sq_le T hq
  have htri : avgFun (fun G => (prgAdv T G) ^ 2) ≤
      |avgFun (fun G => (realAcceptProb T G) ^ 2) - avgFun (fun G => (idealAcceptProb T G) ^ 2)| +
        2 * |avgFun (fun G => realAcceptProb T G * idealAcceptProb T G) -
          avgFun (fun G => (idealAcceptProb T G) ^ 2)| := by
    rw [hexpand]
    linarith [le_abs_self (avgFun (fun G => (realAcceptProb T G) ^ 2) -
        avgFun (fun G => (idealAcceptProb T G) ^ 2)),
      neg_le_abs (avgFun (fun G => realAcceptProb T G * idealAcceptProb T G) -
        avgFun (fun G => (idealAcceptProb T G) ^ 2))]
  calc avgFun (fun G => (prgAdv T G) ^ 2)
      ≤ (4 * (q : ℝ) + 1) / (Fintype.card S : ℝ) + 2 * ((2 * (q : ℝ)) / (Fintype.card S : ℝ)) := by
        linarith
    _ = (8 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by ring

omit [Nonempty S] [Nonempty Y] in
/-- Second-moment Markov inequality on `S → Y`: if `E_G[(f G)^2] ≤ B` and `0 < ε`, then
`Pr_G[ε ≤ |f G|] ≤ B / ε ^ 2`. -/
private theorem probFun_abs_ge_le_of_avgFun_sq_le {f : (S → Y) → ℝ} {B ε : ℝ}
    (hε : 0 < ε) (hsq : avgFun (fun G => (f G) ^ 2) ≤ B) :
    probFun (fun G => ε ≤ |f G|) ≤ B / ε ^ 2 := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hF_nn : (0 : ℝ) ≤ (Fintype.card (S → Y) : ℝ)⁻¹ := by positivity
  have hmarkov : ε ^ 2 * probFun (fun G => ε ≤ |f G|) ≤ avgFun (fun G => (f G) ^ 2) := by
    unfold probFun avgFun
    rw [← mul_assoc, mul_comm (ε ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hF_nn
    calc ε ^ 2 * ((Finset.univ.filter (fun G : S → Y => ε ≤ |f G|)).card : ℝ)
        = ∑ _G ∈ Finset.univ.filter (fun G : S → Y => ε ≤ |f G|), ε ^ 2 := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ G ∈ Finset.univ.filter (fun G : S → Y => ε ≤ |f G|), (f G) ^ 2 := by
          refine sum_le_sum fun G hG => ?_
          have hle : ε ≤ |f G| := (mem_filter.1 hG).2
          have hsq' : ε ^ 2 ≤ |f G| ^ 2 := by nlinarith
          simpa only [sq_abs] using hsq'
      _ ≤ ∑ G : S → Y, (f G) ^ 2 := sum_le_univ_sum_of_nonneg fun G => sq_nonneg _
  rw [le_div_iff₀ hε2]
  linarith [hmarkov.trans hsq]

/-- **High-probability random-function PRG security:** for any `ε > 0`, the fraction of functions
`G : S → Y` on which a `q`-query adaptive distinguisher achieves advantage at least `ε` is at most
`(8 * q + 1) / (ε ^ 2 * |S|)`. -/
theorem prob_abs_prgAdv_ge_le (T : Y → OracleTree S Y Bool) {q : ℕ}
    (hq : ∀ y, (T y).depth ≤ q) {ε : ℝ} (hε : 0 < ε) :
    probFun (fun G => ε ≤ |prgAdv T G|) ≤
      (8 * (q : ℝ) + 1) / (ε ^ 2 * (Fintype.card S : ℝ)) := by
  have h := probFun_abs_ge_le_of_avgFun_sq_le hε (avgFun_prgAdv_sq_le T hq)
  rwa [div_div, mul_comm (Fintype.card S : ℝ)] at h

/-- Specialization of `prob_abs_prgAdv_ge_le` for `|S| = 2 ^ n` and `q ≤ 2 ^ (n / 4)`:
`probFun (fun G => ε ≤ |prgAdv T G|) ≤ (9 * 2 ^ (n / 4)) / (ε ^ 2 * 2 ^ n)`.

At literal Lemma 1's `ε = 2^(-n/4)` this gives `≤ 9 * 2^(-n/4)`, while at Theorem 5 Step 4's
inverse-polynomial threshold `ε = 1 / (3 * n^γ)` (Eq. (2), p. 20) it yields
`≤ 81 * n^(2 * γ) * 2^(-3n/4) → 0`. -/
theorem prob_abs_prgAdv_ge_le_two_pow (T : Y → OracleTree S Y Bool) {n q : ℕ}
    (hcard : Fintype.card S = 2 ^ n) (hq_le : q ≤ 2 ^ (n / 4))
    (hq : ∀ y, (T y).depth ≤ q) {ε : ℝ} (hε : 0 < ε) :
    probFun (fun G => ε ≤ |prgAdv T G|) ≤
      (9 * (2 : ℝ) ^ (n / 4)) / (ε ^ 2 * (2 : ℝ) ^ n) := by
  have hbase := prob_abs_prgAdv_ge_le T hq hε
  have hcast_card : (Fintype.card S : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hcard
  rw [hcast_card] at hbase
  have hq_real : (q : ℝ) ≤ (2 : ℝ) ^ (n / 4) := by exact_mod_cast hq_le
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (n / 4) := one_le_pow₀ (by norm_num)
  have hnum : 8 * (q : ℝ) + 1 ≤ 9 * (2 : ℝ) ^ (n / 4) := by linarith
  have hden : 0 ≤ ε ^ 2 * (2 : ℝ) ^ n := by positivity
  exact hbase.trans (div_le_div_of_nonneg_right hnum hden)

/-- Weighted mixture PRG distinguishing advantage `∑ r, w r * prgAdv (T r) G` of a finite
randomized family of adaptive oracle trees `T : ρ → Y → OracleTree S Y Bool`. -/
noncomputable def mixPrgAdv {ρ : Type*} [Fintype ρ] (w : ρ → ℝ)
    (T : ρ → Y → OracleTree S Y Bool) (G : S → Y) : ℝ :=
  ∑ r : ρ, w r * prgAdv (T r) G

omit [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Y] [Nonempty Y] in
/-- Weighted Cauchy–Schwarz / Jensen inequality `(∑ r, w r * x r)^2 ≤ ∑ r, w r * (x r)^2` for
nonnegative weights `w` summing to `1`. -/
private theorem sq_sum_mul_le_sum_mul_sq {ρ : Type*} [Fintype ρ] {w : ρ → ℝ}
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1) (x : ρ → ℝ) :
    (∑ r, w r * x r) ^ 2 ≤ ∑ r, w r * (x r) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset ρ))
    (f := fun r => Real.sqrt (w r)) (g := fun r => Real.sqrt (w r) * x r)
  have hlhs : ∑ r : ρ, Real.sqrt (w r) * (Real.sqrt (w r) * x r) = ∑ r : ρ, w r * x r :=
    sum_congr rfl fun r _ => by rw [← mul_assoc, Real.mul_self_sqrt (hw_nonneg r)]
  have hrhs1 : ∑ r : ρ, (Real.sqrt (w r)) ^ 2 = 1 := by
    rw [sum_congr rfl fun r _ => Real.sq_sqrt (hw_nonneg r), hw_sum]
  have hrhs2 : ∑ r : ρ, (Real.sqrt (w r) * x r) ^ 2 = ∑ r : ρ, w r * (x r) ^ 2 :=
    sum_congr rfl fun r _ => by rw [mul_pow, Real.sq_sqrt (hw_nonneg r)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  exact hcs

/-- **Second-moment random-function PRG security for randomized distinguishers:** for any finite
distribution `w : ρ → ℝ` (`w ≥ 0`, `∑ w = 1`) over `q`-query adaptive distinguisher families
`T : ρ → Y → OracleTree S Y Bool`, `E_G[(mixPrgAdv w T G)^2] ≤ (8 * q + 1) / |S|`. -/
theorem avgFun_mix_prgAdv_sq_le {ρ : Type*} [Fintype ρ] {w : ρ → ℝ}
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1)
    (T : ρ → Y → OracleTree S Y Bool) {q : ℕ} (hq : ∀ r y, (T r y).depth ≤ q) :
    avgFun (fun G => (mixPrgAdv w T G) ^ 2) ≤ (8 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by
  have hF_nn : (0 : ℝ) ≤ (Fintype.card (S → Y) : ℝ)⁻¹ := by positivity
  calc avgFun (fun G => (mixPrgAdv w T G) ^ 2)
      ≤ (Fintype.card (S → Y) : ℝ)⁻¹ *
          ∑ G : S → Y, ∑ r : ρ, w r * (prgAdv (T r) G) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun G _ =>
            sq_sum_mul_le_sum_mul_sq hw_nonneg hw_sum (fun r => prgAdv (T r) G))
          hF_nn
    _ = ∑ r : ρ, w r * avgFun (fun G => (prgAdv (T r) G) ^ 2) := by
        rw [Finset.sum_comm, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        unfold avgFun
        rw [← mul_sum]
        ring
    _ ≤ ∑ r : ρ, w r * ((8 * (q : ℝ) + 1) / (Fintype.card S : ℝ)) :=
        sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (avgFun_prgAdv_sq_le (T r) (hq r)) (hw_nonneg r)
    _ = (8 * (q : ℝ) + 1) / (Fintype.card S : ℝ) := by
        rw [← sum_mul, hw_sum, one_mul]

/-- **High-probability random-function PRG security for randomized distinguishers:** for any
`ε > 0` and finite distribution `w` over `q`-query adaptive distinguishers `T r`,
`Pr_G[|mixPrgAdv w T G| ≥ ε] ≤ (8 * q + 1) / (ε ^ 2 * |S|)`. -/
theorem prob_abs_mix_prgAdv_ge_le {ρ : Type*} [Fintype ρ] {w : ρ → ℝ}
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1)
    (T : ρ → Y → OracleTree S Y Bool) {q : ℕ} (hq : ∀ r y, (T r y).depth ≤ q)
    {ε : ℝ} (hε : 0 < ε) :
    probFun (fun G => ε ≤ |mixPrgAdv w T G|) ≤
      (8 * (q : ℝ) + 1) / (ε ^ 2 * (Fintype.card S : ℝ)) := by
  have h := probFun_abs_ge_le_of_avgFun_sq_le hε (avgFun_mix_prgAdv_sq_le hw_nonneg hw_sum T hq)
  rwa [div_div, mul_comm (Fintype.card S : ℝ)] at h

/-- Specialization of `prob_abs_mix_prgAdv_ge_le` for `|S| = 2 ^ n` and `q ≤ 2 ^ (n / 4)`:
`probFun (fun G => ε ≤ |mixPrgAdv w T G|) ≤ (9 * 2 ^ (n / 4)) / (ε ^ 2 * 2 ^ n)`. -/
theorem prob_abs_mix_prgAdv_ge_le_two_pow {ρ : Type*} [Fintype ρ] {w : ρ → ℝ}
    (hw_nonneg : ∀ r, 0 ≤ w r) (hw_sum : ∑ r, w r = 1)
    (T : ρ → Y → OracleTree S Y Bool) {n q : ℕ}
    (hcard : Fintype.card S = 2 ^ n) (hq_le : q ≤ 2 ^ (n / 4))
    (hq : ∀ r y, (T r y).depth ≤ q) {ε : ℝ} (hε : 0 < ε) :
    probFun (fun G => ε ≤ |mixPrgAdv w T G|) ≤
      (9 * (2 : ℝ) ^ (n / 4)) / (ε ^ 2 * (2 : ℝ) ^ n) := by
  have hbase := prob_abs_mix_prgAdv_ge_le hw_nonneg hw_sum T hq hε
  have hcast_card : (Fintype.card S : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hcard
  rw [hcast_card] at hbase
  have hq_real : (q : ℝ) ≤ (2 : ℝ) ^ (n / 4) := by exact_mod_cast hq_le
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (n / 4) := one_le_pow₀ (by norm_num)
  have hnum : 8 * (q : ℝ) + 1 ≤ 9 * (2 : ℝ) ^ (n / 4) := by linarith
  have hden : 0 ≤ ε ^ 2 * (2 : ℝ) ^ n := by positivity
  exact hbase.trans (div_le_div_of_nonneg_right hnum hden)

end RandomFunctionPRG

/-! ### Part B.4: Counterexample to the Preprint's Intermediate Lemma 1 Claim -/

section ZeroQueryCounterexample

/-- The `0`-query single-bit distinguisher `T y = .ret y` on `S = Fin N`, `Y = Bool`. -/
def zeroQueryDistinguisher (N : ℕ) : Bool → OracleTree (Fin N) Bool Bool :=
  fun y => .ret y

/-- Centered `± 1/2` sign value of a Boolean. -/
private noncomputable def boolSign (b : Bool) : ℝ :=
  if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private theorem boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

private theorem boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 / 4 := by
  cases b <;> norm_num [boolSign]

/-- Coordinate-flip involution on `Fin N → Bool`. -/
private def flipAt {N : ℕ} (s : Fin N) : (Fin N → Bool) ≃ (Fin N → Bool) where
  toFun G := Function.update G s (!G s)
  invFun G := Function.update G s (!G s)
  left_inv G := by
    funext x
    by_cases hxs : x = s
    · subst hxs; simp only [Function.update_self, Bool.not_not]
    · simp only [Function.update_of_ne hxs]
  right_inv G := by
    funext x
    by_cases hxs : x = s
    · subst hxs; simp only [Function.update_self, Bool.not_not]
    · simp only [Function.update_of_ne hxs]

/-- Exact centered-sum formula for `prgAdv (zeroQueryDistinguisher N) G`. -/
private theorem zeroQuery_prgAdv_eq {N : ℕ} [NeZero N] (G : Fin N → Bool) :
    prgAdv (zeroQueryDistinguisher N) G = (N : ℝ)⁻¹ * ∑ s : Fin N, boolSign (G s) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold prgAdv realAcceptProb idealAcceptProb zeroQueryDistinguisher
  simp only [OracleTree.eval_ret, Fintype.card_fin, Fintype.card_bool, Fintype.sum_bool,
    Bool.false_eq_true, ite_true, ite_false, add_zero, mul_one, Nat.cast_ofNat]
  have hhalf : (2 : ℝ)⁻¹ = (N : ℝ)⁻¹ * ∑ _s : Fin N, (1 / 2 : ℝ) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_ne]
  rw [hhalf, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  cases G s <;> norm_num [boolSign]

/-- If `f` is odd under flipping coordinate `s`, then `avgFun f = 0`. -/
private theorem avgFun_eq_zero_of_flipAt_neg {N : ℕ} (s : Fin N)
    {f : (Fin N → Bool) → ℝ} (hodd : ∀ G, f (flipAt s G) = -f G) :
    avgFun f = 0 := by
  unfold avgFun
  have hsum : ∑ G : Fin N → Bool, f G = ∑ G : Fin N → Bool, f (flipAt s G) :=
    (Equiv.sum_comp (flipAt s) f).symm
  have hneg : ∑ G : Fin N → Bool, f (flipAt s G) = -∑ G : Fin N → Bool, f G := by
    simp_rw [hodd, Finset.sum_neg_distrib]
  have hz : ∑ G : Fin N → Bool, f G = 0 := by linarith
  rw [hz, mul_zero]

/-- **Exact second moment of the `0`-query distinguisher:**
`E_G[(prgAdv (zeroQueryDistinguisher N) G)^2] = 1 / (4 * N)`. -/
theorem zeroQuery_avgFun_prgAdv_sq {N : ℕ} (hN : 1 ≤ N) :
    avgFun (fun G : Fin N → Bool => (prgAdv (zeroQueryDistinguisher N) G) ^ 2) =
      1 / (4 * (N : ℝ)) := by
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hF_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin N → Bool)
  have hpair : ∀ s₁ s₂ : Fin N,
      avgFun (fun G : Fin N → Bool => boolSign (G s₁) * boolSign (G s₂)) =
        if s₁ = s₂ then (1 / 4 : ℝ) else 0 := by
    intro s₁ s₂
    by_cases heq : s₁ = s₂
    · subst heq
      simp only [ite_true]
      unfold avgFun
      have hsq : ∀ G : Fin N → Bool, boolSign (G s₁) * boolSign (G s₁) = 1 / 4 := fun G => by
        rw [← sq, boolSign_sq]
      simp_rw [hsq, sum_const, card_univ, nsmul_eq_mul]
      field_simp [ne_of_gt hF_pos]
    · simp only [heq, ite_false]
      refine avgFun_eq_zero_of_flipAt_neg s₁ fun G => ?_
      simp only [flipAt, Equiv.coe_fn_mk, Function.update_self,
        Function.update_of_ne (Ne.symm heq), boolSign_not, neg_mul]
  have hexpand : avgFun (fun G : Fin N → Bool => (prgAdv (zeroQueryDistinguisher N) G) ^ 2) =
      (N : ℝ)⁻¹ * (N : ℝ)⁻¹ *
        ∑ s₁ : Fin N, ∑ s₂ : Fin N,
          avgFun (fun G : Fin N → Bool => boolSign (G s₁) * boolSign (G s₂)) := by
    unfold avgFun
    have hsq : ∀ G : Fin N → Bool, (prgAdv (zeroQueryDistinguisher N) G) ^ 2 =
        (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ s₁ : Fin N, ∑ s₂ : Fin N,
          boolSign (G s₁) * boolSign (G s₂) := fun G => by
      rw [zeroQuery_prgAdv_eq, mul_pow, sq, sq, Finset.sum_mul_sum]
    simp_rw [hsq]
    rw [← mul_sum]
    have hcomm : ∑ G : Fin N → Bool, ∑ s₁ : Fin N, ∑ s₂ : Fin N,
          boolSign (G s₁) * boolSign (G s₂) =
        ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ G : Fin N → Bool,
          boolSign (G s₁) * boolSign (G s₂) := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm]; simp_rw [← mul_sum]; ring
  rw [hexpand]
  simp_rw [hpair, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [ne_of_gt hN_pos]

/-- Four-factor correlation of independent centered `± 1/2` signs equals `1/16` if and only if
the four indices pair up, and `0` otherwise. -/
private theorem avgFun_boolSign_four {N : ℕ} (s₁ s₂ s₃ s₄ : Fin N) :
    avgFun (fun G : Fin N → Bool =>
        boolSign (G s₁) * boolSign (G s₂) * boolSign (G s₃) * boolSign (G s₄)) =
      if (s₁ = s₂ ∧ s₃ = s₄) ∨ (s₁ = s₃ ∧ s₂ = s₄) ∨ (s₁ = s₄ ∧ s₂ = s₃) then (1 / 16 : ℝ)
      else 0 := by
  have hF_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin N → Bool)
  have hconst_16 : ∀ (f : (Fin N → Bool) → ℝ), (∀ G, f G = 1 / 16) → avgFun f = 1 / 16 := by
    intro f hf
    unfold avgFun
    simp_rw [hf, sum_const, card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt hF_pos]
  by_cases hp : (s₁ = s₂ ∧ s₃ = s₄) ∨ (s₁ = s₃ ∧ s₂ = s₄) ∨ (s₁ = s₄ ∧ s₂ = s₃)
  · simp only [hp, ite_true]
    refine hconst_16 _ fun G => ?_
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := boolSign_sq (G s₁); have h2 := boolSign_sq (G s₃); nlinarith
    · have h1 := boolSign_sq (G s₁); have h2 := boolSign_sq (G s₂); nlinarith
    · have h1 := boolSign_sq (G s₁); have h2 := boolSign_sq (G s₂); nlinarith
  · simp only [hp, ite_false]
    push Not at hp
    have hodd : ∀ t : Fin N,
        ((if s₁ = t then 1 else 0) + (if s₂ = t then 1 else 0) +
          (if s₃ = t then 1 else 0) + (if s₄ = t then 1 else 0)) % 2 = 1 →
        avgFun (fun G : Fin N → Bool =>
          boolSign (G s₁) * boolSign (G s₂) * boolSign (G s₃) * boolSign (G s₄)) = 0 := by
      intro t ht
      refine avgFun_eq_zero_of_flipAt_neg t fun G => ?_
      have hf : ∀ s : Fin N,
          boolSign ((flipAt t G) s) = if s = t then -boolSign (G s) else boolSign (G s) := by
        intro s
        by_cases hst : s = t
        · subst hst; simp only [flipAt, Equiv.coe_fn_mk, Function.update_self, boolSign_not,
            ite_true]
        · simp only [flipAt, Equiv.coe_fn_mk, Function.update_of_ne hst, hst, ite_false]
      rw [hf s₁, hf s₂, hf s₃, hf s₄]
      split_ifs at ht ⊢ <;> ring
    by_cases h12 : s₁ = s₂
    · by_cases h13 : s₁ = s₃
      · exact hodd s₄ (by split_ifs <;> omega)
      · exact hodd s₃ (by split_ifs <;> omega)
    · by_cases h13 : s₁ = s₃
      · exact hodd s₂ (by split_ifs <;> omega)
      · by_cases h14 : s₁ = s₄
        · exact hodd s₂ (by split_ifs <;> omega)
        · exact hodd s₁ (by split_ifs <;> omega)

/-- Sum of the paired-index indicator over `(Fin N)^4` equals `N * (3 * N - 2) / 16`. -/
private theorem sum_four_pair_indicator (N : ℕ) :
    ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
      (if (s₁ = s₂ ∧ s₃ = s₄) ∨ (s₁ = s₃ ∧ s₂ = s₄) ∨ (s₁ = s₄ ∧ s₂ = s₃) then (1 / 16 : ℝ)
        else 0) =
      ((N : ℝ) * (3 * (N : ℝ) - 2)) / 16 := by
  have hie : ∀ s₁ s₂ s₃ s₄ : Fin N,
      (if (s₁ = s₂ ∧ s₃ = s₄) ∨ (s₁ = s₃ ∧ s₂ = s₄) ∨ (s₁ = s₄ ∧ s₂ = s₃) then (1 / 16 : ℝ)
        else 0) =
      (if s₁ = s₂ ∧ s₃ = s₄ then (1 / 16 : ℝ) else 0) +
        (if s₁ = s₃ ∧ s₂ = s₄ then (1 / 16 : ℝ) else 0) +
        (if s₁ = s₄ ∧ s₂ = s₃ then (1 / 16 : ℝ) else 0) -
        2 * (if s₁ = s₂ ∧ s₂ = s₃ ∧ s₃ = s₄ then (1 / 16 : ℝ) else 0) := by
    intro s₁ s₂ s₃ s₄
    (by_cases h12 : s₁ = s₂ <;> by_cases h13 : s₁ = s₃ <;> by_cases h14 : s₁ = s₄ <;>
      by_cases h23 : s₂ = s₃ <;> by_cases h24 : s₂ = s₄ <;> by_cases h34 : s₃ = s₄ <;>
      simp_all)
    norm_num
  have hsum1 : ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
      (if s₁ = s₂ ∧ s₃ = s₄ then (1 / 16 : ℝ) else 0) = (N : ℝ) ^ 2 / 16 := by
    have hinner : ∀ s₁ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
        (if s₁ = s₂ ∧ s₃ = s₄ then (1 / 16 : ℝ) else 0) =
        if s₁ = s₂ then (N : ℝ) / 16 else 0 := fun s₁ s₂ => by
      by_cases h12 : s₁ = s₂
      · simp only [h12, true_and, ite_true, Finset.sum_ite_eq, Finset.mem_univ, sum_const,
          card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      · simp only [h12, false_and, ite_false, sum_const_zero]
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum2 : ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
      (if s₁ = s₃ ∧ s₂ = s₄ then (1 / 16 : ℝ) else 0) = (N : ℝ) ^ 2 / 16 := by
    rw [← hsum1]
    refine sum_congr rfl fun s₁ _ => Finset.sum_comm
  have hsum3 : ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
      (if s₁ = s₄ ∧ s₂ = s₃ then (1 / 16 : ℝ) else 0) = (N : ℝ) ^ 2 / 16 := by
    rw [← hsum1]
    refine sum_congr rfl fun s₁ _ => ?_
    calc ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
            (if s₁ = s₄ ∧ s₂ = s₃ then (1 / 16 : ℝ) else 0)
        = ∑ s₂ : Fin N, ∑ s₄ : Fin N, ∑ s₃ : Fin N,
            (if s₁ = s₄ ∧ s₂ = s₃ then (1 / 16 : ℝ) else 0) :=
          sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ s₄ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N,
            (if s₁ = s₄ ∧ s₂ = s₃ then (1 / 16 : ℝ) else 0) := Finset.sum_comm
  have hsum4 : ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
      (if s₁ = s₂ ∧ s₂ = s₃ ∧ s₃ = s₄ then (1 / 16 : ℝ) else 0) = (N : ℝ) / 16 := by
    have h4 : ∀ s₁ s₂ s₃ : Fin N, ∑ s₄ : Fin N,
        (if s₁ = s₂ ∧ s₂ = s₃ ∧ s₃ = s₄ then (1 / 16 : ℝ) else 0) =
        if s₁ = s₂ ∧ s₂ = s₃ then (1 / 16 : ℝ) else 0 := fun s₁ s₂ s₃ => by
      by_cases h123 : s₁ = s₂ ∧ s₂ = s₃
      · simp only [h123.1, h123.2, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · have hnot : ∀ s₄ : Fin N, ¬(s₁ = s₂ ∧ s₂ = s₃ ∧ s₃ = s₄) := fun _ h =>
          h123 ⟨h.1, h.2.1⟩
        simp only [h123, ite_false, hnot, sum_const_zero]
    have h3 : ∀ s₁ s₂ : Fin N, ∑ s₃ : Fin N,
        (if s₁ = s₂ ∧ s₂ = s₃ then (1 / 16 : ℝ) else 0) =
        if s₁ = s₂ then (1 / 16 : ℝ) else 0 := fun s₁ s₂ => by
      by_cases h12 : s₁ = s₂
      · simp only [h12, true_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      · simp only [h12, false_and, ite_false, sum_const_zero]
    simp_rw [h4, h3, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hie, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← mul_sum]
  rw [hsum1, hsum2, hsum3, hsum4]
  ring

/-- **Exact fourth moment of the `0`-query distinguisher:**
`E_G[(prgAdv (zeroQueryDistinguisher N) G)^4] = (3 * N - 2) / (16 * N ^ 3)`. -/
theorem zeroQuery_avgFun_prgAdv_pow_four {N : ℕ} (hN : 1 ≤ N) :
    avgFun (fun G : Fin N → Bool => (prgAdv (zeroQueryDistinguisher N) G) ^ 4) =
      (3 * (N : ℝ) - 2) / (16 * (N : ℝ) ^ 3) := by
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hpow4 : ∀ G : Fin N → Bool, (prgAdv (zeroQueryDistinguisher N) G) ^ 4 =
      (N : ℝ)⁻¹ ^ 4 * ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
        boolSign (G s₁) * boolSign (G s₂) * boolSign (G s₃) * boolSign (G s₄) := by
    intro G
    rw [zeroQuery_prgAdv_eq, mul_pow]
    congr 1
    calc (∑ s : Fin N, boolSign (G s)) ^ 4
        = (∑ s : Fin N, boolSign (G s)) * ((∑ s : Fin N, boolSign (G s)) *
            ((∑ s : Fin N, boolSign (G s)) * (∑ s : Fin N, boolSign (G s)))) := by ring
      _ = ∑ s₁ : Fin N, boolSign (G s₁) *
            (∑ s₂ : Fin N, boolSign (G s₂) *
              (∑ s₃ : Fin N, boolSign (G s₃) * (∑ s₄ : Fin N, boolSign (G s₄)))) := by
          simp_rw [Finset.sum_mul]
      _ = ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
            boolSign (G s₁) * boolSign (G s₂) * boolSign (G s₃) * boolSign (G s₄) := by
          simp_rw [Finset.mul_sum, mul_assoc]
  have hexpand : avgFun (fun G : Fin N → Bool => (prgAdv (zeroQueryDistinguisher N) G) ^ 4) =
      (N : ℝ)⁻¹ ^ 4 *
        ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
          avgFun (fun G : Fin N → Bool =>
            boolSign (G s₁) * boolSign (G s₂) * boolSign (G s₃) * boolSign (G s₄)) := by
    unfold avgFun
    simp_rw [hpow4]
    rw [← mul_sum]
    have hcomm : ∑ G : Fin N → Bool, ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N,
          boolSign (G s₁) * boolSign (G s₂) * boolSign (G s₃) * boolSign (G s₄) =
        ∑ s₁ : Fin N, ∑ s₂ : Fin N, ∑ s₃ : Fin N, ∑ s₄ : Fin N, ∑ G : Fin N → Bool,
          boolSign (G s₁) * boolSign (G s₂) * boolSign (G s₃) * boolSign (G s₄) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm]
    simp_rw [← mul_sum]
    ring
  rw [hexpand]
  simp_rw [avgFun_boolSign_four]
  rw [sum_four_pair_indicator]
  field_simp [ne_of_gt hN_pos]

/-- Upper bound `E_G[(prgAdv (zeroQueryDistinguisher N) G)^4] ≤ 3 / (16 * N ^ 2)`. -/
theorem zeroQuery_avgFun_prgAdv_pow_four_le {N : ℕ} (hN : 1 ≤ N) :
    avgFun (fun G : Fin N → Bool => (prgAdv (zeroQueryDistinguisher N) G) ^ 4) ≤
      3 / (16 * (N : ℝ) ^ 2) := by
  rw [zeroQuery_avgFun_prgAdv_pow_four hN]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by cast_linarith [hN]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  cast_nlinarith [hN]

/-- Moment inequality `(E[f^2])^3 ≤ (E[|f|])^2 * E[f^4]` proved via two applications of
Cauchy–Schwarz. -/
theorem avgFun_sq_cube_le_avgFun_abs_sq_mul_avgFun_pow_four {S Y : Type*}
    [Fintype S] [DecidableEq S] [Fintype Y] (f : (S → Y) → ℝ) :
    (avgFun (fun G => (f G) ^ 2)) ^ 3 ≤
      (avgFun (fun G => |f G|)) ^ 2 * avgFun (fun G => (f G) ^ 4) := by
  have hcs1 : (∑ G : S → Y, (f G) ^ 2) ^ 2 ≤
      (∑ G : S → Y, |f G|) * (∑ G : S → Y, |f G| ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (S → Y)))
      (f := fun G => Real.sqrt |f G|) (g := fun G => Real.sqrt |f G| * |f G|)
    have hlhs : ∑ G : S → Y, Real.sqrt |f G| * (Real.sqrt |f G| * |f G|) =
        ∑ G : S → Y, (f G) ^ 2 := by
      refine sum_congr rfl fun G _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), ← sq, sq_abs]
    have hrhs1 : ∑ G : S → Y, (Real.sqrt |f G|) ^ 2 = ∑ G : S → Y, |f G| :=
      sum_congr rfl fun G _ => Real.sq_sqrt (abs_nonneg _)
    have hrhs2 : ∑ G : S → Y, (Real.sqrt |f G| * |f G|) ^ 2 = ∑ G : S → Y, |f G| ^ 3 := by
      refine sum_congr rfl fun G _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    rwa [hlhs, hrhs1, hrhs2] at h
  have hcs2 : (∑ G : S → Y, |f G| ^ 3) ^ 2 ≤
      (∑ G : S → Y, (f G) ^ 2) * (∑ G : S → Y, (f G) ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (S → Y)))
      (f := fun G => |f G|) (g := fun G => (f G) ^ 2)
    have hlhs : ∑ G : S → Y, |f G| * (f G) ^ 2 = ∑ G : S → Y, |f G| ^ 3 := by
      refine sum_congr rfl fun G _ => ?_
      rw [← sq_abs (f G)]; ring
    have hrhs1 : ∑ G : S → Y, |f G| ^ 2 = ∑ G : S → Y, (f G) ^ 2 :=
      sum_congr rfl fun G _ => sq_abs (f G)
    have hrhs2 : ∑ G : S → Y, ((f G) ^ 2) ^ 2 = ∑ G : S → Y, (f G) ^ 4 :=
      sum_congr rfl fun G _ => by ring
    rwa [hlhs, hrhs1, hrhs2] at h
  have hsum_nonneg : 0 ≤ ∑ G : S → Y, (f G) ^ 2 := sum_nonneg fun G _ => sq_nonneg _
  have hsum_cube : (∑ G : S → Y, (f G) ^ 2) ^ 3 ≤
      (∑ G : S → Y, |f G|) ^ 2 * (∑ G : S → Y, (f G) ^ 4) := by
    rcases eq_or_lt_of_le hsum_nonneg with hz | hpos
    · rw [← hz]
      have h0 : (0 : ℝ) ^ 3 = 0 := by norm_num
      rw [h0]
      exact mul_nonneg (sq_nonneg _) (sum_nonneg fun G _ => by positivity)
    · have h4 : ((∑ G : S → Y, (f G) ^ 2) ^ 2) ^ 2 ≤
          (∑ G : S → Y, |f G|) ^ 2 * ((∑ G : S → Y, (f G) ^ 2) * (∑ G : S → Y, (f G) ^ 4)) := by
        calc ((∑ G : S → Y, (f G) ^ 2) ^ 2) ^ 2
            ≤ ((∑ G : S → Y, |f G|) * (∑ G : S → Y, |f G| ^ 3)) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) hcs1 2
          _ = (∑ G : S → Y, |f G|) ^ 2 * (∑ G : S → Y, |f G| ^ 3) ^ 2 := mul_pow _ _ 2
          _ ≤ (∑ G : S → Y, |f G|) ^ 2 *
                ((∑ G : S → Y, (f G) ^ 2) * (∑ G : S → Y, (f G) ^ 4)) :=
              mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      have hfactor : (∑ G : S → Y, (f G) ^ 2) * (∑ G : S → Y, (f G) ^ 2) ^ 3 ≤
          (∑ G : S → Y, (f G) ^ 2) *
            ((∑ G : S → Y, |f G|) ^ 2 * (∑ G : S → Y, (f G) ^ 4)) := by
        linarith
      exact le_of_mul_le_mul_left hfactor hpos
  unfold avgFun
  have hinv3 : 0 ≤ (Fintype.card (S → Y) : ℝ)⁻¹ ^ 3 := by positivity
  calc ((Fintype.card (S → Y) : ℝ)⁻¹ * ∑ G : S → Y, (f G) ^ 2) ^ 3
      = (Fintype.card (S → Y) : ℝ)⁻¹ ^ 3 * (∑ G : S → Y, (f G) ^ 2) ^ 3 := mul_pow _ _ 3
    _ ≤ (Fintype.card (S → Y) : ℝ)⁻¹ ^ 3 *
          ((∑ G : S → Y, |f G|) ^ 2 * (∑ G : S → Y, (f G) ^ 4)) :=
        mul_le_mul_of_nonneg_left hsum_cube hinv3
    _ = ((Fintype.card (S → Y) : ℝ)⁻¹ * ∑ G : S → Y, |f G|) ^ 2 *
          ((Fintype.card (S → Y) : ℝ)⁻¹ * ∑ G : S → Y, (f G) ^ 4) := by ring

/-- **Counterexample lower bound for the `0`-query distinguisher:**
for every `1 ≤ N`, `1 / (2 * √(3 * N)) ≤ E_G[|prgAdv (zeroQueryDistinguisher N) G|]`. -/
theorem zeroQuery_avgFun_abs_prgAdv_ge {N : ℕ} (hN : 1 ≤ N) :
    1 / (2 * Real.sqrt (3 * (N : ℝ))) ≤
      avgFun (fun G : Fin N → Bool => |prgAdv (zeroQueryDistinguisher N) G|) := by
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h3N_pos : 0 < 3 * (N : ℝ) := by positivity
  have hmoment := avgFun_sq_cube_le_avgFun_abs_sq_mul_avgFun_pow_four
    (fun G : Fin N → Bool => prgAdv (zeroQueryDistinguisher N) G)
  rw [zeroQuery_avgFun_prgAdv_sq hN] at hmoment
  have h4 := zeroQuery_avgFun_prgAdv_pow_four_le hN
  have habs_nonneg :
      0 ≤ avgFun (fun G : Fin N → Bool => |prgAdv (zeroQueryDistinguisher N) G|) :=
    mul_nonneg (by positivity) (sum_nonneg fun G _ => abs_nonneg _)
  have hstep : (1 / (4 * (N : ℝ))) ^ 3 ≤
      (avgFun (fun G : Fin N → Bool => |prgAdv (zeroQueryDistinguisher N) G|)) ^ 2 *
        (3 / (16 * (N : ℝ) ^ 2)) :=
    hmoment.trans (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
  have hsq_le : (1 / (2 * Real.sqrt (3 * (N : ℝ)))) ^ 2 ≤
      (avgFun (fun G : Fin N → Bool => |prgAdv (zeroQueryDistinguisher N) G|)) ^ 2 := by
    have hlhs : (1 / (2 * Real.sqrt (3 * (N : ℝ)))) ^ 2 = 1 / (12 * (N : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt h3N_pos.le]; ring
    rw [hlhs]
    have hmul : 1 / (12 * (N : ℝ)) * (3 / (16 * (N : ℝ) ^ 2)) = (1 / (4 * (N : ℝ))) ^ 3 := by
      field_simp [ne_of_gt hN_pos]; ring
    exact le_of_mul_le_mul_right (hmul.symm ▸ hstep) (by positivity)
  nlinarith [show 0 ≤ 1 / (2 * Real.sqrt (3 * (N : ℝ))) by positivity]

/-- **Refutation of the preprint's intermediate Lemma 1 bound for all `n ≥ 8`:**
for `N = 2 ^ n` with `8 ≤ n`, the `0`-query distinguisher satisfies
`2 ^ (-(3 * n / 4)) < E_G[|prgAdv (zeroQueryDistinguisher (2 ^ n)) G|]`, refuting the claimed
intermediate inequality `E_G[|D(G)|] ≤ 2^{-3n/4}` in Lemma 1 of `arXiv:2608.14501v1`
(pp. 11–12). -/
theorem zeroQuery_refutes_three_quarters {n : ℕ} (hn : 8 ≤ n) :
    (2 : ℝ) ^ (-(3 * (n : ℝ) / 4)) <
      avgFun (fun G : Fin (2 ^ n) → Bool => |prgAdv (zeroQueryDistinguisher (2 ^ n)) G|) := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hge := zeroQuery_avgFun_abs_prgAdv_ge hN
  refine lt_of_lt_of_le ?_ hge
  have hpos_pow : 0 < (2 : ℝ) ^ (3 * (n : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have hsqrt_pos : 0 < Real.sqrt (3 * ((2 ^ n : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [Real.rpow_neg (by norm_num), ← one_div, one_div_lt_one_div hpos_pow (by positivity)]
  have hsq_lt : (2 * Real.sqrt (3 * ((2 ^ n : ℕ) : ℝ))) ^ 2 <
      ((2 : ℝ) ^ (3 * (n : ℝ) / 4)) ^ 2 := by
    have hlhs : (2 * Real.sqrt (3 * ((2 ^ n : ℕ) : ℝ))) ^ 2 = 12 * (2 : ℝ) ^ n := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat]; ring
    have hrhs : ((2 : ℝ) ^ (3 * (n : ℝ) / 4)) ^ 2 =
        (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 * (n : ℝ) / 4)) 2,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    rw [hlhs, hrhs, Real.rpow_natCast]
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
      have h4 : (4 : ℝ) ≤ (n : ℝ) / 2 := by cast_linarith [hn]
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h4
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    nlinarith
  nlinarith

/-- **Product-codomain marginalization for the `0`-query first-coordinate distinguisher:**
auxiliary coordinates `Y'` do not affect the distribution of `prgAdv`, so
`E_{G : Fin N → Bool × Y'}[|prgAdv (fun p => .ret p.1) G|]` equals
`E_{G : Fin N → Bool}[|prgAdv (zeroQueryDistinguisher N) G|]`. -/
theorem avgFun_abs_prgAdv_prod_fst {N : ℕ} (hN : 1 ≤ N) (Y' : Type*)
    [Fintype Y'] [Nonempty Y'] :
    avgFun (fun G : Fin N → Bool × Y' =>
        |prgAdv (fun p : Bool × Y' =>
          (OracleTree.ret p.1 : OracleTree (Fin N) (Bool × Y') Bool)) G|) =
      avgFun (fun G : Fin N → Bool => |prgAdv (zeroQueryDistinguisher N) G|) := by
  have : NeZero N := ⟨by omega⟩
  have hY'_ne : (Fintype.card Y' : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Y')
  have hFY'_ne : (Fintype.card (Fin N → Y') : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Fin N → Y')
  have hpoint : ∀ G : Fin N → Bool × Y',
      prgAdv (fun p : Bool × Y' =>
        (OracleTree.ret p.1 : OracleTree (Fin N) (Bool × Y') Bool)) G =
      prgAdv (zeroQueryDistinguisher N) (fun s => (G s).1) := by
    intro G
    unfold prgAdv realAcceptProb idealAcceptProb zeroQueryDistinguisher
    have hreal : ∀ s : Fin N,
        (if (OracleTree.ret (G s).1 : OracleTree (Fin N) (Bool × Y') Bool).eval G
          then (1 : ℝ) else 0) =
        if (OracleTree.ret (G s).1 : OracleTree (Fin N) Bool Bool).eval (fun t => (G t).1)
          then (1 : ℝ) else 0 := fun _ => rfl
    have hideal : ∀ p : Bool × Y',
        (if (OracleTree.ret p.1 : OracleTree (Fin N) (Bool × Y') Bool).eval G
          then (1 : ℝ) else 0) =
        if p.1 then (1 : ℝ) else 0 := fun _ => rfl
    have hideal0 : ∀ b : Bool,
        (if (OracleTree.ret b : OracleTree (Fin N) Bool Bool).eval (fun t => (G t).1)
          then (1 : ℝ) else 0) =
        if b then (1 : ℝ) else 0 := fun _ => rfl
    simp_rw [hreal, hideal, hideal0]
    congr 1
    rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type]
    have hconst : ∀ b : Bool,
        ∑ _y' : Y', (if b then (1 : ℝ) else 0) =
          (Fintype.card Y' : ℝ) * (if b then (1 : ℝ) else 0) :=
      fun b => by rw [sum_const, card_univ, nsmul_eq_mul]
    simp_rw [hconst, ← mul_sum]
    field_simp [hY'_ne]
  let e : (Fin N → Bool × Y') ≃ (Fin N → Bool) × (Fin N → Y') :=
    { toFun := fun G => (fun s => (G s).1, fun s => (G s).2)
      invFun := fun p s => (p.1 s, p.2 s)
      left_inv := fun G => funext fun s => Prod.mk.eta
      right_inv := fun _ => rfl }
  unfold avgFun
  have hcard : (Fintype.card (Fin N → Bool × Y') : ℝ) =
      (Fintype.card (Fin N → Bool) : ℝ) * (Fintype.card (Fin N → Y') : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hsum : ∑ G : Fin N → Bool × Y',
        |prgAdv (fun p : Bool × Y' =>
          (OracleTree.ret p.1 : OracleTree (Fin N) (Bool × Y') Bool)) G| =
      (Fintype.card (Fin N → Y') : ℝ) *
        ∑ G₁ : Fin N → Bool, |prgAdv (zeroQueryDistinguisher N) G₁| := by
    simp_rw [hpoint]
    have hcomp := (Equiv.sum_comp e.symm (fun G : Fin N → Bool × Y' =>
      |prgAdv (zeroQueryDistinguisher N) (fun s => (G s).1)|)).symm
    rw [hcomp, Fintype.sum_prod_type]
    have hinner : ∀ G₁ : Fin N → Bool,
        ∑ _G₂ : Fin N → Y', |prgAdv (zeroQueryDistinguisher N) G₁| =
          (Fintype.card (Fin N → Y') : ℝ) * |prgAdv (zeroQueryDistinguisher N) G₁| :=
      fun G₁ => by rw [sum_const, card_univ, nsmul_eq_mul]
    have hfun : ∀ (G₁ : Fin N → Bool) (G₂ : Fin N → Y'),
        |prgAdv (zeroQueryDistinguisher N) (fun s => (e.symm (G₁, G₂) s).1)| =
          |prgAdv (zeroQueryDistinguisher N) G₁| := fun _ _ => rfl
    simp_rw [hfun, hinner, ← mul_sum]
  rw [hcard, hsum, mul_inv]
  field_simp [hFY'_ne]

/-- The `0`-query first-bit distinguisher on `m`-bit strings (`0 < m`), returning `y ⟨0, hm⟩`. -/
def zeroQueryFirstBitDistinguisher (N m : ℕ) (hm : 0 < m) :
    (Fin m → Bool) → OracleTree (Fin N) (Fin m → Bool) Bool :=
  fun y => .ret (y ⟨0, hm⟩)

/-- Equivalence splitting an `m`-bit vector (`0 < m`) into its first bit and remaining `m - 1`
bits. -/
private def finBitEquivProd (m : ℕ) (hm : 0 < m) :
    (Fin m → Bool) ≃ Bool × (Fin (m - 1) → Bool) where
  toFun y := (y ⟨0, hm⟩, fun i => y ⟨i.val + 1, by omega⟩)
  invFun p j := if h : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
  left_inv y := funext fun j => by
    by_cases h : j.val = 0
    · simp only [h, dite_true]
      exact congrArg y (Fin.ext h.symm)
    · simp only [h, dite_false]
      exact congrArg y (Fin.ext (by dsimp only; omega))
  right_inv p := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [dite_true]
    · have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
      simp only [hne, dite_false]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

/-- **Bit-vector marginalization for the `0`-query first-bit distinguisher:** for any `1 ≤ N` and
`0 < m`, `E_{G : Fin N → (Fin m → Bool)}[|prgAdv (zeroQueryFirstBitDistinguisher N m hm) G|]`
equals `E_{G : Fin N → Bool}[|prgAdv (zeroQueryDistinguisher N) G|]`. -/
theorem zeroQueryFirstBit_avgFun_abs_eq {N m : ℕ} (hN : 1 ≤ N) (hm : 0 < m) :
    avgFun (fun G : Fin N → (Fin m → Bool) =>
        |prgAdv (zeroQueryFirstBitDistinguisher N m hm) G|) =
      avgFun (fun G : Fin N → Bool => |prgAdv (zeroQueryDistinguisher N) G|) := by
  have : NeZero N := ⟨by omega⟩
  let eY := finBitEquivProd m hm
  let eF : (Fin N → (Fin m → Bool)) ≃ (Fin N → Bool × (Fin (m - 1) → Bool)) :=
    Equiv.arrowCongr (Equiv.refl (Fin N)) eY
  have hpoint : ∀ G : Fin N → (Fin m → Bool),
      prgAdv (zeroQueryFirstBitDistinguisher N m hm) G =
        prgAdv (fun p : Bool × (Fin (m - 1) → Bool) =>
          (OracleTree.ret p.1 : OracleTree (Fin N) (Bool × (Fin (m - 1) → Bool)) Bool))
          (eF G) := by
    intro G
    unfold prgAdv realAcceptProb idealAcceptProb zeroQueryFirstBitDistinguisher
    dsimp only [OracleTree.eval]
    congr 1
    rw [Fintype.card_congr eY]
    congr 1
    exact Equiv.sum_comp eY (fun p : Bool × (Fin (m - 1) → Bool) =>
      if p.1 then (1 : ℝ) else 0)
  have havg : avgFun (fun G : Fin N → (Fin m → Bool) =>
        |prgAdv (zeroQueryFirstBitDistinguisher N m hm) G|) =
      avgFun (fun G : Fin N → Bool × (Fin (m - 1) → Bool) =>
        |prgAdv (fun p : Bool × (Fin (m - 1) → Bool) =>
          (OracleTree.ret p.1 : OracleTree (Fin N) (Bool × (Fin (m - 1) → Bool)) Bool)) G|) := by
    unfold avgFun
    rw [Fintype.card_congr eF]
    congr 1
    simp_rw [hpoint]
    exact Equiv.sum_comp eF (fun G : Fin N → Bool × (Fin (m - 1) → Bool) =>
      |prgAdv (fun p : Bool × (Fin (m - 1) → Bool) =>
        (OracleTree.ret p.1 : OracleTree (Fin N) (Bool × (Fin (m - 1) → Bool)) Bool)) G|)
  exact havg.trans (avgFun_abs_prgAdv_prod_fst hN (Fin (m - 1) → Bool))

/-- **Length-expanding refutation of the preprint's intermediate Lemma 1 bound for all `n ≥ 8`:**
for any stretch `r : ℕ` and `8 ≤ n`, the `0`-query first-bit distinguisher on
`G : Fin (2 ^ n) → (Fin (n + r) → Bool)` satisfies
`2 ^ (-(3 * n / 4)) < E_G[|prgAdv (zeroQueryFirstBitDistinguisher (2 ^ n) (n + r) _) G|]`. -/
theorem zeroQueryFirstBit_refutes_three_quarters {n r : ℕ} (hn : 8 ≤ n) :
    (2 : ℝ) ^ (-(3 * (n : ℝ) / 4)) <
      avgFun (fun G : Fin (2 ^ n) → (Fin (n + r) → Bool) =>
        |prgAdv (zeroQueryFirstBitDistinguisher (2 ^ n) (n + r) (by omega)) G|) := by
  rw [zeroQueryFirstBit_avgFun_abs_eq (Nat.one_le_pow n 2 (by norm_num)) (by omega)]
  exact zeroQuery_refutes_three_quarters hn

end ZeroQueryCounterexample

end Cslib.Probability.RandomThresholdDistinguisher
