/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Potential
public import CslibFrontier.Foundations.Data.BitString.List.Vote
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Probability.PMF
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Concentration
import CslibFrontier.Probability.BitString.List.Vote
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PPT
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Progress, soft-weight sampling, and sampled decisions for hard-core boosting

We average the scalar potential inequalities over a finite source, implement the clipped dyadic
soft weights with saturating natural arithmetic, and construct the sampled density and majority
decision tests for the uniform hard-core boosting loop.

A predictor with weighted correlation at least `γ` decreases the average potential by `γδ / 2`
when the weight density is at least `δ`. Moving the threshold costs slightly less than
`δ + γδ / 2` under the loop guards, yielding amortized progress of at least `γδ² / 8` per round.
`sampleWeight` draws a fresh exact weight coin without real arithmetic or rejection sampling, and
`testShift` / `testMajority` decide threshold shifts and early stopping with error at most `2⁻ᵏ`.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.Boosting.density`: source-averaged soft weight.
* `Cslib.Crypto.Pseudoentropy.Boosting.averagePotential`: source-averaged scalar potential.
* `Cslib.Crypto.Pseudoentropy.Boosting.weightNumerator`: clipped dyadic weights using naturals.
* `Cslib.Crypto.Pseudoentropy.Boosting.sampleWeight`: a fresh exact weight coin.
* `Cslib.Crypto.Pseudoentropy.Boosting.testShift`,
  `Cslib.Crypto.Pseudoentropy.Boosting.testMajority`: rational tests of soft density and
  raw-margin error.

## Main results

* `Cslib.Crypto.Pseudoentropy.Boosting.step_progress`: amortized progress of one valid round.
* `Cslib.Crypto.Pseudoentropy.Boosting.dense_margin_of_iterations`: a dense-set guarantee at the
  finite clock boundary, including equality.
* `Cslib.Crypto.Pseudoentropy.Boosting.clock_sufficient`: a polynomial clock from inverse bounds.
* `Cslib.Crypto.Pseudoentropy.Boosting.eval_sampleWeight_true`: exact agreement with the weight.
* `Cslib.Crypto.Pseudoentropy.Boosting.sampleWeight_density_deviation`: density concentration.
* `Cslib.Crypto.Pseudoentropy.Boosting.isPolyTime_weightNumerator`,
  `Cslib.Crypto.Pseudoentropy.Boosting.isPPTOn_sampleWeight`: strict computational certificates.
* `Cslib.Crypto.Pseudoentropy.Boosting.testShift_weights_sound`,
  `Cslib.Crypto.Pseudoentropy.Boosting.testMajority_source_sound`: guards for the boosting loop.
* `Cslib.Crypto.Pseudoentropy.Boosting.isPPTOn_testShift`,
  `Cslib.Crypto.Pseudoentropy.Boosting.isPPTOn_testMajority`: strict computational certificates.

## References

[Holenstein2005], Section 2.2, Figures 1–2, Claims 2.6–2.8 and 2.10–2.13, and Lemma 2.14.
Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`, with
arbitrary finite sources, soft dense sets, and typed tidy-machine certificates.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.Boosting

open Cslib.Probability.PMF

variable {α : Type*} [Fintype α]

/-- The total mass of the soft weights under the source distribution. -/
def density (source : PMF α) (rate : ℝ) (margin : α → ℝ) : ℝ :=
  ∑ x, (source x).toReal * weight rate (margin x)

/-- The expected potential of an example drawn from the source. -/
noncomputable def averagePotential (source : PMF α) (rate : ℝ) (margin : α → ℝ) : ℝ :=
  ∑ x, (source x).toReal * potential rate (margin x)

/-- Soft weights have density between zero and one. -/
theorem density_mem_Icc (source : PMF α) (rate : ℝ) (margin : α → ℝ) :
    density source rate margin ∈ Set.Icc 0 1 := by
  exact ⟨Finset.sum_nonneg (fun x _ =>
    mul_nonneg ENNReal.toReal_nonneg (weight_mem_Icc rate (margin x)).1),
    sum_mul_le source _ 1 (fun x => (weight_mem_Icc rate (margin x)).2)⟩

/-- Decreasing every margin cannot decrease the density. -/
theorem density_antitone (source : PMF α) {rate : ℝ} (hrate : 0 ≤ rate)
    {margin margin' : α → ℝ} (hmargin : ∀ x, margin' x ≤ margin x) :
    density source rate margin ≤ density source rate margin' :=
  Finset.sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_left (weight_antitone hrate (hmargin x)) ENNReal.toReal_nonneg)

/-- Increasing the threshold restores the density present before the preceding vote.
Together with the no-shift guard, this proves the density invariant of Claim 2.7. -/
theorem density_vote_shift_ge (source : PMF α) {rate : ℝ} (hrate : 0 ≤ rate)
    (margin step : α → ℝ) (hstep : ∀ x, step x ≤ 1) :
    density source rate margin ≤ density source rate (fun x => margin x + step x - 1) :=
  density_antitone source hrate (fun x => by linarith [hstep x])

/-- Before any votes, all examples have full weight. -/
@[simp] theorem density_zero (source : PMF α) (rate : ℝ) :
    density source rate (fun _ => 0) = 1 := by
  simp [density, weight, sum_toReal]

/-- The initial average potential is the area of the triangular weight curve. -/
@[simp] theorem averagePotential_zero (source : PMF α) (rate : ℝ) :
    averagePotential source rate (fun _ => 0) = 1 / (2 * rate) := by
  simp [averagePotential, potential, ← Finset.sum_mul, sum_toReal]

/-- Bounded signed votes cost at most their negative weighted correlation plus `rate / 2`. -/
theorem averagePotential_add_le (source : PMF α) {rate : ℝ} (hrate : 0 < rate)
    (margin step : α → ℝ) (hstep : ∀ x, |step x| ≤ 1) :
    averagePotential source rate (fun x => margin x + step x) ≤
      averagePotential source rate margin -
        (∑ x, (source x).toReal * (weight rate (margin x) * step x)) + rate / 2 := by
  have hpoint (x : α) : potential rate (margin x + step x) ≤
      potential rate (margin x) - weight rate (margin x) * step x + rate / 2 := by
    have hsq : step x ^ 2 ≤ 1 := by
      obtain ⟨hlower, hupper⟩ := abs_le.mp (hstep x)
      nlinarith
    have h := potential_le_quadratic hrate (margin x) (margin x + step x)
    simp only [add_sub_cancel_left] at h
    linarith [mul_le_mul_of_nonneg_left hsq hrate.le]
  simpa only [one_mul, mul_sub, Finset.sum_sub_distrib, averagePotential, add_comm] using
    sum_le_affine source (a := rate / 2) (b := 1)
      (bound := fun x => potential rate (margin x) - weight rate (margin x) * step x)
      (fun x => by simpa only [one_mul, add_comm] using hpoint x)

/-- A predictor with correlation `γ` on a `δ`-dense measure gives the decrease in Claim 2.10.
The correlation hypothesis is unnormalized, so it remains meaningful without division by density. -/
theorem add_predictor_progress (source : PMF α) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (margin step : α → ℝ) (hstep : ∀ x, |step x| ≤ 1)
    (hdensity : δ ≤ density source (γ * δ) margin)
    (hcorrelation : γ * density source (γ * δ) margin ≤
      ∑ x, (source x).toReal * (weight (γ * δ) (margin x) * step x)) :
    averagePotential source (γ * δ) (fun x => margin x + step x) ≤
      averagePotential source (γ * δ) margin - γ * δ / 2 := by
  have h := averagePotential_add_le source (mul_pos hγ hδ) margin step hstep
  linarith [mul_le_mul_of_nonneg_left hdensity hγ.le]

/-- Moving the threshold by one has no quadratic cost on examples already below it. -/
theorem averagePotential_shift_le (source : PMF α) {rate : ℝ} (hrate : 0 < rate)
    (margin : α → ℝ) :
    averagePotential source rate (fun x => margin x - 1) ≤
      averagePotential source rate margin + density source rate margin +
        (1 - (source.toOuterMeasure {x | margin x ≤ 0}).toReal) * rate / 2 := by
  classical
  let below (x : α) : ℝ := if margin x ≤ 0 then 1 else 0
  have hbelow : (∑ x, (source x).toReal * below x) =
      (source.toOuterMeasure {x | margin x ≤ 0}).toReal := by
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum
      (fun x _ => by by_cases hx : margin x ≤ 0 <;> simp [hx, source.apply_ne_top])]
    simp [below, Set.indicator_apply, apply_ite]
  have hpoint (x : α) : potential rate (margin x - 1) ≤
      potential rate (margin x) + weight rate (margin x) + (1 - below x) * rate / 2 := by
    by_cases hx : margin x ≤ 0
    · simp [below, hx, potential_sub_one_of_nonpos rate hx, weight_of_nonpos hrate.le hx]
    · simpa [below, hx] using potential_sub_one_le hrate (margin x)
  simpa only [mul_add, mul_div_assoc, ← mul_assoc, mul_sub, mul_one, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_sub_distrib, sum_toReal, hbelow, averagePotential, density] using
    Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      mul_le_mul_of_nonneg_left (hpoint x) (ENNReal.toReal_nonneg (a := source x))

/-- The threshold guard and the failure of the stopping test give the cost in Claim 2.11. -/
theorem shift_progress (source : PMF α) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (margin : α → ℝ)
    (hguard : density source (γ * δ) margin ≤ δ * (1 + γ * δ / 16))
    (hbelow : 3 * δ / 8 ≤ (source.toOuterMeasure {x | margin x ≤ 0}).toReal) :
    averagePotential source (γ * δ) (fun x => margin x - 1) ≤
      averagePotential source (γ * δ) margin + δ + γ * δ / 2 - γ * δ ^ 2 / 8 := by
  have h := averagePotential_shift_le source (mul_pos hγ hδ) margin
  nlinarith [mul_le_mul_of_nonneg_right hbelow (mul_pos hγ hδ).le]

/-- One loop iteration decreases the potential after charging `δ` for an optional threshold
increase. The guard allows either decision when the estimates' tolerance intervals overlap. -/
theorem step_progress (source : PMF α) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (margin step : α → ℝ) (hstep : ∀ x, |step x| ≤ 1) (shift : Bool)
    (hguard : shift = true → density source (γ * δ) margin ≤ δ * (1 + γ * δ / 16))
    (hbelow : shift = true → 3 * δ / 8 ≤
      (source.toOuterMeasure {x | margin x ≤ 0}).toReal)
    (hdensity : δ ≤ density source (γ * δ) (fun x => margin x - if shift then 1 else 0))
    (hcorrelation : γ * density source (γ * δ) (fun x => margin x - if shift then 1 else 0) ≤
      ∑ x, (source x).toReal *
        (weight (γ * δ) (margin x - if shift then 1 else 0) * step x)) :
    averagePotential source (γ * δ) (fun x => margin x - (if shift then 1 else 0) + step x) ≤
      averagePotential source (γ * δ) margin + (if shift then δ else 0) - γ * δ ^ 2 / 8 := by
  have h := add_predictor_progress source hγ hδ _ step hstep hdensity hcorrelation
  cases shift
  · simp only [Bool.false_eq_true, ite_false, sub_zero, add_zero] at h ⊢
    nlinarith [mul_nonneg (mul_pos hγ hδ).le (sub_nonneg.mpr hδone)]
  · have hshift := shift_progress source hγ hδ margin (hguard rfl) (hbelow rfl)
    simp only [↓reduceIte] at h ⊢
    linarith

/-- A low potential forces a large signed margin on every dense soft set. This form of
Claim 2.13 uses soft sets and arbitrary finite sources, avoiding any rounding of set sizes. -/
theorem dense_margin_lower_bound (source : PMF α) {rate : ℝ} (hrate : 0 < rate)
    (margin : α → ℝ) (threshold : ℝ) (softSet : α → ℝ)
    (hsoftSet : ∀ x, softSet x ∈ Set.Icc 0 1) :
    (∑ x, (source x).toReal * softSet x) * (1 / (2 * rate) + threshold) ≤
      (∑ x, (source x).toReal * (softSet x * margin x)) +
        averagePotential source rate (fun x => margin x - threshold) := by
  have hpoint (x : α) : softSet x * (1 / (2 * rate) + threshold) ≤
      softSet x * margin x + potential rate (margin x - threshold) := by
    nlinarith [mul_le_mul_of_nonneg_left
      (potential_lower_bound hrate (margin x - threshold)) (hsoftSet x).1,
      mul_le_mul_of_nonneg_right (hsoftSet x).2 (potential_nonneg hrate (margin x - threshold))]
  simpa only [averagePotential, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
    using Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      mul_le_mul_of_nonneg_left (hpoint x) (ENNReal.toReal_nonneg (a := source x))

/-- Once the accumulated decrease pays for the initial potential, every `δ`-dense soft set
has average signed margin at least that decrease. At `steps` rounds with decrease `γδ² / 8`,
this gives average correctness at least `1 / 2 + γδ² / 16`, sufficient for the stopping test.
Unlike a strict negativity argument, this includes an exact equality at the clock boundary. -/
theorem dense_margin_of_budget (source : PMF α) {rate δ threshold budget : ℝ}
    (hrate : 0 < rate) (hthreshold : 0 ≤ threshold) (margin softSet : α → ℝ)
    (hsoftSet : ∀ x, softSet x ∈ Set.Icc 0 1)
    (hdensity : δ ≤ ∑ x, (source x).toReal * softSet x)
    (hbudget : 1 / (2 * rate) ≤ budget)
    (hprogress : averagePotential source rate (fun x => margin x - threshold) ≤
      1 / (2 * rate) + δ * threshold - budget) :
    (∑ x, (source x).toReal * softSet x) * budget ≤
      ∑ x, (source x).toReal * (softSet x * margin x) := by
  have hlower := dense_margin_lower_bound source hrate margin threshold softSet hsoftSet
  have hmass := sum_mul_le source softSet 1 (fun x => (hsoftSet x).2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hmass) (sub_nonneg.mpr hbudget),
    mul_le_mul_of_nonneg_right hdensity hthreshold]

/-- A clocked sequence of valid progress steps has a positive average margin on every dense
soft set. The hypotheses describe the analysis of a run; they do not assume that its choices
or stopping tests have already been implemented efficiently.

The clock condition is `steps * γ² * δ³ ≥ 4`. For positive integer inverse bounds, a sufficient
clock is `4 * inverseGamma² * inverseDelta³` when `γ ≥ 1 / inverseGamma` and `δ ≥ 1 / inverseDelta`.
At the clock boundary the average correctness over the predictors is at least
`1 / 2 + γδ² / 16`, once signed vote counts are divided by the number of steps. -/
theorem dense_margin_of_iterations (source : PMF α) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (margin : ℕ → α → ℝ) (threshold : ℕ → ℝ) (steps : ℕ)
    (hmargin : margin 0 = fun _ => 0) (hthreshold : threshold 0 = 0)
    (hthreshold_nonneg : 0 ≤ threshold steps)
    (hstep : ∀ i < steps,
      averagePotential source (γ * δ) (fun x => margin (i + 1) x - threshold (i + 1)) ≤
        averagePotential source (γ * δ) (fun x => margin i x - threshold i) +
          δ * (threshold (i + 1) - threshold i) - γ * δ ^ 2 / 8)
    (hclock : 4 ≤ steps * γ ^ 2 * δ ^ 3) (softSet : α → ℝ)
    (hsoftSet : ∀ x, softSet x ∈ Set.Icc 0 1)
    (hdensity : δ ≤ ∑ x, (source x).toReal * softSet x) :
    (∑ x, (source x).toReal * softSet x) * (steps * (γ * δ ^ 2 / 8)) ≤
      ∑ x, (source x).toReal * (softSet x * margin steps x) := by
  have hrate := mul_pos hγ hδ
  have hprogress (i : ℕ) (hi : i ≤ steps) :
      averagePotential source (γ * δ) (fun x => margin i x - threshold i) ≤
        1 / (2 * (γ * δ)) + δ * threshold i - i * (γ * δ ^ 2 / 8) := by
    induction i with
    | zero => simp [hmargin, hthreshold]
    | succ i ih =>
      have hprev := ih (by lia)
      have hnext := hstep i (by lia)
      cast_linarith
  apply dense_margin_of_budget source hrate hthreshold_nonneg (margin steps) softSet
    hsoftSet hdensity ?_ (hprogress steps le_rfl)
  apply (div_le_iff₀ (by positivity : 0 < 2 * (γ * δ))).mpr
  nlinarith

/-- Integer upper bounds on the inverse advantage and density give a polynomial round count. -/
theorem clock_sufficient (inverseGamma inverseDelta : ℕ) {γ δ : ℝ}
    (hγ : 1 ≤ inverseGamma * γ) (hδ : 1 ≤ inverseDelta * δ) :
    4 ≤ (4 * inverseGamma ^ 2 * inverseDelta ^ 3 : ℕ) * γ ^ 2 * δ ^ 3 := by
  calc (4 : ℝ) ≤ 4 * ((inverseGamma * γ) ^ 2 * (inverseDelta * δ) ^ 3) := by
        linarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ hγ (n := 2))
          (one_le_pow₀ hδ (n := 3))]
    _ = _ := by push_cast; ring

end Cslib.Crypto.Pseudoentropy.Boosting

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.Boosting

open ProbComp Probability BitString Turing.MultiTapeTM

/-- The numerator of a clipped linear weight, computed entirely with natural numbers.
The excess of correct over incorrect votes is `2 * votes.count truth - votes.length` in
integer arithmetic; the inner natural subtraction keeps only its excess over the threshold. -/
def weightNumerator (denominator rateNumerator threshold : ℕ)
    (votes : List Bool) (truth : Bool) : ℕ :=
  denominator - rateNumerator * (2 * votes.count truth - (votes.length + threshold))

/-- Every generated numerator is within its denominator, including malformed parameter choices. -/
theorem weightNumerator_le (denominator rateNumerator threshold : ℕ)
    (votes : List Bool) (truth : Bool) :
    weightNumerator denominator rateNumerator threshold votes truth ≤ denominator :=
  Nat.sub_le _ _

/-- Saturating natural arithmetic exactly implements the clipped real-valued weight curve. -/
theorem weightNumerator_div (denominator rateNumerator threshold : ℕ)
    (hdenominator : 0 < denominator) (votes : List Bool) (truth : Bool) :
    (weightNumerator denominator rateNumerator threshold votes truth : ℝ) / denominator =
      weight (rateNumerator / denominator) (listVoteMargin votes truth - threshold) := by
  unfold listVoteMargin
  have hd : (0 : ℝ) < denominator := by exact_mod_cast hdenominator
  by_cases hlow : 2 * votes.count truth ≤ votes.length + threshold
  · have hm : 2 * (votes.count truth : ℝ) - votes.length - threshold ≤ 0 := by cast_linarith
    rw [weight_of_nonpos (by positivity) hm]
    simp [weightNumerator, Nat.sub_eq_zero_of_le hlow, hdenominator.ne']
  · let excess := 2 * votes.count truth - (votes.length + threshold)
    have hexcess : (excess : ℝ) =
        2 * (votes.count truth : ℝ) - votes.length - threshold := by
      dsimp only [excess]
      rw [Nat.cast_sub (by lia)]
      push_cast
      ring
    change (↑(denominator - rateNumerator * excess) : ℝ) / denominator = _
    rw [← hexcess, weight]
    have hnonneg : 0 ≤ (rateNumerator : ℝ) / denominator * excess := by positivity
    rw [min_eq_right (max_le (by norm_num) (by linarith))]
    by_cases hcap : rateNumerator * excess ≤ denominator
    · have hratio : 0 ≤ 1 - (rateNumerator : ℝ) / denominator * excess := by
        rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hd]
        cast_linarith
      rw [max_eq_right hratio, Nat.cast_sub hcap, Nat.cast_mul]
      field_simp
    · have hratio : 1 - (rateNumerator : ℝ) / denominator * excess ≤ 0 := by
        rw [sub_nonpos, div_mul_eq_mul_div, one_le_div hd]
        cast_linarith [show denominator ≤ rateNumerator * excess by lia]
      rw [max_eq_left hratio, Nat.sub_eq_zero_of_le (by lia)]
      simp

/-- The weight's natural numerator is polynomial time in its complete encoded input. -/
@[fun_prop] theorem isPolyTime_weightNumerator {α : Type} {input : α ↪ List Bool}
    {denominator rateNumerator threshold : α → ℕ} {votes : α → List Bool} {truth : α → Bool}
    (hdenominator : ComputableInPolyTime denominator input encUnary)
    (hrate : ComputableInPolyTime rateNumerator input encUnary)
    (hthreshold : ComputableInPolyTime threshold input encUnary)
    (hvotes : ComputableInPolyTime votes input encBits)
    (htruth : ComputableInPolyTime truth input encBool) :
    ComputableInPolyTime
      (fun a => weightNumerator (denominator a) (rateNumerator a) (threshold a) (votes a) (truth a))
      input encUnary := by
  unfold weightNumerator
  fun_prop

/-- Sample a fresh membership coin with the soft weight of this vote word. -/
noncomputable def sampleWeight (bound rateNumerator threshold : ℕ)
    (votes : List Bool) (truth : Bool) :
    ProbComp Bool :=
  sampleDyadicCoin bound (weightNumerator (dyadicSize bound) rateNumerator threshold votes truth)

/-- The program's acceptance probability is exactly the soft weight used in the potential proof. -/
theorem eval_sampleWeight_true (bound rateNumerator threshold : ℕ)
    (votes : List Bool) (truth : Bool) :
    (ProbComp.eval (sampleWeight bound rateNumerator threshold votes truth) true).toReal =
      weight (rateNumerator / dyadicSize bound) (listVoteMargin votes truth - threshold) := by
  rw [sampleWeight, eval_sampleDyadicCoin_true_toReal,
    Nat.min_eq_right (weightNumerator_le _ _ _ _ _)]
  exact weightNumerator_div _ _ _ (dyadicSize_pos bound) votes truth

/-- Sampling a source example and then its weight coin accepts with exactly the soft density. -/
theorem sampleWeight_density {α : Type*} [Fintype α] (source : PMF α)
    (bound rateNumerator threshold : ℕ) (votes : α → List Bool) (truth : α → Bool) :
    ((source.bind (fun x => ProbComp.eval
      (sampleWeight bound rateNumerator threshold (votes x) (truth x)))) true).toReal =
      density source (rateNumerator / dyadicSize bound)
        (fun x => listVoteMargin (votes x) (truth x) - threshold) := by
  rw [Cslib.Probability.PMF.bind_apply_toReal]
  simp only [eval_sampleWeight_true, density]

/-- Repeated source examples and fresh weight coins estimate the soft density. The executable
counter uses natural numbers; the empirical fraction occurs only in its specification. -/
theorem sampleWeight_density_deviation {α : Type} [Fintype α] (source : ProbComp α)
    (bound rateNumerator threshold : ℕ) (votes : α → List Bool) (truth : α → Bool)
    (count : ℕ) (hcount : 0 < count) {ε : ℝ} (hε : 0 ≤ ε) :
    ((ProbComp.eval (OracleComp.countTrue count (source >>= fun x =>
      sampleWeight bound rateNumerator threshold (votes x) (truth x)))).toOuterMeasure
        {successes | ε ≤ |(successes : ℝ) / count -
          density (ProbComp.eval source) (rateNumerator / dyadicSize bound)
            (fun x => listVoteMargin (votes x) (truth x) - threshold)|}).toReal ≤
      2 * Real.exp (-2 * count * ε ^ 2) := by
  simpa only [ProbComp.eval_bind, sampleWeight_density] using
    ProbComp.countTrue_average_deviation count hcount
      (source >>= fun x => sampleWeight bound rateNumerator threshold (votes x) (truth x)) hε

/-- Runtime-dependent parameters, votes, and labels compose to a uniform strict PPT sampler. -/
theorem isPPTOn_sampleWeight {α : Type} {input : α ↪ List Bool}
    {bound rateNumerator threshold : α → ℕ} {votes : α → List Bool} {truth : α → Bool}
    (hbound : ComputableInPolyTime bound input encUnary)
    (hrate : ComputableInPolyTime rateNumerator input encUnary)
    (hthreshold : ComputableInPolyTime threshold input encUnary)
    (hvotes : ComputableInPolyTime votes input encBits)
    (htruth : ComputableInPolyTime truth input encBool) :
    IsPPTOn input encBool (fun a =>
      sampleWeight (bound a) (rateNumerator a) (threshold a) (votes a) (truth a)) :=
  isPPTOn_sampleDyadicCoin hbound
    (isPolyTime_weightNumerator (ComputableInPolyTime.unary_dyadicSize.comp hbound)
      hrate hthreshold hvotes htruth)

attribute [program_certificate] isPPTOn_sampleWeight

end Cslib.Crypto.Pseudoentropy.Boosting

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.Boosting

open Probability BitString Turing.MultiTapeTM

/-- Test whether the soft density is small enough to raise the vote threshold. With density
parameter `δ` and weight rate `η`, the comparison threshold is `δ (1 + η / 32)`. -/
def testShift (confidence inverseTolerance densityNumerator densityDenominator
    rateNumerator rateDenominator : ℕ) (trial : ProbComp Bool) : ProbComp Bool :=
  OracleComp.testProbabilityLT ((confidence + 1) * inverseTolerance ^ 2)
    (densityNumerator * (32 * rateDenominator + rateNumerator))
    (32 * densityDenominator * rateDenominator) trial

/-- Test whether the nonpositive-margin probability is small enough to return the majority
predictor. The threshold `13δ / 32` lies midway between `3δ / 8` and `7δ / 16`. -/
def testMajority (confidence inverseTolerance densityNumerator densityDenominator : ℕ)
    (trial : ProbComp Bool) : ProbComp Bool :=
  OracleComp.testProbabilityLT ((confidence + 1) * inverseTolerance ^ 2)
    (13 * densityNumerator) (32 * densityDenominator) trial

/-- The sampled shift decision satisfies the density guards from Figure 2. Substituting
`rate = γδ` gives the upper guard `δ (1 + γδ / 16)` used by `step_progress`. -/
theorem testShift_sound (confidence inverseTolerance densityNumerator densityDenominator
    rateNumerator rateDenominator : ℕ) (trial : ProbComp Bool)
    (htolerance : 0 < inverseTolerance) (hdensity : 0 < densityDenominator)
    (hrate : 0 < rateDenominator)
    (hprecision : 1 / (inverseTolerance : ℝ) ≤
      (densityNumerator : ℝ) / densityDenominator * (rateNumerator / rateDenominator) / 32) :
    ((ProbComp.eval (testShift confidence inverseTolerance densityNumerator densityDenominator
      rateNumerator rateDenominator trial)).toOuterMeasure
        {shift | ¬ if shift then (ProbComp.eval trial true).toReal ≤
          (densityNumerator : ℝ) / densityDenominator *
            (1 + (rateNumerator : ℝ) / rateDenominator / 16)
          else (densityNumerator : ℝ) / densityDenominator ≤
            (ProbComp.eval trial true).toReal}).toReal ≤ (1 / 2 : ℝ) ^ confidence := by
  have hd : (0 : ℝ) < densityDenominator := by exact_mod_cast hdensity
  have hr : (0 : ℝ) < rateDenominator := by exact_mod_cast hrate
  have hcutoff : (↑(densityNumerator * (32 * rateDenominator + rateNumerator)) : ℝ) /
      ↑(32 * densityDenominator * rateDenominator) =
      (densityNumerator : ℝ) / densityDenominator *
        (1 + (rateNumerator : ℝ) / rateDenominator / 32) := by
    push_cast
    field_simp
  unfold testShift
  apply ProbComp.testProbabilityLT_error_pow_of_bounds confidence inverseTolerance _ _
    htolerance (by positivity) trial <;> rw [hcutoff] <;> nlinarith [hprecision]

/-- The sampled majority decision satisfies the two majority guards from Figure 2. -/
theorem testMajority_sound (confidence inverseTolerance densityNumerator densityDenominator : ℕ)
    (trial : ProbComp Bool) (htolerance : 0 < inverseTolerance)
    (hdensity : 0 < densityDenominator)
    (hprecision : 1 / (inverseTolerance : ℝ) ≤
      (densityNumerator : ℝ) / densityDenominator / 32) :
    ((ProbComp.eval (testMajority confidence inverseTolerance
      densityNumerator densityDenominator trial)).toOuterMeasure
        {stop | ¬ if stop then (ProbComp.eval trial true).toReal ≤
          7 * ((densityNumerator : ℝ) / densityDenominator) / 16
          else 3 * ((densityNumerator : ℝ) / densityDenominator) / 8 ≤
            (ProbComp.eval trial true).toReal}).toReal ≤ (1 / 2 : ℝ) ^ confidence := by
  have hd : (0 : ℝ) < densityDenominator := by exact_mod_cast hdensity
  have hcutoff : (↑(13 * densityNumerator) : ℝ) / ↑(32 * densityDenominator) =
      13 * ((densityNumerator : ℝ) / densityDenominator) / 32 := by
    push_cast
    field_simp
  unfold testMajority
  apply ProbComp.testProbabilityLT_error_pow_of_bounds confidence inverseTolerance _ _
    htolerance (by positivity) trial <;> rw [hcutoff] <;> linarith

/-- When the trial draws an example and tests its votes, a valid stopping decision certifies
the actual majority predictor. A valid continuation certifies the raw-margin lower guard. -/
theorem testMajority_source_sound {α : Type} (source : ProbComp α)
    (votes : α → List Bool) (truth : α → Bool)
    (confidence inverseTolerance densityNumerator densityDenominator : ℕ)
    (htolerance : 0 < inverseTolerance) (hdensity : 0 < densityDenominator)
    (hprecision : 1 / (inverseTolerance : ℝ) ≤
      (densityNumerator : ℝ) / densityDenominator / 32) :
    ((ProbComp.eval (testMajority confidence inverseTolerance densityNumerator densityDenominator
      ((fun x => listNonpositiveMargin (votes x) (truth x)) <$> source))).toOuterMeasure
        {stop | ¬ if stop then
          ((ProbComp.eval source).toOuterMeasure
            {x | listStrictMajority (votes x) ≠ truth x}).toReal ≤
            7 * ((densityNumerator : ℝ) / densityDenominator) / 16
          else 3 * ((densityNumerator : ℝ) / densityDenominator) / 8 ≤
            ((ProbComp.eval source).toOuterMeasure
              {x | listVoteMargin (votes x) (truth x) ≤ 0}).toReal}).toReal ≤
      (1 / 2 : ℝ) ^ confidence := by
  have h := testMajority_sound confidence inverseTolerance densityNumerator densityDenominator
    ((fun x => listNonpositiveMargin (votes x) (truth x)) <$> source) htolerance hdensity hprecision
  simp only [ProbComp.eval_map, map_listNonpositiveMargin_true] at h
  refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono ?_)).trans h
  rintro (_ | _) hbad <;>
    simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ite_false, ite_true] at hbad ⊢
  · exact hbad
  · exact fun hgood =>
      hbad ((listStrictMajority_error_le (ProbComp.eval source) votes truth).trans hgood)

/-- Fresh source examples and weight coins implement the density test used by the loop.
This connects the executable decision directly to the density from the potential proof. -/
theorem testShift_weights_sound {α : Type} [Fintype α] (source : ProbComp α)
    (votes : α → List Bool) (truth : α → Bool)
    (confidence inverseTolerance densityNumerator densityDenominator
      bound rateNumerator threshold : ℕ)
    (htolerance : 0 < inverseTolerance) (hdensity : 0 < densityDenominator)
    (hprecision : 1 / (inverseTolerance : ℝ) ≤
      (densityNumerator : ℝ) / densityDenominator * (rateNumerator / dyadicSize bound) / 32) :
    ((ProbComp.eval (testShift confidence inverseTolerance densityNumerator densityDenominator
      rateNumerator (dyadicSize bound)
        (source >>= fun x =>
          sampleWeight bound rateNumerator threshold (votes x) (truth x)))).toOuterMeasure
      {shift | ¬ if shift then
        density (ProbComp.eval source) (rateNumerator / dyadicSize bound)
          (fun x => listVoteMargin (votes x) (truth x) - threshold) ≤
            (densityNumerator : ℝ) / densityDenominator *
              (1 + (rateNumerator : ℝ) / dyadicSize bound / 16)
        else (densityNumerator : ℝ) / densityDenominator ≤
          density (ProbComp.eval source) (rateNumerator / dyadicSize bound)
            (fun x => listVoteMargin (votes x) (truth x) - threshold)}).toReal ≤
      (1 / 2 : ℝ) ^ confidence := by
  simpa only [ProbComp.eval_bind, sampleWeight_density] using
    testShift_sound confidence inverseTolerance densityNumerator densityDenominator
      rateNumerator (dyadicSize bound)
      (source >>= fun x => sampleWeight bound rateNumerator threshold (votes x) (truth x))
      htolerance hdensity (dyadicSize_pos bound) hprecision

/-- A natural upper bound on inverse density gives a sufficient majority-test tolerance. -/
theorem majority_precision_of_inverse (inverseDensity : ℕ) {δ : ℝ}
    (hdensity : 1 ≤ inverseDensity * δ) :
    (1 : ℝ) / (32 * inverseDensity : ℕ) ≤ δ / 32 := by
  have hi : 0 < inverseDensity := Nat.pos_of_ne_zero fun hz => by norm_num [hz] at hdensity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (32 * inverseDensity : ℕ))]
  cast_nlinarith

/-- Natural inverse bounds give a sufficient shift-test tolerance when the weight rate is `γδ`.
The reciprocal precision and hence the number of trials remain polynomial in these bounds. -/
theorem shift_precision_of_inverse (inverseGamma inverseDensity : ℕ) {γ δ : ℝ}
    (hgamma : 1 ≤ inverseGamma * γ) (hdensity : 1 ≤ inverseDensity * δ) :
    (1 : ℝ) / (32 * inverseGamma * inverseDensity ^ 2 : ℕ) ≤ δ * (γ * δ) / 32 := by
  have hg : 0 < inverseGamma := Nat.pos_of_ne_zero fun hz => by norm_num [hz] at hgamma
  have hd : 0 < inverseDensity := Nat.pos_of_ne_zero fun hz => by norm_num [hz] at hdensity
  have := one_le_mul_of_one_le_of_one_le hgamma (one_le_pow₀ hdensity (n := 2))
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (32 * inverseGamma * inverseDensity ^ 2 : ℕ))]
  cast_nlinarith

section Efficiency

variable {α : Type} {input : α ↪ List Bool} {trial : α → ProbComp Bool}
  {confidence inverseTolerance densityNumerator densityDenominator
    rateNumerator rateDenominator : α → ℕ}

/-- Efficient trials and unary parameters give a strict PPT shift decision. -/
theorem isPPTOn_testShift (htrial : IsPPTOn input encBool trial)
    (hconfidence : ComputableInPolyTime confidence input encUnary)
    (htolerance : ComputableInPolyTime inverseTolerance input encUnary)
    (hdensityNum : ComputableInPolyTime densityNumerator input encUnary)
    (hdensityDen : ComputableInPolyTime densityDenominator input encUnary)
    (hrateNum : ComputableInPolyTime rateNumerator input encUnary)
    (hrateDen : ComputableInPolyTime rateDenominator input encUnary) :
    IsPPTOn input encBool (fun a => testShift (confidence a) (inverseTolerance a)
      (densityNumerator a) (densityDenominator a)
      (rateNumerator a) (rateDenominator a) (trial a)) := by
  unfold testShift
  apply htrial.testProbabilityLT <;> polytime

/-- Efficient trials and unary parameters give a strict PPT majority decision. -/
theorem isPPTOn_testMajority (htrial : IsPPTOn input encBool trial)
    (hconfidence : ComputableInPolyTime confidence input encUnary)
    (htolerance : ComputableInPolyTime inverseTolerance input encUnary)
    (hdensityNum : ComputableInPolyTime densityNumerator input encUnary)
    (hdensityDen : ComputableInPolyTime densityDenominator input encUnary) :
    IsPPTOn input encBool (fun a => testMajority (confidence a) (inverseTolerance a)
      (densityNumerator a) (densityDenominator a) (trial a)) := by
  unfold testMajority
  apply htrial.testProbabilityLT <;> polytime

attribute [program_certificate] isPPTOn_testShift isPPTOn_testMajority

end Efficiency

end Cslib.Crypto.Pseudoentropy.Boosting

end
