/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Program
public import CslibFrontier.Foundations.Data.BitString.List.Vote
public import CslibFrontier.Languages.Probabilistic.Selection
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Probabilistic.Selection
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.Quantile
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Clocked boosting loop, clipped-vote selection, and predictor training

This module proves correctness of the clocked boosting loop, constructs clipped randomized
predictors from vote lists, selects a finite dyadic slope empirically, and packages full training
and evaluation of the boosted predictor.

The potential invariant refers to the predictor descriptions stored by the executable program.
`clippedPredict` implements the clipped affine law via a natural numerator and an exact dyadic
coin, `selectSlope` chooses a dyadic slope over a finite grid using fresh labeled samples, and
`train` / `predict` compose the clocked loop with empirical slope selection. The learner's
correlation contract remains an explicit hypothesis; the efficiency certificates compose the
programming rules independently of the probabilistic guarantees.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.Boosting.State.GoodPredictor`: weighted correlation of the truncated
  description actually stored.
* `Cslib.Crypto.Pseudoentropy.Boosting.State.Invariant`,
  `Cslib.Crypto.Pseudoentropy.Boosting.State.Successful`: potential progress and final prediction
  guarantee.
* `Cslib.Crypto.Pseudoentropy.Boosting.clippedProbability`,
  `Cslib.Crypto.Pseudoentropy.Boosting.clippedError`,
  `Cslib.Crypto.Pseudoentropy.Boosting.clippedPredict`: clipped affine law, average error, and
  exact fair-bit prediction from a public vote list.
* `Cslib.Crypto.Pseudoentropy.Boosting.clippedTrial`,
  `Cslib.Crypto.Pseudoentropy.Boosting.selectSlope`: validate and select a finite dyadic candidate.
* `Cslib.Crypto.Pseudoentropy.Boosting.Parameters.predictionInverseTolerance`,
  `Cslib.Crypto.Pseudoentropy.Boosting.Parameters.predictionGridBound`: explicit polynomial budgets.
* `Cslib.Crypto.Pseudoentropy.Boosting.finish`, `Cslib.Crypto.Pseudoentropy.Boosting.train`:
  select a final model after the clocked boosting loop.
* `Cslib.Crypto.Pseudoentropy.Boosting.predict`,
  `Cslib.Crypto.Pseudoentropy.Boosting.predictionError`: evaluate that model on public observations
  and measure its error.

## Main results

* `Cslib.Crypto.Pseudoentropy.Boosting.State.Invariant.shift_add`,
  `Cslib.Crypto.Pseudoentropy.Boosting.round_sound`,
  `Cslib.Crypto.Pseudoentropy.Boosting.run_invariant`,
  `Cslib.Crypto.Pseudoentropy.Boosting.run_sound`: analytic invariant and majority-or-dense-margin
  guarantee under the learner contract.
* `Cslib.Crypto.Pseudoentropy.Boosting.eval_clippedPredict_correct`,
  `Cslib.Crypto.Pseudoentropy.Boosting.isPPTOn_clippedPredict`,
  `Cslib.Crypto.Pseudoentropy.Boosting.exists_dyadic_clippedError_le`: semantics, strict PPT
  certificate, and finite slope-grid guarantee.
* `Cslib.Crypto.Pseudoentropy.Boosting.isPPTOn_selectSlope`,
  `Cslib.Crypto.Pseudoentropy.Boosting.selectSlope_dense_margin`,
  `Cslib.Crypto.Pseudoentropy.Boosting.State.Successful.selectSlope_advantage`: empirical slope
  selection and advantage transfer.
* `Cslib.Crypto.Pseudoentropy.Boosting.isPPTOn_train`,
  `Cslib.Crypto.Pseudoentropy.Boosting.isPPTOn_predict`,
  `Cslib.Crypto.Pseudoentropy.Boosting.train_sound`,
  `Cslib.Crypto.Pseudoentropy.Boosting.train_predict_error`: compositional training/prediction
  certificates and combined error bounds.

## References

[Holenstein2005], Lemma 2.4 (Section 2.1.3), Section 2.2, Figure 2, Claims 2.7, 2.10–2.13,
2.15–2.16, and Lemma 2.14. Empirical selection over a finite slope grid replaces estimating the
analytic cutoff directly, and the proved clock replaces the worst-dense-set stopping test.
Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.Boosting

open Probability BitString

namespace Parameters

/-- The rational density lies in `(0, 1]`. Invalid parameters still define a terminating program. -/
def Valid (params : Parameters) : Prop :=
  0 < params.densityNumerator ∧ params.densityNumerator ≤ params.denominator

/-- The density represented by the integer parameters. -/
noncomputable def delta (params : Parameters) : ℝ :=
  params.densityNumerator / params.denominator

/-- The slope used by the dyadic weight sampler. -/
noncomputable def rate (params : Parameters) : ℝ := 1 / params.inverseRate

/-- The correlation required of the learner, so that `gamma * delta = rate`. -/
noncomputable def gamma (params : Parameters) : ℝ := params.rate / params.delta

@[simp] theorem denominator_pos (params : Parameters) : 0 < params.denominator :=
  dyadicSize_pos _

@[simp] theorem inverseRate_pos (params : Parameters) : 0 < params.inverseRate :=
  dyadicSize_pos _

theorem rate_pos (params : Parameters) : 0 < params.rate :=
  one_div_pos.mpr (Nat.cast_pos.mpr params.inverseRate_pos)

theorem Valid.delta_pos {params : Parameters} (h : params.Valid) : 0 < params.delta :=
  div_pos (by exact_mod_cast h.1) (by exact_mod_cast params.denominator_pos)

theorem Valid.delta_le_one {params : Parameters} (h : params.Valid) : params.delta ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr params.denominator_pos)).mpr (Nat.cast_le.mpr h.2)

theorem Valid.gamma_pos {params : Parameters} (h : params.Valid) : 0 < params.gamma :=
  div_pos params.rate_pos h.delta_pos

theorem Valid.gamma_mul_delta {params : Parameters} (h : params.Valid) :
    params.gamma * params.delta = params.rate :=
  div_mul_cancel₀ _ h.delta_pos.ne'

theorem Valid.inverse_delta {params : Parameters} (h : params.Valid) :
    1 ≤ params.denominator * params.delta := by
  rw [delta, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr params.denominator_pos.ne')]
  exact_mod_cast h.1

theorem Valid.inverse_gamma {params : Parameters} (h : params.Valid) :
    1 ≤ params.inverseRate * params.gamma := by
  have hr : (params.inverseRate : ℝ) ≠ 0 := by exact_mod_cast params.inverseRate_pos.ne'
  rw [gamma, ← mul_div_assoc, rate, mul_one_div_cancel hr]
  exact (le_div_iff₀ h.delta_pos).mpr (by simpa using h.delta_le_one)

/-- The executable sampling precision meets the majority guard's tolerance. -/
theorem Valid.majority_precision {params : Parameters} (h : params.Valid) :
    1 / (params.majorityPrecision : ℝ) ≤ params.delta / 32 :=
  majority_precision_of_inverse _ h.inverse_delta

/-- The executable sampling precision meets the density guard's tolerance. -/
theorem Valid.shift_precision {params : Parameters} (h : params.Valid) :
    1 / (params.shiftPrecision : ℝ) ≤ params.delta * params.rate / 32 := by
  have hd : (0 : ℝ) < params.denominator := Nat.cast_pos.mpr params.denominator_pos
  have hr : (0 : ℝ) < params.inverseRate := Nat.cast_pos.mpr params.inverseRate_pos
  have hsp : (0 : ℝ) < params.shiftPrecision := by simp [shiftPrecision]
  rw [div_le_iff₀ hsp, delta, rate, shiftPrecision]
  push_cast; field_simp
  exact_mod_cast h.1

/-- The integer clock pays for the initial potential, including equality at the boundary. -/
theorem Valid.clock_budget {params : Parameters} (h : params.Valid) :
    1 / (2 * params.rate) ≤ params.clock * (params.gamma * params.delta ^ 2 / 8) := by
  have hclock := clock_sufficient params.inverseRate params.denominator
    h.inverse_gamma h.inverse_delta
  rw [← h.gamma_mul_delta]
  apply (div_le_iff₀ (mul_pos (by norm_num) (mul_pos h.gamma_pos h.delta_pos))).mpr
  change 4 ≤ (params.clock : ℝ) * params.gamma ^ 2 * params.delta ^ 3 at hclock
  nlinarith

end Parameters

namespace State

variable {α : Type*}

/-- The signed margin of the stored descriptions on a labeled source point. -/
def margin (state : State) (predict : List Bool → α → Bool) (truth : α → Bool)
    (x : α) : ℝ :=
  listVoteMargin (state.predictors.map (fun code => predict code x)) (truth x)

@[simp] theorem margin_initial (predict : List Bool → α → Bool) (truth : α → Bool) (x : α) :
    initial.margin predict truth x = 0 := by simp [margin, initial]

@[simp] theorem margin_shift (state : State) (yes : Bool) (predict : List Bool → α → Bool)
    (truth : α → Bool) (x : α) :
    (state.shift yes).margin predict truth x = state.margin predict truth x := rfl

@[simp] theorem margin_add (state : State) (bound : ℕ) (code : List Bool)
    (predict : List Bool → α → Bool) (truth : α → Bool) (x : α) :
    (state.add bound code).margin predict truth x =
      state.margin predict truth x + signedVote (predict (code.take bound) x) (truth x) :=
  listVoteMargin_cons _ _ _

variable [Fintype α] (source : PMF α) (predict : List Bool → α → Bool) (truth : α → Bool)
  (params : Parameters)

/-- The learner's obligation is weighted correlation of the description actually stored. -/
def GoodPredictor (state : State) (code : List Bool) : Prop :=
  params.gamma * density source params.rate
      (fun x => state.margin predict truth x - state.threshold) ≤
    ∑ x, (source x).toReal * (weight params.rate (state.margin predict truth x - state.threshold) *
      signedVote (predict (code.take params.codeBound) x) (truth x))

/-- A good state either has small majority error or records all progress so far.
The extra unit of shift in the density clause allows the next round to restore density. -/
def Invariant (rounds : ℕ) (state : State) : Prop :=
  if state.stopped then
    (source.toOuterMeasure {x |
      listStrictMajority (state.predictors.map (fun code => predict code x)) ≠ truth x}).toReal ≤
        7 * params.delta / 16
  else
    params.delta ≤ density source params.rate
      (fun x => state.margin predict truth x - state.threshold - 1) ∧
    averagePotential source params.rate (fun x => state.margin predict truth x - state.threshold) ≤
      1 / (2 * params.rate) + params.delta * state.threshold -
        rounds * (params.gamma * params.delta ^ 2 / 8)

/-- Before any predictors, the density is full and the potential equals its initial budget. -/
theorem invariant_initial (hparams : params.Valid) :
    Invariant source predict truth params 0 initial := by
  simp_rw [Invariant, margin_initial]
  simp only [initial, Bool.false_eq_true, ite_false, Nat.cast_zero, mul_zero, zero_mul,
    sub_zero, add_zero]
  refine ⟨hparams.delta_le_one.trans ?_, by simp⟩
  simpa using density_antitone source params.rate_pos.le (margin := fun _ => 0)
    (margin' := fun _ => -1) (fun _ => by norm_num)

/-- A valid stopping decision establishes the stopped branch for every subsequent round. -/
theorem invariant_stop (rounds : ℕ) (state : State)
    (herror : (source.toOuterMeasure {x | listStrictMajority
      (state.predictors.map (fun code => predict code x)) ≠ truth x}).toReal ≤
        7 * params.delta / 16) :
    Invariant source predict truth params rounds {state with stopped := true} := herror

/-- One valid shift decision and one correlated predictor maintain the analytic invariant.
All margins here are computed from the program's stored descriptions. -/
theorem Invariant.shift_add {rounds : ℕ} {state : State}
    (hstate : Invariant source predict truth params rounds state)
    (hparams : params.Valid) (hactive : state.stopped = false) (yes : Bool) (code : List Bool)
    (hguard : if yes then density source params.rate
      (fun x => state.margin predict truth x - state.threshold) ≤
        params.delta * (1 + params.rate / 16)
      else params.delta ≤ density source params.rate
        (fun x => state.margin predict truth x - state.threshold))
    (hbelow : 3 * params.delta / 8 ≤
      (source.toOuterMeasure {x | state.margin predict truth x ≤ 0}).toReal)
    (hcorrelation : GoodPredictor source predict truth params (state.shift yes) code) :
    Invariant source predict truth params (rounds + 1)
      ((state.shift yes).add params.codeBound code) := by
  obtain ⟨hrestore, hpotential⟩ : params.delta ≤ _ ∧ _ := by
    simpa only [Invariant, hactive, Bool.false_eq_true, ite_false] using hstate
  let before := fun x => state.margin predict truth x - state.threshold
  let vote := fun x => signedVote (predict (code.take params.codeBound) x) (truth x)
  have hshift (x : α) : (state.shift yes).margin predict truth x - (state.shift yes).threshold =
      before x - if yes then 1 else 0 := by
    cases yes <;> simp [before, margin, State.shift, sub_sub]
  have hnext (x : α) :
      ((state.shift yes).add params.codeBound code).margin predict truth x -
        ((state.shift yes).add params.codeBound code).threshold =
      before x - (if yes then 1 else 0) + vote x := by
    rw [margin_add]
    change (state.shift yes).margin predict truth x + vote x - (state.shift yes).threshold = _
    linarith [hshift x]
  have hdensity : params.delta ≤ density source params.rate
      (fun x => before x - if yes then 1 else 0) := by
    cases yes <;> first | simpa using hguard | simpa using hrestore
  have hmass : 3 * params.delta / 8 ≤ (source.toOuterMeasure {x | before x ≤ 0}).toReal :=
    hbelow.trans <| Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support source fun x _ hx =>
      sub_nonpos.mpr (hx.trans (Nat.cast_nonneg state.threshold))
  have hstep := step_progress source hparams.gamma_pos hparams.delta_pos hparams.delta_le_one
    before vote (fun _ => by simp [vote]) yes
    (by intro hy; subst yes; simpa only [ite_true, hparams.gamma_mul_delta] using hguard)
    (fun _ => hmass) (by simpa only [hparams.gamma_mul_delta] using hdensity)
    (by simpa only [GoodPredictor, hshift, hparams.gamma_mul_delta] using hcorrelation)
  simp only [hparams.gamma_mul_delta, ← hnext] at hstep
  have hrestored := hdensity.trans (density_vote_shift_ge source params.rate_pos.le
    (fun x => before x - if yes then 1 else 0) vote
      (fun x => (abs_le.mp (by simp [vote] : |vote x| ≤ 1)).2))
  have hactiveNext : ((state.shift yes).add params.codeBound code).stopped = false := hactive
  simp only [Invariant, hactiveNext, Bool.false_eq_true, ite_false]
  refine ⟨by simpa only [hnext] using hrestored, hstep.trans ?_⟩
  dsimp only [before]
  cases yes <;> simp only [shift, add, Bool.false_eq_true, ite_false, ite_true,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> linarith

/-- At the clock, the program has either a good majority predictor or a collection with large
average signed margin on every dense soft set. The latter is the input to the clipped-vote step. -/
def Successful (state : State) : Prop :=
  if state.stopped then
    (source.toOuterMeasure {x |
      listStrictMajority (state.predictors.map (fun code => predict code x)) ≠ truth x}).toReal ≤
        7 * params.delta / 16
  else ∀ softSet : α → ℝ, (∀ x, softSet x ∈ Set.Icc 0 1) →
    params.delta ≤ ∑ x, (source x).toReal * softSet x →
      (∑ x, (source x).toReal * softSet x) *
        (params.clock * (params.gamma * params.delta ^ 2 / 8)) ≤
      ∑ x, (source x).toReal * (softSet x * state.margin predict truth x)

/-- The same invariant that follows the program proves its clock-boundary guarantee. -/
theorem Invariant.successful {state : State}
    (hstate : Invariant source predict truth params params.clock state)
    (hparams : params.Valid) : Successful source predict truth params state := by
  unfold Successful Invariant at *
  split_ifs at hstate ⊢ with hstop
  · exact hstate
  · intro softSet hsoftSet hdensity
    exact dense_margin_of_budget source params.rate_pos (Nat.cast_nonneg state.threshold)
      (state.margin predict truth) softSet hsoftSet hdensity hparams.clock_budget hstate.2

end State

section Correctness

variable {α : Type} [Fintype α]
  (source : ProbComp α) (observe : α → List Bool) (truth : α → Bool)
  (evaluate : List Bool → List Bool → Bool) (learn : State → ProbComp (List Bool))
  (params : Parameters)

/-- A sampled round preserves the potential invariant except for its two test errors and
the learner's stated error. The learner need only succeed when the shifted measure is dense. -/
theorem round_sound (hparams : params.Valid) {error : ℝ} (herror : 0 ≤ error)
    {rounds : ℕ} {state : State}
    (hstate : State.Invariant (ProbComp.eval source)
      (fun code x => evaluate code (observe x)) truth params rounds state)
    (hlearn : ∀ yes : Bool,
      params.delta ≤ density (ProbComp.eval source) params.rate
        (fun x => (state.shift yes).margin (fun code x => evaluate code (observe x)) truth x -
          (state.shift yes).threshold) →
      ((ProbComp.eval (learn (state.shift yes))).toOuterMeasure {code | ¬ State.GoodPredictor
        (ProbComp.eval source) (fun code x => evaluate code (observe x)) truth params
        (state.shift yes) code}).toReal ≤ error) :
    ((ProbComp.eval (round evaluate
      ((fun x => (observe x, truth x)) <$> source) learn params state)).toOuterMeasure
      {next | ¬ State.Invariant (ProbComp.eval source)
        (fun code x => evaluate code (observe x)) truth params (rounds + 1) next}).toReal ≤
      2 * (1 / 2 : ℝ) ^ params.confidence + error := by
  classical
  let predict := fun code x => evaluate code (observe x)
  let votes := fun x => state.votes evaluate (observe x)
  let stopGuard := fun stop : Bool => if stop then
    ((ProbComp.eval source).toOuterMeasure {x | listStrictMajority (votes x) ≠ truth x}).toReal ≤
      7 * params.delta / 16
    else 3 * params.delta / 8 ≤ ((ProbComp.eval source).toOuterMeasure
      {x | state.margin predict truth x ≤ 0}).toReal
  let shiftGuard := fun yes : Bool => if yes then
    density (ProbComp.eval source) params.rate
      (fun x => state.margin predict truth x - state.threshold) ≤
        params.delta * (1 + params.rate / 16)
    else params.delta ≤ density (ProbComp.eval source) params.rate
      (fun x => state.margin predict truth x - state.threshold)
  have hstop := testMajority_source_sound source votes truth params.confidence
    params.majorityPrecision params.densityNumerator params.denominator
    (by have := params.denominator_pos; unfold Parameters.majorityPrecision; positivity)
    params.denominator_pos hparams.majority_precision
  have hshift := testShift_weights_sound source votes truth params.confidence
    params.shiftPrecision params.densityNumerator params.denominator params.rateBound 1
    state.threshold (by
      have := params.denominator_pos; have := params.inverseRate_pos
      unfold Parameters.shiftPrecision; positivity)
    params.denominator_pos (by
      simpa only [Parameters.delta, Parameters.rate, Parameters.inverseRate, Nat.cast_one]
        using hparams.shift_precision)
  cases hflag : state.stopped
  · simp only [round, hflag, Bool.false_eq_true, ite_false, withVotes, Functor.map_map,
      bind_map_left, ProbComp.eval_bind]
    refine (PMF.toOuterMeasure_bind_failure_toReal_le _ _ {stop | stopGuard stop} _
      (error := (1 / 2 : ℝ) ^ params.confidence + error) (by positivity) ?_).trans ?_
    · rintro (_ | _) _ hgoodStop
      · simp only [Bool.false_eq_true, ite_false, ProbComp.eval_bind]
        refine (PMF.toOuterMeasure_bind_failure_toReal_le _ _ {yes | shiftGuard yes} _
          herror ?_).trans ?_
        · intro yes _ hgoodShift
          have hdensity : params.delta ≤ density (ProbComp.eval source) params.rate
              (fun x => (state.shift yes).margin predict truth x -
                (state.shift yes).threshold) := by
            simp only [State.margin_shift]
            cases yes
            · exact hgoodShift
            · simp only [State.Invariant, hflag, Bool.false_eq_true, ite_false] at hstate
              simpa only [State.shift, ite_true, Nat.cast_add, Nat.cast_one,
                sub_add_eq_sub_sub, predict] using hstate.1
          simp only [ProbComp.eval_pure]
          rw [← Function.comp_def PMF.pure, PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
          exact (hlearn yes hdensity).trans' <|
            Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support _ fun code _ hbad hgood =>
              hbad (State.Invariant.shift_add
                _ _ _ _ hstate hparams hflag yes code hgoodShift hgoodStop hgood)
        · exact add_le_add (by simpa only [Set.compl_ofPred, Nat.cast_one, shiftGuard, votes,
            predict, State.margin, State.votes, Parameters.delta, Parameters.rate,
            Parameters.inverseRate] using hshift) le_rfl
      · simp only [ite_true, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
          State.invariant_stop _ _ _ _ (rounds + 1) state hgoodStop, not_true_eq_false, ite_false,
          ENNReal.toReal_zero]
        positivity
    · exact (add_le_add (b := (1 / 2 : ℝ) ^ params.confidence) (by
        simpa only [Set.compl_ofPred, stopGuard, votes, predict, State.margin, State.votes,
          Parameters.delta] using hstop) le_rfl).trans_eq (by ring)
  · simp only [State.Invariant, hflag, ite_true] at hstate
    simp only [round, hflag, ite_true, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
      Set.mem_ofPred_eq, State.Invariant, hstate, not_true_eq_false, ite_false, ENNReal.toReal_zero]
    positivity

variable (hparams : params.Valid) {error : ℝ} (herror : 0 ≤ error)
  (hlearn : ∀ state : State,
    params.delta ≤ density (ProbComp.eval source) params.rate
      (fun x => state.margin (fun code x => evaluate code (observe x)) truth x - state.threshold) →
    ((ProbComp.eval (learn state)).toOuterMeasure
      {code | ¬ State.GoodPredictor (ProbComp.eval source)
        (fun code x => evaluate code (observe x)) truth params state code}).toReal ≤ error)

include hparams herror hlearn

/-- Adaptive choices incur only the sum of the local errors, with no independence assumption
between rounds. Stopped states keep their majority guarantee for the remaining clock ticks. -/
theorem run_invariant :
    ((ProbComp.eval (run evaluate
      ((fun x => (observe x, truth x)) <$> source) learn params)).toOuterMeasure
      {state | ¬ State.Invariant (ProbComp.eval source)
        (fun code x => evaluate code (observe x)) truth params params.clock state}).toReal ≤
      params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) := by
  exact ProbComp.iterate_failure_toReal_le_mul params.clock
    (round evaluate ((fun x => (observe x, truth x)) <$> source) learn params) State.initial
    (State.Invariant (ProbComp.eval source) (fun code x => evaluate code (observe x)) truth params)
    (State.invariant_initial _ _ _ _ hparams) (by positivity)
    (fun _ _ _ hstate => round_sound source observe truth evaluate learn params hparams herror
      hstate (fun yes => hlearn _))

/-- The executable loop produces the majority-or-dense-margin guarantee, except with its
explicit total error. The learner contract remains a hypothesis. Combining this with a
certified learner and the final clipped-vote predictor is a separate development. -/
theorem run_sound :
    ((ProbComp.eval (run evaluate
      ((fun x => (observe x, truth x)) <$> source) learn params)).toOuterMeasure
      {state | ¬ State.Successful (ProbComp.eval source)
        (fun code x => evaluate code (observe x)) truth params state}).toReal ≤
      params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) := by
  exact (run_invariant source observe truth evaluate learn params hparams herror hlearn).trans' <|
    Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support _ fun _ _ hbad hgood =>
      hbad (State.Invariant.successful _ _ _ _ hgood hparams)

end Correctness

end Cslib.Crypto.Pseudoentropy.Boosting

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.Boosting

open ProbComp Probability BitString Turing.MultiTapeTM

/-- The clipped affine probability associated with a signed margin. -/
noncomputable def clippedProbability (slope margin : ℝ) : ℝ :=
  min 1 (max 0 ((1 + slope * margin) / 2))

/-- Clipping always gives a probability, including for arbitrary parameter values. -/
theorem clippedProbability_mem_Icc (slope margin : ℝ) :
    clippedProbability slope margin ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- A margin at the positive clipping threshold is predicted with certainty. -/
theorem clippedProbability_eq_one {slope margin : ℝ} (h : 1 ≤ slope * margin) :
    clippedProbability slope margin = 1 := by
  unfold clippedProbability
  exact min_eq_left ((by linarith : 1 ≤ (1 + slope * margin) / 2).trans (le_max_right _ _))

/-- Below the positive threshold, clipping can only increase the affine probability. -/
theorem le_clippedProbability {slope margin : ℝ} (h : slope * margin ≤ 1) :
    (1 + slope * margin) / 2 ≤ clippedProbability slope margin :=
  le_min (by linarith) (le_max_right _ _)

/-- A margin at the negative clipping threshold is predicted incorrectly with certainty. -/
theorem clippedProbability_eq_zero {slope margin : ℝ} (h : slope * margin ≤ -1) :
    clippedProbability slope margin = 0 := by
  simp [clippedProbability, max_eq_left (by linarith : (1 + slope * margin) / 2 ≤ 0)]

/-- Negating the signed margin complements the probability. -/
@[simp] theorem clippedProbability_neg (slope margin : ℝ) :
    clippedProbability slope (-margin) = 1 - clippedProbability slope margin := by
  have h : (1 + slope * -margin) / 2 = 1 - (1 + slope * margin) / 2 := by ring
  simp only [clippedProbability, h, sub_eq_add_neg, ← max_neg_neg, ← min_neg_neg, add_max, add_min,
    add_neg_cancel, neg_zero, add_zero, max_min_distrib_left, max_eq_right zero_le_one]

/-- Rounding the slope loses at most half the margin times the rounding error. -/
theorem clippedProbability_lipschitz (slope slope' margin : ℝ) :
    |clippedProbability slope margin - clippedProbability slope' margin| ≤
      |slope - slope'| * |margin| / 2 := by
  have hmin := abs_min_sub_min_le_max (1 : ℝ) (max 0 ((1 + slope * margin) / 2))
    1 (max 0 ((1 + slope' * margin) / 2))
  have hmax := abs_max_sub_max_le_max (0 : ℝ) ((1 + slope * margin) / 2)
    0 ((1 + slope' * margin) / 2)
  have hmaxabs (x : ℝ) : max 0 |x| = |x| := max_eq_right (abs_nonneg x)
  simp only [sub_self, abs_zero, hmaxabs] at hmin hmax
  calc
    _ ≤ |(1 + slope * margin) / 2 - (1 + slope' * margin) / 2| := hmin.trans hmax
    _ = _ := by
      rw [show (1 + slope * margin) / 2 - (1 + slope' * margin) / 2 =
        (slope - slope') * margin / 2 by ring, abs_div, abs_mul]
      norm_num

/-- Predict from the observable vote word with slope `numerator / dyadicSize bound`.
The larger dyadic range supplies the additional fair bit needed for the factor `1 / 2`. -/
noncomputable def clippedPredict (bound numerator : ℕ) (votes : List Bool) : ProbComp Bool :=
  sampleDyadicCoin (dyadicSize bound)
    (dyadicSize bound + numerator * (2 * votes.count true) - numerator * votes.length)

/-- The executable predictor realizes the clipped affine probability exactly. -/
theorem eval_clippedPredict_true (bound numerator : ℕ) (votes : List Bool) :
    (ProbComp.eval (clippedPredict bound numerator votes) true).toReal =
      clippedProbability (numerator / dyadicSize bound) (listVoteMargin votes true) := by
  have hd : (0 : ℝ) < dyadicSize bound := by exact_mod_cast dyadicSize_pos bound
  have hcast (a b : ℕ) : ((a - b : ℕ) : ℝ) = max 0 ((a : ℝ) - b) := by
    by_cases h : b ≤ a
    · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le (by lia), Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by lia)))]
  rw [clippedPredict, eval_sampleDyadicCoin_true_toReal, dyadicSize_dyadicSize,
    Nat.cast_min, hcast]
  push_cast
  rw [← min_div_div_right (by positivity), ← max_div_div_right (by positivity),
    div_self (by positivity : 2 * (dyadicSize bound : ℝ) ≠ 0), zero_div]
  unfold clippedProbability listVoteMargin
  congr 2
  field_simp
  ring

/-- Correctness is expressed using the signed margin for either label; the label is not an input. -/
theorem eval_clippedPredict_correct (bound numerator : ℕ) (votes : List Bool) (truth : Bool) :
    (ProbComp.eval (clippedPredict bound numerator votes) truth).toReal =
      clippedProbability (numerator / dyadicSize bound) (listVoteMargin votes truth) := by
  cases truth
  · rw [Cslib.Probability.PMF.toReal_false_eq_one_sub, eval_clippedPredict_true,
      show false = !true from rfl, listVoteMargin_not, clippedProbability_neg]
  · exact eval_clippedPredict_true bound numerator votes

/-- The opposite label has the complementary clipped probability. -/
theorem eval_clippedPredict_wrong (bound numerator : ℕ) (votes : List Bool) (truth : Bool) :
    (ProbComp.eval (clippedPredict bound numerator votes) (!truth)).toReal =
      1 - clippedProbability (numerator / dyadicSize bound) (listVoteMargin votes truth) := by
  rw [eval_clippedPredict_correct, listVoteMargin_not, clippedProbability_neg]

/-- Efficient parameters and votes give a strict PPT predictor through ordinary combinators. -/
theorem isPPTOn_clippedPredict {α : Type} {input : α ↪ List Bool}
    {bound numerator : α → ℕ} {votes : α → List Bool}
    (hbound : ComputableInPolyTime bound input encUnary)
    (hnumerator : ComputableInPolyTime numerator input encUnary)
    (hvotes : ComputableInPolyTime votes input encBits) :
    IsPPTOn input encBool (fun a => clippedPredict (bound a) (numerator a) (votes a)) := by
  exact isPPTOn_sampleDyadicCoin (ComputableInPolyTime.unary_dyadicSize.comp hbound) (by fun_prop)

attribute [program_certificate] isPPTOn_clippedPredict

section Error

variable {α : Type*} [Fintype α]

/-- The average error of clipped prediction on a finite source with signed margins. -/
noncomputable def clippedError (source : PMF α) (margin : α → ℝ) (slope : ℝ) : ℝ :=
  ∑ x, (source x).toReal * (1 - clippedProbability slope (margin x))

/-- The abstract error is exactly the source-averaged error of the executable dyadic predictor. -/
theorem clippedError_eq_error (source : PMF α) (votes : α → List Bool) (truth : α → Bool)
    (bound numerator : ℕ) :
    clippedError source (fun x => listVoteMargin (votes x) (truth x))
        (numerator / dyadicSize bound) =
      ∑ x, (source x).toReal * (ProbComp.eval (clippedPredict bound numerator (votes x))
        (!truth x)).toReal := by
  simp only [clippedError, eval_clippedPredict_wrong]

/-- A uniform bound on the margins controls the error caused by rounding the slope. -/
theorem clippedError_perturbation (source : PMF α) (margin : α → ℝ) {bound : ℝ}
    (hmargin : ∀ x, |margin x| ≤ bound) (slope slope' : ℝ) :
    clippedError source margin slope ≤
      clippedError source margin slope' + |slope - slope'| * bound / 2 := by
  have hpoint (x : α) : 1 - clippedProbability slope (margin x) ≤
      1 - clippedProbability slope' (margin x) + |slope - slope'| * bound / 2 := by
    have h := (abs_le.mp (clippedProbability_lipschitz slope slope' (margin x))).1
    have hb := mul_le_mul_of_nonneg_left (hmargin x) (abs_nonneg (slope - slope'))
    linarith
  simpa only [clippedError, one_mul, add_comm] using
    PMF.sum_le_affine source (a := |slope - slope'| * bound / 2) (b := 1)
      (fun x => by simpa only [one_mul, add_comm] using hpoint x)

/-- Positive average margin on every dense soft set gives a clipped predictor beating `δ / 2`.
The cutoff is an analysis witness; this theorem does not supply it as computational advice. -/
theorem exists_clippedError_le (source : PMF α) (margin : α → ℝ) {δ gap bound : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hgap : 0 < gap) (hmargin : ∀ x, margin x ≤ bound)
    (hdense : ∀ softSet : α → ℝ, (∀ x, softSet x ∈ Set.Icc 0 1) →
      δ ≤ (∑ x, (source x).toReal * softSet x) →
      (∑ x, (source x).toReal * softSet x) * gap ≤
        ∑ x, (source x).toReal * (softSet x * margin x)) :
    ∃ cutoff, gap ≤ cutoff ∧ cutoff ≤ bound ∧
      clippedError source margin (1 / cutoff) ≤ δ / 2 - δ * gap / (2 * bound) := by
  obtain ⟨cutoff, ⟨x, hx⟩, softSet, hsoftSet, hbelow, habove, hmass⟩ :=
    Cslib.Probability.PMF.exists_lowerTail source margin hδ.le hδone
  have hcutoff_bound : cutoff ≤ bound := hx ▸ hmargin x
  have hcorrelation := hdense softSet hsoftSet (by rw [hmass])
  rw [hmass] at hcorrelation
  have hupper : (∑ x, (source x).toReal * (softSet x * margin x)) ≤ δ * cutoff := by
    calc
      _ ≤ ∑ x, (source x).toReal * (softSet x * cutoff) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases h : margin x ≤ cutoff
        · exact mul_le_mul_of_nonneg_left h (hsoftSet x).1
        · simp [habove x (lt_of_not_ge h)]
      _ = δ * cutoff := by simp only [← mul_assoc, ← Finset.sum_mul, hmass]
  have hgap_cutoff : gap ≤ cutoff := le_of_mul_le_mul_left (hcorrelation.trans hupper) hδ
  have hcutoff : 0 < cutoff := hgap.trans_le hgap_cutoff
  have hpoint (x : α) : 1 - clippedProbability (1 / cutoff) (margin x) ≤
      softSet x * (1 - (1 / cutoff) * margin x) / 2 := by
    rcases lt_trichotomy (margin x) cutoff with hlt | heq | hgt
    · rw [hbelow x hlt]
      have hratio : (1 / cutoff) * margin x ≤ 1 := by
        simpa only [one_div_mul_eq_div] using (div_le_one hcutoff).mpr hlt.le
      linarith [le_clippedProbability hratio]
    · have hratio : (1 / cutoff) * margin x = 1 := by rw [heq, one_div_mul_cancel hcutoff.ne']
      rw [clippedProbability_eq_one (le_of_eq hratio.symm), hratio]
      simp
    · have hratio : 1 ≤ (1 / cutoff) * margin x := by
        simpa only [one_div_mul_eq_div] using (one_le_div hcutoff).mpr hgt.le
      rw [clippedProbability_eq_one hratio, habove x hgt]
      simp
  refine ⟨cutoff, hgap_cutoff, hcutoff_bound, ?_⟩
  calc
    clippedError source margin (1 / cutoff) ≤
        ∑ x, (source x).toReal * (softSet x * (1 - (1 / cutoff) * margin x) / 2) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) ENNReal.toReal_nonneg)
    _ = δ / 2 - (1 / cutoff) / 2 * ∑ x, (source x).toReal * (softSet x * margin x) := by
      rw [← hmass, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ δ / 2 - (1 / cutoff) / 2 * (δ * gap) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hcorrelation (by positivity)) _
    _ = δ / 2 - δ * gap / (2 * cutoff) := by ring
    _ ≤ δ / 2 - δ * gap / (2 * bound) :=
      sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) _

private theorem exists_gridSlope (denominator : ℕ) (hd : 0 < denominator)
    {slope : ℝ} (hslope : slope ∈ Set.Icc 0 1) :
    ∃ numerator ≤ denominator, |(numerator : ℝ) / denominator - slope| ≤ 1 / denominator := by
  have hdreal : (0 : ℝ) < denominator := by exact_mod_cast hd
  have hnonneg : 0 ≤ (denominator : ℝ) * slope := mul_nonneg hdreal.le hslope.1
  refine ⟨⌊(denominator : ℝ) * slope⌋₊,
    Nat.floor_le_of_le (mul_le_of_le_one_right hdreal.le hslope.2), ?_⟩
  rw [show (⌊(denominator : ℝ) * slope⌋₊ : ℝ) / denominator - slope =
        ((⌊(denominator : ℝ) * slope⌋₊ : ℝ) - denominator * slope) / denominator by field_simp,
      abs_div, abs_of_pos hdreal]
  exact div_le_div_of_nonneg_right (by
    simpa only [abs_sub_comm] using Nat.abs_sub_floor_le hnonneg) hdreal.le

/-- A finite dyadic grid contains a predictor with the lower-tail bound, up to explicit rounding
loss. This is an existence guarantee for subsequent empirical selection, not a choice of advice. -/
theorem exists_dyadic_clippedError_le (source : PMF α) (margin : α → ℝ)
    (precision : ℕ) {δ gap bound : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) (hgap : 1 ≤ gap)
    (hmargin : ∀ x, |margin x| ≤ bound)
    (hdense : ∀ softSet : α → ℝ, (∀ x, softSet x ∈ Set.Icc 0 1) →
      δ ≤ (∑ x, (source x).toReal * softSet x) →
      (∑ x, (source x).toReal * softSet x) * gap ≤
        ∑ x, (source x).toReal * (softSet x * margin x)) :
    ∃ numerator ≤ dyadicSize precision,
      clippedError source margin (numerator / dyadicSize precision) ≤
        δ / 2 - δ * gap / (2 * bound) + bound / (2 * dyadicSize precision) := by
  obtain ⟨cutoff, hgap_cutoff, hcutoff_bound, herror⟩ := exists_clippedError_le source margin
    hδ hδone (by linarith) (fun x => (le_abs_self _).trans (hmargin x)) hdense
  have hcutoff : 0 < cutoff := by linarith
  have hbound : 0 ≤ bound := by linarith
  obtain ⟨numerator, hnum, hclose⟩ := exists_gridSlope (dyadicSize precision)
    (dyadicSize_pos precision) (slope := 1 / cutoff)
    ⟨by positivity, (div_le_one hcutoff).mpr (by linarith)⟩
  refine ⟨numerator, hnum, ?_⟩
  calc clippedError source margin (numerator / dyadicSize precision)
      ≤ clippedError source margin (1 / cutoff) +
          |(numerator : ℝ) / dyadicSize precision - 1 / cutoff| * bound / 2 :=
        clippedError_perturbation source margin hmargin _ _
    _ ≤ (δ / 2 - δ * gap / (2 * bound)) + (1 / dyadicSize precision) * bound / 2 := by gcongr
    _ = _ := by ring

end Error

end Cslib.Crypto.Pseudoentropy.Boosting

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.Boosting

open Probability BitString Turing.MultiTapeTM

/-- Test a candidate on one fresh labeled vote sample. -/
noncomputable def clippedTrial (precision numerator : ℕ) (source : ProbComp (List Bool × Bool)) :
    ProbComp Bool := do
  let sample ← source
  (fun answer => answer == sample.2) <$> clippedPredict precision numerator sample.1

/-- Select a dyadic slope by comparing empirical correctness on fresh labeled samples. -/
noncomputable def selectSlope (confidence inverseTolerance precision : ℕ)
    (source : ProbComp (List Bool × Bool)) : ProbComp ℕ :=
  OracleComp.selectBest (dyadicSize precision + 1) ((confidence + 1) * inverseTolerance ^ 2)
    (fun numerator => clippedTrial precision numerator source)

/-- A certified training sampler and efficient parameters give a strict PPT correctness trial. -/
theorem isPPTOn_clippedTrial {α : Type} {input : α ↪ List Bool}
    {precision numerator : α → ℕ} {source : α → ProbComp (List Bool × Bool)}
    (hprecision : ComputableInPolyTime precision input encUnary)
    (hnumerator : ComputableInPolyTime numerator input encUnary)
    (hsource : IsPPTOn input (encProd encBits encBool) source) :
    IsPPTOn input encBool (fun a => clippedTrial (precision a) (numerator a) (source a)) := by
  realize_ppt [clippedTrial]

attribute [program_certificate] isPPTOn_clippedTrial

/-- Selecting a clipped predictor is uniformly strict PPT, including the complete grid search. -/
theorem isPPTOn_selectSlope {α : Type} {input : α ↪ List Bool}
    {confidence inverseTolerance precision : α → ℕ} {source : α → ProbComp (List Bool × Bool)}
    (hconfidence : ComputableInPolyTime confidence input encUnary)
    (htolerance : ComputableInPolyTime inverseTolerance input encUnary)
    (hprecision : ComputableInPolyTime precision input encUnary)
    (hsource : IsPPTOn input (encProd encBits encBool) source) :
    IsPPTOn input encUnary (fun a =>
      selectSlope (confidence a) (inverseTolerance a) (precision a) (source a)) :=
  IsPPTOn.selectBest
    (isPPTOn_clippedTrial (hprecision.comp (.fst input encUnary)) (.snd input encUnary)
      (hsource.preprocess (.fst input encUnary)))
    (by fun_prop) (by fun_prop)

attribute [program_certificate] isPPTOn_selectSlope

namespace Parameters

/-- Polynomial inverse tolerance for selecting a predictor, also bounding its final advantage. -/
def predictionInverseTolerance (params : Parameters) : ℕ :=
  128 * params.inverseRate * params.denominator ^ 2

/-- A polynomial slope grid fine enough for the maximum possible vote margin. -/
def predictionGridBound (params : Parameters) : ℕ :=
  params.clock * params.predictionInverseTolerance

/-- The selection tolerance is computed from the encoded parameter record. -/
@[program_certificate]
theorem isPolyTime_predictionInverseTolerance {α : Type} {input : α ↪ List Bool}
    {params : α → Parameters}
    (hparams : ComputableInPolyTime params input encoding) :
    ComputableInPolyTime (fun a => (params a).predictionInverseTolerance) input encUnary := by
  realize_ppt [predictionInverseTolerance, inverseRate, denominator]

/-- The slope grid is polynomial in the encoded parameter record. -/
@[program_certificate]
theorem isPolyTime_predictionGridBound {α : Type} {input : α ↪ List Bool}
    {params : α → Parameters}
    (hparams : ComputableInPolyTime params input encoding) :
    ComputableInPolyTime (fun a => (params a).predictionGridBound) input encUnary := by
  realize_ppt [predictionGridBound, clock, inverseRate, denominator]

theorem predictionInverseTolerance_pos (params : Parameters) :
    0 < params.predictionInverseTolerance := by
  exact mul_pos (mul_pos (by decide) params.inverseRate_pos) (pow_pos params.denominator_pos _)

/-- Explicit polynomial precisions leave an inverse-polynomial advantage after both rounding
and empirical selection. The bound deliberately leaves slack for the later reduction. -/
theorem Valid.prediction_error_le {params : Parameters} (hparams : params.Valid) :
    params.delta / 2 - params.gamma * params.delta ^ 3 / 16 +
        params.clock / (2 * dyadicSize params.predictionGridBound) +
        2 / params.predictionInverseTolerance ≤
      params.delta / 2 - 1 / params.predictionInverseTolerance := by
  have hr : (0 : ℝ) < params.inverseRate := by exact_mod_cast params.inverseRate_pos
  have hd : (0 : ℝ) < params.denominator := by exact_mod_cast params.denominator_pos
  have ht : (0 : ℝ) < params.predictionInverseTolerance := by
    exact_mod_cast params.predictionInverseTolerance_pos
  have hc : (0 : ℝ) < params.clock := by
    dsimp only [clock]
    push_cast
    positivity
  have hnum : (1 : ℝ) ≤ params.densityNumerator := by exact_mod_cast hparams.1
  have hgain : 8 * (1 / (params.predictionInverseTolerance : ℝ)) ≤
      params.gamma * params.delta ^ 3 / 16 := by
    have hform : params.gamma * params.delta ^ 3 / 16 =
        (params.densityNumerator : ℝ) ^ 2 /
          (16 * params.inverseRate * (params.denominator : ℝ) ^ 2) := by
      have hring : params.gamma * params.delta ^ 3 / 16 =
          (params.gamma * params.delta) * params.delta ^ 2 / 16 := by ring
      rw [hring, hparams.gamma_mul_delta]
      unfold rate delta
      field_simp
    have hbudget : 8 * (1 / (params.predictionInverseTolerance : ℝ)) =
        1 / (16 * params.inverseRate * (params.denominator : ℝ) ^ 2) := by
      unfold predictionInverseTolerance
      push_cast
      field_simp
      norm_num
    rw [hbudget, hform]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hnum) (by positivity)
  have hgrid : (params.clock : ℝ) * params.predictionInverseTolerance ≤
      dyadicSize params.predictionGridBound := by
    exact_mod_cast (lt_dyadicSize params.predictionGridBound).le
  have hround : (params.clock : ℝ) / (2 * dyadicSize params.predictionGridBound) ≤
      (1 / params.predictionInverseTolerance) / 2 := by
    calc
      _ ≤ (params.clock : ℝ) / (2 * (params.clock * params.predictionInverseTolerance)) :=
        div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
      _ = _ := by field_simp
  have htwo : (2 : ℝ) / params.predictionInverseTolerance =
      2 * (1 / params.predictionInverseTolerance) := div_eq_mul_one_div _ _
  rw [htwo]
  linarith [one_div_pos.mpr ht]

/-- The same inverse-polynomial advantage also holds on the majority stopping branch. -/
theorem Valid.majority_error_le {params : Parameters} (hparams : params.Valid) :
    7 * params.delta / 16 ≤ params.delta / 2 - 1 / params.predictionInverseTolerance := by
  have hd : (0 : ℝ) < params.denominator := by exact_mod_cast params.denominator_pos
  have ht : (0 : ℝ) < params.predictionInverseTolerance := by
    exact_mod_cast params.predictionInverseTolerance_pos
  have hproduct : (1 : ℝ) ≤
      params.inverseRate * params.denominator * (params.densityNumerator : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos params.inverseRate_pos params.denominator_pos) hparams.1
  have hscale : (params.predictionInverseTolerance : ℝ) * params.delta =
      128 * (params.inverseRate * params.denominator * (params.densityNumerator : ℝ)) := by
    unfold predictionInverseTolerance delta
    push_cast
    field_simp
  have hinverse : (1 : ℝ) / params.predictionInverseTolerance ≤ params.delta / 16 :=
    (div_le_iff₀ ht).mpr (by nlinarith)
  linarith

end Parameters

section Correctness

variable {α : Type} [Fintype α]

/-- The executable trial's success probability is one minus the clipped prediction error. -/
theorem eval_clippedTrial_true (precision numerator : ℕ) (source : ProbComp α)
    (votes : α → List Bool) (truth : α → Bool) :
    (ProbComp.eval (clippedTrial precision numerator
      ((fun x => (votes x, truth x)) <$> source)) true).toReal =
        1 - clippedError (ProbComp.eval source) (fun x => listVoteMargin (votes x) (truth x))
          (numerator / dyadicSize precision) := by
  have hmap (p : PMF Bool) (truth : Bool) :
      (p.map (fun answer => answer == truth)) true = p truth := by
    simp [PMF.map_apply]
  simp only [pmf_norm, clippedTrial, Cslib.Probability.PMF.bind_apply_toReal, hmap,
    eval_clippedPredict_correct]
  simp only [clippedError, mul_sub, mul_one, Finset.sum_sub_distrib,
    Cslib.Probability.PMF.sum_toReal, sub_sub_cancel]

/-- Except with one estimation failure per grid point, the selected predictor is within twice
the tolerance of every dyadic candidate. -/
theorem selectSlope_sound (confidence inverseTolerance precision : ℕ)
    (htolerance : 0 < inverseTolerance) (source : ProbComp α)
    (votes : α → List Bool) (truth : α → Bool) :
    ((ProbComp.eval (selectSlope confidence inverseTolerance precision
      ((fun x => (votes x, truth x)) <$> source))).toOuterMeasure {chosen |
        ¬ (chosen ≤ dyadicSize precision ∧ ∀ numerator ≤ dyadicSize precision,
          clippedError (ProbComp.eval source) (fun x => listVoteMargin (votes x) (truth x))
              (chosen / dyadicSize precision) ≤
            clippedError (ProbComp.eval source) (fun x => listVoteMargin (votes x) (truth x))
              (numerator / dyadicSize precision) + 2 / inverseTolerance)}).toReal ≤
      (dyadicSize precision + 1) * (1 / 2 : ℝ) ^ confidence := by
  have hineq (a b c : ℝ) : (1 - a ≤ 1 - b + c) ↔ b ≤ a + c := by
    constructor <;> intro h <;> linarith
  simpa only [selectSlope, eval_clippedTrial_true, Nat.lt_succ_iff, hineq, Nat.cast_add,
    Nat.cast_one] using ProbComp.selectBest_error_pow (dyadicSize precision + 1)
      confidence inverseTolerance (by positivity) htolerance
      (fun numerator => clippedTrial precision numerator ((fun x => (votes x, truth x)) <$> source))

/-- The empirically selected executable predictor inherits the dense-margin advantage, with
explicit dyadic rounding and sampling losses. -/
theorem selectSlope_dense_margin (confidence inverseTolerance precision : ℕ)
    (htolerance : 0 < inverseTolerance) (source : ProbComp α)
    (votes : α → List Bool) (truth : α → Bool) {δ gap bound : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hgap : 1 ≤ gap)
    (hmargin : ∀ x, |listVoteMargin (votes x) (truth x)| ≤ bound)
    (hdense : ∀ softSet : α → ℝ, (∀ x, softSet x ∈ Set.Icc 0 1) →
      δ ≤ (∑ x, (ProbComp.eval source x).toReal * softSet x) →
      (∑ x, (ProbComp.eval source x).toReal * softSet x) * gap ≤
        ∑ x, (ProbComp.eval source x).toReal * (softSet x * listVoteMargin (votes x) (truth x))) :
    ((ProbComp.eval (selectSlope confidence inverseTolerance precision
      ((fun x => (votes x, truth x)) <$> source))).toOuterMeasure {chosen |
        ¬ clippedError (ProbComp.eval source) (fun x => listVoteMargin (votes x) (truth x))
          (chosen / dyadicSize precision) ≤
            δ / 2 - δ * gap / (2 * bound) + bound / (2 * dyadicSize precision) +
              2 / inverseTolerance}).toReal ≤
      (dyadicSize precision + 1) * (1 / 2 : ℝ) ^ confidence := by
  obtain ⟨numerator, hnum, herror⟩ := exists_dyadic_clippedError_le (ProbComp.eval source)
    (fun x => listVoteMargin (votes x) (truth x)) precision hδ hδone hgap hmargin hdense
  refine le_trans ?_
    (selectSlope_sound confidence inverseTolerance precision htolerance source votes truth)
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun _ hbad hgood =>
      hbad ((hgood.2 numerator hnum).trans (add_le_add herror le_rfl)))

/-- On the dense-margin branch of a successful clocked run, empirical selection produces the
final clipped predictor with the boosting advantage and explicit approximation losses. -/
theorem State.Successful.selectSlope_error {source : ProbComp α} {observe : α → List Bool}
    {truth : α → Bool} {evaluate : List Bool → List Bool → Bool}
    {params : Parameters} {state : State}
    (hstate : State.Successful (ProbComp.eval source)
      (fun code x => evaluate code (observe x)) truth params state)
    (hparams : params.Valid) (hbounded : state.Bounded params.clock params.codeBound)
    (hactive : state.stopped = false) (confidence inverseTolerance precision : ℕ)
    (htolerance : 0 < inverseTolerance) :
    ((ProbComp.eval (selectSlope confidence inverseTolerance precision
      (withVotes evaluate ((fun x => (observe x, truth x)) <$> source) state))).toOuterMeasure
        {chosen | ¬ clippedError (ProbComp.eval source)
          (state.margin (fun code x => evaluate code (observe x)) truth)
          (chosen / dyadicSize precision) ≤
            params.delta / 2 - params.gamma * params.delta ^ 3 / 16 +
              params.clock / (2 * dyadicSize precision) + 2 / inverseTolerance}).toReal ≤
      (dyadicSize precision + 1) * (1 / 2 : ℝ) ^ confidence := by
  have hr : (0 : ℝ) < params.inverseRate := by exact_mod_cast params.inverseRate_pos
  have hd : (0 : ℝ) < params.denominator := by exact_mod_cast params.denominator_pos
  have hratepos := params.rate_pos
  have hrate : params.rate ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by exact_mod_cast two_le_dyadicSize params.rateBound)
  have hgap : 1 ≤ (params.clock : ℝ) * (params.gamma * params.delta ^ 2 / 8) :=
    ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans hparams.clock_budget
  have hclock : (params.clock : ℝ) ≠ 0 := by
    dsimp only [Parameters.clock]
    push_cast
    positivity
  have hcancel : params.delta * (params.clock * (params.gamma * params.delta ^ 2 / 8)) /
      (2 * params.clock) = params.gamma * params.delta ^ 3 / 16 := by
    field_simp
    ring
  simp only [State.Successful, hactive, Bool.false_eq_true, ite_false] at hstate
  have h := selectSlope_dense_margin confidence inverseTolerance precision htolerance source
    (fun x => state.predictors.map fun code => evaluate code (observe x)) truth
    (bound := params.clock) hparams.delta_pos hparams.delta_le_one hgap
    (fun x => (abs_listVoteMargin_le _ _).trans
      (by exact_mod_cast (List.length_map _).le.trans hbounded.2.1)) hstate
  rw [hcancel] at h
  unfold State.margin
  simpa only [withVotes, Functor.map_map, Function.comp_def, State.votes] using h

/-- With the explicit polynomial grid and tolerance, the final predictor beats `δ / 2` by an
inverse-polynomial amount. Only the supplied confidence controls selection failure. -/
theorem State.Successful.selectSlope_advantage {source : ProbComp α} {observe : α → List Bool}
    {truth : α → Bool} {evaluate : List Bool → List Bool → Bool}
    {params : Parameters} {state : State}
    (hstate : State.Successful (ProbComp.eval source)
      (fun code x => evaluate code (observe x)) truth params state)
    (hparams : params.Valid) (hbounded : state.Bounded params.clock params.codeBound)
    (hactive : state.stopped = false) (confidence : ℕ) :
    ((ProbComp.eval (selectSlope confidence params.predictionInverseTolerance
      params.predictionGridBound
      (withVotes evaluate ((fun x => (observe x, truth x)) <$> source) state))).toOuterMeasure
        {chosen | ¬ clippedError (ProbComp.eval source)
          (state.margin (fun code x => evaluate code (observe x)) truth)
          (chosen / dyadicSize params.predictionGridBound) ≤
            params.delta / 2 - 1 / params.predictionInverseTolerance}).toReal ≤
      (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ confidence := by
  refine le_trans ?_ (hstate.selectSlope_error hparams hbounded hactive confidence
    params.predictionInverseTolerance params.predictionGridBound
    params.predictionInverseTolerance_pos)
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun _ hbad hgood => hbad (hgood.trans hparams.prediction_error_le))

end Correctness

end Cslib.Crypto.Pseudoentropy.Boosting

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.Boosting

open Probability BitString Turing.MultiTapeTM

/-- Keep a stopped majority predictor, or select a slope from fresh labeled samples. -/
noncomputable def finish (evaluate : List Bool → List Bool → Bool)
    (source : ProbComp (List Bool × Bool))
    (params : Parameters) (state : State) : ProbComp (State × ℕ) :=
  if state.stopped then pure (state, 0)
  else (fun slope => (state, slope)) <$> selectSlope params.confidence
    params.predictionInverseTolerance params.predictionGridBound (withVotes evaluate source state)

/-- Train one predictor description using the clocked loop and uniform final selection. -/
noncomputable def train (evaluate : List Bool → List Bool → Bool)
    (source : ProbComp (List Bool × Bool))
    (learn : State → ProbComp (List Bool)) (params : Parameters) : ProbComp (State × ℕ) := do
  let state ← run evaluate source learn params
  finish evaluate source params state

/-- Evaluate a learned description on public information alone. The numerator is unused when
the majority stopping test succeeded. -/
noncomputable def predict (evaluate : List Bool → List Bool → Bool) (precision : ℕ)
    (model : State × ℕ) (observation : List Bool) : ProbComp Bool :=
  if model.1.stopped then pure (listStrictMajority (model.1.votes evaluate observation))
  else clippedPredict precision model.2 (model.1.votes evaluate observation)

section Efficiency

variable {α : Type} {input : α ↪ List Bool} {evaluate : List Bool → List Bool → Bool}

/-- Final selection composes the evaluator, source, stored state, and encoded parameters. -/
@[program_certificate]
theorem isPPTOn_finish {source : α → ProbComp (List Bool × Bool)} {params : α → Parameters}
    {state : α → State}
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsource : IsPPTOn input (encProd encBits encBool) source)
    (hstate : ComputableInPolyTime state input State.encoding)
    (hparams : ComputableInPolyTime params input Parameters.encoding) :
    IsPPTOn input (encProd State.encoding encUnary)
      (fun a => finish evaluate (source a) (params a) (state a)) := by
  realize_ppt [finish]

/-- Training is strict PPT on every execution, including guard and learner failures. -/
@[program_certificate]
theorem isPPTOn_train {source : α → ProbComp (List Bool × Bool)}
    {learn : α → State → ProbComp (List Bool)} {params : α → Parameters}
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsource : IsPPTOn input (encProd encBits encBool) source)
    (hlearn : IsPPTOn (encProd input State.encoding) encBits (fun pair => learn pair.1 pair.2))
    (hparams : ComputableInPolyTime params input Parameters.encoding) :
    IsPPTOn input (encProd State.encoding encUnary)
      (fun a => train evaluate (source a) (learn a) (params a)) := by
  realize_ppt [train]

/-- Applying a trained predictor requires only efficient observations and the stored description. -/
@[program_certificate]
theorem isPPTOn_predict {precision : α → ℕ} {model : α → State × ℕ}
    {observation : α → List Bool}
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hprecision : ComputableInPolyTime precision input encUnary)
    (hmodel : ComputableInPolyTime model input (encProd State.encoding encUnary))
    (hobservation : ComputableInPolyTime observation input encBits) :
    IsPPTOn input encBool
      (fun a => predict evaluate (precision a) (model a) (observation a)) := by
  realize_ppt [predict]

end Efficiency

/-- Prediction error on a source. This semantic definition also permits infinite source types. -/
noncomputable def predictionError {α : Type*} (source : PMF α) (observe : α → List Bool)
    (truth : α → Bool) (evaluate : List Bool → List Bool → Bool)
    (precision : ℕ) (model : State × ℕ) : ℝ :=
  (source.bind (fun x => (ProbComp.eval (predict evaluate precision model (observe x))).map
    (fun answer => answer == truth x)) false).toReal

/-- A stopped model has exactly its deterministic majority error. -/
theorem predictionError_stopped {α : Type*} (source : PMF α) (observe : α → List Bool)
    (truth : α → Bool) (evaluate : List Bool → List Bool → Bool) (precision : ℕ) (model : State × ℕ)
    (hstopped : model.1.stopped = true) :
    predictionError source observe truth evaluate precision model =
      (source.toOuterMeasure
        {x | listStrictMajority (model.1.votes evaluate (observe x)) ≠ truth x}).toReal := by
  simp only [predictionError, predict, hstopped, ite_true, ProbComp.eval_pure, PMF.pure_map]
  change ((source.map (fun x => listStrictMajority (model.1.votes evaluate (observe x)) == truth x))
    false).toReal = _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact congrArg (fun s => (source.toOuterMeasure s).toReal) (Set.ext fun _ => by simp)

section Correctness

variable {α : Type} [Fintype α]

/-- An active model has exactly the clipped error used by the slope-selection theorem. -/
theorem predictionError_active (source : PMF α) (observe : α → List Bool) (truth : α → Bool)
    (evaluate : List Bool → List Bool → Bool) (precision : ℕ) (model : State × ℕ)
    (hactive : model.1.stopped = false) :
    predictionError source observe truth evaluate precision model =
      clippedError source (model.1.margin (fun code x => evaluate code (observe x)) truth)
        (model.2 / dyadicSize precision) := by
  have hwrong (p : PMF Bool) (truth : Bool) :
      p.map (fun answer => answer == truth) false = p (!truth) := by
    cases truth <;> simp [PMF.map_apply]
  simp only [predictionError, predict, hactive, Bool.false_eq_true, ite_false,
    Cslib.Probability.PMF.bind_apply_toReal, hwrong, eval_clippedPredict_wrong,
    clippedError, State.margin, State.votes]

variable (source : ProbComp α) (observe : α → List Bool) (truth : α → Bool)
  (evaluate : List Bool → List Bool → Bool) (learn : State → ProbComp (List Bool))
  (params : Parameters)

/-- Either stopping branch gives the same prediction advantage, except for final slope selection. -/
theorem finish_sound (hparams : params.Valid) {state : State}
    (hstate : State.Successful (ProbComp.eval source)
      (fun code x => evaluate code (observe x)) truth params state)
    (hbounded : state.Bounded params.clock params.codeBound) :
    ((ProbComp.eval (finish evaluate ((fun x => (observe x, truth x)) <$> source)
      params state)).toOuterMeasure {model | ¬ predictionError (ProbComp.eval source) observe
        truth evaluate params.predictionGridBound model ≤
          params.delta / 2 - 1 / params.predictionInverseTolerance}).toReal ≤
      (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence := by
  cases hstopped : state.stopped
  · have herr (slope : ℕ) := predictionError_active (ProbComp.eval source) observe truth
      evaluate params.predictionGridBound (state, slope) hstopped
    simpa only [finish, hstopped, Bool.false_eq_true, ite_false, ProbComp.eval_map,
      PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq, herr] using
      hstate.selectSlope_advantage hparams hbounded hstopped params.confidence
  · have hgood : predictionError (ProbComp.eval source) observe truth evaluate
        params.predictionGridBound (state, 0) ≤
          params.delta / 2 - 1 / params.predictionInverseTolerance := by
      rw [predictionError_stopped _ _ _ _ _ _ hstopped]
      refine le_trans ?_ hparams.majority_error_le
      simpa only [State.Successful, hstopped, ite_true, State.votes] using hstate
    simp only [finish, hstopped, ite_true, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
      Set.mem_ofPred_eq, hgood, not_true_eq_false, ite_false, ENNReal.toReal_zero]
    positivity

variable (hparams : params.Valid) {error : ℝ} (herror : 0 ≤ error)
  (hlearn : ∀ state : State,
    params.delta ≤ density (ProbComp.eval source) params.rate
      (fun x => state.margin (fun code x => evaluate code (observe x)) truth x - state.threshold) →
    ((ProbComp.eval (learn state)).toOuterMeasure
      {code | ¬ State.GoodPredictor (ProbComp.eval source)
        (fun code x => evaluate code (observe x)) truth params state code}).toReal ≤ error)

include hparams herror hlearn

/-- The complete training algorithm has one failure bound for guards, learners, and selection.
All obligations refer to the supplied source and the descriptions actually stored by the loop. -/
theorem train_sound :
    ((ProbComp.eval (train evaluate ((fun x => (observe x, truth x)) <$> source)
      learn params)).toOuterMeasure {model | ¬ predictionError (ProbComp.eval source) observe
        truth evaluate params.predictionGridBound model ≤
          params.delta / 2 - 1 / params.predictionInverseTolerance}).toReal ≤
      params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
        (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence := by
  rw [train, ProbComp.eval_bind]
  refine (PMF.toOuterMeasure_bind_failure_toReal_le _ _
    {state | State.Successful (ProbComp.eval source)
      (fun code x => evaluate code (observe x)) truth params state} _ (by positivity)
    (fun state hsupport hstate => finish_sound source observe truth evaluate params hparams hstate
      (run_bounded evaluate _ learn params state hsupport))).trans ?_
  exact add_le_add
    (run_sound source observe truth evaluate learn params hparams herror hlearn) le_rfl

/-- Averaging over training gives an overall prediction-error bound. Training is
independent of the challenge, and only its public observation reaches the trained predictor. -/
theorem train_predict_error :
    (ProbComp.eval (do
      let x ← source
      let model ← train evaluate ((fun x => (observe x, truth x)) <$> source) learn params
      (fun answer => answer == truth x) <$>
        predict evaluate params.predictionGridBound model (observe x)) false).toReal ≤
      params.delta / 2 - 1 / params.predictionInverseTolerance +
        params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
        (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence := by
  let training := train evaluate ((fun x => (observe x, truth x)) <$> source) learn params
  let test := fun model => (ProbComp.eval source).bind (fun x =>
    (ProbComp.eval (predict evaluate params.predictionGridBound model (observe x))).map
      (fun answer => answer == truth x))
  have hdelta := hparams.delta_pos
  have h := (PMF.toOuterMeasure_bind_failure_toReal_le (ProbComp.eval training) test
    {model | predictionError (ProbComp.eval source) observe truth evaluate
      params.predictionGridBound model ≤ params.delta / 2 - 1 / params.predictionInverseTolerance}
    {false} ((by positivity : 0 ≤ 7 * params.delta / 16).trans hparams.majority_error_le)
    fun model _ hgood => by
      simpa only [PMF.toOuterMeasure_apply_singleton, Set.mem_ofPred_eq, predictionError, test]
        using hgood).trans (add_le_add
    (train_sound source observe truth evaluate learn params hparams herror hlearn) le_rfl)
  simp only [PMF.toOuterMeasure_apply_singleton, training, test] at h
  simp only [ProbComp.eval_bind, ProbComp.eval_map]
  rw [PMF.bind_comm (ProbComp.eval source)]
  linarith

end Correctness

end Cslib.Crypto.Pseudoentropy.Boosting

end
