/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Concrete
import CslibFrontier.Tactic.PPT

/-!
# Sampled boosting clients

The stored description can predict differently from the learner's full output. A concrete
learner satisfies the truncated correlation contract and gives a nontrivial final error bound.
Resource certificates also cover invalid density parameters and different input encodings.
-/

namespace CslibFrontierTests.PseudoentropyBoosting

open Cslib Cslib.Probability Cslib.Crypto.Pseudoentropy.Boosting Cslib.BitString
  Turing.MultiTapeTM

private def parameters : Parameters := ⟨11, 1, 0, 0, 1⟩

private theorem valid : parameters.Valid := by
  norm_num [Parameters.Valid, parameters, Parameters.denominator, dyadicSize]

-- Truncation is semantically significant, including the zero-length case.
example : (State.initial.add 1 [true, false, false]).predictors = [[true]] ∧
    listStrictMajority [true, false, false] = false ∧ listStrictMajority [true] = true ∧
    (State.initial.add 0 [true]).predictors = [[]] := by decide

-- Encoded words match the former right-nested tuple encodings.
example (state : State) :
    State.encoding state =
      encProd encBool (encProd encUnary (encList encBits))
        (state.stopped, state.threshold, state.predictors) := rfl

example (params : Parameters) :
    Parameters.encoding params =
      encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        (params.confidence, params.densityNumerator, params.densityBound,
          params.rateBound, params.codeBound) := rfl

example : (State.encoding ((State.initial.shift true).add 2 [true, false, true])).length =
    1 * (2 * 2 + 3) + 4 := by decide

private theorem goodPredictor (state : State) :
    State.GoodPredictor (PMF.pure ()) (fun code _ => listStrictMajority code) (fun _ => true)
      parameters state [true, false, false] := by
  simp [State.GoodPredictor, parameters, Parameters.gamma, Parameters.rate, Parameters.delta,
    Parameters.inverseRate, Parameters.denominator, dyadicSize, density, signedVote,
    listStrictMajority]

-- Check the generic law before specializing the clock, keeping its proof opaque to the kernel.
private theorem perfectLearner_sound (params : Parameters) (hvalid : params.Valid)
    (hgood : ∀ state, State.GoodPredictor (PMF.pure ())
      (fun code _ => listStrictMajority code) (fun _ => true) params state [true, false, false]) :
    ((ProbComp.eval (run (fun code _ => listStrictMajority code)
      ((fun _ : Unit => ([], true)) <$> pure ())
      (fun _ => pure [true, false, false]) params)).toOuterMeasure
      {state | ¬ State.Successful (ProbComp.eval (pure () : ProbComp Unit))
        (fun code _ => listStrictMajority code) (fun _ => true) params state}).toReal ≤
        params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + 0) :=
  run_sound (pure ()) (fun _ => []) (fun _ => true)
    (fun code _ => listStrictMajority code) (fun _ => pure [true, false, false]) params
    hvalid (error := 0) (by rfl) (by
      intro state _
      simp [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, hgood])

-- A real learner discharges the analytic contract; the resulting error bound is below one.
example : ((ProbComp.eval (run (fun code _ => listStrictMajority code)
      ((fun _ : Unit => ([], true)) <$> pure ())
      (fun _ => pure [true, false, false]) parameters)).toOuterMeasure
      {state | ¬ State.Successful (ProbComp.eval (pure () : ProbComp Unit))
        (fun code _ => listStrictMajority code) (fun _ => true) parameters state}).toReal ≤
        1 / 8 := by
  exact (perfectLearner_sound parameters valid goodPredictor).trans (by
    norm_num [parameters, Parameters.clock, Parameters.inverseRate,
      Parameters.denominator, dyadicSize])

-- The storage invariant needs neither valid tests nor a correct learner.
example :
    ∀ state ∈ (ProbComp.eval (run (fun _ _ => false) (pure ([], true))
      (fun _ => pure (List.replicate (parameters.codeBound + 10) true)) parameters)).support,
      State.Bounded parameters.clock parameters.codeBound state :=
  run_bounded _ _ _ parameters

example : ComputableInPolyTime
    (fun word : List Bool => (⟨false, word.length, [word]⟩ : State)) encBits State.encoding := by
  polytime

example : ComputableInPolyTime
    (fun word : List Bool => ({ State.initial with predictors := [word] }).threshold)
    (encList encBool) encUnary := by fun_prop

example : ComputableInPolyTime
    (fun word : List Bool => (⟨word.length, 1, word.length, 0, word.length + 1⟩ : Parameters))
    encBits Parameters.encoding := by polytime

example : ComputableInPolyTime
    (fun p : Parameters × State => p.1.confidence + p.2.threshold)
    (encProd Parameters.encoding State.encoding) encUnary := by fun_prop

-- These are the same functional loop with different input encodings and parameter spellings.
example : IsPPTOn encBits State.encoding (fun word =>
    run (fun code observation => listStrictMajority (code ++ observation)) (pure (word, true))
      (fun state => pure (word.take (state.threshold + 1)))
      { confidence := word.length + 1, densityNumerator := 0, densityBound := 0,
        rateBound := 0, codeBound := word.length }) := by ppt

example : IsPPTOn (encList encBool) State.encoding (fun word => do
    let params : Parameters := ⟨word.length + 1, 0, 0, 0, word.length⟩
    run (fun code observation => listStrictMajority (code ++ observation)) (pure (word, true))
      (fun state => do return word.take (state.threshold + 1)) params) := by ppt

-- Unknown parameter computation must remain an explicit obligation.
example (params : List Bool → Parameters)
    (hparams : ComputableInPolyTime params encBits Parameters.encoding) :
    ComputableInPolyTime (fun word => (params word).codeBound) encBits encUnary := by
  fail_if_success (clear hparams; fun_prop)
  fun_prop

section ConcreteBounds

-- Concrete `< δ / 2` and `< 1` regime certificates for `boostingConcreteError` and
-- `sequenceBoostingConcreteError`.
private theorem fairBitSequenceParams_lt :
    let params := Crypto.Pseudoentropy.SequenceLearner.parameters 50 1 0 1 0
    (sequenceBoostingConcreteError params 1 : ℝ) < params.delta / 2 := by
  intro params
  have hlog4 : Nat.log 2 4 = 2 := by decide
  have hvalid : params.Valid := by
    norm_num [Parameters.Valid, params, Crypto.Pseudoentropy.SequenceLearner.parameters,
      Parameters.denominator, dyadicSize]
  have hlog : Nat.log 2 8388608 ≤ 23 :=
    Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
  have hconf : (params.clock * ((params.confidence + 1) * (4 * 1) ^ 2 + 3) +
        dyadicSize params.predictionGridBound + 1) * params.predictionInverseTolerance <
      2 ^ params.confidence := by
    dsimp only [params, Crypto.Pseudoentropy.SequenceLearner.parameters, Parameters.clock,
      Parameters.predictionGridBound, Parameters.predictionInverseTolerance, Parameters.inverseRate,
      Parameters.denominator, dyadicSize]
    norm_num
    rw [hlog4]
    norm_num
    have hpow : 2 ^ (Nat.log 2 8388608 + 1) ≤ 2 ^ 24 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hlog)
    omega
  exact sequenceBoostingConcreteError_lt_half_delta_of_nat hvalid hconf

example :
    let params : Parameters := ⟨40, 1, 0, 0, 1⟩
    (boostingConcreteError params 0 : ℝ) < params.delta / 2 ∧
      boostingConcreteError params 0 < 1 := by
  intro params
  have hvalid : params.Valid := by
    norm_num [Parameters.Valid, params, Parameters.denominator, dyadicSize]
  have hlog : Nat.log 2 131072 ≤ 17 :=
    Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
  have hconf : (2 * params.clock + dyadicSize params.predictionGridBound + 1) *
      params.predictionInverseTolerance < 2 ^ params.confidence := by
    dsimp only [params, Parameters.clock, Parameters.predictionGridBound,
      Parameters.predictionInverseTolerance, Parameters.inverseRate, Parameters.denominator,
      dyadicSize]
    norm_num
    have hpow : 2 ^ (Nat.log 2 131072 + 1) ≤ 2 ^ 18 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hlog)
    omega
  have hhalf := boostingConcreteError_zero_lt_half_delta hvalid hconf
  refine ⟨hhalf, ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  exact hhalf.trans_le (by linarith [hvalid.delta_le_one])

example :
    let params := Crypto.Pseudoentropy.SequenceLearner.parameters 50 1 0 1 0
    (sequenceBoostingConcreteError params 1 : ℝ) < params.delta / 2 :=
  fairBitSequenceParams_lt

-- Concrete `SamplablePair` and finite-control non-vacuity checks for strict PPT,
-- finite-control, weak-learner failure, concrete dense-mask extraction, and asymptotic `HasGap`.
private noncomputable def fairBitPair : Crypto.Pseudoentropy.SamplablePair where
  Observation := fun _ => Unit
  encode := fun _ => ⟨fun _ => [], fun _ _ _ => rfl⟩
  joint := fun _ => (ProbComp.eval (ProbComp.uniform Bool)).map (fun b => ((), b))
  sample := fairBitSource
  efficient := isPPT_fairBitSource
  eval_sample := fun _ => by
    simp only [fairBitSource, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    rfl

private theorem succWithin_fairBitSource :
    Crypto.Game.SuccWithin
      (fun A m => ProbComp.eval (Crypto.Pseudoentropy.predictionGame fairBitSource A m))
      Crypto.WithinDistinguisherControl (fun _ _ => 1 / 2) := by
  intro n _ A _
  rw [succProbability_predictionGame_fairBitSource]

example :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, Crypto.WithinDistinguisherControl n B
        (boostingTrainedPredictor headEvaluate fairBitSource constZeroLearner
          (fun _ => parameters)) :=
  exists_withinDistinguisherControl_boostingTrainedPredictor isPolyTime_headEvaluate
    isPPT_fairBitSource isPPT_constZeroLearner (by polytime)

example :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∃ state : State,
        (⟨40, 1, 0, 0, 1⟩ : Parameters).delta ≤
          density (ProbComp.eval (ProbComp.uniform Bool)) (⟨40, 1, 0, 0, 1⟩ : Parameters).rate
            (fun x => state.margin (fun code _ => headEvaluate code []) (fun b => b) x -
              state.threshold) ∧
        (0 : ℝ) < ((ProbComp.eval (constZeroLearner 0 state)).toOuterMeasure
          {code | ¬ State.GoodPredictor (ProbComp.eval (ProbComp.uniform Bool))
            (fun code _ => headEvaluate code []) (fun b => b)
            ⟨40, 1, 0, 0, 1⟩ state code}).toReal := by
  obtain ⟨B, hB, hfail⟩ := weakLearner_fails_of_succWithin
    (fun _ => ProbComp.uniform Bool) (fun _ _ => []) (fun _ b => b)
    headEvaluate constZeroLearner (fun _ => (⟨40, 1, 0, 0, 1⟩ : Parameters))
    isPolyTime_headEvaluate isPPT_fairBitSource isPPT_constZeroLearner (by polytime)
    succWithin_fairBitSource
  have hvalid : (⟨40, 1, 0, 0, 1⟩ : Parameters).Valid := by
    norm_num [Parameters.Valid, Parameters.denominator, dyadicSize]
  have hlog : Nat.log 2 131072 ≤ 17 :=
    Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
  have hconf : (2 * (⟨40, 1, 0, 0, 1⟩ : Parameters).clock +
      dyadicSize (⟨40, 1, 0, 0, 1⟩ : Parameters).predictionGridBound + 1) *
      (⟨40, 1, 0, 0, 1⟩ : Parameters).predictionInverseTolerance <
      2 ^ (⟨40, 1, 0, 0, 1⟩ : Parameters).confidence := by
    dsimp only [Parameters.clock, Parameters.predictionGridBound,
      Parameters.predictionInverseTolerance, Parameters.inverseRate, Parameters.denominator,
      dyadicSize]
    norm_num
    have hpow : 2 ^ (Nat.log 2 131072 + 1) ≤ 2 ^ 18 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hlog)
    omega
  have hhalf := boostingConcreteError_zero_lt_half_delta hvalid hconf
  have hdelta : (⟨40, 1, 0, 0, 1⟩ : Parameters).delta = 1 / 2 := by
    norm_num [Parameters.delta, Parameters.denominator, dyadicSize]
  have hmargin : (boostingConcreteError ⟨40, 1, 0, 0, 1⟩ 0 : ℝ) < 1 - ((1 / 2 : NNReal) : ℝ) := by
    rw [hdelta] at hhalf
    norm_num
    linarith only [hhalf]
  exact ⟨B, hB, hfail 0 hvalid le_rfl hmargin⟩

example :
    ∃ mask : fairBitPair.Observation 50 × Bool → ProbComp Bool,
      (1 : ℝ) / dyadicSize 0 ≤ Pr[fairBitPair.latentSample 50 >>= mask] ∧
      (∀ value, 0 < Pr[mask value] →
        1 / (dyadicSize (2 * 1 * dyadicSize 0) : ℝ) ≤ Pr[mask value]) ∧
      (Crypto.Game.advantage
        (ProbComp.eval (OracleComp.replicate 0 (fairBitPair.sample 50) >>= fun _ => pure false))
        (ProbComp.eval (OracleComp.replicate 0 (Crypto.Pseudoentropy.maskedSample
          (fairBitPair.latentSample 50) (fun value => fairBitPair.encode 50 value.1) Prod.snd
          mask) >>= fun _ => pure false)) : ℝ) <
        (dyadicSize 0 : ℝ) / 1 := by
  obtain ⟨B, _, hfn⟩ := exists_concrete_dense_mask_of_succWithin (pair := fairBitPair)
    (fun _ _ => pure false) (by realize_ppt)
    (count := fun _ => 0) (numerator := fun _ => 1) (densityBound := fun _ => 0)
    (inverseGap := fun _ => 1)
    (by polytime) (by polytime) (by polytime) (by polytime) (fun _ => one_pos)
    succWithin_fairBitSource
  have hmargin : (sequenceBoostingConcreteError
      (Crypto.Pseudoentropy.SequenceLearner.parameters 50 1 0 1 0) 1 : ℝ) <
      1 - ((1 / 2 : NNReal) : ℝ) := by
    have hlt := fairBitSequenceParams_lt
    dsimp only at hlt
    have hdelta : (Crypto.Pseudoentropy.SequenceLearner.parameters 50 1 0 1 0).delta = 1 / 2 := by
      norm_num [Crypto.Pseudoentropy.SequenceLearner.parameters, Parameters.delta,
        Parameters.denominator, dyadicSize]
    rw [hdelta] at hlt
    norm_num
    linarith only [hlt]
  exact hfn 50 one_pos (by decide) hmargin

example : fairBitPair.HasGap (fun _ => 0) :=
  hasGap_of_succWithin_predictionGame succWithin_fairBitSource fun _ _ =>
    Filter.Eventually.of_forall fun n => by
      have hcard : PMF.conditionalEntropy (fairBitPair.joint n) ≤ 1 := by
        simpa [Real.logb_self_eq_one] using
          PMF.conditionalEntropy_le_log_card (fairBitPair.joint n)
      norm_num
      linarith only [hcard]

-- Concrete sharpness and parameter-break refutations under `WithinDistinguisherControl`.
example :
    ¬ Crypto.Game.SuccWithin
      (fun A m => (ProbComp.eval (Crypto.Pseudoentropy.predictionGame fairBitSource A m)).map
        Bool.not)
      Crypto.WithinDistinguisherControl (fun _ _ => 1 / 3) := by
  obtain ⟨B, -, hB⟩ := exists_withinDistinguisherControl_boostingTrainedPredictor
    (params := fun _ => parameters)
    isPolyTime_headEvaluate isPPT_fairBitSource isPPT_constZeroLearner (by polytime)
  exact not_succWithin_boostingError_fairBitSource (fun _ => parameters)
    Crypto.WithinDistinguisherControl (fun _ _ => 1 / 3) (n := 0) (r₀ := B) (hB 0)
    (by norm_num)

example :
    ¬ State.GoodPredictor (ProbComp.eval (ProbComp.uniform Bool))
      (fun code _ => signedPredict headEvaluate code ([] : List Bool)) (fun b => b)
      parameters State.initial [false] :=
  not_goodPredictor_constZeroLearner_fairBitSource valid

example :
    ¬ Crypto.Game.SuccWithin
      (fun A m => ProbComp.eval (Crypto.Pseudoentropy.predictionGame deterministicTrueSource A m))
      Crypto.WithinDistinguisherControl (fun _ _ => 1 / 2) := by
  obtain ⟨B, -, hB⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    isPPT_constTruePredictor.on
  exact not_succWithin_predictionGame_deterministicTrue Crypto.WithinDistinguisherControl
    (fun _ _ => 1 / 2) (n := 0) (r₀ := B) (hB 0) (by norm_num)

example : 1 < boostingConcreteError ⟨0, 1, 0, 0, 1⟩ 0 :=
  one_lt_boostingConcreteError_of_confidence_zero
    (by norm_num [Parameters.Valid, Parameters.denominator, dyadicSize]) rfl le_rfl

example (trial : ProbComp Bool) :
    ProbComp.eval (testMajority 1 1 0 1 trial) = PMF.pure false :=
  eval_testMajority_zero_density_eq_false 1 1 1 trial

end ConcreteBounds

end CslibFrontierTests.PseudoentropyBoosting
