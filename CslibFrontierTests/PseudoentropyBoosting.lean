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
  exact ⟨boostingConcreteError_zero_lt_half_delta hvalid hconf,
    boostingConcreteError_zero_lt_one hvalid hconf⟩

example :
    let params : Parameters := ⟨50, 1, 0, 0, 1⟩
    (sequenceBoostingConcreteError params 1 : ℝ) < params.delta / 2 ∧
      sequenceBoostingConcreteError params 1 < 1 := by
  intro params
  have hvalid : params.Valid := by
    norm_num [Parameters.Valid, params, Parameters.denominator, dyadicSize]
  have hlog : Nat.log 2 131072 ≤ 17 :=
    Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by norm_num) (by norm_num))
  have hconf : (params.clock * ((params.confidence + 1) * (4 * 1) ^ 2 + 3) +
        dyadicSize params.predictionGridBound + 1) * params.predictionInverseTolerance <
      2 ^ params.confidence := by
    dsimp only [params, Parameters.clock, Parameters.predictionGridBound,
      Parameters.predictionInverseTolerance, Parameters.inverseRate, Parameters.denominator,
      dyadicSize]
    norm_num
    have hpow : 2 ^ (Nat.log 2 131072 + 1) ≤ 2 ^ 18 :=
      Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hlog)
    omega
  exact sequenceBoostingConcreteError_lt_half_delta_of_nat hvalid hconf

-- Non-vacuity of strict PPT, finite-control, weak-learner failure, and concrete dense-mask
-- endpoints.
example (evaluate : List Bool → List Bool → Bool) (source : ℕ → ProbComp (List Bool × Bool))
    (learn : ℕ → State → ProbComp (List Bool)) (params : ℕ → Parameters)
    (heval : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsrc : IsPPTOn encUnary (encProd encBits encBool) source)
    (hlearn : IsPPTOn (encProd encUnary State.encoding) encBits (fun p => learn p.1 p.2))
    (hparams : ComputableInPolyTime params encUnary Parameters.encoding) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, Crypto.WithinDistinguisherControl n B
        (boostingTrainedPredictor evaluate source learn params) :=
  exists_withinDistinguisherControl_boostingTrainedPredictor heval hsrc hlearn hparams

example {pair : Crypto.Pseudoentropy.SamplablePair}
    (test : ℕ → List (List Bool × Bool) → ProbComp Bool)
    (htest : IsPPTOn (encProd encUnary Crypto.Pseudoentropy.encLabeledSamples) encBool
      (fun input => test input.1 input.2))
    {count numerator densityBound inverseGap : ℕ → ℕ}
    (hc : ComputableInPolyTime count encUnary encUnary)
    (hn : ComputableInPolyTime numerator encUnary encUnary)
    (hd : ComputableInPolyTime densityBound encUnary encUnary)
    (hg : ComputableInPolyTime inverseGap encUnary encUnary)
    (hgap : ∀ n, 0 < inverseGap n)
    {εSucc : ℕ → ControlTime.ControlProfile → NNReal}
    (hsucc : Crypto.Game.SuccWithin
      (fun A m => ProbComp.eval (Crypto.Pseudoentropy.predictionGame pair.sample A m))
      Crypto.WithinDistinguisherControl εSucc) :
    ∃ (c d : ℕ) (width : ℕ → ℕ) (B : ControlTime.ControlProfile),
      PolynomiallyBounded B.profile ∧
      ComputableInPolyTime width encUnary encUnary ∧
      ∀ n, 0 < numerator n → numerator n ≤ dyadicSize (densityBound n) →
        let params := Crypto.Pseudoentropy.SequenceLearner.parameters n (numerator n)
          (densityBound n) (inverseGap n)
          (Crypto.SavedPrediction.codeBound (encUnary n).length (count n) c d (width n) + 1)
        (sequenceBoostingConcreteError params (inverseGap n) : ℝ) < 1 - (εSucc n B : ℝ) →
        ∃ mask : pair.Observation n × Bool → ProbComp Bool,
          (numerator n : ℝ) / dyadicSize (densityBound n) ≤ Pr[pair.latentSample n >>= mask] ∧
          (∀ value, 0 < Pr[mask value] →
            1 / (dyadicSize (2 * inverseGap n * dyadicSize (densityBound n)) : ℝ) ≤
              Pr[mask value]) ∧
          (Crypto.Game.advantage
            (ProbComp.eval (OracleComp.replicate (count n) (pair.sample n) >>= test n))
            (ProbComp.eval (OracleComp.replicate (count n) (Crypto.Pseudoentropy.maskedSample
              (pair.latentSample n) (fun value => pair.encode n value.1) Prod.snd mask) >>=
              test n)) : ℝ) < (dyadicSize (count n) : ℝ) / inverseGap n :=
  exists_concrete_dense_mask_of_succWithin test htest hc hn hd hg hgap hsucc

-- Concrete sharpness and parameter-break refutations.
example :
    ¬ Crypto.Game.SuccWithin
      (fun A m => (ProbComp.eval (Crypto.Pseudoentropy.predictionGame fairBitSource A m)).map
        Bool.not)
      (fun (_ : ℕ) (_ : Unit) (_ : Crypto.Distinguisher) => True)
      (fun _ _ => 1 / 3) :=
  not_succWithin_boostingError_fairBitSource (fun _ => parameters)
    (fun _ _ _ => True) (fun _ _ => 1 / 3) (n := 0) (r₀ := ()) trivial (by norm_num)

example :
    ¬ State.GoodPredictor (ProbComp.eval (ProbComp.uniform Bool))
      (fun code _ => signedPredict headEvaluate code ([] : List Bool)) (fun b => b)
      parameters State.initial [false] :=
  not_goodPredictor_constZeroLearner_fairBitSource valid

example :
    ¬ Crypto.Game.SuccWithin
      (fun A m => ProbComp.eval (Crypto.Pseudoentropy.predictionGame deterministicTrueSource A m))
      (fun (_ : ℕ) (_ : Unit) (_ : Crypto.Distinguisher) => True)
      (fun _ _ => 1 / 2) :=
  not_succWithin_predictionGame_deterministicTrue (fun _ _ _ => True) (fun _ _ => 1 / 2)
    (n := 0) (r₀ := ()) trivial (by norm_num)

example : 1 < boostingConcreteError ⟨0, 1, 0, 0, 1⟩ 0 :=
  one_lt_boostingConcreteError_of_confidence_zero
    (by norm_num [Parameters.Valid, Parameters.denominator, dyadicSize]) rfl le_rfl

example (trial : ProbComp Bool) :
    ProbComp.eval (testMajority 1 1 0 1 trial) = PMF.pure false :=
  eval_testMajority_zero_density_eq_false 1 1 1 trial

example : potential 1 0 = 1 / (2 * 1) - 0 :=
  potential_zero_eq_lower_bound one_pos

end ConcreteBounds

end CslibFrontierTests.PseudoentropyBoosting
