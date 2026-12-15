/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Basic
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Boosting.Training
public import CslibFrontier.Crypto.Computational.Pseudoentropy.SequenceLearner
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete security bounds, finite-control dense masks, and sharpness for boosting

Provides parameter-explicit concrete prediction-error bounds, `< 1` and `< δ / 2` operating-regime
criteria, finite-control (`ControlTime.ControlProfile`) predictor realizations, concrete
dense-model / soft-mask existence without asymptotic filters (`∀ᶠ`), asymptotic
`SamplablePair.HasGap` recovery, and concrete sharpness/break witnesses for
`CslibFrontier/Crypto/Computational/Pseudoentropy/Boosting/Training.lean` and
`CslibFrontier/Crypto/Computational/Pseudoentropy/SequenceLearner.lean`.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.Boosting.boostingConcreteError`,
  `Cslib.Crypto.Pseudoentropy.Boosting.sequenceBoostingConcreteError`: explicit `ℝ≥0` concrete
  error surfaces for `Boosting.train` / `Boosting.predict` and `SequenceLearner.predict`.
* `Cslib.Crypto.Pseudoentropy.Boosting.boostingTrainedPredictor`,
  `Cslib.Crypto.Pseudoentropy.Boosting.sequenceBoostingPredictor`: word-level `Distinguisher`
  wrappers realizing boosted training and prediction.
* `Cslib.Crypto.Pseudoentropy.Boosting.fairBitSource`,
  `Cslib.Crypto.Pseudoentropy.Boosting.headEvaluate`,
  `Cslib.Crypto.Pseudoentropy.Boosting.constZeroLearner`,
  `Cslib.Crypto.Pseudoentropy.Boosting.deterministicTrueSource`,
  `Cslib.Crypto.Pseudoentropy.Boosting.constTruePredictor`: uniform sharpness witnesses.

## Main results

* `Cslib.Crypto.Pseudoentropy.Boosting.coe_boostingConcreteError`,
  `Cslib.Crypto.Pseudoentropy.Boosting.boostingConcreteError_lt_half_delta`,
  `Cslib.Crypto.Pseudoentropy.Boosting.boostingConcreteError_lt_one`,
  `Cslib.Crypto.Pseudoentropy.Boosting.boostingConcreteError_zero_lt_half_delta`,
  `Cslib.Crypto.Pseudoentropy.Boosting.boostingConcreteError_zero_lt_one`,
  `Cslib.Crypto.Pseudoentropy.Boosting.coe_sequenceBoostingConcreteError`,
  `Cslib.Crypto.Pseudoentropy.Boosting.sequenceBoostingConcreteError_lt_half_delta`,
  `Cslib.Crypto.Pseudoentropy.Boosting.sequenceBoostingConcreteError_lt_one`: exact real-valued
  identities and `< δ / 2` / `< 1` concrete regime certificates.
* `Cslib.Crypto.Pseudoentropy.Boosting.isPPT_boostingTrainedPredictor`,
  `Cslib.Crypto.Pseudoentropy.Boosting.exists_withinDistinguisherControl_boostingTrainedPredictor`,
  `Cslib.Crypto.Pseudoentropy.Boosting.failProbability_predictionGame_boostingTrainedPredictor_le`,
  `Cslib.Crypto.Pseudoentropy.Boosting.isPPT_sequenceBoostingPredictor`,
  `Cslib.Crypto.Pseudoentropy.Boosting.exists_withinDistinguisherControl_sequenceBoostingPredictor`,
  `Cslib.Crypto.Pseudoentropy.Boosting.failProbability_predictionGame_sequenceBoostingPredictor_le`:
  finite-control `ControlProfile` certificates and concrete game-error bounds.
* `Cslib.Crypto.Pseudoentropy.Boosting.weakLearner_fails_of_succWithin`,
  `Cslib.Crypto.Pseudoentropy.Boosting.exists_concrete_dense_mask_of_succWithin`,
  `Cslib.Crypto.Pseudoentropy.Boosting.hasGap_of_succWithin_predictionGame`: self-contained
  finite-control dense-mask transfer (at every qualifying `n`) and asymptotic `SamplablePair.HasGap`
  recovery.
* `Cslib.Crypto.Pseudoentropy.Boosting.not_succWithin_boostingError_fairBitSource`,
  `Cslib.Crypto.Pseudoentropy.Boosting.not_goodPredictor_constZeroLearner_fairBitSource`,
  `Cslib.Crypto.Pseudoentropy.Boosting.not_succWithin_predictionGame_deterministicTrue`,
  `Cslib.Crypto.Pseudoentropy.Boosting.one_lt_boostingConcreteError_of_confidence_zero`,
  `Cslib.Crypto.Pseudoentropy.Boosting.eval_testMajority_zero_density_eq_false`,
  `Cslib.Crypto.Pseudoentropy.Boosting.potential_zero_eq_lower_bound`: concrete parameter,
  weak-learner edge, and potential sharpness witnesses.

## References

* [T. Holenstein, *Key Agreement from Weak Bit Agreement*, STOC 2005][Holenstein2005], Section 2.2.
* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for Any
  Hardness*, TCC 2006][Holenstein2006], Section 5.
-/

public section

namespace Cslib.Crypto.Pseudoentropy.Boosting

open Probability Probability.ControlTime Probability.PMF BitString Turing.MultiTapeTM
open scoped NNReal

section BoostingErrorBudgets

/-- Explicit nonnegative concrete prediction-error surface for `Boosting.train` and
`Boosting.predict` with parameters `params` and weak-learner failure probability `error`. -/
@[expose] noncomputable def boostingConcreteError (params : Parameters) (error : ℝ) : ℝ≥0 :=
  Real.toNNReal (params.delta / 2 - 1 / params.predictionInverseTolerance +
    params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
    (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence)

private theorem boostingConcreteError_inner_nonneg {params : Parameters} (hparams : params.Valid)
    {error : ℝ} (herror : 0 ≤ error) :
    0 ≤ params.delta / 2 - 1 / params.predictionInverseTolerance +
      params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
      (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence := by
  have hdelta := hparams.delta_pos
  have hmaj := hparams.majority_error_le
  have hpos : 0 ≤ params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
      (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence := by
    positivity
  linarith

/-- Real-valued identity for `boostingConcreteError` under valid parameters and nonnegative
learner error. -/
theorem coe_boostingConcreteError {params : Parameters} (hparams : params.Valid)
    {error : ℝ} (herror : 0 ≤ error) :
    (boostingConcreteError params error : ℝ) =
      params.delta / 2 - 1 / params.predictionInverseTolerance +
        params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
        (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence :=
  Real.coe_toNNReal _ (boostingConcreteError_inner_nonneg hparams herror)

/-- Monotonicity of `boostingConcreteError` in the weak-learner failure probability `error`. -/
theorem boostingConcreteError_mono_error (params : Parameters) {error₁ error₂ : ℝ}
    (hle : error₁ ≤ error₂) :
    boostingConcreteError params error₁ ≤ boostingConcreteError params error₂ := by
  refine Real.toNNReal_le_toNNReal ?_
  gcongr

/-- Concrete `< δ / 2` regime criterion for `boostingConcreteError`: when the sampling and learner
error terms are strictly smaller than `1 / params.predictionInverseTolerance`, the boosted error
beats `params.delta / 2`. -/
theorem boostingConcreteError_lt_half_delta {params : Parameters} (hparams : params.Valid)
    {error : ℝ} (herror : 0 ≤ error)
    (hregime : params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
      (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence <
        1 / params.predictionInverseTolerance) :
    (boostingConcreteError params error : ℝ) < params.delta / 2 := by
  rw [coe_boostingConcreteError hparams herror]
  linarith

/-- Concrete `< 1` regime criterion for `boostingConcreteError`. -/
theorem boostingConcreteError_lt_one {params : Parameters} (hparams : params.Valid)
    {error : ℝ} (herror : 0 ≤ error)
    (hregime : params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + error) +
      (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence <
        1 / 2 + 1 / params.predictionInverseTolerance) :
    boostingConcreteError params error < 1 := by
  rw [← NNReal.coe_lt_coe, coe_boostingConcreteError hparams herror, NNReal.coe_one]
  have hdelta := hparams.delta_le_one
  linarith

private theorem confidence_threshold_mul_pow_lt {N T conf : ℕ}
    (_hN : 0 < N) (hT : 0 < T) (hbound : N * T < 2 ^ conf) :
    (N : ℝ) * (1 / 2 : ℝ) ^ conf < 1 / (T : ℝ) := by
  have hTreal : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2 : (0 : ℝ) < (2 : ℝ) ^ conf := by positivity
  have hlt : (N : ℝ) * T < (2 : ℝ) ^ conf := by exact_mod_cast hbound
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_div_iff₀ h2 hTreal]
  linarith only [hlt]

/-- Purely natural-number confidence threshold ensuring `boostingConcreteError params 0 < δ / 2`. -/
theorem boostingConcreteError_zero_lt_half_delta {params : Parameters} (hparams : params.Valid)
    (hconf : (2 * params.clock + dyadicSize params.predictionGridBound + 1) *
      params.predictionInverseTolerance < 2 ^ params.confidence) :
    (boostingConcreteError params 0 : ℝ) < params.delta / 2 := by
  refine boostingConcreteError_lt_half_delta hparams le_rfl ?_
  have hsum : params.clock * (2 * (1 / 2 : ℝ) ^ params.confidence + 0) +
      (dyadicSize params.predictionGridBound + 1) * (1 / 2 : ℝ) ^ params.confidence =
      ((2 * params.clock + dyadicSize params.predictionGridBound + 1 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ params.confidence := by
    push_cast
    ring
  rw [hsum]
  exact confidence_threshold_mul_pow_lt (by omega) params.predictionInverseTolerance_pos hconf

/-- Purely natural-number confidence threshold ensuring `boostingConcreteError params 0 < 1`. -/
theorem boostingConcreteError_zero_lt_one {params : Parameters} (hparams : params.Valid)
    (hconf : (2 * params.clock + dyadicSize params.predictionGridBound + 1) *
      params.predictionInverseTolerance < 2 ^ params.confidence) :
    boostingConcreteError params 0 < 1 := by
  have hlt := boostingConcreteError_zero_lt_half_delta hparams hconf
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  exact hlt.trans_le (by linarith [hparams.delta_le_one])

/-- Explicit nonnegative concrete prediction-error surface for `SequenceLearner.predict` using
`SequenceLearner.failureBound`. -/
@[expose] noncomputable def sequenceBoostingConcreteError (params : Parameters) (inverseGap : ℕ) :
    ℝ≥0 :=
  Real.toNNReal (params.delta / 2 - 1 / params.predictionInverseTolerance +
    (SequenceLearner.failureBound params inverseGap : ℝ))

/-- Real-valued identity for `sequenceBoostingConcreteError` under valid parameters. -/
theorem coe_sequenceBoostingConcreteError {params : Parameters} (hparams : params.Valid)
    (inverseGap : ℕ) :
    (sequenceBoostingConcreteError params inverseGap : ℝ) =
      params.delta / 2 - 1 / params.predictionInverseTolerance +
        (SequenceLearner.failureBound params inverseGap : ℝ) := by
  refine Real.coe_toNNReal _ ?_
  have hdelta := hparams.delta_pos
  have hmaj := hparams.majority_error_le
  have hfail : (0 : ℝ) ≤ SequenceLearner.failureBound params inverseGap := NNReal.coe_nonneg _
  linarith

/-- Concrete `< δ / 2` regime criterion for `sequenceBoostingConcreteError`. -/
theorem sequenceBoostingConcreteError_lt_half_delta {params : Parameters} (hparams : params.Valid)
    {inverseGap : ℕ}
    (hfail : (SequenceLearner.failureBound params inverseGap : ℝ) <
      1 / params.predictionInverseTolerance) :
    (sequenceBoostingConcreteError params inverseGap : ℝ) < params.delta / 2 := by
  rw [coe_sequenceBoostingConcreteError hparams inverseGap]
  linarith

/-- Concrete `< 1` regime criterion for `sequenceBoostingConcreteError`. -/
theorem sequenceBoostingConcreteError_lt_one {params : Parameters} (hparams : params.Valid)
    {inverseGap : ℕ}
    (hfail : (SequenceLearner.failureBound params inverseGap : ℝ) <
      1 / 2 + 1 / params.predictionInverseTolerance) :
    sequenceBoostingConcreteError params inverseGap < 1 := by
  rw [← NNReal.coe_lt_coe, coe_sequenceBoostingConcreteError hparams inverseGap, NNReal.coe_one]
  linarith [hparams.delta_le_one]

/-- Natural-number confidence threshold ensuring `sequenceBoostingConcreteError < δ / 2`
(and hence `< 1`). -/
theorem sequenceBoostingConcreteError_lt_half_delta_of_nat {params : Parameters}
    (hparams : params.Valid) {inverseGap : ℕ}
    (hconf : (params.clock * ((params.confidence + 1) * (4 * inverseGap) ^ 2 + 3) +
        dyadicSize params.predictionGridBound + 1) * params.predictionInverseTolerance <
      2 ^ params.confidence) :
    (sequenceBoostingConcreteError params inverseGap : ℝ) < params.delta / 2 ∧
      sequenceBoostingConcreteError params inverseGap < 1 := by
  have hfail : (SequenceLearner.failureBound params inverseGap : ℝ) <
      1 / params.predictionInverseTolerance := by
    simpa only [SequenceLearner.failureBound, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      confidence_threshold_mul_pow_lt (by omega) params.predictionInverseTolerance_pos hconf
  have hhalf := sequenceBoostingConcreteError_lt_half_delta hparams hfail
  refine ⟨hhalf, ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_one]
  exact hhalf.trans_le (by linarith [hparams.delta_le_one])

end BoostingErrorBudgets

section BoostingConcreteGames

/-- Word-level `Distinguisher` running `Boosting.train` followed by `Boosting.predict`. -/
@[expose] noncomputable def boostingTrainedPredictor (evaluate : List Bool → List Bool → Bool)
    (source : ℕ → ProbComp (List Bool × Bool)) (learn : ℕ → State → ProbComp (List Bool))
    (params : ℕ → Parameters) : Distinguisher := fun n observation => do
  let model ← train evaluate (source n) (learn n) (params n)
  predict evaluate (params n).predictionGridBound model observation

/-- Uniform strict-PPT certificate for `boostingTrainedPredictor`. -/
theorem isPPT_boostingTrainedPredictor {evaluate : List Bool → List Bool → Bool}
    {source : ℕ → ProbComp (List Bool × Bool)} {learn : ℕ → State → ProbComp (List Bool)}
    {params : ℕ → Parameters}
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsource : IsPPTOn encUnary (encProd encBits encBool) source)
    (hlearn : IsPPTOn (encProd encUnary State.encoding) encBits (fun p => learn p.1 p.2))
    (hparams : ComputableInPolyTime params encUnary Parameters.encoding) :
    IsPPT encBool (boostingTrainedPredictor evaluate source learn params) := by
  unfold IsPPT boostingTrainedPredictor
  fun_prop

/-- Finite-control `ControlProfile` witness for `boostingTrainedPredictor`. -/
theorem exists_withinDistinguisherControl_boostingTrainedPredictor
    {evaluate : List Bool → List Bool → Bool} {source : ℕ → ProbComp (List Bool × Bool)}
    {learn : ℕ → State → ProbComp (List Bool)} {params : ℕ → Parameters}
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsource : IsPPTOn encUnary (encProd encBits encBool) source)
    (hlearn : IsPPTOn (encProd encUnary State.encoding) encBits (fun p => learn p.1 p.2))
    (hparams : ComputableInPolyTime params encUnary Parameters.encoding) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B
        (boostingTrainedPredictor evaluate source learn params) := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_boostingTrainedPredictor hevaluate hsource hlearn hparams).on
  exact ⟨B, hB, fun n => hw n⟩

/-- Concrete prediction-error bound for `boostingTrainedPredictor` in `predictionGame`. -/
theorem failProbability_predictionGame_boostingTrainedPredictor_le {α : ℕ → Type}
    (source : ∀ n, ProbComp (α n)) (observe : ∀ n, α n → List Bool)
    (truth : ∀ n, α n → Bool) (evaluate : List Bool → List Bool → Bool)
    (learn : ℕ → State → ProbComp (List Bool)) (params : ℕ → Parameters) {n : ℕ}
    [Fintype (α n)] (hparams : (params n).Valid) {error : ℝ} (herror : 0 ≤ error)
    (hlearn : ∀ state : State,
      (params n).delta ≤ density (ProbComp.eval (source n)) (params n).rate
        (fun x => state.margin (fun code x => evaluate code (observe n x)) (truth n) x -
          state.threshold) →
      ((ProbComp.eval (learn n state)).toOuterMeasure
        {code | ¬ State.GoodPredictor (ProbComp.eval (source n))
          (fun code x => evaluate code (observe n x)) (truth n) (params n) state code}).toReal ≤
        error) :
    (Game.failProbability (ProbComp.eval (predictionGame
      (fun k => (fun x => (observe k x, truth k x)) <$> source k)
      (boostingTrainedPredictor evaluate
        (fun k => (fun x => (observe k x, truth k x)) <$> source k) learn params) n)) : ℝ) ≤
      boostingConcreteError (params n) error := by
  have h := train_predict_error (source n) (observe n) (truth n) evaluate (learn n)
    (params n) hparams herror hlearn
  have hlaw : ProbComp.eval (predictionGame
      (fun k => (fun x => (observe k x, truth k x)) <$> source k)
      (boostingTrainedPredictor evaluate
        (fun k => (fun x => (observe k x, truth k x)) <$> source k) learn params) n) =
      ProbComp.eval (do
        let x ← source n
        let model ← train evaluate ((fun x => (observe n x, truth n x)) <$> source n)
          (learn n) (params n)
        (fun answer => answer == truth n x) <$>
          predict evaluate (params n).predictionGridBound model (observe n x)) := by
    simp only [pmf_norm, predictionGame, predictionExperiment, boostingTrainedPredictor, PMF.map]
  rw [Game.coe_failProbability, hlaw]
  exact h.trans (Real.le_coe_toNNReal _)

/-- Concrete prediction success lower bound for `boostingTrainedPredictor`. -/
theorem one_sub_boostingConcreteError_le_succProbability_predictionGame {α : ℕ → Type}
    (source : ∀ n, ProbComp (α n)) (observe : ∀ n, α n → List Bool)
    (truth : ∀ n, α n → Bool) (evaluate : List Bool → List Bool → Bool)
    (learn : ℕ → State → ProbComp (List Bool)) (params : ℕ → Parameters) {n : ℕ}
    [Fintype (α n)] (hparams : (params n).Valid) {error : ℝ} (herror : 0 ≤ error)
    (hlearn : ∀ state : State,
      (params n).delta ≤ density (ProbComp.eval (source n)) (params n).rate
        (fun x => state.margin (fun code x => evaluate code (observe n x)) (truth n) x -
          state.threshold) →
      ((ProbComp.eval (learn n state)).toOuterMeasure
        {code | ¬ State.GoodPredictor (ProbComp.eval (source n))
          (fun code x => evaluate code (observe n x)) (truth n) (params n) state code}).toReal ≤
        error) :
    1 - (boostingConcreteError (params n) error : ℝ) ≤
      Game.succProbability (ProbComp.eval (predictionGame
        (fun k => (fun x => (observe k x, truth k x)) <$> source k)
        (boostingTrainedPredictor evaluate
          (fun k => (fun x => (observe k x, truth k x)) <$> source k) learn params) n)) := by
  let g := ProbComp.eval (predictionGame
    (fun k => (fun x => (observe k x, truth k x)) <$> source k)
    (boostingTrainedPredictor evaluate
      (fun k => (fun x => (observe k x, truth k x)) <$> source k) learn params) n)
  have hfail : (Game.failProbability g : ℝ) ≤ boostingConcreteError (params n) error :=
    failProbability_predictionGame_boostingTrainedPredictor_le source observe truth
      evaluate learn params hparams herror hlearn
  have hcompR : (Game.succProbability g : ℝ) + (Game.failProbability g : ℝ) = 1 := by
    exact_mod_cast Game.succProbability_add_failProbability g
  linarith only [hfail, hcompR]

/-- Word-level `Distinguisher` wrapping `SequenceLearner.predict`. -/
@[expose] noncomputable def sequenceBoostingPredictor (evaluate : List Bool → List Bool → Bool)
    (source : ℕ → ProbComp (List Bool × Bool)) (base : ℕ → List Bool) (count : ℕ → ℕ)
    (c d : ℕ) (width inverseGap : ℕ → ℕ) (params : ℕ → Parameters) : Distinguisher :=
  fun n observation => SequenceLearner.predict evaluate (source n) (base n) (count n) c d
    (width n) (inverseGap n) (params n) observation

/-- Uniform strict-PPT certificate for `sequenceBoostingPredictor`. -/
theorem isPPT_sequenceBoostingPredictor {evaluate : List Bool → List Bool → Bool}
    {source : ℕ → ProbComp (List Bool × Bool)} {base : ℕ → List Bool}
    {count width inverseGap : ℕ → ℕ} (c d : ℕ) {params : ℕ → Parameters}
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsource : IsPPTOn encUnary (encProd encBits encBool) source)
    (hbase : ComputableInPolyTime base encUnary encBits)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hgap : ComputableInPolyTime inverseGap encUnary encUnary)
    (hparams : ComputableInPolyTime params encUnary Parameters.encoding) :
    IsPPT encBool (sequenceBoostingPredictor evaluate source base count c d width inverseGap
      params) := by
  unfold IsPPT sequenceBoostingPredictor
  exact SequenceLearner.isPPTOn_predict c d hevaluate (hsource.preprocess (.fst encUnary encBits))
    (hbase.comp (.fst encUnary encBits)) (.snd encUnary encBits)
    (hcount.comp (.fst encUnary encBits)) (hwidth.comp (.fst encUnary encBits))
    (hgap.comp (.fst encUnary encBits)) (hparams.comp (.fst encUnary encBits))

/-- Finite-control `ControlProfile` witness for `sequenceBoostingPredictor`. -/
theorem exists_withinDistinguisherControl_sequenceBoostingPredictor
    {evaluate : List Bool → List Bool → Bool} {source : ℕ → ProbComp (List Bool × Bool)}
    {base : ℕ → List Bool} {count width inverseGap : ℕ → ℕ} (c d : ℕ) {params : ℕ → Parameters}
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsource : IsPPTOn encUnary (encProd encBits encBool) source)
    (hbase : ComputableInPolyTime base encUnary encBits)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hgap : ComputableInPolyTime inverseGap encUnary encUnary)
    (hparams : ComputableInPolyTime params encUnary Parameters.encoding) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinDistinguisherControl n B
        (sequenceBoostingPredictor evaluate source base count c d width inverseGap params) := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_sequenceBoostingPredictor c d hevaluate hsource hbase hcount hwidth hgap hparams).on
  exact ⟨B, hB, fun n => hw n⟩

/-- Concrete prediction-error bound for `sequenceBoostingPredictor` in `predictionGame`. -/
theorem failProbability_predictionGame_sequenceBoostingPredictor_le {α : ℕ → Type}
    (source : ∀ n, ProbComp (α n)) (observe : ∀ n, α n → List Bool)
    (truth : ∀ n, α n → Bool) (evaluate : List Bool → List Bool → Bool) (base : ℕ → List Bool)
    (count : ℕ → ℕ) (c d : ℕ) (width inverseGap : ℕ → ℕ) (params : ℕ → Parameters)
    (test : ℕ → List (List Bool × Bool) → ProbComp Bool) {n : ℕ} [Fintype (α n)]
    (hparams : (params n).Valid) (hgap : 0 < inverseGap n)
    (hgamma : (params n).gamma ≤ 1 / (2 * inverseGap n))
    (hwidth : ∀ value ∈ (ProbComp.eval (source n)).support,
      (observe n value).length ≤ width n)
    (hbound : SavedPrediction.codeBound (base n).length (count n) c d (width n) + 1 ≤
      (params n).codeBound)
    (hrealize : ∀ state value, value ∈ (ProbComp.eval (source n)).support →
      ProbComp.eval ((fun code => evaluate code (observe n value)) <$>
        SequenceLearner.candidates (signedPredict evaluate)
          ((fun x => (observe n x, truth n x)) <$> source n)
          (base n) (count n) c d (width n) (params n) state) =
        ProbComp.eval (maskedSequencePredictor (source n) (observe n) (truth n)
          (fun x => SequenceLearner.mask (signedPredict evaluate) (params n) state
            (observe n x, truth n x))
          (count n) (test n) (observe n value)))
    (hdistinguish : ∀ state : State,
      (params n).delta ≤ density (ProbComp.eval (source n)) (params n).rate
        (fun x => state.margin (fun code x => signedPredict evaluate code (observe n x))
          (truth n) x - state.threshold) →
      (dyadicSize (count n) : ℝ) / inverseGap n ≤
        |Pr[OracleComp.replicate (count n) ((fun x => (observe n x, truth n x)) <$> source n)
            >>= test n] -
          Pr[OracleComp.replicate (count n) (maskedSample (source n) (observe n) (truth n)
            (fun x => SequenceLearner.mask (signedPredict evaluate) (params n) state
              (observe n x, truth n x))) >>= test n]|) :
    (Game.failProbability (ProbComp.eval (predictionGame
      (fun k => (fun x => (observe k x, truth k x)) <$> source k)
      (sequenceBoostingPredictor evaluate
        (fun k => (fun x => (observe k x, truth k x)) <$> source k)
        base count c d width inverseGap params) n)) : ℝ) ≤
      sequenceBoostingConcreteError (params n) (inverseGap n) := by
  have h := SequenceLearner.predict_error (source n) (observe n) (truth n) evaluate (base n)
    (count n) c d (width n) (inverseGap n) (params n) (test n) hparams hgap hgamma hwidth
    hbound hrealize hdistinguish
  have hlaw : ProbComp.eval (predictionGame
      (fun k => (fun x => (observe k x, truth k x)) <$> source k)
      (sequenceBoostingPredictor evaluate
        (fun k => (fun x => (observe k x, truth k x)) <$> source k)
        base count c d width inverseGap params) n) =
      ProbComp.eval (do
        let x ← source n
        (fun answer => answer == truth n x) <$> SequenceLearner.predict evaluate
          ((fun x => (observe n x, truth n x)) <$> source n)
          (base n) (count n) c d (width n) (inverseGap n) (params n) (observe n x)) := by
    simp only [pmf_norm, predictionGame, predictionExperiment, sequenceBoostingPredictor]
    rfl
  rw [Game.coe_failProbability, hlaw]
  exact h.trans (Real.le_coe_toNNReal _)

end BoostingConcreteGames

section FiniteControlDenseMask

/-- Concrete weak-learner failure witness from a finite-control prediction bound: there exists a
fixed finite-control profile `B` (independent of `n`) such that whenever `boostingConcreteError`
lies strictly below `1 - εSucc n B`, the weak learner `learn n` cannot meet its correlation
contract with failure at most `err n` on every `δ`-dense state. -/
theorem weakLearner_fails_of_succWithin {α : ℕ → Type} [∀ n, Fintype (α n)]
    (source : ∀ n, ProbComp (α n)) (observe : ∀ n, α n → List Bool) (truth : ∀ n, α n → Bool)
    (evaluate : List Bool → List Bool → Bool) (learn : ℕ → State → ProbComp (List Bool))
    (params : ℕ → Parameters)
    (hevaluate : ComputableInPolyTime (fun pair => evaluate pair.1 pair.2)
      (encProd encBits encBits) encBool)
    (hsource : IsPPTOn encUnary (encProd encBits encBool)
      (fun k => (fun x => (observe k x, truth k x)) <$> source k))
    (hlearn : IsPPTOn (encProd encUnary State.encoding) encBits (fun p => learn p.1 p.2))
    (hparams : ComputableInPolyTime params encUnary Parameters.encoding)
    {εSucc : ℕ → ControlProfile → ℝ≥0}
    (hsucc : Game.SuccWithin
      (fun A m => ProbComp.eval
        (predictionGame (fun k => (fun x => (observe k x, truth k x)) <$> source k) A m))
      WithinDistinguisherControl εSucc) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, (params n).Valid → ∀ {error : ℝ}, 0 ≤ error →
        (boostingConcreteError (params n) error : ℝ) < 1 - (εSucc n B : ℝ) →
        ∃ state : State,
          (params n).delta ≤ density (ProbComp.eval (source n)) (params n).rate
            (fun x => state.margin (fun code x => evaluate code (observe n x)) (truth n) x -
              state.threshold) ∧
          error < ((ProbComp.eval (learn n state)).toOuterMeasure
            {code | ¬ State.GoodPredictor (ProbComp.eval (source n))
              (fun code x => evaluate code (observe n x))
              (truth n) (params n) state code}).toReal := by
  obtain ⟨B, hB, hw⟩ := exists_withinDistinguisherControl_boostingTrainedPredictor
    hevaluate hsource hlearn hparams
  refine ⟨B, hB, fun n hvalid error herror hlt => ?_⟩
  by_contra hnone
  push Not at hnone
  have hup : (Game.succProbability (ProbComp.eval (predictionGame
      (fun k => (fun x => (observe k x, truth k x)) <$> source k)
      (boostingTrainedPredictor evaluate
        (fun k => (fun x => (observe k x, truth k x)) <$> source k) learn params) n)) : ℝ) ≤
      εSucc n B :=
    NNReal.coe_le_coe.mpr (hsucc n B _ (hw n))
  have hlow := one_sub_boostingConcreteError_le_succProbability_predictionGame source observe truth
    evaluate learn params hvalid herror hnone
  have hle : 1 - (boostingConcreteError (params n) error : ℝ) ≤ εSucc n B := hlow.trans hup
  linarith only [hle, hlt]

private theorem concrete_dense_mask_at {pair : SamplablePair}
    {test : ℕ → List (List Bool × Bool) → ProbComp Bool}
    {c d : ℕ} {evaluate : List Bool → List Bool → Bool}
    {width count numerator densityBound inverseGap : ℕ → ℕ}
    {params : ℕ → Parameters}
    {B : ControlProfile} {εSucc : ℕ → ControlProfile → ℝ≥0} {n : ℕ}
    (hsourceEq : ∀ k, ProbComp.eval
      ((fun x => (pair.encode k x.1, x.2)) <$> pair.latentSample k) =
        ProbComp.eval (pair.sample k))
    (hwidth : ∀ value ∈ (pair.joint n).support, (pair.encode n value.1).length ≤ width n)
    (hrealize : ∀ state (value : pair.Observation n × Bool), value ∈ (pair.joint n).support →
      ProbComp.eval ((fun code => evaluate code (pair.encode n value.1)) <$>
        SequenceLearner.candidates (signedPredict evaluate)
          ((fun x => (pair.encode n x.1, x.2)) <$> pair.latentSample n)
          (encUnary n) (count n) c d (width n) (params n) state) =
        ProbComp.eval (maskedSequencePredictor (pair.latentSample n)
          (fun value => pair.encode n value.1) Prod.snd
          (fun value => SequenceLearner.mask (signedPredict evaluate) (params n) state
            (pair.encode n value.1, value.2))
          (count n) (test n) (pair.encode n value.1)))
    (hparam : params n = SequenceLearner.parameters n (numerator n) (densityBound n)
      (inverseGap n) (SavedPrediction.codeBound (encUnary n).length (count n) c d (width n) + 1))
    (hvalid : (params n).Valid) (hgap : 0 < inverseGap n)
    (hmargin : (sequenceBoostingConcreteError (params n) (inverseGap n) : ℝ) <
      1 - (εSucc n B : ℝ))
    (hsucc : (Game.succProbability (ProbComp.eval (predictionGame pair.sample
      (sequenceBoostingPredictor evaluate
        (fun k => (fun x => (pair.encode k x.1, x.2)) <$> pair.latentSample k)
        encUnary count c d width inverseGap params) n)) : ℝ) ≤ εSucc n B) :
    ∃ mask : pair.Observation n × Bool → ProbComp Bool,
      (numerator n : ℝ) / dyadicSize (densityBound n) ≤ Pr[pair.latentSample n >>= mask] ∧
      (∀ value, 0 < Pr[mask value] →
        1 / (dyadicSize (2 * inverseGap n * dyadicSize (densityBound n)) : ℝ) ≤
          Pr[mask value]) ∧
      (Game.advantage
        (ProbComp.eval (OracleComp.replicate (count n) (pair.sample n) >>= test n))
        (ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
          (fun value => pair.encode n value.1) Prod.snd mask) >>= test n)) : ℝ) <
        (dyadicSize (count n) : ℝ) / inverseGap n := by
  let := Fintype.ofFinite (pair.Observation n)
  by_contra hnone
  have hdistinguish (state : State)
      (hdense : (params n).delta ≤ density (pair.joint n) (params n).rate
        (fun value => state.margin (fun code value =>
          signedPredict evaluate code (pair.encode n value.1)) Prod.snd value -
            state.threshold)) :
      (dyadicSize (count n) : ℝ) / inverseGap n ≤
        |Pr[OracleComp.replicate (count n)
            ((fun x => (pair.encode n x.1, x.2)) <$> pair.latentSample n) >>= test n] -
          Pr[OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
            (fun value => pair.encode n value.1) Prod.snd (fun value =>
              SequenceLearner.mask (signedPredict evaluate) (params n) state
                (pair.encode n value.1, value.2))) >>= test n]| := by
    let mask : pair.Observation n × Bool → ProbComp Bool := fun value =>
      SequenceLearner.mask (signedPredict evaluate) (params n) state
        (pair.encode n value.1, value.2)
    have hmass (value) (hpos : 0 < Pr[mask value]) :
        1 / (dyadicSize (2 * inverseGap n * dyadicSize (densityBound n)) : ℝ) ≤
          Pr[mask value] := by
      have hrate : (params n).rateBound = 2 * inverseGap n * dyadicSize (densityBound n) := by
        simp [hparam, SequenceLearner.parameters]
      rw [← hrate]
      exact ProbComp.inv_dyadicSize_le_eval_sampleDyadicCoin (params n).rateBound _ hpos
    have hdense' : (numerator n : ℝ) / dyadicSize (densityBound n) ≤
        Pr[pair.latentSample n >>= mask] := by
      have hnumEq : (numerator n : ℝ) / dyadicSize (densityBound n) = (params n).delta := by
        simp [hparam, Parameters.delta, Parameters.denominator, SequenceLearner.parameters]
      rw [hnumEq, ProbComp.eval_bind, pair.eval_latentSample, bind_apply_toReal]
      simpa only [mask, SequenceLearner.mask_probability, density, State.margin, State.votes]
        using hdense
    have hle := le_of_not_gt fun hlt => hnone ⟨mask, hdense', hmass, hlt⟩
    simpa only [Game.coe_advantage, Game.coe_succProbability, ProbComp.eval_bind,
      ProbComp.eval_replicate_congr (hsourceEq n) (count n)] using hle
  have hgamma : (params n).gamma ≤ 1 / (2 * inverseGap n) := by
    rw [hparam]; exact SequenceLearner.parameters_gamma_le _ _ _ _ _ (hparam ▸ hvalid) hgap
  have hbound : SavedPrediction.codeBound (encUnary n).length (count n) c d (width n) + 1 ≤
      (params n).codeBound := by simp [hparam, SequenceLearner.parameters]
  have hpred := failProbability_predictionGame_sequenceBoostingPredictor_le
    pair.latentSample (fun k value => pair.encode k value.1) (fun _ value => value.2)
    evaluate encUnary count c d width inverseGap params test hvalid hgap hgamma
    (by simpa only [pair.eval_latentSample] using hwidth) hbound
    (fun state value hvalue => hrealize state value
      (by simpa only [pair.eval_latentSample] using hvalue))
    (by simpa only [pair.eval_latentSample] using hdistinguish)
  have hgameEq :
      ProbComp.eval (predictionGame
        (fun k => (fun x => (pair.encode k x.1, x.2)) <$> pair.latentSample k)
        (sequenceBoostingPredictor evaluate
          (fun k => (fun x => (pair.encode k x.1, x.2)) <$> pair.latentSample k)
          encUnary count c d width inverseGap params) n) =
      ProbComp.eval (predictionGame pair.sample
        (sequenceBoostingPredictor evaluate
          (fun k => (fun x => (pair.encode k x.1, x.2)) <$> pair.latentSample k)
          encUnary count c d width inverseGap params) n) := by
    simp only [predictionGame, predictionExperiment, ProbComp.eval_bind, hsourceEq n]
  rw [hgameEq] at hpred
  have hcomp : (Game.succProbability (ProbComp.eval (predictionGame pair.sample
      (sequenceBoostingPredictor evaluate
        (fun k => (fun x => (pair.encode k x.1, x.2)) <$> pair.latentSample k)
        encUnary count c d width inverseGap params) n)) : ℝ) +
      (Game.failProbability (ProbComp.eval (predictionGame pair.sample
      (sequenceBoostingPredictor evaluate
        (fun k => (fun x => (pair.encode k x.1, x.2)) <$> pair.latentSample k)
        encUnary count c d width inverseGap params) n)) : ℝ) = 1 := by
    exact_mod_cast Game.succProbability_add_failProbability _
  linarith only [hsucc, hcomp, hpred, hmargin]

/-- **Concrete finite-control dense soft-mask theorem** (without `Eventually` or advice): given
any `SamplablePair`, any strict-PPT sequence test `test`, and polytime `(count, numerator,
densityBound, inverseGap)`, there exist fixed `(c, d, width)` and a fixed finite-control profile
`B` (`PolynomiallyBounded B.profile`) such that at every `n` where `numerator n` is a valid density
and `sequenceBoostingConcreteError` beats `1 - εSucc n B`, `pair` admits a `δ`-dense soft mask with
explicit pointwise probability floor and sequence distinguishing advantage `< 2^{count n} /
inverseGap n`. -/
theorem exists_concrete_dense_mask_of_succWithin {pair : SamplablePair}
    (test : ℕ → List (List Bool × Bool) → ProbComp Bool)
    (htest : IsPPTOn (encProd encUnary encLabeledSamples) encBool
      (fun input => test input.1 input.2))
    {count numerator densityBound inverseGap : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hnumerator : ComputableInPolyTime numerator encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hinverseGap : ComputableInPolyTime inverseGap encUnary encUnary)
    (hgap : ∀ n, 0 < inverseGap n)
    {εSucc : ℕ → ControlProfile → ℝ≥0}
    (hsucc : Game.SuccWithin
      (fun A m => ProbComp.eval (predictionGame pair.sample A m))
      WithinDistinguisherControl εSucc) :
    ∃ (c d : ℕ) (width : ℕ → ℕ) (B : ControlProfile),
      PolynomiallyBounded B.profile ∧ ComputableInPolyTime width encUnary encUnary ∧
      ∀ n, 0 < numerator n → numerator n ≤ dyadicSize (densityBound n) →
        let params := SequenceLearner.parameters n (numerator n) (densityBound n) (inverseGap n)
          (SavedPrediction.codeBound (encUnary n).length (count n) c d (width n) + 1)
        (sequenceBoostingConcreteError params (inverseGap n) : ℝ) < 1 - (εSucc n B : ℝ) →
        ∃ mask : pair.Observation n × Bool → ProbComp Bool,
          (numerator n : ℝ) / dyadicSize (densityBound n) ≤
            Pr[pair.latentSample n >>= mask] ∧
          (∀ value, 0 < Pr[mask value] →
            1 / (dyadicSize (2 * inverseGap n * dyadicSize (densityBound n)) : ℝ) ≤
              Pr[mask value]) ∧
          (Game.advantage
            (ProbComp.eval (OracleComp.replicate (count n) (pair.sample n) >>= test n))
            (ProbComp.eval (OracleComp.replicate (count n) (maskedSample (pair.latentSample n)
              (fun value => pair.encode n value.1) Prod.snd mask) >>= test n)) : ℝ) <
            (dyadicSize (count n) : ℝ) / inverseGap n := by
  let source : ℕ → ProbComp (List Bool × Bool) := fun n =>
    (fun value : pair.Observation n × Bool => (pair.encode n value.1, value.2)) <$>
      pair.latentSample n
  have hsourceEq (k : ℕ) : ProbComp.eval (source k) = ProbComp.eval (pair.sample k) := by
    simp only [source, ProbComp.eval_map, pair.eval_latentSample, pair.eval_sample]
  have hsource : IsPPTOn encUnary (encProd encBits encBool) source :=
    pair.efficient.congr fun k => (hsourceEq k).symm
  obtain ⟨sizeCoeff, sizeDegree, hsize⟩ := hsource.length_le
  let width : ℕ → ℕ := fun n => sizeCoeff * (n + 1) ^ sizeDegree
  have hwidth : ComputableInPolyTime width encUnary encUnary := by polytime [width]
  have hsize' (n : ℕ) (value : pair.Observation n × Bool)
      (hvalue : value ∈ (pair.joint n).support) : (pair.encode n value.1).length ≤ width n := by
    have h := hsize n (pair.encode n value.1, value.2)
      (by simpa only [source, ProbComp.eval_map, pair.eval_latentSample] using
        (PMF.mem_support_map_iff _ _ _).mpr ⟨value, hvalue, rfl⟩)
    simp only [length_encProd, encBits_apply, encBool_apply, List.length_singleton,
      encUnary_apply, List.length_replicate] at h
    dsimp only [width]
    lia
  obtain ⟨c, d, evaluate, hevaluate, hrealize⟩ := SequenceLearner.exists_evaluator htest
  let paramsFn : ℕ → Parameters := fun n =>
    SequenceLearner.parameters n (numerator n) (densityBound n) (inverseGap n)
      (SavedPrediction.codeBound (encUnary n).length (count n) c d (width n) + 1)
  have hparams : ComputableInPolyTime paramsFn encUnary Parameters.encoding :=
    SequenceLearner.isPolyTime_parameters (by polytime) hnumerator hdensity hinverseGap
      ((SavedPrediction.isPolyTime_codeBound c d
        (ComputableInPolyTime.encoding_length encUnary) hcount hwidth).unary_add' (.const 1))
  have hbase : ComputableInPolyTime encUnary encUnary encBits := by polytime
  obtain ⟨B, hB, hw⟩ := exists_withinDistinguisherControl_sequenceBoostingPredictor c d
    hevaluate hsource hbase hcount hwidth hinverseGap hparams
  refine ⟨c, d, width, B, hB, hwidth, fun n hnum hnumBound hmargin => ?_⟩
  have hup : (Game.succProbability (ProbComp.eval (predictionGame pair.sample
      (sequenceBoostingPredictor evaluate source encUnary count c d width inverseGap paramsFn)
      n)) : ℝ) ≤ εSucc n B := NNReal.coe_le_coe.mpr (hsucc n B _ (hw n))
  dsimp only [source] at hup
  exact concrete_dense_mask_at hsourceEq (hsize' n)
    (fun state value hvalue => hrealize n (pair.latentSample n)
      (fun value => pair.encode n value.1) Prod.snd (count n) (width n) (paramsFn n) state
      (pair.encode n value.1)
      (hsize' n value (by simpa only [pair.eval_latentSample] using hvalue)))
    rfl ⟨hnum, hnumBound⟩ (hgap n) hmargin hup

open Filter in
/-- Asymptotic recovery: concrete finite-control prediction success bounds `Game.SuccWithin` on
`predictionGame pair.sample` recover `SamplablePair.HasGap`. -/
theorem hasGap_of_succWithin_predictionGame {pair : SamplablePair} {gap : ℕ → ℝ}
    {εSucc : ℕ → ControlProfile → ℝ≥0}
    (hsucc : Game.SuccWithin (fun A n => ProbComp.eval (predictionGame pair.sample A n))
      WithinDistinguisherControl εSucc)
    (heventually : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ n in atTop, 2 * (εSucc n B : ℝ) - 1 ≤
        1 - PMF.conditionalEntropy (pair.joint n) - gap n) :
    pair.HasGap gap := by
  rw [SamplablePair.hasGap_iff_hasGapWithAdvice_nil, SamplablePair.hasGapWithAdvice_iff_word]
  intro adversary hadversary
  let wordAdv : Distinguisher := fun n word => adversary ((n, []), word)
  have hwordPPT : IsPPT encBool wordAdv :=
    hadversary.preprocess (input := encProd encUnary encBits)
      (prepare := fun p : ℕ × List Bool => ((p.1, []), p.2)) (by polytime)
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hwordPPT.on
  filter_upwards [heventually B hB] with n hn
  have hup : (Game.succProbability (ProbComp.eval (predictionGame pair.sample wordAdv n)) : ℝ) ≤
      εSucc n B := NNReal.coe_le_coe.mpr (hsucc n B wordAdv (hw n))
  rw [Game.coe_succProbability] at hup
  linarith only [hup, hn]

end FiniteControlDenseMask

section BoostingSharpness

/-- Uniform hidden-bit source with empty public observation, used as a zero-edge boosting
counterexample. -/
@[expose] noncomputable def fairBitSource (_ : ℕ) : ProbComp (List Bool × Bool) :=
  (fun b => ([], b)) <$> ProbComp.uniform Bool

/-- Deterministic evaluator returning the leading orientation/prediction bit of a stored code. -/
@[expose] def headEvaluate (code _ : List Bool) : Bool := code.headD false

/-- Constant weak learner emitting a trivial zero-correlation predictor description `[false]`. -/
@[expose] def constZeroLearner (_ : ℕ) (_ : State) : ProbComp (List Bool) := pure [false]

/-- Deterministic constant-`true` source with empty public observation. -/
@[expose] def deterministicTrueSource (_ : ℕ) : ProbComp (List Bool × Bool) := pure ([], true)

/-- Uniform strict-PPT predictor returning `true` on every observation. -/
@[expose] def constTruePredictor : Distinguisher := fun _ _ => pure true

/-- `fairBitSource` is uniformly strict PPT. -/
theorem isPPT_fairBitSource : IsPPTOn encUnary (encProd encBits encBool) fairBitSource := by
  unfold fairBitSource
  realize_ppt

/-- `headEvaluate` is deterministic polynomial time. -/
theorem isPolyTime_headEvaluate :
    ComputableInPolyTime (fun pair : List Bool × List Bool => headEvaluate pair.1 pair.2)
      (encProd encBits encBits) encBool := by
  unfold headEvaluate
  fun_prop

/-- `constZeroLearner` is uniformly strict PPT. -/
theorem isPPT_constZeroLearner :
    IsPPTOn (encProd encUnary State.encoding) encBits (fun p => constZeroLearner p.1 p.2) := by
  unfold constZeroLearner
  realize_ppt

/-- `constTruePredictor` is uniformly strict PPT. -/
theorem isPPT_constTruePredictor : IsPPT encBool constTruePredictor := by
  unfold IsPPT constTruePredictor
  realize_ppt

/-- Every predictor has exact success probability `1 / 2` on `fairBitSource`. -/
theorem succProbability_predictionGame_fairBitSource (A : Distinguisher) (n : ℕ) :
    Game.succProbability (ProbComp.eval (predictionGame fairBitSource A n)) = 1 / 2 := by
  have hbit (guess : Bool) :
      (ProbComp.eval (ProbComp.uniform Bool)).bind (fun b => PMF.pure (guess == b)) =
        ProbComp.eval (ProbComp.uniform Bool) := by
    ext x
    cases guess <;> cases x <;>
      simp [PMF.bind_apply, ProbComp.eval_uniform, PMF.uniformOfFintype_apply]
  have hgame : ProbComp.eval (predictionGame fairBitSource A n) =
      ProbComp.eval (ProbComp.uniform Bool) := by
    simp only [pmf_norm, predictionGame, predictionExperiment, fairBitSource]
    rw [PMF.bind_comm]
    simp only [hbit, PMF.bind_const]
  rw [hgame, Game.succProbability, ProbComp.eval_uniform, PMF.uniformOfFintype_apply]
  simp [Fintype.card_bool, ENNReal.toNNReal_ofNat, one_div]

/-- Every predictor has exact error probability `1 / 2` on `fairBitSource`. -/
theorem failProbability_predictionGame_fairBitSource (A : Distinguisher) (n : ℕ) :
    Game.failProbability (ProbComp.eval (predictionGame fairBitSource A n)) = 1 / 2 := by
  have h := Game.succProbability_add_failProbability
    (ProbComp.eval (predictionGame fairBitSource A n))
  rw [succProbability_predictionGame_fairBitSource] at h
  have hR := congrArg NNReal.toReal h
  rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hR
  exact NNReal.coe_injective (by
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith only [hR])

/-- Zero-edge boosting refutation: when the source bit is fair and independent of the observation,
any `Resource`/`Within` class admitting `boostingTrainedPredictor headEvaluate fairBitSource
constZeroLearner params` refutes every concrete error bound `ε n r₀ < 1 / 2`. -/
theorem not_succWithin_boostingError_fairBitSource {Resource : Type*}
    (params : ℕ → Parameters)
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀
      (boostingTrainedPredictor headEvaluate fairBitSource constZeroLearner params))
    (hε : ε n r₀ < 1 / 2) :
    ¬ Game.SuccWithin
        (fun A m => (ProbComp.eval (predictionGame fairBitSource A m)).map Bool.not) Within ε := by
  refine Game.SuccWithin.not_of_lt n r₀
    (boostingTrainedPredictor headEvaluate fairBitSource constZeroLearner params) hWithin ?_
  rw [Game.succProbability_not, failProbability_predictionGame_fairBitSource]
  exact hε

/-- Why boosting cannot beat `1 / 2` on `fairBitSource`: for every valid parameter choice,
`constZeroLearner`'s output `[false]` violates `State.GoodPredictor` at `State.initial` (weighted
correlation is `0 < params.gamma`). -/
theorem not_goodPredictor_constZeroLearner_fairBitSource {params : Parameters}
    (hparams : params.Valid) :
    ¬ State.GoodPredictor (ProbComp.eval (ProbComp.uniform Bool))
        (fun code _ => signedPredict headEvaluate code ([] : List Bool)) (fun b => b)
        params State.initial [false] := by
  intro hgood
  have hden : density (ProbComp.eval (ProbComp.uniform Bool)) params.rate
      (fun x => State.initial.margin
        (fun code _ => signedPredict headEvaluate code ([] : List Bool))
        (fun b => b) x - State.initial.threshold) = 1 := by
    simp [density, State.margin, State.initial, weight, ProbComp.eval_uniform,
      PMF.uniformOfFintype_apply]
  have hcorr : ∑ b : Bool, (ProbComp.eval (ProbComp.uniform Bool) b).toReal *
      (weight params.rate
        (State.initial.margin
          (fun code _ => signedPredict headEvaluate code ([] : List Bool))
          (fun b => b) b - State.initial.threshold) *
        signedVote
          (signedPredict headEvaluate ([false].take params.codeBound) ([] : List Bool)) b) =
      0 := by
    have hvote :
        signedPredict headEvaluate ([false].take params.codeBound) ([] : List Bool) = false := by
      cases params.codeBound <;> simp [signedPredict, headEvaluate]
    simp [State.margin, State.initial, weight, hvote, ProbComp.eval_uniform,
      PMF.uniformOfFintype_apply, signedVote]
  have hpos := hparams.gamma_pos
  simp only [State.GoodPredictor, hden, mul_one, hcorr] at hgood
  linarith only [hpos, hgood]

/-- Deterministic-source prediction sharpness: `constTruePredictor` succeeds with exact
probability `1` on `deterministicTrueSource`, refuting any `Game.SuccWithin` bound `< 1`. -/
theorem not_succWithin_predictionGame_deterministicTrue {Resource : Type*}
    (Within : ℕ → Resource → Distinguisher → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource} (hWithin : Within n r₀ constTruePredictor) (hε : ε n r₀ < 1) :
    ¬ Game.SuccWithin
        (fun A m => ProbComp.eval (predictionGame deterministicTrueSource A m)) Within ε := by
  refine Game.SuccWithin.not_of_lt n r₀ constTruePredictor hWithin ?_
  have hgame : ProbComp.eval (predictionGame deterministicTrueSource constTruePredictor n) =
      PMF.pure true := by
    simp [pmf_norm, predictionGame, predictionExperiment, deterministicTrueSource,
      constTruePredictor]
  simpa only [hgame, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
    using hε

/-- Insufficient confidence (`confidence = 0`) breaks the non-trivial `< 1` boosting regime. -/
theorem one_lt_boostingConcreteError_of_confidence_zero {params : Parameters}
    (hparams : params.Valid) (hconf : params.confidence = 0) {error : ℝ} (herror : 0 ≤ error) :
    1 < boostingConcreteError params error := by
  rw [← NNReal.coe_lt_coe, coe_boostingConcreteError hparams herror, NNReal.coe_one, hconf]
  have hmaj := hparams.majority_error_le
  have hdelta := hparams.delta_pos
  have hclock_nat : 4 ≤ params.clock := by
    dsimp only [Parameters.clock]
    have hprod : 1 ≤ params.inverseRate ^ 2 * params.denominator ^ 3 :=
      Nat.mul_pos (pow_pos params.inverseRate_pos 2) (pow_pos params.denominator_pos 3)
    nlinarith
  have hclock : (4 : ℝ) ≤ params.clock := by exact_mod_cast hclock_nat
  have hgrid : (1 : ℝ) ≤ dyadicSize params.predictionGridBound := by
    exact_mod_cast dyadicSize_pos params.predictionGridBound
  have hmul : (8 : ℝ) ≤ params.clock * (2 + error) := by
    nlinarith only [hclock, herror]
  rw [one_div] at hmaj
  norm_num
  linarith only [hmaj, hdelta, hgrid, hmul]

/-- Zero target density numerator (`¬ params.Valid`) causes `testMajority` to never stop
(`PMF.pure false`) regardless of the predictor's accuracy. -/
theorem eval_testMajority_zero_density_eq_false (confidence inverseTolerance densityDenominator : ℕ)
    (trial : ProbComp Bool) :
    ProbComp.eval (testMajority confidence inverseTolerance 0 densityDenominator trial) =
      PMF.pure false := by
  rw [testMajority, OracleComp.testProbabilityLT, ProbComp.eval_map]
  simp only [mul_zero, Nat.not_lt_zero, decide_false]
  exact PMF.map_const _ _

/-- Potential tightness: at zero margin, `potential_lower_bound` holds with exact equality. -/
theorem potential_zero_eq_lower_bound {rate : ℝ} (_hrate : 0 < rate) :
    potential rate 0 = 1 / (2 * rate) - 0 := by
  simp [potential_of_nonpos rate le_rfl]

end BoostingSharpness

end Cslib.Crypto.Pseudoentropy.Boosting

end
