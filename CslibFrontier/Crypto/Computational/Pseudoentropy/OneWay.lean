/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordDecoder
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Basic
public import CslibFrontier.Crypto.Computational.Pseudoentropy.HashPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Executable hashed-parity inverter and pseudoentropy prediction gap from one-wayness

This module implements the hashed-parity prediction-to-inversion reduction as a strict PPT word
program (`HashPair.wordInverter`) and derives the asymptotic pseudoentropy prediction gap from
uniform and nonuniform one-wayness.

The reduction samples one saved predictor tape, a hash length, a matrix, a guessed digest, and
decoder masks, then invokes the shared word decoder with the public fields and coins captured by
its callback. Because the executable reduction has polynomial loss, one-wayness makes its
inversion term negligible, leaving an inverse-polynomial gap between feasible prediction and the
entropy threshold relative to any fixed advice family (with the empty-advice case yielding the
uniform theorem).

## Main definitions

* `Cslib.Crypto.Pseudoentropy.HashPair.wordInverter`: the functional saved-coin reduction.
* `Cslib.Crypto.Pseudoentropy.HashPair.fixedPredictor`: one finite deterministic predictor.

## Main results

* `Cslib.Crypto.Pseudoentropy.HashPair.isPPTOn_wordInverter`: strict uniform PPT, with the
  evaluator, parameter and image computed from an arbitrary input.
* `Cslib.Crypto.Pseudoentropy.HashPair.wordInverter_eval`: the exact finite/list law.
* `Cslib.Crypto.Pseudoentropy.HashPair.word_prediction_entropy_le`: the complete reduction bound.
* `Cslib.Crypto.Pseudoentropy.HashPair.eventually_prediction_entropy_le_withAdvice`,
  `Cslib.Crypto.Pseudoentropy.HashPair.pair_hasGapWithAdvice`: the prediction gap relative to a
  fixed advice family.
* `Cslib.Crypto.OneWay.exists_pseudoentropyPair`,
  `Cslib.Crypto.NonuniformOneWay.exists_pseudoentropyPair`: every uniform (nonuniform) OWF gives
  an exactly samplable pair with an inverse-linear prediction gap against uniform predictors
  (predictors with polynomially bounded advice), including variable-length original images.

## References

* [T. Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*][Holenstein2006], Definition 4 and Section 4, Lemmas 3 and 4.
  We use the public matrix and dyadic-range variant proved in `Pseudoentropy.HashPair` and
  discharge the inversion hypothesis using hardness of inversion with fixed advice.

Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`, using typed
saved seeds, the tidy TM calculus, and nonnegative security games.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.HashPair

open ProbComp Probability BitString GoldreichLevin Turing.MultiTapeTM

/-- One polynomial tape budget covers all digest lengths and parity queries for an image. -/
def coinBudget (c d n imageLength : ℕ) : ℕ :=
  c * (2 * imageLength + 2 * (hashCount n * n) + 4 * hashCount n + 3 * n + 8) ^ d

/-- The shared tape budget is efficient in the parameter and image length. -/
@[fun_prop]
theorem computableInPolyTime_coinBudget {α : Type} {encode : α ↪ List Bool}
    {parameter length : α → ℕ} (c d : ℕ)
    (hparameter : ComputableInPolyTime parameter encode encUnary)
    (hlength : ComputableInPolyTime length encode encUnary) :
    ComputableInPolyTime (fun a => coinBudget c d (parameter a) (length a))
      encode encUnary := by
  realize_ppt [coinBudget]

/-- Call the saved-coin predictor on the complete public observation. -/
def predictWithCoins (evaluate : (ℕ × List Bool) → List Bool → Bool) (n : ℕ)
    (image : List Bool) (index : ℕ) (matrix digest coins query : List Bool) : Bool :=
  evaluate (n, wordObservation image index matrix digest query) coins

/-- Captured public fields and coins use their ordinary efficiency certificates. The evaluator may
itself depend on the captured input, for example on an advice word. The typed callback has a
uniformly polynomial bound on every supplied input, not only sampled words. -/
@[fun_prop]
theorem computableInPolyTime_predictWithCoins {α : Type} {encode : α ↪ List Bool}
    {evaluate : α → (ℕ × List Bool) → List Bool → Bool} {parameter index : α → ℕ}
    {image matrix digest coins query : α → List Bool}
    (hevaluate : ComputableInPolyTime (fun ((a, observation), tape) => evaluate a observation tape)
      (encProd (encProd encode (encProd encUnary encBits)) encBits) encBool)
    (hparameter : ComputableInPolyTime parameter encode encUnary)
    (himage : ComputableInPolyTime image encode encBits)
    (hindex : ComputableInPolyTime index encode encUnary)
    (hmatrix : ComputableInPolyTime matrix encode encBits)
    (hdigest : ComputableInPolyTime digest encode encBits)
    (hcoins : ComputableInPolyTime coins encode encBits)
    (hquery : ComputableInPolyTime query encode encBits) :
    ComputableInPolyTime (fun a => predictWithCoins (evaluate a) (parameter a) (image a)
      (index a) (matrix a) (digest a) (coins a) (query a)) encode encBool := by
  realize_ppt [predictWithCoins]

/-- Guess the unknown hash value and decode, using the same predictor coins for every query. -/
noncomputable def wordInverter (f : List Bool → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d degree : ℕ) : Inverter := fun n image => do
  let coins ← sampleList (coinBudget c d n image.length)
  let index ← sampleDyadicIndex (n + 6)
  let matrix ← sampleList (hashCount n * n)
  let digest ← sampleList (index + 1)
  let masks ← sampleList (maskCount n (precision degree n) * n)
  return wordDecode f (predictWithCoins evaluate n image index matrix digest coins)
    degree n image masks

/-- **The inverter with a captured evaluator** is one strict PPT program on any input type: the
evaluator, parameter and image may all be computed from the input, which may carry an advice
word. -/
@[program_certificate]
theorem isPPTOn_wordInverter {α : Type} {input : α ↪ List Bool} {f : List Bool → List Bool}
    {evaluate : α → (ℕ × List Bool) → List Bool → Bool} {parameter : α → ℕ}
    {image : α → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hevaluate : ComputableInPolyTime (fun ((a, observation), tape) => evaluate a observation tape)
      (encProd (encProd input (encProd encUnary encBits)) encBits) encBool)
    (hparameter : ComputableInPolyTime parameter input encUnary)
    (himage : ComputableInPolyTime image input encBits) (c d degree : ℕ) :
    IsPPTOn input encBits
      (fun a => wordInverter f (evaluate a) c d degree (parameter a) (image a)) := by
  realize_ppt [wordInverter]

/-- The tape budget covers every well-formed public observation at this dimension. -/
theorem observation_coinBudget_le (c d n : ℕ) (image : List Bool)
    (index : Fin (hashCount n)) (matrix : BitString (hashCount n * n))
    (digest : BitString (index.val + 1)) (query : BitString n) :
    c * ((encProd encUnary encBits (n, wordObservation image index.val (List.ofFn matrix)
      (List.ofFn digest) (List.ofFn query))).length + 1) ^ d ≤
        coinBudget c d n image.length := by
  refine Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d)
  simp only [wordObservation, length_encProd, encBits_apply, encUnary_apply, List.length_replicate,
    List.length_ofFn]
  have := index.isLt
  lia

/-- A common finite tape turns the word evaluator into a deterministic matrix predictor.
The finite image type is represented injectively when relating its inversion experiment. -/
def fixedPredictor {Image : Type*} (encodeImage : Image → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d n imageLength : ℕ)
    (coins : BitString (coinBudget c d n imageLength)) :
    MatrixPredictor n (hashCount n) Image := fun image index rows digest query =>
  predictWithCoins evaluate n (encodeImage image) index.val
    (List.ofFn ((blocksEquiv (m := hashCount n) (k := n)).symm rows))
    (List.ofFn digest) (List.ofFn coins) (List.ofFn query)

/-- Padding the saved tape to the common budget preserves every individual prediction law. -/
theorem fixedPredictor_distribution {Image : Type*} (encodeImage : Image → List Bool)
    (adversary : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input budget,
      c * ((encProd encUnary encBits (n, input)).length + 1) ^ d ≤ budget →
      ProbComp.eval (adversary n input) = (uniformList budget).map
        (evaluate (n, input)))
    (n imageLength : ℕ) (image : Image) (hlength : (encodeImage image).length = imageLength)
    (index : Fin (hashCount n)) (rows : Fin (hashCount n) → BitString n)
    (digest : BitString (index.val + 1)) (query : BitString n) :
    (PMF.uniformOfFintype (BitString (coinBudget c d n imageLength))).map
        (fun coins => fixedPredictor encodeImage evaluate c d n imageLength coins
          image index rows digest query) =
      ProbComp.eval (adversary n (wordObservation (encodeImage image) index.val
        (List.ofFn ((blocksEquiv (m := hashCount n) (k := n)).symm rows))
        (List.ofFn digest) (List.ofFn query))) := by
  rw [hrealize _ _ _ (hlength ▸ observation_coinBudget_le c d n (encodeImage image) index
    ((blocksEquiv (m := hashCount n) (k := n)).symm rows) digest query)]
  simp only [uniformList, PMF.map_comp, Function.comp_def, fixedPredictor, predictWithCoins]

/-- The word inverter agrees exactly with the finite inverter after encoding its output.
Only the image representation and its fixed width enter this statement. -/
theorem wordInverter_eval {n imageLength : ℕ} {Image : Type*} [DecidableEq Image]
    (f : List Bool → List Bool) (finiteFunction : BitString n → Image)
    (encodeImage : Image ↪ List Bool)
    (hf : ∀ x, f (List.ofFn x) = encodeImage (finiteFunction x))
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d degree : ℕ) (image : Image)
    (hlength : (encodeImage image).length = imageLength) :
    ProbComp.eval (wordInverter f evaluate c d degree n (encodeImage image)) =
      (do
        let coins ← PMF.uniformOfFintype (BitString (coinBudget c d n imageLength))
        matrixInverter finiteFunction (fixedPredictor encodeImage evaluate c d n imageLength coins)
          (precision degree n) image).map List.ofFn := by
  have hmatrix : uniformList (hashCount n * n) =
      (PMF.uniformOfFintype (Fin (hashCount n) → BitString n)).map
        (fun rows => List.ofFn ((blocksEquiv (m := hashCount n) (k := n)).symm rows)) := by
    rw [uniformList,
      ← PMF.uniformOfFintype_map_equiv (blocksEquiv (m := hashCount n) (k := n)).symm, PMF.map_comp]
    rfl
  have hdecode (predictor : List Bool → Bool) :
      (uniformList (maskCount n (precision degree n) * n)).bind
        (fun masks => PMF.pure (wordDecode f predictor degree n (encodeImage image) masks)) =
      (invertFixed finiteFunction (fun query => predictor (List.ofFn query))
        (maskCount n (precision degree n)) image).map List.ofFn := by
    change (uniformList _).map _ = _
    rw [uniform_wordDecode, show (fun bits => f (List.ofFn bits)) = encodeImage ∘ finiteFunction
      from funext hf, invertFixed_comp_injective finiteFunction encodeImage encodeImage.injective]
  simp only [wordInverter, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_sampleList, eval_sampleDyadicIndex, hlength]
  simp_rw [hdecode, hmatrix]
  simp only [pmf_norm, uniformList, matrixInverter, guessInverter]
  rfl

/-- The complete prediction game agrees with the finite experiment with one independent saved
tape. Moving that tape outside the experiment does not change the predictor's distribution. -/
theorem eval_predictionGame {n imageLength : ℕ} {Image : Type*}
    (f : List Bool → List Bool) (finiteFunction : BitString n → Image)
    (encodeImage : Image → List Bool)
    (hf : ∀ x, f (List.ofFn x) = encodeImage (finiteFunction x))
    (hlength : ∀ image, (encodeImage image).length = imageLength)
    (adversary : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input budget,
      c * ((encProd encUnary encBits (n, input)).length + 1) ^ d ≤ budget →
      ProbComp.eval (adversary n input) = (uniformList budget).map
        (evaluate (n, input))) :
    ProbComp.eval (predictionGame (sample f) adversary n) =
      (do
        let coins ← PMF.uniformOfFintype (BitString (coinBudget c d n imageLength))
        matrixPrediction finiteFunction (fixedPredictor encodeImage evaluate c d n imageLength
          coins)) := by
  simp only [pmf_norm, predictionGame, predictionExperiment,
    eval_sample f finiteFunction encodeImage hf, joint, Seed, ← PMF.uniformOfFintype_prod]
  rw [← PMF.uniformOfFintype_map_equiv (blocksEquiv (m := hashCount n) (k := n)).symm]
  simp only [PMF.bind_map, Function.comp_def, encodeObservation, prefixHash,
    Equiv.apply_symm_apply]
  simp_rw [← fixedPredictor_distribution encodeImage adversary evaluate c d hrealize n
    imageLength _ (hlength _), PMF.bind_map]
  simp only [Function.comp_def, matrixPrediction, PMF.map, PMF.monad_bind_eq_bind]
  pmf_swap

/-- The word one-wayness game is the finite inversion experiment under the same
image encoding. Success still means finding any preimage. -/
theorem eval_wordInversionGame {n imageLength : ℕ} {Image : Type*} [DecidableEq Image]
    (f : List Bool → List Bool) (finiteFunction : BitString n → Image)
    (encodeImage : Image ↪ List Bool)
    (hf : ∀ x, f (List.ofFn x) = encodeImage (finiteFunction x))
    (hlength : ∀ image, (encodeImage image).length = imageLength)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d degree : ℕ) :
    ProbComp.eval (inversionGame f (wordInverter f evaluate c d degree) n) =
      inversionExperiment (PMF.uniformOfFintype _) finiteFunction (fun image => do
        let coins ← PMF.uniformOfFintype (BitString (coinBudget c d n imageLength))
        matrixInverter finiteFunction
          (fixedPredictor encodeImage evaluate c d n imageLength coins)
          (precision degree n) image) := by
  simp only [pmf_norm, inversionGame, inversionExperiment, eval_sampleList, uniformList, hf]
  simp_rw [wordInverter_eval f finiteFunction encodeImage hf evaluate c d degree _ (hlength _)]
  simp only [pmf_norm, PMF.map, hf, beq_eq_decide, encodeImage.injective.eq_iff]

/-- Holenstein's entropy-versus-prediction bound for the executable word games. Every sampled
bit and decoder query is included in the inverter certified by `isPPTOn_wordInverter`. -/
theorem word_prediction_entropy_le {n imageLength : ℕ} {Image : Type*}
    [Finite Image]
    (f : List Bool → List Bool) (finiteFunction : BitString n → Image)
    (encodeImage : Image ↪ List Bool)
    (hf : ∀ x, f (List.ofFn x) = encodeImage (finiteFunction x))
    (hlength : ∀ image, (encodeImage image).length = imageLength)
    (adversary : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input budget,
      c * ((encProd encUnary encBits (n, input)).length + 1) ^ d ≤ budget →
      ProbComp.eval (adversary n input) = (uniformList budget).map
        (evaluate (n, input)))
    (degree : ℕ) (hp : 8 * hashCount n ≤ precision degree n) :
    2 * Pr[predictionGame (sample f) adversary n] - 1 +
        PMF.conditionalEntropy (joint (count := hashCount n) finiteFunction) ≤
      1 - 2 / (hashCount n : ℝ) + 128 * (dyadicSize (16 * hashCount n) : ℝ) ^ 2 *
        Pr[inversionGame f (wordInverter f evaluate c d degree) n] := by
  classical
  simp only [
    eval_predictionGame f finiteFunction encodeImage hf hlength adversary evaluate c d hrealize,
    eval_wordInversionGame f finiteFunction encodeImage hf hlength evaluate c d degree]
  exact matrixPrediction_entropy_le_of_coins finiteFunction (hashCount_ge n) _ _ _ hp

end Cslib.Crypto.Pseudoentropy.HashPair

end

public section

namespace Cslib.Crypto.Pseudoentropy.HashPair

open Probability BitString GoldreichLevin Filter Turing.MultiTapeTM
open scoped NNReal

/-- A single cubic precision suffices for all sufficiently large dimensions. -/
theorem precision_three_ge {n : ℕ} (hn : 8 ≤ n) :
    8 * hashCount n ≤ precision 3 n := by
  have hcount := hashCount_le n
  have hcube := Nat.mul_le_mul_right (n + 1) (Nat.pow_le_pow_left (show 9 ≤ n + 1 by omega) 2)
  simp only [precision, pow_succ, pow_zero, one_mul] at hcube ⊢
  omega

/-- A polynomially bounded advice family costs only a polynomial factor in the clock: a budget
polynomial in the advice-carrying encoding is dominated by one polynomial in the encoding of the
parameter and word alone. -/
private theorem exists_advice_budget_le {advice : ℕ → List Bool}
    (hadvice : PolynomiallyBounded (fun n => (advice n).length)) (c d : ℕ) :
    ∃ c' d' : ℕ, ∀ n word,
      c * ((encAdvisedInput ((n, advice n), word)).length + 1) ^ d ≤
        c' * ((encProd encUnary encBits (n, word)).length + 1) ^ d' := by
  have hpoly : PolyBounded (fun p : ℕ × List Bool => (encProd encUnary encBits p).length)
      (fun p => c * ((encAdvisedInput ((p.1, advice p.1), p.2)).length + 1) ^ d) := by
    obtain ⟨C, D, hC⟩ := polynomiallyBounded_iff_le.mp hadvice
    growth_poly [encAdvisedInput]
  obtain ⟨c', d', h⟩ := hpoly.exists_le
  exact ⟨c', d', fun n word => h (n, word)⟩

/-- **The prediction gap relative to fixed advice.** If inverting `f` is hard with a polynomially
bounded advice family, then every uniform strict PPT word predictor reading the same advice
eventually stays below the finite entropy threshold. The hashed-parity reduction turns the
predictor into an inverter that passes its advice through; the advice length enters only a
polynomial change of the predictor's coin budget. -/
theorem eventually_prediction_entropy_le_withAdvice {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {advice : ℕ → List Bool}
    (hhard : InversionHardWithAdvice f advice)
    (hadvice : PolynomiallyBounded (fun n => (advice n).length))
    {Image : ℕ → Type} [∀ n, Finite (Image n)]
    (finiteFunction : ∀ n, BitString n → Image n) (encodeImage : ∀ n, Image n ↪ List Bool)
    (hencode : ∀ n x, f (List.ofFn x) = encodeImage n (finiteFunction n x))
    (imageLength : ℕ → ℕ) (hlength : ∀ n image, (encodeImage n image).length = imageLength n)
    (adversary : (ℕ × List Bool) × List Bool → ProbComp Bool)
    (hPPT : IsPPTOn encAdvisedInput encBool adversary) :
    ∀ᶠ n in atTop, 2 * Pr[predictionGame (sample f)
        (fun n word => adversary ((n, advice n), word)) n] - 1 ≤
      1 - PMF.conditionalEntropy (joint (count := hashCount n) (finiteFunction n)) -
        1 / (hashCount n : ℝ) := by
  obtain ⟨c, d, evaluate, hefficient, _, hrealize⟩ := hPPT.exists_total_seeded_evaluator
  obtain ⟨c', d', hbudget⟩ := exists_advice_budget_le hadvice c d
  -- The inverter captures the advice word from its own input.
  let advisedEvaluate : (ℕ × List Bool) × List Bool → (ℕ × List Bool) → List Bool → Bool :=
    fun ((_, word), _) (m, observation) coins => evaluate ((m, word), observation) coins
  have hevaluate := hefficient.comp (show ComputableInPolyTime
    (fun ((((_, word), _), (m, observation)), tape) => (((m, word), observation), tape) :
      (((ℕ × List Bool) × List Bool) × (ℕ × List Bool)) × List Bool →
        ((ℕ × List Bool) × List Bool) × List Bool)
    (encProd (encProd encAdvisedInput (encProd encUnary encBits))
      encBits) (encProd encAdvisedInput encBits) by fun_prop)
  have := hhard.inversion_negligible _ (isPPTOn_wordInverter (evaluate := advisedEvaluate)
    (parameter := fun ((n, _), _) => n) (image := fun ((_, _), image) => image) hf hevaluate
    (by fun_prop) (by fun_prop) c' d' 3)
  have hloss : Negligible (fun n => 128 * (dyadicSize (16 * hashCount n) : ℝ≥0) ^ 2 *
      Game.succProbability (ProbComp.eval (inversionGame f
        (fun n image => wordInverter f (advisedEvaluate ((n, advice n), image)) c' d' 3 n image)
          n))) := by
    negligible
  filter_upwards [hloss.eventually_le_inv_polynomial hashCount_polynomiallyBounded
    (fun n => Nat.pos_of_ne_zero (NeZero.ne (hashCount n))), eventually_ge_atTop 8]
    with n hsmall hn
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast,
    Game.coe_succProbability] at hsmall
  have h := word_prediction_entropy_le f (finiteFunction n) (encodeImage n)
    (hencode n) (hlength n) (fun n word => adversary ((n, advice n), word))
    (fun (m, word) coins => evaluate ((m, advice m), word) coins) c' d'
    (fun m word budget hle => hrealize ((m, advice m), word) budget ((hbudget m word).trans hle))
    3 (precision_three_ge hn)
  rw [div_eq_mul_one_div (2 : ℝ), show Pr[inversionGame f (wordInverter f
      (fun (m, word) coins => evaluate ((m, advice m), word) coins) c' d' 3) n] =
      Pr[inversionGame f (fun n image =>
        wordInverter f (advisedEvaluate ((n, advice n), image)) c' d' 3 n image) n] from rfl] at h
  linarith only [h, hsmall]

/-- A function whose inversion is hard with a polynomially bounded advice family, and which has a
fixed image width at each parameter, gives a samplable pair whose gap holds against predictors with
the same advice. The gap is inverse-linear in the original input length. -/
theorem pair_hasGapWithAdvice {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {advice : ℕ → List Bool}
    (hhard : InversionHardWithAdvice f advice)
    (hadvice : PolynomiallyBounded (fun n => (advice n).length))
    {Image : ℕ → Type} [∀ n, Finite (Image n)]
    (finiteFunction : ∀ n, BitString n → Image n) (encodeImage : ∀ n, Image n ↪ List Bool)
    (hencode : ∀ n x, f (List.ofFn x) = encodeImage n (finiteFunction n x))
    (imageLength : ℕ → ℕ) (hlength : ∀ n image, (encodeImage n image).length = imageLength n) :
    (pair f hf finiteFunction encodeImage hencode).HasGapWithAdvice
      (fun n => 1 / (hashCount n : ℝ)) advice :=
  SamplablePair.hasGapWithAdvice_iff_word.mpr
    (eventually_prediction_entropy_le_withAdvice hf hhard hadvice finiteFunction encodeImage
      hencode imageLength hlength)

end Cslib.Crypto.Pseudoentropy.HashPair

namespace Cslib.Crypto

open Probability BitString Pseudoentropy Turing.MultiTapeTM

/-- The samplable pair of a function with a fixed output length: its gap holds against predictors
with any polynomially bounded advice family for which inverting the function is hard. -/
private theorem exists_pseudoentropyPair_of_fixedOutputLength {g : List Bool → List Bool}
    {length : ℕ → ℕ} (hg : ComputableInPolyTime g encBits encBits)
    (hlength : ∀ input, (g input).length = length input.length) :
    ∃ pair : SamplablePair, ∀ advice : ℕ → List Bool, InversionHardWithAdvice g advice →
      PolynomiallyBounded (fun n => (advice n).length) →
        pair.HasGapWithAdvice (fun n => 1 / (2 * ((n : ℝ) + 7))) advice := by
  let finiteFunction (n : ℕ) (x : BitString n) := ofList (length n) (g (List.ofFn x))
  let encodeImage (n : ℕ) : BitString (length n) ↪ List Bool :=
    ⟨List.ofFn, fun _ _ h => List.ofFn_inj.mp h⟩
  have hencode (n : ℕ) (x : BitString n) :
      g (List.ofFn x) = encodeImage n (finiteFunction n x) :=
    (ofFn_ofList (by simp [hlength])).symm
  refine ⟨HashPair.pair g hg finiteFunction encodeImage hencode, fun advice hhard hadvice =>
    (HashPair.pair_hasGapWithAdvice hg hhard hadvice finiteFunction encodeImage hencode length
      (fun _ _ => List.length_ofFn)).mono (fun n => ?_)⟩
  apply one_div_le_one_div_of_le
  · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (HashPair.hashCount n))
  · exact_mod_cast HashPair.hashCount_le n

/-- Every one-way word function yields an exactly samplable pseudoentropy pair with an explicit
inverse-polynomial prediction gap. Normalization handles arbitrary original output lengths. -/
theorem OneWay.exists_pseudoentropyPair {f : List Bool → List Bool} (hf : OneWay f) :
    ∃ pair : SamplablePair, pair.HasGap (fun n => 1 / (2 * ((n : ℝ) + 7))) := by
  obtain ⟨g, length, hg, hlength, _⟩ := hf.exists_fixedOutputLength
  obtain ⟨hpoly, hhard⟩ := oneWay_iff_inversionHardWithAdvice_nil.mp hg
  obtain ⟨pair, hpair⟩ := exists_pseudoentropyPair_of_fixedOutputLength hpoly hlength
  exact ⟨pair, SamplablePair.hasGap_iff_hasGapWithAdvice_nil.mpr
    (hpair _ hhard (PolynomiallyBounded.const 0))⟩

/-- Every nonuniformly one-way word function yields an exactly samplable pair whose
inverse-polynomial prediction gap holds against predictors with every polynomially bounded advice
family. -/
theorem NonuniformOneWay.exists_pseudoentropyPair {f : List Bool → List Bool}
    (hf : NonuniformOneWay f) :
    ∃ pair : SamplablePair, ∀ advice : ℕ → List Bool,
      PolynomiallyBounded (fun n => (advice n).length) →
        pair.HasGapWithAdvice (fun n => 1 / (2 * ((n : ℝ) + 7))) advice :=
  let ⟨_, _, hg, hlength, _⟩ := hf.exists_fixedOutputLength
  let ⟨pair, hpair⟩ := exists_pseudoentropyPair_of_fixedOutputLength hg.polyTime hlength
  ⟨pair, fun advice hadvice => hpair advice (hg.secure advice hadvice) hadvice⟩

end Cslib.Crypto

end
