/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
public import CslibFrontier.Crypto.Computational.GoldreichLevin.ListDecoding
public import CslibFrontier.Crypto.Computational.GoldreichLevin.Nonuniform
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PPT

/-!
# Concrete security for the Goldreich–Levin hard-core predicate and PRG

This module provides concrete `(t, ε)` security bounds, explicit inversion-advantage loss formulas,
concrete polynomial runtime schedules, and concrete-to-asymptotic recovery for the Goldreich–Levin
construction in `CslibFrontier.Crypto.Computational.GoldreichLevin` ([GoldreichLevin1989];
[Trevisan2009GL]; [Goldreich2007DraftR4], Theorem 7.7 and Proposition 8.9).

Two complementary concrete inversion reductions are certified as uniform strict PPT programs:

1. **Candidate-checking precision-`p` inverter (`wordInverterPrec`):** enumerates all
   `2 ^ maskCount n p ≤ 4 * n * p ^ 2 + 2` majority-vote candidates and checks each against `f`,
   achieving `|Pr[parityPrediction] - 1 / 2| ≤ 1 / p + 8 * Pr[invert]` (inversion success
   `≥ ε / 8` at candidate-list and query complexity `O(n / ε ^ 2)`).
2. **Single-candidate random-guess inverter (`randomGuessInverterPrec`):** samples one uniform
   parity guess `g ← BitString (maskCount n p)` without querying `f`, making the exact quadratic
   `ε ^ 2 / (36 * n)` fixed-preimage recovery bound and the exact cubic `ε ^ 3 / (80 * n)`
   average-case inversion bound explicit (`bias ^ 3 ≤ 80 * n * δ`).

Both reductions lift to `Game.IndistinguishableWithin` and `Game.SuccWithin` over
`Game.WithinTimeUpTo` (with explicit non-zero image-length bounds `imgLen`, never hardcoded to `0`)
and compose with explicit deterministic machine-time overhead through `paddedPredictor` and
`hardCorePredictor` to yield concrete `(t, ε)` PRG security for `GoldreichLevin.generator` and
asymptotic recovery of `OneWay`, `HardCore`, and `PseudorandomGenerator`.

## Main definitions

* `Cslib.Crypto.GoldreichLevin.encSeededPredictorInput`: named encoding for seeded predictor inputs
  `((n, input), coins)`.
* `Cslib.Crypto.GoldreichLevin.wordDecodePrec`,
  `Cslib.Crypto.GoldreichLevin.wordInverterPrec`: fixed-precision candidate-checking word decoder
  and inverter.
* `Cslib.Crypto.GoldreichLevin.randomGuessInverterPrec`: fixed-precision single-candidate
  random-guess inverter (requiring zero evaluations of `f`).

## Main results

* `Cslib.Crypto.GoldreichLevin.isPPT_wordInverterPrec`,
  `Cslib.Crypto.GoldreichLevin.isPPT_randomGuessInverterPrec`: uniform strict PPT certificates.
* `Cslib.Crypto.GoldreichLevin.randomCandidate_success_ge`,
  `Cslib.Crypto.GoldreichLevin.randomCandidate_maskCount_success_ge_sq`: exact `1 / 2 ^ (k + 1)`
  and `ε ^ 2 / (36 * n)` fixed-`x` recovery bounds.
* `Cslib.Crypto.GoldreichLevin.wordInverterPrec_advantage_le`,
  `Cslib.Crypto.GoldreichLevin.wordInverterPrec_success_ge`: concrete `1 / p + 8 * Pr[invert]` and
  `ε / 8` candidate-checking inversion bounds.
* `Cslib.Crypto.GoldreichLevin.randomGuessInverterPrec_success_ge`,
  `Cslib.Crypto.GoldreichLevin.randomGuessInverterPrec_advantage_le`,
  `Cslib.Crypto.GoldreichLevin.randomGuessInverterPrec_success_ge_cube`,
  `Cslib.Crypto.GoldreichLevin.parityPrediction_cube_le_of_succWithin`: exact
  `ε / (8 * (4 * n * p ^ 2 + 2))` and `ε ^ 3 / (80 * n)` concrete inversion bounds.
* `Cslib.Crypto.GoldreichLevin.exists_withinTimeUpTo_wordInverterPrec`,
  `Cslib.Crypto.GoldreichLevin.exists_withinTimeUpTo_randomGuessInverterPrec`: explicit monotone
  polynomial halting step schedules.
* `Cslib.Crypto.GoldreichLevin.indistinguishableWithin_parityPrediction_of_wordInverterPrec`,
  `Cslib.Crypto.GoldreichLevin.indistinguishableWithin_parityPrediction_of_randomGuess`,
  `Cslib.Crypto.GoldreichLevin.indistinguishableWithin_paddedPrediction_of_parity`,
  `Cslib.Crypto.GoldreichLevin.indistinguishableWithin_generator_of_paddedPrediction`: concrete
  `(t, ε)` `Game.IndistinguishableWithin` transfer theorems.
* `Cslib.Crypto.GoldreichLevin.oneWay_of_succWithin`,
  `Cslib.Crypto.GoldreichLevin.hardCore_padded_of_succWithin`,
  `Cslib.Crypto.GoldreichLevin.pseudorandomGenerator_of_concrete`: concrete-to-asymptotic recovery.

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989].
* [L. Trevisan, *CS276 Lecture 12: Goldreich–Levin*][Trevisan2009GL].
* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*, March 2007 draft
  `r4.pdf`][Goldreich2007DraftR4], Theorem 7.7 and Proposition 8.9.
-/

public section

namespace Cslib.Crypto.GoldreichLevin

open Probability BitString Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Fixed-precision polynomial-time mask enumeration -/

private theorem enumList_maskCount_const_size_polynomial (p : ℕ) :
    PolynomiallyBounded (fun n => (encList encBits (enumList (maskCount n p))).length) := by
  simp only [length_encList_enumList]
  have hpow : PolynomiallyBounded (fun n => 2 ^ maskCount n p) :=
    (show PolynomiallyBounded (fun n => 4 * n * p ^ 2 + 2) by fun_prop).mono_of_le
      fun n => guessCount_maskCount_le n p
  have hmc : PolynomiallyBounded (fun n => maskCount n p) :=
    (show PolynomiallyBounded (fun n => 2 * n * p ^ 2 + 1) by fun_prop).mono_of_le
      fun n => maskCount_le n p
  fun_prop

private theorem polyTime_enumList_maskCount_const {α : Type} {input : α ↪ List Bool}
    {parameter : α → ℕ} (hparameter : ComputableInPolyTime parameter input encUnary) (p : ℕ) :
    ComputableInPolyTime (fun a => enumList (maskCount (parameter a) p))
      input (encList encBits) := by
  have h : ComputableInPolyTime (fun n : ℕ => enumList (maskCount n p))
      encUnary (encList encBits) := by
    refine ComputableInPolyTime.bitsEnumList (by unfold maskCount; fun_prop)
      (enumList_maskCount_const_size_polynomial p) fun n => ?_
    simp only [encUnary_apply, List.length_replicate, length_encList_enumList, le_refl]
  exact h.comp hparameter

private theorem polyTime_nonzeroSelectors_maskCount_const {α : Type} {input : α ↪ List Bool}
    {parameter : α → ℕ} (hparameter : ComputableInPolyTime parameter input encUnary) (p : ℕ) :
    ComputableInPolyTime (fun a => nonzeroSelectors (maskCount (parameter a) p))
      input (encList encBits) := by
  unfold nonzeroSelectors
  exact ComputableInPolyTime.filterWithInput (polyTime_enumList_maskCount_const hparameter p)
    (by fun_prop)

/-! ### Fixed-precision candidate-checking decoder and inverter -/

/-- Fixed-precision Goldreich–Levin word decoder: enumerate all `2 ^ maskCount dimension p`
majority-vote candidates from `masks` and return the first valid `f`-preimage of `image`. -/
@[expose] def wordDecodePrec (f : List Bool → List Bool) (predictor : List Bool → Bool)
    (p dimension : ℕ) (image masks : List Bool) : List Bool :=
  wordCheckCandidates f dimension image (wordCandidates predictor dimension
    (listRows (maskCount dimension p) dimension masks)
    (enumList (maskCount dimension p)))

/-- `wordDecodePrec` is computable in deterministic polynomial time for any fixed precision `p`. -/
theorem polyTime_wordDecodePrec {α : Type} {input : α ↪ List Bool} {f : List Bool → List Bool}
    {predictor : α → List Bool → Bool} {dimension : α → ℕ} {image masks : α → List Bool}
    (p : ℕ) (hf : ComputableInPolyTime f encBits encBits)
    (hpredictor : ComputableInPolyTime (fun q : α × List Bool => predictor q.1 q.2)
      (encProd input encBits) encBool)
    (hdimension : ComputableInPolyTime dimension input encUnary)
    (himage : ComputableInPolyTime image input encBits)
    (hmasks : ComputableInPolyTime masks input encBits) :
    ComputableInPolyTime (fun a => wordDecodePrec f (predictor a) p (dimension a)
      (image a) (masks a)) input encBits := by
  unfold wordDecodePrec
  exact polyTime_wordCheckCandidates hf hdimension himage
    (polyTime_wordCandidates hpredictor hdimension
      (ComputableInPolyTime.bitsRowsWithInput (by unfold maskCount; fun_prop) hdimension hmasks)
      (polyTime_enumList_maskCount_const hdimension p))

/-- `wordDecodePrec` agrees pointwise with finite candidate checking at mask count
`maskCount dimension p`. -/
theorem wordDecodePrec_eq_ofFn (f : List Bool → List Bool) (predictor : List Bool → Bool)
    (p dimension : ℕ) (image masks : List Bool) :
    wordDecodePrec f predictor p dimension image masks =
      List.ofFn (checkCandidates (fun bits => f (List.ofFn bits)) image
        (candidateList (fun query => predictor (List.ofFn query))
          (block (ofList (maskCount dimension p * dimension) masks)))) := by
  simp only [wordDecodePrec, listRows_eq_ofFn, wordCandidates_eq_map]
  exact wordCheckCandidates_eq_ofFn f image _

/-- Under uniform mask bits, `wordDecodePrec` realizes `invertFixed` at `maskCount dimension p`. -/
theorem uniform_wordDecodePrec (f : List Bool → List Bool) (predictor : List Bool → Bool)
    (p dimension : ℕ) (image : List Bool) :
    (uniformList (maskCount dimension p * dimension)).map
        (wordDecodePrec f predictor p dimension image) =
      (invertFixed (n := dimension) (fun bits => f (List.ofFn bits))
        (fun query => predictor (List.ofFn query)) (maskCount dimension p) image).map
          List.ofFn := by
  rw [invertFixed, ← uniformList_blocks]
  simp only [PMF.map_comp, Function.comp_def]
  congr 1 with masks : 1
  exact wordDecodePrec_eq_ofFn f predictor p dimension image masks

/-- Fixed-precision Goldreich–Levin candidate-checking inverter: sample a random sign, one saved
predictor seed, and `maskCount n p` base masks, then run `wordDecodePrec`. -/
@[expose] noncomputable def wordInverterPrec (f : List Bool → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d p : ℕ) : Inverter :=
  fun n image => do
    let flip ← ProbComp.uniform Bool
    let coins ← BitString.sampleList (coinBudget c d n image.length)
    let masks ← BitString.sampleList (maskCount n p * n)
    return wordDecodePrec f (fun query => evaluate (n, image ++ query) coins ^^ flip)
      p n image masks

/-- Named encoding for a seeded predictor evaluator input `((n, input), coins)` as unary security
parameter, input bit word, and private coin-tape word. -/
abbrev encSeededPredictorInput : ((ℕ × List Bool) × List Bool) ↪ List Bool :=
  encProd (encProd encUnary encBits) encBits

private theorem polyTime_signedPredict {α : Type} {encIn : α ↪ List Bool}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (hevaluate : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => evaluate q.1 q.2)
      encSeededPredictorInput encBool)
    {getN : α → ℕ} {getImage getCoins : α → List Bool} {getFlip : α → Bool}
    (hN : ComputableInPolyTime getN encIn encUnary)
    (hImage : ComputableInPolyTime getImage encIn encBits)
    (hCoins : ComputableInPolyTime getCoins encIn encBits)
    (hFlip : ComputableInPolyTime getFlip encIn encBool) :
    ComputableInPolyTime
      (fun q : α × List Bool =>
        evaluate (getN q.1, getImage q.1 ++ q.2) (getCoins q.1) ^^ getFlip q.1)
      (encProd encIn encBits) encBool := by
  have hp := ComputableInPolyTime.id' (encIn := encProd encIn encBits)
  have hprepare := ((hN.comp hp.fst').prod
    (ComputableInPolyTime.bitsAppend (hImage.comp hp.fst') hp.snd')).prod (hCoins.comp hp.fst')
  exact ComputableInPolyTime.bool_xor.comp ((hevaluate.comp hprepare).prod (hFlip.comp hp.fst'))

/-- `wordInverterPrec` is uniform strict PPT for every fixed precision `p`. -/
@[program_certificate]
theorem isPPT_wordInverterPrec {f : List Bool → List Bool}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hevaluate : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => evaluate q.1 q.2)
      encSeededPredictorInput encBool)
    (c d p : ℕ) : IsPPT encBits (wordInverterPrec f evaluate c d p) := by
  let EIn := encProd (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits
  have hpredict : ComputableInPolyTime
      (fun q : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool =>
        evaluate (q.1.1.1.1.1, q.1.1.1.1.2 ++ q.2) q.1.1.2 ^^ q.1.1.1.2)
      (encProd EIn encBits) encBool :=
    polyTime_signedPredict (encIn := EIn) hevaluate
      (getN := fun s => s.1.1.1.1) (getImage := fun s => s.1.1.1.2)
      (getCoins := fun s => s.1.2) (getFlip := fun s => s.1.1.2)
      (by dsimp only [EIn]; fun_prop) (by dsimp only [EIn]; fun_prop)
      (by dsimp only [EIn]; fun_prop) (by dsimp only [EIn]; fun_prop)
  have hdecode : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × Bool) × List Bool) × List Bool =>
        wordDecodePrec f (fun query => evaluate (q.1.1.1.1, q.1.1.1.2 ++ query) q.1.2 ^^ q.1.1.2)
          p q.1.1.1.1 q.1.1.1.2 q.2) EIn encBits :=
    polyTime_wordDecodePrec p hf hpredict (by dsimp only [EIn]; fun_prop)
      (by dsimp only [EIn]; fun_prop) (by dsimp only [EIn]; fun_prop)
  unfold wordInverterPrec
  apply IsPPTOn.isPPT
  apply (isPPTOn_uniform_bool (encProd encUnary encBits)).bind_with
  refine (ComputableInPolyTime.sampleList (by unfold coinBudget; fun_prop)).bind_with ?_
  simpa only [bind_pure_comp] using
    (ComputableInPolyTime.sampleList (by unfold maskCount; fun_prop)).map_with hdecode

/-- `wordInverterPrec` realizes `invertSigned` at mask count `maskCount n p`. -/
theorem wordInverterPrec_eval (f : List Bool → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d p n : ℕ) (image : List Bool) :
    ProbComp.eval (wordInverterPrec f evaluate c d p n image) =
      (invertSigned (fun bits => f (List.ofFn bits)) (fixedPredictor evaluate c d n)
        (fun image => PMF.uniformOfFintype (BitString (coinBudget c d n image.length)))
        (maskCount n p) image).map List.ofFn := by
  simp only [pmf_norm, wordInverterPrec, ProbComp.eval_uniform, BitString.eval_sampleList,
    invertSigned, invert]
  congr 1 with flip : 1
  rw [uniformList, PMF.bind_map]
  congr 1 with seed : 1
  simpa only [PMF.map, fixedPredictor, Function.comp_def] using
    uniform_wordDecodePrec f (fun query => evaluate (n, image ++ query) (List.ofFn seed) ^^ flip)
      p n image

/-- Exact correspondence between `inversionGame` on `wordInverterPrec` and `inversionExperiment`. -/
theorem eval_wordInversionGamePrec (f : List Bool → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d p n : ℕ) :
    ProbComp.eval (inversionGame f (wordInverterPrec f evaluate c d p) n) =
      inversionExperiment (PMF.uniformOfFintype (BitString n)) (fun bits => f (List.ofFn bits))
        (invertSigned (fun bits => f (List.ofFn bits)) (fixedPredictor evaluate c d n)
          (fun image => PMF.uniformOfFintype (BitString (coinBudget c d n image.length)))
          (maskCount n p)) := by
  simp only [pmf_norm, inversionGame, BitString.eval_sampleList, uniformList, inversionExperiment,
    wordInverterPrec_eval]

/-- **Concrete fixed-precision candidate-checking bound**: for any `p > 0`, parity prediction bias
is at most `1 / p + 8 * Pr[inversionGame f (wordInverterPrec f evaluate c d p) n]`, using at most
`4 * n * p ^ 2 + 2` candidates. -/
theorem wordInverterPrec_advantage_le (f : List Bool → List Bool) (adversary : Distinguisher)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input, ProbComp.eval (adversary n input) =
      (uniformList (c * ((encProd encUnary encBits (n, input)).length + 1) ^ d)).map
        (evaluate (n, input)))
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    |Pr[parityPredictionGame f adversary n] - 1 / 2| ≤
      1 / (p : ℝ) + 8 * Pr[inversionGame f (wordInverterPrec f evaluate c d p) n] := by
  simp only [eval_parityPredictionGame f adversary evaluate c d hrealize,
    eval_wordInversionGamePrec f]
  exact invertSigned_advantage_le _ _ _ p hp

/-- **Concrete `ε / 8` inversion lower bound for `wordInverterPrec`**: whenever `0 < ε`,
`1 / p ≤ ε`, and `ε ≤ |Pr[parityPredictionGame f adversary n] - 1 / 2|`, `wordInverterPrec` inverts
`f` with probability at least `ε / 8`. -/
theorem wordInverterPrec_success_ge (f : List Bool → List Bool) (adversary : Distinguisher)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input, ProbComp.eval (adversary n input) =
      (uniformList (c * ((encProd encUnary encBits (n, input)).length + 1) ^ d)).map
        (evaluate (n, input)))
    {p : ℕ} (hp : 0 < p) {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hpε : 1 / (p : ℝ) ≤ ε)
    (hbias : ε ≤ |Pr[parityPredictionGame f adversary n] - 1 / 2|) :
    ε / 8 ≤ Pr[inversionGame f (wordInverterPrec f evaluate c d p) n] := by
  have hsuff : (n : ℝ) ≤ 2 * (ε / 2) ^ 2 * (2 ^ maskCount n p - 1 : ℕ) :=
    (maskCount_sufficient n p hp).trans (by gcongr)
  simp only [eval_parityPredictionGame f adversary evaluate c d hrealize,
    eval_wordInversionGamePrec f] at hbias ⊢
  exact invertSigned_success_ge _ _ _ ε hε (maskCount_pos n p) hbias hsuff

/-! ### Exact `ε ^ 2` fixed-preimage and `ε ^ 3` average-case single-candidate inversion -/

/-- **Exact `1 / 2 ^ (k + 1)` single-candidate recovery bound**: if a deterministic predictor has
agreement at least `1 / 2 + ε` with `x` and `n ≤ 2 * ε ^ 2 * (2 ^ k - 1)`, then sampling `k`
uniform base masks and one uniform parity guess recovers `x` with probability at least
`1 / 2 ^ (k + 1)`. -/
theorem randomCandidate_success_ge {n k : ℕ} (predictor : BitString n → Bool) (x : BitString n)
    {ε : ℝ} (hε : 0 < ε) (hk : 0 < k) (hagree : 1 / 2 + ε ≤ agreement predictor x)
    (hsize : (n : ℝ) ≤ 2 * ε ^ 2 * (2 ^ k - 1 : ℕ)) :
    1 / (2 : ℝ) ^ (k + 1) ≤
      (((PMF.uniformOfFintype ((Fin k → BitString n) × BitString k)).map
        (fun mg => decide (candidate predictor mg.1 mg.2 = x))) true).toReal := by
  classical
  have hcount := card_mul_le_two_mul_sum_card_candidate_eq
    (X := Unit) (fun _ => predictor) (fun _ => x) ε hε hk hsize {()} (by simpa using hagree)
  have hsum_eq : (∑ mg : (Fin k → BitString n) × BitString k,
      Finset.card (Finset.univ.filter fun _ : Unit => candidate predictor mg.1 mg.2 = x)) =
      Finset.card (Finset.univ.filter fun mg : (Fin k → BitString n) × BitString k =>
        candidate predictor mg.1 mg.2 = x) := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun mg _ => ?_
    by_cases h : candidate predictor mg.1 mg.2 = x <;> simp [h]
  rw [Finset.card_singleton, one_mul, hsum_eq] at hcount
  have hprob :
      (((PMF.uniformOfFintype ((Fin k → BitString n) × BitString k)).map
        (fun mg => decide (candidate predictor mg.1 mg.2 = x))) true).toReal =
      ((Finset.univ.filter fun mg : (Fin k → BitString n) × BitString k =>
        candidate predictor mg.1 mg.2 = x).card : ℝ) /
        (Fintype.card (Fin k → BitString n) * (2 : ℝ) ^ k) := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, BitString.card, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have hfilt : (∑ a : (Fin k → BitString n) × BitString k,
        if true = decide (candidate predictor a.1 a.2 = x) then
          ((Fintype.card (Fin k → BitString n) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k)⁻¹ else 0) =
        ((Finset.univ.filter fun mg : (Fin k → BitString n) × BitString k =>
          candidate predictor mg.1 mg.2 = x).card : ℝ≥0∞) *
          ((Fintype.card (Fin k → BitString n) : ℝ≥0∞) * (2 : ℝ≥0∞) ^ k)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact congrArg (Nat.cast (R := ℝ≥0∞)) (congrArg Finset.card
        (Finset.filter_congr fun mg _ => by rw [eq_comm, decide_eq_true_eq]))
    rw [hfilt, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_eq_mul_inv]
  rw [hprob, div_le_div_iff₀ (by positivity) (by
    have hpos : (0 : ℝ) < Fintype.card (Fin k → BitString n) := Nat.cast_pos.mpr Fintype.card_pos
    positivity)]
  have hcast : (Fintype.card (Fin k → BitString n) : ℝ) ≤
      2 * ((Finset.univ.filter fun mg : (Fin k → BitString n) × BitString k =>
        candidate predictor mg.1 mg.2 = x).card : ℝ) := by exact_mod_cast hcount
  rw [pow_succ]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]

/-- **Exact `ε ^ 2 / (36 * n)` fixed-preimage recovery bound**: for `1 ≤ n` and `0 < ε ≤ 1`,
setting `p = ⌈1 / ε⌉` and `k = maskCount n p` recovers a `(1 / 2 + ε)`-correlated `x : BitString n`
in a single random-guess run with probability at least `ε ^ 2 / (36 * n)`. -/
theorem randomCandidate_maskCount_success_ge_sq {n : ℕ} (hn : 1 ≤ n)
    (predictor : BitString n → Bool) (x : BitString n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hagree : 1 / 2 + ε ≤ agreement predictor x) :
    ε ^ 2 / (36 * (n : ℝ)) ≤
      (((PMF.uniformOfFintype ((Fin (maskCount n (Nat.ceil (1 / ε))) → BitString n) ×
        BitString (maskCount n (Nat.ceil (1 / ε))))).map
        (fun mg => decide (candidate predictor mg.1 mg.2 = x))) true).toReal := by
  set p := Nat.ceil (1 / ε)
  have h1ε : (1 : ℝ) ≤ 1 / ε := (one_le_div hε).mpr hε1
  have hp_ge : 1 / ε ≤ (p : ℝ) := Nat.le_ceil (1 / ε)
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp_ge
    exact_mod_cast this
  have hp_le : (p : ℝ) ≤ 2 / ε := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ε by positivity)
    have htwo : 1 / ε + 1 / ε = 2 / ε := by ring
    linarith [h1ε, hlt.le, htwo]
  have hinv_le : 1 / (p : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
    have := mul_le_mul_of_nonneg_left hp_ge hε.le
    rw [mul_one_div_cancel hε.ne'] at this
    linarith
  have hsize : (n : ℝ) ≤ 2 * ε ^ 2 * (2 ^ maskCount n p - 1 : ℕ) := by
    refine (maskCount_sufficient n p hp_pos).trans ?_
    have hhalf : (1 / (p : ℝ)) / 2 ≤ ε := by linarith
    gcongr
  refine le_trans ?_ (randomCandidate_success_ge predictor x hε (maskCount_pos n p) hagree hsize)
  have hpow : ((2 : ℝ) ^ (maskCount n p + 1)) ≤ 36 * (n : ℝ) / ε ^ 2 := by
    have hgc : (2 : ℝ) ^ maskCount n p ≤ 4 * (n : ℝ) * (p : ℝ) ^ 2 + 2 := by
      exact_mod_cast guessCount_maskCount_le n p
    have hpsq : (p : ℝ) ^ 2 ≤ 4 / ε ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hp_le 2
      simpa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using this
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    rw [pow_succ]
    have hmul : 4 * (n : ℝ) * (p : ℝ) ^ 2 ≤ 16 * (n : ℝ) / ε ^ 2 := by
      calc 4 * (n : ℝ) * (p : ℝ) ^ 2 ≤ 4 * (n : ℝ) * (4 / ε ^ 2) := by gcongr
        _ = 16 * (n : ℝ) / ε ^ 2 := by ring
    have htwo : (2 : ℝ) ≤ 2 * (n : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hcomb : 16 * (n : ℝ) / ε ^ 2 + 2 * (n : ℝ) / ε ^ 2 = 18 * (n : ℝ) / ε ^ 2 := by ring
    have h36 : (18 * (n : ℝ) / ε ^ 2) * 2 = 36 * (n : ℝ) / ε ^ 2 := by ring
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have := mul_le_mul_of_nonneg_left hpow (sq_nonneg ε)
  rwa [mul_div_cancel₀ _ (by positivity)] at this

/-- **Single-candidate random-guess Goldreich–Levin inverter**: samples a random sign, one saved
predictor seed, `maskCount n p` base masks, and one uniform parity guess, outputting the single
majority-vote candidate without evaluating `f`. -/
@[expose] noncomputable def randomGuessInverterPrec
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d p : ℕ) : Inverter :=
  fun n image => do
    let flip ← ProbComp.uniform Bool
    let coins ← BitString.sampleList (coinBudget c d n image.length)
    let masks ← BitString.sampleList (maskCount n p * n)
    let guess ← BitString.sampleList (maskCount n p)
    return wordCandidate (fun query => evaluate (n, image ++ query) coins ^^ flip)
      n (listRows (maskCount n p) n masks) (nonzeroSelectors (maskCount n p)) guess

/-- `randomGuessInverterPrec` is uniform strict PPT for every fixed precision `p`. -/
@[program_certificate]
theorem isPPT_randomGuessInverterPrec {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (hevaluate : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => evaluate q.1 q.2)
      encSeededPredictorInput encBool)
    (c d p : ℕ) : IsPPT encBits (randomGuessInverterPrec evaluate c d p) := by
  let EIn := encProd (encProd (encProd (encProd (encProd encUnary encBits) encBool) encBits)
    encBits) encBits
  have hpredict : ComputableInPolyTime
      (fun q : (((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
        evaluate (q.1.1.1.1.1.1, q.1.1.1.1.1.2 ++ q.2) q.1.1.1.2 ^^ q.1.1.1.1.2)
      (encProd EIn encBits) encBool :=
    polyTime_signedPredict (encIn := EIn) hevaluate
      (getN := fun s => s.1.1.1.1.1) (getImage := fun s => s.1.1.1.1.2)
      (getCoins := fun s => s.1.1.2) (getFlip := fun s => s.1.1.1.2)
      (by dsimp only [EIn]; fun_prop) (by dsimp only [EIn]; fun_prop)
      (by dsimp only [EIn]; fun_prop) (by dsimp only [EIn]; fun_prop)
  have hdim : ComputableInPolyTime
      (fun q : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool =>
        q.1.1.1.1.1) EIn encUnary := by dsimp only [EIn]; fun_prop
  have hrows : ComputableInPolyTime
      (fun q : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool =>
        listRows (maskCount q.1.1.1.1.1 p) q.1.1.1.1.1 q.1.2) EIn (encList encBits) :=
    ComputableInPolyTime.bitsRowsWithInput (by unfold maskCount; fun_prop) hdim
      (by dsimp only [EIn]; fun_prop)
  have hcand : ComputableInPolyTime
      (fun q : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool =>
        wordCandidate (fun query => evaluate (q.1.1.1.1.1, q.1.1.1.1.2 ++ query) q.1.1.2 ^^
          q.1.1.1.2) q.1.1.1.1.1 (listRows (maskCount q.1.1.1.1.1 p) q.1.1.1.1.1 q.1.2)
          (nonzeroSelectors (maskCount q.1.1.1.1.1 p)) q.2) EIn encBits :=
    polyTime_wordCandidate hpredict hdim hrows
      (polyTime_nonzeroSelectors_maskCount_const hdim p) (by dsimp only [EIn]; fun_prop)
  unfold randomGuessInverterPrec
  apply IsPPTOn.isPPT
  apply (isPPTOn_uniform_bool (encProd encUnary encBits)).bind_with
  apply (ComputableInPolyTime.sampleList (by unfold coinBudget; fun_prop)).bind_with
  apply (ComputableInPolyTime.sampleList (by unfold maskCount; fun_prop)).bind_with
  simpa only [bind_pure_comp] using
    (ComputableInPolyTime.sampleList (by unfold maskCount; fun_prop)).map_with hcand

private noncomputable def invertRandomGuessFixed {n : ℕ} (predictor : BitString n → Bool)
    (k : ℕ) : PMF (BitString n) :=
  (PMF.uniformOfFintype ((Fin k → BitString n) × BitString k)).map
    fun mg => candidate predictor mg.1 mg.2

private noncomputable def invertRandomGuess {n : ℕ} {Image : Type*} {Coins : Image → Type*}
    (predictor : (image : Image) → Coins image → BitString n → Bool)
    (coins : (image : Image) → PMF (Coins image)) (k : ℕ) (image : Image) : PMF (BitString n) :=
  (coins image).bind fun seed => invertRandomGuessFixed (predictor image seed) k

private noncomputable def invertRandomGuessSigned {n : ℕ} {Image : Type*} {Coins : Image → Type*}
    (predictor : (image : Image) → Coins image → BitString n → Bool)
    (coins : (image : Image) → PMF (Coins image)) (k : ℕ) (image : Image) : PMF (BitString n) := do
  let flip ← PMF.uniformOfFintype Bool
  invertRandomGuess (fun y seed r => predictor y seed r ^^ flip) coins k image

private theorem eval_randomGuessInverterPrec (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (c d p n : ℕ) (image : List Bool) :
    ProbComp.eval (randomGuessInverterPrec evaluate c d p n image) =
      (invertRandomGuessSigned (fixedPredictor evaluate c d n)
        (fun image => PMF.uniformOfFintype (BitString (coinBudget c d n image.length)))
        (maskCount n p) image).map List.ofFn := by
  simp only [pmf_norm, randomGuessInverterPrec, ProbComp.eval_uniform, BitString.eval_sampleList,
    invertRandomGuessSigned, invertRandomGuess, invertRandomGuessFixed]
  congr 1 with flip : 1
  rw [uniformList, PMF.bind_map]
  congr 1 with seed : 1
  dsimp only [Function.comp_apply]
  rw [← PMF.uniformOfFintype_prod, ← uniformList_blocks, PMF.map_bind, PMF.bind_map]
  congr 1 with masks : 1
  dsimp only [Function.comp_apply]
  rw [uniformList, PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1 with guess : 1
  simp only [Function.comp_apply, listRows_eq_ofFn, wordCandidate_eq_ofFn, fixedPredictor]

private theorem eval_inversionGame_randomGuessInverterPrec (f : List Bool → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d p n : ℕ) :
    ProbComp.eval (inversionGame f (randomGuessInverterPrec evaluate c d p) n) =
      inversionExperiment (PMF.uniformOfFintype (BitString n)) (fun bits => f (List.ofFn bits))
        (invertRandomGuessSigned (fixedPredictor evaluate c d n)
          (fun image => PMF.uniformOfFintype (BitString (coinBudget c d n image.length)))
          (maskCount n p)) := by
  simp only [pmf_norm, inversionGame, BitString.eval_sampleList, uniformList, inversionExperiment,
    eval_randomGuessInverterPrec]

private theorem invertRandomGuessFixed_success_ge {n k : ℕ} {Image : Type*} [BEq Image]
    [LawfulBEq Image] (f : BitString n → Image) (predictor : BitString n → Bool) (x : BitString n)
    {ε : ℝ} (hε : 0 < ε) (hk : 0 < k) (hagree : 1 / 2 + ε ≤ agreement predictor x)
    (hsize : (n : ℝ) ≤ 2 * ε ^ 2 * (2 ^ k - 1 : ℕ)) :
    1 / (2 : ℝ) ^ (k + 1) ≤
      (((invertRandomGuessFixed predictor k).map (fun z => f z == f x)) true).toReal := by
  have h1 := randomCandidate_success_ge predictor x hε hk hagree hsize
  refine h1.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  simp only [invertRandomGuessFixed, PMF.map_comp, PMF.map_apply]
  refine tsum_le_tsum fun mg => ?_
  by_cases h : candidate predictor mg.1 mg.2 = x
  · simp [h]
  · simp [h]

private theorem invertRandomGuess_success_ge {n k : ℕ} {Image : Type*} [BEq Image]
    [LawfulBEq Image] {Coins : Image → Type*} [∀ image, Finite (Coins image)]
    (f : BitString n → Image)
    (predictor : (image : Image) → Coins image → BitString n → Bool)
    (coins : (image : Image) → PMF (Coins image)) {ε : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (h : 1 / 2 + ε ≤ (parityPredictionExperiment f predictor coins true).toReal)
    (hsize : (n : ℝ) ≤ 2 * (ε / 2) ^ 2 * (2 ^ k - 1 : ℕ)) :
    ε / (4 * (2 : ℝ) ^ k) ≤
      (inversionExperiment (PMF.uniformOfFintype (BitString n)) f
        (invertRandomGuess predictor coins k) true).toReal := by
  classical
  let _ (image : Image) := Fintype.ofFinite (Coins image)
  have hpoint (x : BitString n) (seed : Coins (f x)) :
      agreement (predictor (f x) seed) x ≤ 1 / 2 + ε / 2 +
        (2 : ℝ) ^ (k + 1) *
          (((invertRandomGuessFixed (predictor (f x) seed) k).map (f · == f x)) true).toReal := by
    by_cases hg : 1 / 2 + ε / 2 ≤ agreement (predictor (f x) seed) x
    · have hrec := invertRandomGuessFixed_success_ge f (predictor (f x) seed) x
        (by positivity) hk hg hsize
      have hmul : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) *
          (((invertRandomGuessFixed (predictor (f x) seed) k).map (f · == f x)) true).toReal := by
        have := mul_le_mul_of_nonneg_left hrec (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))
        rwa [mul_one_div_cancel (by positivity)] at this
      linarith [agreement_le_one (predictor (f x) seed) x]
    · have hnn : 0 ≤ (((invertRandomGuessFixed (predictor (f x) seed) k).map
          (f · == f x)) true).toReal := ENNReal.toReal_nonneg
      have hmul : 0 ≤ (2 : ℝ) ^ (k + 1) * (((invertRandomGuessFixed (predictor (f x) seed) k).map
          (f · == f x)) true).toReal := mul_nonneg (by positivity) hnn
      linarith
  have hbound : (parityPredictionExperiment f predictor coins true).toReal ≤ 1 / 2 + ε / 2 +
      (2 : ℝ) ^ (k + 1) * (inversionExperiment (PMF.uniformOfFintype _) f
        (invertRandomGuess predictor coins k) true).toReal := by
    simp only [parityPredictionExperiment, inversionExperiment_eq_bind_map, invertRandomGuess,
      PMF.monad_bind_eq_bind, PMF.map_bind, PMF.bind_apply_toReal, ← agreement_eq_probability]
    exact PMF.sum_le_affine _ fun x => PMF.sum_le_affine _ (hpoint x)
  rw [div_le_iff₀ (by positivity)]
  rw [pow_succ] at hbound
  linarith

private theorem invertRandomGuessSigned_success_ge {n k : ℕ} {Image : Type*} [BEq Image]
    [LawfulBEq Image] {Coins : Image → Type*} [∀ image, Finite (Coins image)]
    (f : BitString n → Image)
    (predictor : (image : Image) → Coins image → BitString n → Bool)
    (coins : (image : Image) → PMF (Coins image)) {ε : ℝ} (hε : 0 < ε) (hk : 0 < k)
    (h : ε ≤ |(parityPredictionExperiment f predictor coins true).toReal - 1 / 2|)
    (hsize : (n : ℝ) ≤ 2 * (ε / 2) ^ 2 * (2 ^ k - 1 : ℕ)) :
    ε / (8 * (2 : ℝ) ^ k) ≤
      (inversionExperiment (PMF.uniformOfFintype (BitString n)) f
        (invertRandomGuessSigned predictor coins k) true).toReal := by
  have hsplit : (inversionExperiment (PMF.uniformOfFintype (BitString n)) f
        (invertRandomGuessSigned predictor coins k) true).toReal =
      (1 / 2) * (inversionExperiment (PMF.uniformOfFintype (BitString n)) f
        (invertRandomGuess predictor coins k) true).toReal +
      (1 / 2) * (inversionExperiment (PMF.uniformOfFintype (BitString n)) f
        (invertRandomGuess (fun y seed r => !(predictor y seed r)) coins k) true).toReal := by
    unfold invertRandomGuessSigned
    simp only [PMF.monad_bind_eq_bind]
    rw [inversionExperiment_bind, PMF.bind_apply_toReal]
    simp [PMF.uniformOfFintype_apply, add_comm, one_div]
  rw [hsplit]
  have hnn (p) : 0 ≤ (inversionExperiment (PMF.uniformOfFintype (BitString n)) f p true).toReal :=
    ENNReal.toReal_nonneg
  rcases (le_abs.mp h).symm with hneg | hpos
  · have hcomp : (parityPredictionExperiment f (fun y seed r => !(predictor y seed r)) coins
        true).toReal = 1 - (parityPredictionExperiment f predictor coins true).toReal := by
      have hnot : parityPredictionExperiment f (fun y seed r => !(predictor y seed r)) coins =
          (parityPredictionExperiment f predictor coins).map Bool.not := by
        have hb (a b : Bool) : ((!a) == b) = !(a == b) := by cases a <;> cases b <;> rfl
        simp only [parityPredictionExperiment, PMF.monad_bind_eq_bind, PMF.map_bind, PMF.map_comp,
          Function.comp_def, hb]
      rw [hnot]
      change (Game.succProbability ((parityPredictionExperiment f predictor coins).map Bool.not) :
        ℝ) = _
      rw [Game.succProbability_not, Game.failProbability_eq,
        NNReal.coe_sub (Game.succProbability_le_one _)]
      rfl
    have hi := invertRandomGuess_success_ge f (fun y seed r => !(predictor y seed r)) coins hε hk
      (by rw [hcomp]; linarith) hsize
    have hnn0 := hnn (invertRandomGuess predictor coins k)
    have : ε / (8 * (2 : ℝ) ^ k) = (1 / 2) * (ε / (4 * (2 : ℝ) ^ k)) := by ring
    linarith
  · have hi := invertRandomGuess_success_ge f predictor coins hε hk (by linarith) hsize
    have hnn0 := hnn (invertRandomGuess (fun y seed r => !(predictor y seed r)) coins k)
    have : ε / (8 * (2 : ℝ) ^ k) = (1 / 2) * (ε / (4 * (2 : ℝ) ^ k)) := by ring
    linarith

/-- **Concrete `ε / (8 * (4 * n * p ^ 2 + 2))` inversion bound for `randomGuessInverterPrec`**:
when `1 / p ≤ ε ≤ |Pr[parityPredictionGame f adversary n] - 1 / 2|`, a single random-guess run
inverts `f` with probability at least `ε / (8 * (4 * n * p ^ 2 + 2))`. -/
theorem randomGuessInverterPrec_success_ge (f : List Bool → List Bool) (adversary : Distinguisher)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input, ProbComp.eval (adversary n input) =
      (uniformList (c * ((encProd encUnary encBits (n, input)).length + 1) ^ d)).map
        (evaluate (n, input)))
    {p : ℕ} (hp : 0 < p) {n : ℕ} {ε : ℝ} (hε : 0 < ε) (hpε : 1 / (p : ℝ) ≤ ε)
    (hbias : ε ≤ |Pr[parityPredictionGame f adversary n] - 1 / 2|) :
    ε / (8 * (4 * (n : ℝ) * (p : ℝ) ^ 2 + 2)) ≤
      Pr[inversionGame f (randomGuessInverterPrec evaluate c d p) n] := by
  have hsuff : (n : ℝ) ≤ 2 * (ε / 2) ^ 2 * (2 ^ maskCount n p - 1 : ℕ) :=
    (maskCount_sufficient n p hp).trans (by gcongr)
  have hpow : (2 : ℝ) ^ maskCount n p ≤ 4 * (n : ℝ) * (p : ℝ) ^ 2 + 2 := by
    exact_mod_cast guessCount_maskCount_le n p
  have hstep : ε / (8 * (4 * (n : ℝ) * (p : ℝ) ^ 2 + 2)) ≤ ε / (8 * (2 : ℝ) ^ maskCount n p) :=
    div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
  refine hstep.trans ?_
  simp only [eval_parityPredictionGame f adversary evaluate c d hrealize,
    eval_inversionGame_randomGuessInverterPrec f] at hbias ⊢
  exact invertRandomGuessSigned_success_ge _ _ _ hε (maskCount_pos n p) hbias hsuff

/-- **Concrete linear-in-precision bound for `randomGuessInverterPrec`**: for every `p > 0`,
prediction bias is at most `1 / p + 8 * (4 * n * p ^ 2 + 2) * Pr[invert]`. -/
theorem randomGuessInverterPrec_advantage_le (f : List Bool → List Bool) (adversary : Distinguisher)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input, ProbComp.eval (adversary n input) =
      (uniformList (c * ((encProd encUnary encBits (n, input)).length + 1) ^ d)).map
        (evaluate (n, input)))
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    |Pr[parityPredictionGame f adversary n] - 1 / 2| ≤
      1 / (p : ℝ) +
        8 * (4 * (n : ℝ) * (p : ℝ) ^ 2 + 2) *
          Pr[inversionGame f (randomGuessInverterPrec evaluate c d p) n] := by
  set bias := |Pr[parityPredictionGame f adversary n] - 1 / 2|
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  by_cases h : 1 / (p : ℝ) ≤ bias
  · have hb : 0 < bias := lt_of_lt_of_le (by positivity) h
    have hi := randomGuessInverterPrec_success_ge f adversary evaluate c d hrealize hp hb h le_rfl
    have hmul : bias ≤ 8 * (4 * (n : ℝ) * (p : ℝ) ^ 2 + 2) *
        Pr[inversionGame f (randomGuessInverterPrec evaluate c d p) n] := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hi
    linarith [show (0 : ℝ) < 1 / (p : ℝ) by positivity]
  · have hnn : 0 ≤ Pr[inversionGame f (randomGuessInverterPrec evaluate c d p) n] :=
      ENNReal.toReal_nonneg
    have hprod : 0 ≤ 8 * (4 * (n : ℝ) * (p : ℝ) ^ 2 + 2) *
        Pr[inversionGame f (randomGuessInverterPrec evaluate c d p) n] :=
      mul_nonneg (by positivity) hnn
    linarith

/-- **Exact `ε ^ 3 / (80 * n)` concrete inversion lower bound**: for `1 ≤ n` and any positive
prediction bias `ε ≤ |Pr[parityPredictionGame f adversary n] - 1 / 2|`, setting `p = ⌈1 / ε⌉`
yields `ε ^ 3 / (80 * n) ≤ Pr[inversionGame f (randomGuessInverterPrec evaluate c d p) n]`. -/
theorem randomGuessInverterPrec_success_ge_cube (f : List Bool → List Bool)
    (adversary : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input, ProbComp.eval (adversary n input) =
      (uniformList (c * ((encProd encUnary encBits (n, input)).length + 1) ^ d)).map
        (evaluate (n, input)))
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hbias : ε ≤ |Pr[parityPredictionGame f adversary n] - 1 / 2|) :
    ε ^ 3 / (80 * (n : ℝ)) ≤
      Pr[inversionGame f (randomGuessInverterPrec evaluate c d (Nat.ceil (1 / ε))) n] := by
  have hεhalf : ε ≤ 1 / 2 := by
    have h0 : 0 ≤ Pr[parityPredictionGame f adversary n] := ENNReal.toReal_nonneg
    have h1 : Pr[parityPredictionGame f adversary n] ≤ 1 := PMF.toReal_apply_le_one _ _
    have habs : |Pr[parityPredictionGame f adversary n] - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  set p := Nat.ceil (1 / ε)
  have hp_ge : 1 / ε ≤ (p : ℝ) := Nat.le_ceil (1 / ε)
  have hp_pos : 0 < p := by
    have : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le (by positivity) hp_ge
    exact_mod_cast this
  have hinv_le : 1 / (p : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by exact_mod_cast hp_pos)]
    have := mul_le_mul_of_nonneg_left hp_ge hε.le
    rw [mul_one_div_cancel hε.ne'] at this
    linarith
  have hp_le : (p : ℝ) ≤ 3 / (2 * ε) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / ε by positivity)
    have h1 : (1 : ℝ) ≤ 1 / (2 * ε) := by
      rw [one_le_div (by positivity)]; linarith
    have hsplit : 1 / ε + 1 / (2 * ε) = 3 / (2 * ε) := by field_simp; ring
    linarith
  have hden : 4 * (n : ℝ) * (p : ℝ) ^ 2 + 2 ≤ 10 * (n : ℝ) / ε ^ 2 := by
    have hpsq : (p : ℝ) ^ 2 ≤ 9 / (4 * ε ^ 2) := by
      have := pow_le_pow_left₀ (by positivity) hp_le 2
      have hsq : (3 / (2 * ε)) ^ 2 = 9 / (4 * ε ^ 2) := by ring
      rwa [hsq] at this
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : (2 : ℝ) ≤ (n : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc 4 * (n : ℝ) * (p : ℝ) ^ 2 + 2
        ≤ 4 * (n : ℝ) * (9 / (4 * ε ^ 2)) + 2 := by gcongr
      _ = 9 * (n : ℝ) / ε ^ 2 + 2 := by field_simp
      _ ≤ 9 * (n : ℝ) / ε ^ 2 + (n : ℝ) / ε ^ 2 := by linarith
      _ = 10 * (n : ℝ) / ε ^ 2 := by ring
  have hfrac : ε ^ 3 / (80 * (n : ℝ)) ≤ ε / (8 * (4 * (n : ℝ) * (p : ℝ) ^ 2 + 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 8 * ε ^ 3)
    have hlhs : 8 * ε ^ 3 * (10 * (n : ℝ) / ε ^ 2) = ε * (80 * (n : ℝ)) := by field_simp; ring
    linarith
  exact hfrac.trans (randomGuessInverterPrec_success_ge f adversary evaluate c d hrealize
    hp_pos hε hinv_le hbias)

/-- **Cubic bias upper bound from concrete `Game.SuccWithin` one-wayness**: for `1 ≤ n`, if `f`
is concretely one-way (`Game.SuccWithin`) at image-length bound `imgLen` and the single-candidate
random-guess inverter at precision `⌈1 / bias⌉` halts within `t` steps, then
`bias ^ 3 ≤ 80 * n * δ n t`. -/
theorem parityPrediction_cube_le_of_succWithin (f : List Bool → List Bool)
    (imgLen : ℕ → ℕ) {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame f inv n))
      (Game.WithinTimeUpTo encBits imgLen) δ)
    (adversary : Distinguisher) (evaluate : (ℕ × List Bool) → List Bool → Bool) (c d : ℕ)
    (hrealize : ∀ n input, ProbComp.eval (adversary n input) =
      (uniformList (c * ((encProd encUnary encBits (n, input)).length + 1) ^ d)).map
        (evaluate (n, input)))
    {n : ℕ} (hn : 1 ≤ n) {t : ℕ}
    (htime : 0 < Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary n)) →
      Game.WithinTimeUpTo encBits imgLen n t
        (randomGuessInverterPrec evaluate c d
          (Nat.ceil (1 / (Game.guessingAdvantage
            (ProbComp.eval (parityPredictionGame f adversary n)) : ℝ))))) :
    (Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary n))) ^ 3 ≤
      (80 * n : ℝ≥0) * δ n t := by
  rw [← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
    NNReal.coe_natCast, Game.coe_guessingAdvantage, Game.coe_succProbability]
  set b := |Pr[parityPredictionGame f adversary n] - 1 / 2|
  by_cases hb : 0 < b
  · have hb_nn :
        0 < Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary n)) := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_zero, Game.coe_guessingAdvantage,
        Game.coe_succProbability]
      exact hb
    have hcube := randomGuessInverterPrec_success_ge_cube f adversary evaluate c d hrealize
      hn hb le_rfl
    have htime' : Game.WithinTimeUpTo encBits imgLen n t
        (randomGuessInverterPrec evaluate c d (Nat.ceil (1 / b))) := by
      simpa only [Game.coe_guessingAdvantage, Game.coe_succProbability] using htime hb_nn
    have hle : Pr[inversionGame f (randomGuessInverterPrec evaluate c d (Nat.ceil (1 / b))) n] ≤
        (δ n t : ℝ) := by
      simpa only [Game.coe_succProbability] using NNReal.coe_le_coe.mpr (hOWF n t _ htime')
    have hdiv : b ^ 3 / (80 * (n : ℝ)) ≤ (δ n t : ℝ) := hcube.trans hle
    rwa [div_le_iff₀ (by positivity), mul_comm] at hdiv
  · have hb0 : b = 0 := le_antisymm (not_lt.mp hb) (abs_nonneg _)
    rw [hb0]
    norm_num
    positivity

/-! ### Explicit polynomial halting step schedules and `Game.IndistinguishableWithin` bounds -/

private theorem exists_monotone_withinTimeUpTo {β : Type} {output : β ↪ List Bool}
    {prog : ℕ → List Bool → ProbComp β} (hPPT : IsPPT output prog) (auxLen : ℕ → ℕ) :
    ∃ T : ℕ → ℕ → ℕ,
      PolyBounded (fun p : ℕ × ℕ => p.1 + p.2) (Function.uncurry T) ∧
      ComputesInTime output T prog ∧
      ∀ n, Game.WithinTimeUpTo output auxLen n (T n (auxLen n)) prog := by
  obtain ⟨T₀, hT₀pb, hT₀⟩ := isPPT_iff_exists_polyBounded_computesInTime.mp hPPT
  obtain ⟨c, d, hle⟩ := hT₀pb.exists_le
  have hcomp : ComputesInTime output (fun n m => c * (n + m + 1) ^ d) prog :=
    hT₀.mono fun n m => hle (n, m)
  refine ⟨fun n m => c * (n + m + 1) ^ d,
    PolyBounded.of_forall_le c d (fun _ => le_rfl), hcomp, fun n => ?_⟩
  exact ⟨fun n' m' => c * (n' + m' + 1) ^ d, fun m hm =>
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d), hcomp⟩

/-- Extract an explicit monotone polynomial halting schedule and `Game.WithinTimeUpTo` witness for
`wordInverterPrec` at image-length bound `imgLen`. -/
theorem exists_withinTimeUpTo_wordInverterPrec {f : List Bool → List Bool}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hevaluate : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => evaluate q.1 q.2)
      encSeededPredictorInput encBool)
    (c d p : ℕ) (imgLen : ℕ → ℕ) :
    ∃ T_inv : ℕ → ℕ → ℕ,
      PolyBounded (fun q : ℕ × ℕ => q.1 + q.2) (Function.uncurry T_inv) ∧
      ComputesInTime encBits T_inv (wordInverterPrec f evaluate c d p) ∧
      ∀ n, Game.WithinTimeUpTo encBits imgLen n (T_inv n (imgLen n))
        (wordInverterPrec f evaluate c d p) :=
  exists_monotone_withinTimeUpTo (isPPT_wordInverterPrec hf hevaluate c d p) imgLen

/-- Extract an explicit monotone polynomial halting schedule and `Game.WithinTimeUpTo` witness for
`randomGuessInverterPrec` at image-length bound `imgLen`. -/
theorem exists_withinTimeUpTo_randomGuessInverterPrec
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (hevaluate : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => evaluate q.1 q.2)
      encSeededPredictorInput encBool)
    (c d p : ℕ) (imgLen : ℕ → ℕ) :
    ∃ T_inv : ℕ → ℕ → ℕ,
      PolyBounded (fun q : ℕ × ℕ => q.1 + q.2) (Function.uncurry T_inv) ∧
      ComputesInTime encBits T_inv (randomGuessInverterPrec evaluate c d p) ∧
      ∀ n, Game.WithinTimeUpTo encBits imgLen n (T_inv n (imgLen n))
        (randomGuessInverterPrec evaluate c d p) :=
  exists_monotone_withinTimeUpTo (isPPT_randomGuessInverterPrec hevaluate c d p) imgLen

/-- Extract an explicit monotone polynomial halting schedule and `Game.WithinTimeUpTo` witness for
the degree-indexed `wordInverter` at image-length bound `imgLen`. -/
theorem exists_withinTimeUpTo_wordInverter {f : List Bool → List Bool}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hevaluate : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => evaluate q.1 q.2)
      encSeededPredictorInput encBool)
    (c d degree : ℕ) (imgLen : ℕ → ℕ) :
    ∃ T_inv : ℕ → ℕ → ℕ,
      PolyBounded (fun q : ℕ × ℕ => q.1 + q.2) (Function.uncurry T_inv) ∧
      ComputesInTime encBits T_inv (wordInverter f evaluate c d degree) ∧
      ∀ n, Game.WithinTimeUpTo encBits imgLen n (T_inv n (imgLen n))
        (wordInverter f evaluate c d degree) :=
  exists_monotone_withinTimeUpTo (isPPT_wordInverter hf hevaluate c d degree) imgLen

/-- **Concrete `(t, ε)` `Game.IndistinguishableWithin` parity-prediction bound
(candidate-checking)**: from concrete `Game.SuccWithin` one-wayness of `f` up to image length
`imgLen`, every predictor whose fixed-precision `wordInverterPrec` runs within `invTime n t` steps
has parity prediction bias at most `1 / p + 8 * δ n (invTime n t)`. -/
theorem indistinguishableWithin_parityPrediction_of_wordInverterPrec
    (f : List Bool → List Bool) (imgLen : ℕ → ℕ) {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame f inv n))
      (Game.WithinTimeUpTo encBits imgLen) δ)
    {p : ℕ} (hp : 0 < p) (invTime : ℕ → ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (parityPredictionGame f a n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun n t a => Game.WithinTimeUpTo encBool (fun m => imgLen m + m) n t a ∧
        ∃ c d evaluate,
          (∀ m input, ProbComp.eval (a m input) =
            (uniformList (c * ((encProd encUnary encBits (m, input)).length + 1) ^ d)).map
              (evaluate (m, input))) ∧
          Game.WithinTimeUpTo encBits imgLen n (invTime n t) (wordInverterPrec f evaluate c d p))
      (fun n t => 1 / (p : ℝ≥0) + 8 * δ n (invTime n t)) := by
  rintro n t adversary ⟨_, c, d, evaluate, hrealize, hinvTime⟩
  dsimp only
  rw [← NNReal.coe_le_coe]
  push_cast
  change (Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary n)) : ℝ) ≤ _
  rw [Game.coe_guessingAdvantage]
  refine (wordInverterPrec_advantage_le f adversary evaluate c d hrealize hp n).trans ?_
  have hsucc : Pr[inversionGame f (wordInverterPrec f evaluate c d p) n] ≤
      (δ n (invTime n t) : ℝ) := by
    simpa only [Game.coe_succProbability] using
      NNReal.coe_le_coe.mpr (hOWF n (invTime n t) _ hinvTime)
  linarith

/-- **Concrete `(t, ε)` `Game.IndistinguishableWithin` parity-prediction bound (random-guess)**:
from concrete `Game.SuccWithin` one-wayness of `f` up to image length `imgLen`, every predictor
whose `randomGuessInverterPrec` runs within `invTime n t` steps has parity prediction bias at most
`1 / p + 8 * (4 * n * p ^ 2 + 2) * δ n (invTime n t)`. -/
theorem indistinguishableWithin_parityPrediction_of_randomGuess
    (f : List Bool → List Bool) (imgLen : ℕ → ℕ) {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame f inv n))
      (Game.WithinTimeUpTo encBits imgLen) δ)
    {p : ℕ} (hp : 0 < p) (invTime : ℕ → ℕ → ℕ) :
    Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (parityPredictionGame f a n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun n t a => Game.WithinTimeUpTo encBool (fun m => imgLen m + m) n t a ∧
        ∃ c d evaluate,
          (∀ m input, ProbComp.eval (a m input) =
            (uniformList (c * ((encProd encUnary encBits (m, input)).length + 1) ^ d)).map
              (evaluate (m, input))) ∧
          Game.WithinTimeUpTo encBits imgLen n (invTime n t)
            (randomGuessInverterPrec evaluate c d p))
      (fun n t => 1 / (p : ℝ≥0) + 8 * (4 * n * p ^ 2 + 2 : ℝ≥0) * δ n (invTime n t)) := by
  rintro n t adversary ⟨_, c, d, evaluate, hrealize, hinvTime⟩
  dsimp only
  rw [← NNReal.coe_le_coe]
  push_cast
  change (Game.guessingAdvantage (ProbComp.eval (parityPredictionGame f adversary n)) : ℝ) ≤ _
  rw [Game.coe_guessingAdvantage]
  refine (randomGuessInverterPrec_advantage_le f adversary evaluate c d hrealize hp n).trans ?_
  have hsucc : Pr[inversionGame f (randomGuessInverterPrec evaluate c d p) n] ≤
      (δ n (invTime n t) : ℝ) := by
    simpa only [Game.coe_succProbability] using
      NNReal.coe_le_coe.mpr (hOWF n (invTime n t) _ hinvTime)
  have hnonneg : (0 : ℝ) ≤ 8 * (4 * (n : ℝ) * (p : ℝ) ^ 2 + 2) := by positivity
  nlinarith

private theorem withinTimeUpTo_paddedPredictor (spare : ℕ) (hspare : spare ≤ 1) (auxLen : ℕ → ℕ) :
    ∃ c d : ℕ, ∀ n t adversary,
      Game.WithinTimeUpTo encBool (fun m => auxLen (m / 2) + 1) (2 * n + spare) t adversary →
      Game.WithinTimeUpTo encBool auxLen n (t + c * (n + auxLen n + 1) ^ d)
        (paddedPredictor adversary spare) := by
  have hgenPPT : IsPPTOn (encProd encUnary encBits) (encProd encUnary encBits)
      (fun q : ℕ × List Bool => do
        let extra ← BitString.sampleList spare
        return (2 * q.1 + spare, q.2 ++ extra)) := by
    simpa only [bind_pure_comp] using
      (ComputableInPolyTime.sampleList (ComputableInPolyTime.const spare)).map_with (by fun_prop)
  obtain ⟨tgen, htgenPb, hgen⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hgenPPT
  obtain ⟨c₀, d₀, hle⟩ := htgenPb.exists_le
  let c := 2 * c₀ * 2 ^ d₀ + 4
  refine ⟨c, d₀, fun n t adversary ⟨T, hTle, hT⟩ => ?_⟩
  have hgen' : ComputesInTimeOn (encProd encUnary encBits) (encProd encUnary encBits)
      (fun q => c₀ * 2 ^ d₀ * (q.1 + q.2.length + 1) ^ d₀)
      (fun q => do
        let extra ← BitString.sampleList spare
        return (2 * q.1 + spare, q.2 ++ extra)) :=
    hgen.mono fun q => (hle q).trans (by
      have hlen : (encProd encUnary encBits q).length + 1 ≤ 2 * (q.1 + q.2.length + 1) := by
        simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
        omega
      calc c₀ * ((encProd encUnary encBits q).length + 1) ^ d₀
          ≤ c₀ * (2 * (q.1 + q.2.length + 1)) ^ d₀ :=
            Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left hlen d₀)
        _ = c₀ * 2 ^ d₀ * (q.1 + q.2.length + 1) ^ d₀ := by rw [Nat.mul_pow, ← Nat.mul_assoc])
  let step : ℕ → ℕ → ℕ := fun n' m' =>
    2 * (c₀ * 2 ^ d₀ * (n' + m' + 1) ^ d₀) + T (2 * n' + spare) (m' + spare) + 4
  have hcomp : ComputesInTime encBool step (paddedPredictor adversary spare) := by
    have hbind := hgen'.bind hT.on (t₂' := fun q => T (2 * q.1 + spare) (q.2.length + spare))
      fun q res hres => by
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
        obtain ⟨extra, hextra, rfl⟩ := hres
        simp [BitString.length_of_mem_support_uniformList hextra]
    exact hbind.congr fun q => by
      simp [paddedPredictor]
  refine ⟨step, fun m hm => ?_, hcomp⟩
  have hdiv : (2 * n + spare) / 2 = n := by omega
  have hm' : m + spare ≤ auxLen ((2 * n + spare) / 2) + 1 := by rw [hdiv]; omega
  have hTbound : T (2 * n + spare) (m + spare) ≤ t := hTle (m + spare) hm'
  have hpow : (n + m + 1) ^ d₀ ≤ (n + auxLen n + 1) ^ d₀ := Nat.pow_le_pow_left (by omega) d₀
  have h1 : 1 ≤ (n + auxLen n + 1) ^ d₀ := Nat.one_le_pow d₀ _ (by omega)
  have hmul1 : 2 * c₀ * 2 ^ d₀ * (n + m + 1) ^ d₀ ≤ 2 * c₀ * 2 ^ d₀ * (n + auxLen n + 1) ^ d₀ :=
    Nat.mul_le_mul_left _ hpow
  have hmul2 : 4 ≤ 4 * (n + auxLen n + 1) ^ d₀ := by omega
  dsimp only [step, c]
  linarith

/-- **Concrete `(t, ε)` hard-core predicate bound for `paddedFunction f`**: transfers concrete
`WithinTimeUpTo` parity-prediction security to `predictionGame (paddedFunction f) paddedPredicate`
across both even and odd seed lengths with explicit deterministic padding overhead. -/
theorem indistinguishableWithin_paddedPrediction_of_parity
    (f : List Bool → List Bool) (auxLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hParity : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (parityPredictionGame f a n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool auxLen) ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate a n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool (fun m => auxLen (m / 2) + 1))
      (fun n t => ε (n / 2) (t + c * (n / 2 + auxLen (n / 2) + 1) ^ d)) := by
  obtain ⟨c₀, d₀, h0⟩ := withinTimeUpTo_paddedPredictor 0 (by omega) auxLen
  obtain ⟨c₁, d₁, h1⟩ := withinTimeUpTo_paddedPredictor 1 (by omega) auxLen
  let c := max c₀ c₁
  let d := max d₀ d₁
  refine ⟨c, d, fun n t adversary hadv => ?_⟩
  dsimp only
  have hgame := eval_paddedPrediction f adversary (n / 2) (n % 2) (by omega)
  have hdecomp : 2 * (n / 2) + n % 2 = n := by omega
  rw [hdecomp] at hgame
  rw [hgame]
  have hadv' : Game.WithinTimeUpTo encBool (fun m => auxLen (m / 2) + 1)
      (2 * (n / 2) + n % 2) t adversary := by rwa [hdecomp]
  have hmono {c' d' : ℕ} (hc' : c' ≤ c) (hd' : d' ≤ d) {prog : Distinguisher}
      (hp : Game.WithinTimeUpTo encBool auxLen (n / 2)
        (t + c' * (n / 2 + auxLen (n / 2) + 1) ^ d') prog) :
      Game.WithinTimeUpTo encBool auxLen (n / 2)
        (t + c * (n / 2 + auxLen (n / 2) + 1) ^ d) prog := by
    obtain ⟨T, hTle, hT⟩ := hp
    refine ⟨T, fun m hm => (hTle m hm).trans ?_, hT⟩
    have hpow : (n / 2 + auxLen (n / 2) + 1) ^ d' ≤ (n / 2 + auxLen (n / 2) + 1) ^ d :=
      Nat.pow_le_pow_right (by omega) hd'
    exact Nat.add_le_add_left (Nat.mul_le_mul hc' hpow) t
  rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
  · rw [heven] at hadv' ⊢
    exact hParity (n / 2) _ (paddedPredictor adversary 0)
      (hmono (le_max_left c₀ c₁) (le_max_left d₀ d₁) (h0 (n / 2) t adversary hadv'))
  · rw [hodd] at hadv' ⊢
    exact hParity (n / 2) _ (paddedPredictor adversary 1)
      (hmono (le_max_right c₀ c₁) (le_max_right d₀ d₁) (h1 (n / 2) t adversary hadv'))

private theorem withinTimeUpTo_hardCorePredictor (trial : Bool) (auxLen : ℕ → ℕ) :
    ∃ c d : ℕ, ∀ n t adversary,
      Game.WithinTimeUpTo encBool (fun m => auxLen m + 1) n t adversary →
      Game.WithinTimeUpTo encBool auxLen n (2 * t + c * (n + auxLen n + 1) ^ d)
        (hardCorePredictor adversary trial) := by
  have hprepPoly : ComputableInPolyTime
      (fun q : ℕ × List Bool => (q.1, q.2 ++ [trial]))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    have h1 := ComputableInPolyTime.fst encUnary encBits
    have h2 := ComputableInPolyTime.snd encUnary encBits
    exact h1.prod (h2.bitsAppend (.const [trial]))
  have hpostPoly : ComputableInPolyTime
      (fun accept : Bool => if accept then trial else !trial) encBool encBool := by
    cases trial <;> fun_prop
  obtain ⟨tf, sf, htfPb, _, kf, Sf, hfinf, tmf, htmf⟩ := hprepPoly.exists_bounds
  obtain ⟨tp, sp, htpPb, _, kp, Sp, hfinp, tmp, htmp⟩ := hpostPoly.exists_bounds
  obtain ⟨cf, df, hlef⟩ := polynomiallyBounded_iff_le.mp htfPb
  obtain ⟨cp, dp, hlep⟩ := polynomiallyBounded_iff_le.mp htpPb
  let c := 4 * cf * 2 ^ df + cp * 2 ^ dp + 12
  refine ⟨c, df, fun n t adversary ⟨T, hTle, hT⟩ => ?_⟩
  have hpre := hT.on.preprocess ⟨kf, Sf, hfinf, tmf, htmf⟩
  have hmap := hpre.map ⟨kp, Sp, hfinp, tmp, htmp⟩ (tf' := fun _ => cp * 2 ^ dp) fun _ b _ => by
    refine (hlep _).trans (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left ?_ dp))
    simp [encBool_apply]
  let step : ℕ → ℕ → ℕ := fun n' m' =>
    2 * (2 * (cf * 2 ^ df * (n' + m' + 1) ^ df) + T n' (m' + 1) + 4) + cp * 2 ^ dp + 4
  have hcomp : ComputesInTime encBool step (hardCorePredictor adversary trial) := by
    refine (hmap.mono fun q => ?_).congr fun q => by
      simp [hardCorePredictor, trialPredictor]
    have htfq : tf (encProd encUnary encBits q).length ≤
        cf * 2 ^ df * (q.1 + q.2.length + 1) ^ df := by
      have hlen : (encProd encUnary encBits q).length + 1 ≤ 2 * (q.1 + q.2.length + 1) := by
        simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply]
        omega
      calc tf (encProd encUnary encBits q).length
          ≤ cf * ((encProd encUnary encBits q).length + 1) ^ df := hlef _
        _ ≤ cf * (2 * (q.1 + q.2.length + 1)) ^ df :=
            Nat.mul_le_mul_left cf (Nat.pow_le_pow_left hlen df)
        _ = cf * 2 ^ df * (q.1 + q.2.length + 1) ^ df := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    dsimp only [step]
    simp only [List.length_append, List.length_singleton]
    omega
  refine ⟨step, fun m hm => ?_, hcomp⟩
  have hTm : T n (m + 1) ≤ t := hTle (m + 1) (by dsimp only; omega)
  have hpow : (n + m + 1) ^ df ≤ (n + auxLen n + 1) ^ df := Nat.pow_le_pow_left (by omega) df
  have h1 : 1 ≤ (n + auxLen n + 1) ^ df := Nat.one_le_pow df _ (by omega)
  have hmul1 : 4 * cf * 2 ^ df * (n + m + 1) ^ df ≤ 4 * cf * 2 ^ df * (n + auxLen n + 1) ^ df :=
    Nat.mul_le_mul_left _ hpow
  have hmul2 : cp * 2 ^ dp + 12 ≤ (cp * 2 ^ dp + 12) * (n + auxLen n + 1) ^ df :=
    Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [step, c]
  linarith

/-- **Concrete `(t, ε)` one-bit PRG security for `GoldreichLevin.generator f`**: transfers concrete
`WithinTimeUpTo` hard-core unpredictability of `paddedPredicate` for `paddedFunction f` (when `f`
preserves uniform distributions) to `Game.IndistinguishableWithin` PRG security of `generator f`
with explicit deterministic trial-bit overhead and zero factor-of-2 advantage loss. -/
theorem indistinguishableWithin_generator_of_paddedPrediction
    {f : List Bool → List Bool} (huniform : ∀ n, (uniformList n).map f = uniformList n)
    (auxLen : ℕ → ℕ) {ε : ℕ → ℕ → ℝ≥0}
    (hPred : Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate a n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool auxLen) ε) :
    ∃ c d : ℕ, Game.IndistinguishableWithin
      (fun a n => ProbComp.eval (prgRealGame (generator f) a n))
      (fun a n => ProbComp.eval (prgIdealGame (fun m => m + 1) a n))
      (Game.WithinTimeUpTo encBool (fun m => auxLen m + 1))
      (fun n t => ε n (2 * t + c * (n + auxLen n + 1) ^ d)) := by
  obtain ⟨c₀, d₀, h0⟩ := withinTimeUpTo_hardCorePredictor false auxLen
  obtain ⟨c₁, d₁, h1⟩ := withinTimeUpTo_hardCorePredictor true auxLen
  let c := max c₀ c₁
  let d := max d₀ d₁
  refine ⟨c, d, fun n t adversary hadv => ?_⟩
  have hideal : hardCoreIdeal (paddedFunction f) n = uniformList (n + 1) := by
    change (uniformList n).bind
      ((fun word => (PMF.uniformOfFintype Bool).map (fun bit => word ++ [bit])) ∘
        paddedFunction f) = _
    rw [← PMF.bind_map, paddedFunction_uniform huniform n]
    exact (uniformList_snoc n).symm
  have hpad {c' d' : ℕ} (hc' : c' ≤ c) (hd' : d' ≤ d) {prog : Distinguisher}
      (hp : Game.WithinTimeUpTo encBool auxLen n (2 * t + c' * (n + auxLen n + 1) ^ d') prog) :
      Game.WithinTimeUpTo encBool auxLen n (2 * t + c * (n + auxLen n + 1) ^ d) prog := by
    obtain ⟨T, hTle, hT⟩ := hp
    refine ⟨T, fun m hm => (hTle m hm).trans ?_, hT⟩
    exact Nat.add_le_add_left
      (Nat.mul_le_mul hc' (Nat.pow_le_pow_right (by omega) hd')) (2 * t)
  have hf := hPred n _ (hardCorePredictor adversary false)
    (hpad (le_max_left c₀ c₁) (le_max_left d₀ d₁) (h0 n t adversary hadv))
  have ht := hPred n _ (hardCorePredictor adversary true)
    (hpad (le_max_right c₀ c₁) (le_max_right d₀ d₁) (h1 n t adversary hadv))
  have hadv_le := hardCore_advantage_le (paddedFunction f) paddedPredicate adversary n
  rw [hideal] at hadv_le
  have hreal_eq : prgRealGame (generator f) adversary n =
      prgRealGame (fun seed => paddedFunction f seed ++ [paddedPredicate seed]) adversary n := rfl
  have hideal_eq : ProbComp.eval (prgIdealGame (fun m => m + 1) adversary n) =
      distinguishingGame (uniformList (n + 1)) (adversary n) := by
    simp [prgIdealGame, distinguishingGame_eq_bind, BitString.eval_sampleList]
  dsimp only
  rw [hreal_eq, hideal_eq]
  refine hadv_le.trans ?_
  have hf' : predictionAdvantage (paddedFunction f) paddedPredicate
      (hardCorePredictor adversary false) n ≤ ε n (2 * t + c * (n + auxLen n + 1) ^ d) := hf
  have ht' : predictionAdvantage (paddedFunction f) paddedPredicate
      (hardCorePredictor adversary true) n ≤ ε n (2 * t + c * (n + auxLen n + 1) ^ d) := ht
  calc (predictionAdvantage (paddedFunction f) paddedPredicate
          (hardCorePredictor adversary false) n +
        predictionAdvantage (paddedFunction f) paddedPredicate
          (hardCorePredictor adversary true) n) / 2
      ≤ (ε n (2 * t + c * (n + auxLen n + 1) ^ d) +
          ε n (2 * t + c * (n + auxLen n + 1) ^ d)) / 2 :=
        div_le_div_of_nonneg_right (add_le_add hf' ht') zero_le
    _ = ε n (2 * t + c * (n + auxLen n + 1) ^ d) := by ring

/-! ### Concrete-to-asymptotic recovery -/

/-- Recover asymptotic `OneWay f` directly from concrete `Game.SuccWithin` one-wayness over
`Game.WithinTimeUpTo encBits imgLen`. -/
theorem oneWay_of_succWithin {f : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (himgPoly : PolynomiallyBounded imgLen) {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame f inv n))
      (Game.WithinTimeUpTo encBits imgLen) δ)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => δ n (T n))) :
    OneWay f :=
  ⟨hf, Game.Indistinguishable.of_timeBounded_upTo imgLen himgPoly δ
    ((Game.indistinguishableWithin_pure_false_iff _ _ _).mpr hOWF) hneg⟩

/-- Recover asymptotic `HardCore (paddedFunction f) paddedPredicate` directly from concrete
`Game.SuccWithin` one-wayness of `f`. -/
theorem hardCore_padded_of_succWithin {f : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (himgPoly : PolynomiallyBounded imgLen) {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame f inv n))
      (Game.WithinTimeUpTo encBits imgLen) δ)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => δ n (T n))) :
    HardCore (paddedFunction f) paddedPredicate :=
  padded_hardCore (oneWay_of_succWithin hf himgPoly hOWF hneg)

/-- Recover asymptotic `PseudorandomGenerator (generator f) (fun n => n + 1)` directly from
concrete `Game.SuccWithin` one-wayness of a length-preserving bijection `f`. -/
theorem pseudorandomGenerator_of_concrete {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hlen : ∀ word, (f word).length = word.length)
    (hbij : Function.Bijective f) {δ : ℕ → ℕ → ℝ≥0}
    (hOWF : Game.SuccWithin (fun inv n => ProbComp.eval (inversionGame f inv n))
      (Game.WithinTimeUpTo encBits id) δ)
    (hneg : ∀ T : ℕ → ℕ, PolynomiallyBounded T → Negligible (fun n => δ n (T n))) :
    PseudorandomGenerator (generator f) (fun n => n + 1) :=
  OneWayPermutation.pseudorandomGenerator
    ⟨oneWay_of_succWithin hf PolynomiallyBounded.id hOWF hneg, hlen, hbij⟩

end Cslib.Crypto.GoldreichLevin
