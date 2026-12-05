/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GoldreichLevin.HardCore
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordDecoder
public import CslibFrontier.Crypto.Computational.GoldreichLevin.WordReduction
public import CslibFrontier.Crypto.Computational.HardCore.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Clock
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Finite step-budget Goldreich–Levin reconstruction and conditional step transfers

This module provides precision-indexed concrete Goldreich–Levin word reconstruction
(`wordDecodeAtPrec`, `wordInverterAtPrec`), explicit finite-game prediction/inversion advantage
bounds (`word_prediction_advantage_le_atPrec`), and `#11131`-compliant conditional step transfers
(`parityPrediction_indistinguishableWithin_of_reduction_le`,
`padded_hardCore_indistinguishableWithin_of_reduction_le`,
`generator_prg_indistinguishableWithin_of_reduction_le`). (`wordDecodeAtPrec` and
`wordInverterAtPrec` generalize `WordDecoder.wordDecode` and `WordReduction.wordInverter` to
arbitrary `(prec, coinsLen)` without modifying `WordDecoder.lean` or `WordReduction.lean`.)

**Finite-transfer scope (`#5285`, `#11120`):** `Game.WithinTimeUpTo` constrains halting transition
counts without bounding finite-control state count or description size, whereas
`wordInverterAtPrec` runs a supplied seeded evaluator whose universal-simulation cost depends on
the predictor's transition function and state count. The `*_of_reduction_le` theorems are therefore
explicitly formulated as **conditional reduction steps (helpers)** parameterized by
`GLWithinReduction`. For uniform strict-PPT asymptotic Goldreich–Levin security, use
`GoldreichLevin.negligible_parityPrediction`, `GoldreichLevin.hardCore_padded`, and
`GoldreichLevin.pseudorandomGenerator`.

## Main definitions

* `Cslib.Crypto.GoldreichLevin.wordDecodeAtPrec`: precision-indexed Goldreich–Levin decoder.
* `Cslib.Crypto.GoldreichLevin.wordInverterAtPrec`: randomized inverter parameterized by a
  coin-length schedule and precision function.
* `Cslib.Crypto.GoldreichLevin.GLWithinReduction`: conditional step-budget transfer predicate for
  `wordInverterAtPrec` under `Game.WithinTimeUpTo`.
* `Cslib.Crypto.GoldreichLevin.paddedPredictorTime`: step budget charged to `paddedPredictor`.

## Main results

* `Cslib.Crypto.GoldreichLevin.isPPT_wordInverterAtPrec`: uniform strict-PPT certificate for
  `wordInverterAtPrec` whenever `f`, the evaluator, `coinsLen`, and `prec` are polynomial time.
* `Cslib.Crypto.GoldreichLevin.word_prediction_advantage_le_atPrec`: finite distributional
  prediction-to-inversion advantage bound at arbitrary precision `0 < prec`.
* `Cslib.Crypto.GoldreichLevin.exists_wordInverterAtPrec_of_withinTimeUpTo`: concrete per-instance
  PPT inverter witnessing the Goldreich–Levin loss at fixed `(n, t, adversary)`.
* `Cslib.Crypto.GoldreichLevin.parityPrediction_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.GoldreichLevin.padded_hardCore_indistinguishableWithin_of_reduction_le`,
  `Cslib.Crypto.GoldreichLevin.generator_prg_indistinguishableWithin_of_reduction_le`:
  conditional reduction steps (`#11131`).

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
* [L. Trevisan, *CS276 Lecture 12: Goldreich–Levin*][Trevisan2009GL]
-/

@[expose] public section

namespace Cslib.Crypto.GoldreichLevin

open Probability BitString Turing.MultiTapeTM
open scoped NNReal

private theorem computableInPolyTime_of_enc_eq {α β γ : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encMid : γ ↪ List Bool} {f : α → β} {g : α → γ}
    (hg : ComputableInPolyTime g encIn encMid) (h : ∀ a, encOut (f a) = encMid (g a)) :
    ComputableInPolyTime f encIn encOut := by
  obtain ⟨t, s, ht, hs, k, State, hfinite, tm, htm⟩ := hg
  exact ⟨t, s, ht, hs, k, State, hfinite, tm, fun a => by rw [h a]; exact htm a⟩

/-- Precision-indexed Goldreich–Levin word decoder: enumerates all `2 ^ maskCount dimension prec`
majority-vote candidates from `masks` and selects the first preimage of `image` under `f`. -/
def wordDecodeAtPrec (f : List Bool → List Bool) (predictor : List Bool → Bool)
    (dimension prec : ℕ) (image masks : List Bool) : List Bool :=
  let count := maskCount dimension prec
  wordCheckCandidates f dimension image
    (wordCandidates predictor dimension (listRows count dimension masks) (enumList count))

/-- Enumerating `enumList (maskCount p.1 p.2)` from `p : ℕ × ℕ` is jointly polynomial time
under `(encProd encUnary encUnary)` because `2 ^ maskCount p.1 p.2 ≤ 4 * p.1 * p.2 ^ 2 + 2`. -/
@[fun_prop]
theorem polyTime_enumList_maskCount_pair :
    ComputableInPolyTime (fun p : ℕ × ℕ => enumList (maskCount p.1 p.2))
      (encProd encUnary encUnary) (encList encBits) := by
  refine ComputableInPolyTime.bitsEnumList (by fun_prop)
    (size := fun L => (4 * L ^ 3 + 2) * (4 * L ^ 3 + 3)) (by fun_prop) fun p => ?_
  have hL : p.1 ≤ (encProd encUnary encUnary p).length ∧
      p.2 ≤ (encProd encUnary encUnary p).length := by enc_len
  have hpow3 : p.1 * p.2 ^ 2 ≤ (encProd encUnary encUnary p).length ^ 3 :=
    calc p.1 * p.2 ^ 2 ≤
        (encProd encUnary encUnary p).length * (encProd encUnary encUnary p).length ^ 2 :=
          Nat.mul_le_mul hL.1 (Nat.pow_le_pow_left hL.2 2)
      _ = (encProd encUnary encUnary p).length ^ 3 := by ring
  have h4 := guessCount_maskCount_le p.1 p.2
  have h2 := maskCount_le p.1 p.2
  rw [Nat.mul_assoc] at h4 h2
  have hp1 : 2 ^ maskCount p.1 p.2 ≤
      4 * (encProd encUnary encUnary p).length ^ 3 + 2 := by omega
  have hp2 : 2 * maskCount p.1 p.2 + 1 ≤
      4 * (encProd encUnary encUnary p).length ^ 3 + 3 := by omega
  exact Nat.mul_le_mul hp1 hp2

/-- `wordDecodeAtPrec` is polynomial time jointly in `dimension`, `prec`, `image`, `masks`, and
any captured polynomial-time predictor when `f` is polynomial time. -/
@[fun_prop]
theorem polyTime_wordDecodeAtPrec {α : Type} {input : α ↪ List Bool} {f : List Bool → List Bool}
    {predictor : α → List Bool → Bool} {dimension prec : α → ℕ} {image masks : α → List Bool}
    (hf : ComputableInPolyTime f encBits encBits)
    (hpredictor : ComputableInPolyTime (fun p : α × List Bool => predictor p.1 p.2)
      (encProd input encBits) encBool)
    (hdimension : ComputableInPolyTime dimension input encUnary)
    (hprec : ComputableInPolyTime prec input encUnary)
    (himage : ComputableInPolyTime image input encBits)
    (hmasks : ComputableInPolyTime masks input encBits) :
    ComputableInPolyTime
      (fun a => wordDecodeAtPrec f (predictor a) (dimension a) (prec a) (image a) (masks a))
      input encBits := by
  unfold wordDecodeAtPrec
  apply polyTime_wordCheckCandidates hf hdimension himage
  apply polyTime_wordCandidates hpredictor hdimension
  · exact ComputableInPolyTime.bitsRowsWithInput
      (polyTime_maskCount hdimension hprec) hdimension hmasks
  · exact polyTime_enumList_maskCount_pair.comp (hdimension.prod hprec)

private theorem wordDecodeAtPrec_eq_ofFn (f : List Bool → List Bool)
    (predictor : List Bool → Bool) (dimension prec : ℕ) (image masks : List Bool) :
    wordDecodeAtPrec f predictor dimension prec image masks =
      List.ofFn (checkCandidates (fun bits => f (List.ofFn bits)) image
        (candidateList (fun query => predictor (List.ofFn query))
          (block (ofList (maskCount dimension prec * dimension) masks)))) := by
  simp only [wordDecodeAtPrec, listRows_eq_ofFn, wordCandidates_eq_map]
  exact wordCheckCandidates_eq_ofFn f image _

/-- Uniform mask bits under `wordDecodeAtPrec` agree with `invertFixed` at `maskCount`. -/
theorem uniform_wordDecodeAtPrec (f : List Bool → List Bool) (predictor : List Bool → Bool)
    (dimension prec : ℕ) (image : List Bool) :
    (uniformList (maskCount dimension prec * dimension)).map
        (wordDecodeAtPrec f predictor dimension prec image) =
      (invertFixed (n := dimension) (fun bits => f (List.ofFn bits))
        (fun query => predictor (List.ofFn query))
        (maskCount dimension prec) image).map List.ofFn := by
  rw [invertFixed, ← uniformList_blocks]
  simp only [PMF.map_comp, Function.comp_def]
  congr 1 with masks : 1
  exact wordDecodeAtPrec_eq_ofFn f predictor dimension prec image masks

/-- Precision-indexed Goldreich–Levin inverter parameterized by coin-length schedule `coinsLen`
and precision schedule `prec`. -/
noncomputable def wordInverterAtPrec (f : List Bool → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (coinsLen : ℕ → ℕ → ℕ) (prec : ℕ → ℕ) : Inverter :=
  fun n image => do
    let flip ← ProbComp.uniform Bool
    let coins ← BitString.sampleList (coinsLen n image.length)
    let masks ← BitString.sampleList (maskCount n (prec n) * n)
    return wordDecodeAtPrec f (fun query => evaluate (n, image ++ query) coins ^^ flip)
      n (prec n) image masks

/-- When `f`, `evaluate`, `coinsLen`, and `prec` are uniformly polynomial time,
`wordInverterAtPrec` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPT_wordInverterAtPrec {f : List Bool → List Bool}
    {evaluate : (ℕ × List Bool) → List Bool → Bool}
    {coinsLen : ℕ → ℕ → ℕ} {prec : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hevaluate : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
      (encProd (encProd encUnary encBits) encBits) encBool)
    (hcoins : ComputableInPolyTime (fun p : ℕ × ℕ => coinsLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hprec : ComputableInPolyTime prec encUnary encUnary) :
    IsPPT encBits (wordInverterAtPrec f evaluate coinsLen prec) := by
  have hdecode : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × Bool) × List Bool) × List Bool =>
        wordDecodeAtPrec f
          (fun query => evaluate (p.1.1.1.1, p.1.1.1.2 ++ query) p.1.2 ^^ p.1.1.2)
          p.1.1.1.1 (prec p.1.1.1.1) p.1.1.1.2 p.2)
      (encProd (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits) encBits := by
    have hn := (ComputableInPolyTime.fst
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits).fst'.fst'.fst'
    have himage := (ComputableInPolyTime.fst
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits).fst'.fst'.snd'
    have hflip := (ComputableInPolyTime.fst
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits).fst'.snd'
    have hcoinsVal := (ComputableInPolyTime.fst
      (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits).snd'
    have hpredict : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × Bool) × List Bool) × List Bool) × List Bool =>
          evaluate (q.1.1.1.1.1, q.1.1.1.1.2 ++ q.2) q.1.1.2 ^^ q.1.1.1.2)
        (encProd (encProd (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits)
          encBits) encBool := by
      have hp := ComputableInPolyTime.fst
        (encProd (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits) encBits
      have hq := ComputableInPolyTime.snd
        (encProd (encProd (encProd (encProd encUnary encBits) encBool) encBits) encBits) encBits
      have hprepare := (hn.comp hp).prod ((himage.comp hp).bitsAppend hq)
      exact ComputableInPolyTime.bool_xor.comp
        ((hevaluate.comp (hprepare.prod (hcoinsVal.comp hp))).prod (hflip.comp hp))
    exact polyTime_wordDecodeAtPrec hf hpredict hn (hprec.comp hn) himage
      (ComputableInPolyTime.snd _ _)
  unfold wordInverterAtPrec
  apply IsPPTOn.isPPT
  apply IsPPTOn.bind_with (isPPTOn_uniform_bool (encProd encUnary encBits))
  refine (ComputableInPolyTime.sampleList ?_).bind_with ?_
  · have hpair : ComputableInPolyTime (fun p : (ℕ × List Bool) × Bool => (p.1.1, p.1.2.length))
        (encProd (encProd encUnary encBits) encBool) (encProd encUnary encUnary) := by
      have hp := ComputableInPolyTime.fst (encProd encUnary encBits) encBool
      exact hp.fst'.prod (by fun_prop)
    exact hcoins.comp hpair
  · simpa only [bind_pure_comp] using (ComputableInPolyTime.sampleList (by
      have hn := (ComputableInPolyTime.fst
        (encProd (encProd encUnary encBits) encBool) encBits).fst'.fst'
      exact ComputableInPolyTime.unary_mul.comp
        ((polyTime_maskCount hn (hprec.comp hn)).prod hn))).map_with hdecode

private def fixedPredictorAtPrec (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (coinsLen : ℕ → ℕ → ℕ) (n : ℕ) (image : List Bool)
    (coins : BitString (coinsLen n image.length)) (query : BitString n) : Bool :=
  evaluate (n, image ++ List.ofFn query) (List.ofFn coins)

private theorem wordInverterAtPrec_eval (f : List Bool → List Bool)
    (evaluate : (ℕ × List Bool) → List Bool → Bool)
    (coinsLen : ℕ → ℕ → ℕ) (prec : ℕ → ℕ) (n : ℕ) (image : List Bool) :
    ProbComp.eval (wordInverterAtPrec f evaluate coinsLen prec n image) =
      (invertSigned (fun bits => f (List.ofFn bits)) (fixedPredictorAtPrec evaluate coinsLen n)
        (fun image => PMF.uniformOfFintype (BitString (coinsLen n image.length)))
        (maskCount n (prec n)) image).map List.ofFn := by
  simp only [pmf_norm, wordInverterAtPrec, ProbComp.eval_uniform, BitString.eval_sampleList,
    invertSigned, invert]
  congr 1 with flip : 1
  rw [uniformList, PMF.bind_map]
  congr 1 with coins : 1
  simpa only [PMF.map, fixedPredictorAtPrec, Function.comp_def] using
    uniform_wordDecodeAtPrec f
      (fun query => evaluate (n, image ++ query) (List.ofFn coins) ^^ flip) n (prec n) image

private theorem fixedPredictorAtPrec_distribution (adversary : Distinguisher)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (coinsLen : ℕ → ℕ → ℕ) (n : ℕ)
    (image : List Bool) (query : BitString n)
    (hrealize : ProbComp.eval (adversary n (image ++ List.ofFn query)) =
      (uniformList (coinsLen n image.length)).map (evaluate (n, image ++ List.ofFn query))) :
    (PMF.uniformOfFintype (BitString (coinsLen n image.length))).map
        (fun coins => fixedPredictorAtPrec evaluate coinsLen n image coins query) =
      ProbComp.eval (adversary n (image ++ List.ofFn query)) := by
  rw [hrealize]
  simp only [uniformList, PMF.map_comp, Function.comp_def, fixedPredictorAtPrec]

/-- Finite prediction-to-inversion bound at precision `0 < prec n` whenever `evaluate` realizes
`adversary` from `coinsLen n (f (List.ofFn x)).length` uniform coin bits on length-`n` parity
queries. -/
theorem word_prediction_advantage_le_atPrec (f : List Bool → List Bool) (adversary : Distinguisher)
    (evaluate : (ℕ × List Bool) → List Bool → Bool) (coinsLen : ℕ → ℕ → ℕ)
    (prec : ℕ → ℕ) (n : ℕ) (hprec : 0 < prec n)
    (hrealize : ∀ x query : BitString n,
      ProbComp.eval (adversary n (f (List.ofFn x) ++ List.ofFn query)) =
        (uniformList (coinsLen n (f (List.ofFn x)).length)).map
          (evaluate (n, f (List.ofFn x) ++ List.ofFn query))) :
    |Pr[parityPredictionGame f adversary n] - 1 / 2| ≤
      1 / (prec n : ℝ) +
        8 * Pr[inversionGame f (wordInverterAtPrec f evaluate coinsLen prec) n] := by
  have hpred : ProbComp.eval (parityPredictionGame f adversary n) =
      parityPredictionExperiment (fun bits => f (List.ofFn bits))
        (fixedPredictorAtPrec evaluate coinsLen n)
        (fun image => PMF.uniformOfFintype (BitString (coinsLen n image.length))) := by
    simp only [pmf_norm, parityPredictionGame, BitString.eval_sampleList, uniformList,
      listDot_ofFn, parityPredictionExperiment]
    congr 1 with x : 1
    simp_rw [← fixedPredictorAtPrec_distribution adversary evaluate coinsLen n _ _
      (hrealize x _), PMF.bind_map, Function.comp_def]
    rw [PMF.bind_comm]
    rfl
  have hinv : ProbComp.eval (inversionGame f (wordInverterAtPrec f evaluate coinsLen prec) n) =
      inversionExperiment (PMF.uniformOfFintype (BitString n)) (fun bits => f (List.ofFn bits))
        (invertSigned (fun bits => f (List.ofFn bits)) (fixedPredictorAtPrec evaluate coinsLen n)
          (fun image => PMF.uniformOfFintype (BitString (coinsLen n image.length)))
          (maskCount n (prec n))) := by
    simp only [pmf_norm, inversionGame, BitString.eval_sampleList, uniformList,
      inversionExperiment, wordInverterAtPrec_eval]
  rw [hpred, hinv]
  exact invertSigned_advantage_le _ _ _ _ hprec

/-- Any `ComputesInTime` distinguisher admits a deterministic polynomial-time seeded replay
evaluator matching its exact distribution from `t` fair coin bits on all words of length at most
`bound`, whenever `T n m ≤ t` for `m ≤ bound`. Note that the evaluator's machine constants depend
on `(adversary, n, bound, t)`. -/
private theorem exists_seeded_evaluator_of_computesInTime {adversary : Distinguisher}
    {T : ℕ → ℕ → ℕ} (hT : ComputesInTime encBool T adversary) (n t bound : ℕ)
    (ht : ∀ m ≤ bound, T n m ≤ t) :
    ∃ evaluate : (ℕ × List Bool) → List Bool → Bool,
      ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evaluate p.1 p.2)
        (encProd (encProd encUnary encBits) encBits) encBool ∧
      ∀ w : List Bool, w.length ≤ bound →
        ProbComp.eval (adversary n w) = (uniformList t).map (evaluate (n, w)) := by
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := hT
  let evaluate : (ℕ × List Bool) → List Bool → Bool := fun p coins =>
    (machine.runClosedCoins coins (encProd encUnary encBits p)).headD false
  refine ⟨evaluate, ?_, fun w hw => ?_⟩
  · have hraw := Turing.MultiTapePTM.computableInPolyTime_runClosedCoins machine
    have hword : ComputableInPolyTime (fun p : ℕ × List Bool => encProd encUnary encBits p)
        (encProd encUnary encBits) encBits :=
      computableInPolyTime_of_enc_eq (ComputableInPolyTime.id' (encIn := encProd encUnary encBits))
        fun _ => rfl
    have hcomp : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool =>
          machine.runClosedCoins q.2 (encProd encUnary encBits q.1))
        (encProd (encProd encUnary encBits) encBits) encBits :=
      hraw.comp ((ComputableInPolyTime.snd _ _).prod
        (hword.comp (ComputableInPolyTime.fst _ _)))
    exact (ComputableInPolyTime.headD false).comp hcomp
  · obtain ⟨hout, hhalt⟩ := hmachine (n, w)
    have hstep := hout.trans (machine.eval_runClosed_eq_of_halted _ (ht w.length hw) hhalt).symm
    rw [machine.eval_runClosed_eq_map_coins] at hstep
    have heq := congrArg (PMF.map (fun word : List Bool => word.headD false)) hstep
    simp only [PMF.map_comp, Function.comp_def, encBool_apply, List.headD_cons] at heq
    exact (PMF.map_id _).symm.trans heq

/-- Per-instance Goldreich–Levin inverter synthesis for any fixed `(n, t, adversary)` whose
step schedule `T` satisfies `∀ m ≤ imgBound + n, T n m ≤ t`. Unlike uniform reduction-step
theorems, the resulting `IsPPT` certificate depends on `(adversary, n, imgBound, t)`. -/
theorem exists_wordInverterAtPrec_of_withinTimeUpTo {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {adversary : Distinguisher}
    {n t imgBound : ℕ} (hbound : ∀ x : BitString n, (f (List.ofFn x)).length ≤ imgBound)
    (hw : Game.WithinTimeUpTo encBool (fun _ => imgBound + n) n t adversary)
    (prec : ℕ → ℕ) (hprec : ComputableInPolyTime prec encUnary encUnary) (hpos : 0 < prec n) :
    ∃ inverter : Inverter, IsPPT encBits inverter ∧
      |Pr[parityPredictionGame f adversary n] - 1 / 2| ≤
        1 / (prec n : ℝ) + 8 * Pr[inversionGame f inverter n] := by
  obtain ⟨T, hTle, hT⟩ := hw
  obtain ⟨evaluate, heval, hrealize⟩ :=
    exists_seeded_evaluator_of_computesInTime hT n t (imgBound + n) fun m hm => hTle m hm
  have hcoins : ComputableInPolyTime (fun _ : ℕ × ℕ => t)
      (encProd encUnary encUnary) encUnary := ComputableInPolyTime.const t
  refine ⟨wordInverterAtPrec f evaluate (fun _ _ => t) prec,
    isPPT_wordInverterAtPrec hf heval hcoins hprec, ?_⟩
  refine word_prediction_advantage_le_atPrec f adversary evaluate (fun _ _ => t) prec n hpos
    fun x query => hrealize (f (List.ofFn x) ++ List.ofFn query) ?_
  simp only [List.length_append, List.length_ofFn]
  exact Nat.add_le_add_right (hbound x) n

/-- Conditional step-budget transfer predicate (for reduction helpers): asserts that every
`(WithinTimeUpTo, t)` parity predictor `adversary` at parameter `n` admits a coin-length
schedule and deterministic evaluator realizing `adversary` on length-`n` inputs whose resulting
`wordInverterAtPrec` halts within `tInv n t` steps on `outLen n`-bit images. -/
def GLWithinReduction (f : List Bool → List Bool) (outLen prec : ℕ → ℕ)
    (tInv : ℕ → ℕ → ℕ) (n t : ℕ) (adversary : Distinguisher) : Prop :=
  ∃ (coinsLen : ℕ → ℕ → ℕ) (evaluate : (ℕ × List Bool) → List Bool → Bool),
    (∀ x r : BitString n,
      ProbComp.eval (adversary n (f (List.ofFn x) ++ List.ofFn r)) =
        (BitString.uniformList (coinsLen n (f (List.ofFn x)).length)).map
          (evaluate (n, f (List.ofFn x) ++ List.ofFn r))) ∧
    Game.WithinTimeUpTo encBits outLen n (tInv n t)
      (wordInverterAtPrec f evaluate coinsLen prec)

/-- Conditional reduction step (helper, not a security theorem): transfers a concrete
`(WithinTimeUpTo, ε)` inversion bound on `f` to a concrete parity-prediction bound under the
explicit inverter step-transfer premise `GLWithinReduction` (`#5285`, `#11120`, `#11131`). -/
theorem parityPrediction_indistinguishableWithin_of_reduction_le
    {f : List Bool → List Bool} {advLen outLen prec : ℕ → ℕ} {tInv : ℕ → ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ≥0} (hprec : ∀ n, 0 < prec n)
    (hInv : Game.SuccWithin
      (fun inverter n => ProbComp.eval (inversionGame f inverter n))
      (Game.WithinTimeUpTo encBits outLen) ε)
    (hRed : ∀ n t adversary,
      Game.WithinTimeUpTo encBool advLen n t adversary →
        GLWithinReduction f outLen prec tInv n t adversary) :
    Game.IndistinguishableWithin
      (fun adversary n => ProbComp.eval (parityPredictionGame f adversary n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (Game.WithinTimeUpTo encBool advLen)
      (fun n t => ⟨1 / (prec n : ℝ) + 8 * (ε n (tInv n t) : ℝ), by positivity⟩) := by
  intro n t adversary hw
  obtain ⟨coinsLen, evaluate, hrealize, hwin⟩ := hRed n t adversary hw
  have hgl := word_prediction_advantage_le_atPrec f adversary evaluate coinsLen prec n
    (hprec n) hrealize
  have hinv := hInv n (tInv n t) (wordInverterAtPrec f evaluate coinsLen prec) hwin
  change Game.advantage (ProbComp.eval (parityPredictionGame f adversary n))
      (PMF.uniformOfFintype Bool) ≤ _
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_advantage]
  have hid : Pr[PMF.uniformOfFintype Bool] = 1 / 2 := by
    simp [PMF.uniformOfFintype_apply]
  have hle : |Pr[parityPredictionGame f adversary n] - Pr[PMF.uniformOfFintype Bool]| ≤
      1 / (prec n : ℝ) + 8 * (ε n (tInv n t) : ℝ) := by
    rw [hid]
    exact hgl.trans (by gcongr; exact NNReal.coe_le_coe.mpr hinv)
  exact hle

/-- Step bound charged to `paddedPredictor` at parity parameter `n` when the outer predictor runs
within `t` steps on `(2 * n + 1)`-bit padded inputs. -/
def paddedPredictorTime (c d n t : ℕ) : ℕ :=
  c * (n + 1) ^ d + 2 * t

private theorem exists_paddedPredictor_prep (spare : ℕ) :
    ∃ c₁ d₁ cp dp : ℕ,
      ComputesInTimeOn (encProd encUnary encBits) (encProd (encProd encUnary encBits) encBits)
        (fun p => c₁ * ((encProd encUnary encBits p).length + 1) ^ d₁)
        (fun p => (fun x => (p, x)) <$> BitString.sampleList spare) ∧
      ∃ tP sP, (∀ m, tP m ≤ cp * (m + 1) ^ dp) ∧
        ComputableInTimeAndSpaceOfLength
          (fun q : (ℕ × List Bool) × List Bool => (2 * q.1.1 + spare, q.1.2 ++ q.2))
          (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) tP sP := by
  have hsamp : IsPPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool => BitString.sampleList spare) :=
    ComputableInPolyTime.sampleList (ComputableInPolyTime.const spare)
  obtain ⟨t₁, ht₁, hcomp₁⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hsamp
  obtain ⟨c₁k, d₁k, hkeep⟩ := exists_computesInTimeOn_keepInput
    (ComputableInPolyTime.id' (encIn := encProd encUnary encBits))
  obtain ⟨c₁p, d₁p, hle₁⟩ := ht₁.exists_le
  have hprep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => (2 * q.1.1 + spare, q.1.2 ++ q.2))
      (encProd (encProd encUnary encBits) encBits) (encProd encUnary encBits) := by
    have hq := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
    have hpad := ComputableInPolyTime.snd (encProd encUnary encBits) encBits
    have hlen : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool => 2 * q.1.1 + spare)
        (encProd (encProd encUnary encBits) encBits) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_mul.comp
          ((ComputableInPolyTime.const 2).prod hq.fst')).prod
          (ComputableInPolyTime.const spare))
    exact hlen.prod (hq.snd'.bitsAppend hpad)
  obtain ⟨tP, sP, htP, _, hcompP⟩ := hprep.exists_bounds
  obtain ⟨cp, dp, hlep⟩ := polynomiallyBounded_iff_le.mp htP
  refine ⟨c₁k + c₁p, max d₁k d₁p, cp, dp, (hkeep hcomp₁).mono fun p => ?_,
    tP, sP, hlep, hcompP⟩
  have hA := Nat.mul_le_mul_left c₁k
    (Nat.pow_le_pow_right (Nat.le_add_left 1 ((encProd encUnary encBits p).length))
      (le_max_left d₁k d₁p))
  have hB := (hle₁ p).trans (Nat.mul_le_mul_left c₁p
    (Nat.pow_le_pow_right (Nat.le_add_left 1 ((encProd encUnary encBits p).length))
      (le_max_right d₁k d₁p)))
  rw [Nat.add_mul]
  exact Nat.add_le_add hA hB

private theorem exists_paddedPredictor_stepOverhead_at (spare : ℕ) :
    ∃ c d : ℕ, ∀ (adversary : Distinguisher) (n t : ℕ),
      Game.WithinTimeUpTo encBool id (2 * n + spare) t adversary →
      Game.WithinTimeUpTo encBool (fun k => 2 * k) n (paddedPredictorTime c d n t)
        (paddedPredictor adversary spare) := by
  obtain ⟨c₁, d₁, cp, dp, hstep1, tP, sP, hlep, hcompP⟩ := exists_paddedPredictor_prep spare
  let bound : ℕ → ℕ := fun n =>
    2 * (c₁ * (4 * n + 2) ^ d₁) + 2 * (cp * (8 * n + spare + 4) ^ dp) + 8
  have hpoly : PolynomiallyBounded bound := by dsimp [bound]; fun_prop
  obtain ⟨c, d, hleB⟩ := polynomiallyBounded_iff_le.mp hpoly
  refine ⟨c, d, fun adversary n t ⟨T, hTle, hT⟩ => ?_⟩
  let stepBound : ℕ → ℕ → ℕ := fun k m =>
    2 * (c₁ * (2 * k + m + 2) ^ d₁) +
      (2 * (cp * (4 * k + 2 * m + spare + 4) ^ dp) + T (2 * k + spare) (m + spare) + 4) + 4
  refine ⟨stepBound, fun m hm => ?_, ?_⟩
  · dsimp only at hm hTle
    have hA : c₁ * (2 * n + m + 2) ^ d₁ ≤ c₁ * (4 * n + 2) ^ d₁ :=
      Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁)
    have hC : cp * (4 * n + 2 * m + spare + 4) ^ dp ≤ cp * (8 * n + spare + 4) ^ dp :=
      Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp)
    have hTbd : T (2 * n + spare) (m + spare) ≤ t := hTle (m + spare) (by dsimp [id]; omega)
    have hO := hleB n
    dsimp [bound] at hO
    simp only [paddedPredictorTime, stepBound]
    omega
  · have hadv : ComputesInTimeOn (encProd (encProd encUnary encBits) encBits) encBool
        (fun q => 2 * tP ((encProd (encProd encUnary encBits) encBits q).length) +
          T (2 * q.1.1 + spare) (q.1.2.length + q.2.length) + 4)
        (fun q => adversary (2 * q.1.1 + spare) (q.1.2 ++ q.2)) := by
      refine (hT.on.preprocess hcompP).mono fun ⟨⟨k, inp⟩, pad⟩ => ?_
      simp only [List.length_append]
      rfl
    refine (((hstep1.bind hadv (t₂' := fun p =>
      2 * (cp * (4 * p.1 + 2 * p.2.length + spare + 4) ^ dp) +
        T (2 * p.1 + spare) (p.2.length + spare) + 4)
      fun ⟨k, inp⟩ ⟨⟨k', inp'⟩, pad⟩ hq => ?_).congr fun ⟨k, inp⟩ => ?_).mono
        fun ⟨k, inp⟩ => ?_)
    · simp only [ProbComp.eval_map, BitString.eval_sampleList, PMF.mem_support_map_iff,
        Prod.ext_iff] at hq
      rcases hq with ⟨pad', hpad', ⟨rfl, rfl⟩, rfl⟩
      have hplen := length_of_mem_support_uniformList hpad'
      have hlenQ : (encProd (encProd encUnary encBits) encBits ((k, inp), pad')).length + 1 ≤
          4 * k + 2 * inp.length + spare + 4 := by enc_len
      have h1 := (hlep _).trans (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left hlenQ dp))
      dsimp only
      rw [hplen]
      omega
    · simp only [paddedPredictor, ProbComp.eval_bind, ProbComp.eval_map,
        BitString.eval_sampleList, PMF.bind_map, Function.comp_def]
    · have hlenP : (encProd encUnary encBits (k, inp)).length + 1 = 2 * k + inp.length + 2 := by
        enc_len
      have h1 := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hlenP.le d₁)
      dsimp only [stepBound]
      omega

/-- Universal polynomial step overhead constants `(c, d)` charging `paddedPredictor adversary spare`
across both parity cases `spare ∈ {0, 1}`. -/
theorem exists_paddedPredictor_stepOverhead :
    ∃ c d : ℕ, ∀ (spare : ℕ), spare ≤ 1 → ∀ (adversary : Distinguisher) (n t : ℕ),
      Game.WithinTimeUpTo encBool id (2 * n + spare) t adversary →
      Game.WithinTimeUpTo encBool (fun k => 2 * k) n (paddedPredictorTime c d n t)
        (paddedPredictor adversary spare) := by
  obtain ⟨c₀, d₀, h₀⟩ := exists_paddedPredictor_stepOverhead_at 0
  obtain ⟨c₁, d₁, h₁⟩ := exists_paddedPredictor_stepOverhead_at 1
  have hbranch : ∀ (spareX cX dX : ℕ), cX ≤ c₀ + c₁ → dX ≤ max d₀ d₁ →
      (∀ (adversary : Distinguisher) (n t : ℕ),
        Game.WithinTimeUpTo encBool id (2 * n + spareX) t adversary →
        Game.WithinTimeUpTo encBool (fun k => 2 * k) n (paddedPredictorTime cX dX n t)
          (paddedPredictor adversary spareX)) →
      ∀ (adversary : Distinguisher) (n t : ℕ),
        Game.WithinTimeUpTo encBool id (2 * n + spareX) t adversary →
        Game.WithinTimeUpTo encBool (fun k => 2 * k) n
          (paddedPredictorTime (c₀ + c₁) (max d₀ d₁) n t)
          (paddedPredictor adversary spareX) := by
    intro spareX cX dX hcX hdX hX adversary n t hw
    obtain ⟨T, hTle, hT⟩ := hX adversary n t hw
    have hpow := Nat.pow_le_pow_right (Nat.le_add_left 1 n) hdX
    have hmul : cX * (n + 1) ^ dX ≤ (c₀ + c₁) * (n + 1) ^ max d₀ d₁ :=
      (Nat.mul_le_mul_left cX hpow).trans (Nat.mul_le_mul_right _ hcX)
    refine ⟨T, fun m hm => (hTle m hm).trans ?_, hT⟩
    simp only [paddedPredictorTime]
    omega
  refine ⟨c₀ + c₁, max d₀ d₁, fun spare hspare => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hspare with rfl | rfl
  · exact hbranch 0 c₀ d₀ (Nat.le_add_right c₀ c₁) (le_max_left d₀ d₁) h₀
  · exact hbranch 1 c₁ d₁ (Nat.le_add_left c₁ c₀) (le_max_right d₀ d₁) h₁

/-- Conditional reduction step (helper, not a security theorem): lifts a conditional
parity-prediction step (`GLWithinReduction`) to `predictionGame (paddedFunction f) paddedPredicate`
across both even and odd security parameters (`n = 2 * (n / 2) + n % 2`) (`#5285`, `#11120`,
`#11131`). -/
theorem padded_hardCore_indistinguishableWithin_of_reduction_le
    {f : List Bool → List Bool} {outLen prec : ℕ → ℕ} {tInv : ℕ → ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ≥0} (hprec : ∀ n, 0 < prec n)
    (hInv : Game.SuccWithin
      (fun inverter n => ProbComp.eval (inversionGame f inverter n))
      (Game.WithinTimeUpTo encBits outLen) ε)
    (hRed : ∀ n t adversary,
      Game.WithinTimeUpTo encBool (fun k => 2 * k) n t adversary →
        GLWithinReduction f outLen prec tInv n t adversary) :
    ∃ c d : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n =>
          ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate adversary n))
        (fun _ _ => PMF.uniformOfFintype Bool)
        (Game.WithinTimeUpTo encBool id)
        (fun n t => ⟨1 / (prec (n / 2) : ℝ) +
          8 * (ε (n / 2) (tInv (n / 2) (paddedPredictorTime c d (n / 2) t)) : ℝ),
          by positivity⟩) := by
  obtain ⟨c, d, hover⟩ := exists_paddedPredictor_stepOverhead
  have hparity := parityPrediction_indistinguishableWithin_of_reduction_le hprec hInv hRed
  refine ⟨c, d, fun n t adversary hw => ?_⟩
  have hspare : n % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt n (by decide))
  have hn : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hw' : Game.WithinTimeUpTo encBool id (2 * (n / 2) + n % 2) t adversary := by
    rwa [hn]
  have hpad : Game.WithinTimeUpTo encBool (fun k => 2 * k) (n / 2)
      (paddedPredictorTime c d (n / 2) t) (paddedPredictor adversary (n % 2)) :=
    hover (n % 2) hspare adversary (n / 2) t hw'
  have hbd := hparity (n / 2) (paddedPredictorTime c d (n / 2) t)
    (paddedPredictor adversary (n % 2)) hpad
  have heq : ProbComp.eval (predictionGame (paddedFunction f) paddedPredicate adversary n) =
      ProbComp.eval (parityPredictionGame f (paddedPredictor adversary (n % 2)) (n / 2)) := by
    conv_lhs => rw [← hn]
    exact eval_paddedPrediction f adversary (n / 2) (n % 2) hspare
  simpa only [heq] using hbd

/-- Conditional reduction step (helper, not a security theorem): composes
`padded_hardCore_indistinguishableWithin_of_reduction_le` with
`hardCore_prg_indistinguishableWithin_upTo` to yield a 1-bit concrete PRG bound for
`GoldreichLevin.generator f` when `f` permutes uniform bitstrings (`#5285`, `#11120`, `#11131`). -/
theorem generator_prg_indistinguishableWithin_of_reduction_le
    {f : List Bool → List Bool} {outLen prec : ℕ → ℕ} {tInv : ℕ → ℕ → ℕ}
    {ε : ℕ → ℕ → ℝ≥0}
    (huniform : ∀ n, (BitString.uniformList n).map f = BitString.uniformList n)
    (hprec : ∀ n, 0 < prec n)
    (hInv : Game.SuccWithin
      (fun inverter n => ProbComp.eval (inversionGame f inverter n))
      (Game.WithinTimeUpTo encBits outLen) ε)
    (hRed : ∀ n t adversary,
      Game.WithinTimeUpTo encBool (fun k => 2 * k) n t adversary →
        GLWithinReduction f outLen prec tInv n t adversary) :
    ∃ c₁ d₁ c₀ c d : ℕ,
      Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (prgRealGame (generator f) adversary n))
        (fun adversary n => ProbComp.eval (prgIdealGame (fun n => n + 1) adversary n))
        (Game.WithinTimeUpTo encBool (fun n => n + 1))
        (fun n t => ⟨1 / (prec (n / 2) : ℝ) +
          8 * (ε (n / 2) (tInv (n / 2)
            (paddedPredictorTime c d (n / 2) (hardCorePredictorTime c₁ d₁ c₀ n n t))) : ℝ),
          by positivity⟩) := by
  obtain ⟨c, d, hhc⟩ := padded_hardCore_indistinguishableWithin_of_reduction_le hprec hInv hRed
  obtain ⟨c₁, d₁, c₀, hprg⟩ := hardCore_prg_indistinguishableWithin_upTo
    (paddedFunction_uniform huniform) hhc
  exact ⟨c₁, d₁, c₀, c, d, hprg⟩

end Cslib.Crypto.GoldreichLevin
