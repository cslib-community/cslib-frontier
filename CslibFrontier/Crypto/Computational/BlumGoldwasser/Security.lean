/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BlumGoldwasser.HardCore
public import CslibFrontier.Crypto.Computational.Encryption.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF

/-!
# IND-CPA security of Blum–Goldwasser encryption

This module proves that the word-level Goldreich–Levin variant of Blum–Goldwasser public-key
encryption (`CslibFrontier/Crypto/Computational/BlumGoldwasser/Scheme.lean`) satisfies
`Encryption.INDCPAOn` for any fixed message length `k : ℕ`, directly under the existing standard
`Cslib.Crypto.RabinOneWay`, `Cslib.Crypto.FactoringHard`, and
`Cslib.Crypto.QuadraticResiduosityHard` assumptions.

## Proof structure

Fix a message length `k : ℕ`, an admissible uniform strict-PPT word adversary `A`, and a challenge
bit `bit : Bool`.

1. **Statistical switch to uniform quadratic residues** (`advantage_gameOn_hybridZero_le`): in
   `Encryption.gameOn (validMessages k) (keyGen gen) encrypt A bit n`, replacing the dyadic
   unit-sampling draw `r ← sampleModNat (n + |N|) N; s₁ = (unitOrOne N r) ^ 2 mod N` with a uniform
   quadratic residue `s ← uniformQR d` changes advantage by at most `5 / 2 ^ n`
   (`Game.advantage_sampleModNat_units_le` and `uniform_units_map_sq`).
2. **Bit-by-bit hybrid sequence** (`hybridGame k i`, `0 ≤ i ≤ k`): hybrid `i` replaces the first
   `i` ciphertext bits by independent uniform random bits and encrypts the remaining `k - i` bits
   `m.drop i` with `bgStream` starting from a uniform quadratic residue `s ← uniformQR d`.
3. **Adjacent hybrid step = Rabin parity prediction** (`advantage_hybrid_step_eq`): for each
   `i < k`, the uniform strict-PPT predictor `bgStepPredictor k i A bit` samples `trial ← Bool`,
   embeds the Rabin challenge `(N, y, mask)` at position `i` with masked bit `m[i] ^^ trial` and
   suffix `bgStream N mask y (m.drop (i + 1))`, and returns `if guess then trial else !trial`.
   Because squaring permutes `quadResidueSet d.p d.q` (`uniformQR_map_sq`), re-indexing `trial`
   against the hidden parity `p = listDot mask s.bits` yields exact equality
   `Game.advantage (hybridGame k i ...) (hybridGame k (i + 1) ...) =`
   `Game.guessingAdvantage (rabinParityGame ...)`, which is negligible by
   `RabinOneWay.negligible_rabinParityGame`.
4. **Top hybrid independence** (`hybridGame_top_false_eq_true`): at `i = k`, `m.drop k = []` for
   every valid pair `(m₀, m₁)`, so the `false` and `true` hybrids are identical.

## Main definitions

* `Cslib.Crypto.BlumGoldwasser.validMessages`: fixed-length (`k`-bit) challenge-pair admissibility.
* `Cslib.Crypto.BlumGoldwasser.bgStepPredictor`: the uniform strict-PPT Rabin parity predictor
  for hybrid step `i`.

## Main results

* `Cslib.Crypto.BlumGoldwasser.isPPTOn_bgStepPredictor`: uniform strict-PPT certificate for
  `bgStepPredictor`.
* `Cslib.Crypto.BlumGoldwasser.RabinOneWay.indcpaOn_blumGoldwasser`: `RabinOneWay` implies
  fixed-length (`k`-bit) `Encryption.INDCPAOn (validMessages k) encBits (keyGen gen) encrypt` for
  the Goldreich–Levin inner-product mask variant (a step toward #5293).
* `Cslib.Crypto.BlumGoldwasser.FactoringHard.indcpaOn_blumGoldwasser`: `FactoringHard` implies
  fixed-length (`k`-bit) `INDCPAOn` security for the Goldreich–Levin inner-product mask variant
  (a step toward #5293).
* `Cslib.Crypto.BlumGoldwasser.QuadraticResiduosityHard.indcpaOn_blumGoldwasser`:
  `QuadraticResiduosityHard` implies fixed-length (`k`-bit) `INDCPAOn` security for the
  Goldreich–Levin inner-product mask variant (a step toward #5293).

## References

* [O. Goldreich, L. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
  (inner-product hard-core bit used in each hybrid step).
* Step toward #5293, after M. Blum and S. Goldwasser, *An Efficient Probabilistic Public-Key
  Encryption Scheme Which Hides All Partial Information*, CRYPTO 1984 (Goldreich–Levin
  inner-product mask variant at fixed constant message length `k : ℕ`, rather than
  Blum–Goldwasser's LSB extraction or arbitrary polynomial-length `WordINDCPA`).
-/

public section

namespace Cslib.Crypto.BlumGoldwasser

open Probability BitString Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal

/-- Admissible challenge pairs of fixed length `k`: both messages have length `k`. -/
@[expose] def validMessages (k : ℕ) (_n : ℕ) (_pk : List Bool) (m₀ m₁ : List Bool) : Bool :=
  decide (m₀.length = k ∧ m₁.length = k)

/-- The Rabin parity predictor at hybrid step `i` for a `k`-bit message: given `(N, y, mask)`, run
`adversary.choose` on `pk = N`, sample a random trial bit `trial` and `i` uniform prefix bits,
encrypt the suffix `m.drop (i + 1)` from state `y`, place `m[i] ^^ trial` at position `i`, run
`adversary.guess`, and output `if guess then trial else !trial` (or `!trial` if invalid). -/
noncomputable def bgStepPredictor (k i : ℕ) (adversary : WordAdversary) (bit : Bool)
    (n : ℕ) : (ℕ × ℕ) × List Bool → ProbComp Bool
  | ((N, y), mask) => do
    let choice ← adversary.choose n (encNat N)
    let trial ← ProbComp.uniform Bool
    if validMessages k n (encNat N) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
      let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
      let prefixBits ← BitString.sampleList i
      let res := bgStream N mask y (m.drop (i + 1))
      let ctBits := prefixBits ++ ((m.getD i false ^^ trial) :: res.2)
      let guess ← adversary.guess n (ChoiceOut.state choice)
        (encProd encBits (encProd encNat encBits) (mask, res.1, ctBits))
      return if guess then trial else !trial
    else
      return !trial

/-- Encoding of the intermediate state inside `bgStepPredictor` after drawing `prefixBits`. -/
private abbrev encBgStepState :
    (((ℕ × (ℕ × ℕ) × List Bool) × ChoiceOut (List Bool)) × Bool) × List Bool ↪ List Bool :=
  encProd (encProd (encProd encRabinPredictorInput (encChoiceOut encBits)) encBool) encBits

/-- Computing the adversary's guessing input `(n, state, ct)` inside `bgStepPredictor` is
polynomial-time. -/
private theorem computableInPolyTime_bgStepGuessInput (i : ℕ) (bit : Bool) :
    ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ) × List Bool) × ChoiceOut (List Bool)) × Bool) × List Bool =>
        let m := if bit then ChoiceOut.msg₁ p.1.1.2 else ChoiceOut.msg₀ p.1.1.2
        let res := bgStream p.1.1.1.2.1.1 p.1.1.1.2.2 p.1.1.1.2.1.2 (m.drop (i + 1))
        let ctBits := p.2 ++ ((m.getD i false ^^ p.1.2) :: res.2)
        (p.1.1.1.1, ChoiceOut.state p.1.1.2,
          encProd encBits (encProd encNat encBits) (p.1.1.1.2.2, res.1, ctBits)))
      encBgStepState encGuessInput := by
  let EIn := encRabinPredictorInput
  let EChoice := encChoiceOut encBits
  let E1 := encProd EIn EChoice
  let E2 := encProd E1 encBool
  have hIn_n := ComputableInPolyTime.fst encUnary (encProd (encProd encNat encNat) encBits)
  have hIn_rest := ComputableInPolyTime.snd encUnary (encProd (encProd encNat encNat) encBits)
  have hIn_Ny := (ComputableInPolyTime.fst (encProd encNat encNat) encBits).comp hIn_rest
  have hIn_N := (ComputableInPolyTime.fst encNat encNat).comp hIn_Ny
  have hIn_y := (ComputableInPolyTime.snd encNat encNat).comp hIn_Ny
  have hIn_mask := (ComputableInPolyTime.snd (encProd encNat encNat) encBits).comp hIn_rest
  have hE3_2 := ComputableInPolyTime.fst E2 encBits
  have hE3_pref := ComputableInPolyTime.snd E2 encBits
  have hE3_1 := (ComputableInPolyTime.fst E1 encBool).comp hE3_2
  have hE3_trial := (ComputableInPolyTime.snd E1 encBool).comp hE3_2
  have hE3_in := (ComputableInPolyTime.fst EIn EChoice).comp hE3_1
  have hE3_choice := (ComputableInPolyTime.snd EIn EChoice).comp hE3_1
  have hE3_msgs := (ComputableInPolyTime.fst (encProd encBits encBits) encBits).comp hE3_choice
  have hE3_m0 := (ComputableInPolyTime.fst encBits encBits).comp hE3_msgs
  have hE3_m1 := (ComputableInPolyTime.snd encBits encBits).comp hE3_msgs
  have hE3_m : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ) × List Bool) × ChoiceOut (List Bool)) × Bool) × List Bool =>
        if bit then ChoiceOut.msg₁ p.1.1.2 else ChoiceOut.msg₀ p.1.1.2) encBgStepState encBits := by
    cases bit <;> assumption
  have hE3_state := (ComputableInPolyTime.snd (encProd encBits encBits) encBits).comp hE3_choice
  have hE3_stream := computableInPolyTime_bgStream (hIn_N.comp hE3_in) (hIn_mask.comp hE3_in)
    (hIn_y.comp hE3_in) (hE3_m.bitsDropWithInput (.const (i + 1)))
  have hE3_mbit : ComputableInPolyTime
      (fun p : (((ℕ × (ℕ × ℕ) × List Bool) × ChoiceOut (List Bool)) × Bool) × List Bool =>
        (if bit then ChoiceOut.msg₁ p.1.1.2 else ChoiceOut.msg₀ p.1.1.2).getD i false)
      encBgStepState encBool := by
    have hopt := (ComputableInPolyTime.bitsGetElem? hE3_m (.const i)).optionGetDWithInput
      (.const false)
    simpa only [← List.getD_eq_getElem?_getD] using hopt
  have hE3_ctBits := ComputableInPolyTime.bitsAppend hE3_pref
    (ComputableInPolyTime.bitsCons (ComputableInPolyTime.bool_xor.comp (hE3_mbit.prod hE3_trial))
      ((ComputableInPolyTime.snd encNat encBits).comp hE3_stream))
  have hE3_ct := ((hIn_mask.comp hE3_in).prod
    (((ComputableInPolyTime.fst encNat encBits).comp hE3_stream).prod hE3_ctBits)).encoding_comp
  exact (hIn_n.comp hE3_in).prod (hE3_state.prod hE3_ct)

/-- `bgStepPredictor` is uniform strict PPT whenever `adversary` is. -/
theorem isPPTOn_bgStepPredictor (k i : ℕ) {adversary : WordAdversary}
    (hA : adversary.IsPPT) (bit : Bool) :
    IsPPTOn encRabinPredictorInput encBool
      (fun input => bgStepPredictor k i adversary bit input.1 input.2) := by
  let EIn := encRabinPredictorInput
  let EChoice := encChoiceOut encBits
  let E1 := encProd EIn EChoice
  let E2 := encProd E1 encBool
  have hIn_n := ComputableInPolyTime.fst encUnary (encProd (encProd encNat encNat) encBits)
  have hIn_rest := ComputableInPolyTime.snd encUnary (encProd (encProd encNat encNat) encBits)
  have hIn_N := (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.fst (encProd encNat encNat) encBits).comp hIn_rest)
  have hE2_1 := ComputableInPolyTime.fst E1 encBool
  have hE2_trial := ComputableInPolyTime.snd E1 encBool
  have hE2_choice := (ComputableInPolyTime.snd EIn EChoice).comp hE2_1
  have hE2_msgs := (ComputableInPolyTime.fst (encProd encBits encBits) encBits).comp hE2_choice
  have hE2_m0 := (ComputableInPolyTime.fst encBits encBits).comp hE2_msgs
  have hE2_m1 := (ComputableInPolyTime.snd encBits encBits).comp hE2_msgs
  have hvalid : ComputableInPolyTime
      (fun p : ((ℕ × (ℕ × ℕ) × List Bool) × ChoiceOut (List Bool)) × Bool =>
        validMessages k p.1.1.1 (encNat p.1.1.2.1.1) (ChoiceOut.msg₀ p.1.2)
          (ChoiceOut.msg₁ p.1.2)) E2 encBool := by
    simpa only [validMessages, Function.comp_def, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.msgs]
      using ComputableInPolyTime.decide_and
        (ComputableInPolyTime.unary_decide_eq (ComputableInPolyTime.length_bits.comp hE2_m0)
          (.const k))
        (ComputableInPolyTime.unary_decide_eq (ComputableInPolyTime.length_bits.comp hE2_m1)
          (.const k))
  have hE3_trial := hE2_trial.comp (ComputableInPolyTime.fst E2 encBits)
  have hpost : ComputableInPolyTime
      (fun q : ((((ℕ × (ℕ × ℕ) × List Bool) × ChoiceOut (List Bool)) × Bool) × List Bool) × Bool =>
        if q.2 then q.1.1.2 else !q.1.1.2) (encProd encBgStepState encBool) encBool := by
    have hxor := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_xor.comp
        ((ComputableInPolyTime.snd encBgStepState encBool).prod
          (hE3_trial.comp (ComputableInPolyTime.fst encBgStepState encBool))))
    have heq : (fun q : ((((ℕ × (ℕ × ℕ) × List Bool) × ChoiceOut (List Bool)) × Bool) × List Bool) ×
        Bool => !(q.2 ^^ q.1.1.2)) =
        (fun q => if q.2 then q.1.1.2 else !q.1.1.2) := funext fun q => by
      cases q.2 <;> cases q.1.1.2 <;> rfl
    simpa only [Function.comp_def, heq] using hxor
  have hthen : IsPPTOn E2 encBool (fun p => do
      let m := if bit then ChoiceOut.msg₁ p.1.2 else ChoiceOut.msg₀ p.1.2
      let prefixBits ← BitString.sampleList i
      let res := bgStream p.1.1.2.1.1 p.1.1.2.2 p.1.1.2.1.2 (m.drop (i + 1))
      let ctBits := prefixBits ++ ((m.getD i false ^^ p.2) :: res.2)
      let guess ← adversary.guess p.1.1.1 (ChoiceOut.state p.1.2)
        (encProd encBits (encProd encNat encBits) (p.1.1.2.2, res.1, ctBits))
      return if guess then p.2 else !p.2) :=
    (ComputableInPolyTime.sampleList (.const i)).bind_with
      ((hA.guess.preprocess (computableInPolyTime_bgStepGuessInput i bit)).bind_with hpost.isPPTOn)
  have helse : IsPPTOn E2 encBool (fun p => pure (!p.2)) :=
    (ComputableInPolyTime.bool_not.comp hE2_trial).isPPTOn
  unfold bgStepPredictor
  exact (hA.choose.on.preprocess (hIn_n.prod hIn_N.encoding_comp)).bind_with
    ((isPPTOn_uniform_bool E1).bind_with (IsPPTOn.cond hvalid hthen helse))

/-! ### Hybrid games -/

/-- Hybrid game `i` (`0 ≤ i ≤ k`): the first `i` ciphertext bits are uniform random bits
independent of the message, while the remaining bits `m.drop i` are produced by `bgStream` starting
from a uniform quadratic residue `s ← uniformQR d`. -/
private noncomputable def hybridGame (k i : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (bit : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun d =>
    (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
      if validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
        let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
        (uniformQR d).bind fun s =>
          (BitString.uniformList d.modulus.bits.length).bind fun mask =>
            (BitString.uniformList i).bind fun prefixBits =>
              let res := bgStream d.modulus mask (s : ZMod d.modulus).val (m.drop i)
              ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
                (encProd encBits (encProd encNat encBits) (mask, res.1, prefixBits ++ res.2)))
      else
        PMF.pure false

/-- Explicit evaluation of `gameOn (validMessages k) (keyGen gen) encrypt`. -/
private theorem eval_gameOn_blumGoldwasser (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary bit n) =
      (ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
          if validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice)
          then
            let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
            (ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
              fun r =>
                (BitString.uniformList d.modulus.bits.length).bind fun mask =>
                  let res := bgStream d.modulus mask (powMod d.modulus (unitOrOne d.modulus r) 2) m
                  ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
                    (encProd encBits (encProd encNat encBits) (mask, res.1, res.2)))
          else
            PMF.pure false := by
  rw [eval_gameOn]
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  congr 1 with d : 1
  congr 1 with choice : 1
  by_cases hval : validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice)
      (ChoiceOut.msg₁ choice) = true
  · simp only [hval, ↓reduceIte, encrypt, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.bind_bind, PMF.pure_bind, ofBits_encNat]
    simp only [encNat_apply]
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]

/-- Step `0` of the hybrid sequence is within `5 / 2 ^ n` of the real IND-CPA game. -/
private theorem advantage_gameOn_hybridZero_le (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    Game.advantage (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary bit n))
      (hybridGame k 0 gen adversary bit n) ≤ 5 / 2 ^ n := by
  rw [eval_gameOn_blumGoldwasser, hybridGame]
  refine Game.advantage_bind_le_of_support _ _ _ fun d hd => ?_
  have : NeZero (d.p * d.q) := ⟨d.modulus_pos.ne'⟩
  refine Game.advantage_bind_le_of_support _ _ _ fun choice _ => ?_
  by_cases hval : validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice)
      (ChoiceOut.msg₁ choice) = true
  · simp only [hval, ↓reduceIte, BitString.uniformList_zero, PMF.pure_bind, List.drop_zero,
      List.nil_append]
    let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
    let cont : ℕ → Game := fun s₁ =>
      (BitString.uniformList d.modulus.bits.length).bind fun mask =>
        let res := bgStream d.modulus mask s₁ m
        ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
          (encProd encBits (encProd encNat encBits) (mask, res.1, res.2)))
    have hqr : (uniformQR d).bind (fun s => cont (s : ZMod d.modulus).val) =
        (PMF.uniformOfFintype (ZMod d.modulus)ˣ).bind fun u =>
          cont (powMod d.modulus (unitOrOne d.modulus u.val.val) 2) := by
      rw [← uniform_units_map_sq d, PMF.bind_map]
      congr 1 with u : 1
      have hcop : Nat.gcd u.val.val d.modulus = 1 := ZMod.val_coe_unit_coprime u
      have huo : unitOrOne d.modulus u.val.val = u.val.val := by simp [unitOrOne, hcop]
      have hsq : powMod d.modulus u.val.val 2 =
          ((u ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val := by
        rw [powMod_of_ne_zero d.modulus_pos.ne', Units.val_pow_eq_pow_val, ← ZMod.val_natCast,
          Nat.cast_pow, ZMod.natCast_zmod_val]
      simp only [Function.comp_def, huo, hsq]
    change Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat d.modulus).length) d.modulus)).bind
        fun r => cont (powMod d.modulus (unitOrOne d.modulus r) 2))
      ((uniformQR d).bind fun s => cont (s : ZMod d.modulus).val) ≤ 5 / 2 ^ n
    rw [hqr]
    exact Game.advantage_sampleModNat_units_le d.hp d.hq d.hpq (hsize n d hd).1 (hsize n d hd).2
      fun r => cont (powMod d.modulus (unitOrOne d.modulus r) 2)
  · simp only [hval, Bool.false_eq_true, ↓reduceIte, Game.advantage_self, zero_le]

/-- At the top hybrid `i = k`, the `false` and `true` games are identical because `m.drop k = []`
for every valid challenge pair. -/
private theorem hybridGame_top_false_eq_true (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (n : ℕ) :
    hybridGame k k gen adversary false n = hybridGame k k gen adversary true n := by
  unfold hybridGame
  congr 1 with d : 1
  congr 1 with choice : 1
  by_cases hval : validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice)
      (ChoiceOut.msg₁ choice) = true
  · simp only [hval, ↓reduceIte, Bool.false_eq_true]
    simp only [validMessages, decide_eq_true_eq] at hval
    simp only [List.drop_eq_nil_iff.mpr hval.1.le, List.drop_eq_nil_iff.mpr hval.2.le]
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]

/-- Helper game for hybrid step `i`: like `hybridGame k i`, but bit `i` of the ciphertext is masked
with `if flipped then !p else p` where `p = listDot mask s.bits`. -/
private noncomputable def stepMaskGame (k i : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (adversary : WordAdversary) (bit flipped : Bool) (n : ℕ) : Game :=
  (ProbComp.eval (gen n)).bind fun d =>
    (uniformQR d).bind fun s =>
      (BitString.uniformList d.modulus.bits.length).bind fun mask =>
        (ProbComp.eval (adversary.choose n (encNat d.modulus))).bind fun choice =>
          if validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice)
          then
            let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
            let p := listDot mask (s : ZMod d.modulus).val.bits
            let padBit := if flipped then !p else p
            (BitString.uniformList i).bind fun prefixBits =>
              let res := bgStream d.modulus mask
                ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val (m.drop (i + 1))
              ProbComp.eval (adversary.guess n (ChoiceOut.state choice)
                (encProd encBits (encProd encNat encBits)
                  (mask, res.1, prefixBits ++ ((m.getD i false ^^ padBit) :: res.2))))
          else
            PMF.pure false

/-- Commuting an independent adversary choice past `uniformQR d` and `uniformList |N|` under a
validity guard. -/
private theorem bind_choose_comm_qr_mask {α : Type*} (μ : PMF α) (d : BlumDesc) (cond : α → Bool)
    (K : α → (ZMod d.modulus)ˣ → List Bool → Game) :
    (μ.bind fun a => if cond a then
        (uniformQR d).bind fun s => (BitString.uniformList d.modulus.bits.length).bind fun mask =>
          K a s mask
      else PMF.pure false) =
      (uniformQR d).bind fun s => (BitString.uniformList d.modulus.bits.length).bind fun mask =>
        μ.bind fun a => if cond a then K a s mask else PMF.pure false := by
  have hsplit : ∀ a,
      (if cond a then
        (uniformQR d).bind fun s => (BitString.uniformList d.modulus.bits.length).bind fun mask =>
          K a s mask
      else PMF.pure false) =
      (uniformQR d).bind fun s => (BitString.uniformList d.modulus.bits.length).bind fun mask =>
        if cond a then K a s mask else PMF.pure false := fun a => by
    cases cond a <;> simp [PMF.bind_const]
  simp_rw [hsplit]
  rw [PMF.bind_comm μ]
  congr 1 with s : 1
  exact PMF.bind_comm _ _ _

/-- `hybridGame k i` coincides with `stepMaskGame k i ... false` whenever `i < k`. -/
private theorem hybridGame_eq_stepMaskGame_false {k i : ℕ} (hi : i < k)
    (gen : ℕ → ProbComp BlumDesc) (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    hybridGame k i gen adversary bit n = stepMaskGame k i gen adversary bit false n := by
  unfold hybridGame stepMaskGame
  congr 1 with d : 1
  have : NeZero d.modulus := ⟨d.modulus_pos.ne'⟩
  rw [bind_choose_comm_qr_mask]
  congr 1 with s : 1
  congr 1 with mask : 1
  congr 1 with choice : 1
  by_cases hval : validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice)
      (ChoiceOut.msg₁ choice) = true
  · simp only [hval, ↓reduceIte, Bool.false_eq_true]
    simp only [validMessages, decide_eq_true_eq] at hval
    have hmlen : (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice).length = k := by
      cases bit <;> simp [hval]
    have hdrop : (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice).drop i =
        (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice).getD i false ::
          (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice).drop (i + 1) := by
      have hlt : i < (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice).length :=
        hmlen ▸ hi
      rw [List.drop_eq_getElem_cons hlt]
      simp [List.getD_eq_getElem?_getD, hlt]
    have hsq : powMod d.modulus (s : ZMod d.modulus).val 2 =
        ((s ^ 2 : (ZMod d.modulus)ˣ) : ZMod d.modulus).val := by
      rw [powMod_of_ne_zero d.modulus_pos.ne', Units.val_pow_eq_pow_val, ← ZMod.val_natCast,
        Nat.cast_pow, ZMod.natCast_zmod_val]
    congr 1 with prefixBits : 1
    simp only [hdrop, bgStream_cons, hsq]
  · simp only [hval, Bool.false_eq_true, ↓reduceIte]

/-- `hybridGame k (i + 1)` is the uniform average of `stepMaskGame ... false` and `... true`. -/
private theorem hybridGame_succ_eq_uniform_stepMaskGame (k i : ℕ)
    (gen : ℕ → ProbComp BlumDesc) (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    hybridGame k (i + 1) gen adversary bit n =
      (PMF.uniformOfFintype Bool).bind fun flipped =>
        stepMaskGame k i gen adversary bit flipped n := by
  unfold hybridGame stepMaskGame
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  congr 1 with d : 1
  rw [bind_choose_comm_qr_mask]
  conv_lhs => rw [← uniformQR_map_sq d, PMF.bind_map]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  congr 1 with s : 1
  dsimp only [Function.comp_def]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  congr 1 with mask : 1
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  congr 1 with choice : 1
  by_cases hval : validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice)
      (ChoiceOut.msg₁ choice) = true
  · simp only [hval, ↓reduceIte]
    rw [BitString.uniformList_snoc, PMF.bind_bind]
    simp_rw [PMF.bind_map]
    rw [PMF.bind_comm (BitString.uniformList i)]
    let m := if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice
    let p := listDot mask (s : ZMod d.modulus).val.bits
    let e : Bool ≃ Bool :=
      { toFun := fun flipped => m.getD i false ^^ (if flipped then !p else p)
        invFun := fun b => (b ^^ m.getD i false) != p
        left_inv := fun fl => by cases fl <;> cases m.getD i false <;> cases p <;> rfl
        right_inv := fun b => by cases b <;> cases m.getD i false <;> cases p <;> rfl }
    conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
    congr 1 with flipped : 1
    simp only [Function.comp_def, List.append_assoc, List.singleton_append, e, Equiv.coe_fn_mk]
    rfl
  · simp only [hval, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

/-- `rabinParityGame` on `bgStepPredictor` equals the hidden-bit game on `stepMaskGame`. -/
private theorem rabinParityGame_bgStepPredictor_eq (k i : ℕ)
    (gen : ℕ → ProbComp BlumDesc) (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    rabinParityGame (fun m => ProbComp.eval (gen m)) (bgStepPredictor k i adversary bit) n =
      (PMF.uniformOfFintype Bool).bind fun eq =>
        (stepMaskGame k i gen adversary bit (!eq) n).map fun guess => guess == eq := by
  unfold rabinParityGame bgStepPredictor stepMaskGame
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.map_bind]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  congr 1 with d : 1
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  congr 1 with s : 1
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  congr 1 with mask : 1
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool)]
  congr 1 with choice : 1
  let p := listDot mask (s : ZMod d.modulus).val.bits
  let e : Bool ≃ Bool :=
    { toFun := fun eq => if !eq then !p else p
      invFun := fun trial => trial == p
      left_inv := fun eq => by cases eq <;> cases p <;> rfl
      right_inv := fun tr => by cases tr <;> cases p <;> rfl }
  conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
  congr 1 with eq : 1
  simp only [Function.comp_def, e, Equiv.coe_fn_mk]
  by_cases hval : validMessages k n (encNat d.modulus) (ChoiceOut.msg₀ choice)
      (ChoiceOut.msg₁ choice) = true
  · simp only [hval, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
      PMF.map_bind, PMF.pure_map]
    congr 1 with prefixBits : 1
    congr 1 with guess : 1
    change PMF.pure ((if guess = true then if (!eq) = true then !p else p else
        !(if (!eq) = true then !p else p)) == p) = PMF.pure (guess == eq)
    congr 1
    cases eq <;> cases p <;> cases guess <;> rfl
  · simp only [hval, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
    change PMF.pure ((!(if (!eq) = true then !p else p)) == p) = PMF.pure (false == eq)
    congr 1
    cases eq <;> cases p <;> rfl

/-- Exact equality between adjacent hybrid advantage and parity-prediction guessing advantage. -/
private theorem advantage_hybrid_step_eq {k i : ℕ} (hi : i < k)
    (gen : ℕ → ProbComp BlumDesc) (adversary : WordAdversary) (bit : Bool) (n : ℕ) :
    Game.advantage (hybridGame k i gen adversary bit n)
      (hybridGame k (i + 1) gen adversary bit n) =
      Game.guessingAdvantage
        (rabinParityGame (fun m => ProbComp.eval (gen m))
          (bgStepPredictor k i adversary bit) n) := by
  let g : Bool → Game := fun eq => stepMaskGame k i gen adversary bit (!eq) n
  have h0 : hybridGame k i gen adversary bit n = g true := by
    simpa [g] using hybridGame_eq_stepMaskGame_false hi gen adversary bit n
  have h1 : (Game.succProbability (hybridGame k (i + 1) gen adversary bit n) : ℝ) =
      ((Game.succProbability (g true) : ℝ) + Game.succProbability (g false)) / 2 := by
    rw [hybridGame_succ_eq_uniform_stepMaskGame, Game.succProbability_uniform]
    simp [g, add_comm]
  have hpar : (Game.succProbability
      (rabinParityGame (fun m => ProbComp.eval (gen m))
        (bgStepPredictor k i adversary bit) n) : ℝ) =
      (1 - (Game.succProbability (g false) : ℝ) + Game.succProbability (g true)) / 2 := by
    rw [rabinParityGame_bgStepPredictor_eq]
    exact Game.succProbability_uniform_bool_beq g
  apply NNReal.eq
  rw [Game.coe_advantage, Game.coe_guessingAdvantage, h0, h1, hpar]
  congr 1
  ring

/-- Negligibility across all `k` hybrids from `hybridGame k 0` to `hybridGame k k`. -/
private theorem negligible_hybrid_zero_to_top (k : ℕ) (gen : ℕ → ProbComp BlumDesc)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hRabin : RabinOneWay fun n => ProbComp.eval (gen n))
    {adversary : WordAdversary} (hA : adversary.IsPPT) (bit : Bool) :
    Negligible fun n => Game.advantage (hybridGame k 0 gen adversary bit n)
      (hybridGame k k gen adversary bit n) := by
  have hstep : ∀ i ∈ Finset.range k,
      Negligible fun n => Game.advantage (hybridGame k i gen adversary bit n)
        (hybridGame k (i + 1) gen adversary bit n) := by
    intro i hi
    have hlt : i < k := Finset.mem_range.mp hi
    have hneg := RabinOneWay.negligible_rabinParityGame hsize hRabin
      (isPPTOn_bgStepPredictor k i hA bit)
    exact negligible_of_le hneg fun n => (advantage_hybrid_step_eq hlt gen adversary bit n).le
  have hsum : ∀ m ≤ k, Negligible fun n => ∑ i ∈ Finset.range m,
      Game.advantage (hybridGame k i gen adversary bit n)
        (hybridGame k (i + 1) gen adversary bit n) := by
    intro m
    induction m with
    | zero => intro _; simp [negligible_zero]
    | succ m ih =>
      intro hm
      simp_rw [Finset.sum_range_succ]
      exact (ih (Nat.le_of_succ_le hm)).add (hstep m (Finset.mem_range.mpr hm))
  exact negligible_of_le (hsum k le_rfl) fun n =>
    Game.advantage_hybrid_le_sum (fun i => hybridGame k i gen adversary bit n) k

/-! ### Main IND-CPA security theorems -/

/-- Fixed-length (`k`-bit) IND-CPA security for the **Goldreich–Levin inner-product mask
variant** of Blum–Goldwasser encryption under `RabinOneWay` (a step toward #5293, not the
Blum–Goldwasser 1984 LSB or arbitrary polynomial-length `WordINDCPA` endpoint): each pad bit
is extracted via `listDot mask s.bits` using a public `|N|`-bit mask carried in the ciphertext
(per [GoldreichLevin1989]) rather than Blum–Goldwasser's least-significant-bit extraction, and
`INDCPAOn (validMessages k)` fixes a constant message length `k : ℕ` independent of the security
parameter `n`. Security holds against all uniform strict-PPT word adversaries
(`WordAdversary.IsPPT`). The prime-size guard `hsize` (`n ≤ d.p.size ∧ n ≤ d.q.size`) ensures
that the dyadic sampler `ProbComp.sampleModNat` followed by `unitOrOne` is within `5 / 2 ^ n`
statistical distance of a uniform quadratic residue (and of the Rabin challenge law). -/
theorem RabinOneWay.indcpaOn_blumGoldwasser (k : ℕ) {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hRabin : RabinOneWay fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt := by
  intro adversary hA
  have hfalse : Negligible fun n =>
      Game.advantage
        (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary false n))
        (hybridGame k k gen adversary false n) := by
    refine negligible_of_le
      ((negligible_const_div_two_pow 5).add
        (negligible_hybrid_zero_to_top k gen hsize hRabin hA false)) fun n => ?_
    exact (Game.advantage_triangle _ (hybridGame k 0 gen adversary false n) _).trans
      (add_le_add (advantage_gameOn_hybridZero_le k gen hsize adversary false n) le_rfl)
  have htrue : Negligible fun n =>
      Game.advantage (hybridGame k k gen adversary true n)
        (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary true n)) := by
    refine negligible_of_le
      ((negligible_hybrid_zero_to_top k gen hsize hRabin hA true).add
        (negligible_const_div_two_pow 5)) fun n => ?_
    have h1 : Game.advantage (hybridGame k k gen adversary true n)
        (hybridGame k 0 gen adversary true n) =
        Game.advantage (hybridGame k 0 gen adversary true n)
          (hybridGame k k gen adversary true n) := Game.advantage_comm _ _
    have h2 : Game.advantage (hybridGame k 0 gen adversary true n)
        (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary true n)) ≤
        5 / 2 ^ n := by
      rw [Game.advantage_comm]
      exact advantage_gameOn_hybridZero_le k gen hsize adversary true n
    exact (Game.advantage_triangle _ (hybridGame k 0 gen adversary true n) _).trans
      (h1 ▸ add_le_add le_rfl h2)
  refine negligible_of_le (hfalse.add htrue) fun n => ?_
  calc Game.advantage
        (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary false n))
        (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary true n))
      ≤ Game.advantage
          (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary false n))
          (hybridGame k k gen adversary false n) +
        Game.advantage (hybridGame k k gen adversary false n)
          (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary true n)) :=
        Game.advantage_triangle _ _ _
    _ = Game.advantage
          (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary false n))
          (hybridGame k k gen adversary false n) +
        Game.advantage (hybridGame k k gen adversary true n)
          (ProbComp.eval (gameOn (validMessages k) (keyGen gen) encrypt adversary true n)) := by
        rw [hybridGame_top_false_eq_true]

/-- Fixed-length (`k`-bit) IND-CPA security for the **Goldreich–Levin inner-product mask
variant** of Blum–Goldwasser encryption under `FactoringHard` (a step toward #5293, not the
Blum–Goldwasser 1984 LSB or arbitrary polynomial-length `WordINDCPA` endpoint): each pad bit
is extracted via `listDot mask s.bits` using a public `|N|`-bit mask carried in the ciphertext
(per [GoldreichLevin1989]) rather than Blum–Goldwasser's least-significant-bit extraction, and
`INDCPAOn (validMessages k)` fixes a constant message length `k : ℕ` independent of the security
parameter `n`. Security holds against all uniform strict-PPT word adversaries
(`WordAdversary.IsPPT`), via `rabinOneWay_of_factoringHard`. The prime-size guard `hsize`
(`n ≤ d.p.size ∧ n ≤ d.q.size`) ensures that the dyadic sampler `ProbComp.sampleModNat` followed
by `unitOrOne` is within `5 / 2 ^ n` statistical distance of a uniform quadratic residue (and of
the Rabin challenge law). -/
theorem FactoringHard.indcpaOn_blumGoldwasser (k : ℕ) {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hFac : FactoringHard fun n => ProbComp.eval (gen n)) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt :=
  RabinOneWay.indcpaOn_blumGoldwasser k hsize (rabinOneWay_of_factoringHard hFac)

/-- Fixed-length (`k`-bit) IND-CPA security for the **Goldreich–Levin inner-product mask
variant** of Blum–Goldwasser encryption under `QuadraticResiduosityHard` (a step toward #5293,
not the Blum–Goldwasser 1984 LSB or arbitrary polynomial-length `WordINDCPA` endpoint): each pad
bit is extracted via `listDot mask s.bits` using a public `|N|`-bit mask carried in the ciphertext
(per [GoldreichLevin1989]) rather than Blum–Goldwasser's least-significant-bit extraction, and
`INDCPAOn (validMessages k)` fixes a constant message length `k : ℕ` independent of the security
parameter `n`. Security holds against all uniform strict-PPT word adversaries
(`WordAdversary.IsPPT`), via `QuadraticResiduosityHard.factoringHard` for any Blum-modulus
generator `gen` whose modulus distribution matches `setup` (`hmod`). The prime-size guard
`hsize` (`n ≤ d.p.size ∧ n ≤ d.q.size`) ensures that the dyadic sampler `ProbComp.sampleModNat`
followed by `unitOrOne` is within `5 / 2 ^ n` statistical distance of a uniform quadratic residue
(and of the Rabin challenge law). -/
theorem QuadraticResiduosityHard.indcpaOn_blumGoldwasser (k : ℕ) {setup : ℕ → PMF ModulusDesc}
    {gen : ℕ → ProbComp BlumDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard setup)
    (hmod : ∀ n, (setup n).map ModulusDesc.modulus = (ProbComp.eval (gen n)).map BlumDesc.modulus) :
    INDCPAOn (validMessages k) encBits (keyGen gen) encrypt :=
  FactoringHard.indcpaOn_blumGoldwasser k hsize (hQR.factoringHard hmod)

end Cslib.Crypto.BlumGoldwasser
