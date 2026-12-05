/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.PseudorandomPermutation.Concrete
import CslibFrontier.Crypto.Computational.KeyExchange.Concrete
import CslibFrontier.Crypto.Protocols.BellareMicaliOT.Concrete
import CslibFrontier.Crypto.Protocols.BurmesterDesmedt.Concrete
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontierTests.Crypto.PrimeFieldGroups
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime

/-!
# Checked concrete security tests for PRP switching, DHKE–CDH, DH OT, and Burmester–Desmedt

Exercises the concrete `(t, q, ε)`, finite-control `PTMLenBudget` / `PTMPolyBudget`, and
statistical security theorems and non-vacuity refutations in:

* `CslibFrontier/Crypto/Computational/PseudorandomPermutation/Concrete.lean`
* `CslibFrontier/Crypto/Computational/KeyExchange/Concrete.lean`
* `CslibFrontier/Crypto/Protocols/BellareMicaliOT/Concrete.lean`
* `CslibFrontier/Crypto/Protocols/BurmesterDesmedt/Concrete.lean`

Each test below states explicitly which parameters/witnesses are instantiated concretely by the test
and which hypotheses remain caller-supplied parameters.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcretePrpDhkeOt

open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols.BellareMicaliOT
open Cslib.Crypto.Protocols.BurmesterDesmedt Turing.MultiTapeTM Filter
open CslibFrontierTests.Crypto.PrimeFieldGroups
open scoped NNReal

/-! ### 1. Concrete PRP/PRF switching and birthday tightness (Boneh–Shoup 4.1.3 & 4.4.3) -/

/-- 128-bit strong PRP/PRF bidirectional switching against `forgetfulAnswer` at `q = 2 ^ 20`.
Instantiated: `blockLen := fun _ => 128`, `n = 0`, `q = 2 ^ 20`, and the unconditional switching
theorem. Parameterized: arbitrary `(t, 2 ^ 20)` distinguisher `(adversary, hw)`. -/
example (t : ℕ) (adversary : StrongPRPDistinguisher)
    (hw : Game.WithinTimeAndQueries encBool 0 (t, 2 ^ 20) adversary) :
    Game.advantage
      (ProbComp.eval (strongPRPIdealGame (fun _ => 128) adversary 0))
      (strongPRPForgetfulGame (fun _ => 128) adversary 0) ≤
        ((2 ^ 20 : ℕ).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹ :=
  indistinguishableWithin_strongPRPIdealGame_forgetful (fun _ => 128) 0 (t, 2 ^ 20) adversary hw

/-- Explicit 128-bit numerical ceiling: at `q = 2 ^ 20`, strong switching loss is below `2 ^ (-88)`
(no uninstantiated assumptions). -/
example :
    ((2 ^ 20 : ℕ).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹ < ((2 : ℝ≥0) ^ 88)⁻¹ := by
  have hcho : ((2 ^ 20 : ℕ).choose 2 : ℝ≥0) < (2 : ℝ≥0) ^ 40 := by
    norm_num [Nat.choose_two_right]
  have hdiv : ((2 ^ 20 : ℕ).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹ <
      (2 : ℝ≥0) ^ 40 * ((2 : ℝ≥0) ^ 128)⁻¹ :=
    mul_lt_mul_of_pos_right hcho (by positivity)
  refine hdiv.trans_eq ?_
  rw [show (2 : ℝ≥0) ^ 128 = (2 : ℝ≥0) ^ 40 * (2 : ℝ≥0) ^ 88 by ring]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- 128-bit ideal PRP/PRF switching at `q = 2 ^ 20`. Instantiated: `blockLen := fun _ => 128`,
`n = 0`, `q = 2 ^ 20`. Parameterized: arbitrary `(t, 2 ^ 20)` distinguisher `(adversary, hw)`. -/
example (t : ℕ) (adversary : OracleDistinguisher)
    (hw : Game.WithinTimeAndQueries encBool 0 (t, 2 ^ 20) adversary) :
    Game.advantage
      (ProbComp.eval (prpIdealGame (fun _ => 128) adversary 0))
      (ProbComp.eval (prfIdealGame (fun _ => 128) (fun _ => 128) adversary 0)) ≤
        ((2 ^ 20 : ℕ).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ 128)⁻¹ :=
  indistinguishableWithin_prpIdealGame_prfIdealGame (fun _ => 128) 0 (t, 2 ^ 20) adversary hw

/-- Asymptotic recovery of bidirectional strong PRP vs. forgetful switching for `blockLen := id`
(no uninstantiated assumptions). -/
example :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (strongPRPIdealGame id adversary n))
      (strongPRPForgetfulGame id)
      (IsOraclePPT encBool) :=
  indistinguishable_strongPRPIdealGame_forgetful_of_concrete (by
    simpa only [one_div, id_eq] using negligible_one_div_two_pow)

/-- Concrete 4-bit identity cipher exercising the concrete birthday lower-bound refutations. -/
private def fourBitIdCipher : BlockCipher where
  keyLen := id
  blockLen := fun _ => 4
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.const 4
  encrypt _ _ block := block
  decrypt _ _ block := block
  encrypt_polyTime := ComputableInPolyTime.snd' (.snd _ _)
  decrypt_polyTime := ComputableInPolyTime.snd' (.snd _ _)
  length_encrypt _ _ _ _ hblock := hblock
  length_decrypt _ _ _ _ hblock := hblock
  decrypt_encrypt _ _ _ _ _ := rfl
  encrypt_decrypt _ _ _ _ _ := rfl

example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n => ProbComp.eval (fourBitIdCipher.prpRealGame adversary n))
        (fun adversary n => ProbComp.eval
          (prfIdealGame fourBitIdCipher.blockLen fourBitIdCipher.blockLen adversary n))
        (Game.WithinTimeAndQueries encBool)
        fun _ _ => 1 / 3 := by
  refine not_indistinguishableWithin_prpRealGame_prfIdealGame_half fourBitIdCipher
    (n := 0) (q := 16) (by decide) (by norm_num [fourBitIdCipher]) fun _ => ?_
  norm_num

example :
    ¬ Game.IndistinguishableWithin
        (fun adversary n =>
          ProbComp.eval (prfRealGame fourBitIdCipher.blockLen
            (fun k x => fourBitIdCipher.encrypt k.length k x) adversary n))
        (fun adversary n => ProbComp.eval
          (prfIdealGame fourBitIdCipher.blockLen fourBitIdCipher.blockLen adversary n))
        (Game.WithinTimeAndQueries encBool)
        fun _ _ => 1 / 3 := by
  refine not_indistinguishableWithin_prfRealGame_of_birthday fourBitIdCipher rfl
    (ComputableInPolyTime.const 16) 0 fun _ => ?_
  norm_num [fourBitIdCipher]

/-! ### 2. Concrete two-way CDH <-> DH key exchange, finite control, and refutations -/

/-- Concrete finite-control CDH adversary returning `0` in `F.Carrier d`. -/
private noncomputable def guessZeroCDH (F : PrimeOrderGroupFamily) : F.CDHAdversary :=
  fun _ _ _ _ => pure 0

private theorem isPPT_guessZeroCDH (F : PrimeOrderGroupFamily) : (guessZeroCDH F).IsPPT := by
  have hd : ComputableInPolyTime (fun x : F.CDHInput => x.groupParameters)
      F.encCDHInput F.encDesc := by
    have hid : ComputableInPolyTime id F.encCDHInput F.encCDHInput := ComputableInPolyTime.id'
    exact F.encCDHInput_groupParameters_polyTime hid
  have hzero : ComputableInPolyTime (fun x : F.CDHInput => F.encode x.groupParameters 0)
      F.encCDHInput encBits := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  exact hzero.isPPTOn.congr fun x => by simp [guessZeroCDH, ProbComp.eval_pure]

/-- Positive finite-control witness (zero uninstantiated machine premises): `guessZeroCDH` and
its converted key guesser `F.cdhToDHKeyGuesser (guessZeroCDH F)` genuinely satisfy
`WithinCDHPolyTime` and `WithinDHKeyGuessPolyTime` at a single constant `PTMPolyBudget`. -/
example (F : PrimeOrderGroupFamily) :
    ∃ r : PTMPolyBudget,
      (∀ n, F.WithinCDHPolyTime n r (guessZeroCDH F)) ∧
      (∀ n, F.WithinDHKeyGuessPolyTime n r (F.cdhToDHKeyGuesser (guessZeroCDH F))) := by
  obtain ⟨r, hr⟩ := (isPPT_guessZeroCDH F).exists_withinCDHPolyTime
  exact ⟨r, hr, fun n => withinDHKeyGuessPolyTime_cdhToDHKeyGuesser (hr n)⟩

/-- Finite-control rejection witness (`#11120`, zero uninstantiated assumptions): `states = 0`
rejects every `CDHAdversary` and `KeyGuesser`, even on constant-returning `guessZeroCDH`. -/
example (F : PrimeOrderGroupFamily) (n t L k : ℕ) :
    ¬ F.WithinCDHTime n ⟨t, L, k, 0⟩ (guessZeroCDH F) ∧
      ¬ F.WithinDHKeyGuessTime n ⟨t, L, k, 0⟩ (F.cdhToDHKeyGuesser (guessZeroCDH F)) :=
  ⟨WithinCDHTime.not_within_zero_states, WithinDHKeyGuessTime.not_within_zero_states⟩

private def prime7 : PrimeDesc := ⟨7, by decide⟩

/-- Fully instantiated non-vacuous CDH concrete refutation on `primeFields` at `p = 7` (all
hardness and resource premises concretely discharged): `guessZeroCDH primeFields` is realized at a
uniform `PTMPolyBudget` and succeeds with probability `≥ 1 / 7` (`a = 0`), refuting any
`WithinCDHPolyTime` claim with error `≤ 1 / 8`. -/
example :
    ¬ Game.SuccWithin (primeFields.cdhGame fun _ => PMF.pure prime7)
        primeFields.WithinCDHPolyTime fun _ _ => 1 / 8 := by
  intro h
  obtain ⟨r, hr⟩ := (isPPT_guessZeroCDH primeFields).exists_withinCDHPolyTime
  have hadv := h 0 r (guessZeroCDH primeFields) (hr 0)
  have hge : (1 / 7 : ℝ≥0) ≤
      Game.succProbability ((primeFields.cdhGame fun _ => PMF.pure prime7)
        (guessZeroCDH primeFields) 0) := by
    rw [Game.succProbability]
    have h7 : (1 / 7 : ℝ≥0) ≤ ((7 : ENNReal)⁻¹).toNNReal := by
      simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, one_div, le_refl]
    refine h7.trans (ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) ?_)
    rw [PrimeOrderGroupFamily.cdhGame, Game.withSetup_pure, Cslib.Crypto.cdhExperiment]
    simp only [guessZeroCDH, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.pure_bind]
    rw [PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : ZMod (primeFields.order prime7)))
    simp_rw [zero_mul, zero_smul]
    have : NeZero (prime7 : ℕ) := ⟨by decide⟩
    rw [PMF.bind_const, decide_true, PMF.pure_apply_self, mul_one,
      PMF.uniformOfFintype_apply, ZMod.card]
    simp only [prime7, Nat.cast_ofNat, le_refl]
  have hlt : (1 / 8 : ℝ≥0) < (1 / 7 : ℝ≥0) := by norm_num
  exact hlt.not_ge (hge.trans hadv)

/-- Parametric concrete `(t, L, k, s)` transfer check (`cdhGame` -> `dhKeyExchangeProb`).
Instantiated: finite-control `PTMLenBudget`, `maxInputLen = 256 + n`, and `2 / 2 ^ n` overhead.
Assumed as theorem parameters: `(F, setup, hcdh)` and target `(adversary, hw)`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMLenBudget → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) (F.WithinCDHTime) ε)
    (n t k s : ℕ) (adversary : KeyExchange.KeyGuesser F.DHTranscript F.DHKey)
    (hw : F.WithinDHKeyGuessTime n ⟨t, 256 + n, k, s⟩ adversary) :
    Game.succProbability ((F.dhKeyExchangeProb setup).anonKEGame adversary n) ≤
      ε n ⟨t, 256 + n, k, s⟩ + 2 / 2 ^ n :=
  F.dhKeyExchangeProb_succWithin_of_cdh setup hcdh n ⟨t, 256 + n, k, s⟩ adversary hw

/-- Parametric converse concrete `(t, L, k, s)` transfer check (`dhKeyExchangeProb` -> `cdhGame`).
Assumed as theorem parameters: `(F, setup, hke)` and target `(adversary, hw)`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMLenBudget → ℝ≥0}
    (hke : Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessTime) ε)
    (n t k s : ℕ) (adversary : F.CDHAdversary)
    (hw : F.WithinCDHTime n ⟨t, 256 + n, k, s⟩ adversary) :
    Game.succProbability (F.cdhGame setup adversary n) ≤
      ε n ⟨t, 256 + n, k, s⟩ + 2 / 2 ^ n :=
  F.cdh_succWithin_of_dhKeyExchangeProb setup hke n ⟨t, 256 + n, k, s⟩ adversary hw

/-- Parametric asymptotic DHKE recovery from finite-control `WithinCDHPolyTime` `SuccWithin`.
Assumed as theorem parameters: `(F, setup, hcdh, hneg)` (now including uniform `(tapes, states)`
quantification). -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMPolyBudget → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) (F.WithinCDHPolyTime) ε)
    (hneg : ∀ coeff degree tapes states : ℕ,
      Negligible fun n => ε n ⟨coeff, degree, tapes, states⟩) :
    (F.dhKeyExchangeProb setup).AnonKESecure F.encDHTranscript F.encDHKey :=
  anonKESecure_dhKeyExchangeProb_of_cdh_succWithin_poly hcdh hneg

/-- Parametric asymptotic CDH recovery from finite-control `WithinDHKeyGuessPolyTime` `SuccWithin`.
Assumed as theorem parameters: `(F, setup, hke, hneg)`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMPolyBudget → ℝ≥0}
    (hke : Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessPolyTime) ε)
    (hneg : ∀ coeff degree tapes states : ℕ,
      Negligible fun n => ε n ⟨coeff, degree, tapes, states⟩) :
    F.CDH setup :=
  cdh_of_dhKeyExchangeProb_succWithin_poly hke hneg

/-- Parametric asymptotic CDH recovery from finite-control `WithinCDHTime` with length schedule
`64 * (n + 1)` and constant `(tapes, states)`. Assumed as theorem parameters: `(F, setup, hcdh,
hneg)`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMLenBudget → ℝ≥0}
    (hcdh : Game.SuccWithin (F.cdhGame setup) (F.WithinCDHTime) ε)
    (hneg : ∀ (T : ℕ → ℕ) (tapes states : ℕ), PolynomiallyBounded T →
      Negligible fun n => ε n ⟨T n, 64 * (n + 1), tapes, states⟩) :
    F.CDH setup :=
  cdh_of_succWithin_len
    ((PolynomiallyBounded.const 64).mul (PolynomiallyBounded.id.add (.const 1))) hcdh hneg

/-- Parametric asymptotic DHKE recovery from finite-control `WithinDHKeyGuessTime` with length
schedule `64 * (n + 1)` and constant `(tapes, states)`. Assumed as theorem parameters: `(F, setup,
hke, hneg)`. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) {ε : ℕ → PTMLenBudget → ℝ≥0}
    (hke : Game.SuccWithin (F.dhKeyExchangeProb setup).anonKEGame (F.WithinDHKeyGuessTime) ε)
    (hneg : ∀ (T : ℕ → ℕ) (tapes states : ℕ), PolynomiallyBounded T →
      Negligible fun n => ε n ⟨T n, 64 * (n + 1), tapes, states⟩) :
    (F.dhKeyExchangeProb setup).AnonKESecure F.encDHTranscript F.encDHKey :=
  anonKESecure_dhKeyExchangeProb_of_succWithin_len
    ((PolynomiallyBounded.const 64).mul (PolynomiallyBounded.id.add (.const 1))) hke hneg

/-- Non-vacuity refutation on a trivial `Unit`-key protocol (all premises instantiated): guessing
`()` always wins (`1 > 1 / 2`). -/
private noncomputable def trivialUnitKE : KeyExchange Unit (fun _ => Unit) where
  execute _ := pure ⟨(), (), ()⟩

example :
    ¬ Game.SuccWithin trivialUnitKE.anonKEGame (fun _ (_ : Unit) _ => True) fun _ _ => 1 / 2 := by
  intro h
  have h1 := h 0 () (fun _ _ => pure ()) trivial
  have hsucc : trivialUnitKE.anonKEGame (fun _ _ => pure ()) 0 = PMF.pure true := by
    simp [KeyExchange.anonKEGame, Game.withSetup, trivialUnitKE]
  simp only [hsucc, Game.succProbability, PMF.pure_apply, ite_true, ENNReal.toNNReal_one] at h1
  rw [← NNReal.coe_le_coe] at h1
  norm_num at h1

/-! ### 3. Concrete Bellare–Micali & Chou–Orlandi OT receiver privacy and refutations -/
-- All concrete group instances (`ZMod 7`, generators, sender parameters) and refutation
-- distinguishers are instantiated concretely with zero unproved assumptions (`Within` is
-- universally polymorphic on the 0-error information-theoretic bounds).

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ZMod 7 × ZMod 7 → ProbComp Bool) → Prop} :
    Game.IndistinguishableWithin
      (bmReceiverGame (q := 7) (3 : ZMod 7) ((5 : ZMod 7) • (3 : ZMod 7)) false)
      (bmReceiverGame (q := 7) (3 : ZMod 7) ((5 : ZMod 7) • (3 : ZMod 7)) true)
      Within fun _ _ => 0 :=
  bmReceiver_indistinguishableWithin ⟨5, rfl⟩

example :
    ¬ Game.IndistinguishableWithin
        (bmReceiverGame (q := 7) ((1 : ZMod 7), (0 : ZMod 7)) ((0 : ZMod 7), (1 : ZMod 7)) false)
        (bmReceiverGame (q := 7) ((1 : ZMod 7), (0 : ZMod 7)) ((0 : ZMod 7), (1 : ZMod 7)) true)
        (fun _ _ _ => True) fun _ (_ : Unit) => 3 / 4 := by
  refine bmReceiver_not_indistinguishableWithin_of_not_smul ?_ (n := 0) (r := ()) (by norm_num)
  rintro ⟨c, hc⟩
  have := congrArg Prod.snd hc
  simp at this

example :
    ¬ Game.IndistinguishableWithin
        (bmReceiverGame (q := 7) ((0 : ZMod 7), (0 : ZMod 7)) ((0 : ZMod 7), (1 : ZMod 7)) false)
        (bmReceiverGame (q := 7) ((0 : ZMod 7), (0 : ZMod 7)) ((0 : ZMod 7), (1 : ZMod 7)) true)
        (fun _ _ _ => True) fun _ (_ : Unit) => 3 / 4 :=
  bmReceiver_not_indistinguishableWithin_zeroGen (by decide) (n := 0) (r := ()) (by norm_num)

example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ZMod 7 → ProbComp Bool) → Prop} :
    Game.IndistinguishableWithin
      (coReceiverGame (q := 7) (3 : ZMod 7) ((2 : ZMod 7) • (3 : ZMod 7)) 0)
      (coReceiverGame (q := 7) (3 : ZMod 7) ((2 : ZMod 7) • (3 : ZMod 7)) 1)
      Within fun _ _ => 0 :=
  coReceiver_indistinguishableWithin ⟨2, rfl⟩ 0 1

example :
    ¬ Game.IndistinguishableWithin
        (coReceiverGame (q := 7) ((1 : ZMod 7), (0 : ZMod 7)) ((0 : ZMod 7), (1 : ZMod 7)) 0)
        (coReceiverGame (q := 7) ((1 : ZMod 7), (0 : ZMod 7)) ((0 : ZMod 7), (1 : ZMod 7)) 1)
        (fun _ _ _ => True) fun _ (_ : Unit) => 3 / 4 := by
  refine coReceiver_not_indistinguishableWithin_of_not_smul (q := 7) (by decide) ?_
    (n := 0) (r := ()) (by norm_num)
  rintro ⟨t, ht⟩
  have := congrArg Prod.snd ht
  simp at this

example :
    ¬ Game.IndistinguishableWithin
        (coReceiverGame (q := 7) ((0 : ZMod 7), (0 : ZMod 7)) ((0 : ZMod 7), (1 : ZMod 7)) 0)
        (coReceiverGame (q := 7) ((0 : ZMod 7), (0 : ZMod 7)) ((0 : ZMod 7), (1 : ZMod 7)) 1)
        (fun _ _ _ => True) fun _ (_ : Unit) => 3 / 4 :=
  coReceiver_not_indistinguishableWithin_zeroGen (by decide) (n := 0) (r := ()) (by norm_num)

/-! ### 4. Concrete Burmester–Desmedt marginal uniformity and refutations -/
-- All concrete shares, group sizes (`ZMod 7`, `ZMod 5`, `ZMod 4`), and canceling/zero-generator
-- distinguishers are instantiated concretely with zero unproved assumptions.

private def bdShares5 : ZMod 5 → ZMod 7 := ![1, 3, 2, 5, 4]

private def bdShares4Cancel : ZMod 4 → ZMod 7 := ![4, 2, 6, 5]

example {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ZMod 7 → ProbComp Bool) → Prop} :
    Game.IndistinguishableWithin
      (bdKeyRealGame (q := 7) (n := 5) (2 : ZMod 7) bdShares5 2)
      (bdKeyIdealGame (G := ZMod 7))
      Within fun _ _ => 0 :=
  bdKeyUpdate_indistinguishableWithin (ZMod.card 7) (by decide) (by decide)
    bdShares5 2 (by decide)

example :
    ¬ Game.IndistinguishableWithin
        (bdKeyRealGame (q := 7) (n := 4) (2 : ZMod 7) bdShares4Cancel 2)
        (bdKeyIdealGame (G := ZMod 7))
        (fun _ _ _ => True) fun _ (_ : Unit) => 4 / 5 := by
  refine bdKeyUpdate_not_indistinguishableWithin_of_slope_zero (by decide) (2 : ZMod 7)
    bdShares4Cancel 2 (by decide) (sec := 0) (res := ()) ?_
  rw [ZMod.card, ← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

example :
    ¬ Game.IndistinguishableWithin
        (bdKeyRealGame (q := 7) (n := 5) (0 : ZMod 7) bdShares5 2)
        (bdKeyIdealGame (G := ZMod 7))
        (fun _ _ _ => True) fun _ (_ : Unit) => 4 / 5 := by
  refine bdKeyUpdate_not_indistinguishableWithin_zeroGen bdShares5 2 (sec := 0) (res := ()) ?_
  rw [ZMod.card, ← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

end CslibFrontierTests.Crypto.ConcretePrpDhkeOt
