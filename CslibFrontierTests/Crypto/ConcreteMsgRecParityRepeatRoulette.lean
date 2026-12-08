/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.Encryption.MessageRecovery.Concrete
import CslibFrontier.Crypto.Computational.Encryption.ParityPrediction.Concrete
import CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts.Concrete
import CslibFrontier.Crypto.Computational.Encryption.Roulette.Concrete
import CslibFrontierTests.Crypto.RepeatingCiphertexts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Fin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Checked Tests for MessageRecovery, ParityPrediction, RepeatingCiphertexts, and Roulette

Standalone private test module exercising:
* `CslibFrontier.Crypto.Computational.Encryption.MessageRecovery.Concrete` (bound `1 / 16 < 1` on
  `otpKeyWordEncrypt` plus `keyTagLeakEncrypt` attack, input-reading `IsPPTOn`, and concrete
  refutation via `Game.IndistinguishableWithin.not_of_lt`),
* `CslibFrontier.Crypto.Computational.Encryption.ParityPrediction.Concrete` (bound `1 / 2 < 1` on
  `otpKeyWordEncrypt` plus `prependParityEncrypt` attack, input-reading `IsPPTOn`, and concrete
  refutation via `Game.IndistinguishableWithin.not_of_lt`),
* `CslibFrontier.Crypto.Computational.Encryption.RepeatingCiphertexts.Concrete` (concrete
  `Game.WithinQueries` reduction bound `repeatCiphertextGame_withinQueries_of_cpa` applied to
  `expandingOtpCipher` giving `1 / 4 < 1` at `n ≥ 1`, plus `taggedOtpCipher` 2-query
  `Game.WithinQueries` refutations for both `repeatCiphertextGame` and `cpaGame`),
* `CslibFrontier.Crypto.Computational.Encryption.Roulette.Concrete` (bound
  `74 / 256 + 18 / 37 < 1` on `constIdealEncrypt` plus `spinUnaryEncrypt` attack, input-reading
  `IsPPT`, and concrete refutation via `Game.IndistinguishableWithin.not_of_lt`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteMsgRecParityRepeatRoulette

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.SymmetricCipher
open CslibFrontierTests.Crypto.RepeatingCiphertexts Turing.MultiTapeTM
open scoped NNReal

section MessageRecoveryConcreteTests

/-- Concrete message-recovery winning probability bound `1 / 16 < 1` for `otpKeyWordEncrypt` at
`n = 4` (`msgLen = 4`) against any well-typed adversary outputting 4-bit guesses. -/
private theorem otp_messageRecovery_bound (A : ℕ → List Bool → ProbComp (List Bool))
    (hA_len : ∀ n ct mHat, mHat ∈ (ProbComp.eval (A n ct)).support → mHat.length = 4) :
    Game.succProbability (ProbComp.eval (messageRecoveryWordExperiment
        (fun _ => 4) (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) A 4)) ≤ 1 / 16 ∧
      (1 / 16 : ℝ≥0) < 1 := by
  let valid : ℕ → List Bool → List Bool → List Bool → Bool :=
    fun _ _ m₀ m₁ => m₀.length == 4 && m₁.length == 4
  have hzero : messageRecoveryWordAdvantage
      (fun _ => 4) (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) A 4 = 0 := by
    rw [messageRecoveryWordAdvantage_eq_demKeyGameOn
      (fun _ => 4) (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) A hA_len 4]
    rw [← eval_demKeyGame_restrict valid (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) _ false 4,
      ← eval_demKeyGame_restrict valid (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) _ true 4]
    exact advantage_demKeyGame_otpKeyWordEncrypt_eq_zero (fun _ => 4) 4 _
  have hbound := succProbability_messageRecoveryWordExperiment_le
    (fun _ => 4) (fun _ => 4) (otpKeyWordEncrypt (fun _ => 4)) A 4
  rw [hzero, zero_add] at hbound
  norm_num at hbound ⊢
  exact hbound

private noncomputable def keyTagLeakEncrypt (_n : ℕ) (k m : List Bool) : ProbComp (List Bool) :=
  pure (k ++ m)

private def prefixDecoder (n : ℕ) (ct : List Bool) : List Bool :=
  if (ct.drop n).length == 4 then ct.drop n else List.replicate 4 false

private theorem isPPTOn_prefixRecoveryAdversary :
    IsPPTOn (encProd encUnary encBits) encBits
      (fun p => detRecoveryAdversary prefixDecoder p.1 p.2) := by
  have hdrop : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.drop p.1)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsDropWithInput
      (ComputableInPolyTime.snd encUnary encBits)
      (ComputableInPolyTime.fst encUnary encBits)
  have hcond : ComputableInPolyTime (fun p : ℕ × List Bool => (p.2.drop p.1).length == 4)
      (encProd encUnary encBits) encBool :=
    ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.length_bits_comp hdrop) (ComputableInPolyTime.const 4)
  exact (ComputableInPolyTime.ite' hcond hdrop
    (ComputableInPolyTime.const (List.replicate 4 false))).isPPTOn

private theorem keyTagLeak_attack_and_refutation :
    Game.succProbability (ProbComp.eval (messageRecoveryWordExperiment
        (fun _ => 4) (fun _ => 4) keyTagLeakEncrypt
        (detRecoveryAdversary prefixDecoder) 4)) = 1 ∧
      messageRecoveryWordAdvantage (fun _ => 4) (fun _ => 4) keyTagLeakEncrypt
        (detRecoveryAdversary prefixDecoder) 4 = 15 / 16 ∧
      AdversaryOf.IsPPT encBits
        (messageRecoveryWordToDEMAdversary (fun _ => 4) (detRecoveryAdversary prefixDecoder)) ∧
      ¬ Game.IndistinguishableWithin
        (fun B m => ProbComp.eval (demKeyGameOn
          (fun _ _ m₀ m₁ => m₀.length == 4 && m₁.length == 4)
          (fun _ => 4) keyTagLeakEncrypt B false m))
        (fun B m => ProbComp.eval (demKeyGameOn
          (fun _ _ m₀ m₁ => m₀.length == 4 && m₁.length == 4)
          (fun _ => 4) keyTagLeakEncrypt B true m))
        (fun m (_ : Unit) B => m = 4 ∧
          B = messageRecoveryWordToDEMAdversary (fun _ => 4) (detRecoveryAdversary prefixDecoder))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList 4)).support,
      ∀ m, m.length = 4 → ∀ ct ∈ (ProbComp.eval (keyTagLeakEncrypt 4 k m)).support,
        prefixDecoder 4 ct = m := by
    intro k hk m hm ct hct
    rw [BitString.eval_sampleList] at hk
    have hkLen : k.length = 4 := BitString.length_of_mem_support_uniformList hk
    simp only [keyTagLeakEncrypt, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hct
    subst hct
    simp [prefixDecoder, hkLen, hm]
  have hlen : ∀ m ct, (prefixDecoder m ct).length = 4 := by
    intro m ct
    dsimp only [prefixDecoder]
    split_ifs with h
    · exact beq_iff_eq.mp h
    · simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succProbability_messageRecoveryWordExperiment_detRecoveryAdversary
      (fun _ => 4) (fun _ => 4) keyTagLeakEncrypt prefixDecoder hrec
  · rw [messageRecoveryWordAdvantage_detRecoveryAdversary
      (fun _ => 4) (fun _ => 4) keyTagLeakEncrypt prefixDecoder hrec]
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  · exact isPPT_messageRecoveryWordToDEMAdversary
      (ComputableInPolyTime.const 4) isPPTOn_prefixRecoveryAdversary
  · have hadv := advantage_demKeyGameOn_detRecoveryAdversary (fun _ => 4) (fun _ => 4)
      keyTagLeakEncrypt prefixDecoder hlen hrec
    refine Game.IndistinguishableWithin.not_of_lt 4 () _ ⟨rfl, rfl⟩ ?_
    rw [hadv]
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num

end MessageRecoveryConcreteTests

section ParityPredictionConcreteTests

/-- Concrete parity-prediction winning probability bound `1 / 2 < 1` for `otpKeyWordEncrypt` at
`n = 1` (`msgLen = 3`) against any predictor. -/
private theorem otp_parity_bound (A : ℕ → List Bool → ProbComp Bool) :
    Game.succProbability (ProbComp.eval (parityWordExperiment
        (fun _ => 3) (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) A 1)) ≤ 1 / 2 ∧
      (1 / 2 : ℝ≥0) < 1 := by
  let valid : ℕ → List Bool → List Bool → List Bool → Bool :=
    fun _ _ m₀ m₁ => m₀.length == 3 && m₁.length == 3
  have hzero : parityWordAdvantage
      (fun _ => 3) (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) A 1 = 0 := by
    have heq := parityWordAdvantage_eq_half_mul_demKeyGameOn
      (fun _ => 3) (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) A (n := 1) (by decide)
    rw [← eval_demKeyGame_restrict valid (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) _ false 1,
      ← eval_demKeyGame_restrict valid (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) _ true 1,
      advantage_demKeyGame_otpKeyWordEncrypt_eq_zero] at heq
    apply NNReal.coe_injective
    simpa using heq
  have hbound := succProbability_parityWordExperiment_le
    (fun _ => 3) (fun _ => 3) (otpKeyWordEncrypt (fun _ => 3)) A 1
  rw [hzero, zero_add] at hbound
  exact ⟨hbound, by norm_num⟩

private noncomputable def prependParityEncrypt (_n : ℕ) (k m : List Bool) :
    ProbComp (List Bool) :=
  pure (BitString.wordParity m :: (k ++ m))

private def headParityPred (_n : ℕ) (ct : List Bool) : Bool :=
  ct.headD false

private theorem isPPTOn_headParityAdversary :
    IsPPTOn (encProd encUnary encBits) encBool
      (fun p => parityPredictor headParityPred p.1 p.2) :=
  ((ComputableInPolyTime.headD false).comp (ComputableInPolyTime.snd encUnary encBits)).isPPTOn

private theorem prependParity_attack_and_refutation :
    Game.succProbability (ProbComp.eval (parityWordExperiment
        (fun _ => 3) (fun _ => 3) prependParityEncrypt
        (parityPredictor headParityPred) 1)) = 1 ∧
      parityWordAdvantage (fun _ => 3) (fun _ => 3) prependParityEncrypt
        (parityPredictor headParityPred) 1 = 1 / 2 ∧
      AdversaryOf.IsPPT encBits
        (parityWordToDEMAdversary (fun _ => 3) (parityPredictor headParityPred)) ∧
      ¬ Game.IndistinguishableWithin
        (fun B m => ProbComp.eval (demKeyGameOn
          (fun _ _ m₀ m₁ => m₀.length == 3 && m₁.length == 3)
          (fun _ => 3) prependParityEncrypt B false m))
        (fun B m => ProbComp.eval (demKeyGameOn
          (fun _ _ m₀ m₁ => m₀.length == 3 && m₁.length == 3)
          (fun _ => 3) prependParityEncrypt B true m))
        (fun m (_ : Unit) B => m = 1 ∧
          B = parityWordToDEMAdversary (fun _ => 3) (parityPredictor headParityPred))
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hpar : ∀ k ∈ (ProbComp.eval (BitString.sampleList 3)).support,
      ∀ m, m.length = 3 → ∀ ct ∈ (ProbComp.eval (prependParityEncrypt 1 k m)).support,
        headParityPred 1 ct = BitString.wordParity m := by
    intro k _ m _ ct hct
    simp only [prependParityEncrypt, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hct
    subst hct
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succProbability_parityWordExperiment_parityPredictor
      (fun _ => 3) (fun _ => 3) prependParityEncrypt headParityPred hpar
  · exact parityWordAdvantage_parityPredictor
      (fun _ => 3) (fun _ => 3) prependParityEncrypt headParityPred hpar
  · exact isPPT_parityWordToDEMAdversary (ComputableInPolyTime.const 3) isPPTOn_headParityAdversary
  · have hadv := advantage_demKeyGameOn_parityPredictor
      (fun _ => 3) (fun _ => 3) prependParityEncrypt headParityPred (n := 1) (by decide) hpar
    exact Game.IndistinguishableWithin.not_of_lt 1 () _ ⟨rfl, rfl⟩ (by rw [hadv]; norm_num)

end ParityPredictionConcreteTests

section RepeatingCiphertextsConcreteTests

/-- Query-bounded reduction `repeatCiphertextGame_withinQueries_of_cpa` applied to
`expandingOtpCipher` (reusing `expandingOtpCipher_ciphertextLength` from
`CslibFrontierTests.Crypto.RepeatingCiphertexts`): CPA error `1 / 8` under `Game.WithinQueries`
yields `repeatCiphertextGame` error `1 / 4 < 1` at `n ≥ 1` (and `1` at `n = 0`). -/
private theorem expandingOtp_withinQueries_bound
    (hcpa : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (expandingOtpCipher.cpaGame B false n))
      (fun B n => ProbComp.eval (expandingOtpCipher.cpaGame B true n))
      Game.WithinQueries (fun _ _ => (1 / 8 : ℝ≥0))) :
    Game.SuccWithin (expandingOtpCipher.repeatCiphertextGame (α := Unit)) Game.WithinQueries
        (fun n _q => if 1 ≤ n then 2 * (1 / 8 : ℝ≥0) else 1) ∧
      (2 * (1 / 8 : ℝ≥0) : ℝ≥0) < 1 :=
  ⟨repeatCiphertextGame_withinQueries_of_cpa expandingOtpCipher (fun n => n + 1) hcpa
    (fun n _ k hk m hm ct hct =>
      (expandingOtpCipher_ciphertextLength n k hk m hm ct hct).le),
    by norm_num⟩

private noncomputable def taggedOtpCipher : SymmetricCipher where
  keyGen := BitString.sampleList
  encrypt _ k msg := pure (true :: List.zipWith xor msg k)
  decrypt _ k ct := some (List.zipWith xor ct.tail k)
  keyGen_ppt := by ppt
  encrypt_ppt := by ppt
  decrypt_polyTime := by polytime
  decrypt_encrypt := by
    intro n k hk msg hmsg ct hct
    rw [BitString.eval_sampleList] at hk
    have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    subst hct
    congr 1
    exact List.ext_getElem (by simp [hmsg, hkLen]) fun i _ _ => by simp

private theorem taggedOtpCipher_ciphertextLength (n : ℕ) :
    taggedOtpCipher.CiphertextLength n (n + 1) := by
  intro k hk msg hmsg ct hct
  dsimp only [taggedOtpCipher] at hk hct
  rw [BitString.eval_sampleList] at hk
  have hkLen : k.length = n := BitString.length_of_mem_support_uniformList hk
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  simp [hmsg, hkLen]

/-- Concrete 2-query `Game.WithinQueries` refutations for both `repeatCiphertextGame` and
`cpaGame` on `taggedOtpCipher`. -/
private theorem taggedOtp_repeat_and_cpa_withinQueries_refutations :
    Game.succProbability (taggedOtpCipher.repeatCiphertextGame twoZeroRepeatAdversary 1) = 1 ∧
      IsOraclePPT (encFinEnum Unit) twoZeroRepeatAdversary ∧
      Game.WithinQueries 1 2 twoZeroRepeatAdversary ∧
      Game.WithinQueries 1 2
        (repeatToCPAAdversary (fun n => n + 1) twoZeroRepeatAdversary) ∧
      ¬ Game.SuccWithin (taggedOtpCipher.repeatCiphertextGame (α := Unit)) Game.WithinQueries
        (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.IndistinguishableWithin
        (fun B n => ProbComp.eval (taggedOtpCipher.cpaGame B false n))
        (fun B n => ProbComp.eval (taggedOtpCipher.cpaGame B true n))
        Game.WithinQueries (fun _ _ => (1 / 4 : ℝ≥0)) := by
  have hdet : ∀ k ∈ (ProbComp.eval (taggedOtpCipher.keyGen 1)).support,
      ∃ c, ProbComp.eval (taggedOtpCipher.encrypt 1 k (List.replicate 1 false)) = PMF.pure c :=
    fun k _ => ⟨_, ProbComp.eval_pure _⟩
  have hqRep : Game.WithinQueries 1 2 twoZeroRepeatAdversary :=
    isQueryBounded_twoZeroRepeatAdversary 1 []
  have hqCPA : Game.WithinQueries 1 2
      (repeatToCPAAdversary (fun n => n + 1) twoZeroRepeatAdversary) :=
    isQueryBounded_repeatToCPAAdversary (fun n => n + 1) hqRep
  have hcpaLB := le_advantage_cpaGame_repeatToCPAAdversary_twoZeroRepeat
    taggedOtpCipher (fun n => n + 1) (n := 1) le_rfl
    (fun k hk m hm ct hct =>
      (taggedOtpCipher_ciphertextLength 1 k hk m hm ct hct).le)
    hdet
  refine ⟨?_, isOraclePPT_twoZeroRepeatAdversary, hqRep, hqCPA, ?_, ?_⟩
  · exact succProbability_repeatCiphertextGame_twoZeroRepeatAdversary
      taggedOtpCipher 1 hdet
  · exact Game.SuccWithin.not_of_lt 1 2 twoZeroRepeatAdversary hqRep (by
      rw [succProbability_repeatCiphertextGame_twoZeroRepeatAdversary taggedOtpCipher 1 hdet]
      norm_num)
  · exact Game.IndistinguishableWithin.not_of_lt 1 2
      (repeatToCPAAdversary (fun n => n + 1) twoZeroRepeatAdversary) hqCPA
      (lt_of_lt_of_le (by norm_num) hcpaLB)

end RepeatingCiphertextsConcreteTests

section RouletteConcreteTests

private noncomputable def constIdealEncrypt (_n : ℕ) (_k : List Bool) (_r : Fin 37) :
    ProbComp (List Bool) :=
  BitString.sampleList 1

/-- Concrete roulette winning probability bound `74 / 256 + 18 / 37 < 1` at `width = 8`, `n = 1`
for spin-independent `constIdealEncrypt` against any adversary `A`. -/
private theorem constIdeal_rouletteDEM_bound (A : ℕ → List Bool → ProbComp RouletteBet) :
    Game.succProbability (ProbComp.eval (rouletteDEMExperiment id constIdealEncrypt A 1)) ≤
        (74 : ℝ≥0) / 2 ^ 8 + (18 / 37 : ℝ≥0) ∧
      ((74 : ℝ≥0) / 2 ^ 8 + (18 / 37 : ℝ≥0)) < 1 := by
  have heval : ProbComp.eval (demKeyGame id constIdealEncrypt
      (rouletteToDEMAdversary (fun _ => 8) A) false 1) =
      ProbComp.eval (demKeyGame id constIdealEncrypt
        (rouletteToDEMAdversary (fun _ => 8) A) true 1) := by
    simp only [demKeyGame, demKeyGameOn, constIdealEncrypt, ProbComp.eval_bind]
  have hadv0 : Experiment.advantage
      (demKeyGame id constIdealEncrypt (rouletteToDEMAdversary (fun _ => 8) A) false 1)
      (demKeyGame id constIdealEncrypt (rouletteToDEMAdversary (fun _ => 8) A) true 1) = 0 := by
    rw [Experiment.advantage, heval, Game.advantage_self]
  have hroul := rouletteDEMAdvantage_le_demKeyGame_add (fun _ => 8) id constIdealEncrypt A 1
  rw [hadv0, zero_add] at hroul
  have hsucc := succProbability_rouletteDEMExperiment_le id constIdealEncrypt A 1
  exact ⟨hsucc.trans (add_le_add hroul le_rfl), by norm_num⟩

private noncomputable def spinUnaryEncrypt (_n : ℕ) (_k : List Bool) (r : Fin 37) :
    ProbComp (List Bool) :=
  pure (List.replicate r.val true)

private def spinUnaryDecoder (_n : ℕ) (ct : List Bool) : Fin 37 :=
  ⟨ct.length % 37, Nat.mod_lt _ (by decide)⟩

private theorem isPPT_spinUnaryAdversary :
    Probability.IsPPT (encFinite RouletteBet) (spinBetAdversary spinUnaryDecoder) := by
  refine isPPT_spinBetAdversary (encIndex := encFinite (Fin 37)) ?_
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length)
      (encProd encUnary encBits) encUnary :=
    ComputableInPolyTime.length_bits_comp (ComputableInPolyTime.snd encUnary encBits)
  exact (ComputableInPolyTime.unary_finMod (by decide : 0 < 37) (encFinite (Fin 37))).comp hlen

private theorem spinUnary_attack_and_refutation :
    Game.succProbability (ProbComp.eval (rouletteDEMExperiment
        id spinUnaryEncrypt (spinBetAdversary spinUnaryDecoder) 1)) = 36 / 37 ∧
      rouletteDEMAdvantage id spinUnaryEncrypt (spinBetAdversary spinUnaryDecoder) 1 = 18 / 37 ∧
      AdversaryOf.IsPPT (encFinite (Fin 37))
        (rouletteToDEMAdversary (fun _ => 8) (spinBetAdversary spinUnaryDecoder)) ∧
      ¬ Game.IndistinguishableWithin
        (fun B m => ProbComp.eval (demKeyGame id spinUnaryEncrypt B false m))
        (fun B m => ProbComp.eval (demKeyGame id spinUnaryEncrypt B true m))
        (fun m (_ : Unit) B => m = 1 ∧
          B = rouletteToDEMAdversary (fun _ => 8) (spinBetAdversary spinUnaryDecoder))
        (fun _ _ => (1 / 6 : ℝ≥0)) := by
  have hspin : ∀ k ∈ (ProbComp.eval (BitString.sampleList 1)).support,
      ∀ r : Fin 37, ∀ ct ∈ (ProbComp.eval (spinUnaryEncrypt 1 k r)).support,
        spinUnaryDecoder 1 ct = r := by
    intro k _ r ct hct
    simp only [spinUnaryEncrypt, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hct
    subst hct
    ext
    simp [spinUnaryDecoder, Nat.mod_eq_of_lt r.isLt]
  have hdemLB := le_advantage_demKeyGame_add_spinBetAdversary
    (fun _ => 8) id spinUnaryEncrypt spinUnaryDecoder hspin
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact succProbability_rouletteDEMExperiment_spinBetAdversary
      id spinUnaryEncrypt spinUnaryDecoder hspin
  · exact rouletteDEMAdvantage_spinBetAdversary
      id spinUnaryEncrypt spinUnaryDecoder hspin
  · exact isPPT_rouletteToDEMAdversary (ComputableInPolyTime.const 8) isPPT_spinUnaryAdversary
  · refine Game.IndistinguishableWithin.not_of_lt 1 () _ ⟨rfl, rfl⟩ ?_
    apply NNReal.coe_lt_coe.mp
    have hcoe := NNReal.coe_le_coe.mpr hdemLB
    push_cast at hcoe ⊢
    linarith

end RouletteConcreteTests

end CslibFrontierTests.Crypto.ConcreteMsgRecParityRepeatRoulette
