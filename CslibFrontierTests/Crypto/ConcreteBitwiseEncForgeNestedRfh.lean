/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.Encryption.Bitwise.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.EncForge.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.Nested.Concrete
public import CslibFrontier.Crypto.Computational.Encryption.RandomFunctionHybrid.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Concrete tests for Bitwise, EncForge, Nested, and RandomFunctionHybrid

Exercises all four concrete encryption modules on finite parameters with zero `False` or
refutable premises:
* `CslibFrontier/Crypto/Computational/Encryption/Bitwise/Concrete.lean`: certified `bitEchoEncrypt`
  and `wordBitProbeAdversary` breaking `bitwiseEncrypt` with advantage `1`, plus zero-loss
  single-bit converse `singleBit_indistinguishableWithin_of_bitwiseEncrypt`;
* `CslibFrontier/Crypto/Computational/Encryption/EncForge/Concrete.lean`: `0`-query `1`-win
  break on `echoForgeCipher`, `keyTagXorCipher` `0`-query `≤ (2 ^ n)⁻¹` bound vs `1`-query `= 1`
  forgery at `n = 4`, and `encForge_succWithin_of_ci`;
* `CslibFrontier/Crypto/Computational/Encryption/Nested/Concrete.lean`: `nestedEchoCipher` break
  on `Bool` at `n = 2`, and `tagSwitchCipher` `0`-error one-time security vs `2`-layer advantage `1`
  break via certified `tagSwitchBreakAdversary`;
* `CslibFrontier/Crypto/Computational/Encryption/RandomFunctionHybrid/Concrete.lean`: exact
  `15 / 16` separation for `twoQueryRepeatDistinguisher 4` and refutation of `WithinRFQueries`
  bounds `< 15 / 16` at `q = 2`.
-/

public section

namespace Cslib.Crypto.Tests

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Bitwise concrete checks -/

/-- Constant empty key generator for testing single-bit and bitwise schemes. -/
noncomputable def emptyKeyGen : ℕ → ProbComp (List Bool × List Bool) :=
  fun _ => pure ([], [])

private theorem isPPT_probeTrue :
    (Encryption.wordBitProbeAdversary fun ct => ct == [true]).IsPPT :=
  Encryption.isPPT_wordBitProbeAdversary
    (ComputableInPolyTime.beq (encB := encBits) ComputableInPolyTime.id'
      (ComputableInPolyTime.const [true]))

theorem bitwise_echo_refutes :
    ¬ Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.gameOn (Encryption.validBoundedWords fun _ => 4) emptyKeyGen
          (Encryption.bitwiseEncrypt Encryption.bitEchoEncrypt) A false n))
      (fun A n => ProbComp.eval
        (Encryption.gameOn (Encryption.validBoundedWords fun _ => 4) emptyKeyGen
          (Encryption.bitwiseEncrypt Encryption.bitEchoEncrypt) A true n))
      (fun (_ : ℕ) (_ : Unit) A => A.IsPPT encBits)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Encryption.not_bitwiseEncrypt_indistinguishableWithin_bitEcho 0 ()
    (fun _ _ => by simp [Encryption.validBoundedWords])
    isPPT_probeTrue (by norm_num)

theorem bitwise_converse_echo_single :
    ¬ Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (Encryption.game emptyKeyGen Encryption.bitEchoEncrypt D false n))
      (fun D n => ProbComp.eval (Encryption.game emptyKeyGen Encryption.bitEchoEncrypt D true n))
      (fun (_ : ℕ) (_ : Unit) D => D.IsPPT encBool)
      (fun _ _ => (1 / (3 * (dyadicSize 4 : ℝ≥0)) : ℝ≥0)) := by
  intro hsingle
  have hmulti := Encryption.bitwiseEncrypt_indistinguishableWithin_of_single
    (valid := Encryption.validBoundedWords fun _ => 4)
    (keyGen := emptyKeyGen) (encrypt := Encryption.bitEchoEncrypt) (maxLen := fun _ => 4)
    (fun _ r => r)
    (fun n _ _ m₀ m₁ hv => by
      simpa only [Encryption.validBoundedWords, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] using hv)
    hsingle
    (fun _ _ _ hA => Encryption.isPPT_bitwiseToSingle
      (Encryption.computableInPolyTime_validBoundedWords (ComputableInPolyTime.const 4))
      Encryption.isPPTOn_bitEchoEncrypt (ComputableInPolyTime.const 4) hA)
  have hpos : (0 : ℝ≥0) < dyadicSize 4 := Nat.cast_pos.mpr (by decide)
  exact bitwise_echo_refutes
    (hmulti.mono fun _ _ => by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul]
      have hposR : (0 : ℝ) < dyadicSize 4 := hpos
      rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat]
      field_simp [hposR.ne']
      norm_num)

/-! ### EncForge concrete checks -/

theorem encForge_echo_wins_zeroQuery :
    Game.succProbability
        (ProbComp.eval (echoForgeCipher.encForgeGame zeroQueryConstForger 4)) =
      1 :=
  succProbability_encForgeGame_echoForgeCipher 4

theorem encForge_echo_refutes_zeroQuery :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (echoForgeCipher.encForgeGame A n))
      (fun n (_ : Unit) A => Game.WithinQueries n 0 A)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_echoForgeCipher_encForge_succWithin_lt 4 ()
    (withinQueries_zeroQueryConstForger 4) (by norm_num)

theorem encForge_keyTagXor_zeroQuery_bound :
    Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.encForgeGame A n))
      (fun n (_ : Unit) A => Game.WithinQueries n 0 A)
      (fun n _ => ((2 : ℝ≥0) ^ n)⁻¹) :=
  keyTagXorCipher_zeroQuery_succWithin

theorem encForge_keyTagXor_oneQuery_wins_4 :
    Game.succProbability
        (ProbComp.eval (keyTagXorCipher.encForgeGame
          (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHead (ct.drop n))
            false (fun n => 2 * n)) 4)) =
      1 :=
  succProbability_encForgeGame_keyTagXorCipher_oneQuery 4 (by decide)

theorem encForge_keyTagXor_oneQuery_refutes_4 :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.encForgeGame A n))
      (fun (_ : ℕ) (_ : Unit) A => IsOraclePPT encBits A)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_keyTagXorCipher_encForge_succWithin_lt 4 (by decide) ()
    isOraclePPT_flipHeadMaul (by norm_num)

theorem encForge_from_ci_lifts (E : SymmetricCipher)
    (hci : Game.SuccWithin (fun A n => ProbComp.eval (E.ciGame A n))
      Game.WithinQueries (fun _ _ => (1 / 8 : ℝ≥0))) :
    Game.SuccWithin (fun A n => ProbComp.eval (E.encForgeGame A n))
      Game.WithinQueries (fun _ _ => (1 / 8 : ℝ≥0)) :=
  E.encForge_succWithin_of_ci hci

/-! ### Nested concrete checks -/

theorem nested_echo_bool_2_refutes :
    ¬ Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit (NestedRequest Bool 2) (NestedChallenge Bool Bool 2) Bool Unit)
          s =>
        ProbComp.eval ((nestedEchoCipher Bool Bool).nestedExperiment (ProbComp.uniform Bool)
          (fun _ _ => true) 2 (A s) false))
      (fun A s =>
        ProbComp.eval ((nestedEchoCipher Bool Bool).nestedExperiment (ProbComp.uniform Bool)
          (fun _ _ => true) 2 (A s) true))
      (fun (_ : ℕ) (_ : Unit) _ => True)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_nestedEcho_indistinguishableWithin_lt (fun _ => ProbComp.uniform Bool) (fun _ _ _ => true)
    2 (by decide) 0 () false true Bool.false_ne_true rfl trivial (by norm_num)

theorem nested_tagSwitch_oneTime_zero_error :
    Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit (MessagePair (Bool × Bool)) (Bool × Bool) Bool Unit) sec =>
        ProbComp.eval (tagSwitchCipher.oneTimeExperiment (ProbComp.uniform Bool)
          tagSwitchValid (A sec) false))
      (fun A sec =>
        ProbComp.eval (tagSwitchCipher.oneTimeExperiment (ProbComp.uniform Bool)
          tagSwitchValid (A sec) true))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) :=
  tagSwitchCipher_oneTime_indistinguishableWithin

theorem nested_tagSwitch_2_layer_refutes :
    ¬ Game.IndistinguishableWithin
      (fun (A : ℕ → TwoStage Unit (NestedRequest (Bool × Bool) 2)
          (NestedChallenge Bool (Bool × Bool) 2) Bool Unit) s =>
        ProbComp.eval (tagSwitchCipher.nestedExperiment (ProbComp.uniform Bool) tagSwitchValid 2
          (A s) false))
      (fun A s =>
        ProbComp.eval (tagSwitchCipher.nestedExperiment (ProbComp.uniform Bool) tagSwitchValid 2
          (A s) true))
      (fun (_ : ℕ) (_ : Unit) A =>
        TwoStage.IsPPT encUnit (encNestedRequest (encProd encBool encBool) 2)
          (encNestedChallenge encBool (encProd encBool encBool) 2) encBool encUnit A)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_tagSwitch_nested_indistinguishableWithin_lt 0 () isPPT_tagSwitchBreakAdversary (by norm_num)

/-! ### RandomFunctionHybrid concrete checks -/

theorem rfh_twoQuery_repeated_prob_one_4 :
    (ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 4) ([], false)).toOuterMeasure
        {x | x.2.repeated = true} = 1 :=
  toOuterMeasure_repeated_freshStep_twoQueryRepeat 4

theorem rfh_twoQuery_advantage_15_16 :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher 4)))
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 4)
          ([], false)).map Prod.fst) =
      15 / 16 := by
  rw [advantage_twoQueryRepeatDistinguisher_eq 4]
  apply NNReal.eq
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

theorem rfh_twoQuery_refutes_withinRFQueries_4 :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) k =>
        ProbComp.eval (PRF.idealExperiment (A k)))
      (fun A k => (ProbOracleComp.runWith freshStep (A k) ([], false)).map Prod.fst)
      WithinRFQueries (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_ideal_freshStep_indistinguishableWithin_withinRFQueries 4
    (by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
      norm_num)

end Cslib.Crypto.Tests
