/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Computational.Encryption.Bitwise.Concrete
import CslibFrontier.Crypto.Computational.Encryption.EncForge.Concrete
import CslibFrontier.Crypto.Computational.Encryption.RandomFunctionHybrid.Concrete
import CslibFrontier.Crypto.Computational.FlipHeadBit
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# Concrete tests for Bitwise, EncForge, and RandomFunctionHybrid

Exercises the concrete encryption modules on finite parameters and non-restatement properties:
* `CslibFrontier/Crypto/Computational/Encryption/Bitwise/Concrete.lean`: certified `1`-bit
  converse `indcpa_of_indcpaOn_bitwiseEncrypt` refuting `WordINDCPA` on a leaky single-bit cipher,
  and concrete advantage-`1` probe attack `wordBitProbeAdversary` refuting finite `Within`;
* `CslibFrontier/Crypto/Computational/Encryption/EncForge/Concrete.lean` and
  `CslibFrontier/Languages/Probabilistic/Oracle/QueryBoundedSimulation.lean`: `keyTagXorCipher`
  concrete `0`-query `(1 / 16 : ℝ≥0)` bound at `n = 4` vs. `Game.WithinQueries n 1` refutation
  below `1`, `not_keyTagXorCipher_encForge`, zero-query oracle invariance via
  `ProbOracleComp.runWith_of_isQueryBounded_zero`, and monotone concrete lifts via
  `encForge_succWithin_of_ci` and `encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma`;
* `CslibFrontier/Crypto/Computational/Encryption/RandomFunctionHybrid/Concrete.lean`: exact
  `15 / 16` advantage at `n = 4`, boundary `0` advantage at `n = 0`, and direct `WithinRFQueries`
  refutation via `Game.IndistinguishableWithin.not_of_lt`.
-/

namespace Cslib.Crypto.Tests

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Bitwise concrete and converse checks -/

private noncomputable def emptyKeyGen : ℕ → ProbComp (List Bool × List Bool) :=
  fun _ => pure ([], [])

private def leakyBitEncrypt : ℕ → List Bool → Bool → ProbComp (List Bool) :=
  fun _ _ b => pure [b]

private def leakySingleBitDistinguisher : Encryption.Adversary where
  choose _ _ := pure ((false, true), [])
  guess _ _ ct := pure (ct == [true])

private theorem isPPT_leakySingleBitDistinguisher : leakySingleBitDistinguisher.IsPPT where
  choose :=
    (ComputableInPolyTime.const ((false, true), ([] : List Bool))).isPPTOn.congr fun _ => rfl
  guess := by
    have hcomp : ComputableInPolyTime
        (fun x : ℕ × List Bool × List Bool => x.2.2 == [true])
        Encryption.encGuessInput encBool := by
      have hsub : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => x.2.2)
          Encryption.encGuessInput encBits := by
        dsimp only [Encryption.encGuessInput]; fun_prop
      exact ComputableInPolyTime.beq (encB := encBits) hsub (ComputableInPolyTime.const [true])
    exact hcomp.isPPTOn.congr fun ⟨_, _, _⟩ => rfl

private theorem not_indcpa_leakyBitEncrypt :
    ¬ Encryption.INDCPA emptyKeyGen leakyBitEncrypt := by
  intro hind
  have hadv : ∀ n, Encryption.advantage
      (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher) n = 1 := by
    intro n
    have hfalse : ProbComp.eval
        (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher false n) =
        PMF.pure false := by
      simp [Encryption.game, Encryption.gameOn, emptyKeyGen, leakyBitEncrypt,
        leakySingleBitDistinguisher]
    have htrue : ProbComp.eval
        (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher true n) =
        PMF.pure true := by
      simp [Encryption.game, Encryption.gameOn, emptyKeyGen, leakyBitEncrypt,
        leakySingleBitDistinguisher]
    rw [Encryption.advantage, hfalse, htrue]
    simp [Game.succProbability]
  have hneg := hind leakySingleBitDistinguisher isPPT_leakySingleBitDistinguisher
  have h1 : ∀ᶠ n in Filter.atTop, (1 : ℝ≥0) ≤ Game.advantage
      (ProbComp.eval
        (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher false n))
      (ProbComp.eval
        (Encryption.game emptyKeyGen leakyBitEncrypt leakySingleBitDistinguisher true n)) :=
    Filter.eventually_atTop.mpr ⟨0, fun n _ => (hadv n).ge⟩
  exact not_negligible_const one_ne_zero (by negligible eventually h1)

private theorem not_wordINDCPA_bitwise_leaky :
    ¬ Encryption.WordINDCPA emptyKeyGen (Encryption.bitwiseEncrypt leakyBitEncrypt) :=
  fun hword => not_indcpa_leakyBitEncrypt
    (Encryption.indcpa_of_indcpaOn_bitwiseEncrypt (fun _ _ _ _ _ => rfl) hword)

private theorem isPPT_probeTrue :
    (Encryption.wordBitProbeAdversary fun ct => ct == [true]).IsPPT :=
  Encryption.isPPT_wordBitProbeAdversary
    (ComputableInPolyTime.beq (encB := encBits) ComputableInPolyTime.id'
      (ComputableInPolyTime.const [true]))

private theorem bitwise_leaky_refutes_indcpaOn_and_singleton :
    ¬ Encryption.INDCPAOn (Encryption.validBoundedWords fun _ => 4) encBits
        emptyKeyGen (Encryption.bitwiseEncrypt leakyBitEncrypt) ∧
      ¬ Game.IndistinguishableWithin
        (fun A n => ProbComp.eval
          (Encryption.gameOn (Encryption.validBoundedWords fun _ => 4) emptyKeyGen
            (Encryption.bitwiseEncrypt leakyBitEncrypt) A false n))
        (fun A n => ProbComp.eval
          (Encryption.gameOn (Encryption.validBoundedWords fun _ => 4) emptyKeyGen
            (Encryption.bitwiseEncrypt leakyBitEncrypt) A true n))
        (fun (_ : ℕ) (_ : Unit) A => A = Encryption.wordBitProbeAdversary fun ct => ct == [true])
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hadv : ∀ n, Encryption.advantage
      (Encryption.gameOn (Encryption.validBoundedWords fun _ => 4) emptyKeyGen
        (Encryption.bitwiseEncrypt leakyBitEncrypt)
        (Encryption.wordBitProbeAdversary fun ct => ct == [true])) n = 1 := fun n =>
    Encryption.advantage_bitwiseEncrypt_wordBitProbeAdversary_eq_one
      (Encryption.validBoundedWords fun _ => 4) emptyKeyGen leakyBitEncrypt
      (fun ct => ct == [true]) n
      (fun _ _ => by simp [Encryption.validBoundedWords])
      (fun _ _ b ct hct => by
        simp only [leakyBitEncrypt, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hct
        subst hct
        cases b <;> rfl)
  refine ⟨fun hsec => ?_, Game.IndistinguishableWithin.not_of_lt 0 ()
    (Encryption.wordBitProbeAdversary fun ct => ct == [true]) rfl (by
      rw [show Game.advantage _ _ = _ from hadv 0]
      norm_num)⟩
  have hneg := hsec _ isPPT_probeTrue
  have h1 : ∀ᶠ n in Filter.atTop, (1 : ℝ≥0) ≤ Encryption.advantage
      (Encryption.gameOn (Encryption.validBoundedWords fun _ => 4) emptyKeyGen
        (Encryption.bitwiseEncrypt leakyBitEncrypt)
        (Encryption.wordBitProbeAdversary fun ct => ct == [true])) n :=
    Filter.eventually_atTop.mpr ⟨0, fun n _ => (hadv n).ge⟩
  exact not_negligible_const one_ne_zero (by negligible eventually h1)

/-! ### EncForge concrete checks -/

private theorem encForge_keyTagXor_zeroQuery_n4 (A : CIAdversary) (hq : Game.WithinQueries 4 0 A) :
    Game.succProbability (ProbComp.eval (keyTagXorCipher.encForgeGame A 4)) ≤
      (1 / 16 : ℝ≥0) := by
  have hle := keyTagXorCipher_zeroQuery_succWithin 4 () A hq
  norm_num at hle ⊢
  exact hle

private theorem withinQueries_maulCIAdversary_one
    (maul : ℕ → List Bool → List Bool) (bit : Bool) (ctBound : ℕ → ℕ) (n : ℕ) :
    Game.WithinQueries n 1 (SymmetricCipher.maulCIAdversary maul bit ctBound) := by
  simp only [Game.WithinQueries, SymmetricCipher.maulCIAdversary, bind_map_left]
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    OracleComp.IsCostBounded.pure _ 0

private theorem encForge_keyTagXor_oneQuery_refutes_withinQueries_4 :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.encForgeGame A n))
      (fun n (_ : Unit) A => Game.WithinQueries n 1 A)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt 4 ()
    (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHeadBit (ct.drop n))
      false (fun n => 2 * n))
    (withinQueries_maulCIAdversary_one _ _ _ 4) ?_
  rw [succProbability_encForgeGame_keyTagXorCipher_oneQuery 4 (by decide)]
  norm_num

private theorem encForge_ci_and_etm_monotone (E : SymmetricCipher) (M : MACScheme)
    (hctLen : ∀ n, E.CiphertextLength n (M.msgLen n)) (tagBound : ℕ → ℕ)
    (htagBound : ∀ n, ∀ km ∈ (ProbComp.eval (M.keyGen n)).support,
      ∀ c, c.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign km c)).support, tag.length ≤ tagBound n)
    (hci : Game.SuccWithin (fun A n => ProbComp.eval (E.ciGame A n))
      Game.WithinQueries (fun _ q => (q : ℝ≥0) / 16))
    (hmac : Game.SuccWithin (fun A n => ProbComp.eval (M.eufCmaGame A n))
      Game.WithinQueries (fun n q => (q : ℝ≥0) / 2 ^ (n + 1))) :
    Game.SuccWithin (fun A n => ProbComp.eval (E.encForgeGame A n))
      Game.WithinQueries (fun _ q => (q : ℝ≥0) / 8) ∧
    Game.SuccWithin
      (fun A n => ProbComp.eval ((encryptThenMAC E M hctLen).encForgeGame A n))
      Game.WithinQueries (fun n q => (q : ℝ≥0) / 2 ^ n) := by
  refine ⟨(E.encForge_succWithin_of_ci hci).mono fun n q => ?_,
    (encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma E M hctLen tagBound htagBound
      hmac).mono fun n q => ?_⟩
  · exact div_le_div_of_nonneg_left zero_le (by norm_num) (by norm_num : (8 : ℝ≥0) ≤ 16)
  · rw [pow_succ]
    have hpowPos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
    have hmul : ((2 : ℝ≥0) ^ n) ≤ (2 : ℝ≥0) ^ n * 2 :=
      le_mul_of_one_le_right zero_le (by norm_num)
    exact div_le_div_of_nonneg_left zero_le hpowPos hmul

private theorem zeroQuery_sample_invariant
    (oracle₁ oracle₂ : (q : Unit × List Bool) → StateT (List Bool) PMF (List Bool)) :
    let prog : WordOracleComp Unit Bool := do
      let _ ← ProbOracleComp.sample (ProbComp.unifFin 3)
      return true
    ProbOracleComp.runWith oracle₁ prog [] = ProbOracleComp.runWith oracle₂ prog [] := by
  refine ProbOracleComp.runWith_of_isQueryBounded_zero oracle₁ oracle₂ ?_ []
  simpa using (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 3)).bind
    (fun _ => OracleComp.IsCostBounded.pure true 0)

/-! ### RandomFunctionHybrid concrete checks -/

private theorem rfh_twoQuery_advantage_15_16 :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher 4)))
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 4)
          ([], false)).map Prod.fst) =
      15 / 16 := by
  rw [advantage_twoQueryRepeatDistinguisher_eq 4]
  apply NNReal.eq
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

private theorem rfh_twoQuery_boundary_n_zero :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher 0)))
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 0)
          ([], false)).map Prod.fst) =
      0 := by
  rw [advantage_twoQueryRepeatDistinguisher_eq 0]
  simp

private theorem rfh_twoQuery_refutes_withinRFQueries_4 :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) k =>
        ProbComp.eval (PRF.idealExperiment (A k)))
      (fun A k => (ProbOracleComp.runWith freshStep (A k) ([], false)).map Prod.fst)
      WithinRFQueries (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 4 2 twoQueryRepeatDistinguisher
    (withinRFQueries_twoQueryRepeatDistinguisher 4) ?_
  rw [advantage_twoQueryRepeatDistinguisher_eq 4, ← NNReal.coe_lt_coe,
    NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

end Cslib.Crypto.Tests
