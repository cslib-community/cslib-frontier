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
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime

set_option linter.privateModule false

/-!
# Concrete tests for Bitwise, EncForge, and RandomFunctionHybrid

Exercises the concrete encryption modules on finite parameters and non-restatement properties:
* `CslibFrontier/Crypto/Computational/Encryption/Bitwise/Concrete.lean`: certified `1`-bit
  converse `indcpa_of_indcpaOn_bitwiseEncrypt` refuting `WordINDCPA` on a leaky single-bit cipher;
* `CslibFrontier/Crypto/Computational/Encryption/EncForge/Concrete.lean` and
  `CslibFrontier/Languages/Probabilistic/Oracle/QueryBoundedSimulation.lean`: `keyTagXorCipher`
  concrete `0`-query `(1 / 16 : ℝ≥0)` bound at `n = 4` vs. `Game.WithinQueries n 1` refutation
  below `1`, `not_keyTagXorCipher_encForge`, zero-query oracle invariance via
  `ProbOracleComp.runWith_of_isQueryBounded_zero`, and hypothesis-free concrete `0`-query
  instantiations of `encForge_succWithin_of_ci` (`keyTagXorCipher`) and
  `encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma` (`plainIdCipher`, `xorPadMAC`);
* `CslibFrontier/Crypto/Computational/Encryption/RandomFunctionHybrid/Concrete.lean`: exact
  `15 / 16` advantage at `n = 4`, boundary `0` advantage at `n = 0`, and direct `IsQueryBounded 2`
  refutation via `Game.IndistinguishableWithin.not_of_lt`.
-/

namespace Cslib.Crypto.Tests

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Bitwise concrete and converse checks -/

private def emptyKeyGen : ℕ → ProbComp (List Bool × List Bool) :=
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

/-! ### EncForge concrete checks -/

private theorem encForge_keyTagXor_zeroQuery_n4 (A : CIAdversary) (hq : Game.WithinQueries 4 0 A) :
    Game.succProbability (ProbComp.eval (keyTagXorCipher.encForgeGame A 4)) ≤
      (1 / 16 : ℝ≥0) := by
  have hle := succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le A 4 hq
  norm_num at hle ⊢
  exact hle

private theorem encForge_keyTagXor_oneQuery_refutes_withinQueries_4 :
    ¬ Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.encForgeGame A n))
      (fun n (_ : Unit) A => Game.WithinQueries n 1 A)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt 4 ()
    (SymmetricCipher.maulCIAdversary (fun n ct => ct.take n ++ flipHeadBit (ct.drop n))
      false (fun n => 2 * n))
    (SymmetricCipher.isQueryBounded_maulCIAdversary _ _ _ 4 []) ?_
  rw [succProbability_encForgeGame_keyTagXorCipher_oneQuery 4 (by decide)]
  norm_num

private theorem eval_ciGame_eq_encForgeGame_zero {E : SymmetricCipher} {A : CIAdversary}
    {n : ℕ} (hq : Game.WithinQueries n 0 A) :
    ProbComp.eval (E.ciGame A n) = ProbComp.eval (E.encForgeGame A n) := by
  simp only [SymmetricCipher.ciGame, SymmetricCipher.encForgeGame,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval (E.keyGen n))) (funext fun k => ?_)
  have hrun :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (E.ciEncryptionOracle n k)) (A n [])).run []) =
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (E.encForgeOracle n k)) (A n [])).run []) := by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.eval_run_interpret_eq_runWith]
    exact ProbOracleComp.runWith_of_isQueryBounded_zero _ _ hq []
  rw [hrun, PMF.ext_iff]
  intro b
  simp only [PMF.bind_apply]
  refine tsum_congr fun out => ?_
  by_cases hout : out.2 = []
  · simp [hout, Bool.and_comm]
  · have hp0 : ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (E.encForgeOracle n k)) (A n [])).run []) out = 0 := by
      by_contra hne
      rw [ProbOracleComp.eval_run_interpret_eq_runWith,
        ProbOracleComp.runWith_eq_run_interpret] at hne
      have hinv := ProbOracleComp.IsQueryBounded.run_interpret_invariant
        (fun q state => (E.encForgeOracle n k q state).eval)
        (fun rem s' => rem = 0 ∧ s' = [])
        (fun _ _ ⟨h0, _⟩ => by omega) (fun _ _ _ ⟨h0, _⟩ _ _ _ => by omega)
        hq ⟨rfl, rfl⟩ out.1 out.2 ((PMF.mem_support_iff _ out).mpr hne)
      exact hout hinv.2
    simp [hp0]

private def plainIdCipher : SymmetricCipher where
  keyGen _ := pure []
  encrypt _ _ msg := pure msg
  decrypt _ _ ct := some ct
  keyGen_ppt := (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun _ => rfl
  encrypt_ppt := (show ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2)
    (encProd encUnary (encProd encBits encBits)) encBits by fun_prop).isPPTOn
  decrypt_polyTime :=
    (ComputableInPolyTime.optionSome encBits).comp (by fun_prop)
  decrypt_encrypt _ _ _ _ _ _ hct := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
    simp [hct]

private noncomputable def xorPadMAC : MACScheme where
  keyGen n := BitString.sampleList n
  sign sk msg := pure (List.zipWith xor msg sk)
  verify sk msg tag := tag == List.zipWith xor msg sk
  keyGen_ppt := ComputableInPolyTime.sampleList ComputableInPolyTime.id'
  sign_ppt := (ComputableInPolyTime.bitsZipWithInput xor
    (by fun_prop) (by fun_prop)).isPPTOn
  verify_polyTime := ComputableInPolyTime.beq (encB := encBits) (by fun_prop)
    (ComputableInPolyTime.bitsZipWithInput xor (by fun_prop) (by fun_prop))
  verify_sign _ _ _ _ _ _ htag := by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag
    simp [htag]

private theorem plainIdCipher_ciphertextLength (n : ℕ) :
    plainIdCipher.CiphertextLength n (xorPadMAC.msgLen n) := by
  intro _ _ msg hmsg ct hct
  change ct ∈ (ProbComp.eval (pure msg)).support at hct
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hct
  subst hct
  exact hmsg

private theorem succProbability_xorPadMAC_eufCma_zero (A : Forger) (n : ℕ)
    (hq : Game.WithinQueries n 0 A) :
    Game.succProbability (ProbComp.eval (xorPadMAC.eufCmaGame A n)) ≤
      ((2 : ℝ≥0) ^ n)⁻¹ := by
  let dummyO : Unit × List Bool → StateT (List (List Bool)) ProbComp (List Bool) :=
    fun _ s => pure ([], s)
  have hrun (sk : List Bool) :
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (xorPadMAC.signingOracle n sk)) (A n [])).run []) =
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          dummyO) (A n [])).run []) := by
    rw [ProbOracleComp.eval_run_interpret_eq_runWith,
      ProbOracleComp.eval_run_interpret_eq_runWith]
    exact ProbOracleComp.runWith_of_isQueryBounded_zero _ _ hq []
  have hcomm : ProbComp.eval (xorPadMAC.eufCmaGame A n) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) dummyO)
        (A n [])).run []).eval.bind fun out =>
          (BitString.uniformList n).bind fun sk =>
            PMF.pure ((out.1.1.length == n && !out.2.contains out.1.1) &&
              (out.1.2 == List.zipWith xor out.1.1 sk)) := by
    simp only [MACScheme.eufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
    simp_rw [hrun]
    simp only [xorPadMAC, BitString.eval_sampleList, Bool.and_assoc]
    rw [PMF.bind_comm]
  have hle : ProbComp.eval (xorPadMAC.eufCmaGame A n) true ≤ (1 : ℝ≥0∞) / 2 ^ n := by
    rw [hcomm]
    refine Probability.PMF.bind_uniformList_apply_true_le_of_unique _ n _
      (fun out => List.zipWith xor out.1.1 out.1.2) fun out _ sk hsk hne => ?_
    have hskLen : sk.length = n := BitString.length_of_mem_support_uniformList hsk
    by_cases hmsgLen : out.1.1.length = n
    · have hfalse : (out.1.2 == List.zipWith xor out.1.1 sk) = false := by
        rw [beq_eq_false_iff_ne]
        intro htag
        apply hne
        have hinv := congrArg (List.zipWith xor out.1.1) htag
        rw [BitString.zipWith_xor_self_left out.1.1 sk (hmsgLen.trans hskLen.symm)] at hinv
        exact hinv.symm
      simp [hfalse]
    · have hlenF : (out.1.1.length == n) = false := beq_false_of_ne hmsgLen
      simp [hlenF]
  refine (ENNReal.toNNReal_mono
    (ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero n (by norm_num : (2 : ℝ≥0∞) ≠ 0)))
    hle).trans_eq ?_
  simp [ENNReal.toNNReal_ofNat]

private theorem encForge_ci_and_etm_concrete_zeroQuery :
    Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.encForgeGame A n))
      Game.WithinQueries (fun n q => if q = 0 then ((2 : ℝ≥0) ^ n)⁻¹ else 1) ∧
    Game.SuccWithin (fun A n =>
        ProbComp.eval ((encryptThenMAC plainIdCipher xorPadMAC
          plainIdCipher_ciphertextLength).encForgeGame A n))
      Game.WithinQueries (fun n q => if q = 0 then ((2 : ℝ≥0) ^ n)⁻¹ else 1) := by
  have hci : Game.SuccWithin (fun A n => ProbComp.eval (keyTagXorCipher.ciGame A n))
      Game.WithinQueries (fun n q => if q = 0 then ((2 : ℝ≥0) ^ n)⁻¹ else 1) := by
    intro n q A hq
    by_cases hq0 : q = 0
    · subst hq0
      simpa only [↓reduceIte, eval_ciGame_eq_encForgeGame_zero hq] using
        succProbability_encForgeGame_keyTagXorCipher_zeroQueries_le A n hq
    · simpa [hq0] using Game.succProbability_le_one _
  have hmac : Game.SuccWithin (fun A n => ProbComp.eval (xorPadMAC.eufCmaGame A n))
      Game.WithinQueries (fun n q => if q = 0 then ((2 : ℝ≥0) ^ n)⁻¹ else 1) := by
    intro n q A hq
    by_cases hq0 : q = 0
    · subst hq0
      simpa using succProbability_xorPadMAC_eufCma_zero A n hq
    · simpa [hq0] using Game.succProbability_le_one _
  exact ⟨keyTagXorCipher.encForge_succWithin_of_ci hci,
    encryptThenMAC_encForge_succWithin_withinQueries_of_eufCma plainIdCipher xorPadMAC
      plainIdCipher_ciphertextLength hmac⟩

private theorem encForge_etm_concrete_n4_lt_one (A : CIAdversary) (hq : Game.WithinQueries 4 0 A) :
    Game.succProbability (ProbComp.eval ((encryptThenMAC plainIdCipher xorPadMAC
      plainIdCipher_ciphertextLength).encForgeGame A 4)) < (1 : ℝ≥0) := by
  have hle := encForge_ci_and_etm_concrete_zeroQuery.2 4 0 A hq
  simp only [↓reduceIte] at hle
  exact hle.trans_lt (by norm_num)

private theorem zeroQuery_sample_invariant
    (oracle₁ oracle₂ : (q : Unit × List Bool) → StateT (List Bool) PMF (List Bool)) :
    let prog : WordOracleComp Unit Bool := do
      let x ← ProbOracleComp.sample (ProbComp.unifFin 3)
      return (x.val == 0)
    ProbOracleComp.runWith oracle₁ prog [] = ProbOracleComp.runWith oracle₂ prog [] := by
  refine ProbOracleComp.runWith_of_isQueryBounded_zero oracle₁ oracle₂ ?_ []
  simpa using (ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin 3)).bind
    (fun x => OracleComp.IsCostBounded.pure (x.val == 0) 0)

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

private theorem rfh_twoQuery_freshStep_bound_comparison :
    ((15 / 16 : ℝ≥0) : ℝ) =
      Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher 4)))
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 4)
          ([], false)).map Prod.fst) ∧
      (Game.advantage (ProbComp.eval (PRF.idealExperiment (twoQueryRepeatDistinguisher 4)))
          ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 4)
            ([], false)).map Prod.fst) : ℝ) <
        ((ProbOracleComp.runWith freshStep (twoQueryRepeatDistinguisher 4)
          ([], false)).toOuterMeasure {x | x.2.repeated = true}).toReal := by
  have hle := advantage_idealExperiment_freshStep_le (twoQueryRepeatDistinguisher 4)
  have hmeas := toOuterMeasure_repeated_freshStep_twoQueryRepeat 4
  rw [rfh_twoQuery_advantage_15_16] at hle ⊢
  rw [hmeas, ENNReal.toReal_one] at hle ⊢
  exact ⟨rfl, by norm_num⟩

private theorem rfh_twoQuery_refutes_isQueryBounded_4 :
    ¬ Game.IndistinguishableWithin
      (fun (A : ∀ k, PRF.Adversary (BitString k) (BitString k)) k =>
        ProbComp.eval (PRF.idealExperiment (A k)))
      (fun A k => (ProbOracleComp.runWith freshStep (A k) ([], false)).map Prod.fst)
      (fun n q A => (A n).IsQueryBounded q) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.IndistinguishableWithin.not_of_lt 4 2 twoQueryRepeatDistinguisher
    (isQueryBounded_twoQueryRepeatDistinguisher 4) ?_
  rw [advantage_twoQueryRepeatDistinguisher_eq 4, ← NNReal.coe_lt_coe,
    NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
  norm_num

end Cslib.Crypto.Tests
