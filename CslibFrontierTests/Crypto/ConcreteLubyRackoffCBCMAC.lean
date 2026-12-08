/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.CBCMAC.Concrete
import CslibFrontier.Crypto.Computational.CMAC.Concrete
import CslibFrontier.Crypto.Computational.LubyRackoff.Concrete
import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKeyConcrete
import CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks.Concrete
import CslibFrontier.Tactic.PolyTime

/-!
# Checked Tests for Concrete Luby–Rackoff, CBC-MAC, and CMAC Security

Exercises every public declaration across:

* `CslibFrontier.Crypto.Computational.LubyRackoff.Concrete` (`isQueryBounded_feistelRoundQuery`,
  `isQueryBounded_feistelInvRoundQuery`, `isQueryBounded_feistelNetworkQuery`,
  `isQueryBounded_feistelNetworkInvQuery`, `isQueryBounded_lubyRackoffAdversary`,
  `isQueryBounded_strongLubyRackoffAdversary`, `isQueryBounded_liftForwardDistinguisher`,
  `advantage_lubyRackoffCipher_le`, `advantage_lubyRackoff4Cipher_strongPRP_le`,
  `lubyRackoffCipher_prp_indistinguishableWithin_of_reduction_within`,
  `lubyRackoff4Cipher_strongPRP_indistinguishableWithin_of_reduction_within`), plus the
  `128`-bit random-round statistical bounds from `FeistelNetworks.Concrete` and multi-key `1:1`
  query preservation from `PseudorandomFunction.MultiKeyConcrete`.
* `CslibFrontier.Crypto.Computational.CBCMAC.Concrete` (`advantage_cbcMac_fixedBlock_le`,
  `succProbability_macSufCmaGameOn_fixedBlock_le`,
  `succProbability_macSufCmaGameOn_lengthPrependedCbcMac_le`,
  `succProbability_eufCmaGame_cbcFixedBlockMAC_le`,
  `cbcMac_prefixFree_indistinguishableWithin_of_reduction_within`,
  `cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within`,
  `lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within`,
  `cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within`,
  `cbcFixedBlockMAC_eufCma_succWithin_of_reduction_within`, `isQueryBounded_cbcExtensionForger`,
  `succProbability_cbcExtensionForger_eq_one`, `not_succWithin_cbcMacFamily_of_within`,
  `not_succWithin_cbcMacFamily_queries`), along with `CBCMAC`'s `isQueryBounded_*` lemmas.
* `CslibFrontier.Crypto.Computational.CMAC.Concrete`
  (`exists_prefixFreeReductions_cmacIndependentMasks` and unified
  `exists_prfReductions_cmacIndependentMasks`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLubyRackoffCBCMAC

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Toy length-preserving family and query-budget boundary checks -/

private def xorFamily (key query : List Bool) : List Bool := List.zipWith Bool.xor key query

private theorem xorFamily_polyTime :
    ComputableInPolyTime (fun pair : List Bool × List Bool => xorFamily pair.1 pair.2)
      (encProd encBits encBits) encBits := by
  unfold xorFamily
  polytime

private theorem length_xorFamily (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

private def zeroQueryDistinguisher : OracleDistinguisher := fun _ _ => pure false

private def zeroQueryStrongDistinguisher : StrongPRPDistinguisher := fun _ _ => pure false

private def zeroQueryMultiKeyDistinguisher : MultiKeyDistinguisher 3 := fun _ _ => pure false

private def oneZeroBlockDistinguisher : OracleDistinguisher := fun n _ =>
  (fun reply => reply.headD false) <$>
    (List.take n <$> ProbOracleComp.query ((), List.replicate n false))

private def oneZeroStrongDistinguisher : StrongPRPDistinguisher := fun n _ =>
  (fun reply => reply.headD false) <$> ProbOracleComp.query (false, List.replicate (2 * n) false)

private theorem zeroQueryDistinguisher_bounded (n : ℕ) :
    (zeroQueryDistinguisher n []).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure false 0

private theorem zeroQueryStrongDistinguisher_bounded (n : ℕ) :
    (zeroQueryStrongDistinguisher n []).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure false 0

private theorem zeroQueryMultiKeyDistinguisher_bounded (n : ℕ) :
    (zeroQueryMultiKeyDistinguisher n []).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure false 0

private theorem oneZeroBlockDistinguisher_bounded (n : ℕ) :
    (oneZeroBlockDistinguisher n []).IsQueryBounded 1 := by
  unfold oneZeroBlockDistinguisher
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

private theorem oneZeroStrongDistinguisher_bounded (n : ℕ) :
    (oneZeroStrongDistinguisher n []).IsQueryBounded 1 := by
  unfold oneZeroStrongDistinguisher
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

private theorem isOraclePPT_oneZeroBlockDistinguisher :
    IsOraclePPT encBool oneZeroBlockDistinguisher := by
  let EIn := encProd encUnary encBits
  have hq1 : IsOraclePPTOn EIn encBits
      (fun p : ℕ × List Bool =>
        List.take p.1 <$> ProbOracleComp.query ((), List.replicate p.1 false)) := by
    refine IsOraclePPTOn.query_take () ?_ ?_
    · dsimp only [EIn]
      polytime
    · dsimp only [EIn]
      fun_prop
  exact (hq1.map (by polytime)).isOraclePPT

private theorem queryBudgets_zero_preserved (n : ℕ) :
    (feistelRoundQuery (0 : Fin 3) n []).IsQueryBounded 1 ∧
      (feistelInvRoundQuery (0 : Fin 4) n []).IsQueryBounded 1 ∧
      (feistelNetworkQuery ([0, 1, 2] : List (Fin 3)) n []).IsQueryBounded 3 ∧
      (feistelNetworkInvQuery ([0, 1, 2, 3] : List (Fin 4)) n []).IsQueryBounded 4 ∧
      (lubyRackoffAdversary zeroQueryDistinguisher n []).IsQueryBounded 0 ∧
      (strongLubyRackoffAdversary zeroQueryStrongDistinguisher n []).IsQueryBounded 0 ∧
      (liftForwardDistinguisher (fun m => 2 * m) zeroQueryDistinguisher n []).IsQueryBounded 0 ∧
      (prfMultiReduction xorFamily 3 0 zeroQueryMultiKeyDistinguisher n []).IsQueryBounded 0 ∧
      (cbcMacQueries n []).IsQueryBounded 0 ∧
      (cbcMacToPrfDistinguisher (fun _ => 4) zeroQueryDistinguisher n []).IsQueryBounded 0 ∧
      (lengthPrependedToPrfDistinguisher (fun _ => 8)
        zeroQueryDistinguisher n []).IsQueryBounded 0 ∧
      (restrictLengthDistinguisher (fun m => 4 * m)
        zeroQueryDistinguisher n []).IsQueryBounded 0 := by
  refine ⟨isQueryBounded_feistelRoundQuery _ _ _, isQueryBounded_feistelInvRoundQuery _ _ _,
    isQueryBounded_feistelNetworkQuery _ _ _, isQueryBounded_feistelNetworkInvQuery _ _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isQueryBounded_lubyRackoffAdversary (zeroQueryDistinguisher_bounded n)
  · simpa using isQueryBounded_strongLubyRackoffAdversary
      (zeroQueryStrongDistinguisher_bounded n)
  · exact isQueryBounded_liftForwardDistinguisher _ (zeroQueryDistinguisher_bounded n)
  · exact isQueryBounded_prfMultiReduction _ 3 0 n 0 _ []
      (zeroQueryMultiKeyDistinguisher_bounded n)
  · simpa using isQueryBounded_cbcMacQueries n []
  · simpa using isQueryBounded_cbcMacToPrfDistinguisher (fun _ => 4) _
      (zeroQueryDistinguisher_bounded n)
  · simpa using isQueryBounded_lengthPrependedToPrfDistinguisher (fun _ => 8) _
      (zeroQueryDistinguisher_bounded n)
  · exact isQueryBounded_restrictLengthDistinguisher (fun m => 4 * m) _
      (zeroQueryDistinguisher_bounded n)

private theorem oneQuery_blowup (n : ℕ) :
    (cbcMacToPrfDistinguisher (fun _ => 4) oneZeroBlockDistinguisher n []).IsQueryBounded 4 ∧
      (lengthPrependedToPrfDistinguisher (fun _ => 8) oneZeroBlockDistinguisher n []).IsQueryBounded
        9 ∧
      (cbcFixedBlockMacToPrfDistinguisher (fun _ => 4)
        (fun _ _ => pure ([], [])) n []).IsQueryBounded 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using isQueryBounded_cbcMacToPrfDistinguisher (fun _ => 4) _
      (oneZeroBlockDistinguisher_bounded n)
  · simpa using isQueryBounded_lengthPrependedToPrfDistinguisher (fun _ => 8) _
      (oneZeroBlockDistinguisher_bounded n)
  · simpa using isQueryBounded_cbcFixedBlockMacToPrfDistinguisher (fun _ => 4)
      (fun _ _ => pure ([], [])) (OracleComp.IsCostBounded.pure ([], []) 0)

/-! ### 2. Non-trivial `128`-bit random-round statistical bounds -/

private theorem lubyRackoff3_randomRounds_128bit_bound
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 32)) :
    Game.advantage
        (ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) 128))
        (ProbComp.eval (prpIdealGame (fun m => 2 * m) adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := lubyRackoffRandomRounds_prpIdeal_indistinguishableWithin (fun _ r => r)
    (fun _ _ _ h => h) 128 (2 ^ 32) adversary hq
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [Nat.choose_two_right]

private theorem lubyRackoff4_strong_randomRounds_128bit_bound
    (adversary : StrongPRPDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 32)) :
    Game.advantage
        (ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) 128))
        (ProbComp.eval (strongPRPIdealGame (fun m => 2 * m) adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := lubyRackoff4RandomRounds_strongPRPIdeal_indistinguishableWithin (fun _ r => r)
    (fun _ _ _ h => h) 128 (2 ^ 32) adversary hq
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [Nat.choose_two_right]

private theorem lubyRackoff3_randomRounds_zeroQueries
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded 0) :
    Game.advantage
        (ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) 128))
        (ProbComp.eval (prpIdealGame (fun m => 2 * m) adversary 128)) = 0 := by
  have h := lubyRackoffRandomRounds_prpIdeal_indistinguishableWithin (fun _ r => r)
    (fun _ _ _ h => h) 128 0 adversary hq
  simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    nonpos_iff_eq_zero] at h
  exact h

/-! ### 3. Concrete finite inequalities, conditional reduction steps, and CMAC reduction witness -/

private theorem lubyRackoff3_finite_check (n : ℕ) :
    Game.advantage
        (ProbComp.eval
          ((lubyRackoffCipher xorFamily xorFamily_polyTime length_xorFamily).prpRealGame
            oneZeroBlockDistinguisher n))
        (ProbComp.eval (prpIdealGame (fun m => 2 * m) oneZeroBlockDistinguisher n)) ≤
      (∑ j ∈ Finset.range 3,
        Game.advantage
          (ProbComp.eval (prfRealGame id xorFamily
            (prfMultiReduction xorFamily 3 j (lubyRackoffAdversary oneZeroBlockDistinguisher))
            n))
          (ProbComp.eval (prfIdealGame id id
            (prfMultiReduction xorFamily 3 j (lubyRackoffAdversary oneZeroBlockDistinguisher))
            n))) +
      (2 * ((1 : ℕ).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        ((1 : ℕ).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) :=
  advantage_lubyRackoffCipher_le xorFamily_polyTime length_xorFamily oneZeroBlockDistinguisher
    (oneZeroBlockDistinguisher_bounded n)

private theorem lubyRackoff4_finite_check (n : ℕ) :
    Game.advantage
        (ProbComp.eval
          ((lubyRackoff4Cipher xorFamily xorFamily_polyTime length_xorFamily).strongPRPRealGame
            oneZeroStrongDistinguisher n))
        (ProbComp.eval
          (strongPRPIdealGame (fun m => 2 * m) oneZeroStrongDistinguisher n)) ≤
      (∑ j ∈ Finset.range 4,
        Game.advantage
          (ProbComp.eval (prfRealGame id xorFamily
            (prfMultiReduction xorFamily 4 j
              (strongLubyRackoffAdversary oneZeroStrongDistinguisher)) n))
          (ProbComp.eval (prfIdealGame id id
            (prfMultiReduction xorFamily 4 j
              (strongLubyRackoffAdversary oneZeroStrongDistinguisher)) n))) +
      (2 * ((1 : ℕ).choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
        2 * ((1 : ℕ).choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2) :=
  advantage_lubyRackoff4Cipher_strongPRP_le xorFamily_polyTime length_xorFamily
    oneZeroStrongDistinguisher (oneZeroStrongDistinguisher_bounded n)

private theorem lubyRackoff3_reduction_within_check :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          ((lubyRackoffCipher xorFamily xorFamily_polyTime length_xorFamily).prpRealGame
            adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame (fun m => 2 * m) adversary n))
      Game.WithinQueries
      (fun n q => (∑ _j : Fin 3, (1 : ℝ≥0)) +
        (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) :=
  lubyRackoffCipher_prp_indistinguishableWithin_of_reduction_within xorFamily_polyTime
    length_xorFamily (PRFWithin := fun _ (_ : Unit) _ => True)
    (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ _ _ => ()) (fun _ r => r)
    (fun _ _ _ h => h) (fun _ _ _ _ _ => trivial)

private theorem lubyRackoff4_reduction_within_check :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          ((lubyRackoff4Cipher xorFamily xorFamily_polyTime length_xorFamily).strongPRPRealGame
            adversary n))
      (fun adversary n => ProbComp.eval (strongPRPIdealGame (fun m => 2 * m) adversary n))
      Game.WithinQueries
      (fun n q => (∑ _j : Fin 4, (1 : ℝ≥0)) +
        (2 * (q.choose 2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ +
          2 * (q.choose 2 : ℝ≥0) * (((2 : ℝ≥0) ^ n)⁻¹) ^ 2)) :=
  lubyRackoff4Cipher_strongPRP_indistinguishableWithin_of_reduction_within xorFamily_polyTime
    length_xorFamily (PRFWithin := fun _ (_ : Unit) _ => True)
    (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ _ _ => ()) (fun _ r => r)
    (fun _ _ _ h => h) (fun _ _ _ _ _ => trivial)

private theorem cbcmac_finite_and_reduction_check (adversary : OracleDistinguisher)
    (forger : Forger) {n q : ℕ} (hn : 0 < n) (hq : (adversary n []).IsQueryBounded q)
    (hfq : (forger n []).IsQueryBounded q) (hL : 8 < 2 ^ n) :
    (Game.advantage
        (ProbComp.eval (prfRealGame (fun m => 4 * m) (cbcMacFamily xorFamily) adversary n))
        (ProbComp.eval (prfIdealGame (fun m => 4 * m) id adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id xorFamily
          (cbcMacToPrfDistinguisher (fun _ => 4)
            (restrictLengthDistinguisher (fun m => 4 * m) adversary)) n))
        (ProbComp.eval (prfIdealGame id id
          (cbcMacToPrfDistinguisher (fun _ => 4)
            (restrictLengthDistinguisher (fun m => 4 * m) adversary)) n)) +
      (q : ℝ≥0) ^ 2 * (4 : ℝ≥0) ^ 2 / (2 * 2 ^ n)) ∧
    (Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (fun m msg => msg.length == 4 * m) (cbcMacFamily xorFamily)
            forger n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id xorFamily
          (cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) forger) n))
        (ProbComp.eval (prfIdealGame id id
          (cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) forger) n)) +
      ((q : ℝ≥0) + 1) ^ 2 * (4 : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n) ∧
    (Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 8))
            (lengthPrependedCbcMacFamily xorFamily) forger n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id xorFamily
          (lengthPrependedMacToPrfDistinguisher (fun _ => 8) forger) n))
        (ProbComp.eval (prfIdealGame id id
          (lengthPrependedMacToPrfDistinguisher (fun _ => 8) forger) n)) +
      ((q : ℝ≥0) + 1) ^ 2 * ((8 : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n) ∧
    (Game.succProbability
        (ProbComp.eval
          ((cbcFixedBlockMAC (fun _ => 4) (ComputableInPolyTime.const 4) xorFamily
            xorFamily_polyTime).eufCmaGame forger n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id xorFamily
          (cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) forger) n))
        (ProbComp.eval (prfIdealGame id id
          (cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) forger) n)) +
      ((q : ℝ≥0) + 1) ^ 2 * (4 : ℝ≥0) ^ 2 / (2 * 2 ^ n) + (1 : ℝ≥0) / 2 ^ n) :=
  ⟨advantage_cbcMac_fixedBlock_le length_xorFamily (fun _ => 4) adversary hn (by decide) hq,
   succProbability_macSufCmaGameOn_fixedBlock_le length_xorFamily (fun _ => 4) forger hn (by decide)
     hfq,
   succProbability_macSufCmaGameOn_lengthPrependedCbcMac_le length_xorFamily (fun _ => 8) forger hL
     hfq,
   succProbability_eufCmaGame_cbcFixedBlockMAC_le (fun _ => 4) (ComputableInPolyTime.const 4)
     xorFamily_polyTime length_xorFamily forger hn (by decide) hfq⟩

private theorem cbcmac_reduction_within_checks :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGame (fun m => 4 * m) (cbcMacFamily xorFamily) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame (fun m => 4 * m) id adversary n))
      Game.WithinQueries
      (fun n q => if n = 0 then 1 else 1 + (q : ℝ≥0) ^ 2 * (4 : ℝ≥0) ^ 2 / (2 * 2 ^ n)) ∧
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (prfRealGameOn (lpBlockValid (fun _ => 8))
            (lengthPrependedCbcMacFamily xorFamily) adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGameOn (lpBlockValid (fun _ => 8)) id adversary n))
      Game.WithinQueries
      (fun n q => if 8 < 2 ^ n then 1 + (q : ℝ≥0) ^ 2 * ((8 : ℝ≥0) + 1) ^ 2 / (2 * 2 ^ n) else 1) ∧
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          ((cbcFixedBlockMAC (fun _ => 4) (ComputableInPolyTime.const 4) xorFamily
            xorFamily_polyTime).sufCmaGame adversary n))
      Game.WithinQueries
      (fun n q =>
        if n = 0 then 1 else 1 + ((q : ℝ≥0) + 1) ^ 2 * (4 : ℝ≥0) ^ 2 / (2 * 2 ^ n) + 1 / 2 ^ n) ∧
    Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          ((cbcFixedBlockMAC (fun _ => 4) (ComputableInPolyTime.const 4) xorFamily
            xorFamily_polyTime).eufCmaGame adversary n))
      Game.WithinQueries
      (fun n q =>
        if n = 0 then 1
        else 1 + ((q : ℝ≥0) + 1) ^ 2 * (4 : ℝ≥0) ^ 2 / (2 * 2 ^ n) + 1 / 2 ^ n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within length_xorFamily
      (fun _ => 4) (fun _ _ => by decide) (PRFWithin := fun _ (_ : Unit) _ => True)
      (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ _ => ()) (fun _ r => r)
      (fun _ _ _ h => h) (fun _ _ _ _ => trivial)
  · exact lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within length_xorFamily
      (fun _ => 8) (PRFWithin := fun _ (_ : Unit) _ => True)
      (fun _ _ _ _ => Game.advantage_le_one _ _) (fun _ _ => ()) (fun _ r => r)
      (fun _ _ _ h => h) (fun _ _ _ _ => trivial)
  · exact cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within (fun _ => 4)
      (ComputableInPolyTime.const 4) (fun _ _ => by decide) xorFamily_polyTime length_xorFamily
      (PRFWithin := fun _ (_ : Unit) _ => True) (fun _ _ _ _ => Game.advantage_le_one _ _)
      (fun _ _ => ()) (fun _ r => r) (fun _ _ _ h => h) (fun _ _ _ _ => trivial)
  · exact cbcFixedBlockMAC_eufCma_succWithin_of_reduction_within (fun _ => 4)
      (ComputableInPolyTime.const 4) (fun _ _ => by decide) xorFamily_polyTime length_xorFamily
      (PRFWithin := fun _ (_ : Unit) _ => True) (fun _ _ _ _ => Game.advantage_le_one _ _)
      (fun _ _ => ()) (fun _ r => r) (fun _ _ _ h => h) (fun _ _ _ _ => trivial)

private theorem cbcmac_prefixFree_reduction_within_check :
    Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval
          (prfRealGameOn (cbcBlockValid (fun _ => 4)) (cbcMacFamily xorFamily) adversary n))
      (fun adversary n =>
        ProbComp.eval (prfIdealGameOn (cbcBlockValid (fun _ => 4)) id adversary n))
      (fun n q adversary =>
        Game.WithinQueries n q adversary ∧
          IsPrefixFreeOn (cbcBlockValid (fun _ => 4) n) n (adversary n []))
      (fun n q => 1 + (q : ℝ≥0) ^ 2 * (4 : ℝ≥0) ^ 2 / (2 * 2 ^ n)) :=
  cbcMac_prefixFree_indistinguishableWithin_of_reduction_within length_xorFamily (fun _ => 4)
    (PRFWithin := fun _ (_ : Unit) _ => True) (fun _ _ _ _ => Game.advantage_le_one _ _)
    (fun _ _ => ()) (fun _ r => r) (fun _ _ _ h => h.1) (fun _ _ _ h => h.2)
    (fun _ _ _ _ => trivial)

private theorem cmac_unified_and_prefixFree_witness :
    (∃ B C : OracleDistinguisher,
      IsPrefixFreeOraclePPT (cbcBlockValid (fun _ => 4 + 1)) id B ∧
      IsPrefixFreeOraclePPT (cbcBlockValid (fun _ => 4 + 1)) id C ∧
      ∀ n q, (oneZeroBlockDistinguisher n []).IsQueryBounded q →
        (B n []).IsQueryBounded q ∧ (C n []).IsQueryBounded q) ∧
    (∃ B C : OracleDistinguisher,
      IsOraclePPT encBool B ∧ IsOraclePPT encBool C ∧
      ∀ n q, (oneZeroBlockDistinguisher n []).IsQueryBounded q →
        (B n []).IsQueryBounded (q * (4 + 1)) ∧
        (C n []).IsQueryBounded (q * (4 + 1)) ∧
        Game.advantage
            (ProbComp.eval (randomizedPrecompositionRealGame
              (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id (fun _ => 4))
              cmacRpfWord (cbcMacFamily xorFamily) oneZeroBlockDistinguisher n))
            (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 4)) id
              oneZeroBlockDistinguisher n)) ≤
          Game.advantage (ProbComp.eval (prfRealGame id xorFamily B n))
              (ProbComp.eval (prfIdealGame id id B n)) +
            Game.advantage (ProbComp.eval (prfRealGame id xorFamily C n))
              (ProbComp.eval (prfIdealGame id id C n)) +
            (q : ℝ≥0) ^ 2 * ((4 : ℝ≥0) + 1) ^ 2 / 2 ^ n + (q.choose 2 : ℝ≥0) / 2 ^ n) := by
  obtain ⟨B₀, C₀, hB₀, hC₀, hpf⟩ := exists_prefixFreeReductions_cmacIndependentMasks
    length_xorFamily (ComputableInPolyTime.const 4) isOraclePPT_oneZeroBlockDistinguisher
  refine ⟨⟨B₀, C₀, hB₀, hC₀, fun n q hq => ⟨(hpf n q hq).1, (hpf n q hq).2.1⟩⟩, ?_⟩
  exact exists_prfReductions_cmacIndependentMasks length_xorFamily (ComputableInPolyTime.const 4)
    isOraclePPT_oneZeroBlockDistinguisher

/-! ### 4. Concrete `1`-query non-vacuity separation (`cbcExtensionForger`) -/

private theorem extensionForger_wins_xorCbcMac_128bit :
    (cbcExtensionForger 128 []).IsQueryBounded 1 ∧
      Game.succProbability
          (ProbComp.eval
            (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily xorFamily)
              cbcExtensionForger 128)) = 1 :=
  ⟨isQueryBounded_cbcExtensionForger 128,
    succProbability_cbcExtensionForger_eq_one length_xorFamily (by decide)⟩

private theorem xorCbcMac_not_succWithin_half :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily xorFamily) adversary n))
      Game.WithinQueries (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_succWithin_cbcMacFamily_queries length_xorFamily ⟨1, le_rfl, by norm_num⟩

private theorem xorCbcMac_not_succWithin_arbitrary :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily xorFamily) adversary n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_succWithin_cbcMacFamily_of_within length_xorFamily ⟨1, le_rfl, (), trivial, by norm_num⟩

end CslibFrontierTests.Crypto.ConcreteLubyRackoffCBCMAC
