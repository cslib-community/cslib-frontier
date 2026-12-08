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
import CslibFrontier.Tactic.PolyTime

/-!
# Checked Tests for Concrete Luby–Rackoff, CBC-MAC, and CMAC Security

Exercises PR #11085's declarations in `LubyRackoff`, `CBCMAC`, `LubyRackoff.Concrete`,
`CBCMAC.Concrete`, and `CMAC.Concrete`:

* Non-zero query-blowup certificates on `LubyRackoff` (`isQueryBounded_feistelRoundQuery`,
  `isQueryBounded_feistelInvRoundQuery`, `isQueryBounded_feistelNetworkQuery`,
  `isQueryBounded_feistelNetworkInvQuery`, `isQueryBounded_lubyRackoffAdversary`,
  `isQueryBounded_strongLubyRackoffAdversary`, arbitrary `{aux}`) and `CBCMAC`
  (`isQueryBounded_cbcMacQueries`, `isQueryBounded_cbcMacToPrfDistinguisher`,
  `isQueryBounded_lengthPrependedToPrfDistinguisher`,
  `isQueryBounded_restrictLengthDistinguisher` with arbitrary `{aux}`,
  `isQueryBounded_cbcFixedBlockMacToPrfDistinguisher`).
* Strictly `< 1` concrete `128`-bit regime evaluations (`≤ 1 / 2 ^ 60`) for PR #11085's new
  Luby–Rackoff, CBC-MAC, and CMAC bounds under explicit assumed `1 / 2 ^ 80` PRF error premises.
* Boundary checks for `0 < n → 0 < ℓ n` with `ℓ 0 = 0` (`advantage_cbcMac_fixedBlock_le`,
  `cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within`,
  `cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within`) and for `¬ L n < 2 ^ n` at `q = 0`
  (`lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within`).
* Concrete `1`-query length-extension non-vacuity separation (`cbcExtensionForger`,
  `not_succWithin_cbcMacFamily_queries` at `q = 2 ≥ 1`, `not_succWithin_cbcMacFamily_of_within`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteLubyRackoffCBCMAC

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Fixtures and non-zero query-blowup checks (arbitrary `aux`) -/

private def xorFamily (key query : List Bool) : List Bool := List.zipWith Bool.xor key query

private theorem length_xorFamily (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

private def twoZeroBlockDistinguisher : OracleDistinguisher := fun n _ => do
  let r₁ ← List.take n <$> ProbOracleComp.query ((), List.replicate n false)
  let _r₂ ← List.take n <$> ProbOracleComp.query ((), List.replicate n true)
  pure (r₁.headD false)

private def twoZeroStrongDistinguisher : StrongPRPDistinguisher := fun n _ => do
  let r₁ ← ProbOracleComp.query (false, List.replicate (2 * n) false)
  let _r₂ ← ProbOracleComp.query (true, List.replicate (2 * n) true)
  pure (r₁.headD false)

private def oneZeroBlockDistinguisher : OracleDistinguisher := fun n _ =>
  (fun reply => reply.headD false) <$>
    (List.take n <$> ProbOracleComp.query ((), List.replicate n false))

private def oneQueryForger : Forger := fun n _ => do
  let tag ← ProbOracleComp.query ((), List.replicate (4 * n) false)
  pure (List.replicate (4 * n) true, tag)

private theorem twoZeroBlockDistinguisher_bounded (n : ℕ) (aux : List Bool) :
    (twoZeroBlockDistinguisher n aux).IsQueryBounded 2 := by
  unfold twoZeroBlockDistinguisher
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  refine OracleComp.IsCostBounded.bind ?_ fun _ => ?_
  · simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _
  · rw [show (1 : ℕ) = 1 + 0 from rfl]
    refine OracleComp.IsCostBounded.bind ?_ fun _ => OracleComp.IsCostBounded.pure _ 0
    simp only [OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query _

private theorem twoZeroStrongDistinguisher_bounded (n : ℕ) (aux : List Bool) :
    (twoZeroStrongDistinguisher n aux).IsQueryBounded 2 := by
  unfold twoZeroStrongDistinguisher
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  refine (ProbOracleComp.IsQueryBounded.query _).bind fun _ => ?_
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private theorem oneZeroBlockDistinguisher_bounded (n : ℕ) :
    (oneZeroBlockDistinguisher n []).IsQueryBounded 1 := by
  unfold oneZeroBlockDistinguisher
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

private theorem oneQueryForger_bounded (n : ℕ) :
    (oneQueryForger n []).IsQueryBounded 1 := by
  unfold oneQueryForger
  rw [show (1 : ℕ) = 1 + 0 from rfl]
  exact (ProbOracleComp.IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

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

private theorem oneQuery_blowup (n : ℕ) :
    (feistelRoundQuery (0 : Fin 3) n []).IsQueryBounded 1 ∧
      (feistelInvRoundQuery (0 : Fin 4) n []).IsQueryBounded 1 ∧
      (feistelNetworkQuery ([0, 1, 2] : List (Fin 3)) n []).IsQueryBounded 3 ∧
      (feistelNetworkInvQuery ([0, 1, 2, 3] : List (Fin 4)) n []).IsQueryBounded 4 ∧
      (lubyRackoffAdversary twoZeroBlockDistinguisher n [true]).IsQueryBounded 6 ∧
      (strongLubyRackoffAdversary twoZeroStrongDistinguisher n [false, true]).IsQueryBounded 8 ∧
      (cbcMacQueries n (List.replicate (4 * n) false)).IsQueryBounded 4 ∧
      (cbcMacToPrfDistinguisher (fun _ => 4) oneZeroBlockDistinguisher n []).IsQueryBounded 4 ∧
      (lengthPrependedToPrfDistinguisher (fun _ => 8) oneZeroBlockDistinguisher n []).IsQueryBounded
        9 ∧
      (restrictLengthDistinguisher (fun m => 4 * m)
        twoZeroBlockDistinguisher n [true]).IsQueryBounded 2 ∧
      (cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) oneQueryForger n []).IsQueryBounded 8 := by
  refine ⟨isQueryBounded_feistelRoundQuery _ _ _, isQueryBounded_feistelInvRoundQuery _ _ _,
    isQueryBounded_feistelNetworkQuery _ _ _, isQueryBounded_feistelNetworkInvQuery _ _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using isQueryBounded_lubyRackoffAdversary (twoZeroBlockDistinguisher_bounded n [true])
  · simpa using isQueryBounded_strongLubyRackoffAdversary
      (twoZeroStrongDistinguisher_bounded n [false, true])
  · have hq := isQueryBounded_cbcMacQueries n (List.replicate (4 * n) false)
    have hdiv : (List.replicate (4 * n) false).length / n ≤ 4 := by
      rw [List.length_replicate]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Nat.mul_div_cancel _ hn]
    exact hq.mono hdiv
  · simpa using isQueryBounded_cbcMacToPrfDistinguisher (fun _ => 4) _
      (oneZeroBlockDistinguisher_bounded n)
  · simpa using isQueryBounded_lengthPrependedToPrfDistinguisher (fun _ => 8) _
      (oneZeroBlockDistinguisher_bounded n)
  · exact isQueryBounded_restrictLengthDistinguisher (fun m => 4 * m) _
      (twoZeroBlockDistinguisher_bounded n [true])
  · simpa using isQueryBounded_cbcFixedBlockMacToPrfDistinguisher (fun _ => 4) _
      (oneQueryForger_bounded n)

/-! ### 2. Strictly `< 1` numerical regimes (`128`-bit, explicit `1 / 2 ^ 80` PRF premise) -/

private theorem lubyRackoff3_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (fun n (q : ℕ) B => n = 128 ∧ q ≤ 3 * 2 ^ 30 ∧ (B 128 []).IsQueryBounded q)
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30)) :
    Game.advantage
        (ProbComp.eval ((lubyRackoffCipher family hpoly hlen).prpRealGame adversary 128))
        (ProbComp.eval (prpIdealGame (fun m => 2 * m) adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have hwithin : ∀ (n r : ℕ) (A : OracleDistinguisher),
      (n = 128 ∧ r ≤ 2 ^ 30 ∧ (A 128 []).IsQueryBounded r) → ∀ j : Fin 3,
        n = 128 ∧ 3 * r ≤ 3 * 2 ^ 30 ∧
          (prfMultiReduction family 3 j.val (lubyRackoffAdversary A) 128 []).IsQueryBounded
            (3 * r) := by
    rintro n r A ⟨rfl, hr, hA⟩ j
    exact ⟨rfl, Nat.mul_le_mul_left 3 hr,
      isQueryBounded_prfMultiReduction family 3 j.val 128 (3 * r) (lubyRackoffAdversary A) []
        (isQueryBounded_lubyRackoffAdversary hA)⟩
  have h := lubyRackoffCipher_prp_indistinguishableWithin_of_reduction_within hpoly hlen hprf
    (fun _ r _ => 3 * r) (fun _ r => r) (by rintro n r A ⟨rfl, _, hA⟩; exact hA) hwithin
    128 (2 ^ 30) adversary ⟨rfl, le_rfl, hq⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [Nat.choose_two_right]

private theorem lubyRackoff4_strong_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (fun n (q : ℕ) B => n = 128 ∧ q ≤ 4 * 2 ^ 30 ∧ (B 128 []).IsQueryBounded q)
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : StrongPRPDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30)) :
    Game.advantage
        (ProbComp.eval ((lubyRackoff4Cipher family hpoly hlen).strongPRPRealGame adversary 128))
        (ProbComp.eval (strongPRPIdealGame (fun m => 2 * m) adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have hwithin : ∀ (n r : ℕ) (A : StrongPRPDistinguisher),
      (n = 128 ∧ r ≤ 2 ^ 30 ∧ (A 128 []).IsQueryBounded r) → ∀ j : Fin 4,
        n = 128 ∧ 4 * r ≤ 4 * 2 ^ 30 ∧
          (prfMultiReduction family 4 j.val (strongLubyRackoffAdversary A) 128 []).IsQueryBounded
            (4 * r) := by
    rintro n r A ⟨rfl, hr, hA⟩ j
    exact ⟨rfl, Nat.mul_le_mul_left 4 hr,
      isQueryBounded_prfMultiReduction family 4 j.val 128 (4 * r) (strongLubyRackoffAdversary A)
        [] (isQueryBounded_strongLubyRackoffAdversary hA)⟩
  have h := lubyRackoff4Cipher_strongPRP_indistinguishableWithin_of_reduction_within hpoly hlen hprf
    (fun _ r _ => 4 * r) (fun _ r => r) (by rintro n r A ⟨rfl, _, hA⟩; exact hA) hwithin
    128 (2 ^ 30) adversary ⟨rfl, le_rfl, hq⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [Nat.choose_two_right]

private theorem cbcMac_prefixFree_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (fun n (q : ℕ) B => n = 128 ∧ q ≤ 4 * 2 ^ 30 ∧ (B 128 []).IsQueryBounded q)
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30))
    (hpf : IsPrefixFreeOn (cbcBlockValid (fun _ => 4) 128) 128 (adversary 128 [])) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (cbcBlockValid (fun _ => 4)) (cbcMacFamily family) adversary 128))
        (ProbComp.eval (prfIdealGameOn (cbcBlockValid (fun _ => 4)) id adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := cbcMac_prefixFree_indistinguishableWithin_of_reduction_within hlen (fun _ => 4)
    (TargetWithin := fun n r A =>
      n = 128 ∧ r ≤ 2 ^ 30 ∧ (A 128 []).IsQueryBounded r ∧
        IsPrefixFreeOn (cbcBlockValid (fun _ => 4) 128) 128 (A 128 []))
    hprf (fun _ r => r * 4) (fun _ r => r) (by rintro n r A ⟨rfl, _, hA, _⟩; exact hA)
    (by rintro n r A ⟨rfl, _, _, hpfA⟩; exact hpfA)
    (by
      rintro n r A ⟨rfl, hr, hA, _⟩
      exact ⟨rfl, by omega, isQueryBounded_cbcMacToPrfDistinguisher (fun _ => 4) A hA⟩)
    128 (2 ^ 30) adversary ⟨rfl, le_rfl, hq, hpf⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

private def fourBlocks (_ : ℕ) : ℕ := 4

private theorem cbcMac_fixedBlock_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (fun n (q : ℕ) B => n = 128 ∧ q ≤ 4 * 2 ^ 30 ∧ (B 128 []).IsQueryBounded q)
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30)) :
    Game.advantage
        (ProbComp.eval
          (prfRealGame (fun m => fourBlocks m * m) (cbcMacFamily family) adversary 128))
        (ProbComp.eval (prfIdealGame (fun m => fourBlocks m * m) id adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within hlen fourBlocks
    (fun _ _ => by dsimp [fourBlocks]; decide)
    (TargetWithin := fun n r A => n = 128 ∧ r ≤ 2 ^ 30 ∧ (A 128 []).IsQueryBounded r)
    hprf (fun _ r => r * 4) (fun _ r => r) (by rintro n r A ⟨rfl, _, hA⟩; exact hA)
    (by
      rintro n r A ⟨rfl, hr, hA⟩
      have hqb := isQueryBounded_cbcMacToPrfDistinguisher fourBlocks
        (restrictLengthDistinguisher (fun m => fourBlocks m * m) A)
        (isQueryBounded_restrictLengthDistinguisher (fun m => fourBlocks m * m) A hA)
      dsimp only [fourBlocks] at hqb
      exact ⟨rfl, by omega, hqb⟩)
    128 (2 ^ 30) adversary ⟨rfl, le_rfl, hq⟩
  refine h.trans ?_
  dsimp only [fourBlocks]
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem lengthPrependedCbcMac_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (fun n (q : ℕ) B => n = 128 ∧ q ≤ 9 * 2 ^ 30 ∧ (B 128 []).IsQueryBounded q)
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 30)) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (lpBlockValid (fun _ => 8)) (lengthPrependedCbcMacFamily family)
            adversary 128))
        (ProbComp.eval (prfIdealGameOn (lpBlockValid (fun _ => 8)) id adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within hlen (fun _ => 8)
    (TargetWithin := fun n r A => n = 128 ∧ r ≤ 2 ^ 30 ∧ (A 128 []).IsQueryBounded r)
    hprf (fun _ r => 9 * r) (fun _ r => r) (by rintro n r A ⟨rfl, _, hA⟩; exact hA)
    (by
      rintro n r A ⟨rfl, hr, hA⟩
      have hqb := isQueryBounded_lengthPrependedToPrfDistinguisher (fun _ => 8) A hA
      exact ⟨rfl, by omega, by simpa [Nat.mul_comm] using hqb⟩)
    128 (2 ^ 30) adversary ⟨rfl, le_rfl, hq⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem cbcFixedBlockMAC_sufCma_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (fun n (q : ℕ) B => n = 128 ∧ q ≤ (2 ^ 30 + 1) * 4 ∧ (B 128 []).IsQueryBounded q)
      (fun _ _ => (1 : ℝ≥0) / 2 ^ 80))
    (forger : Forger) (hfq : (forger 128 []).IsQueryBounded (2 ^ 30)) :
    Game.succProbability
        (ProbComp.eval
          ((cbcFixedBlockMAC (fun _ => 4) (ComputableInPolyTime.const 4) family
            hpoly).sufCmaGame forger 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within (fun _ => 4)
    (ComputableInPolyTime.const 4) (fun _ _ => by decide) hpoly hlen
    (TargetWithin := fun n r F => n = 128 ∧ r ≤ 2 ^ 30 ∧ (F 128 []).IsQueryBounded r)
    hprf (fun _ r => (r + 1) * 4) (fun _ r => r) (by rintro n r F ⟨rfl, _, hF⟩; exact hF)
    (by
      rintro n r F ⟨rfl, hr, hF⟩
      exact ⟨rfl, by omega, isQueryBounded_cbcFixedBlockMacToPrfDistinguisher _ F hF⟩)
    128 (2 ^ 30) forger ⟨rfl, le_rfl, hfq⟩
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

private theorem cmac_128bit_lt_one
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : ∀ B : OracleDistinguisher, (B 128 []).IsQueryBounded 5 →
      Game.advantage (ProbComp.eval (prfRealGame id family B 128))
        (ProbComp.eval (prfIdealGame id id B 128)) ≤ (1 : ℝ≥0) / 2 ^ 80) :
    Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame
          (fun n => BitString.sampleList (n + n)) (boundedBitWordValid id (fun _ => 4))
          cmacRpfWord (cbcMacFamily family) oneZeroBlockDistinguisher 128))
        (ProbComp.eval (prfIdealGameOn (boundedBitWordValid id (fun _ => 4)) id
          oneZeroBlockDistinguisher 128)) ≤
      (1 : ℝ≥0) / 2 ^ 78 := by
  obtain ⟨B, C, _hB, _hC, hbound⟩ := exists_prfReductions_cmacIndependentMasks hlen
    (ComputableInPolyTime.const 4) isOraclePPT_oneZeroBlockDistinguisher
  obtain ⟨hBq, hCq, hadv⟩ := hbound 128 1 (oneZeroBlockDistinguisher_bounded 128)
  refine hadv.trans ?_
  calc
    Game.advantage (ProbComp.eval (prfRealGame id family B 128))
        (ProbComp.eval (prfIdealGame id id B 128)) +
      Game.advantage (ProbComp.eval (prfRealGame id family C 128))
        (ProbComp.eval (prfIdealGame id id C 128)) +
      ((1 : ℕ) : ℝ≥0) ^ 2 * (((4 : ℕ) : ℝ≥0) + 1) ^ 2 / 2 ^ 128 +
      ((1 : ℕ).choose 2 : ℝ≥0) / 2 ^ 128
    _ ≤ (1 : ℝ≥0) / 2 ^ 80 + (1 : ℝ≥0) / 2 ^ 80 +
        ((1 : ℕ) : ℝ≥0) ^ 2 * (((4 : ℕ) : ℝ≥0) + 1) ^ 2 / 2 ^ 128 +
        ((1 : ℕ).choose 2 : ℝ≥0) / 2 ^ 128 := by
      gcongr
      · exact hprf B (by simpa using hBq)
      · exact hprf C (by simpa using hCq)
    _ ≤ (1 : ℝ≥0) / 2 ^ 78 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num [Nat.choose_two_right]

/-! ### 3. Zero-level and threshold boundary checks (`CBCMAC.Concrete`) -/

private theorem cbcmac_zeroLevel_zeroCap_check
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries (fun n _ => if n = 0 then (0 : ℝ≥0) else 1)) :
    (Game.advantage
        (ProbComp.eval (prfRealGame (fun m => 0 * m) (cbcMacFamily family)
          oneZeroBlockDistinguisher 0))
        (ProbComp.eval (prfIdealGame (fun m => 0 * m) id oneZeroBlockDistinguisher 0)) = 0) ∧
    (Game.IndistinguishableWithin
      (fun adversary n =>
        ProbComp.eval (prfRealGame (fun m => (if m = 0 then 0 else 4) * m)
          (cbcMacFamily family) adversary n))
      (fun adversary n =>
        ProbComp.eval (prfIdealGame (fun m => (if m = 0 then 0 else 4) * m) id adversary n))
      Game.WithinQueries
      (fun n q => (if n = 0 then (0 : ℝ≥0) else 1) +
        (q : ℝ≥0) ^ 2 * ((if n = 0 then 0 else 4 : ℕ) : ℝ≥0) ^ 2 / (2 * 2 ^ n))) ∧
    (Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval ((cbcFixedBlockMAC (fun m => if m = 0 then 0 else 4)
          (by polytime) family hpoly).sufCmaGame adversary n))
      Game.WithinQueries
      (fun n q => (if n = 0 then (0 : ℝ≥0) else 1) +
        ((q : ℝ≥0) + 1) ^ 2 * ((if n = 0 then 0 else 4 : ℕ) : ℝ≥0) ^ 2 / (2 * 2 ^ n) +
          (1 : ℝ≥0) / 2 ^ n)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := advantage_cbcMac_fixedBlock_le hlen (fun _ => 0) oneZeroBlockDistinguisher
      (fun hn => (Nat.ne_of_gt hn rfl).elim) (oneZeroBlockDistinguisher_bounded 0)
    have h0 := hprf 0 0 _ (isQueryBounded_cbcMacToPrfDistinguisher (fun _ => 0) _
      (isQueryBounded_restrictLengthDistinguisher (fun m => 0 * m) oneZeroBlockDistinguisher
        (oneZeroBlockDistinguisher_bounded 0)))
    simp only [↓reduceIte, nonpos_iff_eq_zero] at h0
    have hz : ((1 : ℕ) : ℝ≥0) ^ 2 * ((0 : ℕ) : ℝ≥0) ^ 2 / (2 * 2 ^ 0) = 0 := by norm_num
    rw [h0, hz, add_zero] at h
    simpa only [zero_mul] using nonpos_iff_eq_zero.mp h
  · refine cbcMac_fixedBlock_indistinguishableWithin_of_reduction_within hlen
      (fun m => if m = 0 then 0 else 4) (fun _ hn => by simp [hn.ne']) hprf
      (fun _ r => r * 4) (fun _ r => r) (fun _ _ _ h => h) ?_
    intro n r A hA
    exact (isQueryBounded_cbcMacToPrfDistinguisher (fun m => if m = 0 then 0 else 4) _
      (isQueryBounded_restrictLengthDistinguisher _ A hA)).mono
      (Nat.mul_le_mul_left _ (by split_ifs <;> omega))
  · refine cbcFixedBlockMAC_sufCma_succWithin_of_reduction_within
      (fun m => if m = 0 then 0 else 4) (by polytime) (fun _ hn => by simp [hn.ne'])
      hpoly hlen hprf (fun _ r => (r + 1) * 4) (fun _ r => r) (fun _ _ _ h => h) ?_
    intro n r F hF
    exact (isQueryBounded_cbcFixedBlockMacToPrfDistinguisher _ F hF).mono
      (Nat.mul_le_mul_left _ (by split_ifs <;> omega))

private theorem lengthPrependedCbcMac_threshold_zeroQuery
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (fun n q B => n = 4 ∧ q = 0 ∧ (B 4 []).IsQueryBounded 0)
      (fun _ _ => (1 : ℝ≥0) / 4))
    (adversary : OracleDistinguisher) (hq : (adversary 4 []).IsQueryBounded 0) :
    Game.advantage
        (ProbComp.eval
          (prfRealGameOn (lpBlockValid (fun _ => 16)) (lengthPrependedCbcMacFamily family)
            adversary 4))
        (ProbComp.eval (prfIdealGameOn (lpBlockValid (fun _ => 16)) id adversary 4)) ≤
      (1 : ℝ≥0) / 4 := by
  have h := lengthPrependedCbcMac_indistinguishableWithin_of_reduction_within hlen (fun _ => 16)
    (TargetWithin := fun n q A => n = 4 ∧ q = 0 ∧ (A 4 []).IsQueryBounded 0)
    hprf (fun _ r => r) (fun _ r => r) (by rintro n r A ⟨rfl, rfl, hA⟩; exact hA)
    (by
      rintro n r A ⟨rfl, rfl, hA⟩
      exact ⟨rfl, rfl, by
        simpa using isQueryBounded_lengthPrependedToPrfDistinguisher (fun _ => 16) A hA⟩)
    4 0 adversary ⟨rfl, rfl, hq⟩
  simpa only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_div, add_zero] using h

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
  not_succWithin_cbcMacFamily_queries length_xorFamily ⟨128, by decide, 2, by decide, by norm_num⟩

private theorem xorCbcMac_not_succWithin_arbitrary :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily xorFamily) adversary n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_succWithin_cbcMacFamily_of_within length_xorFamily ⟨1, le_rfl, (), trivial, by norm_num⟩

end CslibFrontierTests.Crypto.ConcreteLubyRackoffCBCMAC
