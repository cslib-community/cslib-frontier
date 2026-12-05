/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Crypto.Computational.LubyRackoff.Concrete
public import CslibFrontier.Crypto.Computational.CBCMAC.Concrete
public import CslibFrontier.Crypto.Computational.CMAC.Concrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.NormNum

/-!
# Checked Tests for Concrete Luby–Rackoff, CBC-MAC, and CMAC Security

Exercises `CslibFrontier.Crypto.Computational.LubyRackoff.Concrete`,
`CslibFrontier.Crypto.Computational.CBCMAC.Concrete`, and
`CslibFrontier.Crypto.Computational.CMAC.Concrete` through ordinary `module` imports:

1. Query-blowup preservation (`3 * q`, `4 * q`, `q * ℓ n`, `q * (L n + 1)`) and `q = 0` boundaries.
2. Concrete `128`-bit numerical advantage and forgery probability instantiations (`q = 2 ^ 32`).
3. Concrete `1`-query length-extension non-vacuity separating unmodified zero-IV CBC-MAC on
   variable-length `2`-block inputs from both `WithinQueries` and `WithinTimeAndQueries` bounds.
4. End-to-end asymptotic recovery (`PRP`, `StrongPRP`, `PrefixFreePseudorandomFunctionOn`,
   `MACSUFCMAOn`, `MACScheme.SUFCMA` / `EUFCMA`, and word-model `cmacRpfWord` indistinguishability)
   from concrete `(t, q, ε)` `WithinTimeAndQueries` PRF security.
-/

public section

namespace CslibFrontierTests.Crypto.ConcreteLubyRackoffCBCMAC

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Toy length-preserving family and query-budget boundary checks -/

/-- Minimal length-preserving XOR family for concrete non-vacuity and parameter instantiation. -/
def xorFamily (key query : List Bool) : List Bool := List.zipWith Bool.xor key query

theorem xorFamily_polyTime :
    ComputableInPolyTime (fun pair : List Bool × List Bool => xorFamily pair.1 pair.2)
      (encProd encBits encBits) encBits := by
  unfold xorFamily
  polytime

theorem length_xorFamily (key query : List Bool) (h : query.length = key.length) :
    (xorFamily key query).length = key.length := by
  simp [xorFamily, h]

/-- Trivial zero-query oracle distinguisher. -/
def zeroQueryDistinguisher : OracleDistinguisher := fun _ _ => pure false

/-- Single-query adaptive distinguisher querying `List.replicate n false`. -/
def oneZeroBlockDistinguisher : OracleDistinguisher := fun n _ =>
  (fun reply => reply.headD false) <$> ProbOracleComp.query ((), List.replicate n false)

theorem zeroQueryDistinguisher_bounded (n : ℕ) :
    (zeroQueryDistinguisher n []).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure false 0

theorem oneZeroBlockDistinguisher_bounded (n : ℕ) :
    (oneZeroBlockDistinguisher n []).IsQueryBounded 1 := by
  unfold oneZeroBlockDistinguisher
  simp only [ProbOracleComp.IsQueryBounded, OracleComp.isCostBounded_map_iff]
  exact ProbOracleComp.IsQueryBounded.query _

theorem queryBudgets_zero_preserved (n : ℕ) :
    (lubyRackoffAdversary zeroQueryDistinguisher n []).IsQueryBounded 0 ∧
      (cbcMacToPrfConcrete (fun _ => 4) zeroQueryDistinguisher n []).IsQueryBounded 0 ∧
      (lengthPrependedToPrfConcrete (fun _ => 8) zeroQueryDistinguisher n []).IsQueryBounded 0 ∧
      (restrictLengthConcrete (fun m => 4 * m) zeroQueryDistinguisher n []).IsQueryBounded 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using isQueryBounded_lubyRackoffAdversary (zeroQueryDistinguisher_bounded n)
  · simpa using isQueryBounded_cbcMacToPrfConcrete (fun _ => 4) _
      (zeroQueryDistinguisher_bounded n)
  · simpa using isQueryBounded_lengthPrependedToPrfConcrete (fun _ => 8) _
      (zeroQueryDistinguisher_bounded n)
  · exact isQueryBounded_restrictLengthConcrete (fun m => 4 * m) _
      (zeroQueryDistinguisher_bounded n)

theorem oneQuery_cbcMac_blowup (n : ℕ) :
    (cbcMacToPrfConcrete (fun _ => 4) oneZeroBlockDistinguisher n []).IsQueryBounded 4 ∧
      (lengthPrependedToPrfConcrete (fun _ => 8) oneZeroBlockDistinguisher n []).IsQueryBounded
        9 := by
  refine ⟨?_, ?_⟩
  · simpa using isQueryBounded_cbcMacToPrfConcrete (fun _ => 4) _
      (oneZeroBlockDistinguisher_bounded n)
  · simpa using isQueryBounded_lengthPrependedToPrfConcrete (fun _ => 8) _
      (oneZeroBlockDistinguisher_bounded n)

/-! ### 2. Concrete `128`-bit parameter instantiations -/

theorem lubyRackoff3_randomRounds_128bit_bound
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 32)) :
    Game.advantage
        (ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) 128))
        (ProbComp.eval (prpIdealGame (fun m => 2 * m) adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame_queries
    128 (2 ^ 32) adversary hq
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [Nat.choose_two_right]

theorem lubyRackoff4_strong_randomRounds_128bit_bound
    (adversary : StrongPRPDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 32)) :
    Game.advantage
        (ProbComp.eval (prfMultiIdealGame 4 (strongLubyRackoffAdversary adversary) 128))
        (ProbComp.eval (strongPRPIdealGame (fun m => 2 * m) adversary 128)) ≤
      (1 : ℝ≥0) / 2 ^ 60 := by
  have h := indistinguishableWithin_lubyRackoff4RandomRounds_strongPRPIdealGame_queries
    128 (2 ^ 32) adversary hq
  refine h.trans ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [Nat.choose_two_right]

theorem lubyRackoff3_randomRounds_zeroQueries
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded 0) :
    Game.advantage
        (ProbComp.eval (prfMultiIdealGame 3 (lubyRackoffAdversary adversary) 128))
        (ProbComp.eval (prpIdealGame (fun m => 2 * m) adversary 128)) = 0 := by
  have h := indistinguishableWithin_lubyRackoffRandomRounds_prpIdealGame_queries 128 0
    adversary hq
  simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, mul_zero, add_zero,
    nonpos_iff_eq_zero] at h
  exact h

theorem cbcMac_fixedBlock_128bit_prf_bound
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf)
    (adversary : OracleDistinguisher) (hq : (adversary 128 []).IsQueryBounded (2 ^ 32)) :
    Game.advantage
        (ProbComp.eval (prfRealGame (fun m => 4 * m) (cbcMacFamily family) adversary 128))
        (ProbComp.eval (prfIdealGame (fun m => 4 * m) id adversary 128)) ≤
      ε_prf 128 (4 * 2 ^ 32) + (1 : ℝ≥0) / 2 ^ 59 := by
  let ℓ : ℕ → ℕ := fun _ => 4
  have hin : (fun m => 4 * m) = (fun m => ℓ m * m) := funext fun _ => rfl
  rw [hin]
  have h := indistinguishableWithin_cbcMac_fixedBlock_queries hlen ℓ
    (fun _ => Nat.zero_lt_succ 3) hprf 128 (2 ^ 32) adversary hq
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at h
  refine h.trans ?_
  dsimp only [ℓ]
  rw [Nat.mul_comm (2 ^ 32) 4]
  refine add_le_add le_rfl ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

theorem cbcMac_fixedBlock_128bit_sufCma_bound
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf)
    (forger : Forger) (hq : (forger 128 []).IsQueryBounded (2 ^ 32)) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (fun m msg => msg.length == 4 * m) (cbcMacFamily family) forger 128)) ≤
      ε_prf 128 ((2 ^ 32 + 1) * 4) + (1 : ℝ≥0) / 2 ^ 58 := by
  have h := succWithin_cbcMac_fixedBlock_macSufCmaOn_queries hlen (fun _ => 4) (fun _ => by decide)
    hprf 128 (2 ^ 32) forger hq
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at h
  refine h.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

theorem lengthPrepended_cbcMac_128bit_sufCma_bound
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf)
    (forger : Forger) (hq : (forger 128 []).IsQueryBounded (2 ^ 32)) :
    Game.succProbability
        (ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 8))
            (lengthPrependedCbcMacFamily family) forger 128)) ≤
      ε_prf 128 ((2 ^ 32 + 1) * 9) + (1 : ℝ≥0) / 2 ^ 56 := by
  have h := succWithin_lengthPrependedCbcMac_macSufCmaOn_queries hlen (fun _ => 8) hprf 128 (2 ^ 32)
    forger hq
  have hL : (8 : ℕ) < 2 ^ 128 := by norm_num
  simp only [hL, ↓reduceIte] at h
  refine h.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num

theorem cmac_independentMasks_128bit_bound
    {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query : List Bool, query.length = key.length →
      (family key query).length = key.length)
    {ε_prf : ℕ → ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      Game.WithinQueries ε_prf)
    {A : OracleDistinguisher} (hA : IsOraclePPT (Operation := Unit) encBool A)
    (hq : (A 128 []).IsQueryBounded (2 ^ 32)) :
    Game.advantage
        (ProbComp.eval (randomizedPrecompositionRealGame
          (fun n => BitString.sampleList (n + n))
          (boundedBitWordValid id (fun _ => 4))
          cmacRpfWord (cbcMacFamily family) A 128))
        (ProbComp.eval
          (prfIdealGameOn (boundedBitWordValid id (fun _ => 4)) id A 128)) ≤
      2 * ε_prf 128 (2 ^ 32 * 5) + (1 : ℝ≥0) / 2 ^ 58 := by
  have h := indistinguishableWithin_cmacIndependentMasks_queries hlen (ComputableInPolyTime.const 4)
    hprf 128 (2 ^ 32) A ⟨hq, hA⟩
  dsimp only at h
  refine h.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  norm_num [Nat.choose_two_right]

/-! ### 3. Concrete non-vacuity separation (`cbcExtensionForger`) -/

theorem extensionForger_wins_xorCbcMac_128bit :
    (cbcExtensionForger 128 []).IsQueryBounded 1 ∧
      Game.succProbability
          (ProbComp.eval
            (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily xorFamily)
              cbcExtensionForger 128)) = 1 :=
  ⟨isQueryBounded_cbcExtensionForger 128,
    succProbability_cbcExtensionForger_eq_one length_xorFamily (by decide)⟩

theorem xorCbcMac_not_succWithin_half :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily xorFamily) adversary n))
      Game.WithinQueries (fun _ _ => (1 : ℝ≥0) / 2) :=
  not_succWithin_cbcMacFamily_queries length_xorFamily ⟨1, le_rfl, by norm_num⟩

theorem xorCbcMac_not_succWithin_timeAndQueries :
    ¬ Game.SuccWithin
      (fun adversary n =>
        ProbComp.eval
          (macSufCmaGameOn (lpBlockValid (fun _ => 2)) (cbcMacFamily xorFamily) adversary n))
      (Game.WithinTimeAndQueries (encProd encBits encBits))
      (fun n r => (r.2 : ℝ≥0) / 2 ^ n) :=
  not_succWithin_cbcMacFamily_withinTimeAndQueries length_xorFamily fun _ _ =>
    ⟨1, le_rfl, by norm_num⟩

/-! ### 4. Asymptotic recovery checks from `(t, q, ε)` PRF security -/

theorem asymptotic_suite_from_concrete_prf
    {family : List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε_prf : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGame id family B n))
      (fun B n => ProbComp.eval (prfIdealGame id id B n))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible (fun n => ε_prf n (T n, Q n))) :
    (lubyRackoffCipher family hpoly hlen).PRP ∧
      (lubyRackoff4Cipher family hpoly hlen).StrongPRP ∧
      PrefixFreePseudorandomFunctionOn (cbcBlockValid (fun _ => 4)) id (cbcMacFamily family) ∧
      PseudorandomFunctionOver (fun n => 4 * n) id (cbcMacFamily family) ∧
      PseudorandomFunctionOn (lpBlockValid (fun _ => 8)) id
        (lengthPrependedCbcMacFamily family) ∧
      MACSUFCMAOn (lpBlockValid (fun _ => 8)) (lengthPrependedCbcMacFamily family) ∧
      (cbcFixedBlockMAC (fun _ => 4) (ComputableInPolyTime.const 4) family hpoly).EUFCMA ∧
      (lengthPrependedBlockMAC (fun _ => 8) (ComputableInPolyTime.const 8) family hpoly).EUFCMA ∧
      Game.Indistinguishable
        (fun A n => ProbComp.eval (randomizedPrecompositionRealGame
          (fun n => BitString.sampleList (n + n))
          (boundedBitWordValid id (fun _ => 4))
          cmacRpfWord (cbcMacFamily family) A n))
        (fun A n => ProbComp.eval
          (prfIdealGameOn (boundedBitWordValid id (fun _ => 4)) id A n))
        (IsOraclePPT (Operation := Unit) encBool) := by
  have h1 := prp_lubyRackoffCipher_of_withinTimeAndQueries hpoly hlen hprf hneg
  have h2 := strongPRP_lubyRackoff4Cipher_of_withinTimeAndQueries hpoly hlen hprf hneg
  have h3 := prefixFreePRF_cbcMac_of_withinTimeAndQueries hpoly hlen
    (ComputableInPolyTime.const 4) hprf hneg
  have h4 := prfOver_cbcMac_of_withinTimeAndQueries hpoly hlen (ComputableInPolyTime.const 4)
    (fun _ => by decide) hprf hneg
  have h5 := prfOn_lengthPrependedCbcMac_of_withinTimeAndQueries hpoly hlen
    (ComputableInPolyTime.const 8) hprf hneg
  have h6 := macSufCmaOn_lengthPrependedCbcMac_of_withinTimeAndQueries hpoly hlen
    (ComputableInPolyTime.const 8) hprf hneg
  have h7 := eufCma_cbcFixedBlockMAC_of_withinTimeAndQueries hpoly hlen
    (ComputableInPolyTime.const 4) (fun _ => by decide) hprf hneg
  have h8 := eufCma_lengthPrependedBlockMAC_of_withinTimeAndQueries hpoly hlen
    (ComputableInPolyTime.const 8) hprf hneg
  have h9 := cmacIndependentMasks_word_indistinguishable_of_withinTimeAndQueries hpoly hlen
    (ComputableInPolyTime.const 4) hprf hneg
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end CslibFrontierTests.Crypto.ConcreteLubyRackoffCBCMAC
