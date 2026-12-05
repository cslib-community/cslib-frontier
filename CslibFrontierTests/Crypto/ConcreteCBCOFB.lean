/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module

import CslibFrontier.Crypto.Computational.Encryption.CBCMode.Concrete
import CslibFrontier.Crypto.Computational.Encryption.OFBMode.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PPT

/-!
# Tests for concrete `(t, q, ε)` security of CBC and OFB modes

Tests concrete resource formulas, 128-bit concrete advantage bounds, boundary cases, asymptotic
recovery via `indcpa_cbcEncrypt_of_concrete` and `indcpa_ofbWordEncrypt_of_concrete`, and
non-vacuous `WithinTimeAndQueries` refutations for both CBC and OFB modes.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteCBCOFB

open Cslib Cslib.Crypto Cslib.Crypto.Game Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete numerical bounds and boundary checks -/

example : ivModeReductionQueries 10 1024 128 = 80 := by decide

example (t w : ℕ) : ivModeReductionQueries 0 t w = 0 := by
  simp [ivModeReductionQueries]

example (q w : ℕ) : ivModeReductionQueries q 0 w = 0 := by
  simp [ivModeReductionQueries]

example (cH dH cW dW n : ℕ) :
    ivModeReductionTime cH dH cW dW n (0, 0) =
      (2 * (cW * (n + 1) ^ dW) + 4) + (6 * n + 5 * (cW * (n + 1) ^ dW) + 15) := by
  simp [ivModeReductionTime]

/-- 128-bit concrete CBC collision term at `q = 2^20`, `t = 2^24` is below `2⁻¹ ^ 38`. -/
example :
    4 * ((((2 ^ 20 * 2 ^ 24 : ℕ).choose 2 : ℝ≥0) / (2 : ℝ≥0) ^ 128)) < (2 : ℝ≥0)⁻¹ ^ 38 := by
  norm_num [Nat.choose_two_right]

/-- 128-bit concrete OFB chain-collision term at `q = 2^20`, `t = 2^24` is below `2⁻¹ ^ 37`. -/
example :
    2 * (((2 ^ 20 : ℕ) : ℝ≥0) * (2 ^ 24 : ℕ)) *
        (((2 ^ 20 : ℕ) : ℝ≥0) * (2 ^ 24 : ℕ) + (2 ^ 24 : ℕ)) / (2 : ℝ≥0) ^ 128 <
      (2 : ℝ≥0)⁻¹ ^ 37 := by
  norm_num

example (cH dH cW dW : ℕ) :
    PolynomiallyBounded fun n =>
      ivModeReductionTime cH dH cW dW n (n ^ 2, 4 * n) :=
  polynomiallyBounded_ivModeReductionTime cH dH cW dW
    (PolynomiallyBounded.id.pow 2) ((PolynomiallyBounded.const 4).mul .id)

/-! ### Non-vacuous `WithinTimeAndQueries` refutations for CBC and OFB -/

private def oneBitIdCipher : BlockCipher where
  keyLen := id
  blockLen := fun _ => 1
  keyLen_polyTime := ComputableInPolyTime.id'
  blockLen_polyTime := ComputableInPolyTime.const 1
  encrypt _ _ block := block
  decrypt _ _ block := block
  encrypt_polyTime := ComputableInPolyTime.snd' (.snd _ _)
  decrypt_polyTime := ComputableInPolyTime.snd' (.snd _ _)
  length_encrypt _ _ _ _ hblock := hblock
  length_decrypt _ _ _ _ hblock := hblock
  decrypt_encrypt _ _ _ _ _ := rfl
  encrypt_decrypt _ _ _ _ _ := rfl

private def oneBitBreaker : OracleDistinguisher :=
  fun _ _ =>
    (fun ct => ct.foldl Bool.xor false) <$>
      (List.take 2 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), delimit [false] ++ [true]))

private theorem isOraclePPT_oneBitBreaker : IsOraclePPT encBool oneBitBreaker := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun _ : ℕ × List Bool => List.take 2 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), delimit [false] ++ [true])) :=
    IsOraclePPTOn.query_take () (ComputableInPolyTime.const _) (ComputableInPolyTime.const 2)
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => p.2.foldl Bool.xor false)
      (encProd (encProd encUnary encBits) encBits) encBool :=
    ComputableInPolyTime.bitsFoldlWithInput Bool.xor (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.const false)
  exact hq.map_with (f := fun _ ct => ct.foldl Bool.xor false) hfold

private theorem oneBitBreaker_within_one_query :
    ∃ t : ℕ, WithinTimeAndQueries encBool 1 (t, 1) oneBitBreaker := by
  obtain ⟨T₀, _, _, _, hcomp, _⟩ :=
    isOraclePPT_iff_exists_polyBounded_computesOracleInTimeAndQueries.mp isOraclePPT_oneBitBreaker
  refine ⟨T₀ 1 0, withinOracleTime_iff.mpr ⟨T₀, le_rfl, hcomp⟩, ?_⟩
  exact isQueryBounded_map_word _
    (isQueryBounded_map_word _ (ProbOracleComp.IsQueryBounded.query _))

private theorem oneBitIdCipher_cbc_eval (bit : Bool) :
    ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (oneBitIdCipher.blockLen m))
      (fun m => BitString.sampleList (oneBitIdCipher.keyLen m))
      oneBitIdCipher.cbcEncrypt oneBitBreaker bit 1) = PMF.pure bit := by
  have hvalid : blockPairValid 1 [false] [true] = true := by decide
  rw [← PMF.map_id (ProbComp.eval _), Cslib.Probability.PMF.map_eq_pure_iff]
  intro y hy
  simp only [symmetricCPAGameOn, symmetricCPAReplyOn, oneBitBreaker, oneBitIdCipher,
    BlockCipher.cbcEncrypt, ivModeEncrypt, hvalid, ↓reduceIte, undelimit_delimit_append,
    dropDelimited_delimit_append, ProbOracleComp.run_map, ProbOracleComp.run_query,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.map_comp, Function.comp_def, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pure_iff] at hy
  rcases hy with ⟨k, _, _, ⟨iv, hiv, rfl⟩, rfl⟩
  have hivLen : iv.length = 1 := BitString.length_of_mem_support_uniformList hiv
  rcases iv with _ | ⟨b, _ | _⟩
  · simp at hivLen
  · cases bit <;> cases b <;>
      simp [cbcWordBody, BitString.listRows, BitString.listRow, List.take_of_length_le]
  · simp at hivLen

/-- Non-vacuity: `oneBitIdCipher` in CBC mode is broken with concrete advantage `1` inside
`WithinTimeAndQueries encBool`. -/
example :
    ¬ IndistinguishableWithin
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn
        (fun m => blockPairValid (oneBitIdCipher.blockLen m))
        (fun m => BitString.sampleList (oneBitIdCipher.keyLen m))
        oneBitIdCipher.cbcEncrypt adversary false n))
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn
        (fun m => blockPairValid (oneBitIdCipher.blockLen m))
        (fun m => BitString.sampleList (oneBitIdCipher.keyLen m))
        oneBitIdCipher.cbcEncrypt adversary true n))
      (WithinTimeAndQueries encBool) (fun _ _ => 1 / 2) := by
  intro h
  obtain ⟨t, hw⟩ := oneBitBreaker_within_one_query
  have hadv := h 1 (t, 1) oneBitBreaker hw
  dsimp only at hadv
  rw [oneBitIdCipher_cbc_eval false, oneBitIdCipher_cbc_eval true,
    Game.advantage_comm, Game.advantage_pure_false] at hadv
  simp [Game.succProbability] at hadv

private theorem idFamily_ofb_eval (bit : Bool) :
    ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
      (ofbWordEncrypt fun _ q => q) oneBitBreaker bit 1) = PMF.pure bit := by
  have hvalid : blockPairValid 1 [false] [true] = true := by decide
  rw [← PMF.map_id (ProbComp.eval _), Cslib.Probability.PMF.map_eq_pure_iff]
  intro y hy
  rw [ofbWordEncrypt_eq] at hy
  simp only [symmetricCPAGameOn, symmetricCPAReplyOn, oneBitBreaker, ivStreamEncrypt,
    ivModeEncrypt, hvalid, ↓reduceIte, undelimit_delimit_append, dropDelimited_delimit_append,
    ProbOracleComp.run_map, ProbOracleComp.run_query, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.map_comp, Function.comp_def,
    PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hy
  rcases hy with ⟨k, _, _, ⟨iv, hiv, rfl⟩, rfl⟩
  have hivLen : iv.length = 1 := BitString.length_of_mem_support_uniformList hiv
  rcases iv with _ | ⟨b, _ | _⟩
  · simp at hivLen
  · cases bit <;> cases b <;>
      simp [ofbWordKeystream, ofbWordStep, List.take_of_length_le]
  · simp at hivLen

/-- Non-vacuity: OFB mode with the identity family `fun _ q => q` is broken with concrete
advantage `1` inside `WithinTimeAndQueries encBool`. -/
example :
    ¬ IndistinguishableWithin
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt fun _ q => q) adversary false n))
      (fun adversary n => ProbComp.eval (symmetricCPAGameOn blockPairValid BitString.sampleList
        (ofbWordEncrypt fun _ q => q) adversary true n))
      (WithinTimeAndQueries encBool) (fun _ _ => 1 / 2) := by
  intro h
  obtain ⟨t, hw⟩ := oneBitBreaker_within_one_query
  have hadv := h 1 (t, 1) oneBitBreaker hw
  dsimp only at hadv
  rw [idFamily_ofb_eval false, idFamily_ofb_eval true,
    Game.advantage_comm, Game.advantage_pure_false] at hadv
  simp [Game.succProbability] at hadv

/-! ### Reduction & asymptotic-recovery sanity checks -/

example (E : BlockCipher) {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hprp : IndistinguishableWithin
      (fun adversary n => ProbComp.eval (E.prpRealGame adversary n))
      (fun adversary n => ProbComp.eval (prpIdealGame E.blockLen adversary n))
      (WithinTimeAndQueries encBool) ε)
    (hneg_prp : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n))
    (hneg_blk : Negligible fun n => ((2 : ℝ≥0) ^ E.blockLen n)⁻¹) :
    SymmetricINDCPAOn (fun n => blockPairValid (E.blockLen n))
      (fun n => BitString.sampleList (E.keyLen n)) E.cbcEncrypt :=
  BlockCipher.PRP.indcpa_cbcEncrypt_of_concrete hprp hneg_prp hneg_blk

example {family : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {ε : ℕ → ℕ × ℕ → ℝ≥0}
    (hprf : IndistinguishableWithin
      (fun adversary n => ProbComp.eval (prfRealGame id family adversary n))
      (fun adversary n => ProbComp.eval (prfIdealGame id id adversary n))
      (WithinTimeAndQueries encBool) ε)
    (hneg : ∀ T Q : ℕ → ℕ, PolynomiallyBounded T → PolynomiallyBounded Q →
      Negligible fun n => ε n (T n, Q n)) :
    SymmetricINDCPAOn blockPairValid BitString.sampleList (ofbWordEncrypt family) :=
  PseudorandomFunction.indcpa_ofbWordEncrypt_of_concrete hlen hprf hneg

end CslibFrontierTests.Crypto.ConcreteCBCOFB
