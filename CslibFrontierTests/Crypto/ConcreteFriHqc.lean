/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Protocols.FRI.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontierTests.Crypto.FRIJohnson
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Checked Concrete `(t, q, ε)` Security Tests for BCS, FRI, and Batched FRI

Exercises every concrete security definition, budget structure, soundness wrapper, and asymptotic
family recovery theorem in:

* `CslibFrontier.Crypto.Protocols.BCS.Concrete` (`BCSBudget`, `BCSProverVerifierBudget`,
  `BCSWithinCost`, `BCSWithinProverVerifierCost`, `bcsROMErrorNN`, instantiated directly on
  concrete query-making Goldilocks provers under both combined `BCSBudget` and split
  prover/verifier `BCSProverVerifierBudget`).
* `CslibFrontier.Crypto.Protocols.FRI.Concrete` (unique-decoding and beyond-unique Johnson FRI
  over Goldilocks `2 ^ 64 - 2 ^ 32 + 1` at `d = 6, m = 3, kFinal = 2, q = 14` with `e = 24` /
  `e = 26, mJ = 10` for `iopInteractiveGame`, single-word `bcsSoundnessGame` `< 1 / 100` &
  `< 1 / 10`, batched `friBatchIOP` BCS-ROM soundness `< 1 / 100`, an `n`-indexed Goldilocks
  family `q n = n + 14` via `friIOP_family_interactiveGame_succWithin_of_johnson`, and `n`-indexed
  asymptotic `Game.Indistinguishable` recovery over `GaloisField 17 (n + 1)` via
  `friIOP_family_indistinguishable_of_johnson` and `friBCS_family_indistinguishable_of_johnson`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFriHqc

open Cslib Cslib.Code Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.FRI
open Cslib.OracleComp Cslib.Probability
open CslibFrontierTests.Crypto.FRIJohnson
open scoped BigOperators ENNReal NNReal

/-! ### 1. Goldilocks FRI, BCS, and Batched FRI concrete `Game.SuccWithin` tests -/

section FRIConcreteTests

private theorem goldilocks_8_pow_32 : ((8 : ZMod goldilocksP) ^ (2 ^ 5)) = -1 := by
  have h1 : (8 : ZMod goldilocksP) ^ (2 ^ 5) = ((2 ^ 96 : ℕ) : ZMod goldilocksP) := by
    push_cast
    ring
  have h2 : ((2 ^ 96 + 1 : ℕ) : ZMod goldilocksP) = 0 := by
    rw [show (2 ^ 96 + 1 : ℕ) = (2 ^ 32 + 1) * goldilocksP by norm_num [goldilocksP],
      Nat.cast_mul, ZMod.natCast_self, mul_zero]
  rw [h1, eq_neg_iff_add_eq_zero]
  exact_mod_cast h2

/-- Concrete Goldilocks FRI parameters (`d = 6, m = 3, kFinal = 2, q = 14`), strictly beyond
unique decoding at `e = 26` (`2 * 26 + 16 = 68 > 64`). -/
private def paramsGoldilocks : FRIParams (ZMod goldilocksP) where
  d := 6
  m := 3
  kFinal := 2
  q := 14
  g := 1
  ω := 8
  hm := by decide
  hkPos := by decide
  hkLe := by decide
  hg := by decide
  h2 := by decide
  hω := isPrimitiveRoot_two_pow_of_neg_one (by decide) (by decide) goldilocks_8_pow_32

private def farWordGoldilocks : OracleTable paramsGoldilocks.d (ZMod goldilocksP) :=
  fun idx => (paramsGoldilocks.eval 0 idx) ^ paramsGoldilocks.dim 0

private theorem farWordGoldilocks_not_mem :
    farWordGoldilocks ∉ paramsGoldilocks.proximityLang 26 :=
  monomial_far_not_mem_proximityLang paramsGoldilocks (by decide)

private theorem goldilocks_e26_johnson :
    (26 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ) ≤
      1 - Real.sqrt ((paramsGoldilocks.dim 0 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ)) -
        Real.sqrt ((paramsGoldilocks.dim 0 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ)) /
          (2 * (10 : ℝ)) := by
  have hsqrt :
      Real.sqrt ((paramsGoldilocks.dim 0 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ)) = 1 / 2 := by
    have hrat :
        ((paramsGoldilocks.dim 0 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ)) = (1 / 2 : ℝ) ^ 2 := by
      norm_num [paramsGoldilocks, FRIParams.dim]
    rw [hrat, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num [paramsGoldilocks]

/-- Johnson-regime `friIOP_interactiveGame_succWithin_of_johnson` over Goldilocks (`e = 26`,
`mJ = 10`) yields an explicit `Game.SuccWithin` bound `< 1 / 140`. -/
private theorem friGoldilocks_interactive_succWithin_lt :
    ∃ ε : ℝ≥0, ε < 1 / 140 ∧
      Game.SuccWithin (fun P _ => iopInteractiveGame (friIOP paramsGoldilocks)
          farWordGoldilocks P)
        (fun _ (_ : Unit) _ => True) (fun _ _ => ε) := by
  refine ⟨Real.toNNReal (friJohnsonCommitError paramsGoldilocks 10) +
      (((2 ^ paramsGoldilocks.d - 26 - 1 : ℕ) : ℝ≥0) / 2 ^ paramsGoldilocks.d) ^
        paramsGoldilocks.q, ?_,
    friIOP_interactiveGame_succWithin_of_johnson paramsGoldilocks (e := 26) (mJ := 10)
      (by decide) goldilocks_e26_johnson farWordGoldilocks_not_mem _⟩
  have h1 : Real.toNNReal (friJohnsonCommitError paramsGoldilocks 10) ≤ (1 : ℝ≥0) / 10 ^ 4 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    refine max_le ?_ (by norm_num)
    simp only [friJohnsonCommitError, ZMod.card, paramsGoldilocks, FRIParams.dim, goldilocksP]
    norm_num
  have h2 : (((2 ^ paramsGoldilocks.d - 26 - 1 : ℕ) : ℝ≥0) / 2 ^ paramsGoldilocks.d) ^
      paramsGoldilocks.q < (1 : ℝ≥0) / 150 := by
    norm_num [paramsGoldilocks]
  exact (add_lt_add_of_le_of_lt h1 h2).trans (by norm_num)

private theorem goldilocksCheater_withinCost (σ : ℕ) :
    BCSWithinCost (friIOP paramsGoldilocks) (encZMod (p := goldilocksP))
      (paramsGoldilocks.proximityLang 26) σ ⟨2, 1100⟩
      (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) :=
  ⟨isCostBounded_FS_mkAcceptingCheater paramsGoldilocks farWordGoldilocks,
    isCostBounded_soundnessProg_mkAcceptingCheater paramsGoldilocks (encZMod (p := goldilocksP)) 26
      farWordGoldilocks (by decide)⟩

private theorem goldilocksCheater_withinCost_unique (σ : ℕ) :
    BCSWithinCost (friIOP paramsGoldilocks) (encZMod (p := goldilocksP))
      (paramsGoldilocks.proximityLang 24) σ ⟨2, 1100⟩
      (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) :=
  ⟨isCostBounded_FS_mkAcceptingCheater paramsGoldilocks farWordGoldilocks,
    isCostBounded_soundnessProg_mkAcceptingCheater paramsGoldilocks (encZMod (p := goldilocksP)) 24
      farWordGoldilocks (by decide)⟩

private theorem goldilocksCheater_pvCost (σ : ℕ) :
    BCSWithinProverVerifierCost σ ⟨2, 2, paramsGoldilocks.d⟩
      (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) :=
  ⟨isCostBounded_FS_mkAcceptingCheater paramsGoldilocks farWordGoldilocks,
    isCostBounded_MT_mkAcceptingCheater paramsGoldilocks farWordGoldilocks,
    mkAcceptingCheater_openings_le paramsGoldilocks farWordGoldilocks⟩

private theorem friGoldilocks_rbrError_le :
    (friRBRError paramsGoldilocks 26 (friJohnsonCommitBound paramsGoldilocks 10)).toNNReal ≤
      (1 : ℝ≥0) / 1500 := by
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq
    (ENNReal.toNNReal_coe ((1 : ℝ≥0) / 1500))
  rw [friRBRError, friSmoothRBRError]
  refine max_le ?_ ?_
  · have hnn : ((((friJohnsonCommitBound paramsGoldilocks 10 : ℕ) : ℝ≥0) /
        (Fintype.card (ZMod goldilocksP) : ℝ≥0)) : ℝ≥0) ≤ 1 / 1500 := by
      rw [← NNReal.coe_le_coe]
      simp only [friJohnsonCommitBound, paramsGoldilocks, FRIParams.dim, ZMod.card, goldilocksP]
      norm_num
    simpa only [ENNReal.coe_div (by simp [ZMod.card, goldilocksP] :
        (Fintype.card (ZMod goldilocksP) : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (1500 : ℝ≥0) ≠ 0),
      ENNReal.coe_natCast, ENNReal.coe_one, ENNReal.coe_ofNat] using
      ENNReal.coe_le_coe.mpr hnn
  · have hnn : (((37 : ℝ≥0) / 64) ^ 14 : ℝ≥0) ≤ 1 / 1500 := by
      rw [← NNReal.coe_le_coe]
      norm_num
    simpa only [paramsGoldilocks, ENNReal.coe_pow,
      ENNReal.coe_div (by norm_num : (64 : ℝ≥0) ≠ 0),
      ENNReal.coe_div (by norm_num : (1500 : ℝ≥0) ≠ 0),
      ENNReal.coe_one, ENNReal.coe_ofNat,
      (by norm_num : ((2 ^ 6 - 26 - 1 : ℕ) : ℝ≥0∞) = 37),
      (by norm_num : (2 : ℝ≥0∞) ^ 6 = 64)] using ENNReal.coe_le_coe.mpr hnn

private theorem inv_card_friChalGoldilocks_le :
    (1 : ℝ≥0) / Fintype.card (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q) ≤
      (1 : ℝ≥0) / 10 ^ 10 := by
  have hcard : 10 ^ 10 ≤ Fintype.card
      (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q) := by
    rw [card_friChal, ZMod.card]
    norm_num [paramsGoldilocks, goldilocksP]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by exact_mod_cast hcard : ((10 : ℝ≥0) ^ 10 : ℝ≥0) ≤ _)

private theorem bcsROMErrorNN_mono {r cardChal : ℕ} {err₁ err₂ inv₂ : ℝ≥0}
    (herr : err₁ ≤ err₂) (hinv : (1 : ℝ≥0) / cardChal ≤ inv₂) (t_FS Q_MT σ : ℕ) :
    bcsROMErrorNN r err₁ cardChal t_FS Q_MT σ ≤
      ((t_FS + r : ℕ) : ℝ≥0) * (err₂ + ((t_FS + r : ℕ) : ℝ≥0) * inv₂) +
        (Q_MT : ℝ≥0) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ σ)) := by
  unfold bcsROMErrorNN
  gcongr

/-- Concrete `BCSWithinCost` and `friBCS_romSoundness_succWithin_of_johnson` bound `< 1 / 100`
for `mkAcceptingCheater paramsGoldilocks farWordGoldilocks` at `tFS = 2, qMT = 1100, σ = 32`. -/
private theorem friGoldilocks_bcsWithinCost_lt :
    bcsSoundnessGame (friIOP paramsGoldilocks) (encZMod (p := goldilocksP))
      (paramsGoldilocks.proximityLang 26) (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) 32
      true < 1 / 100 := by
  have hs := friBCS_romSoundness_succWithin_of_johnson paramsGoldilocks (e := 26) (mJ := 10)
    (by decide) goldilocks_e26_johnson (leftInverse_decZMod_encZMod goldilocksP)
    32 ⟨2, 1100⟩ (mkAcceptingCheater paramsGoldilocks farWordGoldilocks)
    (goldilocksCheater_withinCost 32)
  have hlt : bcsROMErrorNN (paramsGoldilocks.m + 1)
      ((friRBRError paramsGoldilocks 26 (friJohnsonCommitBound paramsGoldilocks 10)).toNNReal)
      (Fintype.card (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q))
      2 1100 32 < 1 / 100 := by
    refine (bcsROMErrorNN_mono friGoldilocks_rbrError_le inv_card_friChalGoldilocks_le 2 1100
      32).trans_lt ?_
    rw [← NNReal.coe_lt_coe]
    norm_num [paramsGoldilocks]
  have hprob := hs.trans_lt hlt
  have hcoe : (Game.succProbability (bcsSoundnessGame (friIOP paramsGoldilocks)
      (encZMod (p := goldilocksP)) (paramsGoldilocks.proximityLang 26)
      (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) 32) : ℝ≥0∞) <
      ((1 : ℝ≥0) / 100 : ℝ≥0) := ENNReal.coe_lt_coe.mpr hprob
  simpa only [Game.succProbability, PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_div (by norm_num : (100 : ℝ≥0) ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat] using hcoe

/-- Concrete `BCSWithinCost` and `friBCS_romSoundness_succWithin_of_unique` bound `< 1 / 100`
for `mkAcceptingCheater paramsGoldilocks farWordGoldilocks` at `e = 24, tFS = 2, qMT = 1100,
σ = 32`. -/
private theorem friGoldilocks_unique_bcsWithinCost_lt :
    bcsSoundnessGame (friIOP paramsGoldilocks) (encZMod (p := goldilocksP))
      (paramsGoldilocks.proximityLang 24) (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) 32
      true < 1 / 100 := by
  have hs := friBCS_romSoundness_succWithin_of_unique paramsGoldilocks (e := 24) (by decide)
    (leftInverse_decZMod_encZMod goldilocksP) 32 ⟨2, 1100⟩
    (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) (goldilocksCheater_withinCost_unique 32)
  have hrbr : (friRBRError paramsGoldilocks 24 (2 ^ (paramsGoldilocks.d - 1))).toNNReal ≤
      (1 : ℝ≥0) / 900 := by
    refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq
      (ENNReal.toNNReal_coe ((1 : ℝ≥0) / 900))
    rw [friRBRError, friSmoothRBRError]
    refine max_le ?_ ?_
    · have hnn : (((2 ^ (paramsGoldilocks.d - 1) : ℕ) : ℝ≥0) /
          (Fintype.card (ZMod goldilocksP) : ℝ≥0)) ≤ 1 / 900 := by
        rw [← NNReal.coe_le_coe]
        simp only [paramsGoldilocks, ZMod.card, goldilocksP]
        norm_num
      simpa only [ENNReal.coe_div (by simp [ZMod.card, goldilocksP] :
          (Fintype.card (ZMod goldilocksP) : ℝ≥0) ≠ 0),
        ENNReal.coe_div (by norm_num : (900 : ℝ≥0) ≠ 0),
        ENNReal.coe_natCast, ENNReal.coe_one, ENNReal.coe_ofNat] using
        ENNReal.coe_le_coe.mpr hnn
    · have hnn : (((39 : ℝ≥0) / 64) ^ 14 : ℝ≥0) ≤ 1 / 900 := by
        rw [← NNReal.coe_le_coe]
        norm_num
      simpa only [paramsGoldilocks, ENNReal.coe_pow,
        ENNReal.coe_div (by norm_num : (64 : ℝ≥0) ≠ 0),
        ENNReal.coe_div (by norm_num : (900 : ℝ≥0) ≠ 0),
        ENNReal.coe_one, ENNReal.coe_ofNat,
        (by norm_num : ((2 ^ 6 - 24 - 1 : ℕ) : ℝ≥0∞) = 39),
        (by norm_num : (2 : ℝ≥0∞) ^ 6 = 64)] using ENNReal.coe_le_coe.mpr hnn
  have hlt : bcsROMErrorNN (paramsGoldilocks.m + 1)
      ((friRBRError paramsGoldilocks 24 (2 ^ (paramsGoldilocks.d - 1))).toNNReal)
      (Fintype.card (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q))
      2 1100 32 < 1 / 100 := by
    refine (bcsROMErrorNN_mono hrbr inv_card_friChalGoldilocks_le 2 1100 32).trans_lt ?_
    rw [← NNReal.coe_lt_coe]
    norm_num [paramsGoldilocks]
  have hprob := hs.trans_lt hlt
  have hcoe : (Game.succProbability (bcsSoundnessGame (friIOP paramsGoldilocks)
      (encZMod (p := goldilocksP)) (paramsGoldilocks.proximityLang 24)
      (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) 32) : ℝ≥0∞) <
      ((1 : ℝ≥0) / 100 : ℝ≥0) := ENNReal.coe_lt_coe.mpr hprob
  simpa only [Game.succProbability, PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_div (by norm_num : (100 : ℝ≥0) ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat] using hcoe

/-- Concrete `BCSWithinProverVerifierCost` and
`friBCS_romSoundness_prover_verifier_succWithin_of_johnson` bound `< 1 / 10` for
`mkAcceptingCheater paramsGoldilocks farWordGoldilocks` at `tFS = 2, tMT = 2, pathLen = 6,
σ = 26`. -/
private theorem friGoldilocks_bcsProverVerifier_lt :
    bcsSoundnessGame (friIOP paramsGoldilocks) (encZMod (p := goldilocksP))
      (paramsGoldilocks.proximityLang 26) (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) 26
      true < 1 / 10 := by
  have hs := friBCS_romSoundness_prover_verifier_succWithin_of_johnson paramsGoldilocks
    (e := 26) (mJ := 10) (by decide) goldilocks_e26_johnson
    (leftInverse_decZMod_encZMod goldilocksP) 26 ⟨2, 2, paramsGoldilocks.d⟩
    (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) (goldilocksCheater_pvCost 26)
  have hlt : bcsROMErrorNN (paramsGoldilocks.m + 1)
      ((friRBRError paramsGoldilocks 26 (friJohnsonCommitBound paramsGoldilocks 10)).toNNReal)
      (Fintype.card (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q))
      2 (2 + paramsGoldilocks.proofOracleQueries * (paramsGoldilocks.d + 1)) 26 < 1 / 10 := by
    refine (bcsROMErrorNN_mono friGoldilocks_rbrError_le inv_card_friChalGoldilocks_le
      2 (2 + paramsGoldilocks.proofOracleQueries * (paramsGoldilocks.d + 1)) 26).trans_lt ?_
    rw [← NNReal.coe_lt_coe]
    norm_num [paramsGoldilocks, FRIParams.proofOracleQueries]
  have hprob := hs.trans_lt hlt
  have hcoe : (Game.succProbability (bcsSoundnessGame (friIOP paramsGoldilocks)
      (encZMod (p := goldilocksP)) (paramsGoldilocks.proximityLang 26)
      (mkAcceptingCheater paramsGoldilocks farWordGoldilocks) 26) : ℝ≥0∞) <
      ((1 : ℝ≥0) / 10 : ℝ≥0) := ENNReal.coe_lt_coe.mpr hprob
  simpa only [Game.succProbability, PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_div (by norm_num : (10 : ℝ≥0) ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat] using hcoe

/-- Concrete query-making adaptive cheating prover (`t = 1`) for batched Goldilocks FRI. -/
private def goldilocksBatchCheater :
    OracleComp
      (BCSROMSpec (FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1)
        (FRIBatchChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q 1))
      (FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1 ×
        BCSProof (paramsGoldilocks.m + 2) (ZMod goldilocksP)) := do
  let stmt : FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1 :=
    ⟨farWordGoldilocks, fun _ => 0⟩
  let d₀ ← query
    (spec := BCSROMSpec (FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1)
      (FRIBatchChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q 1))
    (.inl [false])
  let c₀ ← query
    (spec := BCSROMSpec (FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1)
      (FRIBatchChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q 1))
    (.inr (stmt, [d₀], []))
  let sib ← query
    (spec := BCSROMSpec (FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1)
      (FRIBatchChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q 1))
    (.inl [decide (c₀.foldScalar = 0)])
  return (stmt,
    { roots := fun _ => d₀
      openings := List.replicate paramsGoldilocks.proofOracleQueries
        ⟨0, List.replicate paramsGoldilocks.d sib⟩ })

private theorem goldilocksBatchCheater_pvCost (σ : ℕ) :
    BCSWithinProverVerifierCost σ ⟨1, 2, paramsGoldilocks.d⟩ goldilocksBatchCheater := by
  refine ⟨?_, ?_, ?_⟩
  · refine IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [false]) _ 1 fun d₀ =>
      IsCostBounded.liftBind (cost := bcsFSCost)
          (Sum.inr ((⟨farWordGoldilocks, fun _ => 0⟩ :
            FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1), [d₀], [])) _ 0
          fun (c₀ : FRIBatchChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q 1) =>
        IsCostBounded.liftBind (cost := bcsFSCost)
            (Sum.inl [decide (c₀.foldScalar = 0)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsFSCost) _ 0
  · refine IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [false]) _ 1 fun d₀ =>
      IsCostBounded.liftBind (cost := bcsMTCost)
          (Sum.inr ((⟨farWordGoldilocks, fun _ => 0⟩ :
            FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1), [d₀], [])) _ 1
          fun (c₀ : FRIBatchChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q 1) =>
        IsCostBounded.liftBind (cost := bcsMTCost)
            (Sum.inl [decide (c₀.foldScalar = 0)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsMTCost) _ 0
  · intro x prf hmem op hop
    simp only [goldilocksBatchCheater, mem_supportWith_bind_iff, supportWith_query, Set.mem_univ,
      true_and, supportWith_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨d₀, c₀, sib, h⟩ := hmem
    cases h
    rw [(List.mem_replicate.mp hop).2, List.length_replicate]

private theorem goldilocksBatchCheater_withinCost (σ : ℕ) :
    BCSWithinCost (friBatchIOP paramsGoldilocks 1) (encZMod (p := goldilocksP))
      (paramsGoldilocks.batchProximityLang 1 26) σ ⟨1, 1200⟩ goldilocksBatchCheater := by
  have pv := goldilocksBatchCheater_pvCost σ
  refine ⟨pv.1, (isCostBounded_bcsMTCost_bcsSoundnessProg (friBatchIOP paramsGoldilocks 1)
    (encZMod (p := goldilocksP)) (paramsGoldilocks.batchProximityLang 1 26) pv.2.1
    fun x prf hmem => isCostBounded_bcsMTCost_bcsVerifyROM_of_queries_le
      (friBatchIOP paramsGoldilocks 1) (encZMod (p := goldilocksP)) x prf
      (fun chals => (length_friBatchIOP_queries paramsGoldilocks 1 x chals).le)
      (pv.2.2 x prf hmem)).mono (by decide)⟩

private theorem friBatchGoldilocks_rbrError_le :
    (friBatchRBRError paramsGoldilocks
      (ENNReal.ofReal (1800 * ((10 + 1 : ℝ) ^ 6) * ((2 ^ paramsGoldilocks.d : ℝ) ^ 2) /
        (((paramsGoldilocks.dim 0 : ℝ) / (2 ^ paramsGoldilocks.d : ℝ)) *
          (Fintype.card (ZMod goldilocksP) : ℝ))))
      26 (friJohnsonCommitBound paramsGoldilocks 10)).toNNReal ≤ (1 : ℝ≥0) / 1500 := by
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq
    (ENNReal.toNNReal_coe ((1 : ℝ≥0) / 1500))
  rw [friBatchRBRError, friSmoothBatchRBRError]
  refine max_le ?_ ?_
  · refine (ENNReal.ofReal_le_ofReal (q := (1 : ℝ) / 1500) ?_).trans_eq ?_
    · simp only [paramsGoldilocks, FRIParams.dim, ZMod.card, goldilocksP]
      norm_num
    · rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      norm_num
  · change friRBRError paramsGoldilocks 26 (friJohnsonCommitBound paramsGoldilocks 10) ≤ _
    have hne :
        friRBRError paramsGoldilocks 26 (friJohnsonCommitBound paramsGoldilocks 10) ≠ ⊤ := by
      rw [friRBRError, friSmoothRBRError]
      exact max_ne_top (by finiteness) (by finiteness)
    rw [← ENNReal.coe_toNNReal hne]
    exact ENNReal.coe_le_coe.mpr friGoldilocks_rbrError_le

private theorem inv_card_friBatchChalGoldilocks_le :
    (1 : ℝ≥0) / Fintype.card (FRIBatchChal (ZMod goldilocksP)
        paramsGoldilocks.d paramsGoldilocks.q 1) ≤ (1 : ℝ≥0) / 10 ^ 10 := by
  have hcard : 10 ^ 10 ≤ Fintype.card (FRIBatchChal (ZMod goldilocksP)
      paramsGoldilocks.d paramsGoldilocks.q 1) := by
    rw [card_friBatchChal, ZMod.card]
    norm_num [paramsGoldilocks, goldilocksP]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (by exact_mod_cast hcard : ((10 : ℝ≥0) ^ 10 : ℝ≥0) ≤ _)

private theorem friBatchGoldilocks_bcsProverVerifier_lt :
    bcsSoundnessGame (friBatchIOP paramsGoldilocks 1) (encZMod (p := goldilocksP))
      (paramsGoldilocks.batchProximityLang 1 26) goldilocksBatchCheater 32 true < 1 / 100 := by
  have hs := friBatchBCS_romSoundness_prover_verifier_succWithin_of_johnson paramsGoldilocks 1
    (e := 26) (mJ := 10) (by decide) goldilocks_e26_johnson
    (leftInverse_decZMod_encZMod goldilocksP) 32 ⟨1, 2, paramsGoldilocks.d⟩
    goldilocksBatchCheater (goldilocksBatchCheater_pvCost 32)
  have hcoe : (Game.succProbability (bcsSoundnessGame (friBatchIOP paramsGoldilocks 1)
      (encZMod (p := goldilocksP)) (paramsGoldilocks.batchProximityLang 1 26)
      goldilocksBatchCheater 32) : ℝ≥0∞) < ((1 : ℝ≥0) / 100 : ℝ≥0) := by
    refine ENNReal.coe_lt_coe.mpr (hs.trans_lt ?_)
    refine (bcsROMErrorNN_mono friBatchGoldilocks_rbrError_le inv_card_friBatchChalGoldilocks_le 1
      (2 + paramsGoldilocks.proofOracleQueries * (paramsGoldilocks.d + 1)) 32).trans_lt ?_
    rw [← NNReal.coe_lt_coe]
    norm_num [paramsGoldilocks, FRIParams.proofOracleQueries]
  simpa only [Game.succProbability, PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_div (by norm_num : (100 : ℝ≥0) ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat] using hcoe

private theorem friBatchGoldilocks_bcsWithinCost_lt :
    bcsSoundnessGame (friBatchIOP paramsGoldilocks 1) (encZMod (p := goldilocksP))
      (paramsGoldilocks.batchProximityLang 1 26) goldilocksBatchCheater 32 true < 1 / 100 := by
  have hs := friBatchBCS_romSoundness_succWithin_of_johnson paramsGoldilocks 1
    (e := 26) (mJ := 10) (by decide) goldilocks_e26_johnson
    (leftInverse_decZMod_encZMod goldilocksP) 32 ⟨1, 1200⟩
    goldilocksBatchCheater (goldilocksBatchCheater_withinCost 32)
  have hcoe : (Game.succProbability (bcsSoundnessGame (friBatchIOP paramsGoldilocks 1)
      (encZMod (p := goldilocksP)) (paramsGoldilocks.batchProximityLang 1 26)
      goldilocksBatchCheater 32) : ℝ≥0∞) < ((1 : ℝ≥0) / 100 : ℝ≥0) := by
    refine ENNReal.coe_lt_coe.mpr (hs.trans_lt ?_)
    refine (bcsROMErrorNN_mono friBatchGoldilocks_rbrError_le inv_card_friBatchChalGoldilocks_le
      1 1200 32).trans_lt ?_
    rw [← NNReal.coe_lt_coe]
    norm_num [paramsGoldilocks]
  simpa only [Game.succProbability, PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_div (by norm_num : (100 : ℝ≥0) ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat] using hcoe

/-- Concrete `n`-indexed family over Goldilocks (`q n = n + 14`) exercised through
`friIOP_family_interactiveGame_succWithin_of_johnson`, witnessing strict `< 1 / 200` at `n = 1`. -/
private theorem friGoldilocks_family_q_succWithin_check :
    ∃ ε : ℕ → ℝ≥0, ε 1 < 1 / 200 ∧
      Game.SuccWithin
        (fun (P : ∀ n, InteractiveIOPProver 6 (ZMod goldilocksP)
            (FRIChal (ZMod goldilocksP) 6 (n + 14))) n =>
          iopInteractiveGame (friIOP { paramsGoldilocks with q := n + 14 })
            farWordGoldilocks (P n))
        (fun _ (_ : Unit) _ => True) (fun n _ => ε n) := by
  let fam : ℕ → FRIParams (ZMod goldilocksP) := fun n => { paramsGoldilocks with q := n + 14 }
  have hs := friIOP_family_interactiveGame_succWithin_of_johnson fam (fun _ => 26) (fun _ => 10)
    (fun _ => by decide) (fun _ => goldilocks_e26_johnson) (fun _ => farWordGoldilocks)
    (fun _ => farWordGoldilocks_not_mem) (fun _ (_ : Unit) _ => True)
  refine ⟨fun n => Real.toNNReal (friJohnsonCommitError (fam n) 10) +
      (((2 ^ (fam n).d - 26 - 1 : ℕ) : ℝ≥0) / 2 ^ (fam n).d) ^ (fam n).q, ?_, hs⟩
  have h1 : Real.toNNReal (friJohnsonCommitError (fam 1) 10) ≤ (1 : ℝ≥0) / 10 ^ 4 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    refine max_le ?_ (by norm_num)
    simp only [fam, friJohnsonCommitError, ZMod.card, paramsGoldilocks, FRIParams.dim, goldilocksP]
    norm_num
  have h2 : (((2 ^ (fam 1).d - 26 - 1 : ℕ) : ℝ≥0) / 2 ^ (fam 1).d) ^ (fam 1).q <
      (1 : ℝ≥0) / 250 := by
    norm_num [fam, paramsGoldilocks]
  exact (add_lt_add_of_le_of_lt h1 h2).trans (by norm_num)

end FRIConcreteTests

/-! ### 2. `GaloisField 17 (n + 1)` Asymptotic `Game.Indistinguishable` Recovery Tests -/

section FRIAsymptoticTests

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev F17 (n : ℕ) := GaloisField 17 (n + 1)

private noncomputable instance (n : ℕ) : Fintype (F17 n) := Fintype.ofFinite _

private noncomputable instance (n : ℕ) : DecidableEq (F17 n) := Classical.decEq _

private theorem card_f17 (n : ℕ) : Fintype.card (F17 n) = 17 ^ (n + 1) := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 17 (n + 1) (Nat.succ_ne_zero n)]

private theorem isPrimRoot_three_f17 (n : ℕ) : IsPrimitiveRoot (3 : F17 n) (2 ^ 4) := by
  have h1 : ((3 : ZMod 17) ^ (2 ^ 3)) = -1 := by decide
  have hz : IsPrimitiveRoot (3 : ZMod 17) (2 ^ 4) :=
    isPrimitiveRoot_two_pow_of_neg_one (by decide) (by decide) h1
  simpa only [map_ofNat] using
    hz.map_of_injective (RingHom.injective (algebraMap (ZMod 17) (F17 n)))

private noncomputable def params17 (n : ℕ) : FRIParams (F17 n) where
  d := 4
  m := 2
  kFinal := 1
  q := n + 4
  g := 1
  ω := 3
  hm := by decide
  hkPos := by decide
  hkLe := by decide
  hg := one_ne_zero
  h2 := by
    intro h
    have h' : ((2 : ℕ) : F17 n) = 0 := by simpa using h
    rw [CharP.cast_eq_zero_iff (F17 n) 17 2] at h'
    omega
  hω := isPrimRoot_three_f17 n

private theorem negligible_half_pow : Negligible fun n : ℕ => (1 / 2 : ℝ≥0) ^ n := by
  rw [negligible_iff]
  intro k δ hδ
  have ht : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ k * ((1 / 2 : ℝ≥0) : ℝ) ^ n))
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one k (by positivity) (by norm_num)
  obtain ⟨M, hM⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp ht).2 (δ : ℝ) (NNReal.coe_pos.mpr hδ))
  refine ⟨M, fun n hn => ?_⟩
  exact_mod_cast hM n hn

private noncomputable def enc17 (n : ℕ) (x : F17 n) : List Bool :=
  (Nat.digits 2 ((Fintype.equivFin (F17 n)) x).val).map fun d => decide (d = 1)

private noncomputable def dec17 (n : ℕ) (bs : List Bool) : F17 n :=
  (Fintype.equivFin (F17 n)).symm
    ⟨Nat.ofDigits 2 (bs.map fun b => if b then 1 else 0) % Fintype.card (F17 n),
      Nat.mod_lt _ Fintype.card_pos⟩

private theorem map_bool_digits_eq :
    ∀ l : List ℕ, (∀ d ∈ l, d < 2) → l.map (fun d => if decide (d = 1) then 1 else 0) = l
  | [], _ => rfl
  | d :: ds, h => by
    have ih := map_bool_digits_eq ds fun x hx => h x (by simp [hx])
    rw [List.map_cons, ih]
    rcases (by have := h d (by simp); omega : d = 0 ∨ d = 1) with rfl | rfl <;> rfl

private theorem dec17_enc17 (n : ℕ) : Function.LeftInverse (dec17 n) (enc17 n) := by
  intro x
  simp only [dec17, enc17, List.map_map, Function.comp_def,
    map_bool_digits_eq _ fun d hd => Nat.digits_lt_base (by decide : 1 < 2) hd,
    Nat.ofDigits_digits, Nat.mod_eq_of_lt ((Fintype.equivFin (F17 n)) x).isLt, Fin.eta,
    Equiv.symm_apply_apply]

private theorem johnson_f17 (n : ℕ) :
    (7 : ℝ) / (2 ^ (params17 n).d : ℝ) ≤
      1 - Real.sqrt (((params17 n).dim 0 : ℝ) / (2 ^ (params17 n).d : ℝ)) -
        Real.sqrt (((params17 n).dim 0 : ℝ) / (2 ^ (params17 n).d : ℝ)) / (2 * (10 : ℝ)) := by
  have hsqrt : Real.sqrt (((params17 n).dim 0 : ℝ) / (2 ^ (params17 n).d : ℝ)) = 1 / 2 := by
    have hrat : ((params17 n).dim 0 : ℝ) / (2 ^ (params17 n).d : ℝ) = (1 / 2 : ℝ) ^ 2 := by
      norm_num [params17, FRIParams.dim]
    rw [hrat, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num [params17]

private theorem pb_const (c : ℕ) : PolynomiallyBounded (fun _ => c) :=
  ⟨1, Filter.eventually_atTop.mpr ⟨c, fun _ hn => by simpa using hn⟩⟩

private theorem pb_add {f g : ℕ → ℕ} (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n + g n) := by
  rcases hf with ⟨d₁, h₁⟩
  rcases hg with ⟨d₂, h₂⟩
  refine ⟨max d₁ d₂ + 1, ?_⟩
  filter_upwards [h₁, h₂, Filter.eventually_ge_atTop 2] with n hn₁ hn₂ hn2
  calc f n + g n ≤ n ^ d₁ + n ^ d₂ := add_le_add hn₁ hn₂
    _ ≤ n ^ max d₁ d₂ + n ^ max d₁ d₂ :=
      add_le_add (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    _ = 2 * n ^ max d₁ d₂ := by omega
    _ ≤ n * n ^ max d₁ d₂ := Nat.mul_le_mul_right _ hn2
    _ = n ^ (max d₁ d₂ + 1) := (pow_succ' _ _).symm

private theorem pb_mul {f g : ℕ → ℕ} (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) :
    PolynomiallyBounded (fun n => f n * g n) := by
  rcases hf with ⟨d₁, h₁⟩
  rcases hg with ⟨d₂, h₂⟩
  refine ⟨d₁ + d₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  simpa [pow_add] using Nat.mul_le_mul hn₁ hn₂

private noncomputable def farWord17 (n : ℕ) : OracleTable (params17 n).d (F17 n) :=
  fun idx => (params17 n).eval 0 idx ^ (params17 n).dim 0

/-- Asymptotic `Game.Indistinguishable` recovery for `friIOP` over `GaloisField 17 (n + 1)`
(`friIOP_family_indistinguishable_of_johnson`). -/
private theorem fri17_iop_indistinguishable :
    Game.Indistinguishable
      (fun (P : ∀ n, InteractiveIOPProver 4 (F17 n) (FRIChal (F17 n) 4 (n + 4))) n =>
        iopInteractiveGame (friIOP (params17 n)) (farWord17 n) (P n))
      (fun _ _ => PMF.pure false) (fun _ => True) := by
  refine friIOP_family_indistinguishable_of_johnson params17 (fun _ => 7) (fun _ => 10)
    (fun _ => by decide) johnson_f17 farWord17
    (fun n => monomial_far_not_mem_proximityLang (params17 n)
      (by dsimp [params17, FRIParams.dim]; decide)) ?_
  let C : ℕ := 3 * 1800 * 11 ^ 6 * 16 ^ 2
  have hbound : ∀ n, Real.toNNReal (friJohnsonCommitError (params17 n) 10) +
      (((2 ^ (params17 n).d - 7 - 1 : ℕ) : ℝ≥0) / 2 ^ (params17 n).d) ^ (params17 n).q ≤
      ((C : ℝ≥0) + 1) * (1 / 2 : ℝ≥0) ^ n := by
    intro n
    have h2 : (2 ^ n : ℝ) ≤ (17 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.pow_le_pow_left (by decide : 2 ≤ 17) n).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    have hc : Real.toNNReal (friJohnsonCommitError (params17 n) 10) ≤
        (C : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
      refine max_le ?_ (by positivity)
      simp only [friJohnsonCommitError, card_f17, params17, FRIParams.dim]
      have hdiv : ((1 - (1 : ℝ) / 2 ^ 2) *
          (1800 * ((10 : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ 4) ^ 2 /
            (((4 : ℝ) / (2 : ℝ) ^ 4) * (17 : ℝ) ^ (n + 1)))) =
          (C : ℝ) / (17 : ℝ) ^ (n + 1) := by
        simp only [C]; push_cast; ring
      push_cast
      rw [hdiv, show (1 / 2 : ℝ) ^ n = (2 ^ n : ℝ)⁻¹ by rw [one_div, inv_pow], ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
    have hq : (((2 ^ (params17 n).d - 7 - 1 : ℕ) : ℝ≥0) / 2 ^ (params17 n).d) ^ (params17 n).q ≤
        (1 / 2 : ℝ≥0) ^ n := by
      rw [show (((2 ^ (params17 n).d - 7 - 1 : ℕ) : ℝ≥0) / 2 ^ (params17 n).d) = 1 / 2 by
        simp only [params17]; norm_num]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp [params17]; omega)
    simpa [add_mul, one_mul] using add_le_add hc hq
  exact negligible_of_le (negligible_half_pow.const_mul _) hbound

private theorem fri17_rbrError_negligible :
    Negligible fun n =>
      (friRBRError (params17 n) 7 (friJohnsonCommitBound (params17 n) 10)).toNNReal := by
  let B : ℕ := 900 * 11 ^ 6 * 16 ^ 3 / 4
  refine negligible_of_le (negligible_half_pow.const_mul ((B : ℝ≥0) + 1)) fun n => ?_
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq
    (ENNReal.toNNReal_coe (((B : ℝ≥0) + 1) * (1 / 2 : ℝ≥0) ^ n))
  rw [friRBRError, friSmoothRBRError]
  have hpow : (2 ^ n : ℕ) ≤ 17 ^ (n + 1) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 17) n).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  refine max_le ?_ ?_
  · have hc : friJohnsonCommitBound (params17 n) 10 = B := by
      simp [friJohnsonCommitBound, params17, FRIParams.dim, B]
    rw [hc, card_f17]
    have hnn : ((B : ℝ≥0) / ((17 ^ (n + 1) : ℕ) : ℝ≥0)) ≤
        ((B : ℝ≥0) + 1) * (1 / 2 : ℝ≥0) ^ n := by
      rw [div_eq_mul_inv, show (1 / 2 : ℝ≥0) ^ n = ((2 ^ n : ℕ) : ℝ≥0)⁻¹ by simp [one_div]]
      exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (inv_anti₀ (by positivity) (by exact_mod_cast hpow)) (by positivity) (by positivity)
    have hnz : ((17 ^ (n + 1) : ℕ) : ℝ≥0) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
    have hcoe := ENNReal.coe_le_coe.mpr hnn
    rw [ENNReal.coe_div hnz, ENNReal.coe_natCast, ENNReal.coe_natCast] at hcoe
    exact hcoe
  · have hbase : (((2 ^ (params17 n).d - 7 - 1 : ℕ) : ℝ≥0∞) / 2 ^ (params17 n).d) =
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [show (1 / 2 : ℝ≥0) = (8 : ℝ≥0) / 16 by norm_num, ENNReal.coe_div (by norm_num),
        ENNReal.coe_ofNat, ENNReal.coe_ofNat]
      simp only [params17]
      norm_num
    rw [hbase]
    have hq' : ((1 / 2 : ℝ≥0) ^ (params17 n).q) ≤ ((B : ℝ≥0) + 1) * (1 / 2 : ℝ≥0) ^ n :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by dsimp [params17]; omega)).trans
        (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))
    exact_mod_cast hq'

private theorem fri17_invCard_negligible :
    Negligible fun n =>
      (1 : ℝ≥0) / Fintype.card (FRIChal (F17 n) (params17 n).d (params17 n).q) := by
  refine negligible_of_le negligible_half_pow fun n => ?_
  have hcard : 2 ^ n ≤ Fintype.card (FRIChal (F17 n) (params17 n).d (params17 n).q) := by
    rw [card_friChal, card_f17]
    have h1 : 1 ≤ 17 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
    calc 2 ^ n ≤ (2 ^ 4) ^ (n + 4) := by
          have := Nat.pow_le_pow_left (by decide : 2 ≤ 2 ^ 4) n
          exact this.trans (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 1 * (2 ^ (params17 n).d) ^ (params17 n).q := by dsimp [params17]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  rw [div_eq_mul_inv, one_mul, show (1 / 2 : ℝ≥0) ^ n = ((2 ^ n : ℕ) : ℝ≥0)⁻¹ by simp [one_div]]
  exact inv_anti₀ (by positivity) (by exact_mod_cast hcard)

/-- Asymptotic `Game.Indistinguishable` recovery for compiled BCS-FRI ROM provers over
`GaloisField 17 (n + 1)` (`friBCS_family_indistinguishable_of_johnson`). -/
private theorem fri17_bcs_indistinguishable :
    Game.Indistinguishable
      (fun (P : ∀ n, OracleComp (BCSROMSpec (OracleTable 4 (F17 n)) (FRIChal (F17 n) 4 (n + 4)))
          (OracleTable 4 (F17 n) × BCSProof (2 + 1) (F17 n))) n =>
        bcsSoundnessGame (friIOP (params17 n)) (enc17 n) ((params17 n).proximityLang 7)
          (P n) (n + 1))
      (fun _ _ => PMF.pure false)
      (fun P => ∃ r : ℕ → BCSBudget,
        (PolynomiallyBounded (fun n => (r n).tFS) ∧ PolynomiallyBounded (fun n => (r n).qMT)) ∧
        ∀ n, BCSWithinCost (friIOP (params17 n)) (enc17 n) ((params17 n).proximityLang 7)
          (n + 1) (r n) (P n)) := by
  refine friBCS_family_indistinguishable_of_johnson params17 (fun _ => 7) (fun _ => 10)
    (fun n => n + 1) (fun _ => by decide) johnson_f17 enc17 dec17 dec17_enc17 _
    (fun _ h => h) ?_
  intro tFS qMT ht hq
  have hsig : Negligible fun n => (1 : ℝ≥0) / 2 ^ (n + 1) := by
    refine negligible_of_le negligible_half_pow fun n => ?_
    rw [show (1 : ℝ≥0) / 2 ^ (n + 1) = (1 / 2 : ℝ≥0) ^ (n + 1) by simp [one_div]]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)
  have h1 :=
    (fri17_rbrError_negligible.add_fun
      (fri17_invCard_negligible.polynomiallyBounded_mul
        (pb_add ht (pb_const 3)))).polynomiallyBounded_mul (pb_add ht (pb_const 3))
  have h2 := (hsig.polynomiallyBounded_mul
    (pb_add (pb_mul (pb_const 3) hq)
      (pb_mul (pb_const 3) (pb_add ht (pb_const 3))))).polynomiallyBounded_mul hq
  simpa only [bcsROMErrorNN, params17, show (2 + 1 : ℕ) = 3 from rfl] using h1.add_fun h2

end FRIAsymptoticTests

end CslibFrontierTests.Crypto.ConcreteFriHqc
