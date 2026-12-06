/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.HQC.Concrete
import CslibFrontier.Crypto.Protocols.FRI.Concrete
import CslibFrontier.Probability.PMF.Support
import CslibFrontierTests.Crypto.FRIJohnson
import CslibFrontierTests.Crypto.HQCINDCPA

/-!
# Checked Concrete `(t, q, ε)` Security Tests for BCS, FRI, Batched FRI, and HQC

Exercises the concrete security definitions, soundness wrappers, encodings, and non-vacuity checks
in:

* `CslibFrontier.Crypto.Protocols.BCS.Concrete` (`BCSWithinCost`, `BCSWithinProverVerifierCost`,
  `bcsROMErrorNN`, instantiated directly on concrete query-making Goldilocks provers under both
  combined `(t_FS, Q_MT)` and split prover/verifier `(t_MT, t_FS, L_path)` budgets).
* `CslibFrontier.Crypto.Protocols.FRI.Concrete` (beyond-unique Johnson FRI over Goldilocks
  `2 ^ 64 - 2 ^ 32 + 1` at `d = 6, m = 3, q = 14, e = 26, mJ = 10` for `iopInteractiveGame`,
  single-word `bcsSoundnessGame` `< 1 / 100` & `< 1 / 10`, batched `friBatchIOP` BCS-ROM soundness
  `< 1 / 100`, an `n`-indexed family `q n = n + 14` via
  `friIOP_family_interactiveGame_succWithin_of_johnson`, and `ZMod 3` `oneRoundCheatParams` `1 / 2`
  escape witness).
* `CslibFrontier.Crypto.Computational.HQC.Concrete` (HQC-128/192/256 concrete 2-DQCSD-P word
  lengths, `enc_structure`-generated `encPKEPublicKey` / `encPKECiphertext` word layouts and
  covering length bounds, `NativeQuantumTwoDQCSDPWithin` / `NativeQuantumThreeDQCSDPTWithin`
  budget transformations combined with `indCpa_indistinguishableWithin_of_parity_of_reduction_le`,
  and a zero-noise `leakyHQCParams` attack witnessing bias `1 / 2` and refuting `< 3 / 8`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteFriHqc

open Cslib Cslib.Code Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Crypto.Protocols.FRI
open Cslib.Crypto.HQC Cslib.OracleComp Cslib.Probability Cslib.Quantum Turing.MultiTapeTM
open CslibFrontierTests.Crypto.FRIJohnson CslibFrontierTests.HQCINDCPA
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

/-- Explicit query-making adaptive out-of-order prover (`t_FS = 2, t_MT = 2, L_path = 6`) for
Goldilocks FRI (`156` depth-`6` openings, `1094` total soundness Merkle queries). -/
private def goldilocksCheater :
    OracleComp
      (BCSROMSpec (OracleTable paramsGoldilocks.d (ZMod goldilocksP))
        (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q))
      (OracleTable paramsGoldilocks.d (ZMod goldilocksP) × BCSProof (paramsGoldilocks.m + 1)
        (ZMod goldilocksP)) := do
  let zeroChal : FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q :=
    ⟨0, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩
  let d₀ ← query
    (spec := BCSROMSpec (OracleTable paramsGoldilocks.d (ZMod goldilocksP))
      (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q))
    (.inl [false])
  let c₁ ← query
    (spec := BCSROMSpec (OracleTable paramsGoldilocks.d (ZMod goldilocksP))
      (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q))
    (.inr (farWordGoldilocks, [d₀, d₀], [zeroChal]))
  let c₀ ← query
    (spec := BCSROMSpec (OracleTable paramsGoldilocks.d (ZMod goldilocksP))
      (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q))
    (.inr (farWordGoldilocks, [d₀], []))
  let sib ← query
    (spec := BCSROMSpec (OracleTable paramsGoldilocks.d (ZMod goldilocksP))
      (FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q))
    (.inl [decide (c₀.foldScalar = c₁.foldScalar)])
  return (farWordGoldilocks,
    { roots := fun _ => d₀
      openings := List.replicate paramsGoldilocks.proofOracleQueries
        ⟨0, List.replicate paramsGoldilocks.d sib⟩ })

private theorem goldilocksCheater_fsCost : IsCostBounded bcsFSCost goldilocksCheater 2 :=
  IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [false]) _ 2 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsFSCost)
        (Sum.inr (farWordGoldilocks, [d₀, d₀],
          [(⟨0, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩ :
            FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q)])) _ 1 fun c₁ =>
      IsCostBounded.liftBind (cost := bcsFSCost)
          (Sum.inr (farWordGoldilocks, [d₀], [])) _ 0 fun c₀ =>
        IsCostBounded.liftBind (cost := bcsFSCost)
            (Sum.inl [decide (c₀.foldScalar = c₁.foldScalar)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsFSCost) _ 0

private theorem goldilocksCheater_mtCost : IsCostBounded bcsMTCost goldilocksCheater 2 :=
  IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [false]) _ 1 fun d₀ =>
    IsCostBounded.liftBind (cost := bcsMTCost)
        (Sum.inr (farWordGoldilocks, [d₀, d₀],
          [(⟨0, fun _ => ⟨0, Nat.two_pow_pos _⟩⟩ :
            FRIChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q)])) _ 1 fun c₁ =>
      IsCostBounded.liftBind (cost := bcsMTCost)
          (Sum.inr (farWordGoldilocks, [d₀], [])) _ 1 fun c₀ =>
        IsCostBounded.liftBind (cost := bcsMTCost)
            (Sum.inl [decide (c₀.foldScalar = c₁.foldScalar)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsMTCost) _ 0

private theorem goldilocksCheater_openings_le
    (x : OracleTable paramsGoldilocks.d (ZMod goldilocksP))
    (prf : BCSProof (paramsGoldilocks.m + 1) (ZMod goldilocksP))
    (hmem : (x, prf) ∈ goldilocksCheater.support) :
    ∀ op ∈ prf.openings, op.path.length ≤ paramsGoldilocks.d := by
  simp only [goldilocksCheater, mem_supportWith_bind_iff, supportWith_query, Set.mem_univ,
    true_and, supportWith_pure, Set.mem_singleton_iff] at hmem
  obtain ⟨d₀, c₁, c₀, sib, h⟩ := hmem
  cases h
  intro op hop
  rw [(List.mem_replicate.mp hop).2, List.length_replicate]

private theorem goldilocksCheater_withinCost (σ : ℕ) :
    BCSWithinCost (friIOP paramsGoldilocks) (encZMod (p := goldilocksP))
      (paramsGoldilocks.proximityLang 26) σ (2, 1100) goldilocksCheater := by
  refine ⟨goldilocksCheater_fsCost,
    (isCostBounded_bcsMTCost_bcsSoundnessProg (friIOP paramsGoldilocks)
      (encZMod (p := goldilocksP)) (paramsGoldilocks.proximityLang 26)
      goldilocksCheater_mtCost fun x prf hmem =>
        isCostBounded_bcsMTCost_friVerifyROM paramsGoldilocks (encZMod (p := goldilocksP)) x prf
          (goldilocksCheater_openings_le x prf hmem)).mono ?_⟩
  decide

private theorem goldilocksCheater_pvCost (σ : ℕ) :
    BCSWithinProverVerifierCost σ (2, 2, paramsGoldilocks.d) goldilocksCheater :=
  ⟨goldilocksCheater_mtCost, goldilocksCheater_fsCost, goldilocksCheater_openings_le⟩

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
for `goldilocksCheater` at `t_FS = 2, Q_MT = 1100, σ = 32`. -/
private theorem friGoldilocks_bcsWithinCost_lt :
    bcsSoundnessGame (friIOP paramsGoldilocks) (encZMod (p := goldilocksP))
      (paramsGoldilocks.proximityLang 26) goldilocksCheater 32 true < 1 / 100 := by
  have hs := friBCS_romSoundness_succWithin_of_johnson paramsGoldilocks (e := 26) (mJ := 10)
    (by decide) goldilocks_e26_johnson (leftInverse_decZMod_encZMod goldilocksP)
    32 (2, 1100) goldilocksCheater (goldilocksCheater_withinCost 32)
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
      goldilocksCheater 32) : ℝ≥0∞) < ((1 : ℝ≥0) / 100 : ℝ≥0) := ENNReal.coe_lt_coe.mpr hprob
  simpa only [Game.succProbability, PMF.toOuterMeasure_apply_singleton,
    ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_div (by norm_num : (100 : ℝ≥0) ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat] using hcoe

/-- Concrete `BCSWithinProverVerifierCost` and
`friBCS_romSoundness_prover_verifier_succWithin_of_johnson` bound `< 1 / 10` for
`goldilocksCheater` at `t_MT = 2, t_FS = 2, L_path = 6, σ = 26`. -/
private theorem friGoldilocks_bcsProverVerifier_lt :
    bcsSoundnessGame (friIOP paramsGoldilocks) (encZMod (p := goldilocksP))
      (paramsGoldilocks.proximityLang 26) goldilocksCheater 26 true < 1 / 10 := by
  have hs := friBCS_romSoundness_prover_verifier_succWithin_of_johnson paramsGoldilocks
    (e := 26) (mJ := 10) (by decide) goldilocks_e26_johnson
    (leftInverse_decZMod_encZMod goldilocksP) 26 (2, 2, paramsGoldilocks.d)
    goldilocksCheater (goldilocksCheater_pvCost 26)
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
      goldilocksCheater 26) : ℝ≥0∞) < ((1 : ℝ≥0) / 10 : ℝ≥0) := ENNReal.coe_lt_coe.mpr hprob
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
    BCSWithinProverVerifierCost σ (2, 1, paramsGoldilocks.d) goldilocksBatchCheater := by
  refine ⟨?_, ?_, ?_⟩
  · refine IsCostBounded.liftBind (cost := bcsMTCost) (Sum.inl [false]) _ 1 fun d₀ =>
      IsCostBounded.liftBind (cost := bcsMTCost)
          (Sum.inr ((⟨farWordGoldilocks, fun _ => 0⟩ :
            FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1), [d₀], [])) _ 1
          fun (c₀ : FRIBatchChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q 1) =>
        IsCostBounded.liftBind (cost := bcsMTCost)
            (Sum.inl [decide (c₀.foldScalar = 0)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsMTCost) _ 0
  · refine IsCostBounded.liftBind (cost := bcsFSCost) (Sum.inl [false]) _ 1 fun d₀ =>
      IsCostBounded.liftBind (cost := bcsFSCost)
          (Sum.inr ((⟨farWordGoldilocks, fun _ => 0⟩ :
            FRIBatchStmt (ZMod goldilocksP) paramsGoldilocks.d 1), [d₀], [])) _ 0
          fun (c₀ : FRIBatchChal (ZMod goldilocksP) paramsGoldilocks.d paramsGoldilocks.q 1) =>
        IsCostBounded.liftBind (cost := bcsFSCost)
            (Sum.inl [decide (c₀.foldScalar = 0)]) _ 0 fun _ =>
          IsCostBounded.pure (cost := bcsFSCost) _ 0
  · intro x prf hmem op hop
    simp only [goldilocksBatchCheater, mem_supportWith_bind_iff, supportWith_query, Set.mem_univ,
      true_and, supportWith_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨d₀, c₀, sib, h⟩ := hmem
    cases h
    rw [(List.mem_replicate.mp hop).2, List.length_replicate]

private theorem friBatchGoldilocks_bcsProverVerifier_lt :
    bcsSoundnessGame (friBatchIOP paramsGoldilocks 1) (encZMod (p := goldilocksP))
      (paramsGoldilocks.batchProximityLang 1 26) goldilocksBatchCheater 32 true < 1 / 100 := by
  have hs := friBatchBCS_romSoundness_prover_verifier_succWithin_of_johnson paramsGoldilocks 1
    (e := 26) (mJ := 10) (by decide) goldilocks_e26_johnson
    (leftInverse_decZMod_encZMod goldilocksP) 32 (2, 1, paramsGoldilocks.d)
    goldilocksBatchCheater (goldilocksBatchCheater_pvCost 32)
  have hrbr : (friBatchRBRError paramsGoldilocks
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
  have hinv : (1 : ℝ≥0) / Fintype.card (FRIBatchChal (ZMod goldilocksP)
      paramsGoldilocks.d paramsGoldilocks.q 1) ≤ (1 : ℝ≥0) / 10 ^ 10 := by
    have hcard : 10 ^ 10 ≤ Fintype.card (FRIBatchChal (ZMod goldilocksP)
        paramsGoldilocks.d paramsGoldilocks.q 1) := by
      rw [card_friBatchChal, ZMod.card]
      norm_num [paramsGoldilocks, goldilocksP]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast hcard : ((10 : ℝ≥0) ^ 10 : ℝ≥0) ≤ _)
  have hcoe : (Game.succProbability (bcsSoundnessGame (friBatchIOP paramsGoldilocks 1)
      (encZMod (p := goldilocksP)) (paramsGoldilocks.batchProximityLang 1 26)
      goldilocksBatchCheater 32) : ℝ≥0∞) < ((1 : ℝ≥0) / 100 : ℝ≥0) := by
    refine ENNReal.coe_lt_coe.mpr (hs.trans_lt ?_)
    refine (bcsROMErrorNN_mono hrbr hinv 1
      (2 + paramsGoldilocks.proofOracleQueries * (paramsGoldilocks.d + 1)) 32).trans_lt ?_
    rw [← NNReal.coe_lt_coe]
    norm_num [paramsGoldilocks, FRIParams.proofOracleQueries]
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

/-- Non-vacuity witness check for `oneRoundCheatParams`: `oneRoundFarWord` fails proximity
membership and refutes any concrete `Game.SuccWithin` tolerance `< 1 / 2` (checked at `1 / 3`). -/
private theorem fri_oneRound_nonvacuity_check :
    oneRoundFarWord ∉ oneRoundCheatParams.proximityLang 0 ∧
      ¬ Game.SuccWithin
        (fun (P : InteractiveIOPProver 1 (ZMod 3) (FRIChal (ZMod 3) 1 1)) (_ : ℕ) =>
          iopInteractiveGame (friIOP oneRoundCheatParams) oneRoundFarWord P)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 3) :=
  ⟨oneRoundFarWord_not_mem, not_friIOP_interactiveGame_succWithin_lt_half (by norm_num)⟩

end FRIConcreteTests

/-! ### 2. HQC-PKE encodings, DQCSD parameters, parity steps, and leaky non-vacuity tests -/

section HQCConcreteTests

local instance : NeZero leakyHQCParams.n := ⟨by decide⟩
local instance : NeZero leakyHQCParams.k := ⟨by decide⟩
local instance : NeZero leakyHQCParams.codeLen := ⟨by decide⟩

/-- HQC-128/192/256 fixed 2-DQCSD-P word lengths match `(35338, 71702, 115274)`. -/
private theorem hqc_v5_parameter_lengths_check :
    twoWordLength hqc128DQCSDParams 0 = 35338 ∧
      twoWordLength hqc192DQCSDParams 0 = 71702 ∧
      twoWordLength hqc256DQCSDParams 0 = 115274 :=
  ⟨rfl, rfl, rfl⟩

/-- Framing and exact word-length checks for `enc_structure`-defined `encPKEPublicKey` and
`encPKECiphertext`: concrete evaluations on `toyParams` (`7` and `6`) plus general `(st, ct)`
covering schedule `2 * n + 2 * P.n + P.codeLen + 2`. -/
private theorem hqc_enc_structure_framing_check (P : PKEParams) (pk : PKEPublicKey P)
    (ct : PKECiphertext P) (pkToy : PKEPublicKey toyParams) (ctToy : PKECiphertext toyParams)
    (st : List Bool) (n : ℕ) (hst : st.length ≤ n) :
    (encPKEPublicKey toyParams pkToy).length = 7 ∧
      (encPKECiphertext toyParams ctToy).length = 6 ∧
      encPKEPublicKey P pk = encProd (encBitString P.n) (encBitString P.n) (pk.h, pk.s) ∧
      encPKECiphertext P ct = encProd (encBitString P.n) (encBitString P.codeLen) (ct.u, ct.v) ∧
      (encProd encBits (encPKECiphertext P) (st, ct)).length ≤
        2 * n + 2 * P.n + P.codeLen + 2 := by
  refine ⟨?_, ?_, encPKEPublicKey_apply P pk, encPKECiphertext_apply P ct, ?_⟩
  · simp [toyParams]
  · simp [toyParams, PKEParams.codeLen]
  · simp only [encProd_apply, List.length_append, length_delimit, encBits,
      Function.Embedding.coe_refl, id_eq, length_encPKECiphertext_eq]
    omega

/-- Multi-step concrete composition test combining `NativeQuantumTwoDQCSDPWithin` /
`NativeQuantumThreeDQCSDPTWithin` resource transformations (`of_within` & `mono`) with
`indCpa_indistinguishableWithin_of_parity_of_reduction_le` over an abstract query-bounded
reduction assumption (separate from standalone circuit certificates, #5285). -/
private theorem hqc_parity_reduction_and_dqcsd_check
    {publicParity firstParity secondParity : ℕ → Bool}
    {ε_dq2 ε_dq3 : ℕ → OracleCircuit.Resources → ℝ≥0}
    (h2dq : NativeQuantumTwoDQCSDPWithin hqc128DQCSDParams publicParity ε_dq2)
    (h3dq : ∀ {p3 : DQCSDTruncatedParameters},
      NativeQuantumThreeDQCSDPTWithin p3 firstParity secondParity ε_dq3)
    (P : ℕ → PKEParams) [∀ n, NeZero (P n).n] (hweight : ∀ n, (P n).omegaE = (P n).omegaR)
    (encode : ∀ n, PKEMessage (P n) → Codeword (P n))
    (h2red : ∀ b₁ : Bool, Game.IndistinguishableWithin
      (fun (A : ∀ n, TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
          (PKECiphertext (P n)) Bool (List Bool)) n =>
        (realSyndromeLaw (P n).n (P n).omega (P n).omega_le_n b₁).bind
          (twoDQCSDDistinguisher (P n) (encode n) (A n)))
      (fun A n => (uniformSyndromeLaw (P n).n (P n).omega b₁).bind
        (twoDQCSDDistinguisher (P n) (encode n) (A n)))
      (fun (_ : ℕ) (q : ℕ) _ => q ≤ 10) (fun _ q => (q : ℝ≥0) / 100))
    (h3red : ∀ b₁ : Bool, Game.IndistinguishableWithin
      (fun (A : ∀ n, TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
          (PKECiphertext (P n)) Bool (List Bool)) n =>
        (realTruncatedSyndromeLaw (P n).n (P n).codeLen (P n).omegaR
          (Nat.sub_le _ _) (P n).omegaR_le_n b₁ (syndromeParity (P n).omega b₁)).bind
          (threeDQCSDDistinguisher (P n) (encode n) (A n)))
      (fun A n => (uniformTruncatedSyndromeLaw (P n).n (P n).codeLen (P n).omegaR
          b₁ (syndromeParity (P n).omega b₁)).bind
        (threeDQCSDDistinguisher (P n) (encode n) (A n)))
      (fun (_ : ℕ) (q : ℕ) _ => q ≤ 10) (fun _ q => (q : ℝ≥0) / 100))
    (p3 : DQCSDTruncatedParameters) :
    NativeQuantumTwoDQCSDPWithin hqc128DQCSDParams publicParity
      (fun n r => ε_dq2 n ⟨r.qubits + 1, r.gates + 2, r.queries, r.descriptionBits⟩ + 0) ∧
    NativeQuantumThreeDQCSDPTWithin p3 firstParity secondParity
      (fun n r => ε_dq3 n ⟨r.qubits, r.gates + 1, r.queries, r.descriptionBits + 1⟩ + 0) ∧
    Game.IndistinguishableWithin
      (hqcIndCpaGame
        (Adv := ∀ n, TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
          (PKECiphertext (P n)) Bool (List Bool)) P encode (fun n A => A n))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun (_ : ℕ) (q : ℕ) _ => q ≤ 5) (fun _ q => ((2 * q : ℕ) : ℝ≥0) / 100) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (h2dq.of_within (fun _ r => ⟨r.qubits + 1, r.gates + 2, r.queries, r.descriptionBits⟩)
      (fun _ _ => Nat.le_succ _) (fun _ _ => Nat.le_add_right _ 2)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)).mono fun _ _ => le_add_of_nonneg_right zero_le
  · exact ((@h3dq p3).of_within
      (fun _ r => ⟨r.qubits, r.gates + 1, r.queries, r.descriptionBits + 1⟩)
      (fun _ _ => le_rfl) (fun _ _ => Nat.le_succ _) (fun _ _ => le_rfl)
      (fun _ _ => Nat.le_succ _)).mono fun _ _ => le_add_of_nonneg_right zero_le
  · have hcomp := indCpa_indistinguishableWithin_of_parity_of_reduction_le
      (Adv := ∀ n, TwoStage (PKEPublicKey (P n)) (MessagePair (PKEMessage (P n)))
        (PKECiphertext (P n)) Bool (List Bool)) P encode (fun n A => A n)
      hweight (fun _ _ (q : ℕ) => q) (fun _ _ (q : ℕ) => q)
      (WithinEnv := fun _ q _ => q ≤ 5)
      (Within₂ := fun _ _ q _ => q ≤ 10) (Within₃ := fun _ _ q _ => q ≤ 10) h2red h3red
      (fun _ _ _ _ hq => by omega)
      (fun _ _ _ _ hq => by omega)
    refine hcomp.mono fun _ q => le_of_eq ?_
    rw [← NNReal.coe_inj]
    push_cast
    ring

/-- Explicit flipped zero-noise adversary against `leakyHQCParams` guessing `(!ct.v 0)` when
plaintexts are `(![true], ![false])`: achieves probability `1`, bias `1 / 2`, refuting `< 3 / 8`. -/
private def leakyHQCFlipAdversary :
    TwoStage (PKEPublicKey leakyHQCParams) (MessagePair (PKEMessage leakyHQCParams))
      (PKECiphertext leakyHQCParams) Bool (List Bool) where
  choose _ := pure (⟨fun _ => true, fun _ => false⟩, [])
  guess _ ct := pure (!(ct.v 0))

private theorem eval_indCpaGame_leakyHQCFlip :
    ProbComp.eval (indCpaGame leakyHQCParams leakyHQCEncode leakyHQCFlipAdversary) =
      PMF.pure true := by
  simp only [indCpaGame, leakyHQCFlipAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.pure_bind]
  refine (congrArg (ProbComp.eval (pkeKeyGen leakyHQCParams)).bind
    (funext fun ⟨pk, _⟩ => ?_)).trans (PMF.bind_const _ _)
  refine (congrArg (PMF.uniformOfFintype Bool).bind (funext fun bit => ?_)).trans
    (PMF.bind_const _ _)
  apply Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support
  intro coins hcoins
  have hw := pkeSampleCoins_support leakyHQCParams hcoins
  have hr2 : coins.r2 = 0 :=
    hammingNorm_eq_zero.mp (BitString.weight_eq_hammingNorm coins.r2 ▸ hw.1)
  have he : coins.e = 0 :=
    hammingNorm_eq_zero.mp (BitString.weight_eq_hammingNorm coins.e ▸ hw.2.1)
  dsimp only
  simp only [pkeEncrypt, hr2, he, leakyHQCEncode, Matrix.mulVec_zero, add_zero]
  cases bit <;> simp only [MessagePair.select, truncate] <;> exact congrArg PMF.pure (by decide)

private theorem hqc_leaky_indcpa_attack_check :
    ¬ Game.IndistinguishableWithin
      (hqcIndCpaGame (fun _ => leakyHQCParams) (fun _ => leakyHQCEncode) (fun _ A => A))
      (fun _ _ => PMF.uniformOfFintype Bool)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 3 / 8) := by
  intro h
  have hle : Game.advantage
      (hqcIndCpaGame (fun _ => leakyHQCParams) (fun _ => leakyHQCEncode)
        (fun _ A => A) leakyHQCFlipAdversary 0)
      (PMF.uniformOfFintype Bool) ≤ 3 / 8 :=
    h 0 () leakyHQCFlipAdversary trivial
  rw [hqcIndCpaGame, eval_indCpaGame_leakyHQCFlip] at hle
  have hr := NNReal.coe_le_coe.mpr hle
  have hpure : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by
    simp [Game.coe_succProbability]
  have hunif : (Game.succProbability (PMF.uniformOfFintype Bool) : ℝ) = 1 / 2 := by
    simp [Game.coe_succProbability, PMF.uniformOfFintype_apply]
  rw [Game.coe_advantage, hpure, hunif] at hr
  norm_num at hr

end HQCConcreteTests

end CslibFrontierTests.Crypto.ConcreteFriHqc
