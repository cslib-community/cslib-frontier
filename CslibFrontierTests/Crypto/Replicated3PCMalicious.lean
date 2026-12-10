/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Malicious
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete Non-Vacuity and Boundary Witnesses for Active Replicated 3PC

Instantiates `CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.BatchVerify` and
`CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Malicious` on concrete finite-field witnesses
(`F = ZMod 11`, `M = 3`, corrupted party `c = 2`, plus the `M = 0` empty-batch boundary), including
direct evaluations of `malicious3PCRealDet` and `malicious3PCRealJointDet` under honest execution,
Stage-1 error injection, and selective Stage-2 `ρ`-opening tampering.
-/

public section

namespace CslibFrontierTests.Crypto.Replicated3PCMalicious

open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Replicated3PC Cslib.Probability
open scoped ENNReal

/-- Concrete `M = 3` input sharings `a` over `ZMod 11` encoding secrets `(3, 5, 7)`. -/
def exampleA : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![1, 2, 0]
  | 1 => ![2, 1, 2]
  | 2 => ![4, 1, 2]

/-- Concrete `M = 3` input sharings `b` over `ZMod 11` encoding secrets `(2, 4, 6)`. -/
def exampleB : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![1, 0, 1]
  | 1 => ![1, 1, 2]
  | 2 => ![2, 2, 2]

/-- Concrete `M = 3` zero-sharings `α` over `ZMod 11` (each summing to `0 mod 11`). -/
def exampleAlpha : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![1, 2, 8]
  | 1 => ![3, 4, 4]
  | 2 => ![5, 1, 5]

/-- Concrete `M = 3` masking sharings `a'` over `ZMod 11`. -/
def exampleA' : Fin 3 → RSS3Share (ZMod 11)
  | 0 => ![3, 1, 2]
  | 1 => ![0, 4, 1]
  | 2 => ![2, 3, 5]

/-- Concrete zero-sharing `α'` over `ZMod 11` summing to `0 mod 11`. -/
def exampleAlpha' : RSS3Share (ZMod 11) := ![2, 3, 6]

/-- Concrete active multiplication sharings where corrupted party `c = 2` injects error `e_1 = 3`
into triple `1` while leaving triples `0` and `2` honest. -/
def exampleCShare : Fin 3 → RSS3Share (ZMod 11) := fun m =>
  let honest := rss3MulLocal (exampleA m) (exampleB m) (exampleAlpha m) 2
  rss3MulActive (exampleA m) (exampleB m) (exampleAlpha m) 2
    (if m = 1 then honest + 3 else honest)

/-- Concrete honest masking dot-product sharing `c'` over `ZMod 11`. -/
def exampleC' : RSS3Share (ZMod 11) :=
  rss3DotProd exampleA' exampleB exampleAlpha'

/-- Concrete `Mal3RealRand 3 (ZMod 11)` fixture matching `exampleA'`, `exampleAlpha`,
`exampleAlpha'`, and challenge `r = ![1, 1, 1]` for corrupted party `c = 2`. -/
def exampleRand : Mal3RealRand 3 (ZMod 11) where
  a'View m := partyHold (exampleA' m) 2
  αView m := exampleAlpha m 2
  α'View := exampleAlpha' 2
  challenge := ![1, 1, 1]
  αNext m := exampleAlpha m 0
  a'Hidden m := exampleA' m 1
  α'Next := exampleAlpha' 0

/-- Concrete active adversary for `c = 2` that injects `e_1 = 3` in multiplication `1` and follows
honest opening messages thereafter. -/
def exampleAdv : Mal3Adversary 3 (ZMod 11) where
  mulMsg v1 m :=
    rss3MulLocalOfHold (v1.aView m) (v1.bView m) (v1.αView m) + (if m = 1 then 3 else 0)
  dotMsg v1 := rss3DotProdLocal v1.a'View v1.bView + v1.α'View
  openRhoMsg := (mal3HonestAdversary 2).openRhoMsg
  openTMsg := (mal3HonestAdversary 2).openTMsg

/-- Concrete Stage-2 selective-tampering adversary for `c = 2`: honest in Stage 1 (`e = 0`,
`e_dot = 0`, so `T = 0`), sends true `ρ`-opening shares to honest party `0 = c + 1`, and forges
the `ρ_0`-opening share sent to honest party `1 = c + 2`. -/
def exampleStage2TamperAdv : Mal3Adversary 3 (ZMod 11) where
  mulMsg := (mal3HonestAdversary 2).mulMsg
  dotMsg := (mal3HonestAdversary 2).dotMsg
  openRhoMsg v1 r ρMissing m j :=
    (mal3HonestAdversary 2).openRhoMsg v1 r ρMissing m j + (if j = 1 ∧ m = 0 then 1 else 0)
  openTMsg := (mal3HonestAdversary 2).openTMsg

/-- Opening check on `exampleA 1`: tampered messages from `c = 2` trigger deterministic abort at
both honest parties `0` and `1`, honest opening recovers `5`, and `rss3OpenProtocol` succeeds with
probability `1`. -/
theorem rss3Open_zmod11_witness :
    rss3OpenVerifyActive (exampleA 1) 2 ![9, 7, 0] 0 = none ∧
    rss3OpenVerifyActive (exampleA 1) 2 ![9, 7, 0] 1 = none ∧
    rss3OpenVerifyActive (exampleA 1) 2 (fun j => exampleA 1 (j + 2)) 0 = some 5 ∧
    ((rss3OpenProtocol (ZMod 11)).evalWith noOracleWorld
      (fun i => partyHold (exampleA 1) i)).map Prod.snd =
      PMF.pure (fun _ => some (5 : ZMod 11)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hsec : reconstruct (exampleA 1) = (5 : ZMod 11) := by decide
  simpa [hsec] using rss3OpenProtocol_correct (exampleA 1)

/-- Concrete error extraction on `exampleCShare`: triple `1` carries error `3` while triples `0`
and `2` carry error `0`. -/
theorem mulErr_zmod11_witness :
    mulErr (exampleA 0) (exampleB 0) (exampleCShare 0) = 0 ∧
    mulErr (exampleA 1) (exampleB 1) (exampleCShare 1) = 3 ∧
    mulErr (exampleA 2) (exampleB 2) (exampleCShare 2) = 0 := by
  have hα0 : reconstruct (exampleAlpha 0) = 0 := by decide
  have hα1 : reconstruct (exampleAlpha 1) = 0 := by decide
  have hα2 : reconstruct (exampleAlpha 2) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [exampleCShare]
    rw [mulErr_rss3MulActive _ _ _ hα0 2]
    simp [rss3MulLocal]
  · dsimp only [exampleCShare]
    rw [mulErr_rss3MulActive _ _ _ hα1 2]
    simp [rss3MulLocal]
  · dsimp only [exampleCShare]
    rw [mulErr_rss3MulActive _ _ _ hα2 2]
    simp [rss3MulLocal]

/-- Concrete batched verification soundness witness (`F = ZMod 11`, `M = 3`, `c = 2`): single-check
acceptance is `1 / 11`, rejection is `10 / 11`, and 2-fold parallel acceptance is `(1 / 11) ^ 2`.
-/
theorem batchMulVerify_zmod11_M3_c2 :
    ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) true =
      1 / (11 : ℝ≥0∞) ∧
    ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) false =
      10 / (11 : ℝ≥0∞) ∧
    ((PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).map
      (batchMulVerifyParallel exampleA exampleB exampleCShare
        (fun _ => exampleA') (fun _ => exampleC'))) true = (1 / (11 : ℝ≥0∞)) ^ 2 := by
  have h3ne : (3 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have herrNe : ∃ m₀ : Fin 3,
      mulErr (exampleA m₀) (exampleB m₀) (exampleCShare m₀) ≠ 0 := by
    refine ⟨1, ?_⟩
    rw [mulErr_zmod11_witness.2.1]
    exact h3ne
  have hsound : ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) true =
      1 / (11 : ℝ≥0∞) := by
    simpa [ZMod.card] using
      batchMulVerify_sound_eq exampleA exampleB exampleCShare exampleA' exampleC' herrNe
  have hcatch : ((PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')) false =
      10 / (11 : ℝ≥0∞) := by
    let p := (PMF.uniformOfFintype (Fin 3 → ZMod 11)).map
      (batchMulVerify exampleA exampleB exampleCShare exampleA' exampleC')
    have hsum : p true + p false = 1 := by
      have hts := p.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at hts
      exact hts
    have h11 : (11 : ℝ≥0∞) ≠ 0 := by norm_num
    have hadd : (1 / (11 : ℝ≥0∞)) + (10 / (11 : ℝ≥0∞)) = 1 := by
      rw [← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self h11 (ENNReal.natCast_ne_top 11)
    have hneTop : (1 / (11 : ℝ≥0∞)) ≠ ⊤ := ENNReal.div_ne_top ENNReal.one_ne_top h11
    have heq : (1 / (11 : ℝ≥0∞)) + p false = (1 / (11 : ℝ≥0∞)) + 10 / (11 : ℝ≥0∞) := by
      calc (1 / (11 : ℝ≥0∞)) + p false = p true + p false := by rw [hsound]
        _ = 1 := hsum
        _ = (1 / (11 : ℝ≥0∞)) + 10 / (11 : ℝ≥0∞) := hadd.symm
    exact (ENNReal.add_right_inj hneTop).mp heq
  have hpar : ((PMF.uniformOfFintype (Fin 2 → Fin 3 → ZMod 11)).map
      (batchMulVerifyParallel exampleA exampleB exampleCShare
        (fun _ => exampleA') (fun _ => exampleC'))) true = (1 / (11 : ℝ≥0∞)) ^ 2 := by
    simpa [ZMod.card] using
      batchMulVerify_parallel_sound_eq (k := 2) exampleA exampleB exampleCShare
        (fun _ => exampleA') (fun _ => exampleC') herrNe
  exact ⟨hsound, hcatch, hpar⟩

/-- Concrete Stage-2 selective-tampering boundary witness: forging `ρ_0` solely to honest party
`1 = c + 2` (while staying honest in Stage 1 so `T = 0` and sending valid `ρ` to honest party
`0 = c + 1`) sets `tFromPrev = none` and propagates the Stage-2 abort into Stage 3 so both honest
parties reject and output `none`. -/
theorem stage2_tamper_abort_propagates :
    let out := malicious3PCRealDet exampleA exampleB 2 exampleStage2TamperAdv exampleRand
    let joint := malicious3PCRealJointDet exampleA exampleB 2 exampleStage2TamperAdv exampleRand
    out.extractedMulErr 0 = 0 ∧
    out.extractedMulErr 1 = 0 ∧
    out.extractedMulErr 2 = 0 ∧
    out.tFromNext.isSome = true ∧
    out.tFromPrev = none ∧
    out.acceptedNext = false ∧
    out.acceptedPrev = false ∧
    joint.outputNext = none ∧
    joint.outputPrev = none := by
  decide

/-- Concrete Stage-1 cheating evaluation on `exampleRand` (`r = ![1, 1, 1]`): `exampleAdv` injects
exact error `e_1 = 3` (leaving `e_0 = e_2 = 0`), does not cancel `T = 3 ≠ 0`, and causes both
honest parties to reject (`outputNext = none`, `outputPrev = none`). -/
theorem stage1_cheat_rejected_on_exampleRand :
    let out := malicious3PCRealDet exampleA exampleB 2 exampleAdv exampleRand
    let joint := malicious3PCRealJointDet exampleA exampleB 2 exampleAdv exampleRand
    out.extractedMulErr 0 = 0 ∧
    out.extractedMulErr 1 = 3 ∧
    out.extractedMulErr 2 = 0 ∧
    out.extractedDotErr = 0 ∧
    out.acceptedNext = false ∧
    out.acceptedPrev = false ∧
    joint.outputNext = none ∧
    joint.outputPrev = none := by
  decide

/-- Concrete honest execution evaluation on `exampleRand`: both honest parties accept and their
delivered replicated output shares reconstruct the exact products `(6, 9, 9) : ZMod 11` of
`(3, 5, 7)` and `(2, 4, 6)`. -/
theorem honest_exec_delivers_products_on_exampleRand :
    let out := malicious3PCRealDet exampleA exampleB 2 (mal3HonestAdversary 2) exampleRand
    let joint := malicious3PCRealJointDet exampleA exampleB 2 (mal3HonestAdversary 2) exampleRand
    out.acceptedNext = true ∧
    out.acceptedPrev = true ∧
    (joint.outputNext.map fun s =>
      (s 0).1 + (s 0).2 + (mal3HonestAdversary 2).mulMsg out.stage1 0) = some 6 ∧
    (joint.outputNext.map fun s =>
      (s 1).1 + (s 1).2 + (mal3HonestAdversary 2).mulMsg out.stage1 1) = some 9 ∧
    (joint.outputNext.map fun s =>
      (s 2).1 + (s 2).2 + (mal3HonestAdversary 2).mulMsg out.stage1 2) = some 9 := by
  decide

/-- Empty-batch (`M = 0`) boundary check: honest `batchMulVerify` and `malicious3PCReal` accept
with probability `1` even when there are zero multiplication triples. -/
theorem malicious3PC_empty_batch_complete :
    ((PMF.uniformOfFintype (Fin 0 → ZMod 11)).map
      (batchMulVerify Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 exampleAlpha')) true = 1 ∧
    (malicious3PCReal (M := 0) (F := ZMod 11) Fin.elim0 Fin.elim0 0
      (mal3HonestAdversary 0)).map
        (fun o => (o.extractedMulErr, o.extractedDotErr, o.acceptedNext, o.acceptedPrev)) =
      PMF.pure (fun _ => 0, 0, true, true) := by
  have hα' : reconstruct exampleAlpha' = 0 := by decide
  have hdot : dotErr (M := 0) (R := ZMod 11) Fin.elim0 Fin.elim0 exampleAlpha' = 0 := by
    simp [dotErr, hα']
  exact ⟨batchMulVerify_complete Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 exampleAlpha'
      (fun m => m.elim0) hdot,
    malicious3PC_honest_complete Fin.elim0 Fin.elim0 0⟩

end CslibFrontierTests.Crypto.Replicated3PCMalicious
