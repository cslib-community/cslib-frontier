/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
public import CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval
public import CslibFrontierTests.DataStructure.WordRAM.SubconstantRouterEval

/-!
# Concrete Word-RAM Tests for `PrimStepCoordProg`

Tests `PrimStepCoordProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via plain
`public import` reusing `SubconstantTrinomialEval` and `SubconstantRouterEval` fixtures:

* non-degenerate `PrimZeroToCoordOnePre 16` and `CoordOneToPrimZeroPre 16` safety witnesses with
  nonzero `lvl1NodeSeedBits = 12`, `u₁ = 1 ≠ 0`, and disjoint router/compressor bitstream slices;
* concrete ground-term round-trip verification of `primZeroOne_roundtrip_framedTriple`;
* concrete `TreeSchedule`, `RouterLevelLayout`, and `IdLevelLayout` witness instances and
  end-to-end instantiation of `primZeroToCoordOneGenProg_refines`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoordPrim

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval
open CslibFrontierTests.DataStructure.WordRAM.SubconstantRouterEval

private abbrev witnessTp2At (off : ℕ) : TrinomialEvalParams :=
  ⟨16, 1, off, 10, 2, 18, 1, 3, 2, 2⟩

private theorem router_mem_disj_scratch (rp : RouterEvalParams)
    (hut : rp.usesDoubleTab ≠ 1) (hsc : rp.tri.scratchBase = 18) :
    (∀ a ∈ routerScratchSet 16 rp, ¬(1 ≤ a ∧ a < 1 + packedWords 77 1 16)) ∧
    (∀ a ∈ routerScratchSet 16 rp, ¬(10 ≤ a ∧ a < 10 + packedWords 16 4 16)) := by
  have hp77 : packedWords 77 1 16 = 7 := by decide
  have hp16 : packedWords 16 4 16 = 6 := by decide
  constructor <;> intro a ha hmem
  · simp only [routerScratchSet, triScratchSet, ite_eq_right hut, hsc, Set.mem_Ico] at ha
    omega
  · simp only [routerScratchSet, triScratchSet, ite_eq_right hut, hsc, Set.mem_Ico] at ha
    omega

/-- Non-degenerate `PrimZeroToCoordOnePre 16` safety witness (`lvl1NodeSeedBits = 12`,
`u₁ = 1 ≠ 0`, top router at `[13, 25)` and level-1 compressor at `[37, 49)`). -/
theorem test_primZeroToCoordOne_pre :
    let p : PrimZeroOneParams := ⟨witnessRp, 25, 12, 2, ⟨16, 1, 0, 10, 2, 18, 1, 3, 2, 2⟩⟩
    let θ₀ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f0 := (trinomialPolyHash 1 2 64 4 θ₀ ⟨10, by decide⟩).val
    let xL := f0 ^^^ 1
    PrimZeroToCoordOnePre 16 (p, (xL, 10)) tabInitState := by
  intro p θ₀ f0 xL
  have hvpR := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hrPre : RouterRoundPre 16 (witnessRp, 10) tabInitState := by
    dsimp only [RouterRoundPre, witnessRp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, hvpR, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hftR := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := witnessRp) (z := ⟨10, by decide⟩) (s₀ := tabInitState)
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpR, tabInitState_spec.1, by decide, by decide, by decide⟩)
    tabInitState_spec.2.2.1
  obtain ⟨_, _, hmodR, -, hr_eq, hfrR, hwfR⟩ := framedTriple_iff.mp hftR
  rw [clientResult_width] at hr_eq
  rw [clientState_width] at hmodR hfrR
  have hf0_eq : (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (witnessRp, 10)) =
      f0 := hr_eq (by simp)
  refine ⟨by decide, hrPre, fun u1 hu1 => ?_⟩
  have hu1_eq : u1 = 1 := by
    dsimp only [p] at hu1
    rw [hu1, hf0_eq]
    change (f0 ^^^ 1) ^^^ f0 = 1
    rw [Nat.xor_comm f0 1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hvp1 := trinomial_witness_valid_at (seedBitOff := 37) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  have htab1 := hvpR.clmulTabRep_of_modifies tabInitState_spec.1
    (by simpa [routerScratchSet] using hmodR)
  refine ⟨hu1_eq ▸ by decide, hu1_eq ▸ by decide, 77, 1, ?_, htab1, by decide, by decide,
    by decide⟩
  simpa only [p, hu1_eq] using hvp1.with_frontier hfrR

/-- Non-degenerate `CoordOneToPrimZeroPre 16` safety witness (`lvl1NodeSeedBits = 12`,
`u₁ = 1 ≠ 0`, level-1 compressor at `[37, 49)`, top router at `[13, 25)`). -/
theorem test_coordOneToPrimZero_pre :
    let p : PrimZeroOneParams := ⟨witnessRp, 25, 12, 2, ⟨16, 1, 0, 10, 2, 18, 1, 3, 2, 2⟩⟩
    CoordOneToPrimZeroPre 16 (p, ⟨1, 3, 2⟩) tabInitState := by
  intro p
  have hvp1 := trinomial_witness_valid_at (seedBitOff := 37) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  have hvpR := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  refine ⟨by decide, ⟨77, 1, hvp1, tabInitState_spec.1, by decide, by decide, by decide⟩,
    fun primL hpL => ?_⟩
  have hftI := idCompressorGenProg_framedTriple (U := 64) (xL := 3) hvp1
    tabInitState_spec.2.2.1 tabInitState_spec.1 (z := ⟨2, by decide⟩)
    (by decide) (by decide) (by decide)
  obtain ⟨_, _, hmodI, hrI, hfrI, hwfI⟩ := framedTriple_iff.mp hftI
  rw [clientResult_width] at hrI
  rw [clientState_width] at hmodI hfrI hwfI
  have hpL' : primL = ((Memory.spec 0).clientResult tabInitState
      (idCompressorGenProg (witnessTp2At 37, (3, 2)))).1 := hpL
  dsimp only [witnessTp2At] at hrI hpL'
  have hpL_lt : primL < 4 := by
    have hp := hpL'.trans (congrArg Prod.fst hrI)
    dsimp only at hp
    rw [hp]
    exact Nat.xor_lt_two_pow (n := 2) (by decide) (Fin.isLt _)
  have h8 : (2 <<< p.idBits1 : ℕ) = 8 := rfl
  dsimp only [Fits, p]
  rw [h8]
  have hfit8 : Fits 16 (primL + 8) := by
    dsimp only [Fits]
    omega
  have hdeg8 : primL + 8 < 2 ^ (2 * 3 ^ 1) := by omega
  have hrPre : RouterRoundPre 16 (witnessRp, primL + 8)
      ((Memory.spec 0).clientState tabInitState
        (idCompressorGenProg (witnessTp2At 37, (3, 2)))) := by
    dsimp only [RouterRoundPre, EvalTrinomialPre, Fits, witnessRp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, hvpR.with_frontier hfrI,
      hvp1.clmulTabRep_of_modifies tabInitState_spec.1 hmodI,
      hfit8, hdeg8, by decide⟩
  have hftR := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := witnessRp) (z := ⟨primL + 8, by omega⟩)
    (s₀ := (Memory.spec 0).clientState tabInitState
      (idCompressorGenProg (witnessTp2At 37, (3, 2))))
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpR.with_frontier hfrI, hvp1.clmulTabRep_of_modifies tabInitState_spec.1 hmodI,
      hfit8, hdeg8, by decide⟩)
    hwfI
  obtain ⟨_, _, _, _, hrR, _⟩ := framedTriple_iff.mp hftR
  rw [clientResult_width] at hrR
  have hf0_lt : (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState tabInitState
        (idCompressorGenProg (witnessTp2At 37, (3, 2))))
      (routerRoundGenProg (witnessRp, primL + 8)) < 16 := by
    rw [hrR (by simp)]
    exact Fin.isLt _
  refine ⟨hfit8, hrPre, (Nat.xor_lt_two_pow (n := 4) (by decide) hf0_lt).trans (by decide)⟩

/-- Ground-term round-trip verification of `primZeroOne_roundtrip_framedTriple` with nonzero
`lvl1NodeSeedBits = 12` and `u₁ = 1 ≠ 0`. -/
theorem test_primZeroOne_roundtrip :
    let p : PrimZeroOneParams := ⟨witnessRp, 25, 12, 2, ⟨16, 1, 0, 10, 2, 18, 1, 3, 2, 2⟩⟩
    let θ₀ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f0 := (trinomialPolyHash 1 2 64 4 θ₀ ⟨10, by decide⟩).val
    let xL := f0 ^^^ 1
    Memory.FramedTriple 16 tabInitState
      (do
        let c ← primZeroToCoordOneGenProg (p, (xL, 10))
        coordOneToPrimZeroGenProg (p, c))
      (routerRoundCost witnessRp + trinomialEvalCost 3 2 +
        (trinomialEvalCost 3 2 + routerRoundCost witnessRp))
      (routerScratchSet 16 witnessRp ∪ triScratchSet 16 { p.idTriTemplate with seedBitOff := 37 })
      fun r t => r = (xL, 10) ∧ t.frontier = tabInitState.frontier ∧
        Memory.WellFormed 16 t := by
  intro p θ₀ f0 xL
  have hvpR := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hvp1 := trinomial_witness_valid_at (seedBitOff := 37) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  have hu1 : xL ^^^ f0 = 1 := by
    change (f0 ^^^ 1) ^^^ f0 = 1
    rw [Nat.xor_comm f0 1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hd_s := router_mem_disj_scratch witnessRp (by decide) rfl
  have hp16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hp18 : packedWords (6 * 3) 1 16 = 4 := by decide
  have hft := primZeroOne_roundtrip_framedTriple (w := 16) (totalBitsR := 77) (t_stepR := 1)
    (U_R := 64) (totalBitsI := 77) (t_stepI := 1) (U_I := 64)
    (xL := xL) (xR := ⟨10, by decide⟩) (p := p) (s₀ := tabInitState)
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpR, tabInitState_spec.1, by decide, by decide, by decide,
      by simpa only [routerScratchSet, ite_eq_right (by decide : witnessRp.usesDoubleTab ≠ 1)]
        using hd_s.1,
      fun a ha hmem => by
        simp only [triScratchSet, Set.mem_Ico] at ha
        dsimp only [p, witnessRp, witnessTp4] at ha hmem
        rw [hp18] at ha
        rw [hp16] at hmem
        omega⟩)
    f0 rfl (by simpa only [p, hu1] using hvp1) tabInitState_spec.1
    (by decide) (by decide) (by decide) (by decide) tabInitState_spec.2.2.1
    hd_s.1 hd_s.2
  simpa only [p, hu1] using hft

/-- Concrete 2-level `TreeSchedule` witness (`U = 8`, `cap = 4`, `B₀ = B₁ = 2`, `Q₁ = 4`). -/
@[expose] def witnessTree : TreeSchedule where
  univ := 8
  valBound := 1
  cap := 4
  depth := 2
  branchBits := fun _ => 1
  nFloor := fun ℓ => if ℓ = 0 then 4 else if ℓ = 1 then 2 else 1
  delta := fun _ => 0
  idBits := fun ℓ => if ℓ ≤ 1 then 3 else 2
  quotOne := 4
  epsInv := 1
  alphaInv := 1
  val_pos := by decide
  two_le_cap := by decide
  two_le_depth := by decide
  quotOne_pos := by decide
  nFloor_zero := rfl
  nFloor_pos := fun ℓ _ => by split_ifs <;> decide
  branchBits_pos := fun _ _ => by decide
  delta_lt_nFloor := fun ℓ _ _ => by split_ifs <;> decide
  nFloor_step_le := fun ℓ hlt => by
    have h01 : ℓ = 0 ∨ ℓ = 1 := by omega
    rcases h01 with rfl | rfl <;> decide
  inner_cap_le := fun ℓ h2 hlt => by omega
  root_cap_le := by decide
  idBits_step_le := fun ℓ h1 hlt => by
    have h_eq : ℓ = 1 := by omega
    subst h_eq
    decide
  nHigh_le_two_pow_idBits := fun ℓ h1 hle => by
    have h12 : ℓ = 1 ∨ ℓ = 2 := by omega
    rcases h12 with rfl | rfl <;> decide
  univ_le_padded := by decide

/-- Memory state on `[0, 40)` with `ClmulTabRep 20 2 16` covering `144`-bit seed streams. -/
@[expose] noncomputable def layoutInitState : Memory.State :=
  (Memory.spec 0).clientState ⟨fun a => if a = 39 then 777 else 0, 40⟩
    (initClmulTabGenProg ((⟨20, 2, 16⟩, 0), 2 ^ 4))

private theorem layoutInitState_spec :
    ClmulTabRep 20 2 16 layoutInitState.mem ∧ layoutInitState.frontier = 40 ∧
    Memory.WellFormed 16 layoutInitState := by
  have hwf₀ : Memory.WellFormed 16 ⟨fun a => if a = 39 then 777 else 0, 40⟩ :=
    ⟨by decide, fun a => by
      dsimp only [Fits]
      split_ifs <;> decide⟩
  obtain ⟨_, h⟩ := initClmulTabGenProg_framedTriple (w := 16) (clmulBase := 20) (b_tri := 2)
    (s₀ := ⟨fun a => if a = 39 then 777 else 0, 40⟩) hwf₀
    (by
      change 20 + packedWords 16 4 16 ≤ 40
      decide)
  obtain ⟨_, _, _, _, hfr, hwf, hrep⟩ := framedTriple_iff.mp h
  rw [clientState_width] at hfr hwf hrep
  exact ⟨hrep, hfr, hwf⟩

private theorem witnessTree_not_doubleTab_zero : ¬witnessTree.usesDoubleTabRouter 0 := by
  dsimp only [TreeSchedule.usesDoubleTabRouter, witnessTree, TreeSchedule.nLow]
  rw [FeistelPerm.childRouterThreshold_eq]
  have hc : 1 ≤ FeistelPerm.childRouterChars 1 := by
    rw [FeistelPerm.childRouterChars_eq]
    decide
  have hb : 4 ≤ max
      (4 * FeistelPerm.childRouterChars 1 *
        (2 * FeistelPerm.childRouterRep 1 1 * FeistelPerm.childRouterChars 1) ^
          FeistelPerm.childRouterRep 1 1 *
        (FeistelPerm.childRouterChars 1 *
          (6 * (FeistelPerm.childRouterChars 1 * max 1 1) + 8)) ^
          (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1))
      (4 * (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1 + 1) ^ 2) :=
    le_trans (by decide) (le_max_right _ _)
  have hexp : 4 ≤ FeistelPerm.childRouterChars 1 * max 1 1 *
      max (4 * FeistelPerm.childRouterChars 1 *
        (2 * FeistelPerm.childRouterRep 1 1 * FeistelPerm.childRouterChars 1) ^
          FeistelPerm.childRouterRep 1 1 *
        (FeistelPerm.childRouterChars 1 *
          (6 * (FeistelPerm.childRouterChars 1 * max 1 1) + 8)) ^
          (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1))
        (4 * (2 * FeistelPerm.childRouterChars 1 * FeistelPerm.childRouterRep 1 1 + 1) ^ 2) :=
    le_trans hb (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc (by decide)))
  have hpow : 16 ≤ 2 ^ (FeistelPerm.childRouterChars 1 * max 1 1 * _) :=
    (by decide : 16 = 2 ^ 4).le.trans (Nat.pow_le_pow_right (by decide) hexp)
  simpa only [ite_true] using Nat.not_le_of_lt (lt_of_lt_of_le (by decide : 4 - 1 < 16) hpow)

private theorem layout_tp_valid {seedBitOff kDeg sOut t_step : ℕ}
    (hsb : seedBitOff + kDeg * (2 * 3 ^ t_step) ≤ 144) (hk : kDeg ≤ 20) (hs : sOut < 16)
    (ht : t_step = 1) :
    let tp : TrinomialEvalParams := ⟨16, 1, seedBitOff, 20, 2, 28, 1, 3, kDeg, sOut⟩
    TrinomialParamsValid 16 144 t_step tp layoutInitState := by
  subst ht
  have hfr := layoutInitState_spec.2.1
  have hpk144 : packedWords 144 1 16 = 11 := by decide
  have hpk16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hpk18 : packedWords (6 * 3) 1 16 = 4 := by decide
  refine ⟨rfl, by decide, by
      dsimp only
      decide,
    by
      dsimp only
      decide,
    by
      dsimp only
      decide,
    by
      dsimp only
      decide,
    by
      dsimp only
      decide,
    by
      dsimp only
      decide,
    ?_, hs, hsb, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, Or.inl (by
      dsimp only
      rw [hpk144]
      decide),
    Or.inl (by
      dsimp only
      rw [hpk16]
      decide)⟩ <;> dsimp only <;>
    first
      | exact lt_of_le_of_lt hk (by decide)
      | (rw [hfr, hpk144]
         decide)
      | (rw [hpk144]
         decide)
      | (rw [hfr, hpk16]
         decide)
      | (rw [hpk16]
         decide)
      | (rw [hfr, hpk18]
         decide)
      | (rw [hpk18]
         decide)

/-- Non-vacuous concrete `RouterLevelLayout` witness on `witnessTree` at `ℓ = 0` (`t_step = 1`,
`kDeg = 20`, `streamBase = 1`, `bitOff = 0`, `n_clmul = 0`, `w = 16`, `totalBits = 144`). -/
theorem witnessTree_routerLevelLayout :
    let rp : RouterEvalParams := ⟨0, witnessDt, ⟨16, 1, 0, 20, 2, 28, 1, 3, 20, 1⟩⟩
    RouterLevelLayout witnessTree 0 1 0 0 16 144 rp layoutInitState := by
  intro rp
  have ht : trinomialStep (witnessTree.routerRightUniv 0) (witnessTree.branchBits 0) = 1 := by
    rw [trinomialStep, trinomialStepAux]
    simp only [witnessTree, TreeSchedule.routerRightUniv, trinomialTargetBits, ite_true]
    rw [trinomialStepAux]
    decide
  refine ⟨⟨fun h1 => by simp [rp] at h1, fun h => absurd h witnessTree_not_doubleTab_zero⟩,
    fun h => absurd h witnessTree_not_doubleTab_zero, fun _ => ?_⟩
  have hvp := layout_tp_valid (seedBitOff := 0) (kDeg := 20) (sOut := 1) (t_step := 1)
    (by decide) (by decide) (by decide) rfl
  exact ⟨by
      rw [ht]
      exact hvp,
    layoutInitState_spec.1, rfl, rfl,
    by
      dsimp only [rp]
      rw [ht]
      decide,
    by
      dsimp only [rp]
      rw [ht]
      decide,
    by
      dsimp only [rp]
      rw [FeistelPerm.childRouterHalfInd_eq]
      decide,
    rfl⟩

/-- Non-vacuous concrete `IdLevelLayout` witness on `witnessTree` at `ℓ = 1` (`t_step = 1`,
`kDeg = 2`, `streamBase = 1`, `bitOff = 120 + u₁ * 12`, `n_clmul = 0`, `totalBits = 144`). -/
theorem witnessTree_idLevelLayout (u1 : ℕ) (hu1 : u1 < 2) :
    let tp : TrinomialEvalParams := ⟨16, 1, 120 + u1 * 12, 20, 2, 28, 1, 3, 2, 3⟩
    IdLevelLayout witnessTree 1 1 (120 + u1 * 12) 0 16 144 tp layoutInitState := by
  intro tp
  have ht : trinomialStep (witnessTree.idCompRightUniv 1) (witnessTree.idBits 1) = 1 := by
    rw [trinomialStep, trinomialStepAux]
    simp only [witnessTree, TreeSchedule.idCompRightUniv, trinomialTargetBits, le_refl, ite_true]
    rw [trinomialStepAux]
    decide
  have hvp := layout_tp_valid (seedBitOff := 120 + u1 * 12) (kDeg := 2) (sOut := 3) (t_step := 1)
    (by omega) (by decide) (by decide) rfl
  exact ⟨by
      rw [ht]
      exact hvp,
    layoutInitState_spec.1, rfl, rfl,
    by
      dsimp only [tp]
      rw [ht]
      decide,
    by
      dsimp only [tp]
      rw [ht]
      decide,
    rfl, rfl⟩

/-- End-to-end concrete instantiation of `primZeroToCoordOneGenProg_refines` on `witnessTree`,
`witnessTree_routerLevelLayout`, and `witnessTree_idLevelLayout`. -/
theorem test_primZeroToCoordOne_refines_witness :
    let rp : RouterEvalParams := ⟨0, witnessDt, ⟨16, 1, 0, 20, 2, 28, 1, 3, 20, 1⟩⟩
    let p : PrimZeroOneParams := ⟨rp, 120, 12, 3, ⟨16, 1, 0, 20, 2, 28, 1, 3, 2, 3⟩⟩
    let seeds : witnessTree.SeedAssignment := ⟨fun ℓ _ u =>
      if h0 : ℓ = 0 then h0 ▸ extractNodeSeed witnessTree 0 1 0 0 16 layoutInitState.mem
      else if h1 : ℓ = 1 then
        h1 ▸ extractNodeSeed witnessTree 1 1 (120 + u.val * 12) 0 16 layoutInitState.mem
      else extractNodeSeed witnessTree ℓ 1 (144 + u.val * 12) 0 16 layoutInitState.mem⟩
    let c := seeds.primOneToCoordOneEquiv
      (seeds.primZeroToOneEquiv
        (⟨0, witnessTree.numNodes_pos 0⟩, (⟨1, by decide⟩, ⟨5, by decide⟩)))
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c.node.val * p.lvl1NodeSeedBits }
    Memory.FramedTriple 16 layoutInitState (primZeroToCoordOneGenProg (p, (1, 5)))
      (routerRoundCost p.topRouter + trinomialEvalCost tp1.halfLimbs tp1.kDeg)
      (routerScratchSet 16 p.topRouter ∪ triScratchSet 16 tp1)
      fun r t => r = ⟨c.node.val, c.id.val, c.quot.val⟩ ∧
        t.frontier = layoutInitState.frontier ∧ Memory.WellFormed 16 t := by
  intro rp p seeds c tp1
  have hpk144 : packedWords 144 1 16 = 11 := by decide
  have hpk16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hp18 : packedWords (6 * 3) 1 16 = 4 := by decide
  have hnum1 : witnessTree.numNodes 1 = 2 := by decide
  exact primZeroToCoordOneGenProg_refines seeds (xL := ⟨1, by decide⟩) (xR := ⟨5, by decide⟩)
    rfl witnessTree_routerLevelLayout (by decide) rfl
    (by
      dsimp only [seeds]
      rw [dite_eq_right (by decide), dite_eq_left rfl])
    (witnessTree_idLevelLayout c.node.val (hnum1 ▸ c.node.isLt))
    layoutInitState_spec.2.2
    (fun a ha hmem => by
      simp only [p, rp, routerScratchSet, triScratchSet, ite_eq_right (by decide : (0 : ℕ) ≠ 1),
        Set.mem_Ico] at ha hmem
      rw [hp18] at ha
      rw [hpk144] at hmem
      omega)
    (fun a ha hmem => by
      simp only [p, rp, routerScratchSet, triScratchSet, ite_eq_right (by decide : (0 : ℕ) ≠ 1),
        Set.mem_Ico] at ha hmem
      rw [hp18] at ha
      rw [hpk16] at hmem
      omega)

end CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoordPrim

end
