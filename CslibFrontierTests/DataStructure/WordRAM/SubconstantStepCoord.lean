/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
public import CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval
public import CslibFrontierTests.DataStructure.WordRAM.SubconstantRouterEval

/-!
# Concrete and Native Word-RAM Tests for `StepCoordProg`

Tests `StepCoordProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via plain
`public import` reusing `SubconstantTrinomialEval` and `SubconstantRouterEval` fixtures:

* non-degenerate `PrimZeroToCoordOnePre 16` and `CoordOneToPrimZeroPre 16` safety witnesses with
  nonzero `lvl1NodeSeedBits = 12`, `u₁ = 1 ≠ 0`, and disjoint router/compressor bitstream slices;
* concrete ground-term round-trip verification of `primZeroOne_roundtrip_framedTriple`;
* non-degenerate `StepCoordFwdPre 16` and `StepCoordInvPre 16` safety witnesses with nonzero
  seed widths (`parentNodeSeedBits = 12`, `parentIdSeedBits = 12`, `childNodeSeedBits = 6`),
  `u_m = 1 ≠ 0`, and disjoint router/compressor bitstream slices;
* concrete ground-term round-trip verification of `stepCoord_roundtrip_framedTriple`;
* native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via `realizes_stepCoordFwdGen`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoord

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval
open CslibFrontierTests.DataStructure.WordRAM.SubconstantRouterEval

/-- Concrete 2-bit trinomial witness template parameterized by `seedBitOff`. -/
abbrev witnessTp2At (off : ℕ) : TrinomialEvalParams :=
  ⟨16, 1, off, 10, 2, 18, 1, 3, 2, 2⟩

/-- Non-degenerate level `0 ↔ 1` parameters (`lvl1NodeSeedBits = 12`, router at `[13, 25)`,
child compressor at `[25 + 12 * u₁, 37 + 12 * u₁)`). -/
abbrev witnessPzo : PrimZeroOneParams :=
  ⟨witnessRp, 25, 12, 2, witnessTp2At 0⟩

/-- Non-degenerate edge `m ↔ m + 1` parameters (`parentNodeSeedBits = 12`, `parentIdSeedBits = 12`,
`childNodeSeedBits = 6`, router `sOut = branchBitsM = 2`). -/
abbrev witnessSp : StepCoordParams :=
  ⟨2, 2, 2, 1, 12, 12, 15, 6, { witnessRp with tri := witnessTp2At 0 }, witnessTp2At 0⟩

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

private theorem scratch_union_disj (rp : RouterEvalParams)
    (hut : rp.usesDoubleTab ≠ 1) (hsc : rp.tri.scratchBase = 18) :
    (∀ a ∈ routerScratchSet 16 rp ∪ triScratchSet 16 (witnessTp2At 0),
      ¬(1 ≤ a ∧ a < 1 + packedWords 77 1 16)) ∧
    (∀ a ∈ routerScratchSet 16 rp ∪ triScratchSet 16 (witnessTp2At 0),
      ¬(10 ≤ a ∧ a < 10 + packedWords 16 4 16)) := by
  have hp77 : packedWords 77 1 16 = 7 := by decide
  have hp16 : packedWords 16 4 16 = 6 := by decide
  constructor <;> intro a ha hmem
  · rcases ha with ha | ha
    · simp only [routerScratchSet, triScratchSet, ite_eq_right hut, hsc, Set.mem_Ico] at ha
      omega
    · simp only [triScratchSet, Set.mem_Ico] at ha
      omega
  · rcases ha with ha | ha
    · simp only [routerScratchSet, triScratchSet, ite_eq_right hut, hsc, Set.mem_Ico] at ha
      omega
    · simp only [triScratchSet, Set.mem_Ico] at ha
      omega

/-- Non-degenerate `PrimZeroToCoordOnePre 16` safety witness (`lvl1NodeSeedBits = 12`,
`u₁ = 1 ≠ 0`, top router at `[13, 25)` and level-1 compressor at `[37, 49)`). -/
theorem test_primZeroToCoordOne_pre :
    let θ₀ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f0 := (trinomialPolyHash 1 2 64 4 θ₀ ⟨10, by decide⟩).val
    let xL := f0 ^^^ 1
    PrimZeroToCoordOnePre 16 (witnessPzo, (xL, 10)) tabInitState := by
  intro θ₀ f0 xL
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
    dsimp only [witnessPzo] at hu1
    rw [hu1, hf0_eq]
    change (f0 ^^^ 1) ^^^ f0 = 1
    rw [Nat.xor_comm f0 1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hvp1 := trinomial_witness_valid_at (seedBitOff := 37) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  have htab1 := hvpR.clmulTabRep_of_modifies tabInitState_spec.1
    (by simpa [routerScratchSet] using hmodR)
  refine ⟨hu1_eq ▸ by decide, hu1_eq ▸ by decide, 77, 1, ?_, htab1, by decide, by decide,
    by decide⟩
  simpa only [witnessPzo, hu1_eq] using hvp1.with_frontier hfrR

/-- Non-degenerate `CoordOneToPrimZeroPre 16` safety witness (`lvl1NodeSeedBits = 12`,
`u₁ = 1 ≠ 0`, level-1 compressor at `[37, 49)`, top router at `[13, 25)`). -/
theorem test_coordOneToPrimZero_pre :
    CoordOneToPrimZeroPre 16 (witnessPzo, ⟨1, 3, 2⟩) tabInitState := by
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
  have h8 : (2 <<< witnessPzo.idBits1 : ℕ) = 8 := rfl
  dsimp only [Fits, witnessPzo]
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
    let θ₀ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f0 := (trinomialPolyHash 1 2 64 4 θ₀ ⟨10, by decide⟩).val
    let xL := f0 ^^^ 1
    Memory.FramedTriple 16 tabInitState
      (do
        let c ← primZeroToCoordOneGenProg (witnessPzo, (xL, 10))
        coordOneToPrimZeroGenProg (witnessPzo, c))
      (routerRoundCost witnessRp + trinomialEvalCost 3 2 +
        (trinomialEvalCost 3 2 + routerRoundCost witnessRp))
      (routerScratchSet 16 witnessRp ∪ triScratchSet 16 (witnessTp2At 37))
      fun r t => r = (xL, 10) ∧ t.frontier = tabInitState.frontier ∧
        Memory.WellFormed 16 t := by
  intro θ₀ f0 xL
  have hvpR := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hvp1 := trinomial_witness_valid_at (seedBitOff := 37) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  have hu1 : xL ^^^ f0 = 1 := by
    change (f0 ^^^ 1) ^^^ f0 = 1
    rw [Nat.xor_comm f0 1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hd_s := router_mem_disj_scratch witnessRp (by decide) rfl
  have hd_u := scratch_union_disj witnessRp (by decide) rfl
  have hft := primZeroOne_roundtrip_framedTriple (w := 16) (totalBitsR := 77) (t_stepR := 1)
    (U_R := 64) (totalBitsI := 77) (t_stepI := 1) (U_I := 64)
    (xL := xL) (xR := ⟨10, by decide⟩) (p := witnessPzo) (s₀ := tabInitState)
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpR, tabInitState_spec.1, by decide, by decide, by decide,
      fun a ha => hd_u.1 a (Or.inr ha), fun a ha => hd_u.2 a (Or.inr ha)⟩)
    f0 rfl (by simpa only [witnessPzo, hu1] using hvp1) tabInitState_spec.1
    (by decide) (by decide) (by decide) (by decide) tabInitState_spec.2.2.1
    hd_s.1 hd_s.2 hd_u.1 hd_u.2
    (fun h1 => by simp at h1)
    (fun _ => hd_u.1) (fun _ => hd_u.2)
  simpa only [witnessPzo, hu1] using hft

/-- Non-degenerate `StepCoordFwdPre 16` safety witness (`u_m = 1 ≠ 0`, `parentNodeSeedBits = 12`,
`parentIdSeedBits = 12`, `childNodeSeedBits = 6`, router `[25, 37)`, compressor `[39, 69)`). -/
theorem stepCoord_fwd_pre :
    StepCoordFwdPre 16 (witnessSp, ⟨1, 41, 3⟩) tabInitState := by
  have hvpR := trinomial_witness_valid_at (seedBitOff := 25) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  let rp := setRouterBitOff witnessSp.routerTemplate 25
  have hrPre : RouterRoundPre 16 (rp, 10) tabInitState := by
    dsimp only [RouterRoundPre, rp, setRouterBitOff, witnessSp, witnessRp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, hvpR, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hftR := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := rp) (z := ⟨10, by decide⟩) (s₀ := tabInitState)
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpR, tabInitState_spec.1, by decide, by decide, by decide⟩)
    tabInitState_spec.2.2.1
  obtain ⟨_, _, hmodR, -, hrR, hfrR, _⟩ := framedTriple_iff.mp hftR
  rw [clientResult_width] at hrR
  rw [clientState_width] at hmodR hfrR
  refine ⟨by decide, by decide, by decide, by decide, hrPre, fun u_next hu_eq => ?_⟩
  have hf_lt : (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (rp, 10)) < 4 := by
    rw [hrR (by simp)]
    exact Fin.isLt _
  have hu_bd : 4 ≤ u_next ∧ u_next < 8 := by
    have h1 := hu_eq
    dsimp only [witnessSp] at h1
    rw [show (1 + 1 * 12 + 12 : ℕ) = 25 from rfl, show (41 >>> 2 : ℕ) = 10 from rfl,
      show (1 <<< 2 : ℕ) = 4 from rfl, show (41 &&& (2 ^ 2 - 1) : ℕ) = 1 from rfl] at h1
    have hxor : (1 ^^^ (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (rp, 10))) <
        4 := Nat.xor_lt_two_pow (n := 2) (by decide) hf_lt
    dsimp only [rp, witnessSp, witnessRp] at hxor
    omega
  have hvpI := trinomial_witness_valid_at (seedBitOff := 15 + u_next * 6) (kDeg := 2) (sOut := 2)
    (by omega) (by decide) (by decide)
  dsimp only [Fits, witnessSp]
  exact ⟨by omega, by omega, 77, 1, hvpI.with_frontier hfrR,
    hvpR.clmulTabRep_of_modifies tabInitState_spec.1 hmodR, by decide, by decide, by decide⟩

/-- Non-degenerate `StepCoordInvPre 16` safety witness (`u_next = 5`, `u_m = 1 ≠ 0`,
compressor `[45, 57)`, router `[25, 37)`). -/
theorem stepCoord_inv_pre :
    StepCoordInvPre 16 (witnessSp, ⟨5, 2, 6⟩) tabInitState := by
  have hvpI := trinomial_witness_valid_at (seedBitOff := 45) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  have hvpR := trinomial_witness_valid_at (seedBitOff := 25) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  refine ⟨by decide, by decide, by decide, by decide,
    ⟨77, 1, hvpI, tabInitState_spec.1, by decide, by decide, by decide⟩, fun primL hpL => ?_⟩
  have hftI := idCompressorGenProg_framedTriple (U := 64) (xL := 2) hvpI
    tabInitState_spec.2.2.1 tabInitState_spec.1 (z := ⟨2, by decide⟩)
    (by decide) (by decide) (by decide)
  obtain ⟨_, _, hmodI, hrI, hfrI, hwfI⟩ := framedTriple_iff.mp hftI
  rw [clientResult_width] at hrI
  rw [clientState_width] at hmodI hfrI hwfI
  have hpL' : primL = ((Memory.spec 0).clientResult tabInitState
      (idCompressorGenProg (witnessTp2At 45, (2, 2)))).1 := hpL
  dsimp only [witnessTp2At] at hrI hpL'
  have hpL_lt : primL < 4 := by
    have hp := hpL'.trans (congrArg Prod.fst hrI)
    dsimp only at hp
    rw [hp]
    exact Nat.xor_lt_two_pow (n := 2) (by decide) (Fin.isLt _)
  let rp := setRouterBitOff witnessSp.routerTemplate 25
  have h25 : witnessSp.parentBaseBitOff + (5 >>> witnessSp.branchBitsM) *
      witnessSp.parentNodeSeedBits + witnessSp.parentIdSeedBits = 25 := rfl
  have h45 : witnessSp.childBaseBitOff + 5 * witnessSp.childNodeSeedBits = 45 := rfl
  have h2 : (6 &&& (2 ^ witnessSp.remBitsM - 1) : ℕ) = 2 := by decide
  have h8 : (2 <<< witnessSp.idBitsSucc : ℕ) = 8 := rfl
  dsimp only [Fits]
  rw [h25, h45, h2, h8]
  have hfit8 : Fits 16 (primL + 8) := by
    dsimp only [Fits]
    omega
  have hdeg8 : primL + 8 < 2 ^ (2 * 3 ^ 1) := by omega
  have hrPre : RouterRoundPre 16 (rp, primL + 8)
      ((Memory.spec 0).clientState tabInitState
      (idCompressorGenProg (witnessTp2At 45, (2, 2)))) := by
    dsimp only [RouterRoundPre, EvalTrinomialPre, Fits, rp, setRouterBitOff, witnessSp, witnessRp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, hvpR.with_frontier hfrI, hvpI.clmulTabRep_of_modifies tabInitState_spec.1 hmodI,
      hfit8, hdeg8, by decide⟩
  have hftR := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := rp) (z := ⟨primL + 8, by omega⟩)
    (s₀ := (Memory.spec 0).clientState tabInitState
      (idCompressorGenProg (witnessTp2At 45, (2, 2))))
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpR.with_frontier hfrI, hvpI.clmulTabRep_of_modifies tabInitState_spec.1 hmodI,
      hfit8, hdeg8, by decide⟩)
    hwfI
  obtain ⟨_, _, _, _, hrR, _⟩ := framedTriple_iff.mp hftR
  rw [clientResult_width] at hrR
  have hf_lt : (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState tabInitState
        (idCompressorGenProg (witnessTp2At 45, (2, 2))))
      (routerRoundGenProg (rp, primL + 8)) < 4 := by
    rw [hrR (by simp)]
    exact Fin.isLt _
  have hxL_lt : (5 &&& (2 ^ 2 - 1)) ^^^
      (Memory.spec 0).clientResult
        ((Memory.spec 0).clientState tabInitState
          (idCompressorGenProg (witnessTp2At 45, (2, 2))))
        (routerRoundGenProg (rp, primL + 8)) < 4 :=
    Nat.xor_lt_two_pow (n := 2) (by decide) hf_lt
  refine ⟨hfit8, hrPre, ?_⟩
  dsimp only [rp, setRouterBitOff, witnessSp, witnessRp, witnessTp2At] at hxL_lt ⊢
  omega

/-- Ground-term round-trip verification of `stepCoord_roundtrip_framedTriple` on `(witnessSp,
⟨1, 41, 1⟩)` (`primR = 2 < 2 ^ 2`, router `[25, 37)`, compressor `[15 + 6 * u_next, ...)`). -/
theorem test_stepCoord_roundtrip :
    let rp := setRouterBitOff witnessSp.routerTemplate 25
    let θR := extractTrinomialSeed 1 25 1 3 2 1 16 rfl tabInitState.mem
    let f_r := (trinomialPolyHash 1 2 64 2 θR ⟨10, by decide⟩).val
    let u_next := (1 <<< 2) + (1 ^^^ f_r)
    Memory.FramedTriple 16 tabInitState
      (do
        let c' ← stepCoordFwdGenProg (witnessSp, ⟨1, 41, 1⟩)
        stepCoordInvGenProg (witnessSp, c'))
      (routerRoundCost rp + trinomialEvalCost 3 2 +
        (trinomialEvalCost 3 2 + routerRoundCost rp))
      (routerScratchSet 16 rp ∪ triScratchSet 16 (witnessTp2At (15 + u_next * 6)))
      fun r t => r = ⟨1, 41, 1⟩ ∧ t.frontier = tabInitState.frontier ∧
        Memory.WellFormed 16 t := by
  intro rp θR f_r u_next
  have hvpR := trinomial_witness_valid_at (seedBitOff := 25) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  have hu_bd : 4 ≤ u_next ∧ u_next < 8 := by
    have hf_lt : f_r < 4 := Fin.isLt _
    have hxor : (1 ^^^ f_r) < 4 := Nat.xor_lt_two_pow (n := 2) (by decide) hf_lt
    dsimp only [u_next]
    omega
  have hvpI := trinomial_witness_valid_at (seedBitOff := 15 + u_next * 6) (kDeg := 2) (sOut := 2)
    (by omega) (by decide) (by decide)
  have hd_s := router_mem_disj_scratch rp (by decide) rfl
  have hd_u := scratch_union_disj rp (by decide) rfl
  exact stepCoord_roundtrip_framedTriple (w := 16) (totalBitsR := 77) (t_stepR := 1)
    (U_R := 64) (totalBitsI := 77) (t_stepI := 1) (U_I := 64)
    (sp := witnessSp) (c := ⟨1, 41, 1⟩) (hxR_lt := by decide) (by decide)
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpR, rfl, tabInitState_spec.1, by decide, by decide, by decide,
      fun a ha => hd_u.1 a (Or.inr ha), fun a ha => hd_u.2 a (Or.inr ha)⟩)
    f_r rfl hvpI tabInitState_spec.1 (by decide) (by decide) (by decide) (by decide)
    tabInitState_spec.2.2.1 hd_s.1 hd_s.2 hd_u.1 hd_u.2
    (fun h1 => by simp at h1)
    (fun _ => hd_u.1) (fun _ => hd_u.2)

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via `realizes_stepCoordFwdGen`
on `(witnessSp, ⟨1, 41, 3⟩)`. -/
theorem test_native_stepCoordFwd_execWithin :
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 39 → Fin r) (res : Fin 3 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode (witnessSp, (⟨1, 41, 3⟩ : LevelCoordWord)) ∧
      x = mkTestData f tabInitState.frontier
        (WordEncoding.encode (witnessSp, (⟨1, 41, 3⟩ : LevelCoordWord))) tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      4 ≤ y.regs (res 0) ∧ y.regs (res 0) < 8 ∧ y.regs (res 1) < 4 ∧
      y.regs (res 2) = 14 ∧ y.regs f = 26 ∧ y ≠ x := by
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_stepCoordFwdGen
  have hvpR := trinomial_witness_valid_at (seedBitOff := 25) (kDeg := 2) (sOut := 2)
    (by decide) (by decide) (by decide)
  let rp := setRouterBitOff witnessSp.routerTemplate 25
  let θR := extractTrinomialSeed 1 25 1 3 2 1 16 rfl tabInitState.mem
  let f_r := (trinomialPolyHash 1 2 64 2 θR ⟨10, by decide⟩).val
  let u_next := (1 <<< 2) + (1 ^^^ f_r)
  have hu_bd : 4 ≤ u_next ∧ u_next < 8 := by
    have hf_lt : f_r < 4 := Fin.isLt _
    have hxor : (1 ^^^ f_r) < 4 := Nat.xor_lt_two_pow (n := 2) (by decide) hf_lt
    dsimp only [u_next]
    omega
  have hvpI := trinomial_witness_valid_at (seedBitOff := 15 + u_next * 6) (kDeg := 2) (sOut := 2)
    (by omega) (by decide) (by decide)
  have hd_s := router_mem_disj_scratch rp (by decide) rfl
  have hft := stepCoordFwdGenProg_framedTriple (w := 16) (totalBitsR := 77) (t_stepR := 1)
    (U_R := 64) (totalBitsI := 77) (t_stepI := 1) (U_I := 64)
    (sp := witnessSp) (c := ⟨1, 41, 3⟩) (hxR_lt := by decide)
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpR, tabInitState_spec.1, by decide, by decide, by decide⟩)
    f_r rfl hvpI tabInitState_spec.1 (by decide) (by decide) (by decide) (by decide)
    tabInitState_spec.2.2.1 hd_s.1 hd_s.2
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (witnessSp, ⟨1, 41, 3⟩)
    tabInitState (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1
    stepCoord_fwd_pre hft.validHistory
  obtain ⟨_, _, _, hr_eq, hfr_y, _⟩ := framedTriple_iff.mp hft
  rw [clientResult_width] at hr_eq
  rw [clientState_width] at hfr_y
  have hst : memoryState f y =
      (Memory.spec 0).clientState tabInitState (stepCoordFwdGenProg (witnessSp, ⟨1, 41, 3⟩)) := by
    rw [hm, clientState_width]
  have hy0 : y.regs (res 0) = u_next := by
    have h0 := hout 0
    rw [clientResult_width, hr_eq] at h0
    dsimp only [WordEncoding.encode, encLevelCoordWord] at h0
    exact h0
  have hy1 : y.regs (res 1) < 4 := by
    have h1 := hout 1
    rw [clientResult_width, hr_eq] at h1
    dsimp only [WordEncoding.encode, encLevelCoordWord] at h1
    rw [h1]
    exact Nat.xor_lt_two_pow (n := 2) (by decide) (Fin.isLt _)
  have hy2 : y.regs (res 2) = 14 := by
    have h2 := hout 2
    rw [clientResult_width, hr_eq] at h2
    dsimp only [WordEncoding.encode, encLevelCoordWord] at h2
    exact h2
  have hfr_eq : y.regs f = 26 := (congrArg Memory.State.frontier hst).trans
    (hfr_y.trans tabInitState_spec.2.1)
  have hfr26 : tabInitState.frontier = 26 := tabInitState_spec.2.1
  exact ⟨r, C * (memoryCost (stepCoordFwdGenProg (witnessSp, ⟨1, 41, 3⟩)) tabInitState + 1),
    f, src, res, c, x, y, hnw, hsrc, hinit, hm_x, hex, hy0 ▸ hu_bd.1, hy0 ▸ hu_bd.2, hy1, hy2,
    hfr_eq, ne_of_reg_ne_init hinit hy2 (by decide) (hfr26 ▸ by decide)
      (fun j => by fin_cases j <;> decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoord

end
