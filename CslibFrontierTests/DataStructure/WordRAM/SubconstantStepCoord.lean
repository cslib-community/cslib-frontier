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

/-!
# Concrete and Native Word-RAM Tests for `StepCoordProg`

Tests `StepCoordProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via plain
`public import`:

* concrete ground-term round-trip verification of `primZeroToCoordOneGenProg_framedTriple` and
  `coordOneToPrimZeroGenProg_framedTriple` on `(5, 10)`;
* concrete ground-term round-trip verification of `stepCoordFwdGenProg_framedTriple` and
  `stepCoordInvGenProg_framedTriple` on `((0, 165), 1)`;
* native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via `realizes_stepCoordFwdGen`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoord

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

/-- Concrete double-tabulation witness parameters. -/
abbrev witnessDt : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
/-- Concrete 4-bit trinomial witness parameters. -/
abbrev witnessTp4 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
/-- Concrete 2-bit trinomial witness parameters. -/
abbrev witnessTp2 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 2⟩
/-- Concrete trinomial-regime router witness parameters. -/
abbrev witnessRp : RouterEvalParams := ⟨0, witnessDt, witnessTp4⟩
/-- Concrete level `0 ↔ 1` coordinate conversion witness parameters. -/
abbrev witnessPzo : PrimZeroOneParams := ⟨witnessRp, 13, 0, 2, witnessTp2⟩
/-- Concrete edge `m ↔ m + 1` step witness parameters. -/
abbrev witnessSp : StepCoordParams := ⟨4, 2, 2, 13, 0, 0, 13, 0, witnessRp, witnessTp2⟩

private theorem router_step_init :
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f0 := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
    let prog := routerRoundGenProg (witnessRp, 10)
    Memory.FramedTriple 16 tabInitState prog (routerRoundCost witnessRp)
      (triScratchSet 16 witnessTp4) fun r t =>
        r = f0 ∧ t.frontier = tabInitState.frontier ∧ Memory.WellFormed 16 t := by
  have hvpRt := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hf := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := witnessRp) (z := ⟨10, by decide⟩) (s₀ := tabInitState)
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpRt, tabInitState_spec.1, by decide, by decide, by decide⟩)
    tabInitState_spec.2.2.1
  exact (hf.mono le_rfl fun _ t ⟨_, h1, h2, h3⟩ => ⟨h1 (by simp), h2, h3⟩).frame_mono
    (by simp [routerScratchSet, triScratchSet])

private theorem id_step_from {xL : ℕ} {s : Memory.State}
    (hmod : Memory.Modifies (triScratchSet 16 witnessTp4) tabInitState s)
    (hfr : s.frontier = tabInitState.frontier) (hwf : Memory.WellFormed 16 s) :
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f1 := (trinomialPolyHash 1 2 64 2 θ ⟨2, by decide⟩).val
    Memory.FramedTriple 16 s (idCompressorGenProg (witnessTp2, (xL, 2)))
      (trinomialEvalCost 3 2) (triScratchSet 16 witnessTp4) fun r t =>
        r = (xL ^^^ f1, 2) ∧ t.frontier = s.frontier ∧ Memory.WellFormed 16 t := by
  have hvpRt := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hvpId₀ := trinomial_witness_valid (kDeg := 2) (sOut := 2) (by decide) (by decide)
  have hf := idCompressorGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (xL := xL) (hvpId₀.with_frontier hfr) hwf
    (hvpRt.clmulTabRep_of_modifies tabInitState_spec.1 hmod)
    (z := ⟨2, by decide⟩) (by decide) (by decide) (by decide)
  have hθ := extractTrinomialSeed_of_modifies hvpId₀ rfl
    (show Memory.Modifies (triScratchSet 16 _) _ _ from hmod)
  refine (hf.mono le_rfl fun _ _ ⟨h1, h2, h3⟩ => ?_).frame_mono (by simp [triScratchSet])
  rw [h1]
  exact ⟨Prod.ext (congrArg (fun a => xL ^^^ (trinomialPolyHash 1 2 64 2 a ⟨2, _⟩).val) hθ) rfl,
    h2, h3⟩

private theorem router_step_from {s : Memory.State}
    (hmod : Memory.Modifies (triScratchSet 16 witnessTp4) tabInitState s)
    (hfr : s.frontier = tabInitState.frontier) (hwf : Memory.WellFormed 16 s) :
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f0 := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
    Memory.FramedTriple 16 s (routerRoundGenProg (witnessRp, 10)) (routerRoundCost witnessRp)
      (triScratchSet 16 witnessTp4) fun r t =>
        r = f0 ∧ t.frontier = s.frontier ∧ Memory.WellFormed 16 t := by
  have hvpRt := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hf := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := witnessRp) (z := ⟨10, by decide⟩) (s₀ := s)
    (fun h1 => by simp at h1)
    (fun _ => ⟨hvpRt.with_frontier hfr, hvpRt.clmulTabRep_of_modifies tabInitState_spec.1 hmod,
      by decide, by decide, by decide⟩) hwf
  have hθ := extractTrinomialSeed_of_modifies hvpRt rfl hmod
  refine (hf.mono le_rfl fun _ _ ⟨_, h1, h2, h3⟩ => ?_).frame_mono
    (by simp [routerScratchSet, triScratchSet])
  have h1' := h1 (by simp)
  dsimp only at h1'
  rw [hθ] at h1'
  exact ⟨h1', h2, h3⟩

private theorem primZero_fwd_eval :
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f0 := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
    let f1 := (trinomialPolyHash 1 2 64 2 θ ⟨2, by decide⟩).val
    let st := (Memory.spec 0).clientState tabInitState
      (primZeroToCoordOneGenProg (witnessPzo, (5, 10)))
    (Memory.spec 0).clientResult tabInitState
      (primZeroToCoordOneGenProg (witnessPzo, (5, 10))) = ((5 ^^^ f0, 2 ^^^ f1), 2) ∧
    st.frontier = 26 ∧ Memory.WellFormed 16 st ∧
    Memory.Modifies (triScratchSet 16 witnessTp4) tabInitState st := by
  intro θ f0 f1 st
  obtain ⟨_, _, hmod₁, _, hfr₁, hwf₁⟩ := framedTriple_iff.mp router_step_init
  rw [clientState_width] at hmod₁ hfr₁ hwf₁
  have hF := primZeroToCoordOneGenProg_framedTriple (w := 16) (xL := 5) (xR := 10)
    (p := witnessPzo) (s₀ := tabInitState)
    (SR := triScratchSet 16 witnessTp4) (SI := triScratchSet 16 witnessTp4)
    (f0 := f0) (f1 := 2 ^^^ f1) router_step_init
    (fun t₁ ht₁ => by
      dsimp only at ht₁ ⊢
      rw [Nat.mul_zero, Nat.add_zero,
        show (10 &&& 2 ^ 2 - 1, 10 >>> 2) = (2, 2) from by decide]
      change t₁ = (Memory.spec 0).clientState tabInitState (routerRoundGenProg (witnessRp, 10))
        at ht₁
      subst ht₁
      exact id_step_from hmod₁ hfr₁ hwf₁)
  obtain ⟨_, _, hmod_F, hr_F, hfr_F, hwf_F⟩ := framedTriple_iff.mp hF
  rw [clientResult_width] at hr_F
  rw [clientState_width] at hmod_F hfr_F hwf_F
  refine ⟨?_, hfr_F.trans tabInitState_spec.2.1, hwf_F, ?_⟩
  · rw [hr_F, show 10 >>> 2 = 2 from by decide]
  simpa only [Set.union_self] using hmod_F

/-- Behavioral round-trip verification of `primZeroToCoordOneGenProg_framedTriple` and
`coordOneToPrimZeroGenProg_framedTriple` on `(5, 10)`. -/
theorem test_primZeroOne_roundtrip :
    let fwdRes := (Memory.spec 0).clientResult tabInitState
      (primZeroToCoordOneGenProg (witnessPzo, (5, 10)))
    let st := (Memory.spec 0).clientState tabInitState
      (primZeroToCoordOneGenProg (witnessPzo, (5, 10)))
    (Memory.spec 0).clientResult st (coordOneToPrimZeroGenProg (witnessPzo, fwdRes)) =
      (5, 10) := by
  intro fwdRes st
  obtain ⟨hfwd, hfr_st, hwf_st, hmod_st⟩ := primZero_fwd_eval
  set θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
  set f0 := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
  set f1 := (trinomialPolyHash 1 2 64 2 θ ⟨2, by decide⟩).val
  have hfr_eq : st.frontier = tabInitState.frontier := hfr_st.trans tabInitState_spec.2.1.symm
  have hI := id_step_from (xL := 2 ^^^ f1) hmod_st hfr_eq hwf_st
  have hprim : (2 ^^^ f1) ^^^ f1 = 2 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  obtain ⟨_, _, hmod₁, _, hfr₁, hwf₁⟩ := framedTriple_iff.mp hI
  rw [clientState_width (w := 16)] at hmod₁ hfr₁ hwf₁
  have hInv := coordOneToPrimZeroGenProg_framedTriple (w := 16) (u1 := 5 ^^^ f0)
    (id1 := 2 ^^^ f1) (q1 := 2) (p := witnessPzo) (s₀ := st)
    (SI := triScratchSet 16 witnessTp4) (SR := triScratchSet 16 witnessTp4)
    (primL := 2) (f0 := f0)
    (by
      dsimp only
      simp only [Nat.mul_zero, Nat.add_zero]
      exact hI.mono le_rfl fun _ _ ⟨h1, h2, h3⟩ =>
        ⟨(congrArg Prod.fst h1).trans hprim, h2, h3⟩)
    (fun t₁ ht₁ => by
      dsimp only at ht₁ ⊢
      simp only [Nat.mul_zero, Nat.add_zero] at ht₁ ⊢
      change t₁ = (Memory.spec 0).clientState st
        (idCompressorGenProg (witnessTp2, (2 ^^^ f1, 2))) at ht₁
      rw [show 2 + 2 <<< 2 = 10 from by decide]
      subst ht₁
      exact router_step_from (hmod_st.trans hmod₁) (hfr₁.trans hfr_eq) hwf₁)
  obtain ⟨_, _, _, hr_Inv, _⟩ := framedTriple_iff.mp hInv
  rw [clientResult_width] at hr_Inv
  dsimp only [fwdRes]
  rw [hfwd, hr_Inv]
  simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  decide

private theorem stepCoord_fwd_ft :
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f_r := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
    let f_id := (trinomialPolyHash 1 2 64 2 θ ⟨2, by decide⟩).val
    Memory.FramedTriple 16 tabInitState (stepCoordFwdGenProg (witnessSp, ((0, 165), 1)))
      (routerRoundCost (setRouterBitOff witnessSp.routerTemplate 13) + trinomialEvalCost 3 2)
      (triScratchSet 16 witnessTp4) fun r t =>
        r = ((5 ^^^ f_r, 2 ^^^ f_id), 6) ∧
        t.frontier = tabInitState.frontier ∧ Memory.WellFormed 16 t := by
  intro θ f_r f_id
  obtain ⟨_, _, hmod₁, _, hfr₁, hwf₁⟩ := framedTriple_iff.mp router_step_init
  rw [clientState_width] at hmod₁ hfr₁ hwf₁
  have hF := stepCoordFwdGenProg_framedTriple (w := 16) (u_m := 0) (id_m := 165) (q_m := 1)
    (sp := witnessSp) (s₀ := tabInitState)
    (SR := triScratchSet 16 witnessTp4) (SI := triScratchSet 16 witnessTp4)
    (f_r := f_r) (id_next := 2 ^^^ f_id)
    (by
      dsimp only
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [show setRouterBitOff witnessRp 13 = witnessRp from rfl,
        show 165 >>> 4 = 10 from by decide]
      exact router_step_init)
    (fun t₁ ht₁ => by
      dsimp only at ht₁ ⊢
      simp only [Nat.mul_zero, Nat.add_zero] at ht₁ ⊢
      rw [show 165 >>> 4 = 10 from by decide] at ht₁ ⊢
      rw [show (10 &&& 2 ^ 2 - 1, 10 >>> 2) = (2, 2) from by decide]
      change t₁ = (Memory.spec 0).clientState tabInitState (routerRoundGenProg (witnessRp, 10))
        at ht₁
      subst ht₁
      exact (id_step_from hmod₁ hfr₁ hwf₁).mono le_rfl fun _ _ ⟨h1, h2, h3⟩ =>
        ⟨congrArg Prod.fst h1, h2, h3⟩)
  have hF' : Memory.FramedTriple 16 tabInitState
      (stepCoordFwdGenProg (witnessSp, ((0, 165), 1)))
      (routerRoundCost (setRouterBitOff witnessSp.routerTemplate 13) + trinomialEvalCost 3 2)
      (triScratchSet 16 witnessTp4 ∪ triScratchSet 16 witnessTp4) fun r t =>
        r = ((5 ^^^ f_r, 2 ^^^ f_id), 6) ∧
        t.frontier = tabInitState.frontier ∧ Memory.WellFormed 16 t := by
    refine hF.mono le_rfl fun r t ⟨hr, hfr, hwf⟩ => ⟨?_, hfr, hwf⟩
    rw [hr]
    dsimp only
    rw [show 0 <<< 4 = 0 from by decide, Nat.zero_add,
      show 165 &&& 2 ^ 4 - 1 = 5 from by decide,
      show 1 <<< 2 + 165 >>> 4 >>> 2 = 6 from by decide]
  exact hF'.frame_mono (Set.union_self _).le

private theorem stepCoord_fwd_eval :
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f_r := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
    let f_id := (trinomialPolyHash 1 2 64 2 θ ⟨2, by decide⟩).val
    let st := (Memory.spec 0).clientState tabInitState
      (stepCoordFwdGenProg (witnessSp, ((0, 165), 1)))
    (Memory.spec 0).clientResult tabInitState
      (stepCoordFwdGenProg (witnessSp, ((0, 165), 1))) = ((5 ^^^ f_r, 2 ^^^ f_id), 6) ∧
    st.frontier = 26 ∧ Memory.WellFormed 16 st ∧
    Memory.Modifies (triScratchSet 16 witnessTp4) tabInitState st := by
  intro θ f_r f_id st
  obtain ⟨_, _, hmod, hr, hfr, hwf⟩ := framedTriple_iff.mp stepCoord_fwd_ft
  rw [clientResult_width] at hr
  rw [clientState_width] at hmod hfr hwf
  exact ⟨hr, hfr.trans tabInitState_spec.2.1, hwf, hmod⟩

/-- Behavioral round-trip verification of `stepCoordFwdGenProg_framedTriple` and
`stepCoordInvGenProg_framedTriple` on concrete coordinates `((0, 165), 1)`. -/
theorem test_stepCoord_roundtrip :
    let fwdRes := (Memory.spec 0).clientResult tabInitState
      (stepCoordFwdGenProg (witnessSp, ((0, 165), 1)))
    let st := (Memory.spec 0).clientState tabInitState
      (stepCoordFwdGenProg (witnessSp, ((0, 165), 1)))
    (Memory.spec 0).clientResult st (stepCoordInvGenProg (witnessSp, fwdRes)) =
      ((0, 165), 1) := by
  intro fwdRes st
  obtain ⟨hfwd, hfr_st, hwf_st, hmod_st⟩ := stepCoord_fwd_eval
  set θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
  set f_r := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
  set f_id := (trinomialPolyHash 1 2 64 2 θ ⟨2, by decide⟩).val
  have hf_lt : f_r < 16 := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).isLt
  have hu_lt : 5 ^^^ f_r < 16 := Nat.xor_lt_two_pow (show 5 < 2 ^ 4 by decide) hf_lt
  have hu_sh : (5 ^^^ f_r) >>> 4 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hu_lt
  have hfr_eq : st.frontier = tabInitState.frontier := hfr_st.trans tabInitState_spec.2.1.symm
  have hI := id_step_from (xL := 2 ^^^ f_id) hmod_st hfr_eq hwf_st
  have hprim : (2 ^^^ f_id) ^^^ f_id = 2 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  obtain ⟨_, _, hmod₁, _, hfr₁, hwf₁⟩ := framedTriple_iff.mp hI
  rw [clientState_width (w := 16)] at hmod₁ hfr₁ hwf₁
  have hInv := stepCoordInvGenProg_framedTriple (w := 16) (u_next := 5 ^^^ f_r)
    (id_next := 2 ^^^ f_id) (q_next := 6) (sp := witnessSp) (s₀ := st)
    (SI := triScratchSet 16 witnessTp4) (SR := triScratchSet 16 witnessTp4)
    (primL := 2) (f_r := f_r)
    (by
      dsimp only
      simp only [Nat.mul_zero, Nat.add_zero, show 6 &&& 2 ^ 2 - 1 = 2 from by decide]
      exact hI.mono le_rfl fun _ _ ⟨h1, h2, h3⟩ =>
        ⟨(congrArg Prod.fst h1).trans hprim, h2, h3⟩)
    (fun t₁ ht₁ => by
      dsimp only at ht₁ ⊢
      simp only [Nat.mul_zero, Nat.add_zero, show 6 &&& 2 ^ 2 - 1 = 2 from by decide] at ht₁ ⊢
      rw [show setRouterBitOff witnessRp 13 = witnessRp from rfl]
      change t₁ = (Memory.spec 0).clientState st
        (idCompressorGenProg (witnessTp2, (2 ^^^ f_id, 2))) at ht₁
      rw [show 2 + 2 <<< 2 = 10 from by decide]
      subst ht₁
      exact router_step_from (hmod_st.trans hmod₁) (hfr₁.trans hfr_eq) hwf₁)
  obtain ⟨_, _, _, hr_Inv, _⟩ := framedTriple_iff.mp hInv
  rw [clientResult_width] at hr_Inv
  dsimp only [fwdRes]
  rw [hfwd, hr_Inv]
  have hu_mod : (5 ^^^ f_r) &&& (2 ^ 4 - 1) = 5 ^^^ f_r := by
    rw [show 2 ^ 4 - 1 = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4]
    exact Nat.mod_eq_of_lt hu_lt
  simp only [hu_sh, hu_mod, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  decide

private theorem stepCoord_fwd_pre :
    StepCoordFwdPre 16 (witnessSp, ((0, 165), 1)) tabInitState := by
  have hvpRt := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  obtain ⟨_, _, hmod₁, _, hfr₁, _⟩ := framedTriple_iff.mp router_step_init
  rw [clientState_width] at hmod₁ hfr₁
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · dsimp only [RouterRoundPre]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, hvpRt, tabInitState_spec.1, by decide, by decide, by decide⟩
  · intro u_next hu
    have hres := (framedTriple_iff.mp router_step_init).2.2.2.1
    rw [clientResult_width] at hres
    dsimp only at hu hres ⊢
    simp only [Nat.mul_zero, Nat.add_zero] at hu ⊢
    rw [show 165 >>> 4 = 10 from by decide,
      show setRouterBitOff witnessRp 13 = witnessRp from rfl] at hu ⊢
    rw [show 0 <<< 4 = 0 from by decide, Nat.zero_add, hres] at hu
    have hu_lt : u_next < 2 ^ 16 := by
      rw [hu]
      exact Nat.lt_trans (Nat.xor_lt_two_pow (by decide)
        (trinomialPolyHash _ _ _ _ _ _).isLt) (by decide)
    refine ⟨hu_lt, by decide, 77, 1,
      (trinomial_witness_valid (kDeg := 2) (sOut := 2) (by decide) (by decide)).with_frontier hfr₁,
      hvpRt.clmulTabRep_of_modifies tabInitState_spec.1 hmod₁,
      by decide, by decide, by decide⟩

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via
`realizes_stepCoordFwdGen`. -/
theorem test_native_stepCoordFwd_execWithin :
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f_r := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
    let f_id := (trinomialPolyHash 1 2 64 2 θ ⟨2, by decide⟩).val
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 39 → Fin r) (res : Fin 3 → Fin r)
      (c : Code .exact r) (x y : Data r),
      ¬c.ReadsWidth ∧
      x.regs ∘ src = WordEncoding.encode (witnessSp, ((0, 165), 1)) ∧
      x = mkTestData f tabInitState.frontier
        (WordEncoding.encode (witnessSp, ((0, 165), 1))) tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      y.regs (res 0) = 5 ^^^ f_r ∧ y.regs (res 1) = 2 ^^^ f_id ∧
      y.regs (res 2) = 6 ∧ y.regs f = 26 ∧ y ≠ x := by
  intro θ f_r f_id
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_stepCoordFwdGen
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (witnessSp, ((0, 165), 1))
    tabInitState (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1
    stepCoord_fwd_pre stepCoord_fwd_ft.validHistory
  have hst : memoryState f y =
      (Memory.spec 0).clientState tabInitState
        (stepCoordFwdGenProg (witnessSp, ((0, 165), 1))) := by
    rw [hm, clientState_width]
  have hr0 : y.regs (res 0) = 5 ^^^ f_r := by
    have h0 := hout 0
    rw [clientResult_width] at h0
    exact h0.trans (congrArg (fun a => a.1.1) stepCoord_fwd_eval.1)
  have hr1 : y.regs (res 1) = 2 ^^^ f_id := by
    have h1 := hout 1
    rw [clientResult_width] at h1
    exact h1.trans (congrArg (fun a => a.1.2) stepCoord_fwd_eval.1)
  have hr2 : y.regs (res 2) = 6 := by
    have h2 := hout 2
    rw [clientResult_width] at h2
    exact h2.trans (congrArg Prod.snd stepCoord_fwd_eval.1)
  have hfr_y : y.regs f = 26 :=
    (congrArg Memory.State.frontier hst).trans stepCoord_fwd_eval.2.1
  exact ⟨r, C * (memoryCost (stepCoordFwdGenProg (witnessSp, ((0, 165), 1))) tabInitState + 1),
    f, src, res, c, x, y, hnw, hsrc, hinit, hm_x, hex, hr0, hr1, hr2, hfr_y,
    ne_of_reg_ne_init hinit hr2 (by decide) (by
        rw [tabInitState_spec.2.1]
        decide)
      (fun j => by fin_cases j <;> decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantStepCoord

end
