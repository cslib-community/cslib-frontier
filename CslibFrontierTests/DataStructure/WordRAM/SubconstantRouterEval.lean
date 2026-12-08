/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
public import CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

/-!
# Concrete and Native Word-RAM Tests for `RouterEvalProg`

Tests `RouterEvalProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via plain
`public import`:

* concrete ground-term witness instantiating `routerRoundGenProg_framedTriple` across both
  double-tabulation (`usesDoubleTab = 1`) and trinomial (`usesDoubleTab = 0`) regimes;
* self-inverse `idCompressorGenProg_framedTriple` involution test (`(14, 5) ↦ (7, 5) ↦ (14, 5)`)
  verifying `Memory.WellFormed 16`, cost bounds, and outside-frame sentinels;
* native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via `realizes_routerRoundGen`
  and `realizes_idCompressorGen`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantRouterEval

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialEval

/-- Shared concrete double-tabulation witness parameters. -/
abbrev witnessDt : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
/-- Shared concrete 4-bit trinomial witness parameters (`seedBitOff = 13`). -/
abbrev witnessTp4 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
/-- Shared concrete trinomial-regime router witness parameters. -/
abbrev witnessRp : RouterEvalParams := ⟨0, witnessDt, witnessTp4⟩

/-- Behavioral verification of `routerRoundGenProg_framedTriple` across both double-tabulation
(`usesDoubleTab = 1`) and trinomial (`usesDoubleTab = 0`) regimes. -/
theorem test_router_round_regimes :
    let rpDt : RouterEvalParams := ⟨1, witnessDt, witnessTp4⟩
    (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (rpDt, 11)) = 8 ∧
    (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (witnessRp, 5)) = 9 := by
  intro rpDt
  have hfr77 : 1 + packedWords 77 1 16 ≤ tabInitState.frontier := by
    rw [tabInitState_spec.2.1]
    have hp : packedWords 77 1 16 = 7 := by decide
    omega
  have hdt := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 16) (rp := rpDt) (z := ⟨11, by decide⟩) (s₀ := tabInitState)
    ⟨fun _ => rfl, fun _ => by decide, fun _ => hfr77,
      fun h0 => absurd rfl h0, fun h0 => absurd rfl h0, fun h0 => absurd rfl h0⟩
    (fun h0 => absurd rfl h0) (fun h0 => absurd rfl h0) tabInitState_spec.2.2.1
  have htri := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := witnessRp) (z := ⟨5, by decide⟩) (s₀ := tabInitState)
    ⟨fun h1 => by simp at h1, fun h1 => by simp at h1, fun h1 => by simp at h1,
      fun _ => trinomial_witness_valid (by decide) (by decide),
      fun _ => tabInitState_spec.1, fun _ => by decide⟩
    (fun _ => by decide) (fun _ => by decide) tabInitState_spec.2.2.1
  obtain ⟨_, _, _, hr_dt, _⟩ := framedTriple_iff.mp hdt
  obtain ⟨_, _, _, hr_tri, _⟩ := framedTriple_iff.mp htri
  rw [clientResult_width] at hr_dt hr_tri
  constructor
  · rw [hr_dt]
    dsimp only [routerRoundEval, rpDt, witnessDt]
    rw [dite_eq_left rfl]
    have hcon := extractDoubleTabSeed_congr (streamBase := 1) (seedBitOff := 13) (c := 2) (d := 2)
      (b := 2) (M := 4) (w := 16) (totalBits := 77) (by decide) (by decide)
      fun a h1 h2 => tabInitState_spec.2.2.2 a (by
        have hp : packedWords 77 1 16 = 7 := by decide
        omega) (by
        have hp : packedWords 77 1 16 = 7 := by decide
        omega)
    rw [hcon]
    decide
  · rw [hr_tri]
    dsimp only [routerRoundEval, witnessRp, witnessTp4]
    rw [dite_eq_right (by decide)]
    rw [trinomialPolyHash_deg2_val _ _ (by decide), extractSeed_k2_val.1, extractSeed_k2_val.2]
    exact eval_poly_5_eq_9

/-- Single-step `idCompressorGenProg` helper on `witnessTp4` and `z = 5`. -/
private theorem id_compressor_step {xL : ℕ} {s : Memory.State}
    (hmod : Memory.Modifies (triScratchSet 16 witnessTp4) tabInitState s)
    (hwf : Memory.WellFormed 16 s) (hfr : s.frontier = tabInitState.frontier) :
    let s' := (Memory.spec 0).clientState s (idCompressorGenProg (witnessTp4, (xL, 5)))
    memoryCost (idCompressorGenProg (witnessTp4, (xL, 5))) s ≤ trinomialEvalCost 3 2 ∧
    Memory.Modifies (triScratchSet 16 witnessTp4) s s' ∧
    (Memory.spec 0).clientResult s (idCompressorGenProg (witnessTp4, (xL, 5))) = (xL ^^^ 9, 5) ∧
    s'.frontier = tabInitState.frontier ∧ Memory.WellFormed 16 s' := by
  intro s'
  have htw := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hvp := htw.with_frontier hfr
  have htab := htw.clmulTabRep_of_modifies tabInitState_spec.1 hmod
  have hft := idCompressorGenProg_framedTriple (U := 64) (xL := xL) hvp hwf htab
    (z := ⟨5, by decide⟩) (by decide) (by decide) (by decide)
  obtain ⟨_, hcost_w, hmod', hr_eq, hfr', hwf'⟩ := framedTriple_iff.mp hft
  rw [clientResult_width] at hr_eq
  rw [clientState_width] at hmod' hfr' hwf'
  have hθ := extractTrinomialSeed_of_modifies htw rfl hmod
  have hr_val : (Memory.spec 0).clientResult s (idCompressorGenProg (witnessTp4, (xL, 5))) =
      (xL ^^^ 9, 5) := by
    rw [hr_eq, trinomialPolyHash_deg2_val _ _ (by decide)]
    dsimp only [witnessTp4] at hθ ⊢
    rw [hθ, extractSeed_k2_val.1, extractSeed_k2_val.2, eval_poly_5_eq_9]
  exact ⟨(memoryCost_eq_totalCost 16 _ _).symm ▸ hcost_w, hmod', hr_val, hfr'.trans hfr, hwf'⟩

/-- Involution and framing verification for `idCompressorGenProg` on `(14, 5) ↦ (7, 5) ↦ (14, 5)`.
-/
theorem test_id_compressor_roundtrip :
    let s₁ := (Memory.spec 0).clientState tabInitState (idCompressorGenProg (witnessTp4, (14, 5)))
    let r₁ := (Memory.spec 0).clientResult tabInitState (idCompressorGenProg (witnessTp4, (14, 5)))
    let r₂ := (Memory.spec 0).clientResult s₁ (idCompressorGenProg (witnessTp4, r₁))
    let s₂ := (Memory.spec 0).clientState s₁ (idCompressorGenProg (witnessTp4, r₁))
    r₁ = (7, 5) ∧ r₂ = (14, 5) ∧
    memoryCost (idCompressorGenProg (witnessTp4, (14, 5))) tabInitState ≤ trinomialEvalCost 3 2 ∧
    s₂.frontier = 26 ∧ Memory.WellFormed 16 s₂ ∧ s₂.mem 0 = 555 ∧ s₂.mem 25 = 999 := by
  intro s₁ r₁ r₂ s₂
  obtain ⟨hcost₁, hmod₁, hr₁_val, hfr₁, hwf₁⟩ := id_compressor_step (xL := 14)
    (Memory.Modifies.refl _ _) tabInitState_spec.2.2.1 rfl
  rw [show 14 ^^^ 9 = 7 from rfl] at hr₁_val
  obtain ⟨_, hmod₂, hr₂_val, hfr₂, hwf₂⟩ := id_compressor_step (xL := 7) hmod₁ hwf₁ hfr₁
  rw [show 7 ^^^ 9 = 14 from rfl] at hr₂_val
  have hr₂ : r₂ = (14, 5) := by
    dsimp only [r₂, s₁, r₁]
    rw [hr₁_val]
    exact hr₂_val
  have hmod_all : Memory.Modifies (triScratchSet 16 witnessTp4) tabInitState s₂ := by
    dsimp only [s₂, s₁, r₁]
    rw [hr₁_val]
    exact hmod₁.trans hmod₂
  have hs₂_fr : s₂.frontier = 26 := by
    dsimp only [s₂, s₁, r₁]
    rw [hr₁_val, hfr₂, tabInitState_spec.2.1]
  have hs₂_wf : Memory.WellFormed 16 s₂ := by
    dsimp only [s₂, s₁, r₁]
    rw [hr₁_val]
    exact hwf₂
  have hs₂_0 : s₂.mem 0 = 555 := by
    have hfr0 : 0 < tabInitState.frontier := by
      rw [tabInitState_spec.2.1]
      omega
    rw [hmod_all.2 0 hfr0 (by simp [triScratchSet]),
      tabInitState_spec.2.2.2 0 (by decide) (by omega)]
    decide
  have hs₂_25 : s₂.mem 25 = 999 := by
    have hfr25 : 25 < tabInitState.frontier := by
      rw [tabInitState_spec.2.1]
      omega
    rw [hmod_all.2 25 hfr25 (by
        simp only [triScratchSet, Set.mem_Ico]
        decide),
      tabInitState_spec.2.2.2 25 (by decide) (by omega)]
    decide
  exact ⟨hr₁_val, hr₂, hcost₁, hs₂_fr, hs₂_wf, hs₂_0, hs₂_25⟩

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via `realizes_routerRoundGen`
in the trinomial regime. -/
theorem test_native_router_execWithin :
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 19 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (witnessRp, 5) ∧
      x = mkTestData f tabInitState.frontier (WordEncoding.encode (witnessRp, 5))
        tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      y.regs (res 0) = 9 ∧ y.regs f = 26 ∧ y ≠ x := by
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_routerRoundGen
  have htw := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hpre : RouterRoundPre 16 (witnessRp, 5) tabInitState := by
    dsimp only [RouterRoundPre, witnessRp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, htw, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hft := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := witnessRp) (z := ⟨5, by decide⟩) (s₀ := tabInitState)
    ⟨fun h1 => by simp at h1, fun h1 => by simp at h1, fun h1 => by simp at h1,
      fun _ => htw, fun _ => tabInitState_spec.1, fun _ => by decide⟩
    (fun _ => by decide) (fun _ => by decide) tabInitState_spec.2.2.1
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (witnessRp, 5) tabInitState
    (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1 hpre hft.validHistory
  have hr_eq : y.regs (res 0) = 9 := (hout 0).trans (by
    rw [clientResult_width]
    exact test_router_round_regimes.2)
  have hst : memoryState f y =
      (Memory.spec 0).clientState tabInitState (routerRoundGenProg (witnessRp, 5)) := by
    rw [hm, clientState_width]
  obtain ⟨_, _, _, _, hfr, _⟩ := framedTriple_iff.mp hft
  rw [clientState_width] at hfr
  have hfr_y : y.regs f = 26 := (congrArg Memory.State.frontier hst).trans
    (hfr.trans tabInitState_spec.2.1)
  exact ⟨r, C * (memoryCost (routerRoundGenProg (witnessRp, 5)) tabInitState + 1), f, src, res, c,
    x, y, hnw, hsrc, hinit, hm_x, hex, hr_eq, hfr_y,
    ne_of_reg_ne_init hinit hr_eq (by decide) (by
        rw [tabInitState_spec.2.1]
        decide)
      (fun j => by fin_cases j <;> decide)⟩

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via `realizes_idCompressorGen`. -/
theorem test_native_id_compressor_execWithin :
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 12 → Fin r) (res : Fin 2 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (witnessTp4, (14, 5)) ∧
      x = mkTestData f tabInitState.frontier (WordEncoding.encode (witnessTp4, (14, 5)))
        tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      y.regs (res 0) = 7 ∧ y.regs (res 1) = 5 ∧ y.regs f = 26 ∧ y ≠ x := by
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_idCompressorGen
  have htw := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hpre : IdCompressorPre 16 (witnessTp4, (14, 5)) tabInitState :=
    ⟨77, 1, htw, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hft := idCompressorGenProg_framedTriple (U := 64) (xL := 14) htw
    tabInitState_spec.2.2.1 tabInitState_spec.1 (z := ⟨5, by decide⟩)
    (by decide) (by decide) (by decide)
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (witnessTp4, (14, 5)) tabInitState
    (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1 hpre hft.validHistory
  have hst : memoryState f y =
      (Memory.spec 0).clientState tabInitState (idCompressorGenProg (witnessTp4, (14, 5))) := by
    rw [hm, clientState_width]
  have hr0 : y.regs (res 0) = 7 := by
    have h0 := hout 0
    rw [clientResult_width] at h0
    exact h0.trans (congrArg Prod.fst test_id_compressor_roundtrip.1)
  have hr1 : y.regs (res 1) = 5 := by
    have h1 := hout 1
    rw [clientResult_width] at h1
    exact h1.trans (congrArg Prod.snd test_id_compressor_roundtrip.1)
  obtain ⟨_, _, _, _, hfr, _⟩ := framedTriple_iff.mp hft
  rw [clientState_width] at hfr
  have hfr_y : y.regs f = 26 := (congrArg Memory.State.frontier hst).trans
    (hfr.trans tabInitState_spec.2.1)
  exact ⟨r, C * (memoryCost (idCompressorGenProg (witnessTp4, (14, 5))) tabInitState + 1), f, src,
    res, c, x, y, hnw, hsrc, hinit, hm_x, hex, hr0, hr1, hfr_y,
    ne_of_reg_ne_init hinit hr0 (by decide) (by
        rw [tabInitState_spec.2.1]
        decide)
      (fun j => by fin_cases j <;> decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantRouterEval

end
