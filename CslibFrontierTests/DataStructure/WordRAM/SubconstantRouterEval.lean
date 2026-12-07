/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Concrete and Native Word-RAM Tests for `RouterEvalProg`

Tests `RouterEvalProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via plain
`public import`:

* concrete ground-term witness instantiating `routerRoundGenProg_framedTriple` across both
  double-tabulation (`usesDoubleTab = 1`) and trinomial (`usesDoubleTab = 0`) regimes;
* self-inverse `idCompressorGenProg_framedTriple` involution test (`(13, 5) ↦ (4, 5) ↦ (13, 5)`)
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

/-- Base memory layout on `[0, 26)` with sentinels at `0` (`555`) and `25` (`999`), bitstream
words at `[1, 8)`, Four-Russians `clmul` table at `[10, 16)`, and scratch slice at `[18, 22)`. -/
@[expose] def baseMem (a : ℕ) : ℕ :=
  if a = 0 then 555
  else if a = 1 then 40960
  else if a = 2 then 24611
  else if a = 3 then 50696
  else if a = 4 then 1
  else if a = 5 then 192
  else if a = 25 then 999
  else 0

/-- Initial state after populating `ClmulTabRep 10 2 16` via `initClmulTabGenProg`. -/
@[expose] noncomputable def tabInitState : Memory.State :=
  (Memory.spec 0).clientState ⟨baseMem, 26⟩ (initClmulTabGenProg ((⟨10, 2, 16⟩, 0), 2 ^ 4))

private theorem baseMem_wellFormed : Memory.WellFormed 16 ⟨baseMem, 26⟩ :=
  ⟨by decide, fun a => by
    dsimp only [Fits, baseMem]
    split_ifs <;> decide⟩

private theorem tabInitState_spec :
    ClmulTabRep 10 2 16 tabInitState.mem ∧ tabInitState.frontier = 26 ∧
    Memory.WellFormed 16 tabInitState ∧
    (∀ a < 26, ¬(10 ≤ a ∧ a < 16) → tabInitState.mem a = baseMem a) := by
  have hpk : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  obtain ⟨_, h⟩ := initClmulTabGenProg_framedTriple (w := 16) (clmulBase := 10) (b_tri := 2)
    (s₀ := ⟨baseMem, 26⟩) baseMem_wellFormed (by
      change 10 + packedWords 16 4 16 ≤ 26
      decide)
  obtain ⟨_, _, hmod, _, hfr, hwf, hrep⟩ := framedTriple_iff.mp h
  rw [clientState_width] at hfr hwf hrep hmod
  refine ⟨hrep, hfr, hwf, fun a ha hnot => hmod.2 a ha ?_⟩
  simp only [Set.mem_Ico, hpk]
  omega

private theorem trinomial_witness_valid :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    TrinomialParamsValid 16 77 1 tp tabInitState := by
  intro tp
  dsimp only [tp]
  have hfr := tabInitState_spec.2.1
  have hpk77 : packedWords 77 1 16 = 7 := by decide
  have hpk16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hpk18 : packedWords (6 * 3) 1 16 = 4 := by decide
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_,
    Or.inl (by
      dsimp only
      rw [hpk77]
      decide),
    Or.inl (by
      dsimp only
      rw [hpk16]
      decide)⟩
  · dsimp only
    rw [hfr, hpk77]
    decide
  · dsimp only
    rw [hpk77]
    decide
  · dsimp only
    rw [hfr, hpk16]
    decide
  · dsimp only
    rw [hpk16]
    decide
  · dsimp only
    rw [hfr, hpk18]
    decide
  · dsimp only
    rw [hpk18]
    decide

private theorem trinomialPolyHash_deg2_val {U sOut : ℕ} (θ : Fin 2 → Fin (2 ^ 6)) (z : Fin U)
    (hz : z.val < 2 ^ 6) :
    (trinomialPolyHash 1 2 U sOut θ z).val =
      (reduceTrinomialCode 1 (clmul (θ 1).val z.val) ^^^ (θ 0).val) &&& (2 ^ sOut - 1) := by
  rw [val_trinomialPolyHash]
  congr 1
  dsimp only [trinomialPolyEval, polynomialHash]
  rw [Fin.sum_univ_two]
  dsimp only [Fin.val_zero, Fin.val_one]
  rw [pow_zero, mul_one,
    show (AdjoinRoot.mk (trinomial 1) (polyOfCode z.val)) ^ 1 =
      AdjoinRoot.mk (trinomial 1) (polyOfCode z.val) from pow_one _,
    add_comm, TrinomialField.val_equivFin_add, TrinomialField.val_equivFin_mul]
  simp only [Equiv.apply_symm_apply, TrinomialField.val_equivFin_mk_polyOfCode 1 hz]

private theorem extractSeed_k2_val :
    let hdeg : 2 * 3 * 1 = 2 * 3 ^ 1 := rfl
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 hdeg tabInitState.mem
    (θ 0).val = 29 ∧ (θ 1).val = 4 := by
  intro hdeg θ
  have hmem : ∀ a, 1 ≤ a → a < 1 + packedWords 77 1 16 → tabInitState.mem a = baseMem a :=
    fun a h1 h2 => tabInitState_spec.2.2.2 a (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega) (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega)
  have hcon := extractTrinomialSeed_congr (streamBase := 1) (seedBitOff := 13) (c_eff := 1)
    (L₀ := 3) (k_deg := 2) (t_step := 1) (w := 16) (totalBits := 77) (hdeg := hdeg)
    (by decide) (by decide) hmem
  dsimp only [θ]
  rw [hcon]
  constructor <;> decide

private theorem eval_poly_5_eq_9 :
    (reduceTrinomialCode 1 (clmul 4 5) ^^^ 29) &&& (2 ^ 4 - 1) = 9 := by
  change (reduceTrinomialCode 1 (clmul 4 5) ^^^ 29) &&& 15 = 9
  rw [clmul_step, show (5 >>> 1) = 2 from rfl, clmul_step, show (2 >>> 1) = 1 from rfl,
    clmul_step, show (1 >>> 1) = 0 from rfl, clmul_zero_right]
  decide

/-- Behavioral verification of `routerRoundGenProg_framedTriple` across both double-tabulation
(`usesDoubleTab = 1`) and trinomial (`usesDoubleTab = 0`) regimes. -/
theorem test_router_round_regimes :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let rpDt : RouterEvalParams := ⟨1, dp, tp⟩
    let rpTri : RouterEvalParams := ⟨0, dp, tp⟩
    (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (rpDt, 11)) = 8 ∧
    (Memory.spec 0).clientResult tabInitState (routerRoundGenProg (rpTri, 5)) = 9 := by
  intro dp tp rpDt rpTri
  have hfr77 : 1 + packedWords 77 1 16 ≤ tabInitState.frontier := by
    rw [tabInitState_spec.2.1]
    have hp : packedWords 77 1 16 = 7 := by decide
    omega
  have hdt := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 16) (rp := rpDt) (z := ⟨11, by decide⟩) (s₀ := tabInitState)
    (fun _ => ⟨rfl, by decide, by decide, hfr77⟩) (fun h0 => absurd rfl h0) tabInitState_spec.2.2.1
  have htri := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := rpTri) (z := ⟨5, by decide⟩) (s₀ := tabInitState)
    (fun h1 => by simp [rpTri] at h1)
    (fun _ => ⟨trinomial_witness_valid, tabInitState_spec.1, by decide, by decide, by decide⟩)
    tabInitState_spec.2.2.1
  obtain ⟨_, _, _, hr_dt, _⟩ := framedTriple_iff.mp hdt
  obtain ⟨_, _, _, _, hr_tri, _⟩ := framedTriple_iff.mp htri
  rw [clientResult_width] at hr_dt hr_tri
  constructor
  · rw [hr_dt rfl]
    have hcon := extractDoubleTabSeed_congr (streamBase := 1) (seedBitOff := 13) (c := 2) (d := 2)
      (b := 2) (M := 4) (w := 16) (totalBits := 77) (by decide) (by decide)
      fun a h1 h2 => tabInitState_spec.2.2.2 a (by
        have hp : packedWords 77 1 16 = 7 := by decide
        omega) (by
        have hp : packedWords 77 1 16 = 7 := by decide
        omega)
    dsimp only [rpDt]
    rw [hcon]
    decide
  · have hr := hr_tri (by simp [rpTri])
    dsimp only [rpTri] at hr ⊢
    rw [hr, trinomialPolyHash_deg2_val _ _ (by decide), extractSeed_k2_val.1, extractSeed_k2_val.2]
    exact eval_poly_5_eq_9

private theorem id_compressor_step {xL : ℕ} {s : Memory.State}
    (hmod : Memory.Modifies (triScratchSet 16 ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩) tabInitState s)
    (hwf : Memory.WellFormed 16 s) (hfr : s.frontier = tabInitState.frontier) :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let s' := (Memory.spec 0).clientState s (idCompressorGenProg (tp, (xL, 5)))
    memoryCost (idCompressorGenProg (tp, (xL, 5))) s ≤ trinomialEvalCost 3 2 ∧
    Memory.Modifies (triScratchSet 16 tp) s s' ∧
    (Memory.spec 0).clientResult s (idCompressorGenProg (tp, (xL, 5))) = (xL ^^^ 9, 5) ∧
    s'.frontier = tabInitState.frontier ∧ Memory.WellFormed 16 s' := by
  intro tp s'
  have hvp := trinomial_witness_valid.with_frontier hfr
  have htab := trinomial_witness_valid.clmulTabRep_of_modifies tabInitState_spec.1 hmod
  have hft := idCompressorGenProg_framedTriple (U := 64) (xL := xL) hvp hwf htab
    (z := ⟨5, by decide⟩) (by decide) (by decide) (by decide)
  obtain ⟨_, hcost_w, hmod', hr_eq, hfr', hwf'⟩ := framedTriple_iff.mp hft
  rw [clientResult_width] at hr_eq
  rw [clientState_width] at hmod' hfr' hwf'
  have hθ := extractTrinomialSeed_of_modifies trinomial_witness_valid rfl hmod
  have hr_val : (Memory.spec 0).clientResult s (idCompressorGenProg (tp, (xL, 5))) =
      (xL ^^^ 9, 5) := by
    rw [hr_eq, trinomialPolyHash_deg2_val _ _ (by decide)]
    dsimp only [tp] at hθ ⊢
    rw [hθ, extractSeed_k2_val.1, extractSeed_k2_val.2, eval_poly_5_eq_9]
  exact ⟨(memoryCost_eq_totalCost 16 _ _).symm ▸ hcost_w, hmod', hr_val, hfr'.trans hfr, hwf'⟩

/-- Involution and framing verification for `idCompressorGenProg` on `(14, 5) ↦ (7, 5) ↦ (14, 5)`.
-/
theorem test_id_compressor_roundtrip :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let s₁ := (Memory.spec 0).clientState tabInitState (idCompressorGenProg (tp, (14, 5)))
    let r₁ := (Memory.spec 0).clientResult tabInitState (idCompressorGenProg (tp, (14, 5)))
    let r₂ := (Memory.spec 0).clientResult s₁ (idCompressorGenProg (tp, r₁))
    let s₂ := (Memory.spec 0).clientState s₁ (idCompressorGenProg (tp, r₁))
    r₁ = (7, 5) ∧ r₂ = (14, 5) ∧
    memoryCost (idCompressorGenProg (tp, (14, 5))) tabInitState ≤ trinomialEvalCost 3 2 ∧
    s₂.frontier = 26 ∧ Memory.WellFormed 16 s₂ ∧ s₂.mem 0 = 555 ∧ s₂.mem 25 = 999 := by
  intro tp s₁ r₁ r₂ s₂
  obtain ⟨hcost₁, hmod₁, hr₁_val, hfr₁, hwf₁⟩ := id_compressor_step (xL := 14)
    (Memory.Modifies.refl _ _) tabInitState_spec.2.2.1 rfl
  rw [show 14 ^^^ 9 = 7 from rfl] at hr₁_val
  obtain ⟨_, hmod₂, hr₂_val, hfr₂, hwf₂⟩ := id_compressor_step (xL := 7) hmod₁ hwf₁ hfr₁
  rw [show 7 ^^^ 9 = 14 from rfl] at hr₂_val
  have hr₂ : r₂ = (14, 5) := by
    dsimp only [r₂, s₁, r₁, tp]
    rw [hr₁_val]
    exact hr₂_val
  have hmod_all : Memory.Modifies (triScratchSet 16 tp) tabInitState s₂ := by
    dsimp only [s₂, s₁, r₁, tp]
    rw [hr₁_val]
    exact hmod₁.trans hmod₂
  have hs₂_fr : s₂.frontier = 26 := by
    dsimp only [s₂, s₁, r₁, tp]
    rw [hr₁_val, hfr₂, tabInitState_spec.2.1]
  have hs₂_wf : Memory.WellFormed 16 s₂ := by
    dsimp only [s₂, s₁, r₁, tp]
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
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let rp : RouterEvalParams := ⟨0, dp, tp⟩
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 19 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (rp, 5) ∧
      x = mkTestData f tabInitState.frontier (WordEncoding.encode (rp, 5)) tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      y.regs (res 0) = 9 ∧ y.regs f = 26 ∧ y ≠ x := by
  intro dp tp rp
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_routerRoundGen
  have hpre : RouterRoundPre 16 (rp, 5) tabInitState := by
    dsimp only [RouterRoundPre, rp]
    rw [ite_eq_right (by decide)]
    exact ⟨77, 1, trinomial_witness_valid, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hft := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1)
    (U := 64) (rp := rp) (z := ⟨5, by decide⟩) (s₀ := tabInitState)
    (fun h1 => by simp [rp] at h1)
    (fun _ => ⟨trinomial_witness_valid, tabInitState_spec.1, by decide, by decide, by decide⟩)
    tabInitState_spec.2.2.1
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (rp, 5) tabInitState
    (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1 hpre hft.validHistory
  have hr_eq : y.regs (res 0) = 9 := (hout 0).trans (by
    rw [clientResult_width]
    exact test_router_round_regimes.2)
  have hst : memoryState f y =
      (Memory.spec 0).clientState tabInitState (routerRoundGenProg (rp, 5)) := by
    rw [hm, clientState_width]
  obtain ⟨_, _, _, _, _, hfr, _⟩ := framedTriple_iff.mp hft
  rw [clientState_width] at hfr
  have hfr_y : y.regs f = 26 := (congrArg Memory.State.frontier hst).trans
    (hfr.trans tabInitState_spec.2.1)
  exact ⟨r, C * (memoryCost (routerRoundGenProg (rp, 5)) tabInitState + 1), f, src, res, c, x, y,
    hnw, hsrc, hinit, hm_x, hex, hr_eq, hfr_y,
    ne_of_reg_ne_init hinit hr_eq (by decide) (by
        rw [tabInitState_spec.2.1]
        decide)
      (fun j => by fin_cases j <;> decide)⟩

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via `realizes_idCompressorGen`. -/
theorem test_native_id_compressor_execWithin :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 12 → Fin r) (res : Fin 2 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (tp, (14, 5)) ∧
      x = mkTestData f tabInitState.frontier (WordEncoding.encode (tp, (14, 5)))
        tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      y.regs (res 0) = 7 ∧ y.regs (res 1) = 5 ∧ y.regs f = 26 ∧ y ≠ x := by
  intro tp
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_idCompressorGen
  have hpre : IdCompressorPre 16 (tp, (14, 5)) tabInitState :=
    ⟨by decide, 77, 1, trinomial_witness_valid, tabInitState_spec.1, by decide, by decide,
      by decide⟩
  have hft := idCompressorGenProg_framedTriple (U := 64) (xL := 14) trinomial_witness_valid
    tabInitState_spec.2.2.1 tabInitState_spec.1 (z := ⟨5, by decide⟩)
    (by decide) (by decide) (by decide)
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (tp, (14, 5)) tabInitState
    (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1 hpre hft.validHistory
  have hst : memoryState f y =
      (Memory.spec 0).clientState tabInitState (idCompressorGenProg (tp, (14, 5))) := by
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
  exact ⟨r, C * (memoryCost (idCompressorGenProg (tp, (14, 5))) tabInitState + 1), f, src, res, c,
    x, y, hnw, hsrc, hinit, hm_x, hex, hr0, hr1, hfr_y,
    ne_of_reg_ne_init hinit hr0 (by decide) (by
        rw [tabInitState_spec.2.1]
        decide)
      (fun j => by fin_cases j <;> decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantRouterEval

end
