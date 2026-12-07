/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialRouteProg
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-!
# Concrete and Native Word-RAM Tests for `TrinomialRouteProg`

Tests `TrinomialRouteProg` toward `#5349` ([LiLiangYuZhou2024], Section 5.1) via plain
`public import`:

* unconditional concrete ground-term witness instantiating `TrinomialParamsValid` (with
  `ClmulTabRep` built by `initClmulTabGenProg_framedTriple`, `t_step = 1`, `c_eff = 1 < b_tri = 2`,
  `halfLimbs = 3`, `k_deg ∈ {0, 1, 2}`, `zVal = 0` and nonzero `zVal`, `s_out = 0` and `s_out = 4`),
  verifying `evalTrinomialGenProg_framedTriple`, `extractTrinomialSeed_eq_trinomialBitsEquiv`,
  `extractTrinomialSeed_congr`, `Memory.WellFormed 16`, cost bounds, and outside-frame sentinels;
* behavioral `routerRoundGenProg_framedTriple` across both double-tabulation (`usesDoubleTab = 1`)
  and trinomial (`usesDoubleTab = 0`) regimes, `idCompressorGenProg_framedTriple`,
  `primZeroToCoordOneGenProg_framedTriple` / `coordOneToPrimZeroGenProg_framedTriple` round-trip,
  and `stepCoordFwdGenProg_framedTriple` / `stepCoordInvGenProg_framedTriple` round-trip;
* native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via `realizes_evalTrinomialGen`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialRoute

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.Probability
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

/-- Base memory layout on `[0, 26)` with sentinels at `0` (`555`) and `25` (`999`), bitstream words
at `[1, 8)` (covering 77 bits: `packedWords 77 1 16 = 7`), Four-Russians `clmul` table slice at
`[10, 16)` (`packedWords 16 4 16 = 6`), and scratch slice at `[18, 22)` (`packedWords 18 1 16 = 4`).
-/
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
    (s₀ := ⟨baseMem, 26⟩) baseMem_wellFormed
    (by change 10 + packedWords 16 4 16 ≤ 26; decide)
  obtain ⟨_, _, hmod, _, hfr, hwf, hrep⟩ := framedTriple_iff.mp h
  rw [clientState_width] at hfr hwf hrep hmod
  refine ⟨hrep, hfr, hwf, fun a ha hnot => hmod.2 a ha ?_⟩
  simp only [Set.mem_Ico, hpk]
  omega

private theorem trinomial_witness_valid {kDeg sOut : ℕ} (hk : kDeg ≤ 2) (hs : sOut < 16) :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, kDeg, sOut⟩
    TrinomialParamsValid 16 77 1 tp tabInitState := by
  intro tp
  dsimp only [tp]
  have hfr := tabInitState_spec.2.1
  have hpk77 : packedWords 77 1 16 = 7 := by decide
  have hpk16 : packedWords (2 ^ (2 * 2)) (2 * 2) 16 = 6 := by decide
  have hpk18 : packedWords (6 * 3) 1 16 = 4 := by decide
  refine ⟨rfl, by decide, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, ?_, hs, ?_, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, Or.inl (by dsimp only; rw [hpk77]; decide),
    Or.inl (by dsimp only; rw [hpk16]; decide)⟩
  · change kDeg < 2 ^ 16
    omega
  · dsimp only
    rw [show 2 * 3 ^ 1 = 6 from rfl]
    omega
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

private theorem extractSeed_k1_0 :
    let hdeg : 2 * 3 * 1 = 2 * 3 ^ 1 := rfl
    (extractTrinomialSeed 1 13 1 3 1 1 16 hdeg tabInitState.mem 0).val = 29 := by
  intro hdeg
  have hmem : ∀ a, 1 ≤ a → a < 1 + packedWords 77 1 16 → tabInitState.mem a = baseMem a :=
    fun a h1 h2 => tabInitState_spec.2.2.2 a (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega) (by
      have hp : packedWords 77 1 16 = 7 := by decide
      omega)
  have hcon := extractTrinomialSeed_congr (streamBase := 1) (seedBitOff := 13) (c_eff := 1)
    (L₀ := 3) (k_deg := 1) (t_step := 1) (w := 16) (totalBits := 77) (hdeg := hdeg)
    (by decide) (by decide) hmem
  rw [hcon]
  change (extractTrinomialSeed 1 13 1 3 1 1 16 hdeg baseMem 0).val = 29
  decide

private theorem tri_eval_case {kDeg sOut zVal : ℕ} (hk : kDeg ≤ 2) (hs : sOut < 16)
    (hz : zVal < 2 ^ 6) :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, kDeg, sOut⟩
    let s' := (Memory.spec 0).clientState tabInitState (evalTrinomialGenProg (tp, zVal))
    memoryCost (evalTrinomialGenProg (tp, zVal)) tabInitState ≤ trinomialEvalCost 3 kDeg ∧
    s'.frontier = 26 ∧ Memory.WellFormed 16 s' ∧ s'.mem 0 = 555 ∧ s'.mem 25 = 999 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tp, zVal)) =
      (trinomialPolyHash 1 kDeg 64 sOut
        (extractTrinomialSeed 1 13 1 3 kDeg 1 16 rfl tabInitState.mem) ⟨zVal, hz⟩).val := by
  intro tp s'
  have hvp := trinomial_witness_valid hk hs
  have hft := evalTrinomialGenProg_framedTriple hvp tabInitState_spec.2.2.1 tabInitState_spec.1
    (z := ⟨zVal, hz⟩) (hz.trans (by decide)) hz (by decide)
  obtain ⟨_, hcost_w, hmod, hr, hfr, hwf⟩ := framedTriple_iff.mp hft
  have hcost :
      memoryCost (evalTrinomialGenProg (tp, zVal)) tabInitState ≤ trinomialEvalCost 3 kDeg :=
    (memoryCost_eq_totalCost 16 _ _).symm ▸ hcost_w
  rw [clientResult_width] at hr
  rw [clientState_width] at hmod hfr hwf
  have hs'_fr : s'.frontier = 26 := hfr.trans tabInitState_spec.2.1
  have hm0 : s'.mem 0 = 555 := by
    have hfr0 : 0 < tabInitState.frontier := by
      rw [tabInitState_spec.2.1]
      omega
    rw [hmod.2 0 hfr0 (by simp [triScratchSet]),
      tabInitState_spec.2.2.2 0 (by decide) (by omega)]
    decide
  have hm25 : s'.mem 25 = 999 := by
    have hfr25 : 25 < tabInitState.frontier := by
      rw [tabInitState_spec.2.1]
      omega
    rw [hmod.2 25 hfr25 (by simp only [triScratchSet, Set.mem_Ico]; decide),
      tabInitState_spec.2.2.2 25 (by decide) (by omega)]
    decide
  exact ⟨hcost, hs'_fr, hwf, hm0, hm25, hr⟩

/-- Behavioral verification of `evalTrinomialGenProg` across `k_deg ∈ {0, 1, 2}`, `zVal = 0` and
nonzero `zVal = 5`, `s_out = 0` and `s_out = 4`, with `c_eff = 1 < b_tri = 2`, plus
`extractTrinomialSeed_eq_trinomialBitsEquiv`. -/
theorem test_trinomial_eval_boundaries_and_nonzero :
    let hdeg : 2 * 3 * 1 = 2 * 3 ^ 1 := rfl
    let θ₂ := extractTrinomialSeed 1 13 1 3 2 1 16 hdeg tabInitState.mem
    let tpK0 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 0, 4⟩
    let tpK1 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 1, 4⟩
    let tpS0 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 0⟩
    let tpK2 : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    θ₂ = trinomialBitsEquiv 2 1 (extractBits 1 13 (2 * (2 * 3 ^ 1)) 16 tabInitState.mem) ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpK0, 5)) = 0 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpK1, 5)) = 13 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpS0, 5)) = 0 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpK2, 0)) = 13 ∧
    (Memory.spec 0).clientResult tabInitState (evalTrinomialGenProg (tpK2, 5)) = 9 := by
  intro hdeg θ₂ tpK0 tpK1 tpS0 tpK2
  have heq := extractTrinomialSeed_eq_trinomialBitsEquiv (streamBase := 1) (seedBitOff := 13)
    (c_eff := 1) (L₀ := 3) (k_deg := 2) (t_step := 1) (w := 16) (by decide) hdeg tabInitState.mem
  have c0 := tri_eval_case (kDeg := 0) (sOut := 4) (zVal := 5) (by decide) (by decide) (by decide)
  have c1 := tri_eval_case (kDeg := 1) (sOut := 4) (zVal := 5) (by decide) (by decide) (by decide)
  have cs0 := tri_eval_case (kDeg := 2) (sOut := 0) (zVal := 5) (by decide) (by decide) (by decide)
  have cz0 := tri_eval_case (kDeg := 2) (sOut := 4) (zVal := 0) (by decide) (by decide) (by decide)
  have cz5 := tri_eval_case (kDeg := 2) (sOut := 4) (zVal := 5) (by decide) (by decide) (by decide)
  obtain ⟨hθ0, hθ1⟩ := extractSeed_k2_val
  refine ⟨heq, ?_, ?_, ?_, ?_, ?_⟩
  · have hz0 : (TrinomialField.equivFin 1 0).val = 0 := by
      have h := TrinomialField.val_equivFin_add 1 0 0
      rw [add_zero, Nat.xor_self] at h
      exact h
    rw [c0.2.2.2.2.2, val_trinomialPolyHash]
    dsimp only [trinomialPolyEval, polynomialHash]
    simp only [Fin.sum_univ_zero, hz0]
    decide
  · rw [c1.2.2.2.2.2, val_trinomialPolyHash]
    dsimp only [trinomialPolyEval, polynomialHash]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, mul_one, Equiv.apply_symm_apply, extractSeed_k1_0]
    decide
  · rw [cs0.2.2.2.2.2, trinomialPolyHash_deg2_val _ _ (by decide)]
    simp
  · rw [cz0.2.2.2.2.2, trinomialPolyHash_deg2_val _ _ (by decide), hθ0]
    simp only [clmul_zero_right]
    decide
  · rw [cz5.2.2.2.2.2, trinomialPolyHash_deg2_val _ _ (by decide), hθ0, hθ1]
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
    (fun _ => ⟨trinomial_witness_valid (by decide) (by decide), tabInitState_spec.1,
      by decide, by decide, by decide⟩) tabInitState_spec.2.2.1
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
    change (reduceTrinomialCode 1 (clmul 4 5) ^^^ 29) &&& 15 = 9
    rw [clmul_step, show (5 >>> 1) = 2 from rfl, clmul_step, show (2 >>> 1) = 1 from rfl,
      clmul_step, show (1 >>> 1) = 0 from rfl, clmul_zero_right]
    decide

private theorem stepCoord_fwd_eval :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tpRt : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let tpId : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 2⟩
    let sp : StepCoordParams := ⟨4, 2, 2, 13, 0, 0, 13, 0, ⟨0, dp, tpRt⟩, tpId⟩
    let θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
    let f_r := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
    let f_id := (trinomialPolyHash 1 2 64 2 θ ⟨2, by decide⟩).val
    let st := (Memory.spec 0).clientState tabInitState (stepCoordFwdGenProg (sp, ((0, 165), 1)))
    (Memory.spec 0).clientResult tabInitState (stepCoordFwdGenProg (sp, ((0, 165), 1))) =
      ((5 ^^^ f_r, 2 ^^^ f_id), 6) ∧
    st.frontier = 26 ∧ Memory.WellFormed 16 st ∧
    Memory.Modifies (triScratchSet 16 tpRt) tabInitState st := by
  intro dp tpRt tpId sp θ f_r f_id st
  have hvpRt := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hf_rt := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1) (U := 64)
    (rp := setRouterBitOff sp.routerTemplate 13) (z := ⟨10, by decide⟩) (s₀ := tabInitState)
    (fun h1 => by simp [sp] at h1)
    (fun _ => ⟨hvpRt, tabInitState_spec.1, by decide, by decide, by decide⟩)
    tabInitState_spec.2.2.1
  obtain ⟨_, _, hmod_1, _, _, hfr_1, hwf_1⟩ := framedTriple_iff.mp hf_rt
  rw [clientState_width] at hmod_1 hfr_1 hwf_1
  have hmod_1_tri : Memory.Modifies (triScratchSet 16 tpRt) tabInitState
      ((Memory.spec 0).clientState tabInitState
        (routerRoundGenProg (setRouterBitOff sp.routerTemplate 13, 10))) := by
    rw [show routerScratchSet 16 (setRouterBitOff sp.routerTemplate 13) = triScratchSet 16 tpRt from
      by simp [routerScratchSet, sp, triScratchSet]] at hmod_1
    exact hmod_1
  have hvpId₀ := trinomial_witness_valid (kDeg := 2) (sOut := 2) (by decide) (by decide)
  have hvpId₁ := hvpId₀.with_frontier hfr_1
  have hf_id := idCompressorGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1) (U := 64)
    (xL := 2) hvpId₁ hwf_1
    (hvpRt.clmulTabRep_of_modifies tabInitState_spec.1 hmod_1_tri)
    (z := ⟨2, by decide⟩) (by decide) (by decide) (by decide)
  have hF := stepCoordFwdGenProg_framedTriple (w := 16) (u_m := 0) (id_m := 165) (q_m := 1)
    (sp := sp) (s₀ := tabInitState) (SR := triScratchSet 16 tpRt) (SI := triScratchSet 16 tpRt)
    (f_r := f_r) (id_next := 2 ^^^ f_id)
    (by
      dsimp only [sp]
      exact (hf_rt.mono le_rfl fun _ t ⟨_, h1, h2, h3⟩ => ⟨h1 (by simp [sp]), h2, h3⟩).frame_mono
        (by simp [routerScratchSet, sp, triScratchSet]))
    (fun t₁ ht₁ => by
      dsimp only [sp, tpId] at ht₁ ⊢
      rw [Nat.mul_zero, Nat.add_zero,
        show (165 >>> 4 &&& 2 ^ 2 - 1, 165 >>> 4 >>> 2) = (2, 2) from by decide]
      change t₁ = (Memory.spec 0).clientState tabInitState
        (routerRoundGenProg (setRouterBitOff sp.routerTemplate 13, 10)) at ht₁
      subst ht₁
      have hθ₁ := extractTrinomialSeed_of_modifies hvpId₀ rfl
        (show Memory.Modifies (triScratchSet 16 _) _ _ from hmod_1_tri)
      refine (hf_id.mono le_rfl fun _ _ ⟨h1, h2, h3⟩ => ?_).frame_mono
        (by simp [triScratchSet, tpRt])
      have h1' := congrArg Prod.fst h1
      dsimp only at h1'
      rw [hθ₁] at h1'
      exact ⟨h1', h2, h3⟩)
  obtain ⟨_, _, hmod_F, hr_F, hfr_F, hwf_F⟩ := framedTriple_iff.mp hF
  rw [clientResult_width] at hr_F
  rw [clientState_width] at hmod_F hfr_F hwf_F
  refine ⟨?_, hfr_F.trans tabInitState_spec.2.1, hwf_F, ?_⟩
  · dsimp only [sp]
    rw [hr_F, show 0 <<< 4 = 0 from by decide, Nat.zero_add,
      show 165 &&& 2 ^ 4 - 1 = 5 from by decide,
      show 1 <<< 2 + 165 >>> 4 >>> 2 = 6 from by decide]
  simpa only [Set.union_self] using hmod_F

/-- Behavioral round-trip verification of `stepCoordFwdGenProg_framedTriple` and
`stepCoordInvGenProg_framedTriple` on concrete coordinates `((0, 165), 1)`. -/
theorem test_stepCoord_roundtrip :
    let dp : DoubleTabEvalParams := ⟨16, 1, 13, 2, 2, 2, 4⟩
    let tpRt : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    let tpId : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 2⟩
    let sp : StepCoordParams := ⟨4, 2, 2, 13, 0, 0, 13, 0, ⟨0, dp, tpRt⟩, tpId⟩
    let fwdRes :=
      (Memory.spec 0).clientResult tabInitState (stepCoordFwdGenProg (sp, ((0, 165), 1)))
    let st := (Memory.spec 0).clientState tabInitState (stepCoordFwdGenProg (sp, ((0, 165), 1)))
    (Memory.spec 0).clientResult st (stepCoordInvGenProg (sp, fwdRes)) = ((0, 165), 1) := by
  intro dp tpRt tpId sp fwdRes st
  obtain ⟨hfwd, hfr_st, hwf_st, hmod_st⟩ := stepCoord_fwd_eval
  set θ := extractTrinomialSeed 1 13 1 3 2 1 16 rfl tabInitState.mem
  set f_r := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).val
  set f_id := (trinomialPolyHash 1 2 64 2 θ ⟨2, by decide⟩).val
  have hf_lt : f_r < 16 := (trinomialPolyHash 1 2 64 4 θ ⟨10, by decide⟩).isLt
  have hu_lt : 5 ^^^ f_r < 16 := Nat.xor_lt_two_pow (show 5 < 2 ^ 4 by decide) hf_lt
  have hu_sh : (5 ^^^ f_r) >>> 4 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt hu_lt
  have hvpRt := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hvpId₀ := trinomial_witness_valid (kDeg := 2) (sOut := 2) (by decide) (by decide)
  have hvpId_st := hvpId₀.with_frontier (hfr_st.trans tabInitState_spec.2.1.symm)
  have hvpRt_st := hvpRt.with_frontier (hfr_st.trans tabInitState_spec.2.1.symm)
  have htab_st := hvpRt.clmulTabRep_of_modifies tabInitState_spec.1 hmod_st
  have hθ_st := extractTrinomialSeed_of_modifies hvpId₀ rfl
    (show Memory.Modifies (triScratchSet 16 _) _ _ from hmod_st)
  have hI := idCompressorGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1) (U := 64)
    (xL := 2 ^^^ f_id) hvpId_st hwf_st htab_st (z := ⟨2, by decide⟩)
    (by decide) (by decide) (by decide)
  have hprim : (2 ^^^ f_id) ^^^ f_id = 2 := by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  obtain ⟨_, _, hmod_1, _, hfr_I, hwf_I⟩ := framedTriple_iff.mp hI
  rw [clientState_width (w := 16)] at hmod_1 hfr_I hwf_I
  have hmod_1_rt : Memory.Modifies (triScratchSet 16 tpRt) st _ :=
    show Memory.Modifies (triScratchSet 16 tpRt) st _ from hmod_1
  have hvpRt_1 := hvpRt_st.with_frontier hfr_I
  have hR := routerRoundGenProg_framedTriple (w := 16) (totalBits := 77) (t_step := 1) (U := 64)
    (rp := setRouterBitOff sp.routerTemplate 13) (z := ⟨10, by decide⟩)
    (s₀ := (Memory.spec 0).clientState st (idCompressorGenProg (tpId, (2 ^^^ f_id, 2))))
    (fun h1 => by simp [sp] at h1)
    (fun _ => ⟨hvpRt_1, hvpRt_st.clmulTabRep_of_modifies htab_st hmod_1_rt,
      by decide, by decide, by decide⟩) hwf_I
  have hInv := stepCoordInvGenProg_framedTriple (w := 16) (u_next := 5 ^^^ f_r)
    (id_next := 2 ^^^ f_id) (q_next := 6) (sp := sp) (s₀ := st)
    (SI := triScratchSet 16 tpRt) (SR := triScratchSet 16 tpRt) (primL := 2) (f_r := f_r)
    (by
      dsimp only [sp, tpId]
      rw [Nat.mul_zero, Nat.add_zero, show 6 &&& 2 ^ 2 - 1 = 2 from by decide]
      refine (hI.mono le_rfl fun _ _ ⟨h1, h2, h3⟩ => ?_).frame_mono
        (by simp [triScratchSet, tpRt])
      have h1' := congrArg Prod.fst h1
      dsimp only at h1'
      rw [hθ_st, hprim] at h1'
      exact ⟨h1', h2, h3⟩)
    (fun t₁ ht₁ => by
      dsimp only [sp] at ht₁ ⊢
      rw [Nat.mul_zero, Nat.add_zero, show 6 &&& 2 ^ 2 - 1 = 2 from by decide] at ht₁ ⊢
      change t₁ = (Memory.spec 0).clientState st
        (idCompressorGenProg (tpId, (2 ^^^ f_id, 2))) at ht₁
      rw [show 2 + 2 <<< 2 = 10 from by decide]
      subst ht₁
      have hθ₁ := (extractTrinomialSeed_of_modifies hvpRt_st rfl hmod_1_rt).trans hθ_st
      refine (hR.mono le_rfl fun _ t ⟨_, h1, h2, h3⟩ => ?_).frame_mono
        (by simp [routerScratchSet, sp, triScratchSet])
      have h1' := h1 (by simp [sp])
      dsimp only [setRouterBitOff, sp, tpRt] at h1'
      rw [hθ₁] at h1'
      exact ⟨h1', h2, h3⟩)
  obtain ⟨_, _, _, hr_Inv, _⟩ := framedTriple_iff.mp hInv
  rw [clientResult_width] at hr_Inv
  dsimp only [fwdRes]
  rw [hfwd, hr_Inv]
  have hu_mod : (5 ^^^ f_r) &&& (2 ^ 4 - 1) = 5 ^^^ f_r := by
    rw [show 2 ^ 4 - 1 = 15 from rfl, Nat.and_two_pow_sub_one_eq_mod _ 4]
    exact Nat.mod_eq_of_lt hu_lt
  simp only [sp, hu_sh, hu_mod, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  decide

/-- Native `ExecWithin 16` (`¬ReadsWidth`, `y ≠ x`) certification via
`realizes_evalTrinomialGen` on `(tpK2, 5)`. -/
theorem test_native_trinomial_execWithin :
    let tp : TrinomialEvalParams := ⟨16, 1, 13, 10, 2, 18, 1, 3, 2, 4⟩
    ∃ (r T : ℕ) (f : Fin r) (src : Fin 11 → Fin r) (res : Fin 1 → Fin r) (c : Code .exact r)
      (x y : Data r),
      ¬c.ReadsWidth ∧ x.regs ∘ src = WordEncoding.encode (tp, 5) ∧
      x = mkTestData f tabInitState.frontier (WordEncoding.encode (tp, 5)) tabInitState.mem ∧
      memoryState f x = tabInitState ∧ ExecWithin 16 c x y T ∧
      y.regs (res 0) = 9 ∧ y.regs f = 26 ∧ y.mem 0 = 555 ∧ y.mem 25 = 999 ∧ y ≠ x := by
  intro tp
  obtain ⟨r, C, f, src, res, c, hnw, hrun⟩ := runNativeShared realizes_evalTrinomialGen
  have hvp := trinomial_witness_valid (kDeg := 2) (sOut := 4) (by decide) (by decide)
  have hpre : EvalTrinomialPre 16 (tp, 5) tabInitState :=
    ⟨77, 1, hvp, tabInitState_spec.1, by decide, by decide, by decide⟩
  have hft := evalTrinomialGenProg_framedTriple (U := 64) hvp tabInitState_spec.2.2.1
    tabInitState_spec.1 (z := ⟨5, by decide⟩) (by decide) (by decide) (by decide)
  obtain ⟨x, y, hinit, hsrc, hm_x, hex, hm, hout⟩ := hrun 16 (tp, 5) tabInitState
    (fun i => by fin_cases i <;> decide) tabInitState_spec.2.2.1 hpre hft.validHistory
  have hr_eq : y.regs (res 0) = 9 := by
    have h0 := hout 0
    rw [clientResult_width, test_trinomial_eval_boundaries_and_nonzero.2.2.2.2.2] at h0
    exact h0
  have hst :
      memoryState f y =
        (Memory.spec 0).clientState tabInitState (evalTrinomialGenProg (tp, 5)) := by
    rw [hm, clientState_width]
  have hc0 := tri_eval_case (kDeg := 2) (sOut := 4) (zVal := 5) (by decide) (by decide) (by decide)
  have hfr_y : y.regs f = 26 := (congrArg Memory.State.frontier hst).trans hc0.2.1
  have hm0 : y.mem 0 = 555 := (congrArg (fun st => st.mem 0) hst).trans hc0.2.2.2.1
  have hm25 : y.mem 25 = 999 := (congrArg (fun st => st.mem 25) hst).trans hc0.2.2.2.2.1
  exact ⟨r, C * (memoryCost (evalTrinomialGenProg (tp, 5)) tabInitState + 1), f, src, res, c, x, y,
    hnw, hsrc, hinit, hm_x, hex, hr_eq, hfr_y, hm0, hm25,
    ne_of_reg_ne_init hinit hr_eq (by decide) (by rw [tabInitState_spec.2.1]; decide)
      (fun j => by fin_cases j <;> decide)⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantTrinomialRoute

end
