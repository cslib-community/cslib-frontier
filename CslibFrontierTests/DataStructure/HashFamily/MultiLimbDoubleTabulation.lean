/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Checked Tests for `MultiLimbDoubleTabulation`

Exercises concrete multi-limb bit assembly (single-limb, full, truncated, discarded trailing limb,
zero-padded high bits, and zero limbs), joint `w = 64` satisfiability of `MultiLimbPre` with
non-vacuous conditional `2`-wise independence, and end-to-end native Word-RAM execution for
`Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation`.
-/

public section

namespace CslibFrontierTests.DataStructure.HashFamily.MultiLimbDoubleTabulation

open Cslib Cslib.Probability Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
open Cslib.DataStructure.HashFamily.WordRAM.MultiLimbDoubleTabulation
open Finset
open scoped ENNReal

/-- Concrete 16-bit memory layout encoding two salted limbs (`5` and `6`) at `sBase = 4`. -/
def sampleMem (a : ℕ) : ℕ :=
  if a = 6 then (1 <<< 11) ||| (2 <<< 14) else if a = 10 then (5 <<< 3) ||| (6 <<< 6) else 0

/-- Concrete double-tabulation seed extracted from `sampleMem`. -/
def sampleSeed : Seed 4 1 1 3 3 :=
  extractSeed 4 16 4 1 1 3 3 sampleMem

/-- Concrete 16-bit `HashParams` for `sampleSeed`. -/
def sampleHp : HashParams :=
  mkHashParams 16 4 4 1 1 3 3

/-- Unified 64-bit `HashParams` for the joint `MultiLimbPre` and `GoodTop` witness. -/
def sampleHp64 : HashParams :=
  mkHashParams 64 4 4 1 8 34 34

private theorem sampleSeed_rep : SeedRep 4 16 4 1 1 3 3 sampleSeed sampleMem :=
  seedRep_extractSeed (by decide : sampleMem 4 < 2 ^ (4 - 1))

private theorem sample_limb1_val :
    (evalSalted 16 4 4 1 1 3 3 (2 ^ 3) sampleSeed (⟨1, by decide⟩, ⟨0, by decide⟩)).val = 5 := by
  have hspec := evalProg_spec (U := 16) (R := 4) (s_max := 2 ^ 3)
    (s := { mem := sampleMem, frontier := 14 }) (by decide : 0 < 4) le_rfl sampleSeed_rep
    ⟨1, by decide⟩ ⟨0, by decide⟩
  rw [← hspec.1]
  decide

private theorem sample_limb2_val :
    (evalSalted 16 4 4 1 1 3 3 (2 ^ 3) sampleSeed (⟨2, by decide⟩, ⟨0, by decide⟩)).val = 6 := by
  have hspec := evalProg_spec (U := 16) (R := 4) (s_max := 2 ^ 3)
    (s := { mem := sampleMem, frontier := 14 }) (by decide : 0 < 4) le_rfl sampleSeed_rep
    ⟨2, by decide⟩ ⟨0, by decide⟩
  rw [← hspec.1]
  decide

private theorem sample_evalMultiLimb_eq {L sOut target : ℕ}
    (hs : 1 + L ≤ 2 ^ 3) (htgt : target < 2 ^ sOut)
    (hbits : ∀ k < sOut,
      (if k / 3 < L then
        (if k / 3 = 0 then (5 : ℕ) else 6).testBit (k % 3)
      else false) = target.testBit k)
    (hL : L ≤ 2) :
    (evalMultiLimb 16 4 4 1 1 3 1 L sOut hs sampleSeed ⟨0, by decide⟩).val = target := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < sOut
  · rw [testBit_evalMultiLimb (by decide : 0 < 3) sampleSeed ⟨0, by decide⟩ hk]
    by_cases hdiv : k / 3 < L
    · simp only [hdiv, ↓reduceDIte]
      have hval : (evalSalted 16 4 4 1 1 3 3 (2 ^ 3) sampleSeed
          (⟨1 + k / 3, by omega⟩, ⟨0, by decide⟩)).val =
          if k / 3 = 0 then 5 else 6 := by
        have : k / 3 = 0 ∨ k / 3 = 1 := by omega
        rcases this with h0 | h1
        · simp only [h0, ↓reduceIte]
          exact sample_limb1_val
        · simp only [h1, one_ne_zero, ↓reduceIte]
          exact sample_limb2_val
      rw [hval]
      simpa only [hdiv, ↓reduceIte] using hbits k hk
    · simp only [hdiv, ↓reduceDIte]
      simpa only [hdiv, ↓reduceIte] using hbits k hk
  · have hlt1 : (evalMultiLimb 16 4 4 1 1 3 1 L sOut hs sampleSeed ⟨0, by decide⟩).val < 2 ^ k :=
      (evalMultiLimb 16 4 4 1 1 3 1 L sOut hs sampleSeed ⟨0, by decide⟩).isLt.trans_le
        (Nat.pow_le_pow_right two_pos (not_lt.mp hk))
    have hlt2 : target < 2 ^ k :=
      htgt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hk))
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem sample_multiLimb_assembly :
    (evalMultiLimb 16 4 4 1 1 3 1 1 3 (by decide) sampleSeed ⟨0, by decide⟩).val = 5 ∧
    (evalMultiLimb 16 4 4 1 1 3 1 2 6 (by decide) sampleSeed ⟨0, by decide⟩).val = 53 ∧
    (evalMultiLimb 16 4 4 1 1 3 1 2 5 (by decide) sampleSeed ⟨0, by decide⟩).val = 21 ∧
    (evalMultiLimb 16 4 4 1 1 3 1 2 2 (by decide) sampleSeed ⟨0, by decide⟩).val = 1 ∧
    (evalMultiLimb 16 4 4 1 1 3 1 1 5 (by decide) sampleSeed ⟨0, by decide⟩).val = 5 ∧
    (evalMultiLimb 16 4 4 1 1 3 1 0 3 (by decide) sampleSeed ⟨0, by decide⟩).val = 0 :=
  ⟨sample_evalMultiLimb_eq (by decide) (by decide) (by decide) (by decide),
    sample_evalMultiLimb_eq (by decide) (by decide) (by decide) (by decide),
    sample_evalMultiLimb_eq (by decide) (by decide) (by decide) (by decide),
    sample_evalMultiLimb_eq (by decide) (by decide) (by decide) (by decide),
    sample_evalMultiLimb_eq (by decide) (by decide) (by decide) (by decide),
    sample_evalMultiLimb_eq (by decide) (by decide) (by decide) (by decide)⟩

private theorem sampleHp_hashEnv : HashEnv 16 sampleHp 4 :=
  ⟨4, 4, 1, 1, 3, 3, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, rfl⟩

private theorem sampleHp64_hashEnv : HashEnv 64 sampleHp64 8 := by
  refine ⟨4, 4, 1, 8, 34, 34, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, by decide, by decide, ?_, rfl⟩
  · dsimp only [topEntries]
    norm_num
  · dsimp only [botEntries]
    norm_num
  · dsimp only [Fits, space, topWords, botWords, topEntries, botEntries, packedWords]
    norm_num

theorem sample_twoLimb_kWise_nonvacuous :
    let W_set : Finset (Fin 16) := {0, 1}
    let s64 : Memory.State := { mem := fun _ => 0, frontier := 8 + space 64 1 8 34 34 }
    MultiLimbPre 64 ⟨sampleHp64, 8, 1, 1, 2, 50⟩ s64 ∧
    (PMF.uniformOfFintype (Seed 4 1 8 34 34)).toOuterMeasure
      {θ | ¬ GoodTop 16 4 4 1 8 34 (2 * 2) W_set θ.alpha θ.top} ≤ (5 : ℝ≥0∞) / 32 ∧
    ∃ α T₁, GoodTop 16 4 4 1 8 34 (2 * 2) W_set α T₁ ∧
      IsKWiseIndependentHash 2
        (fun (T₂ : DoubleTabBotSeed 8 34 34) (u : W_set) =>
          evalMultiLimb 16 4 4 1 8 34 1 2 50 (by norm_num) ⟨α, T₁, T₂⟩ u.val) := by
  intro W_set s64
  have hpre64 : MultiLimbPre 64 ⟨sampleHp64, 8, 1, 1, 2, 50⟩ s64 := by
    refine ⟨sampleHp64_hashEnv, by decide, by decide, by decide, ?_, ?_⟩
    · dsimp only [sampleHp64, hpPowB_mk]
      norm_num
    · dsimp only [Fits, sampleHp64, hpBChar_mk]
      norm_num
  have hcode : 2 * doubleTabCodeBound (1 + 1) 8 2 (2 * 2) ≤ 2 ^ ((2 - 1) * 34) := by
    dsimp only [doubleTabCodeBound]
    norm_num
  have hle := toOuterMeasure_not_goodTop_le (R := 4) (M_out := 34)
    (by decide : 0 < 4) (by decide : 16 ≤ 2 ^ 4) (by decide : 1 ≤ 2)
    (by decide : 8 = 2 * 2 * (1 + 1)) hcode W_set
  have hW : #W_set = 2 := by decide
  have hcb : doubleTabCodeBound (1 + 1) 8 2 (2 * 2) = 2 ^ 31 := by
    dsimp only [doubleTabCodeBound]
    norm_num
  have hprob : (PMF.uniformOfFintype (Seed 4 1 8 34 34)).toOuterMeasure
      {θ | ¬ GoodTop 16 4 4 1 8 34 (2 * 2) W_set θ.alpha θ.top} ≤ (5 : ℝ≥0∞) / 32 := by
    refine hle.trans ?_
    rw [hW, hcb]
    have ht1 : (((2 * (2 - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 4) = (4 : ℝ≥0∞) / 32 := by
      rw [show (((2 * (2 - 1) : ℕ) : ℝ≥0∞)) = 2 * 1 by norm_num,
        show (2 : ℝ≥0∞) ^ 4 = 2 * 8 by norm_num,
        ENNReal.mul_div_mul_left 1 8 (by norm_num) (by norm_num),
        show (4 : ℝ≥0∞) = 4 * 1 by norm_num,
        show (32 : ℝ≥0∞) = 4 * 8 by norm_num,
        ENNReal.mul_div_mul_left 1 8 (by norm_num) (by norm_num)]
    have ht2 : (2 * ((2 ^ 31 : ℕ) : ℝ≥0∞) ^ 2) / ((2 : ℝ≥0∞) ^ ((2 - 1) * 34)) ^ 2 =
        (1 : ℝ≥0∞) / 32 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have hnum : (2 * ((2 : ℝ≥0∞) ^ 31) ^ 2) = (2 : ℝ≥0∞) ^ 63 * 1 := by ring
      have hden : ((2 : ℝ≥0∞) ^ ((2 - 1) * 34)) ^ 2 = (2 : ℝ≥0∞) ^ 63 * 32 := by
        change ((2 : ℝ≥0∞) ^ 34) ^ 2 = _
        rw [← pow_mul]
        change (2 : ℝ≥0∞) ^ (63 + 5) = _
        rw [pow_add, show (2 : ℝ≥0∞) ^ 5 = 32 by norm_num]
      rw [hnum, hden]
      exact ENNReal.mul_div_mul_left 1 32 (by positivity) (ENNReal.pow_ne_top (by norm_num))
    rw [ht1, ht2, ← ENNReal.add_div]
    norm_num
  refine ⟨hpre64, hprob, ?_⟩
  have hex : ∃ θ : Seed 4 1 8 34 34, GoodTop 16 4 4 1 8 34 (2 * 2) W_set θ.alpha θ.top := by
    by_contra hall
    push Not at hall
    have huniv : {θ : Seed 4 1 8 34 34 | ¬ GoodTop 16 4 4 1 8 34 (2 * 2) W_set θ.alpha θ.top} =
        Set.univ := Set.eq_univ_of_forall hall
    rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe] at hprob
    have hlt : ((5 : ℝ≥0∞) / 32) < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    exact not_lt_of_ge hprob hlt
  obtain ⟨θ, hgood⟩ := hex
  exact ⟨θ.alpha, θ.top, hgood,
    isKWiseIndependentHash_evalMultiLimb_of_goodTop (by decide) (by norm_num) (by decide)
      (by decide) hgood⟩

theorem sample_prog_boundary_branches :
    let s : Memory.State := { mem := sampleMem, frontier := 14 }
    ((Memory.spec 0).clientResult s (evalMultiLimbProg 16 4 4 1 1 3 4 0 1 2 2) = 1 ∧
      memoryCost (evalMultiLimbProg 16 4 4 1 1 3 4 0 1 2 2) s = 14) ∧
    ((Memory.spec 0).clientResult s (evalMultiLimbProg 16 4 4 1 1 3 4 0 1 1 5) = 5 ∧
      memoryCost (evalMultiLimbProg 16 4 4 1 1 3 4 0 1 1 5) s = 7) ∧
    ((Memory.spec 0).clientResult s (evalMultiLimbProg 16 4 4 1 1 3 4 0 1 0 3) = 0 ∧
      memoryCost (evalMultiLimbProg 16 4 4 1 1 3 4 0 1 0 3) s = 0) := by
  intro s
  have hfr : 4 + space 16 1 1 3 3 ≤ s.frontier := by
    change 4 + space 16 1 1 3 3 ≤ 14
    decide
  have h1 := evalMultiLimbProg_spec (U := 16) (R := 4) (sStart := 1) (L := 2) (sOut := 2) (s := s)
    (by decide) sampleSeed_rep ⟨0, by decide⟩
    ⟨sampleHp_hashEnv, by decide, by decide, by decide, by decide, by decide⟩ hfr
  have h2 := evalMultiLimbProg_spec (U := 16) (R := 4) (sStart := 1) (L := 1) (sOut := 5) (s := s)
    (by decide) sampleSeed_rep ⟨0, by decide⟩
    ⟨sampleHp_hashEnv, by decide, by decide, by decide, by decide, by decide⟩ hfr
  have h3 := evalMultiLimbProg_spec (U := 16) (R := 4) (sStart := 1) (L := 0) (sOut := 3) (s := s)
    (by decide) sampleSeed_rep ⟨0, by decide⟩
    ⟨sampleHp_hashEnv, by decide, by decide, by decide, by decide, by decide⟩ hfr
  refine ⟨⟨(framedTriple_iff_realization.mp h1).2.2.2.1.trans sample_multiLimb_assembly.2.2.2.1,
      memoryCost_evalMultiLimbProg 16 4 4 1 1 3 4 0 1 2 2 s⟩,
    ⟨(framedTriple_iff_realization.mp h2).2.2.2.1.trans sample_multiLimb_assembly.2.2.2.2.1,
      memoryCost_evalMultiLimbProg 16 4 4 1 1 3 4 0 1 1 5 s⟩,
    ⟨(framedTriple_iff_realization.mp h3).2.2.2.1.trans sample_multiLimb_assembly.2.2.2.2.2,
      memoryCost_evalMultiLimbProg 16 4 4 1 1 3 4 0 1 0 3 s⟩⟩

theorem realizes_evalMultiLimbGen_endToEnd :
    let dArg : MultiLimbInput := ⟨sampleHp, 4, 0, 1, 2, 5⟩
    let r := (1 + 21) + (1 + realizes_evalMultiLimbGen.scratchSize + 1)
    let frontier : Fin r := ⟨0, by omega⟩
    let src : Fin 21 → Fin r := fun i => ⟨1 + i.val, by omega⟩
    let tmp : Fin (1 + realizes_evalMultiLimbGen.scratchSize + 1) → Fin r :=
      fun j => ⟨(1 + 21) + j.val, by omega⟩
    let code := realizes_evalMultiLimbGen.code frontier src tmp
    let enc := encMultiLimbInput dArg
    let x : Data r :=
      { regs := fun i =>
          if i.val = 0 then 14
          else if h : i.val - 1 < 21 then enc ⟨i.val - 1, h⟩
          else 0
        mem := sampleMem }
    ¬code.ReadsWidth ∧
    memoryCost (evalMultiLimbProg 16 4 4 1 1 3 4 0 1 2 5) (memoryState frontier x) = 14 ∧
    ∃ y, ExecWithin 16 code x y (realizes_evalMultiLimbGen.factor * 15) ∧
      memoryState frontier y = memoryState frontier x ∧
      y.regs (tmp ⟨0, by omega⟩) = 21 ∧
      y ≠ x := by
  intro dArg r frontier src tmp code enc x
  have hspec := realizes_evalMultiLimbGen.code_spec frontier src tmp
    (fun a b hab => Fin.ext (by
      have hval := congrArg Fin.val hab
      dsimp only [tmp] at hval
      omega))
    (fun i j h => by
      have hval := congrArg Fin.val h
      dsimp only [src, tmp] at hval
      omega)
    (fun j h => by
      have hval := congrArg Fin.val h
      dsimp only [tmp, frontier] at hval
      omega)
    (fun i h => by
      have hval := congrArg Fin.val h
      dsimp only [src, frontier] at hval
      omega)
  have hcost :
      memoryCost (evalMultiLimbProg 16 4 4 1 1 3 4 0 1 2 5) (memoryState frontier x) = 14 :=
    memoryCost_evalMultiLimbProg 16 4 4 1 1 3 4 0 1 2 5 (memoryState frontier x)
  have hencFits : ∀ j : Fin 21, Fits 16 (enc j) :=
    encMultiLimbInput_fits (a := dArg) (fits_mkHashParams sampleHp_hashEnv)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hxBdd : x.Bounded 16 := by
    refine ⟨fun i => ?_, fun a => ?_⟩
    · dsimp only [x]
      split_ifs with h0 h21
      · decide
      · exact hencFits ⟨i.val - 1, h21⟩
      · decide
    · dsimp only [x, sampleMem]
      split_ifs <;> decide
  have hsrcEq : x.regs ∘ src = enc := by
    funext i
    have hi0 : 1 + i.val ≠ 0 := by omega
    have hiLt : (1 + i.val) - 1 < 21 := by omega
    dsimp only [Function.comp_apply, x, src]
    simp only [hi0, hiLt, ↓reduceIte, ↓reduceDIte]
    refine congrArg enc (Fin.ext ?_)
    dsimp only
    omega
  have hpre : MultiLimbPre 16 dArg (memoryState frontier x) :=
    ⟨sampleHp_hashEnv, by decide, by decide, by decide, by decide, by decide⟩
  have hfr : 4 + space 16 1 1 3 3 ≤ (memoryState frontier x).frontier := by
    change 4 + space 16 1 1 3 3 ≤ x.regs frontier
    have hxf : x.regs frontier = 14 := by
      dsimp only [x, frontier]
      simp
    rw [hxf]
    decide
  have hft := evalMultiLimbProg_spec (U := 16) (R := 4) (s := memoryState frontier x)
    (by decide) sampleSeed_rep ⟨0, by decide⟩ hpre hfr
  obtain ⟨y, hex, hst, hout, -⟩ := hspec.2 16 dArg x hxBdd hsrcEq hpre hft.validHistory
  have hresEq : (Memory.spec 0).clientResult (memoryState frontier x)
      (evalMultiLimbGenProg dArg) = 21 :=
    (framedTriple_iff_realization.mp hft).2.2.2.1.trans sample_multiLimb_assembly.2.2.1
  have hstEq : (Memory.spec 0).clientState (memoryState frontier x)
      (evalMultiLimbGenProg dArg) = memoryState frontier x :=
    (framedTriple_iff_realization.mp hft).2.2.2.2
  have houtVal : y.regs (tmp ⟨0, by omega⟩) = 21 := by
    have hout0 := hout ⟨0, by decide⟩
    rw [clientResult_width] at hout0
    exact hout0.trans hresEq
  have hne : y ≠ x := by
    intro heq
    have hx0 : x.regs (tmp ⟨0, by omega⟩) = 0 := by
      dsimp only [x, tmp]
      simp only [show ¬(1 + 21 + 0 = 0) by omega, show ¬(1 + 21 + 0 - 1 < 21) by omega,
        ↓reduceIte, ↓reduceDIte]
    rw [heq, hx0] at houtVal
    omega
  refine ⟨hspec.1, hcost, y, ?_, ?_, houtVal, hne⟩
  · have hcostGen : memoryCost (evalMultiLimbGenProg dArg) (memoryState frontier x) = 14 := hcost
    rw [hcostGen] at hex
    exact hex
  · rw [hst, clientState_width]
    exact hstEq

end CslibFrontierTests.DataStructure.HashFamily.MultiLimbDoubleTabulation

end
