/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (test file)

import CslibFrontier.Init
import CslibFrontier.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
import CslibFrontier.Probability.KWiseIndependent.Concentration
import CslibFrontier.Probability.KWiseIndependent.VarianceTail

/-!
# Checked Tests for `VarianceTail`, `BitPackedArrayProg`, and `BitPackedDoubleTabulation`

Exercises concrete non-vacuous witnesses for:
1. `Cslib.Probability.IsKWiseIndependentHash` (`VarianceTail`),
2. `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray` (`BitPackedArrayProg`),
3. `Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation` (slot layout, `HashEnv`,
   `EvalGenPre` at `frontier = 0`, `evalProg_spec`, `realizesBounded_evalGen`, and non-trivial
   `< 1` `GoodTop` failure + conditional `k`-wise independence).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BitPackedDoubleTabulation

open Cslib Cslib.Probability Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
open Finset Fintype
open scoped BigOperators ENNReal

/-! ## 1. `VarianceTail`: concrete non-trivial moment and multi-salt collision bounds -/

/-- Indicator score `g _ y = 1` iff `y = 0` on `Fin 8`, with mean `1 / 8` and `[0, 1]` range. -/
def zeroScore (_x : Fin 4) (y : Fin 8) : ℝ :=
  if y.val = 0 then 1 else 0

theorem zeroScore_mem_Icc (x : Fin 4) (y : Fin 8) : zeroScore x y ∈ Set.Icc 0 1 := by
  dsimp only [zeroScore]; split_ifs <;> norm_num

theorem expect_zeroScore (x : Fin 4) : (𝔼 y : Fin 8, zeroScore x y) = (1 : ℝ) / 8 := by
  rw [Finset.expect_eq_sum_div_card]
  have hsum : (∑ y ∈ (univ : Finset (Fin 8)), zeroScore x y) = 1 := by
    rw [Fin.sum_univ_eight]; dsimp only [zeroScore]; norm_num
  rw [hsum]; simp only [card_univ, Fintype.card_fin]; norm_num

open Classical in
theorem varianceTail_Icc_nontrivial :
    let h := (id : (Fin 4 → Fin 8) → Fin 4 → Fin 8)
    (dens {i | (2 : ℝ) ≤ |∑ x ∈ (univ : Finset (Fin 4)),
        (zeroScore x (h i x) - 𝔼 y, zeroScore x y)|} : ℝ) ≤ (1 : ℝ) / 4 := by
  intro h
  have hh : IsKWiseIndependentHash (2 * 1) h := isKWiseIndependentHash_id 2
  have hbound := hh.dens_filter_le_abs_sum_sub_expect_of_Icc (m := 1) le_rfl univ zeroScore
    (fun x _ y => zeroScore_mem_Icc x y) (a := 2) (by norm_num)
  have hsum_exp : (∑ x ∈ (univ : Finset (Fin 4)), 𝔼 y, zeroScore x y) = (1 : ℝ) / 2 := by
    simp only [expect_zeroScore, sum_const, card_univ, Fintype.card_fin]; norm_num
  refine hbound.trans_eq ?_; rw [hsum_exp]; norm_num

theorem abs_expect_sub_expect_cube_zeroScore :
    |𝔼 y : Fin 8, (zeroScore 0 y - 𝔼 y', zeroScore 0 y') ^ 3| ≤ (1 : ℝ) / 8 :=
  (abs_expect_sub_expect_pow_le (zeroScore 0) (zeroScore_mem_Icc 0) (by decide : 2 ≤ 3)).trans_eq
    (expect_zeroScore 0)

theorem multiSalt_collision_nontrivial :
    let H := (id : (Fin 2 × Fin 2 → Fin 8) → Fin 2 × Fin 2 → Fin 8)
    let S_b : Finset (Fin 2) := {0, 1}
    (dens ({i | ∀ s : Fin 2, ∃ u ∈ S_b, ∃ v ∈ S_b, u ≠ v ∧ H i (s, u) = H i (s, v)} :
      Finset (Fin 2 × Fin 2 → Fin 8)) : ℝ) ≤ (1 : ℝ) / 4 := by
  intro H S_b
  have hh : IsKWiseIndependentHash (2 * 2) H := isKWiseIndependentHash_id 4
  have hbound : (dens ({i | ∀ s : Fin 2, ∃ u ∈ S_b, ∃ v ∈ S_b, u ≠ v ∧ H i (s, u) = H i (s, v)} :
      Finset (Fin 2 × Fin 2 → Fin 8)) : ℝ) ≤ ((#S_b : ℝ) ^ 2 / Fintype.card (Fin 8)) ^ 2 := by
    convert hh.dens_forall_salt_exists_collision_le S_b using 3
    ext i; simp
  have hcard : #S_b = 2 := by decide
  refine hbound.trans_eq ?_; rw [hcard, Fintype.card_fin]; norm_num

theorem batch_salt_colliding_nontrivial :
    let H := (id : (Fin 2 × Fin 4 → Fin 32) → Fin 2 × Fin 4 → Fin 32)
    let Q_set : Finset (Fin 4) := univ
    let W_set : Finset (Fin 4) := {0, 1, 2}
    let bad : Finset (Fin 2 × Fin 4 → Fin 32) :=
      {i | 2 * 2 ≤ #(Q_set.filter fun u =>
        ∃ v ∈ W_set, u ≠ v ∧ ∃ s : Fin 2, H i (s, u) = H i (s, v))}
    0 < (dens bad : ℝ) ∧ (dens bad : ℝ) ≤ (9 : ℝ) / 16 := by
  intro H Q_set W_set bad
  refine ⟨?_, ?_⟩
  · have hmem : (fun _ : Fin 2 × Fin 4 => (0 : Fin 32)) ∈ bad := by
      simp only [bad, mem_filter, mem_univ, true_and, H, id_eq]
      have hall : Q_set.filter (fun u : Fin 4 =>
          ∃ v ∈ W_set, u ≠ v ∧ ∃ _s : Fin 2, True) = Q_set := by
        rw [filter_true_of_mem]
        intro u _
        by_cases hu0 : u = 0
        · exact ⟨1, by decide, hu0 ▸ by decide, 0, trivial⟩
        · exact ⟨0, by decide, hu0, 0, trivial⟩
      simpa only [hall] using (by decide : 2 * 2 ≤ #Q_set)
    exact NNRat.cast_pos.mpr (dens_pos.mpr ⟨_, hmem⟩)
  · have hh : IsKWiseIndependentHash (2 * 2) H := isKWiseIndependentHash_id 4
    have hbound : (dens bad : ℝ) ≤
        (((#Q_set * #W_set * 2 : ℕ) : ℝ) / Fintype.card (Fin 32)) ^ 2 := by
      dsimp only [bad]
      convert hh.dens_card_salt_colliding_ge_le Q_set W_set using 3
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      congr! 2
      ext u
      simp
    have hQ : #Q_set = 4 := by decide
    have hW : #W_set = 3 := by decide
    refine hbound.trans_eq ?_
    rw [hQ, hW, Fintype.card_fin]
    norm_num

/-! ## 2. `BitPackedArrayProg`: round-trip and straddling `ExecBounded` witness -/

theorem bitPackedArrayProg_roundTrip :
    let prog : Memory.Prog (ℕ × ℕ) := do
      writePackedProg 4 2 5 8 1 29
      writePackedProg 4 2 5 8 2 13
      let v₁ ← readPackedProg 4 2 5 8 1
      let v₂ ← readPackedProg 4 2 5 8 2
      pure (v₁, v₂)
    let s₀ : Memory.State := { mem := fun _ => 0, frontier := 16 }
    (Memory.spec 8).ValidHistory s₀ ((Memory.spec 8).clientHistory s₀ prog) ∧
    (Memory.spec 0).clientResult s₀ prog = (29, 13) ∧
    memoryCost prog s₀ = 12 := by
  decide

theorem writePackedCode_execBounded_native :
    let x : Data 10 := { mem := fun _ => 0, regs := ![0, 2, 5, 0, 0, 0, 0, 0, 8, 3] }
    ∃ x₂ : Data 10,
      ExecBounded 8 10 writePackedCode x x₂ 45 ∧
      readPacked 0 3 8 x₂.mem 2 = 5 ∧ x₂.mem 1 = 1 ∧ x₂ ≠ x := by
  intro x
  have hx : x.Bounded 8 := ⟨fun i => by fin_cases i <;> decide, fun _ => by dsimp only [x]; decide⟩
  obtain ⟨x₂, hex, hmem, _, _, _⟩ := writePackedCode_execBounded (base := 0) (offset := 0)
    (N := 4) (k := 3) (w := 8) (idx := 2) (val := 5) (L := 10)
    (by decide) (by decide) (by decide) hx rfl rfl rfl rfl rfl (by decide) (by decide)
  have hread : readPacked 0 3 8 x₂.mem 2 = 5 := by
    rw [hmem]; exact readPacked_writePacked_self 0 3 8 x.mem 2 (by decide)
  have hmem1 : x₂.mem 1 = 1 := by rw [hmem]; decide
  refine ⟨x₂, hex, hread, hmem1, fun h => ?_⟩
  have h0 : readPacked 0 3 8 x.mem 2 = 0 := readPacked_zero (mem := x.mem) rfl rfl
  rw [h, h0] at hread; exact absurd hread (by decide)

/-! ## 3. `BitPackedDoubleTabulation`: layout, `GoodTop`, and non-vacuous execution -/

-- The structure encoder must preserve all sixteen words of the former slot map.
example (w w₀ R c_tab d b_char M_out : ℕ) :
    mkHashParams w w₀ R c_tab d b_char M_out = (fun i : Fin 16 =>
      match i.val with
      | 0 => w | 1 => w₀ - R | 2 => (w₀ - 1) / 2 | 3 => 2 * ((w₀ - 1) / 2)
      | 4 => 2 ^ (w₀ - 1) - 1 | 5 => 2 ^ ((w₀ - 1) / 2) - 1
      | 6 => 2 ^ ((w₀ - 1) - (w₀ - 1) / 2) - 1 | 7 => 2 ^ ((w₀ - 1) - 2 * ((w₀ - 1) / 2)) - 1
      | 8 => b_char | 9 => 2 ^ b_char - 1 | 10 => 2 ^ b_char | 11 => M_out
      | 12 => offBot w c_tab d b_char | 13 => c_tab + 1 | 14 => c_tab | _ => d) := by
  funext i
  fin_cases i
  · exact hpW_mk ..
  · exact hpShiftR_mk ..
  · exact hpHalfM_mk ..
  · exact hpTwoHalfM_mk ..
  · exact hpMaskM_mk ..
  · exact hpMaskHalf_mk ..
  · exact hpMaskRem_mk ..
  · exact hpMaskTop_mk ..
  · exact hpBChar_mk ..
  · exact hpMaskB_mk ..
  · exact hpPowB_mk ..
  · exact hpMOut_mk ..
  · exact hpOffBot_mk ..
  · exact hpCPlusOne_mk ..
  · exact hpCTab_mk ..
  · exact hpD_mk ..

-- `Seed.equivTopBot` preserves all three fields and `DecidableEq` synthesizes from a plain import.
example (θ : Seed 4 1 8 25 4) :
    Seed.equivTopBot θ = ((θ.alpha, θ.top), θ.bot) ∧
    Seed.equivTopBot.symm ((θ.alpha, θ.top), θ.bot) = θ := ⟨rfl, rfl⟩

example : DecidableEq (Seed 4 1 8 25 4) := inferInstance

/-- Non-trivial (`≤ 1 / 4 < 1`) failure bound on `¬ GoodTop` and conditional `2`-wise
independence on `Fin 2 × W_set`. -/
theorem sample_goodTop_and_kWise :
    let W_set : Finset (Fin 16) := {0, 1}
    (PMF.uniformOfFintype (Seed 4 1 8 25 4)).toOuterMeasure
      {θ | ¬ GoodTop 16 4 4 1 8 25 2 W_set θ.alpha θ.top} ≤ (1 : ℝ≥0∞) / 4 ∧
    ∀ θ : Seed 4 1 8 25 4, GoodTop 16 4 4 1 8 25 2 W_set θ.alpha θ.top →
      IsKWiseIndependentHash 2
        (fun T₂ : DoubleTabBotSeed 8 25 4 => fun su : Fin 2 × W_set =>
          evalSalted 16 4 4 1 8 25 4 2 ⟨θ.alpha, θ.top, T₂⟩ (su.1, su.2.val)) := by
  intro W_set
  refine ⟨?_, fun θ hgood => isKWiseIndependentHash_evalSalted_of_goodTop
    (by norm_num : 2 ≤ 2 ^ 25) (by decide : min 4 4 ≤ 1 * 25) hgood⟩
  have hcode : 2 * doubleTabCodeBound (1 + 1) 8 2 2 ≤ 2 ^ ((2 - 1) * 25) := by
    dsimp only [doubleTabCodeBound]; norm_num
  have hle := toOuterMeasure_not_goodTop_le (R := 4) (M_out := 4)
    (by decide : 0 < 4) (by decide : 16 ≤ 2 ^ 4) (by decide : 1 ≤ 2)
    (by decide : 8 = 2 * 2 * (1 + 1)) hcode W_set
  have hW : #W_set = 2 := by decide
  have hcb : doubleTabCodeBound (1 + 1) 8 2 2 = 2 ^ 23 := by
    dsimp only [doubleTabCodeBound]; norm_num
  refine hle.trans ?_; rw [hW, hcb]
  have ht1 : (((2 * (2 - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 4) = (1 : ℝ≥0∞) / 8 := by
    rw [show (((2 * (2 - 1) : ℕ) : ℝ≥0∞)) = 2 * 1 by norm_num,
      show (2 : ℝ≥0∞) ^ 4 = 2 * 8 by norm_num]
    exact ENNReal.mul_div_mul_left 1 8 (by norm_num) (by norm_num)
  have ht2 : (2 * ((2 ^ 23 : ℕ) : ℝ≥0∞) ^ 2) / ((2 : ℝ≥0∞) ^ ((2 - 1) * 25)) ^ 2 =
      (1 : ℝ≥0∞) / 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hnum : (2 * ((2 : ℝ≥0∞) ^ 23) ^ 2) = (2 : ℝ≥0∞) ^ 47 * 1 := by ring
    have hden : ((2 : ℝ≥0∞) ^ ((2 - 1) * 25)) ^ 2 = (2 : ℝ≥0∞) ^ 47 * 8 := by
      change ((2 : ℝ≥0∞) ^ 25) ^ 2 = _; rw [← pow_mul]
      change (2 : ℝ≥0∞) ^ (47 + 3) = _; rw [pow_add, show (2 : ℝ≥0∞) ^ 3 = 8 by norm_num]
    rw [hnum, hden]
    exact ENNReal.mul_div_mul_left 1 8 (by positivity) (ENNReal.pow_ne_top (by norm_num))
  rw [ht1, ht2, ← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 * 1 by ring,
    show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_div_mul_left 1 4 (by norm_num) (by norm_num)]

/-- Compact concrete non-vacuous end-to-end instantiation (`w = 16, w₀ = 2, R = 2, c_tab = 1,
d = 2, b_char = 2, M_out = 2, base = 4`) of `realizesBounded_evalGen` and `evalProg_spec` on
`mem` and its extracted seed `θ := extractSeed 4 16 2 1 2 2 2 mem`, witnessing `ExecBounded 16`
with non-zero output `1` and `y ≠ x` (ruling out vacuous `SeedRep` assumptions and `[.halt]`
stubs), as well as `EvalGenPre` at `frontier = 0` and `SeedRep.congr_on`. -/
theorem realizesBounded_evalGen_concrete_nonzero :
    let hp := mkHashParams 16 2 2 1 2 2 2
    let mem : ℕ → ℕ := fun a => if a = 4 then 1 else if a = 4 + offBot 16 1 2 2 then 1 else 0
    let mem' := Function.update mem 0 99
    let θ := extractSeed 4 16 2 1 2 2 2 mem
    let W := RealizesBounded.Witness.ofRealizesBounded realizesBounded_evalGen
    let k_in := WordEncoding.width (HashParams × ((ℕ × ℕ) × ℕ))
    let r := (1 + k_in) + (1 + W.scratchSize + 1)
    let frontier : Fin r := ⟨0, by omega⟩
    let src : Fin k_in → Fin r := fun i => ⟨1 + i.val, by omega⟩
    let tmp : Fin (1 + W.scratchSize + 1) → Fin r := fun j => ⟨(1 + k_in) + j.val, by omega⟩
    let code : Code .exact r := W.code frontier src tmp
    let d_arg : HashParams × ((ℕ × ℕ) × ℕ) := (hp, ((4, 0), 0))
    let enc := WordEncoding.encode d_arg
    let x : Data r :=
      { regs := fun i =>
          if i.val = 0 then 4 + space 16 1 2 2 2
          else if h : i.val - 1 < k_in then enc ⟨i.val - 1, h⟩
          else 0
        mem := mem' }
    HashEnv 16 hp 4 ∧
    EvalGenPre 16 d_arg { mem := fun _ => 1, frontier := 0 } ∧
    SeedRep 4 16 2 1 2 2 2 θ mem' ∧
    ¬code.ReadsWidth ∧
    x.regs (tmp ⟨0, by omega⟩) = 0 ∧
    (evalSalted 4 2 2 1 2 2 2 2 θ (0, 0)).val = 1 ∧
    ∃ y, ExecBounded 16 (y.regs frontier) code x y (W.factor * 14) ∧
      memoryState frontier y = memoryState frontier x ∧
      y.regs (tmp ⟨0, by omega⟩) = 1 ∧
      y ≠ x := by
  intro hp mem mem' θ W k_in r frontier src tmp code d_arg enc x
  have henv : HashEnv 16 hp 4 :=
    ⟨2, 2, 1, 2, 2, 2, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, rfl⟩
  have hrep : SeedRep 4 16 2 1 2 2 2 θ mem := seedRep_extractSeed (by decide)
  have hrep' : SeedRep 4 16 2 1 2 2 2 θ mem' :=
    hrep.congr_on (by decide) fun a ha _ => Function.update_of_ne (by omega) 99 mem
  have hspec := W.code_spec frontier src tmp
    (fun a b hab => Fin.ext (by
      have := congrArg Fin.val hab
      dsimp only [tmp] at this
      omega))
    (fun i j hab => by
      have := congrArg Fin.val hab
      dsimp only [src, tmp] at this
      omega)
    (fun j hab => by
      have := congrArg Fin.val hab
      dsimp only [tmp, frontier] at this
      omega)
    (fun i hab => by
      have := congrArg Fin.val hab
      dsimp only [src, frontier] at this
      omega)
  have hsrc_eq : x.regs ∘ src = enc := by
    funext i
    dsimp only [Function.comp_apply, x, src]
    rw [ite_eq_right (by omega), dite_eq_left (by omega)]
    exact congrArg enc (Fin.ext (by
      dsimp only
      omega))
  have fits_encode_nat : ∀ {n : ℕ}, Fits 16 n →
      ∀ i : Fin (WordEncoding.width ℕ), Fits 16 (WordEncoding.encode n i) := fun hn _ => hn
  have fits_encode_prod : ∀ {α β : Type} [WordEncoding α] [WordEncoding β] {a : α} {b : β},
      (∀ i, Fits 16 (WordEncoding.encode a i)) →
      (∀ j, Fits 16 (WordEncoding.encode b j)) →
      ∀ k, Fits 16 (WordEncoding.encode (a, b) k) := by
    intro α β _ _ a b ha hb
    refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · change Fits 16 (Fin.append (WordEncoding.encode a) (WordEncoding.encode b) (Fin.castAdd _ i))
      rw [Fin.append_left]
      exact ha i
    · change Fits 16 (Fin.append (WordEncoding.encode a) (WordEncoding.encode b) (Fin.natAdd _ j))
      rw [Fin.append_right]
      exact hb j
  have henc_fits : ∀ j : Fin k_in, Fits 16 (enc j) :=
    fits_encode_prod (fits_mkHashParams henv)
      (fits_encode_prod
        (fits_encode_prod (fits_encode_nat (by decide : Fits 16 4))
          (fits_encode_nat (by decide : Fits 16 0)))
        (fits_encode_nat (by decide : Fits 16 0)))
  have hx_bdd : Data.Bounded 16 x := by
    constructor
    · intro i
      dsimp only [x]
      split_ifs with h0 h1
      · decide
      · exact henc_fits ⟨i.val - 1, h1⟩
      · decide
    · intro a
      dsimp only [x, mem']
      by_cases ha0 : a = 0
      · subst ha0
        rw [Function.update_self]
        decide
      · rw [Function.update_of_ne ha0]
        dsimp only [mem]
        split_ifs <;> decide
  have hpre : EvalGenPre 16 d_arg (memoryState frontier x) :=
    ⟨henv, by
      change mem' 4 ≤ hpMaskM hp
      rw [hrep'.1]
      exact Nat.le_of_lt_succ (by
        have := θ.alpha.isLt
        dsimp only [hp, hpMaskM_mk]
        omega),
      by decide, by decide⟩
  have hfr_le : 4 + space 16 1 2 2 2 ≤ (memoryState frontier x).frontier := by
    change 4 + space 16 1 2 2 2 ≤ x.regs frontier
    dsimp only [x, frontier]
    simp
  have hv := validHistory_evalGenProg (w := 16) (w₀ := 2) (R := 2) (c_tab := 1) (d := 2)
    (b_char := 2) (M_out := 2) (base := 4) (s_val := 0) (u_val := 0)
    (s := memoryState frontier x) rfl (by decide) (by decide) hfr_le
  obtain ⟨y, hex, hst, hout, -⟩ := hspec.2 16 d_arg x hx_bdd hsrc_eq hpre hv
  have hcost : memoryCost (evalGenProg d_arg) (memoryState frontier x) = 13 :=
    memoryCost_evalGenProg d_arg (memoryState frontier x)
  have heval := evalProg_spec (U := 4) (R := 2) (s_max := 2) (s := memoryState frontier x)
    (by decide : 0 < 2) (by decide : 2 ≤ 2 ^ 2) hrep' 0 0
  have hval : (evalSalted 4 2 2 1 2 2 2 2 θ (0, 0)).val = 1 := by
    rw [← (evalProg_spec (U := 4) (R := 2) (s_max := 2) (s := ⟨mem, 0⟩)
      (by decide : 0 < 2) (by decide : 2 ≤ 2 ^ 2) hrep 0 0).1]
    decide
  have htmp0 : x.regs (tmp ⟨0, by omega⟩) = 0 := by
    dsimp only [x, tmp]
    rw [ite_eq_right (by omega), dite_eq_right (by omega)]
  have hout0 := hout ⟨0, by decide⟩
  rw [clientResult_width] at hout0
  have hy1 : y.regs (tmp ⟨0, by omega⟩) = 1 := by
    change y.regs (tmp ⟨0, _⟩) =
      (Memory.spec 0).clientResult (memoryState frontier x)
        (evalProg 16 2 2 1 2 2 2 ((4, 0), 0)) at hout0
    exact (hout0.trans heval.1).trans hval
  refine ⟨henv, ⟨henv, by decide, by decide, by decide⟩, hrep', hspec.1, htmp0, hval, y, ?_,
    ?_, hy1, fun hyx => ?_⟩
  · rwa [hcost] at hex
  · rw [hst, clientState_width]
    exact heval.2
  · have h01 : (1 : ℕ) = 0 := by rw [← hy1, hyx, htmp0]
    omega

end CslibFrontierTests.BitPackedDoubleTabulation
