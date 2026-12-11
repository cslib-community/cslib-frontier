/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Cslib.Crypto.PRG.RegularWidth4INW.PermutationAllWidth`

Concrete non-vacuity and quantitative `< 1` fooling checks for width-2 (`parityROBP`) and width-3
(`modThreeROBP`) ordered permutation ROBPs over concrete non-complete rotation maps with strictly
positive spectral expansion `0 < lam ≤ permLambdaMax W`, including an exact strictly positive
distinguishing error (`1 / 80002 > 0`) bounded strictly below `1` (`≤ 1 / 256`), plus a concrete
non-vacuity witness for `SpineReplacement` and
`abs_genBlockMat_sub_unifBlockMat_le_of_spineReplacement`.
-/

set_option linter.privateModule false

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG.INW
  Cslib.Crypto.PRG.RegularWidth4INW Cslib.RotationMap Finset
open scoped BigOperators

namespace CslibFrontierTests.Crypto.PRG.RegularWidth4INW.PermutationAllWidth

/-- `n`-bit parity permutation ROBP of width `2`. -/
def parityROBP (n : ℕ) : ReadOnceProgram n (Fin 2) Bool where
  start := 0
  step _ u b := if b then 1 - u else u
  accept u := decide (u = 1)

theorem parityROBP_isPermutation (n : ℕ) : (parityROBP n).IsPermutation := by
  intro _ b
  cases b
  · exact Function.bijective_iff_has_inverse.mpr ⟨id, fun _ => rfl, fun _ => rfl⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨(1 - ·), fun u => by simp [parityROBP], fun u => by simp [parityROBP]⟩

/-- `n`-bit mod-3 Hamming-weight permutation ROBP of width `3`. -/
def modThreeROBP (n : ℕ) : ReadOnceProgram n (Fin 3) Bool where
  start := 0
  step _ u b := if b then u + 1 else u
  accept u := decide (u = 0)

theorem modThreeROBP_isPermutation (n : ℕ) : (modThreeROBP n).IsPermutation := by
  intro _ b
  cases b
  · exact Function.bijective_iff_has_inverse.mpr ⟨id, fun _ => rfl, fun _ => rfl⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨(· - 1), fun u => by simp [modThreeROBP], fun u => by simp [modThreeROBP]⟩

/-- Concrete `(2k + 1)`-regular lazy flip rotation map on `Bool` indexed by
`Option (Fin k ⊕ Fin k)`: `some (Sum.inl _)` flips the bit, while `none` and `some (Sum.inr _)`
stay fixed, giving spectral expansion `≤ 1 / (2k + 1)`. -/
def lazyFlipRot (k : ℕ) : RotationMap Bool (Option (Fin k ⊕ Fin k)) where
  rot p := match p.2 with
    | some (Sum.inl i) => (!p.1, some (Sum.inl i))
    | d => (p.1, d)
  rot_involutive := by
    rintro ⟨b, _ | i | i⟩ <;> simp

theorem lazyFlipRot_spectralExpansion_le (k : ℕ) :
    (lazyFlipRot k).spectralExpansion ≤ 1 / (2 * (k : ℝ) + 1) := by
  refine RotationMap.spectralExpansion_le (by positivity) fun f hf => ?_
  have hsum0 : f false + f true = 0 := by
    rw [Fintype.expect_bool] at hf
    linarith
  have hflip (b : Bool) : f (!b) = -f b := by
    cases b <;> simp <;> linarith
  have hwalk (b : Bool) : (lazyFlipRot k).walk f b = (1 / (2 * (k : ℝ) + 1)) * f b := by
    rw [RotationMap.walk_apply, Fintype.expect_eq_sum_div_card, Fintype.sum_option,
      Fintype.sum_sum_type]
    simp only [RotationMap.neighbor, lazyFlipRot, hflip, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fintype.card_option, Fintype.card_sum, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hwalk, mul_pow, ← mul_expect, le_refl]

theorem lazyFlipRot_parity_error_eq (k : ℕ) :
    let T : Tower Bool 1 (Bool × Option (Fin k ⊕ Fin k)) := Tower.base.step (lazyFlipRot k)
    |(dens {v | (parityROBP 2).eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString 2 | (parityROBP 2).eval x = true}| =
      1 / (2 * (2 * (k : ℝ) + 1)) := by
  intro T
  have hgen : (dens {v : Bool × Option (Fin k ⊕ Fin k) |
      (parityROBP 2).eval (T.blocks v) = true} : ℝ) = (k : ℝ) / (2 * (k : ℝ) + 1) := by
    rw [← Fintype.expect_boole, Fintype.expect_prod_type]
    have hinner (b : Bool) :
        (𝔼 d : Option (Fin k ⊕ Fin k),
          if (parityROBP 2).eval (T.blocks (b, d)) = true then (1 : ℝ) else 0) =
        (k : ℝ) / (2 * (k : ℝ) + 1) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_option, Fintype.sum_sum_type]
      have hblocks (b₁ b₂ : Bool) :
          (Fin.append (Tower.base.blocks b₁) (Tower.base.blocks b₂) : BitString 2) =
            fun i => if i.val = 0 then b₁ else b₂ := by
        funext i
        fin_cases i
        · exact (Fin.append_left _ _ 0).trans (Tower.blocks_base b₁ 0)
        · exact (Fin.append_right _ _ 0).trans (Tower.blocks_base b₂ 0)
      have hval (d : Option (Fin k ⊕ Fin k)) :
          ((parityROBP 2).eval (T.blocks (b, d)) = true) ↔ ∃ i, d = some (Sum.inl i) := by
        cases b <;> cases d with
        | none =>
          simp [T, Tower.blocks_step, hblocks, lazyFlipRot, RotationMap.neighbor,
            parityROBP, ReadOnceProgram.eval, ReadOnceProgram.finalState, Fin.foldl_succ_last,
            Fin.foldl_zero]
        | some s =>
          cases s <;> simp [T, Tower.blocks_step, hblocks, lazyFlipRot,
            RotationMap.neighbor, parityROBP, ReadOnceProgram.eval, ReadOnceProgram.finalState,
            Fin.foldl_succ_last, Fin.foldl_zero]
      simp_rw [hval]
      simp only [reduceCtorEq, exists_false, ↓reduceIte, Option.some.injEq, Sum.inl.injEq,
        exists_eq', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, zero_add,
        Fintype.card_option, Fintype.card_sum, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hinner, Fintype.expect_const]
  have hunif : (dens {x : BitString 2 | (parityROBP 2).eval x = true} : ℝ) = 1 / 2 := by
    rw [← Fintype.expect_boole, Fintype.expect_eq_sum_div_card]
    have hcard2 : #(univ.filter fun x : BitString 2 => (parityROBP 2).eval x = true) = 2 := by
      decide
    have hsum : (∑ x : BitString 2, if (parityROBP 2).eval x = true then (1 : ℝ) else 0) = 2 := by
      simp [Finset.sum_boole, hcard2]
    rw [hsum, Fintype.card_pi]
    norm_num
  rw [hgen, hunif]
  have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hdiff : (k : ℝ) / (2 * (k : ℝ) + 1) - 1 / 2 = -(1 / (2 * (2 * (k : ℝ) + 1))) := by
    field_simp
    ring
  rw [hdiff, abs_neg, abs_of_pos (by positivity)]

/-- Concrete positive-`lam` (`0 < 1 / 40001 ≤ permLambdaMax 2`), strictly positive distinguishing
error (`= 1 / 80002 > 0`), and quantitative `< 1` (`≤ 1 / 256`) witness on width-2 `parityROBP 2`.
-/
example :
    let T : Tower Bool 1 (Bool × Option (Fin 20000 ⊕ Fin 20000)) :=
      Tower.base.step (lazyFlipRot 20000)
    let lam : ℝ := 1 / 40001
    0 < lam ∧ lam ≤ permLambdaMax 2 ∧
    |(dens {v | (parityROBP 2).eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString 2 | (parityROBP 2).eval x = true}| = 1 / 80002 ∧
    |(dens {v | (parityROBP 2).eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString 2 | (parityROBP 2).eval x = true}| ≤ 1 / 256 := by
  intro T lam
  have hlam_pos : 0 < lam := by positivity
  have hlam_le : lam ≤ permLambdaMax 2 := by
    have hinv := inv_le_permLambdaMax (W := 2) (by decide)
    norm_num at hinv
    dsimp only [lam]
    linarith [hinv]
  have hspec : T.AllSpectralLe lam :=
    (Tower.allSpectralLe_step_iff _ _).mpr
      ⟨Tower.allSpectralLe_base _, by
        have h := lazyFlipRot_spectralExpansion_le 20000
        norm_num at h
        exact h⟩
  have hfool := inw_fools_permutation_robp_bool (by decide) hlam_pos.le hlam_le T hspec
    (parityROBP 2) (parityROBP_isPermutation 2)
  have hcard : #(univ.filter fun v : Fin 2 => (parityROBP 2).accept v = true) = 1 := by decide
  have hprod := permConst_mul_permLambdaMax (W := 2) (by decide)
  norm_num at hprod
  have hle_prod : permConst 2 * lam ≤ 1 / 256 := by
    calc permConst 2 * lam ≤ permConst 2 * permLambdaMax 2 :=
          mul_le_mul_of_nonneg_left hlam_le (permConst_pos (by decide)).le
      _ = 1 / 256 := hprod
  dsimp only at hfool
  rw [hcard] at hfool
  norm_num at hfool
  have herr := lazyFlipRot_parity_error_eq 20000
  norm_num at herr
  exact ⟨hlam_pos, hlam_le, herr, hfool.trans hle_prod⟩

/-- Concrete positive-`lam` (`0 < 1 / 800000001 ≤ permLambdaMax 3`) and quantitative `< 1`
(`≤ 1 / 1296`) bound for width-3 `modThreeROBP 2`. -/
example :
    let T : Tower Bool 1 (Bool × Option (Fin 400000000 ⊕ Fin 400000000)) :=
      Tower.base.step (lazyFlipRot 400000000)
    let lam : ℝ := 1 / 800000001
    0 < lam ∧ lam ≤ permLambdaMax 3 ∧
    |(dens {v | (modThreeROBP 2).eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString 2 | (modThreeROBP 2).eval x = true}| ≤ 1 / 1296 := by
  intro T lam
  have hlam_pos : 0 < lam := by positivity
  have hlam_le : lam ≤ permLambdaMax 3 := by
    have hinv := inv_le_permLambdaMax (W := 3) (by decide)
    norm_num at hinv
    dsimp only [lam]
    linarith [hinv]
  have hspec : T.AllSpectralLe lam :=
    (Tower.allSpectralLe_step_iff _ _).mpr
      ⟨Tower.allSpectralLe_base _, by
        have h := lazyFlipRot_spectralExpansion_le 400000000
        norm_num at h
        exact h⟩
  have hfool := inw_fools_permutation_robp_bool (by decide) hlam_pos.le hlam_le T hspec
    (modThreeROBP 2) (modThreeROBP_isPermutation 2)
  have hcard : #(univ.filter fun v : Fin 3 => (modThreeROBP 2).accept v = true) = 1 := by decide
  have hprod := permConst_mul_permLambdaMax (W := 3) (by decide)
  norm_num at hprod
  have hle_prod : 2 * (permConst 3 * lam) ≤ 1 / 1296 := by
    have h1 : permConst 3 * lam ≤ 1 / 2592 :=
      (mul_le_mul_of_nonneg_left hlam_le (permConst_pos (by decide)).le).trans_eq hprod
    linarith [h1]
  dsimp only at hfool
  rw [hcard] at hfool
  norm_num [mul_assoc] at hfool
  exact ⟨hlam_pos, hlam_le, hfool.trans hle_prod⟩

/-- Concrete non-vacuity witness for `SpineReplacement` and
`abs_genBlockMat_sub_unifBlockMat_le_of_spineReplacement` at width `2`, level `q = 1` (where
`0 < 1 < 2 ≤ 2 ^ 1`), strictly positive `lam = 1 / 40001 ≤ permLambdaMax 2`, and the non-complete
rotation map `lazyFlipRot 20000` on `parityROBP 2`, yielding transition-matrix error `≤ 1 / 256`.
-/
example :
    let T : Tower Bool 1 (Bool × Option (Fin 20000 ⊕ Fin 20000)) :=
      Tower.base.step (lazyFlipRot 20000)
    let lam : ℝ := 1 / 40001
    let C := permConst 2
    0 < lam ∧ 0 < C ∧
      SpineReplacement 2 ReadOnceProgram.IsPermutation 1 lam C ∧
      |genBlockMat id T (parityROBP 2) 0 0 0 - unifBlockMat (parityROBP 2) 0 2 0 0| ≤
        ((2 : ℝ) - 1) * C * lam ∧
      ((2 : ℝ) - 1) * C * lam ≤ 1 / 256 := by
  intro T lam C
  have hlam_pos : 0 < lam := by positivity
  have hC_pos : 0 < C := permConst_pos (by decide)
  have hlam_le : lam ≤ permLambdaMax 2 := by
    have hinv := inv_le_permLambdaMax (W := 2) (by decide)
    norm_num at hinv
    dsimp only [lam]
    linarith [hinv]
  have hSR : SpineReplacement 2 ReadOnceProgram.IsPermutation 1 lam C :=
    spineReplacement_perm (by decide) hlam_pos.le hlam_le 1
  have hT : T.AllSpectralLe lam :=
    (Tower.allSpectralLe_step_iff _ _).mpr
      ⟨Tower.allSpectralLe_base _, by
        have h := lazyFlipRot_spectralExpansion_le 20000
        norm_num at h
        exact h⟩
  have hbound := abs_genBlockMat_sub_unifBlockMat_le_of_spineReplacement
    (ClassPred := ReadOnceProgram.IsPermutation)
    (fun h => h.isRegular) (fun a h => padProgram_isPermutation h a)
    (fun st len s0 acc h => sliceProgram_isPermutation h st len s0 acc)
    hlam_pos.le hC_pos.le hSR isBalancedBit_id T hT (parityROBP 2) (parityROBP_isPermutation 2)
    0 0 0
  have hprod := permConst_mul_permLambdaMax (W := 2) (by decide)
  norm_num at hprod
  have hle_prod : ((2 : ℝ) - 1) * C * lam ≤ 1 / 256 := by
    calc ((2 : ℝ) - 1) * C * lam = C * lam := by ring
      _ ≤ C * permLambdaMax 2 := mul_le_mul_of_nonneg_left hlam_le hC_pos.le
      _ = 1 / 256 := hprod
  exact ⟨hlam_pos, hC_pos, hSR, hbound, hle_prod⟩

end CslibFrontierTests.Crypto.PRG.RegularWidth4INW.PermutationAllWidth
