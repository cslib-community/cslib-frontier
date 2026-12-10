/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth
import CslibFrontier.Foundations.Combinatorics.Expander.LowerBound

/-!
# Tests for all-width permutation ROBP INW fooling

Exercises `permK`, `permConst`, `permLambdaMax`, `PermBlock`,
`PermBlock.sum_sqrt_normSq_drop_le_sub_const`, and `inw_fools_permutation_robp_bool` on concrete
width-2 and width-3 permutation ROBP instances.
-/

public section

namespace CslibFrontierTests.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG.INW
  Cslib.Crypto.PRG.RegularWidth4INW Finset

theorem constants_pos :
    0 < permK 2 1 ∧ 0 < permConst 2 ∧ 0 < permLambdaMax 2 ∧ 0 < permLambdaMax 3 :=
  ⟨permK_pos (by decide) (by decide), permConst_pos (by decide),
    permLambdaMax_pos (by decide), permLambdaMax_pos (by decide)⟩

/-- One-layer bit-flip permutation block of width `2` driven by the uniform `1`-bit seed. -/
@[expose] def flipBlock : PermBlock 2 where
  len := 1
  layer _ b := if b then Equiv.swap 0 1 else 1
  Seed := BitString 1
  sample := id

theorem flipBlock_unifMat_eq_genMat (u v : Fin 2) :
    flipBlock.genMat u v = flipBlock.unifMat u v := rfl

example (v₀ : Fin 2 → ℝ) (c : ℝ) :
    let B : Fin 1 → PermBlock 2 := fun _ => flipBlock
    ∑ j : Fin 1,
        Real.sqrt ((∑ u : Fin 2, PermBlock.evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
          (∑ u : Fin 2, PermBlock.evolVec B v₀ (j.val + 1) j.isLt u ^ 2)) ≤
      permK 2 1 * Real.sqrt (∑ u : Fin 2, (v₀ u - c) ^ 2) :=
  PermBlock.sum_sqrt_normSq_drop_le_sub_const (by decide) _
    (fun _ u v => by simp [flipBlock_unifMat_eq_genMat]) v₀ c

/-- `n`-bit parity permutation ROBP of width `2`. -/
@[expose] def parityROBP (n : ℕ) : ReadOnceProgram n (Fin 2) Bool where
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
@[expose] def modThreeROBP (n : ℕ) : ReadOnceProgram n (Fin 3) Bool where
  start := 0
  step _ u b := if b then u + 1 else u
  accept u := decide (u = 0)

theorem modThreeROBP_isPermutation (n : ℕ) : (modThreeROBP n).IsPermutation := by
  intro _ b
  cases b
  · exact Function.bijective_iff_has_inverse.mpr ⟨id, fun _ => rfl, fun _ => rfl⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨(· - 1), fun u => by simp [modThreeROBP], fun u => by simp [modThreeROBP]⟩

example :
    let T : Tower Bool 1 (Bool × Bool) := Tower.base.step (RotationMap.complete Bool)
    let A := univ.filter fun v : Fin 2 => (parityROBP 2).accept v = true
    |(dens {v : Bool × Bool | (parityROBP 2).eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString 2 | (parityROBP 2).eval x = true}| ≤
      (#A : ℝ) * ((2 : ℝ) - #A) * permConst 2 * permLambdaMax 2 := by
  have hlam : 0 ≤ permLambdaMax 2 := (permLambdaMax_pos (by decide)).le
  have hspec : (Tower.base.step (RotationMap.complete Bool) :
      Tower Bool 1 (Bool × Bool)).AllSpectralLe (permLambdaMax 2) :=
    (Tower.allSpectralLe_step_iff _ _).mpr
      ⟨Tower.allSpectralLe_base _, by rw [RotationMap.spectralExpansion_complete]; exact hlam⟩
  exact inw_fools_permutation_robp_bool (by decide) hlam le_rfl
    (Tower.base.step (RotationMap.complete Bool)) hspec (parityROBP 2) (parityROBP_isPermutation 2)

example :
    let T : Tower Bool 1 (Bool × Bool) := Tower.base.step (RotationMap.complete Bool)
    let A := univ.filter fun v : Fin 3 => (modThreeROBP 2).accept v = true
    |(dens {v : Bool × Bool | (modThreeROBP 2).eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString 2 | (modThreeROBP 2).eval x = true}| ≤
      (#A : ℝ) * ((3 : ℝ) - #A) * permConst 3 * permLambdaMax 3 := by
  have hlam : 0 ≤ permLambdaMax 3 := (permLambdaMax_pos (by decide)).le
  have hspec : (Tower.base.step (RotationMap.complete Bool) :
      Tower Bool 1 (Bool × Bool)).AllSpectralLe (permLambdaMax 3) :=
    (Tower.allSpectralLe_step_iff _ _).mpr
      ⟨Tower.allSpectralLe_base _, by rw [RotationMap.spectralExpansion_complete]; exact hlam⟩
  exact inw_fools_permutation_robp_bool (by decide) hlam le_rfl
    (Tower.base.step (RotationMap.complete Bool)) hspec (modThreeROBP 2)
    (modThreeROBP_isPermutation 2)

end CslibFrontierTests.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth
