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

Exercises `permBeta`, `permK`, `permConst`, `permLambdaMax`, `PermBlock`,
`PermBlock.sum_sqrt_normSq_drop_le_sub_const`, `spineReplacement_perm`, and
`inw_fools_permutation_robp_bool` on concrete width-2 instances.
-/

public section

namespace CslibFrontierTests.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG.INW
  Cslib.Crypto.PRG.RegularWidth4INW Finset

theorem constants_bounds :
    0 < permBeta 2 ∧ permBeta 2 < 1 ∧ 0 < permK 2 1 ∧ 0 < permConst 2 ∧ 0 < permLambdaMax 2 :=
  ⟨permBeta_pos (by decide), permBeta_lt_one (by decide),
    permK_pos (by decide) (by decide), permConst_pos (by decide), permLambdaMax_pos (by decide)⟩

/-- One-layer bit-flip permutation block of width `2` driven by the uniform `1`-bit seed. -/
@[expose] def flipBlock : PermBlock 2 where
  len := 1
  layer _ b := if b then Equiv.swap 0 1 else 1
  Seed := BitString 1
  sample := id

theorem flipBlock_eval :
    flipBlock.basePerm = 1 ∧ flipBlock.evalPerm (fun _ => true) = Equiv.swap 0 1 := by
  constructor <;> rfl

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

/-- One-bit parity permutation ROBP of width `2`. -/
@[expose] def oneBitParity : ReadOnceProgram 1 (Fin 2) Bool where
  start := 0
  step _ u b := if b then 1 - u else u
  accept u := decide (u = 1)

theorem oneBitParity_isPermutation : oneBitParity.IsPermutation := by
  intro t b
  fin_cases t
  cases b
  · exact Function.bijective_iff_has_inverse.mpr ⟨id, fun _ => rfl, fun _ => rfl⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨(1 - ·), by intro u; fin_cases u <;> rfl, by intro u; fin_cases u <;> rfl⟩

example :
    SpineReplacement 2 ReadOnceProgram.IsPermutation 0 0 (permConst 2) :=
  spineReplacement_perm (by decide) le_rfl (permLambdaMax_pos (by decide)).le 0

example :
    let T : Tower Bool 0 Bool := Tower.base
    let A := univ.filter fun v : Fin 2 => oneBitParity.accept v = true
    |(dens {v : Bool | oneBitParity.eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString 1 | oneBitParity.eval x = true}| ≤
      (#A : ℝ) * ((2 : ℝ) - #A) * permConst 2 * 0 :=
  inw_fools_permutation_robp_bool (by decide) le_rfl (permLambdaMax_pos (by decide)).le
    Tower.base (Tower.allSpectralLe_base 0) oneBitParity oneBitParity_isPermutation

/-- Two-bit parity permutation ROBP of width `2` and length `2 = 2 ^ 1`. -/
@[expose] def twoBitParity : ReadOnceProgram 2 (Fin 2) Bool where
  start := 0
  step _ u b := if b then 1 - u else u
  accept u := decide (u = 1)

theorem twoBitParity_isPermutation : twoBitParity.IsPermutation := by
  intro t b
  fin_cases t <;> cases b
  · exact Function.bijective_iff_has_inverse.mpr ⟨id, fun _ => rfl, fun _ => rfl⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨(1 - ·), by intro u; fin_cases u <;> rfl, by intro u; fin_cases u <;> rfl⟩
  · exact Function.bijective_iff_has_inverse.mpr ⟨id, fun _ => rfl, fun _ => rfl⟩
  · exact Function.bijective_iff_has_inverse.mpr
      ⟨(1 - ·), by intro u; fin_cases u <;> rfl, by intro u; fin_cases u <;> rfl⟩

example :
    SpineReplacement 2 ReadOnceProgram.IsPermutation 1 (permLambdaMax 2) (permConst 2) :=
  spineReplacement_perm (by decide) (permLambdaMax_pos (by decide)).le le_rfl 1

example :
    let T : Tower Bool 1 (Bool × Bool) := Tower.base.step (RotationMap.complete Bool)
    let A := univ.filter fun v : Fin 2 => twoBitParity.accept v = true
    |(dens {v : Bool × Bool | twoBitParity.eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString 2 | twoBitParity.eval x = true}| ≤
      (#A : ℝ) * ((2 : ℝ) - #A) * permConst 2 * permLambdaMax 2 := by
  have hlam : 0 ≤ permLambdaMax 2 := (permLambdaMax_pos (by decide)).le
  have hspec : (Tower.base.step (RotationMap.complete Bool) :
      Tower Bool 1 (Bool × Bool)).AllSpectralLe (permLambdaMax 2) :=
    (Tower.allSpectralLe_step_iff _ _).mpr
      ⟨Tower.allSpectralLe_base _, by rw [RotationMap.spectralExpansion_complete]; exact hlam⟩
  exact inw_fools_permutation_robp_bool (by decide) hlam le_rfl
    (Tower.base.step (RotationMap.complete Bool)) hspec twoBitParity twoBitParity_isPermutation

end CslibFrontierTests.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth
