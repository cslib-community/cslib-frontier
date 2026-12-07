/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth

/-!
# Tests for all-width permutation ROBP INW fooling

Exercises `permBeta`, `permK`, `permConst`, `permLambdaMax`, `PermBlock`,
`PermBlock.sum_sqrt_normSq_drop_le_sub_const`, `spineReplacement_perm`, and
`inw_fools_permutation_robp_bool` on concrete width-2 instances.
-/

namespace CslibFrontierTests.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG.INW
  Cslib.Crypto.PRG.RegularWidth4INW Finset

example :
    0 < permBeta 2 ∧ permBeta 2 < 1 ∧ 0 < permK 2 1 ∧ 0 < permConst 2 ∧ 0 < permLambdaMax 2 :=
  ⟨permBeta_pos (by decide), permBeta_lt_one (by decide),
    permK_pos (by decide) (by decide), permConst_pos (by decide), permLambdaMax_pos (by decide)⟩

example (v₀ : Fin 2 → ℝ) (c : ℝ) :
    let flipBlock : PermBlock 2 :=
      { len := 1
        layer := fun _ b => if b then Equiv.swap 0 1 else 1
        Seed := BitString 1
        sample := id }
    let B : Fin 1 → PermBlock 2 := fun _ => flipBlock
    flipBlock.basePerm = 1 ∧
      flipBlock.evalPerm (fun _ => true) = Equiv.swap 0 1 ∧
      ∑ j : Fin 1,
          Real.sqrt ((∑ u : Fin 2, PermBlock.evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
            (∑ u : Fin 2, PermBlock.evolVec B v₀ (j.val + 1) j.isLt u ^ 2)) ≤
        permK 2 1 * Real.sqrt (∑ u : Fin 2, (v₀ u - c) ^ 2) := by
  intro flipBlock B
  refine ⟨rfl, rfl, PermBlock.sum_sqrt_normSq_drop_le_sub_const (by decide) B
    (fun _ u v => by simp [B, flipBlock, PermBlock.genMat, PermBlock.unifMat]) v₀ c⟩

example :
    SpineReplacement 2 ReadOnceProgram.IsPermutation 0 0 (permConst 2) :=
  spineReplacement_perm (by decide) le_rfl (permLambdaMax_pos (by decide)).le 0

example :
    let oneBitParity : ReadOnceProgram 1 (Fin 2) Bool :=
      { start := 0
        step := fun _ u b => if b then 1 - u else u
        accept := fun u => decide (u = 1) }
    let T : Tower Bool 0 Bool := Tower.base
    let A := univ.filter fun v : Fin 2 => oneBitParity.accept v = true
    |(dens {v : Bool | oneBitParity.eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString 1 | oneBitParity.eval x = true}| ≤
      (#A : ℝ) * ((2 : ℝ) - #A) * permConst 2 * 0 := by
  intro oneBitParity T A
  have hperm : oneBitParity.IsPermutation := by
    intro t b
    fin_cases t
    cases b
    · exact Function.bijective_iff_has_inverse.mpr ⟨id, fun _ => rfl, fun _ => rfl⟩
    · exact Function.bijective_iff_has_inverse.mpr
        ⟨(1 - ·), by intro u; fin_cases u <;> rfl, by intro u; fin_cases u <;> rfl⟩
  exact inw_fools_permutation_robp_bool (by decide) le_rfl (permLambdaMax_pos (by decide)).le
    T (Tower.allSpectralLe_base 0) oneBitParity hperm

end CslibFrontierTests.Crypto.Primitives.PRG.RegularWidth4INW.PermutationAllWidth
