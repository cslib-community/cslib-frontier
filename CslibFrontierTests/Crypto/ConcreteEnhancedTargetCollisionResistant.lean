/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.TargetCollisionResistant.Concrete

/-!
# Concrete boundary checks for Exercise 8.27(d) sharpness (`appendTailKeyHash`)

Minimal private finite-parameter checks exercising the Exercise 8.27(d) partial-key-append
sharpness lemmas consolidated in
`CslibFrontier/Crypto/Computational/TargetCollisionResistant/Concrete.lean` without public imports
or public test exports.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteEnhancedTargetCollisionResistant

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

private example :
    appendTailKeyHash (fun _ _ m => m) 2 [false, true] [true] = [true, true] :=
  rfl

private example :
    Game.SuccWithin
        (fun A n => ProbComp.eval
          (targetCollisionGame (fun m => m + 1)
            (appendTailKeyHash (fun _ _ msg => msg)) (fun _ _ => true) A n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      (keyFlipEnhancedAdversary [true]).IsPPT ∧
      ¬ Game.SuccWithin
          (fun E m => ProbComp.eval
            (enhancedTargetCollisionGame (fun j => j + 1)
              (appendTailKeyHash (fun _ _ msg => msg)) (fun _ _ => true) E m))
          (fun _ (_ : Unit) E => E = keyFlipEnhancedAdversary [true])
          (fun _ _ => (3 / 4 : ℝ≥0)) :=
  ⟨succWithin_targetCollisionGame_appendTailKeyHash _ _ _ _ (fun _ _ _ _ _ h => h),
    isPPT_keyFlipEnhancedAdversary [true],
    Game.SuccWithin.not_of_lt 2 () (keyFlipEnhancedAdversary [true]) rfl <| by
      rw [succProbability_enhancedTargetCollisionGame_appendTailKeyHash_eq_one (n := 2)
        (keyLen := fun j => j + 1) (f := fun _ msg => msg) (valid := fun _ _ => true)
        (by decide) rfl]
      norm_num⟩

private example :
    let H : ℕ → List Bool → List Bool → List Bool := fun _ k m => k.tail ++ m
    ¬ Game.SuccWithin
        (fun E m => ProbComp.eval
          (enhancedTargetCollisionGame (fun j => j + 1) H (fun _ x => x.length == 1) E m))
        (fun _ (_ : Unit) E => E = keyFlipEnhancedAdversary [false])
        (fun _ _ => (1 / 2 : ℝ≥0)) := by
  refine Game.SuccWithin.not_of_lt 2 () (keyFlipEnhancedAdversary [false]) rfl ?_
  rw [succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq (n := 2)
    (keyLen := fun j => j + 1) (H := fun _ k m => k.tail ++ m) (valid := fun _ x => x.length == 1)
    (by decide) rfl fun k hk => by
      cases k with
      | nil =>
        simp only [List.length_nil] at hk
        omega
      | cons _ _ => rfl]
  norm_num

end CslibFrontierTests.Crypto.ConcreteEnhancedTargetCollisionResistant
