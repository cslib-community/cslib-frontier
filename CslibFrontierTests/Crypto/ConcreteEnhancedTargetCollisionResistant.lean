/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.EnhancedTargetCollisionResistantConcrete

/-!
# Tests for `EnhancedTargetCollisionResistantConcrete`

Standalone private regression suite exercising every public definition and theorem in
`CslibFrontier/Crypto/Computational/EnhancedTargetCollisionResistantConcrete.lean` without public
imports or public test exports, and without instantiating `Game.SuccWithin` with asymptotic
`IsPPT` / `IsOraclePPT` or introducing refutable hypotheses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteEnhancedTargetCollisionResistant

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Monotonicity, `KeyedHashFamily` lifts, and asymptotic recovery -/

private example :
    Game.succProbability
        (ProbComp.eval
          (enhancedTargetCollisionGame fixedRowKeyedHashFamily.keyLen fixedRowKeyedHashFamily.eval
            (fun m x => x.length == m + 1) (keyFlipEnhancedAdversary [false]) 0)) ≤
      Game.succProbability
        (ProbComp.eval
          (enhancedTargetCollisionGame fixedRowKeyedHashFamily.keyLen fixedRowKeyedHashFamily.eval
            (fun _ _ => true) (keyFlipEnhancedAdversary [false]) 0)) :=
  succProbability_enhancedTargetCollisionGame_mono (keyFlipEnhancedAdversary [false]) 0
    fun _ _ => rfl

private example :
    Game.SuccWithin
        (fun E n => ProbComp.eval
          (enhancedTargetCollisionGame (fun _ => 0) (appendKeyHash (fun _ _ m => m))
            (fun m x => x.length == m + 1) E n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      EnhancedTargetCollisionResistantOn (fun _ => 0) (appendKeyHash (fun _ _ m => m))
        (fun m x => x.length == m + 1) := by
  have hzero :
      Game.SuccWithin
        (fun E n => ProbComp.eval
          (enhancedTargetCollisionGame (fun _ => 0) (appendKeyHash (fun _ _ m => m))
            (fun _ _ => true) E n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    succWithin_enhancedTargetCollisionGame_appendKeyHash_keyIndependent _ _ _ _ fun _ _ _ _ _ h =>
      h
  refine ⟨succWithin_enhancedTargetCollisionGame_mono (fun _ _ _ => rfl) hzero (fun _ _ => ())
      fun _ _ _ _ => trivial, ?_⟩
  have hETCR :
      EnhancedTargetCollisionResistant (fun _ => 0) (appendKeyHash (fun _ _ m => m)) :=
    EnhancedTargetCollisionResistantOn.of_succWithin (fun _ => True) hzero
      (fun _ _ => ⟨fun _ => (), trivial, Filter.Eventually.of_forall fun _ => trivial⟩)
      (fun _ _ => negligible_zero)
  exact EnhancedTargetCollisionResistantOn.mono hETCR
    (Filter.Eventually.of_forall fun _ _ _ => rfl)

private example (H : KeyedHashFamily)
    (hTCR : Game.SuccWithin
      (fun T n => ProbComp.eval (targetCollisionGame H.keyLen H.eval (fun _ _ => true) T n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0))) :
    Game.SuccWithin
      (fun E n => ProbComp.eval
        (enhancedTargetCollisionGame H.appendKeyHash.keyLen H.appendKeyHash.eval
          (fun _ _ => true) E n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  succWithin_enhancedTargetCollisionGame_keyedAppendKeyHash_of_reduction H hTCR (fun _ _ => ())
    fun _ _ _ _ => trivial

private example (H : KeyedHashFamily)
    (hETCR : Game.SuccWithin
      (fun E n => ProbComp.eval
        (enhancedTargetCollisionGame H.keyLen H.eval (fun _ _ => true) E n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0))) :
    Game.SuccWithin
      (fun A n => ProbComp.eval
        (targetCollisionGame H.keyLen H.eval (fun m x => x.length == m + 1) A n))
      (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) :=
  succWithin_targetCollisionGame_keyed_of_enhanced_of_reduction H
    (fun m x => x.length == m + 1) hETCR (fun _ _ => ()) fun _ _ _ _ => trivial

private example :
    Game.IndistinguishableWithin
      (fun E n => ProbComp.eval
        (enhancedTargetCollisionGame (fun _ => 0) (appendKeyHash (fun _ _ m => m))
          (fun _ _ => true) E n))
      (fun _ _ => PMF.pure false) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
  have hTCR :
      Game.IndistinguishableWithin
        (fun T n => ProbComp.eval
          (targetCollisionGame (fun _ => 0) (fun _ _ m => m) (fun _ _ => true) T n))
        (fun _ _ => PMF.pure false) (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
    (Game.indistinguishableWithin_pure_false_iff _ _ _).mpr <|
      succWithin_targetCollisionGame_keyIndependent _ _ _ _ fun _ _ _ _ _ h => h
  exact indistinguishableWithin_enhancedTargetCollisionGame_appendKeyHash_of_reduction hTCR
    (fun _ _ => ()) fun _ _ _ _ => trivial

private example (H : KeyedHashFamily) (hzero : ∀ E n, Game.succProbability
    (ProbComp.eval (enhancedTargetCollisionGame H.keyLen H.eval (fun _ _ => true) E n)) = 0) :
    H.EnhancedTargetCollisionResistant :=
  KeyedHashFamily.EnhancedTargetCollisionResistant.of_succWithin (Resource := Unit) H
    (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => 0) (fun _ => True)
    (fun n _ E _ => le_of_eq (hzero E n))
    (fun _ _ => ⟨fun _ => (), trivial, Filter.Eventually.of_forall fun _ => trivial⟩)
    (fun _ _ => negligible_zero)

/-! ### 2. Concrete key-ignoring separation and omitting-`++ k` sharpness -/

private example (A : TargetCollisionFinder) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (targetCollisionGame (fun m => m + 1) (fun _ _ m => m)
          (fun _ _ => true) A n)) = 0 ∧
      Game.SuccWithin
        (fun T m => ProbComp.eval (targetCollisionGame (fun j => j + 1) (fun _ _ msg => msg)
          (fun _ _ => true) T m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) :=
  ⟨succProbability_targetCollisionGame_eq_zero_of_inj A n fun _ _ _ _ _ _ heq => heq,
    succWithin_targetCollisionGame_eq_zero_of_inj (fun _ (_ : Unit) _ => True)
      fun _ _ _ _ _ _ _ heq => heq⟩

private example :
    Game.SuccWithin
        (fun T n => ProbComp.eval
          (targetCollisionGame (fun m => m + 1) (fun _ _ msg => msg) (fun _ _ => true) T n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun E n => ProbComp.eval
          (enhancedTargetCollisionGame (fun m => m + 1)
            (appendKeyHash (fun _ _ msg => msg)) (fun _ _ => true) E n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      (keyFlipEnhancedAdversary []).IsPPT ∧
      Game.succProbability
        (ProbComp.eval
          (enhancedTargetCollisionGame (fun m => m + 1) (fun _ _ msg => msg)
            (fun _ _ => true) (keyFlipEnhancedAdversary []) 2)) = 1 ∧
      ¬ Game.SuccWithin
          (fun E m => ProbComp.eval
            (enhancedTargetCollisionGame (fun j => j + 1) (fun _ _ msg => msg)
              (fun _ _ => true) E m))
          (fun _ (_ : Unit) E => E = keyFlipEnhancedAdversary []) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨succWithin_targetCollisionGame_keyIndependent _ _ _ _ (fun _ _ _ _ _ h => h),
    succWithin_enhancedTargetCollisionGame_appendKeyHash_keyIndependent _ _ _ _
      (fun _ _ _ _ _ h => h),
    isPPT_keyFlipEnhancedAdversary [],
    succProbability_enhancedTargetCollisionGame_keyIndependent_eq_one
      (by decide : 1 ≤ 2 + 1) rfl,
    not_succWithin_enhancedTargetCollisionGame_keyIndependent (r := ())
      (by decide : 1 ≤ 2 + 1) rfl rfl (by norm_num)⟩

private example :
    Game.SuccWithin
        (fun T n => ProbComp.eval
          (targetCollisionGame (fun m => m + 1)
            (appendTailKeyHash (fun _ _ msg => msg)) (fun _ _ => true) T n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.succProbability
        (ProbComp.eval
          (enhancedTargetCollisionGame (fun m => m + 1)
            (appendTailKeyHash (fun _ _ msg => msg)) (fun _ _ => true)
            (keyFlipEnhancedAdversary [true]) 2)) = 1 ∧
      ¬ Game.SuccWithin
          (fun E m => ProbComp.eval
            (enhancedTargetCollisionGame (fun j => j + 1)
              (appendTailKeyHash (fun _ _ msg => msg)) (fun _ _ => true) E m))
          (fun _ (_ : Unit) E => E = keyFlipEnhancedAdversary [true])
          (fun _ _ => (3 / 4 : ℝ≥0)) :=
  ⟨succWithin_targetCollisionGame_appendTailKeyHash_keyIndependent _ _ _ _ (fun _ _ _ _ _ h => h),
    succProbability_enhancedTargetCollisionGame_appendTailKeyHash_eq_one
      (by decide : 1 ≤ 2 + 1) rfl,
    not_succWithin_enhancedTargetCollisionGame_appendTailKeyHash (r := ())
      (by decide : 1 ≤ 2 + 1) rfl rfl (by norm_num)⟩

private example :
    (∀ k, k.length = 3 → appendTailKeyHash (fun _ _ m => m) 2 (flipHeadBit k) [true] =
        appendTailKeyHash (fun _ _ m => m) 2 k [true]) →
      Game.succProbability
        (ProbComp.eval
          (enhancedTargetCollisionGame (fun m => m + 1)
            (appendTailKeyHash (fun _ _ m => m)) (fun _ _ => true)
            (keyFlipEnhancedAdversary [true]) 2)) = 1 ∧
      ¬ Game.SuccWithin
          (fun E m => ProbComp.eval
            (enhancedTargetCollisionGame (fun j => j + 1)
              (appendTailKeyHash (fun _ _ m => m)) (fun _ _ => true) E m))
          (fun _ (_ : Unit) E => E = keyFlipEnhancedAdversary [true])
          (fun _ _ => (1 / 3 : ℝ≥0)) :=
  fun heq =>
    ⟨succProbability_enhancedTargetCollisionGame_keyFlip_eq_one_of_eq (by decide) rfl heq,
      not_succWithin_enhancedTargetCollisionGame_keyFlip_of_eq (r := ()) (by decide) rfl heq rfl
        (by norm_num)⟩

/-! ### 3. Bundled `KeyedHashFamily` separation (`fixedRowKeyedHashFamily`) -/

private example :
    Game.SuccWithin
        (fun T n => ProbComp.eval
          (targetCollisionGame fixedRowKeyedHashFamily.keyLen fixedRowKeyedHashFamily.eval
            (fun m x => x.length == m + 1) T n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (fun E n => ProbComp.eval
          (enhancedTargetCollisionGame fixedRowKeyedHashFamily.appendKeyHash.keyLen
            fixedRowKeyedHashFamily.appendKeyHash.eval (fun m x => x.length == m + 1) E n))
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
      (keyFlipEnhancedAdversary (List.replicate 3 false)).IsPPT ∧
      Game.succProbability
        (ProbComp.eval
          (enhancedTargetCollisionGame fixedRowKeyedHashFamily.keyLen fixedRowKeyedHashFamily.eval
            (fun m x => x.length == m + 1)
            (keyFlipEnhancedAdversary (List.replicate 3 false)) 2)) = 1 ∧
      ¬ Game.SuccWithin
          (fun E m => ProbComp.eval
            (enhancedTargetCollisionGame fixedRowKeyedHashFamily.keyLen fixedRowKeyedHashFamily.eval
              (fun j x => x.length == j + 1) E m))
          (fun _ (_ : Unit) E => E = keyFlipEnhancedAdversary (List.replicate 3 false))
          (fun _ _ => (1 / 2 : ℝ≥0)) :=
  ⟨succWithin_targetCollisionGame_fixedRowKeyedHashFamily _,
    succWithin_enhancedTargetCollisionGame_fixedRowKeyedHashFamily_appendKeyHash _,
    isPPT_keyFlipEnhancedAdversary _,
    succProbability_enhancedTargetCollisionGame_fixedRowKeyedHashFamily_eq_one 2,
    not_succWithin_enhancedTargetCollisionGame_fixedRowKeyedHashFamily (n := 2) (r := ()) rfl
      (by norm_num)⟩

end CslibFrontierTests.Crypto.ConcreteEnhancedTargetCollisionResistant
