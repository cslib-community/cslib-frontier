/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.AggregateMAC.Concrete

/-!
# Tests for concrete AggregateMAC games

Non-trivial finite instantiations (`ZMod 7` RO and unconstrained-RO batch-membership boundary,
non-adaptive base-MAC reduction check, and `ZMod 2` exponent-two cancellation attacks under
uniform oracle distributions) with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteAggregateMac

open Cslib.Crypto
open Cslib.Crypto.Primitives.AggregateMAC
open Cslib.Probability
open scoped NNReal

private theorem aggMacStaticRO7_bound :
    let queries : ∀ _ : ℕ, Finset (Entry (Fin 2) (Fin 2)) := fun _ => {⟨0, 0⟩}
    Game.SuccWithin (aggMacStaticROGame (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      queries) (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  dsimp only
  simpa only [ZMod.card, Nat.cast_ofNat] using
    aggMacStaticRO_succWithin (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      (fun _ => {⟨0, 0⟩}) (fun _ (_ : Unit) _ => True)

private theorem aggMacCondRO7_bound :
    let queries : ∀ _ : ℕ, Finset (Entry (Fin 2) (Fin 2)) := fun _ => {⟨0, 0⟩}
    Game.SuccWithin (aggMacCondROGame (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      queries (fun _ _ => 0)) (fun _ (_ : Unit) _ => True) (fun _ _ => (7 : ℝ≥0)⁻¹) := by
  dsimp only
  simpa only [ZMod.card, Nat.cast_ofNat] using
    aggMacCondRO_succWithin (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      (fun _ => {⟨0, 0⟩}) (fun _ _ => 0) (fun _ (_ : Unit) _ => True)

private theorem aggMacROUnconstrained_emptyBatch_zero :
    let queries : ∀ _ : ℕ, Finset (Entry (Fin 2) (Fin 2)) := fun _ => {⟨0, 0⟩}
    let emptyAttacker : StaticROAdversary (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
        queries :=
      { forge := fun _ _ => ⟨0, Fin.elim0, 0⟩
        pickFresh := fun _ _ => ⟨1, 1⟩ }
    Game.succProbability (aggMacROUnconstrainedGame (fun _ => Fin 2) (fun _ => Fin 2)
      (fun _ => ZMod 7) queries emptyAttacker 0) = 0 :=
  succProbability_aggMacROUnconstrainedGame_eq_zero _ _ _ _ _ 0 fun _ =>
    Or.inr (by simp [entryCount])

private theorem aggMacROUnconstrained_replayUnincluded_zero :
    let queries : ∀ _ : ℕ, Finset (Entry (Fin 2) (Fin 2)) := fun _ => {⟨0, 0⟩}
    let replayAttacker : StaticROAdversary (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
        queries :=
      { forge := fun _ v => ⟨1, fun _ => ⟨0, 0⟩, v ⟨⟨0, 0⟩, by decide⟩⟩
        pickFresh := fun _ _ => ⟨1, 1⟩ }
    Game.succProbability (aggMacROUnconstrainedGame (fun _ => Fin 2) (fun _ => Fin 2)
      (fun _ => ZMod 7) queries replayAttacker 0) = 0 :=
  succProbability_aggMacROUnconstrainedGame_eq_zero _ _ _ _ _ 0 fun _ =>
    Or.inr (by simp [entryCount])

private theorem aggMacFreshForge7_succ_le :
    let mac : ∀ _ : ℕ, ZMod 7 → Entry (Fin 2) (Fin 2) → ZMod 7 :=
      fun _ sk e => sk * ((e.key : ZMod 7) + 1) + (e.msg : ZMod 7)
    let forger : AggMacFreshForger (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7) :=
      { State := fun _ => Unit
        queries := fun _ => pure ([⟨0, 0⟩], ())
        finish := fun _ _ _ =>
          pure ⟨⟨2, fun i => if i = 0 then ⟨0, 0⟩ else ⟨1, 1⟩, 0⟩, ⟨1, by decide⟩⟩ }
    Game.succProbability (aggMacFreshForgeGame (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
      (fun _ => ZMod 7) (fun _ => Cslib.Probability.PMF.uniformOfFintype (ZMod 7)) mac
      forger 0) ≤
      Game.succProbability (baseMacForgeGame (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7)
        (fun _ => ZMod 7) (fun _ => Cslib.Probability.PMF.uniformOfFintype (ZMod 7)) mac
        (aggToBaseMacForger (fun _ => Fin 2) (fun _ => Fin 2) (fun _ => ZMod 7) forger) 0) :=
  succProbability_aggMacFreshForgeGame_le _ _ _ _ _ _ _ 0

private theorem aggMacDupRO_zmod2_breaks :
    let queries : ∀ _ : ℕ, Finset (Entry (Fin 2) (Fin 2)) := fun _ => {⟨0, 0⟩}
    ¬ Game.SuccWithin (aggMacROUnconstrainedGame (fun _ => Fin 2) (fun _ => Fin 2)
        (fun _ => ZMod 2) queries)
      (fun (_ : ℕ) (_ : Unit) A => A = aggMacDupROAttacker (fun _ => Fin 2) (fun _ => Fin 2)
        (fun _ => ZMod 2) queries (fun _ => ⟨1, 1⟩))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_aggMacROUnconstrained_succWithin_of_admits (fun _ => Fin 2) (fun _ => Fin 2)
    (fun _ => ZMod 2) (fun _ => {⟨0, 0⟩}) (fun _ => ⟨1, 1⟩)
    (fun (_ : ℕ) (_ : Unit) A => A = aggMacDupROAttacker (fun _ => Fin 2)
      (fun _ => Fin 2) (fun _ => ZMod 2) (fun _ => {⟨0, 0⟩}) (fun _ => ⟨1, 1⟩))
    (n := 0) (r := ()) (fun x => by decide +revert) (by decide) rfl (by norm_num)

private theorem aggMacCancelMiddle_zmod2_breaks :
    let instDist : ∀ _ : ℕ, PMF (CancelMiddleInstance (Fin 2) (Fin 2) (ZMod 2) 1 1 1) :=
      fun _ => (Cslib.Probability.PMF.uniformOfFintype (Entry (Fin 2) (Fin 2) → ZMod 2)).map
        fun eval => ⟨eval, fun _ => ⟨0, 0⟩, fun _ => ⟨1, 1⟩, fun _ => ⟨0, 1⟩⟩
    ¬ Game.SuccWithin (aggMacCancelMiddleGame (fun _ => Fin 2) (fun _ => Fin 2)
        (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) instDist)
      (fun (_ : ℕ) (_ : Unit) A => A = aggMacCancelMiddleAttacker (fun _ => Fin 2)
        (fun _ => Fin 2) (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1))
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_aggMacCancelMiddle_succWithin_of_admits (fun _ => Fin 2) (fun _ => Fin 2)
    (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => (Cslib.Probability.PMF.uniformOfFintype (Entry (Fin 2) (Fin 2) → ZMod 2)).map
      fun eval => ⟨eval, fun _ => ⟨0, 0⟩, fun _ => ⟨1, 1⟩, fun _ => ⟨0, 1⟩⟩)
    (fun (_ : ℕ) (_ : Unit) A => A = aggMacCancelMiddleAttacker (fun _ => Fin 2)
      (fun _ => Fin 2) (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1))
    (n := 0) (res := ()) (fun x => by decide +revert) rfl (by norm_num)

end CslibFrontierTests.Crypto.ConcreteAggregateMac
