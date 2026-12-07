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

Boundary checks and behavioral `ZMod 2` / `ZMod 7` exponent-two attack tests (`0 < entryCount`
rejection on empty/replay witnesses, batch-size-bounded duplicate attack, and deterministic
middle-cancellation attack under uniform oracle distributions) with zero exported test definitions.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteAggregateMac

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Primitives.AggregateMAC
open Cslib.Probability
open scoped NNReal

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

private theorem aggMacDupRO_zmod2_breaks :
    let queries : ∀ _ : ℕ, Finset (Entry (Fin 2) (Fin 2)) := fun _ => {⟨0, 0⟩}
    ¬ Game.SuccWithin (aggMacROUnconstrainedGame (fun _ => Fin 2) (fun _ => Fin 2)
        (fun _ => ZMod 2) queries)
      (fun n (_ : Unit) A => ∀ v, (A.forge n v).size ≤ 2)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_aggMacROUnconstrained_succWithin_of_admits (fun _ => Fin 2) (fun _ => Fin 2)
    (fun _ => ZMod 2) (fun _ => {⟨0, 0⟩}) (fun _ => ⟨1, 1⟩)
    (fun n (_ : Unit) A => ∀ v, (A.forge n v).size ≤ 2)
    (n := 0) (r := ()) (fun x => by decide +revert) (by decide)
    (fun _ => by simp [aggMacDupROAttacker]) (by norm_num)

private theorem aggMacCancelMiddle_zmod2_breaks :
    let instDist : ∀ _ : ℕ, PMF (CancelMiddleInstance (Fin 2) (Fin 2) (ZMod 2) 1 1 1) :=
      fun _ => (Cslib.Probability.PMF.uniformOfFintype (Entry (Fin 2) (Fin 2) → ZMod 2)).map
        fun eval => ⟨eval, fun _ => ⟨0, 0⟩, fun _ => ⟨1, 1⟩, fun _ => ⟨0, 1⟩⟩
    ¬ Game.SuccWithin (aggMacCancelMiddleGame (fun _ => Fin 2) (fun _ => Fin 2)
        (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) instDist)
      (fun n (_ : Unit) A => ∀ lhs shared rhs τ₁ τ₂,
        ∃ y, ProbComp.eval (A n lhs shared rhs τ₁ τ₂) = PMF.pure y)
      (fun _ _ => (1 / 2 : ℝ≥0)) :=
  not_aggMacCancelMiddle_succWithin_of_admits (fun _ => Fin 2) (fun _ => Fin 2)
    (fun _ => ZMod 2) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => (Cslib.Probability.PMF.uniformOfFintype (Entry (Fin 2) (Fin 2) → ZMod 2)).map
      fun eval => ⟨eval, fun _ => ⟨0, 0⟩, fun _ => ⟨1, 1⟩, fun _ => ⟨0, 1⟩⟩)
    (fun n (_ : Unit) A => ∀ lhs shared rhs τ₁ τ₂,
      ∃ y, ProbComp.eval (A n lhs shared rhs τ₁ τ₂) = PMF.pure y)
    (n := 0) (res := ()) (fun x => by decide +revert)
    (fun _ _ _ τ₁ τ₂ => ⟨τ₁ + τ₂, by simp [aggMacCancelMiddleAttacker, ProbComp.eval_pure]⟩)
    (by norm_num)

end CslibFrontierTests.Crypto.ConcreteAggregateMac
