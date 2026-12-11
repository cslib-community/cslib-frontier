/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation

/-!
# EFX and Pareto efficiency for additive goods

An ownership assignment gives every good to exactly one agent. EFX compares the value of an
agent's own bundle with the value of another bundle after removal of any single good.
Pareto optimality means no other complete allocation improves one agent without harming another.
-/

public section

namespace Cslib.FairDivision

open Finset

/-- The utility that observer `i` assigns to recipient `j`'s bundle. -/
@[expose] def bundleValue {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (v : Agent → Good → ℕ) (a : Good → Agent) (i j : Agent) : ℕ :=
  ∑ g, if a g = j then v i g else 0

/-- Envy-freeness after removing any single good from the envied bundle, including a good
valued zero by the observer. This is the stronger all-goods convention; it coincides with
positive-good-only EFX when all item values are positive, as in `PositiveCounterexample.values`.
See [MahabadiRamakrishnanTarnawski2026], footnote 1. -/
@[expose] def EFX {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (v : Agent → Good → ℕ) (a : Good → Agent) : Prop :=
  ∀ i j g, i ≠ j → a g = j → bundleValue v a i j - v i g ≤ bundleValue v a i i

/-- Every agent weakly improves, and some agent strictly improves. -/
@[expose] def ParetoDominates {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (v : Agent → Good → ℕ) (b a : Good → Agent) : Prop :=
  (∀ i, bundleValue v a i i ≤ bundleValue v b i i) ∧
    ∃ i, bundleValue v a i i < bundleValue v b i i

/-- No complete allocation Pareto dominates the given complete allocation. -/
@[expose] def ParetoOptimal {Agent Good : Type*} [Fintype Good] [DecidableEq Agent]
    (v : Agent → Good → ℕ) (a : Good → Agent) : Prop :=
  ¬ ∃ b, ParetoDominates v b a

/-- EFX is decidable for a finite instance. -/
instance {Agent Good : Type*} [Fintype Agent] [Fintype Good]
    [DecidableEq Agent] (v : Agent → Good → ℕ) (a : Good → Agent) :
    Decidable (EFX v a) := by
  unfold EFX
  infer_instance

/-- Pareto improvement between two allocations is decidable for a finite instance. -/
instance {Agent Good : Type*} [Fintype Agent] [Fintype Good]
    [DecidableEq Agent] (v : Agent → Good → ℕ) (a b : Good → Agent) :
    Decidable (ParetoDominates v b a) := by
  unfold ParetoDominates
  infer_instance

end Cslib.FairDivision
