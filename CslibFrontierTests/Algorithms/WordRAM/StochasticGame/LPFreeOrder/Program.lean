/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.PermSpec

/-!
# Regression tests for LP-free stochastic game Word-RAM subroutines and CSR encoding
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Program

open Cslib.Algorithms.WordRAM.StochasticGame

/-- A sample game instance for testing. -/
def sampleGame : SimpleStochasticGame where
  n := 1
  vtype := fun _ => .sink0
  adj := fun _ => [⟨0, by decide⟩]
  avgLeft := fun _ => ⟨0, by decide⟩
  avgRight := fun _ => ⟨0, by decide⟩
  adj_ne_nil := by intro u; decide
  avg_adj := by intro u hu; cases u; contradiction

/-- A sample SSG instance for testing. -/
def sampleInst : SSGInstance where
  game := sampleGame
  start := ⟨0, by decide⟩

example : sampleInst.encode.length = 10 := rfl

end CslibFrontierTests.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Program
