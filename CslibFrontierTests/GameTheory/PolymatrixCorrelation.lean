/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

import CslibFrontier.GameTheory.Polymatrix.Correlation

/-! Clients and boundary cases for the correlation cut certificate. -/

-- This external-module client contains checks, not an exported API.
set_option linter.privateModule false

namespace Cslib.GameTheory.PolymatrixGame

open Finset Function

-- Taking all players and zero errors recovers exact equilibrium collapse.
example {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] (P : PolymatrixGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i))
    (hσ : P.toCostGame.IsCoarseCorrelatedEquilibrium σ)
    (hzero : ∀ i j, i ≠ j → ∀ a b, P.edgeCost i j a b = -P.edgeCost j i b a) :
    P.toCostGame.IsMixedNash (fun i => (σ.map (fun s => s i)).weights) := by
  constructor
  · intro i
    exact isMixedStrategy_weights _
  · intro i a
    have h := P.deviationGain_le_cut σ (fun _ => 0) (P.correlationTransfer σ)
      (fun j b => by simpa only [add_zero] using hσ j b) hzero
      (fun _ _ _ => le_rfl) univ (mem_univ i) a
    simpa only [sdiff_self, bot_eq_empty, sum_empty, sum_const_zero, zero_add, sub_nonpos] using h

-- Nonzero diagonal matrices must not enter a cut certificate.
private def diagonalOnly : PolymatrixGame Bool (fun _ => Bool) where
  edgeCost i j _ _ := if i = j then 37 else 0

example (i a b : Bool) : diagonalOnly.edgeCost i i a b = 37 := by
  simp [diagonalOnly]

private theorem diagonalOnly_cost (i : Bool) (s : Bool → Bool) :
    diagonalOnly.toCostGame.cost i s = 0 := by
  cases i <;> simp [diagonalOnly, toCostGame_cost, Fintype.univ_bool]

example (σ : Convexity.StdSimplex ℝ (Bool → Bool)) (a : Bool) :
    diagonalOnly.toCostGame.expectedCost (fun i => (σ.map (fun s => s i)).weights) false -
      diagonalOnly.toCostGame.deviationCost (fun i => (σ.map (fun s => s i)).weights)
        false a ≤ 0 := by
  have h := diagonalOnly.deviationGain_le_cut σ (fun _ => 0) (fun _ _ => 0)
    (by
      intro i b
      simp only [diagonalOnly_cost, mul_zero, Finsupp.sum, sum_const_zero, add_zero, le_refl])
    (by intro i j hij b d; simp [diagonalOnly, hij, ne_comm.mp hij])
    (by
      intro i j hij
      simp [correlationTransfer_def, diagonalOnly, hij])
    {false} (mem_singleton_self false) a
  simpa only [sum_const_zero, add_zero] using h

end Cslib.GameTheory.PolymatrixGame
