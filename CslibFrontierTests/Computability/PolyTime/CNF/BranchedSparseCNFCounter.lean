/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module

import CslibFrontier.Init
import CslibFrontier.Computability.PolyTime.CNF.BranchedSparseCNFCounter

/-! # Kernel-checked tests for `Cslib.Complexity.BranchedSparseCNFCounter` -/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.PolyTime.CNF.BranchedSparseCNFCounter

open Cslib.Complexity Cslib.Complexity.BranchedSparseCNFCounter Cslib.GenericRAM
open Cslib.Complexity.SparseCNFLeafCounter Cslib.Complexity.SubexponentialSAT
open Cslib.Complexity.SubexponentialSAT.SparsePolyCounter Cslib.GenericRAM.ExhaustiveCountFallback
open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Logic.PL.ClauseSet.Sparsification

/-- Concrete branch evaluator executing streaming `countSystemExhaustive` on `(n', eqs')`. -/
abbrev exhBranchEval (inp : BranchEvalInput) : ℕ :=
  countSystemExhaustive (inp.numVars, inp.equations)
private abbrev declExh (k a b c : ℕ) := branchedSparseCNFDeclaredCounter k a b c exhBranchEval
private abbrev leafExh (k a b c : ℕ) := branchedSparseCNFLeafCounter k a b c exhBranchEval

-- 1. `N = 0` boundary (`[]` and `[[]]`, exercising the dense `B * N < ψ.length` outer guard).
example : declExh 3 0 0 0 (((), 0), []) = 1 ∧ leafExh 3 0 0 0 (((), 0), []) = 1 ∧
    declExh 3 0 0 0 (((), 0), [[]]) = 0 ∧ leafExh 3 0 0 0 (((), 0), [[]]) = 0 ∧
    ([[]] : CNF ℕ).length = leafOccBound 3 0 * 0 + 1 ∧
    leafDensityRatio 3 0 * 0 < ([[]] : CNF ℕ).length := by decide

-- 2. Repeated unit clauses exceeding `leafDensityRatio 3 2 * 2` on `N = 2`.
private theorem ratio_three_of_div {N : ℕ} (h : leafSearchDivisor N = 1) :
    leafDensityRatio 3 N = 525315 := by
  have hM : leafThresholdBase 3 N = 2 ^ 9 := by
    unfold leafThresholdBase; rw [h]
    exact countingThresholdBase_eq_two_pow (k := 3) (B := 1) (m := 9)
      (by decide) (by decide) (by decide) (by decide)
  unfold leafDensityRatio leafOccBound; rw [hM]; decide
theorem leafDensityRatio_three_two : leafDensityRatio 3 2 = 525315 :=
  ratio_three_of_div (by unfold leafSearchDivisor; rw [SparseCountingScale.numGroups_of_lt_three
    (by decide : 2 < 3)]; decide)
private def unit0 : CNF ℕ := [[(0, true)]]
private def denseUnits2 : CNF ℕ := List.replicate 1050631 [(0, true)]

example : leafDensityRatio 3 2 * 2 < denseUnits2.length ∧
    declExh 3 0 0 0 (((), 2), denseUnits2) = 2 ∧ leafExh 3 0 0 0 (((), 2), denseUnits2) = 1 := by
  have hw : ∀ c ∈ denseUnits2, c.length ≤ 3 := fun c hc => by
    rw [(List.mem_replicate.mp hc).2]; decide
  have hvset : denseUnits2.vars.toFinset = unit0.vars.toFinset := by
    ext v; simp only [denseUnits2, unit0, List.mem_toFinset, CNF.mem_vars, List.mem_replicate,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and, exists_eq_left, List.mem_singleton]
  have hsub : denseUnits2.vars.toFinset ⊆ Finset.range 2 := by rw [hvset]; decide
  have heval : ∀ σ, denseUnits2.eval σ = unit0.eval σ := fun σ => by
    simp only [denseUnits2, unit0, CNF.eval, List.all_replicate, OfNat.ofNat_ne_zero,
      ↓reduceIte, List.all_cons, List.all_nil, Bool.and_true]
  have hon : denseUnits2.modelCountOn (Finset.range 2) = 2 :=
    (show _ = unit0.modelCountOn (Finset.range 2) by simp only [CNF.modelCountOn, heval]).trans
      (by decide)
  have hmul := CNF.modelCountOn_eq_mul_modelCount denseUnits2 (Finset.range 2) hsub
  rw [hon, CNF.numVars, hvset, show (Finset.range 2).card - unit0.vars.toFinset.card = 1 by decide]
    at hmul
  refine ⟨by rw [leafDensityRatio_three_two, denseUnits2, List.length_replicate]; decide, ?_⟩
  unfold declExh leafExh exhBranchEval
  rw [branchedSparseCNFDeclaredCounter_exhaustive_eq_modelCountOn 3 0 0 0 () 2 _ hw hsub,
    branchedSparseCNFLeafCounter_exhaustive_eq_modelCount 3 0 0 0 () 2 _ hw hsub, hon]; omega

-- 3. Non-dense variable support (`N = 4`, variables `{0, 2}`) across fallback and fast paths.
theorem leafDensityRatio_three_four : leafDensityRatio 3 4 = 525315 :=
  ratio_three_of_div (by unfold leafSearchDivisor; rw [(SparseCountingScale.numGroups_eq_iff
    (s := 1) (by decide)).mpr (by decide)]; decide)

-- The width-3 density bound has degree 2. At `N = 4` the value is the one-group constant.
example :
    leafDensityRatio 3 4 = 525315 ∧
    leafDensityRatio 3 4 ≤
      (2 * (∑ j ∈ Finset.range 3, countingThresholdBase 3 1 ^ j) + 1) * (Nat.clog 2 4) ^ 2 :=
  ⟨leafDensityRatio_three_four, leafDensityRatio_three_le (by decide)⟩
private def nonDense1 : CNF ℕ := [[(0, true), (2, false)]]
private def nonDense2 : CNF ℕ := [[(0, true), (2, false)], [(0, false), (2, false)]]

example : (declExh 3 5 0 0 (((), 4), nonDense1) = 12 ∧ leafExh 3 5 0 0 (((), 4), nonDense1) = 3 ∧
      declExh 3 5 0 0 (((), 4), nonDense2) = 8 ∧ leafExh 3 5 0 0 (((), 4), nonDense2) = 2) ∧
    entersSparseFastPath 3 1 4 (leafDensityRatio 3 4) nonDense2 = true ∧
    declExh 3 0 0 0 (((), 4), nonDense1) = 12 ∧ leafExh 3 0 0 0 (((), 4), nonDense1) = 3 ∧
    declExh 3 0 0 0 (((), 4), nonDense2) = 8 ∧ leafExh 3 0 0 0 (((), 4), nonDense2) = 2 := by
  refine ⟨?_, by rw [leafDensityRatio_three_four]; decide, ?_⟩
  · unfold declExh leafExh branchedSparseCNFLeafCounter normalizeDeclaredLeaf
      branchedSparseCNFDeclaredCounter sparseCNFDeclaredCounter
    dsimp only; rw [leafDensityRatio_three_four]; decide
  · have hd := branchedSparseCNFDeclaredCounter_exhaustive_eq_modelCountOn 3 0 0 0 () 4
    have hl := branchedSparseCNFLeafCounter_exhaustive_eq_modelCount 3 0 0 0 () 4
    unfold declExh leafExh exhBranchEval
    rw [hd nonDense1 (by decide) (by decide), hl nonDense1 (by decide) (by decide),
      hd nonDense2 (by decide) (by decide), hl nonDense2 (by decide) (by decide)]; decide

-- 4. Invalid width / out-of-range variables.
example : declExh 3 0 0 0 (((), 5), [[(0, true), (1, true), (2, true), (3, true)]]) = 0 ∧
    leafExh 3 0 0 0 (((), 5), [[(0, true), (1, true), (2, true), (3, true)]]) = 0 ∧
    declExh 3 0 0 0 (((), 2), [[(2, true)]]) = 0 ∧
    leafExh 3 0 0 0 (((), 2), [[(2, true)]]) = 0 := by decide

end CslibFrontierTests.Computability.PolyTime.CNF.BranchedSparseCNFCounter
