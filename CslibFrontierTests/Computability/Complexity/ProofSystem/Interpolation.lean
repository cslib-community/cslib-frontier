/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.ProofSystem.Interpolation

/-!
# Tests for feasible interpolation, restriction closure, and weak automatability

Exercises `SplitCNFInstance`, `splitVarToNat`, `natToSplitVar`, `partialAssignOf`,
`HasFeasibleInterpolation`, `HasPolyTimeInterpolation`, `HasPolyTimeRestriction`, and
`IsWeaklyAutomatable.hasPolyTimeInterpolation`.
-/

namespace CslibFrontierTests.ProofSystemInterpolation

open Cslib.Complexity Cslib.Logic.PL

example :
    SplitCNFInstance.natToSplitVar (SplitCNFInstance.splitVarToNat (.inl 0)) = .inl 0 ∧
    SplitCNFInstance.natToSplitVar (SplitCNFInstance.splitVarToNat (.inr (.inl 2))) =
      .inr (.inl 2) ∧
    SplitCNFInstance.natToSplitVar (SplitCNFInstance.splitVarToNat (.inr (.inr 3))) =
      .inr (.inr 3) := by
  simp only [SplitCNFInstance.natToSplitVar_splitVarToNat, and_self]

example :
    partialAssignOf [(0, true), (1, false)] 0 = some true ∧
    partialAssignOf [(0, true), (1, false)] 2 = none := by
  decide

example :
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)], [(.inr 0, false)]]
       right := [[(.inl 0, false)]] } : SplitCNFInstance).SharedBounded := by
  refine ⟨fun d hd i b hl => ?_, fun d hd i b hl => ?_⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  · rcases hd with rfl | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with h | h
      · cases h; exact Nat.zero_lt_one
      · cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      cases hl
  · subst hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    cases hl
    exact Nat.zero_lt_one

example :
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)], [(.inr 0, false)]]
       right := [[(.inl 0, false)]] } : SplitCNFInstance).toCNF ∈ UNSAT := by
  intro hsat
  obtain ⟨σ, hσ⟩ := (SplitCNFInstance.toCNF_mem_SAT_iff _).1 hsat
  simp only [CNF.appendShared, CNF.eval_append, CNF.eval_relabel, Bool.and_eq_true] at hσ
  cases hx : σ (.inl 0) <;> cases hy : σ (.inr (.inl 0)) <;>
    simp [CNF.eval, Clause.eval, Literal.eval, hx, hy] at hσ

example :
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)], [(.inr 0, false)]]
       right := [[(.inl 0, false)]] } : SplitCNFInstance).restrictLeft (fun _ => true) ∈ SAT ∧
    ({ shared := 1
       left := [[(.inl 0, true), (.inr 0, true)], [(.inr 0, false)]]
       right := [[(.inl 0, false)]] } : SplitCNFInstance).restrictLeft (fun _ => false) ∈
      UNSAT := by
  constructor
  · exact (SplitCNFInstance.restrictLeft_mem_SAT_iff _ _).2
      ⟨fun _ => false, by simp [CNF.eval, Clause.eval, Literal.eval]⟩
  · intro hsat
    obtain ⟨y, hy⟩ := (SplitCNFInstance.restrictLeft_mem_SAT_iff _ _).1 hsat
    cases hy0 : y 0 <;> simp [CNF.eval, Clause.eval, Literal.eval, hy0] at hy

example {S T : ProofSystem encCNF UNSAT}
    (hrest : S.HasPolyTimeRestriction) (hwa : S.IsWeaklyAutomatable)
    (hp : S.PSimulates T) (hs : S.Simulates T) :
    S.HasPolyTimeInterpolation ∧ S.HasFeasibleInterpolation ∧
      T.HasPolyTimeInterpolation ∧ T.HasFeasibleInterpolation := by
  have hpi : S.HasPolyTimeInterpolation := hwa.hasPolyTimeInterpolation hrest
  have hfi : S.HasFeasibleInterpolation := hwa.hasFeasibleInterpolation hrest
  exact ⟨hpi, hfi, hpi.of_pSimulates hp, hfi.of_simulates hs⟩

end CslibFrontierTests.ProofSystemInterpolation
