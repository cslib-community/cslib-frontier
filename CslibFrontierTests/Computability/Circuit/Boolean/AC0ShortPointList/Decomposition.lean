/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition`
-/

namespace Cslib.Tests.Circuits.Boolean.AC0ShortPointList.Decomposition

open Cslib.Circuits.Boolean.AC0ShortPointList Cslib.Logic.PL Finset

/-- Boundary check distinguishing width-`1` and width-`2` closures of `{00, 11}`: every single bit
appears in `{00, 11}`, so `widthClosure 1 {00, 11}` contains `01`, whereas `widthClosure 2 {00, 11}`
does not. -/
example :
    let A : Finset (BitString 2) := {fun _ => false, fun _ => true}
    let y : BitString 2 := ![false, true]
    y ∈ widthClosure 1 A ∧ y ∉ widthClosure 2 A := by
  intro A y
  refine ⟨?_, ?_⟩
  · refine mem_widthClosure_iff.mpr fun U hU => ?_
    by_cases h0 : (0 : Fin 2) ∈ U
    · refine ⟨fun _ => false, by simp [A], fun i hi => ?_⟩
      fin_cases i
      · rfl
      · have hsub : (univ : Finset (Fin 2)) ⊆ U := by
          intro j _
          fin_cases j <;> assumption
        have h2 := card_le_card hsub
        simp at h2
        omega
    · refine ⟨fun _ => true, by simp [A], fun i hi => ?_⟩
      fin_cases i
      · exact absurd hi h0
      · rfl
  · intro hy
    obtain ⟨a, haA, haeq⟩ := mem_widthClosure_iff.mp hy univ (by simp)
    have ha0 : a 0 = false := (haeq 0 (mem_univ 0)).symm
    have ha1 : a 1 = true := (haeq 1 (mem_univ 1)).symm
    simp only [A, mem_insert, mem_singleton] at haA
    rcases haA with rfl | rfl <;> simp_all

/-- Non-vacuous check of `exists_pointList_partition` on a concrete width-`2` CNF on `Fin 3`
(`(x₀ ∨ x₁) ∧ (¬x₁ ∨ x₂)`). -/
example :
    let H : CNF (Fin 3) := [[(0, true), (1, true)], [(1, false), (2, true)]]
    ∃ (R : ℕ) (A : Fin R → Finset (BitString 3)),
      R ≤ ∑ j ∈ range (3 / 1 + 1), Nat.choose 3 j * 2 ^ j ∧
      (∀ i : Fin R, 1 ≤ #(A i) ∧ ∀ a ∈ A i, H.eval a = true) ∧
      (∀ i j : Fin R, i ≠ j → Disjoint (widthClosure 2 (A i)) (widthClosure 2 (A j))) ∧
      ∀ x : BitString 3, H.eval x = true ↔ ∃ i : Fin R, x ∈ widthClosure 2 (A i) := by
  intro H
  have hH : ∀ c ∈ H, c.length ≤ 2 := by
    intro c hc
    simp only [H, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> decide
  obtain ⟨R, A, hR, hA, hdisj, hcov⟩ := exists_pointList_partition (b := 2) (C := 1)
    (by decide) (by decide) H hH
  exact ⟨R, A, hR, fun i => ⟨(hA i).1, (hA i).2.2⟩, hdisj, hcov⟩

end Cslib.Tests.Circuits.Boolean.AC0ShortPointList.Decomposition
