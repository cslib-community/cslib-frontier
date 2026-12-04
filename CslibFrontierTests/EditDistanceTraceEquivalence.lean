/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.EditDistance.TraceEquivalence

/-!
# Tests for general-cost Wagner–Fischer trace equivalence

Kernel-checked witnesses for `Cslib.Algorithms.Lean.EditDistance.TraceEquivalence`:
1. An asymmetric metric cost function (`del ≠ ins`, `sub false true ≠ sub true false`) satisfying
   `Costs.IsMetric`, verifying Theorem 1 (`isLeast_editDist_editSeq`), `editDist_triangle`,
   `editDist_self_eq_zero`, and `editDist_eq_zero_iff`.
2. A non-metric cost function (`sub 0 2 > sub 0 1 + sub 1 2`) where a two-step `EditSeq` costs `2`
   while `editDist` is `10`, demonstrating necessity of the metric triangle criterion.
3. A symmetric metric cost function (`Costs.indel`) illustrating `editDist_comm` and `EditSeq.symm`.
-/

public section

namespace CslibFrontierTests.EditDistanceTraceEquivalence

open Cslib.Algorithms.Lean.EditDistance

/-- Asymmetric metric costs on `Bool`: deletions cost `2`, insertions cost `3`, `false → true`
costs `1`, and `true → false` costs `4`. -/
@[expose] def asymMetric : Costs Bool where
  del _ := 2
  ins _ := 3
  sub a b :=
    match a, b with
    | false, true => 1
    | true, false => 4
    | _, _ => 0

theorem asymMetric_isMetric : asymMetric.IsMetric where
  sub_self a := by cases a <;> rfl
  sub_triangle a b c := by cases a <;> cases b <;> cases c <;> decide
  sub_le_del_add_ins a b := by cases a <;> cases b <;> decide
  del_le_sub_add_del a b := by cases a <;> cases b <;> decide
  ins_le_ins_add_sub a b := by cases a <;> cases b <;> decide

example : ¬ asymMetric.IsSymmetric := fun h => by
  have := h.del_eq_ins false
  simp [asymMetric] at this

example : editDist asymMetric [false] [true] = 1 ∧
    editDist asymMetric [true] [false] = 4 := by decide

example : editDist asymMetric [false, true] [false, true] = 0 :=
  editDist_self_eq_zero asymMetric asymMetric_isMetric.sub_self [false, true]

example : editDist asymMetric [false, true] [true, false] ≤
    editDist asymMetric [false, true] [true, true] +
      editDist asymMetric [true, true] [true, false] :=
  editDist_triangle asymMetric asymMetric_isMetric [false, true] [true, true] [true, false]

example {w : ℕ} (h : EditSeq asymMetric [false, true] [true, false] w) : 5 ≤ w := by
  have hle :=
    (isLeast_editDist_editSeq asymMetric asymMetric_isMetric [false, true] [true, false]).2 h
  rwa [show editDist asymMetric [false, true] [true, false] = 5 by decide] at hle

/-- Non-metric costs on `Fin 3`: `0 → 1 → 2` costs `1 + 1 = 2`, while direct `0 → 2` and
insertions/deletions each cost `10`. -/
@[expose] def nonMetric : Costs (Fin 3) where
  del _ := 10
  ins _ := 10
  sub a b :=
    if a = b then 0
    else if a = 0 ∧ b = 1 then 1
    else if a = 1 ∧ b = 2 then 1
    else 10

example : ¬ nonMetric.IsMetric := fun h => by
  have := h.sub_triangle 0 1 2
  simp [nonMetric] at this

example : EditSeq nonMetric [0] [2] 2 ∧ 2 < editDist nonMetric [0] [2] := by
  have h01 : nonMetric.sub 0 1 = 1 := by decide
  have h12 : nonMetric.sub 1 2 = 1 := by decide
  have s1 : WeightedEdit nonMetric [0] [1] 1 := h01 ▸ WeightedEdit.sub 0 1 ([] : List (Fin 3))
  have s2 : WeightedEdit nonMetric [1] [2] 1 := h12 ▸ WeightedEdit.sub 1 2 ([] : List (Fin 3))
  refine ⟨EditSeq.tail (EditSeq.single s1) s2, ?_⟩
  rw [show editDist nonMetric [0] [2] = 10 by decide]
  decide

example : editDist Costs.indel ['a', 'b'] ['b', 'a'] =
    editDist Costs.indel ['b', 'a'] ['a', 'b'] :=
  editDist_comm Costs.indel Costs.isSymmetric_indel ['a', 'b'] ['b', 'a']

example : editDist Costs.indel ['a', 'b'] ['a', 'b'] = 0 :=
  (editDist_eq_zero_iff Costs.indel Costs.isMetric_indel.sub_self
    (fun _ => by simp) (fun _ => by simp)
    (fun h => by simp [h])).2 rfl

example {w : ℕ} (h : EditSeq (Costs.indel (α := Char)) ['a', 'b'] ['b', 'a'] w) :
    EditSeq (Costs.indel (α := Char)) ['b', 'a'] ['a', 'b'] w :=
  h.symm Costs.isSymmetric_indel

end CslibFrontierTests.EditDistanceTraceEquivalence
