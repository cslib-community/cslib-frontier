/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.EditDistance.HammingEmbedding
import CslibFrontier.Algorithms.Lean.EditDistance.PatternMatching
import CslibFrontier.Algorithms.Lean.EditDistance.TraceEquivalence

/-!
# Tests for edit distance boundaries and Wagner–Fischer trace equivalence

Consolidated boundary and metric/non-metric tests for edit distance.
-/

set_option linter.privateModule false

namespace Section_EditDistanceBoundaries
open Cslib.Algorithms.Lean.EditDistance

/-! Ordinary-import boundary regressions for `padEditEmbed` and `patternDist`. -/

/-- Equal-length Boolean inputs containing the separator `false` still have Hamming distance
preserved by `padEditEmbed`. -/
example :
    editDist Costs.unit (padEditEmbed false [false, true]) (padEditEmbed false [false, false]) =
      listHammingDist [false, true] [false, false] :=
  editDist_padEditEmbed_eq false (by rfl)

/-- Pattern `[1, 2]` matches strictly inside text `[0, 1, 2, 0]`. -/
private theorem patternDist_12_0120 : patternDist [1, 2] [0, 1, 2, 0] = 0 :=
  Nat.eq_zero_of_le_zero ((isLeast_patternDist [1, 2] [0, 1, 2, 0]).2
    ⟨[1, 2], ⟨[0], [0], rfl⟩, editDist_self_eq_zero Costs.unit Costs.isMetric_unit.sub_self _⟩)

/-- Fresh-guard reduction on `[1, 2]` inside `[0, 1, 2, 0]` with guard `3` yields padded distance
`2 * 4 + 0 = 8`. -/
example :
    editDist Costs.unit
      (List.replicate [0, 1, 2, 0].length 3 ++ [1, 2] ++ List.replicate [0, 1, 2, 0].length 3)
      [0, 1, 2, 0] = 8 := by
  rw [editDist_unit_guard_pad_eq_patternDist 3 [1, 2] [0, 1, 2, 0] (by decide),
    patternDist_12_0120]
  rfl
end Section_EditDistanceBoundaries

/-! ## Tests for general-cost Wagner–Fischer trace equivalence -/
namespace Section_EditDistanceTraceEquivalence
namespace CslibFrontierTests.EditDistanceTraceEquivalence

open Cslib.Algorithms.Lean.EditDistance

/-- Asymmetric metric costs on `Bool`: deletions cost `2`, insertions cost `3`, `false → true`
costs `1`, and `true → false` costs `4`. -/
def asymMetric : Costs Bool where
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

example : asymMetric.IsMetric ∧ asymMetric.del false ≠ asymMetric.ins false ∧
    asymMetric.sub false true ≠ asymMetric.sub true false :=
  ⟨asymMetric_isMetric, by decide, by decide⟩

/-- Non-metric costs on `Fin 3`: `0 → 1 → 2` costs `1 + 1 = 2`, while direct `0 → 2` and
insertions/deletions each cost `10`. -/
def nonMetric : Costs (Fin 3) where
  del _ := 10
  ins _ := 10
  sub a b :=
    if a = b then 0
    else if a = 0 ∧ b = 1 then 1
    else if a = 1 ∧ b = 2 then 1
    else 10

example : ¬ nonMetric.IsMetric ∧ EditSeq nonMetric [0] [2] 2 ∧ 2 < editDist nonMetric [0] [2] := by
  have h01 : nonMetric.sub 0 1 = 1 := by decide
  have h12 : nonMetric.sub 1 2 = 1 := by decide
  have s1 : WeightedEdit nonMetric [0] [1] 1 := h01 ▸ WeightedEdit.sub 0 1 ([] : List (Fin 3))
  have s2 : WeightedEdit nonMetric [1] [2] 1 := h12 ▸ WeightedEdit.sub 1 2 ([] : List (Fin 3))
  refine ⟨fun h => absurd (h.sub_triangle 0 1 2) (by decide),
    EditSeq.tail (EditSeq.single s1) s2, ?_⟩
  rw [show editDist nonMetric [0] [2] = 10 by decide]
  decide

end CslibFrontierTests.EditDistanceTraceEquivalence
end Section_EditDistanceTraceEquivalence
