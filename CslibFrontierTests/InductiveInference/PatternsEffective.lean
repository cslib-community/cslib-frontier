/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module

-- `import all`: the bounded search behind deciding membership (`infixes`, `MatchesWith`) is
-- private; these examples check its indexing on concrete patterns.
import all CslibFrontier.MachineLearning.InductiveInference.PatternsEffective

/-! Checks for the bounded search that decides membership in pattern languages over `ℕ`. The
canonical renaming labels each variable by the position of its first occurrence in `p.vars`, the
variables listed with repetitions, so labels lie below `|p|` and may have gaps: `x₇ x₇ x₈` becomes
`x₀ x₀ x₂`. An assignment gives the value of label `v` at position `v`; the search ranges over the
sections of `|p|` copies of the infixes (contiguous sublists) of the string. -/

namespace CslibFrontierTests.InductiveInference.PatternsEffective

open Cslib.MachineLearning.InductiveInference Pattern

/-- `0 1 0 1` matches `x₇ x₇` with `x₇ ↦ 0 1`: the canonical renaming turns `x₇` into `x₀`, so
the value of `x₇` is the first entry of the assignment. The second entry, for the unused variable
`x₁`, is any nonempty substring. -/
example : MatchesWith ([.inr 7, .inr 7] : Pattern ℕ) [0, 1, 0, 1] [[0, 1], [0]] := by
  unfold MatchesWith
  decide

/-- The same assignment lies in the search space: two infixes of `0 1 0 1`. -/
example : [[0, 1], [0]] ∈ (List.replicate 2 (infixes [0, 1, 0, 1])).sections := by
  decide

/-- The search space holds only contiguous candidates: `0 0` is a sublist of `0 1 0`, not an
infix. -/
example : [0, 0] ∉ infixes [0, 1, 0] := by
  decide

/-- Canonical labels can have gaps: `x₇ x₇ x₈` becomes `x₀ x₀ x₂`, since `x₈` first occurs at
position `2` of the variable list `[7, 7, 8]`. -/
example : canonical ([.inr 7, .inr 7, .inr 8] : Pattern ℕ) = [.inr 0, .inr 0, .inr 2] := by
  decide

/-- With a gap, the value of `x₈` sits at position `2` of the assignment, and position `1` is
unused: `0 0 1` matches `x₇ x₇ x₈` under `[[0], [5], [1]]`. -/
example : MatchesWith ([.inr 7, .inr 7, .inr 8] : Pattern ℕ) [0, 0, 1] [[0], [5], [1]] := by
  unfold MatchesWith
  decide

/-- Putting the value of `x₈` at position `1` instead does not match. -/
example : ¬MatchesWith ([.inr 7, .inr 7, .inr 8] : Pattern ℕ) [0, 0, 1] [[0], [1], [5]] := by
  unfold MatchesWith
  decide

/-- An assignment with an empty entry does not match, even when the entry is unused. -/
example : ¬MatchesWith ([.inr 7, .inr 7] : Pattern ℕ) [0, 1, 0, 1] [[0, 1], []] := by
  unfold MatchesWith
  decide

/-- A variable followed by a constant: `x₃ 2` matches `5 5 2` with `x₃ ↦ 5 5`. -/
example : MatchesWith ([.inr 3, .inl 2] : Pattern ℕ) [5, 5, 2] [[5, 5], [5]] := by
  unfold MatchesWith
  decide

end CslibFrontierTests.InductiveInference.PatternsEffective
