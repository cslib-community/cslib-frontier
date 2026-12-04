/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module

-- `import all`: the bounded search behind deciding membership (`assignments`, `infixes`,
-- `MatchesWith`) is private; these examples check its indexing on concrete patterns.
import all CslibFrontier.MachineLearning.InductiveInference.PatternsEffective

/-! Checks for the bounded search that decides membership in pattern languages over `ℕ`. The
variables of the canonical renaming are numbered from `0`, so an assignment lists their values in
order of first occurrence; the search ranges over assignments of `|p|` substrings of the string. -/

namespace CslibFrontierTests.InductiveInference.PatternsEffective

open Cslib.MachineLearning.InductiveInference Pattern

/-- `0 1 0 1` matches `x₇ x₇` with `x₇ ↦ 0 1`: the canonical renaming turns `x₇` into `x₀`, so
the value of `x₇` is the first entry of the assignment. The second entry, for the unused variable
`x₁`, is any nonempty substring. -/
example : MatchesWith ([.inr 7, .inr 7] : Pattern ℕ) [0, 1, 0, 1] [[0, 1], [0]] := by
  unfold MatchesWith
  decide

/-- The same assignment lies in the search space: two substrings of `0 1 0 1`. -/
example : [[0, 1], [0]] ∈ assignments (infixes [0, 1, 0, 1]) 2 := by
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
