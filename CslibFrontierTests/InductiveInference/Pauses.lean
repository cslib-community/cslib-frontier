/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module

-- `import all`: the pause-filling pass `fill` is private; these examples check its boundary
-- between dropping leading pauses and repeating the last string.
import all CslibFrontier.MachineLearning.InductiveInference.Pauses

/-! Checks for the pause-filling pass behind the conversion from learners for texts without pauses
to learners for all texts. Pauses before the first string are dropped, and a later pause repeats
the last string seen. -/

namespace CslibFrontierTests.InductiveInference.Pauses

open Cslib.MachineLearning.InductiveInference

/-- Two leading pauses are dropped; each later pause repeats the string before it. -/
example : fill [none, none, some 7, none, some 9, none] = ⟨some 9, [7, 7, 9, 9]⟩ := rfl

/-- Only pauses: nothing is output and no string has been seen. -/
example : fill ([none, none, none] : List (Option ℕ)) = ⟨none, []⟩ := rfl

/-- Without pauses the output is the input. -/
example : fill [some 3, some 1, some 3] = ⟨some 3, [3, 1, 3]⟩ := rfl

end CslibFrontierTests.InductiveInference.Pauses
