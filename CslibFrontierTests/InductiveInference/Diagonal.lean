/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module

import CslibFrontier.MachineLearning.InductiveInference.Diagonal

/-! Checks for the diagonal family: the ineffective telltale condition of `identifiable_iff` holds
for a uniformly decidable family of nonempty languages, while no uniformly r.e. family of
telltales exists. -/

namespace CslibFrontierTests.InductiveInference.Diagonal

open Set Cslib.MachineLearning.InductiveInference

/-- Every language has a telltale, and every language is nonempty, yet no family of telltales
is uniformly r.e. -/
example : UniformlyDecidable diagonalFamily ∧
    (∀ n, (diagonalFamily n).Nonempty ∧
      ∃ T, IsTelltale (range diagonalFamily) (diagonalFamily n) T) ∧
    ¬∃ T : ℕ → Set (ℕ × ℕ), (REPred fun p : ℕ × (ℕ × ℕ) => p.2 ∈ T p.1) ∧
      ∀ n, IsTelltale (range diagonalFamily) (diagonalFamily n) (T n) :=
  ⟨uniformlyDecidable_diagonalFamily,
    fun n ↦ ⟨diagonalFamily_nonempty n, exists_isTelltale_diagonalFamily n⟩,
    not_exists_rePred_isTelltale_diagonalFamily⟩

/-- A noncomputable learner identifies the range. -/
example : Identifiable (range diagonalFamily) := identifiable_range_diagonalFamily

end CslibFrontierTests.InductiveInference.Diagonal
