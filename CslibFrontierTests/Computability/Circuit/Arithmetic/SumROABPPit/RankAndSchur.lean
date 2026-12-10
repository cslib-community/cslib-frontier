/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.RankAndSchur

namespace Cslib.Circuits.Arithmetic.SumROABPPit

/-! Tests for RankAndSchur module foundations. -/

example {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (h : A.rank = 2) : IsUnit A := by
  rw [isUnit_iff_rank_eq]
  exact h

example {K : Type*} [Field K] (A : Matrix (Fin 2) (Fin 2) K) (h : IsUnit A) : A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h
  exact h

end Cslib.Circuits.Arithmetic.SumROABPPit
