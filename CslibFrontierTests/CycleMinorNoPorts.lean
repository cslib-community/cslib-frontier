/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Boolean.CycleMinorNoPorts

/-! No-ports tests: the saving of one site, and a caller supplying the no-ports sources. -/

public section

namespace CslibFrontierTests.CycleMinorNoPorts

open Cslib Cslib.Circuits

-- A site paired positively with its supplier saves transport.
example (t : ℝ) : Real.transportCost (supplyDistance (1 / 8) (1 / 2) 1) t ≤
    Real.softplus t - 1 / 8 * (1 / 2) * Real.softplusEntropy t +
      25 * (1 / 8) ^ 2 * 1 ^ 2 * Real.logisticEnvelope t :=
  transportCost_supplyDistance_le t (by norm_num) (by norm_num) le_rfl (by norm_num)

-- The no-ports sources give the cut bound, hence a positive exponent.
example (K : Type) [Field K] [CharP K 2] (S : NoPortsSources K) : ∃ δ : ℝ, 0 < δ :=
  let ⟨δ, hδ, _⟩ := exists_rpow_le_size_of_sources K (Or.inr ⟨S⟩)
  ⟨δ, hδ⟩

end CslibFrontierTests.CycleMinorNoPorts
