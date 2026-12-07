/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.CompressProg
import CslibFrontier.Algorithms.WordRAM.OddCycleTransversal.Outer

/-!
# History admissibility (`ValidHistory`) for `octProg`

This module provides the `InputFits` certificate for `encodeInput G k` and projects
`validHistory_octProg` directly from `octProg_framedTriple`.

## Main results

* `Cslib.Algorithms.WordRAM.OddCycleTransversal.inputFits_encodeInput`: `InputFits` certificate for
  `encodeInput G k`.
* `Cslib.Algorithms.WordRAM.OddCycleTransversal.validHistory_octProg`: memory-safety history
  validity of `octProg ()` from `Memory.State.init (encodeInput G k)`.
-/

public section

namespace Cslib.Algorithms.WordRAM.OddCycleTransversal

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

/-- `encodeInput G k` satisfies `InputFits` when `Fits w (octWorkspace n)` and `Fits w k`. -/
theorem inputFits_encodeInput {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k w : ℕ} (hw : Fits w (octWorkspace n)) (hk : Fits w k) :
    InputFits w (encodeInput G k) := by
  refine ⟨hw.of_le (by simp only [length_encodeInput, octWorkspace]; omega), fun u hu => ?_⟩
  simp only [encodeInput, List.mem_cons, encodeAdjMatrix, List.mem_ofFn] at hu
  rcases hu with rfl | rfl | ⟨_, rfl⟩
  · exact hw.of_le (by dsimp only [octWorkspace]; omega)
  · exact hk
  · split_ifs
    exacts [hw.of_le (by dsimp only [octWorkspace]; omega), fits_zero w]

/-- Every step of `octProg ()` is history-valid under `Memory.spec w`. -/
theorem validHistory_octProg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {k w : ℕ} (hw : Fits w (octWorkspace n)) (hk : Fits w k) :
    let s₀ := Memory.State.init (encodeInput G k)
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (octProg ())) :=
  (octProg_framedTriple G hw hk).validHistory

end Cslib.Algorithms.WordRAM.OddCycleTransversal
