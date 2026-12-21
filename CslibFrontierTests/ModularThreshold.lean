/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.GameTheory.Polymatrix.ModularThreshold
import Mathlib.Tactic.NormNum

/-!
# Modular threshold boundary clients

The `2`-by-`4`-by-`4` game refutes a proposed uniform `1 / 2` error despite its unit
rectangle bounds. The empty-action case explains why the sharp theorem requires `0 < m`.
These clients use an ordinary import, including the opaque attaining potential's public bound.
-/

open Cslib.GameTheory.PolymatrixGame.ModularThreshold

example : (game 2).toCostGame.HasFourCycleBound (fun _ _ => 1) ∧
    (game 2).toCostGame.IsApproxPotential (fun _ => (7 / 12 : ℝ)) (potential 2) ∧
    ¬ ∃ Φ, (game 2).toCostGame.IsApproxPotential (fun _ => (1 / 2 : ℝ)) Φ := by
  refine ⟨hasFourCycleBound 2, ?_, ?_⟩
  · convert isApproxPotential (m := 2) using 1
    norm_num
  · rw [exists_isApproxPotential_iff (by decide)]
    norm_num

example : ∃ Φ, (game 0).toCostGame.IsApproxPotential (fun _ => (-1 : ℝ)) Φ := by
  refine ⟨fun _ => 0, ?_⟩
  intro s
  exact Fin.elim0 (s (some false))
