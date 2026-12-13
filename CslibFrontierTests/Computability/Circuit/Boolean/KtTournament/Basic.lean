/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.KtTournament.Basic`

Concrete witnesses exercising `TopoDAG`, coupled ancestor-upset saturation `phiCap`, the `25%`
single-edge cliff on `K_4`, the star trap (`phiCap = phiChain = 8 < phiDeg = 12`), and the
canonical `ofCircuit` / `toCircuit` round-trip and transition bound on `negCircuit`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.Basic

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.KtTournament

/-- `K_4` has `6` directed edges and saturation capacity `16`. -/
example : (completeDAG 4).edgeCount = 6 ∧ (completeDAG 4).phiCap = 16 :=
  ⟨by decide, by rw [TopoDAG.phiCap_completeDAG]; rfl⟩

/-- Deleting edge `(1, 3)` from `K_4` exhibits the uniform `25%` cliff (`16 → 12`). -/
example : (deleteEdgeDAG 4 ⟨1, by decide⟩ ⟨3, by decide⟩).phiCap = 12 := by
  simpa using TopoDAG.phiCap_deleteEdgeDAG (n := 4) (by decide) ⟨1, by decide⟩ ⟨3, by decide⟩
    (by decide)

/-- The star trap at `t = 4`: `phiCap = phiChain = 8`, strictly below `phiDeg = 12`. -/
example :
    (starDAG 4).phiCap = 8 ∧ (starDAG 4).phiChain = 8 ∧ (starDAG 4).phiDeg = 12 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using TopoDAG.phiCap_starDAG (n := 4) (by decide)
  · simpa using TopoDAG.phiChain_starDAG (n := 4) (by decide)
  · simpa using TopoDAG.phiDeg_starDAG (n := 4) (by decide)

/-- Concrete `1`-input, `1`-NOT canonical De Morgan circuit computing `¬x₀`. -/
private def negCircuit : Circuit Boolean.signature 1 1 where
  program := (Program.empty : Program Boolean.signature 1 0)
    |>.gate ⟨Boolean.Op.not, fun _ => .input 0⟩
  outputs _ := .gate 0

/-- `ofCircuit` preserves `NOT` count, gate count, and evaluation on `negCircuit`. -/
example :
    (NotCircuit.ofCircuit negCircuit).notCount = 1 ∧
    (NotCircuit.ofCircuit negCircuit).gateCount = 1 ∧
    (NotCircuit.ofCircuit negCircuit).evalWire (fun _ => true)
      (NotCircuit.ofCircuitOutput negCircuit ⟨0, by decide⟩) = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [NotCircuit.ofCircuit_notCount]; rfl
  · rw [NotCircuit.ofCircuit_gateCount]; rfl
  · rw [NotCircuit.ofCircuit_evalWire_output]; rfl

/-- `toCircuit` round-trips the `NOT` count, size, and transition bound for `ofCircuit`. -/
example :
    (NotCircuit.ofCircuit negCircuit).toCircuit.notCount = 1 ∧
    (NotCircuit.ofCircuit negCircuit).toCircuit.size = 1 ∧
    1 + (NotCircuit.ofCircuit negCircuit).trChain (canonicalChain 1).toMonoChain ≤
      (NotCircuit.ofCircuit negCircuit).directNotDAG.phiCap := by
  refine ⟨?_, ?_, NotCircuit.one_add_trChain_le_phiCap _ _⟩
  · rw [NotCircuit.toCircuit_notCount, NotCircuit.ofCircuit_notCount]; rfl
  · rw [NotCircuit.toCircuit_size, NotCircuit.ofCircuit_gateCount]; rfl

end CslibFrontierTests.Computability.Circuit.Boolean.KtTournament.Basic
