/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.ValidTriple

/-! Witnesses for the valid triples of Egidy, Glaßer and Pleyer: `‖w‖` of the initial oracle, and a
triple that fails V3 because its oracle is defined everywhere. -/

public section

namespace CslibFrontierTests.EgidyGlasserPleyerValidTriple

open Cslib.Complexity Cslib.Complexity.EgidyGlasserPleyer

/-- The initial oracle is defined on `Σ≤2`, so `‖w‖ = 3 = d_0`. -/
example : domLength initialOracle = 3 :=
  domLength_eq dom_initialOracle

/-- The initial oracle is defined on `Σ≤2` and undefined at length `3`. -/
example : initialOracle [true, true] = some false ∧ initialOracle [true, true, true] = none := by
  decide

/-- The total oracle answering *no* everywhere violates V3, so it is not the oracle of a valid
triple. -/
example : ¬ (⟨fun _ => some false, fun _ => Part.none, fun _ => Part.none⟩ : Triple).Valid := by
  rintro ⟨-, -, -, -, ⟨i, h⟩, -, -⟩
  have : List.replicate (stage i + 1) false ∈ ({v | v.length ≤ stage i} : Set (List Bool)) := by
    rw [← h]; simp [PartialOracle.dom]
  simp at this

end CslibFrontierTests.EgidyGlasserPleyerValidTriple
