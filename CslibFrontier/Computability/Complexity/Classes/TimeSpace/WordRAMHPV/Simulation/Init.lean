/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Domain simp attribute for `WordRAMHPV.Simulation`

Declares the `hpv_simps` simp attribute in its own module so `WordRAMHPV.Simulation.*` files
can register frame-constructor projections and simulation normal-form equations without polluting
the global `@[simp]` set.
-/

public meta section

/-- Domain simp set for Hopcroft–Paul–Valiant simulation frames, bounds, and return records. -/
register_simp_attr hpv_simps

end
