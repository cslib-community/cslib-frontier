/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `quc_comp_simps`

Declares `quc_comp_simps` for quantum UC composition wire swaps, simulator/relay handlers,
and deployment routing equations.
-/

public meta section

/-- Domain simp set for quantum UC composition wire swaps, simulator/relay handlers, and
deployment routing equations (`simp only [quc_comp_simps]`). -/
register_simp_attr quc_comp_simps

end
