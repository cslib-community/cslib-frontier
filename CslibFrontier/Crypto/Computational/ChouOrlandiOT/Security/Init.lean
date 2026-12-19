/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `co_simps`

Declares the domain simp set `co_simps` for Chou–Orlandi oblivious transfer security proofs,
placed in its own `Init` module because an attribute cannot be used in the module that declares it.

## Main definitions

* `co_simps`: domain simp set normalizing Chou–Orlandi ideal-OT, lookup, pending-slot, and
  simulator step laws.
-/

public meta section

/-- Domain simp set normalizing Chou–Orlandi OT simulator, ideal-OT handler, lookup, and
pending-slot step laws. -/
register_simp_attr co_simps

end
