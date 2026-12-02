/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set of `region_omega`

The simp set that `region_omega` (`CslibFrontier.Computability.WordRAM.Realization.FramedLoop`)
rewrites with before it calls `omega`, declared in a file of its own because an attribute cannot
be used in the file declaring it. A simp set is indexed once, when its lemmas are tagged, not at
every call.

## Main definitions

* `region_simps`: membership in intervals, unions, insertions and singletons as arithmetic, and the
  region definitions of a development.
-/

public meta section

/-- The simp set `region_simps` turns membership `x ∈ S` in a region `S` built from `Set.Ico`,
`Set.Iio`, `Set.Ici`, `∪`, `insert`, singletons and set-builder notation into arithmetic, for
`region_omega`. A development tags its own region definitions with it, as
`@[region_simps] def outRegion (a : Args) : Set ℕ := Set.Ico a.dst (a.dst + a.len)`, so that
`region_omega` unfolds them; the definitions need not be reducible. -/
register_simp_attr region_simps

end
