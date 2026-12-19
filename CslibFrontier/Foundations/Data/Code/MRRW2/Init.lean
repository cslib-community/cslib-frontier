/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `mrrw2_simps`

Declares the domain simp set `mrrw2_simps` in a dedicated `Init` module so that the
`CslibFrontier.Foundations.Data.Code.MRRW2.*` submodules can populate and invoke
`simp only [mrrw2_simps]` for Hahn polynomial evaluations, family projections, and Johnson
difference operator normalizations.

## Main definitions

* `mrrw2_simps`: domain simp set for Hahn polynomial, family projection, weight, and Johnson
  difference-operator normalizations.
-/

public meta section

/-- Domain simp set for Hahn polynomial evaluations, `hahnFamily` projections, and MRRW2
normalization identities. -/
register_simp_attr mrrw2_simps

end
