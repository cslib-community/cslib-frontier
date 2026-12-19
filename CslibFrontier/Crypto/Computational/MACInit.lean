/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `mac_simps`

Declares the domain simp set `mac_simps` for MAC schemes, guarded tagging/logging oracles,
PRF-to-MAC reductions, and CBC-MAC constructions across `CslibFrontier.Crypto.Computational.MAC.*`
and `CslibFrontier.Crypto.Computational.CBCMAC`, placed in its own module because a simp attribute
cannot be used in the module declaring it.

## Main definitions

* `mac_simps`: normalizes MAC scheme projections, guarded signing/logging oracle branches, and
  block-MAC evaluation equations.
-/

public meta section

/-- Domain simp set for MAC scheme projections, guarded oracle dispatch, and block-MAC equations. -/
register_simp_attr mac_simps

end
