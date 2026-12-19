/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `schnorr_fork_simps`

Declares the domain simp set `schnorr_fork_simps` for native and typed Schnorr random-oracle and
forking-reduction normal forms across `CslibFrontier.Crypto.Computational.SchnorrSignature.*`,
placed in its own module because a simp attribute cannot be used in the module declaring it.

## Main definitions

* `schnorr_fork_simps`: normalizes Schnorr ROM scheme fields, forking state/entry projections,
  position tags, index codes, and two-pass forking output words.
-/

public meta section

/-- Domain simp set for native and typed Schnorr ROM and forking-reduction normal forms. -/
register_simp_attr schnorr_fork_simps

end
