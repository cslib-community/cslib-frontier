/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The `pb_simps` attribute set

Declares the domain simp set `pb_simps` for pseudo-Boolean constraints, VeriPB kernel checking,
dynamic-programming proof emission, canonical-form operations, and elaborator propagation
invariants (`CslibFrontier/Logics/Propositional/PseudoBoolean/`), in a file of its own because a
registered simp attribute cannot be used in the module that declares it.

## Main definitions

* `pb_simps`: normalizes pseudo-Boolean constraint evaluation, linear-form and partial-sum
  equations, VeriPB checker stepping, canonical-form projections, and propagation-engine array
  and literal-code operations.
-/

public meta section

/-- Domain simp set for pseudo-Boolean constraint evaluation, linear-form and partial-sum
equations, VeriPB checker stepping, canonical-form projections, and propagation-engine
invariants. -/
register_simp_attr pb_simps

end
