/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The `res_regular_simps` attribute set

Declares the domain simp set `res_regular_simps` for regular Resolution and binary Stone CNF
separations (`CslibFrontier/Logics/Propositional/Resolution/Regular/`), in a file of its own
because a registered simp attribute cannot be used in the module that declares it.

## Main definitions

* `res_regular_simps`: normalizes binary Stone CNF clause lengths and falsification predicates,
  XOR-grid path/block/assignment projections, and trace-set memberships without unfolding
  recursive trace or path definitions.
-/

public meta section

/-- Domain simp set for regular Resolution binary Stone CNF clause evaluation, XOR-grid path and
block normal forms, stone assignments, and decision-DAG trace-set memberships. -/
register_simp_attr res_regular_simps

end
