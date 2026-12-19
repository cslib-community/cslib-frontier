/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `ro_commit_simps`

Declares the focused simp set `ro_commit_simps` for the random-oracle UC commitment subsystem
(`CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment`), in a file of its own because a
simp attribute cannot be used in the module declaring it.

## Main definitions

* `ro_commit_simps`: domain-focused simp set collecting normal-form equations for `ROCommitment`
  step evaluations, word-port lengths, random-oracle table lookup helpers, and honest-committer
  game states, without polluting global `@[grind]` or unrelated UC constructions.
-/

public meta section

/-- Domain-focused simp set for the random-oracle UC commitment subsystem (`ROCommitment`):
collects normal-form equations for `findPreimageBit`, `roCommitProtocol` / `roCommitSim` closed
step evaluations, certified word-port reply lengths, and honest-committer game state predicates. -/
register_simp_attr ro_commit_simps

end
