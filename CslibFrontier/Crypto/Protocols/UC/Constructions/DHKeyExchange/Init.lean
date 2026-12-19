/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Lean.Meta.Tactic.Grind.RegisterCommand

/-!
# The `dhke_simps` and `dhkeGrind` attribute sets

Declares the domain simp set `dhke_simps` and domain grind set `dhkeGrind` for UC Diffie–Hellman
key exchange (`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/`), in a file of
their own because a registered attribute cannot be used in the module that declares it.

## Main definitions

* `dhke_simps`: normalizes `DHKeyExchange` state projections, flag/slot updates, association-list
  lookups, and multi-session routing helpers without unfolding interactive machine handlers.
* `dhkeGrind`: domain `grind` rule set for `DHKeyExchange` equational normal forms, conditional
  lookups, and range/length bounds.
-/

public meta section

/-- The simp set `dhke_simps` normalizes `DHKeyExchange` state projections, flag/slot updates,
association-list lookups (`assocGet` / `assocSet`), and multi-session routing helpers
(`routedNetSID` / `routedNetToSingle`), while leaving interactive machine handlers unexpanded. -/
register_simp_attr dhke_simps

end

@[expose] public section

/-- The grind set `dhkeGrind` registers `DHKeyExchange` equational normal forms, conditional
lookups, and range/length bound lemmas for domain-scoped `grind [dhkeGrind]` calls without
polluting unrelated importers. -/
register_grind_attr dhkeGrind

end
