/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `uc_func_simps`

Declares the domain-focused simp set `uc_func_simps` for concrete UC ideal-functionality modules
under `CslibFrontier/Crypto/Protocols/UC/Functionality/`, in a file of its own because a registered
simp attribute cannot be used in the module declaring it.
`CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm` populates it with stepping,
initialization, query-party, and support normal forms that compose with `uc_norm` and `pmf_norm`.

## Main definitions

* `uc_func_simps`: domain simp set normalizing concrete `IdealFunctionality` party/backdoor
  handlers, `execMachine` party-query steps, initialization projections, and support memberships
  without unfolding functionality-specific state transitions.
-/

public meta section

/-- Domain-focused simp set for concrete UC ideal functionalities
(`CslibFrontier.Crypto.Protocols.UC.Functionality.*`): collects normal-form equations for
`IdealFunctionality.toProtocol` handlers, `execMachine` party-query steps, pure-init projections,
and closed-evaluation support memberships, composing cleanly with `uc_norm` and `pmf_norm`. -/
register_simp_attr uc_func_simps

end
