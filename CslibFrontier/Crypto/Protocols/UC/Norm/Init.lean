/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `uc_norm`

Declares the simp set `uc_norm`, in a file of its own because an attribute cannot be used in the
file declaring it. `CslibFrontier.Crypto.Protocols.UC.Norm` tags its lemmas.

## Main definitions

* `uc_norm`: steps UC interactive-machine execution (`Machine.runFrom`, `Machine.closeEval`,
  `Machine.closeProgram`, `Machine.liftRightProgram`/`liftNet`, `liftParty`) and the `StateT` /
  `ProbOracleComp` monad operations they produce, without unfolding machine transition handlers.
-/

public meta section

/-- The simp set `uc_norm` normalizes concrete UC interactive-machine stepping expressions
(`Machine.runFrom`, `Machine.closeEval`, `Machine.closeProgram`, `Machine.liftRightProgram` /
`liftNet`, `liftParty`) together with `StateT.run`, `ProbOracleComp.sample`, and standard monad
and product-map equations. Combined with `pmf_norm`, `simp only [uc_norm, pmf_norm]` reduces
multi-step UC machine evaluations to `PMF.bind`, `PMF.pure`, and `PMF.map` in one pass while
leaving concrete machine transition handlers (`M.handle q`) and black-box programs unexpanded. -/
register_simp_attr uc_norm

end
