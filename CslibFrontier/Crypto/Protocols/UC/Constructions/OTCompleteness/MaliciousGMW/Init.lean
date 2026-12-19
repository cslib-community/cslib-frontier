/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `mal_gmw_simps`

Declares the domain simp set `mal_gmw_simps`, in a file of its own because an attribute cannot be
used in the file declaring it. `MaliciousGMW.Layout`, `MaliciousGMW.Simulator`, and
`MaliciousGMW.Hybrid` tag its lemmas.

## Main definitions

* `mal_gmw_simps`: simplifies `fAuthGMW`-hybrid malicious GMW wire-layout projections
  (`gmwOutWire_sub_outBase`, `gmwSpecOp_eq_some_iff`, `gmwExpectedVal_outWire`), real/ideal
  machine initializers (`gmwRealMachine_init`, `gmwIdealMachine_init`), and simulator status/flush
  subroutines (`runFrom_gmwPollSFEStatus`, `runFrom_gmwSimFlushCorrupt`), composing cleanly with
  `uc_norm` and `pmf_norm`.
-/

public meta section

/-- The simp set `mal_gmw_simps` collects confluent normal-form equations for `fAuthGMW`-hybrid
malicious GMW wire-layout arithmetic, real/ideal machine initializers, and simulator status/flush
subroutines. Use via `simp only [mal_gmw_simps]` or `uc_norm [mal_gmw_simps]` alongside `uc_norm`
and `pmf_norm`. -/
register_simp_attr mal_gmw_simps

end
