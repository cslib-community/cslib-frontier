/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary

/-!
# Shared concrete-security adapters and call budgets for UC protocols

Shared distinguisher bundle (`UCTest`), `Game` execution adapters (`ucGame`, `ucDummyGame`),
environment call-budget predicate (`ucWithinCalls`), and absorbed-environment budget bound
(`ucAbsorbBound`) reused across `CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete` and
`CslibFrontier.Crypto.Protocols.UC.JointStateConcrete`.

Both `ucWithinCalls` (`OracleComp.IsQueryBounded`) and `Machine.IsBounded` count **external oracle
queries and private random samples** on every execution path (unlike
`ProbOracleComp.IsQueryBounded`, which counts external queries only). All concrete `Game` transfers
built on top hold in the statistical, unbounded-local-computation, fixed-`n`-party,
static-corruption, pull-only UC port model (#6043, #11047).

## Main definitions

* `Cslib.Crypto.Protocols.UC.UCTest`: concrete UC distinguisher bundle `(corrupted, env, aux)`.
* `Cslib.Crypto.Protocols.UC.ucWithinCalls`: concrete total-call budget predicate on `UCTest`.
* `Cslib.Crypto.Protocols.UC.ucGame`, `Cslib.Crypto.Protocols.UC.ucDummyGame`: `Game` adapters for
  standard UC execution.
* `Cslib.Crypto.Protocols.UC.ucAbsorbBound`: explicit non-polynomial absorbed-environment call
  overhead `qA + 1 + qZ * (qA + 2)` matching `eval_absorbPoly`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto

/-- A concrete UC distinguisher bundle fixing the static corruption set `C`, interactive
environment `env`, and auxiliary input `aux`. -/
structure UCTest (n : ℕ) (In Out AdvQ AdvR : Type) : Type 1 where
  /-- Static corruption set `C`. -/
  corrupted : Finset (Fin n)
  /-- Interactive UC environment `Z`. -/
  env : Environment n In Out AdvQ AdvR
  /-- Auxiliary input string passed to `env`. -/
  aux : List Bool

/-- Concrete total-call budget predicate on `UCTest`: at security parameter `κ`,
`test.env κ test.aux` satisfies `OracleComp.IsQueryBounded · qZ`, which charges `1` per external
oracle query and `1` per private random sample (unlike `ProbOracleComp.IsQueryBounded`). -/
@[expose] def ucWithinCalls {n : ℕ} {In Out AdvQ AdvR : Type}
    (κ qZ : ℕ) (test : UCTest n In Out AdvQ AdvR) : Prop :=
  OracleComp.IsQueryBounded (test.env κ test.aux) qZ

/-- `Game` view of standard UC execution `exec π A`. -/
@[expose] noncomputable def ucGame {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
    (π : Protocol n In Out NetQ NetR)
    (A : ExecAdversary n In Out NetQ NetR AdvQ AdvR)
    (test : UCTest n In Out AdvQ AdvR) (κ : ℕ) : Game :=
  (exec π A test.corrupted test.env κ test.aux).eval

/-- `Game` view of standard UC execution against `dummyAdversary`. -/
@[expose] noncomputable def ucDummyGame {n : ℕ} {In Out NetQ NetR : Type}
    (π : Protocol n In Out NetQ NetR) :
    UCTest n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) → ℕ → Game :=
  ucGame π (dummyAdversary n _ _)

/-- Explicit non-polynomial absorbed-environment call budget `qA + 1 + qZ * (qA + 2)` matching
`(absorbPoly pZ pA).eval κ` (`eval_absorbPoly`). -/
@[expose] def ucAbsorbBound (qZ qA : ℕ) : ℕ :=
  qA + 1 + qZ * (qA + 2)

end Cslib.Crypto.Protocols.UC
