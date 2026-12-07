/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Potential-bounded external query accounting for stateful `OracleComp` handlers

Reusable potential induction principle
`Cslib.ProbOracleComp.isQueryBounded_run_interpret_of_potential`
bounding the total number of external queries emitted by `OracleComp.interpret` under a stateful
handler `handler` equipped with a state potential `rem : σ → ℕ`.

## Main results

* `Cslib.ProbOracleComp.isQueryBounded_run_interpret_of_potential`: any stateful handler whose
  per-step external queries are paid for by a drop in `rem : σ → ℕ` produces a `rem s`-query-bounded
  execution from initial state `s`.
-/

public section

namespace Cslib.ProbOracleComp

open Cslib

/-- Any stateful handler that preserves a state potential `rem : σ → ℕ` at each step (charging any
external queries emitted by `handler q s` against the drop in `rem`) yields a `rem s`-query-bounded
execution on every `ProbOracleComp`. -/
theorem isQueryBounded_run_interpret_of_potential {Query Query' α σ : Type}
    {spec : Query → Type} {spec' : Query' → Type}
    {handler : (q : Query) → StateT σ (ProbOracleComp spec') (spec q)}
    (rem : σ → ℕ)
    (hstep : ∀ {γ : Type} (q : Query) (s : σ) (k : spec q × σ → ProbOracleComp spec' γ),
      (∀ res, (k res).IsQueryBounded (rem res.2)) →
      ((handler q s) >>= k).IsQueryBounded (rem s))
    (prog : ProbOracleComp spec α) (s : σ) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        handler)
      prog).run s).IsQueryBounded (rem s) := by
  induction prog generalizing s with
  | pure a => exact .pure (a, s) (rem s)
  | liftBind q cont ih =>
    cases q with
    | inl m =>
      change (ProbOracleComp.sample (ProbComp.unifFin m) >>= fun a =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            handler) (cont a)).run s).IsQueryBounded (rem s)
      refine ((IsQueryBounded.sample (ProbComp.unifFin m)).bind fun a =>
        ih a s).mono (Nat.zero_add _).le
    | inr req =>
      exact hstep req s
        (fun res => (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            handler) (cont res.1)).run res.2)
        (fun res => ih res.1 res.2)

end Cslib.ProbOracleComp
