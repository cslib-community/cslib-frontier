/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Output-marginal and handler-projection combinators for stateful simulation

Library infrastructure (no cited result): collects recurring output-marginal and composed-handler
corollaries of `CslibFrontier.Languages.Probabilistic.Oracle.Simulation` that avoid boilerplate
`congrArg (PMF.map Prod.fst)`, dummy `Unit`-state oracles, and intermediate joint-state tuple
reassociations (`((a, s), e) ↦ (a, s, e)`):

* **Output marginals:** invariant-free output-law projections (`runWith_map_fst_of_represent`,
  `runWith_map_fst_simulation`) complementing `runWith_map_fst_of_invariant` and
  `runWith_map_fst_simulation_of_invariant`, plus `runWith_map_fst_of_reply` for stateful oracles
  whose per-query reply marginal is independent of state.
* **Downward handler projection:** `runWith_run_interpret_map_state` and
  `runWith_run_interpret_map_state_of_invariant`, projecting a stateful handler run against an
  outer oracle directly onto a target stateful oracle via `represent : Hidden → External → State'`
  (the downward counterpart to `Cslib.ProbOracleComp.runWith_run_interpret_map` in
  `CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler`).

## Main results

* `Cslib.ProbOracleComp.runWith_map_fst_of_represent`: invariant-free output marginal of
  `runWith_map_state`.
* `Cslib.ProbOracleComp.runWith_map_fst_simulation`: invariant-free output marginal of
  `runWith_simulation`.
* `Cslib.ProbOracleComp.runWith_map_fst_of_reply`: output marginal of a stateful oracle whose reply
  distribution does not depend on state.
* `Cslib.ProbOracleComp.runWith_run_interpret_map_state_of_invariant`: invariant-guarded downward
  state representation of a stateful handler run against an outer oracle.
* `Cslib.ProbOracleComp.runWith_run_interpret_map_state`: invariant-free downward state
  representation of a stateful handler run against an outer oracle.
-/

public section

namespace Cslib.ProbOracleComp

open OracleComp (sumHandler)

variable {Query α State State' : Type} {spec : Query → Type}

/-- Output marginal of `runWith_map_state`: if a state representation commutes with external calls,
then the two `runWith` runs have the same output distribution. -/
theorem runWith_map_fst_of_represent
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (represent : State → State')
    (step : ∀ q s, (oracle q s).map (fun (a, s') => (a, represent s')) =
      oracle' q (represent s))
    (program : ProbOracleComp spec α) (s : State) :
    (runWith oracle program s).map Prod.fst =
      (runWith oracle' program (represent s)).map Prod.fst :=
  runWith_map_fst_of_invariant oracle oracle' represent (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q state _ => step q state) program s trivial

/-- Output-marginal corollary of `runWith_simulation`: if a probabilistic state relation commutes
with external calls, then the output distribution of `runWith oracle` is the `relate`-mixture of
the output distributions of `runWith oracle'`. -/
theorem runWith_map_fst_simulation
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (relate : State → PMF State')
    (step : ∀ q s, (oracle q s).bind (fun (a, s') => (relate s').map (a, ·)) =
      (relate s).bind (oracle' q))
    (program : ProbOracleComp spec α) (s : State) :
    (runWith oracle program s).map Prod.fst =
      (relate s).bind fun s' => (runWith oracle' program s').map Prod.fst :=
  runWith_map_fst_simulation_of_invariant oracle oracle' relate (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q state _ => step q state) program s trivial

/-- Output marginal of a stateful oracle whose reply distribution does not depend on its state:
if `(oracle q s).map Prod.fst = reply q` for every query `q` and state `s`, then the output
distribution of `runWith oracle program s` evaluates `program` directly against `reply`. -/
theorem runWith_map_fst_of_reply
    (oracle : (q : Query) → StateT State PMF (spec q))
    (reply : (q : Query) → PMF (spec q))
    (hreply : ∀ q s, (oracle q s).map Prod.fst = reply q)
    (program : ProbOracleComp spec α) (s : State) :
    (runWith oracle program s).map Prod.fst =
      OracleComp.evalWith (sumHandler ProbComp.unifOracle reply) program := by
  have h := runWith_map_fst_of_represent oracle (fun q (u : Unit) => (reply q).map (·, u))
    (fun _ => ()) (fun q s => by rw [← hreply q s, PMF.map_comp]; rfl) program s
  rw [runWith_readOnly, PMF.map_comp] at h
  exact h.trans (PMF.map_id _)

/-- Invariant-guarded downward state representation of a stateful handler `inner` run against an
outer oracle `oOuter`: if supported calls preserve `invariant` and project via `represent` onto
`oTarget`, then the whole composed run projects onto `runWith oTarget`. -/
theorem runWith_run_interpret_map_state_of_invariant {Query' Hidden External : Type}
    {spec' : Query' → Type}
    (inner : (q : Query) → StateT Hidden (ProbOracleComp spec') (spec q))
    (oOuter : (q : Query') → StateT External PMF (spec' q))
    (oTarget : (q : Query) → StateT State' PMF (spec q))
    (represent : Hidden → External → State')
    (invariant : Hidden → External → Prop)
    (preserve : ∀ q s e, invariant s e → ∀ a s' e',
      ((a, s'), e') ∈ (runWith oOuter ((inner q).run s) e).support → invariant s' e')
    (step : ∀ q s e, invariant s e →
      (runWith oOuter ((inner q).run s) e).map (fun ((a, s'), e') => (a, represent s' e')) =
        oTarget q (represent s e))
    (program : ProbOracleComp spec α) (hidden : Hidden) (external : External)
    (hinv : invariant hidden external) :
    (runWith oOuter ((OracleComp.interpret
      (sumHandler (fun n => StateT.lift (sample (ProbComp.unifFin n))) inner)
      program).run hidden) external).map
        (fun ((a, s'), e') => (a, represent s' e')) =
      runWith oTarget program (represent hidden external) := by
  rw [runWith_run_interpret, PMF.map_comp]
  refine runWith_map_state_of_invariant _ oTarget (fun st => represent st.1 st.2)
    (fun st => invariant st.1 st.2) (fun q st hs a st' hmem => ?_)
    (fun q st hs => ?_) program (hidden, external) hinv
  · rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨⟨a', s'⟩, e'⟩, hsupp, heq⟩
    cases heq
    exact preserve q st.1 st.2 hs a s' e' hsupp
  · rw [PMF.map_comp]
    exact step q st.1 st.2 hs

/-- Invariant-free downward state representation of a stateful handler `inner` run against an outer
oracle `oOuter`: if each call projects via `represent` onto `oTarget`, then the whole composed run
projects onto `runWith oTarget`. -/
theorem runWith_run_interpret_map_state {Query' Hidden External : Type}
    {spec' : Query' → Type}
    (inner : (q : Query) → StateT Hidden (ProbOracleComp spec') (spec q))
    (oOuter : (q : Query') → StateT External PMF (spec' q))
    (oTarget : (q : Query) → StateT State' PMF (spec q))
    (represent : Hidden → External → State')
    (step : ∀ q s e,
      (runWith oOuter ((inner q).run s) e).map (fun ((a, s'), e') => (a, represent s' e')) =
        oTarget q (represent s e))
    (program : ProbOracleComp spec α) (hidden : Hidden) (external : External) :
    (runWith oOuter ((OracleComp.interpret
      (sumHandler (fun n => StateT.lift (sample (ProbComp.unifFin n))) inner)
      program).run hidden) external).map
        (fun ((a, s'), e') => (a, represent s' e')) =
      runWith oTarget program (represent hidden external) :=
  runWith_run_interpret_map_state_of_invariant inner oOuter oTarget represent
    (fun _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun q s e _ => step q s e)
    program hidden external trivial

end Cslib.ProbOracleComp
