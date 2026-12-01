/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Re-encoding oracle state that carries a redundant component

A simulating oracle often keeps a copy of data that the represented state already determines, such
as a reduction's shadow of the issuer's bookkeeping. Re-encoding its state then needs the invariant
that the copy agrees with the representation, and proving that invariant separately repeats the
case analysis of the commuting step. Instead, one step equation that tracks the represented state
together with the copy gives both: the copy stays determined by the representation on every
reachable state, and the representation commutes with the whole run.

## Main results

* `Cslib.ProbOracleComp.runWith_map_state_of_redundant`: a state representation commutes with
  `Cslib.ProbOracleComp.runWith` when one step equation tracks it together with a redundant state
  component.
-/

public section

namespace Cslib.ProbOracleComp

variable {Query α State State' Extra : Type} {spec : Query → Type}

/-- Re-encode private state carrying a redundant component `extra`, determined by the
representation on reachable states (`extra s = extra' (represent s)`). One step equation tracking
both the representation and the component yields the invariant and the commuting step at once. -/
theorem runWith_map_state_of_redundant
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (represent : State → State') (extra : State → Extra) (extra' : State' → Extra)
    (step : ∀ q s, extra s = extra' (represent s) →
      (oracle q s).map (fun (a, s') => (a, represent s', extra s')) =
        (oracle' q (represent s)).map (fun (a, t) => (a, t, extra' t)))
    (program : ProbOracleComp spec α) (s : State) (hs : extra s = extra' (represent s)) :
    (runWith oracle program s).map (fun (a, s') => (a, represent s')) =
      runWith oracle' program (represent s) := by
  refine runWith_map_state_of_invariant oracle oracle' represent
    (fun s => extra s = extra' (represent s)) (fun q s hs a s' hmem => ?_)
    (fun q s hs => ?_) program s hs
  · have hmem' := (PMF.mem_support_map_iff (fun (a, s') => (a, represent s', extra s')) _ _).2
      ⟨_, hmem, rfl⟩
    rw [step q s hs, PMF.mem_support_map_iff] at hmem'
    obtain ⟨_, _, h⟩ := hmem'
    simp only [Prod.mk.injEq] at h
    rw [← h.2.1, h.2.2]
  · have h := congrArg (PMF.map (Prod.map id Prod.fst)) (step q s hs)
    rw [PMF.map_comp, PMF.map_comp] at h
    exact h.trans (PMF.map_id _)

end Cslib.ProbOracleComp
