/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link
import CslibFrontier.Languages.Probabilistic.Iteration.Absorbing

/-!
# Output Distribution Helpers for `UC.TypedPush`

Defines `runOut`, the `PMF (Option Bool)` output distribution of `TypedPush.runFrom`, with base,
deterministic-step, timeout-monotonicity, and `(·.getD false)` lemmas.

## Main definitions and results
* `runOut`, `runOut_zero`, `runOut_succ_env`, `runOut_pure_node`, `runOut_none_of_succ`,
  `runOut_map_getD`.
-/

public section
namespace Cslib.Crypto.Protocols.UC.TypedPush

variable {Node : Type} [DecidableEq Node] {envSig : PortSig} {nodeSig : Node → PortSig}
  (S : TypedSystem envSig nodeSig)

/-- Output distribution `PMF (Option Bool)` of running `S` for `fuel` steps from `(ts, st)`. -/
noncomputable abbrev runOut (fuel : ℕ) (ts : SchedulerState envSig nodeSig)
    (st : SystemState S) : PMF (Option Bool) :=
  (runFrom S fuel ts st).eval.map (·.1.output)

/-- Zero-fuel `runOut` returns the current scheduler output deterministically. -/
theorem runOut_zero (ts : SchedulerState envSig nodeSig) (st : SystemState S) :
    runOut S 0 ts st = PMF.pure ts.output := by
  simp only [runOut, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]

/-- Deterministic environment step equation for `runOut`. -/
theorem runOut_succ_env {f : ℕ} {ts : SchedulerState envSig nodeSig} {d : EnvDelivery envSig}
    {st : SystemState S} {o : EnvOutcome envSig} {e' : S.env.State}
    (ho : ts.output = none) (ht : ts.token = .env d) (h : S.env.handle d st.env = pure (o, e')) :
    runOut S (f + 1) ts st = runOut S f (ts.stepEnv S.wiring o) { st with env := e' } := by
  simp only [runOut, runFrom_succ_env_of_pure S f ho ht h]

/-- Deterministic live-component step equation for `runOut` when no node is halted. -/
theorem runOut_pure_node (i : Node) {f : ℕ} {ts : SchedulerState envSig nodeSig}
    {inp : PortInput (nodeSig i)} {st : SystemState S} {o : PushOutcome (nodeSig i)}
    {s' : (S.comp i).State} (ho : ts.output = none) (ht : ts.token = .node i inp)
    (hh : ts.halted = ∅) (h : (S.comp i).handle inp (st.node i) = pure (o, s')) :
    runOut S (f + 1) ts st = runOut S f (ts.stepNode S.wiring i o) (st.updateNode i s') := by
  simp only [runOut, runFrom_succ_node_of_pure S f ho ht (by simp [hh]) h]

/-- If `f + 1` steps time out almost surely, so do `f` steps. -/
theorem runOut_none_of_succ {f : ℕ} {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    (h : runOut S (f + 1) ts st = PMF.pure none) : runOut S f ts st = PMF.pure none := by
  have hsub := ProbComp.eval_iterate_none_antitone (step := fun y : _ × _ => step S y.1 y.2)
    (output := fun y => y.1.output) (fun y _ hy => step_of_output_isSome S (by simp [hy]) y.2)
    (pure (ts, st)) (Nat.le_succ f)
  simp only [pure_bind, ProbComp.eval_map] at hsub
  have h1 : runOut S f ts st none = 1 := le_antisymm (PMF.coe_le_one _ _)
    ((by simp [h] : runOut S (f + 1) ts st none = 1).symm.trans_le hsub)
  exact PMF.ext fun x => by
    rcases eq_or_ne x none with rfl | hx
    · simp [h1]
    · rw [PMF.pure_apply, ite_eq_right hx, (PMF.apply_eq_zero_iff _ _).mpr]
      simpa [(PMF.apply_eq_one_iff _ _).mp h1] using hx

/-- Mapping `(·.getD false)` over a deterministic `runOut` yields a deterministic `Bool`. -/
theorem runOut_map_getD {f : ℕ} {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    {o : Option Bool} (h : runOut S f ts st = PMF.pure o) :
    (runFrom S f ts st).eval.map (fun y => y.1.output.getD false) = PMF.pure (o.getD false) := by
  simpa only [runOut, PMF.map_comp, Function.comp_def, PMF.pure_map] using
    congrArg (PMF.map fun x : Option Bool => x.getD false) h

end Cslib.Crypto.Protocols.UC.TypedPush
end
