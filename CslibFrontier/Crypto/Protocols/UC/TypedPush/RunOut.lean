/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Link

/-!
# Output Distribution Helpers for `UC.TypedPush`

## Main definitions
* `runOut`: output distribution `PMF (Option Bool)` of `TypedPush.runFrom`.

## Main results
* `runOut_eq_pure_none_of_le`: if `f₂` steps time out almost surely, so do `f₁ ≤ f₂` steps.

## Interface lemmas
* `runOut_zero`, `runOut_succ_env`, `runOut_pure_node`.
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

/-- Deterministic live-component step equation for `runOut` when node `i` is not halted. -/
theorem runOut_pure_node (i : Node) {f : ℕ} {ts : SchedulerState envSig nodeSig}
    {inp : PortInput (nodeSig i)} {st : SystemState S} {o : PushOutcome (nodeSig i)}
    {s' : (S.comp i).State} (ho : ts.output = none) (ht : ts.token = .node i inp)
    (hh : i ∉ ts.halted) (h : (S.comp i).handle inp (st.node i) = pure (o, s')) :
    runOut S (f + 1) ts st = runOut S f (ts.stepNode S.wiring i o) (st.updateNode i s') := by
  simp only [runOut, runFrom_succ_node_of_pure S f ho ht hh h]

/-- If `f₂` steps time out almost surely, so do `f₁ ≤ f₂` steps. -/
theorem runOut_eq_pure_none_of_le {f₁ f₂ : ℕ} (hle : f₁ ≤ f₂)
    {ts : SchedulerState envSig nodeSig} {st : SystemState S}
    (h : runOut S f₂ ts st = PMF.pure none) : runOut S f₁ ts st = PMF.pure none := by
  have hsome b : runOut S f₁ ts st (some b) = 0 :=
    le_antisymm ((eval_runFrom_some_mono S hle ts st b).trans (by simp [h])) zero_le
  ext (_ | b)
  · have hs := (runOut S f₁ ts st).tsum_coe
    rw [tsum_fintype, Fintype.sum_option] at hs
    simpa [hsome] using hs
  · simp [hsome]

end Cslib.Crypto.Protocols.UC.TypedPush
end
