/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveToStaticSeparation
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Adaptive.ToStatic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.TypedPush.ComponentSim
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Static-vs-Adaptive Separations and Exact `9`-Step Threshold in `UC.TypedPush`

Companion to `CslibFrontier/Crypto/Protocols/UC/TypedPush/Adaptive/ToStatic.lean`, lifting the
`2`-party `Unit`-view `.erasing` `= 1` separation (`UC.adaptLeakReal` vs. `UC.adaptLeakIdeal`)
and the `1`-party `Bool`-view `.erasing` `1 / 2` separation (`UC.staticVsAdaptReal` vs.
`UC.staticVsAdaptIdeal`) into `adaptiveTypedPushSystem` and `ucTypedPushSystem`.

## Model and scope

All results are original library infrastructure (no cited theorem) in the statistical,
unbounded-local-computation, call-bounded, fixed-`n`-party, single-token push runtime and the
snapshot adaptive-corruption model of `UC.Adaptive` (wrapper-only embedded pull components, not
Canetti's PPT ITM UC model of [Canetti2020] and not native-push realizations). The `2`-party
`Unit`-view `.erasing` `= 1` separation witness relies on shared protocol state updated by
`onCorrupt` when party `0` is corrupted and read by honest party `1`; isolated per-party local
states are not covered by that witness.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_static_adaptLeak_eq`,
  `eval_run_ucTypedPushSystem_adaptLeak_eq`: unconditional all-fuel `0`-error static `Option Bool`
  equality (including timeout mass at `none`), reusing `StaticBridge` on the plain-UC side.
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_adaptiveTypedPushSystem_adaptLeak_real`: exact
  `9`-step real execution threshold (timeout `none` below `9`, `some true` from `9` onward).
* `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_adaptiveTypedPushSystem_adaptLeak_ideal`:
  constant `false` output against every unbounded simulator `S` and every ideal fuel `fuel₂`.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPush_adaptLeak_advantage_eq_one`,
  `ucTypedPush_static_and_not_adaptive_adaptLeak`: `= 1` adaptive separation against every
  unbounded simulator `S` and every ideal fuel `fuel₂` at `9 ≤ fuel₁`, paired with all-fuel
  `0`-error static `ucTypedPushGame` indistinguishability.
* `Cslib.Crypto.Protocols.UC.TypedPush.adaptiveTypedPush_sepAdapt_advantage_eq_half`: exact
  `1 / 2` separation on `UC.staticVsAdaptReal` vs. `UC.staticVsAdaptIdeal` with separated fuels.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4.4 and 7.1–7.2:
  background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open Cslib.Crypto.Game.PRHL
open scoped NNReal

section Separations

private def adaptLeakStaticSim {AdvQ AdvR : Type}
    (A : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Unit Bool AdvQ AdvR) (κ : ℕ) :
    ComponentSim (adaptiveTypedPushSystem .static UC.adaptLeakReal A Z κ)
      (adaptiveTypedPushSystem .static UC.adaptLeakIdeal A Z κ) := by
  have htok : ∀ x, TokenRel (eSig₁ := adaptiveEnvSig 2 Unit Bool AdvQ AdvR)
      (nSig₁ := adaptiveNodeSig 2 Unit Bool Unit Unit Unit AdvQ AdvR)
      Eq (fun _ => Eq) x x := fun | .env _ => .env rfl | .node _ _ => .node rfl
  exact {
    RelDelivery := Eq
    RelInput := fun _ => Eq
    RelEnv := Eq
    RelNode
      | .adv => Eq
      | .proto => fun r₁ r₂ => r₁.corrupted = r₂.corrupted ∧ r₁.inner.2 = false
    start_rel := fun _ => rfl
    resume_rel := rfl
    env_init := rhl_pure rfl
    node_init
      | .adv => rhl_refl _ fun _ _ => rfl
      | .proto => by
        simp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
          UC.adaptiveRouter, UC.adaptLeakReal, UC.adaptLeakIdeal,
          UC.AdaptiveProtocol.applyInitialCorruptions, List.finRange_succ, List.finRange_zero,
          List.foldl_cons, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
        exact rhl_pure ⟨rfl, by simp⟩
    env_handle := fun hd hs => by
      subst hd; subst hs
      exact rhl_refl _ fun ⟨o, _⟩ _ => ⟨by cases o <;> [exact htok _; exact rfl], rfl⟩
    node_handle := by
      rintro (_ | _) ⟨p, m⟩ _ s₁ s₂ hx hs
      · subst hx; subst hs
        exact rhl_refl _ fun ⟨o, _⟩ _ =>
          ⟨by cases o <;> [exact htok _; exact trivial; exact trivial], rfl⟩
      · subst hx
        obtain ⟨hC, hl⟩ := hs
        rcases s₁ with ⟨⟨act0, leaked⟩, C₁, tr₁⟩
        dsimp only at hC hl; subst hC; subst hl
        cases p with
        | partyQuery =>
          cases m with
          | party i u =>
            dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
              adaptiveClosedProtoComp, UC.adaptiveRouter, UC.adaptLeakReal, UC.adaptLeakIdeal,
              UC.AdaptiveProtocol.recordSnapshot, StateT.run]
            by_cases hi : i ∈ s₂.corrupted <;> fin_cases i <;>
              simp only [hi, ite_true, ite_false] <;> exact rhl_pure ⟨htok _, rfl, rfl⟩
          | status =>
            exact rhl_pure ⟨htok _, rfl, rfl⟩
        | netQuery =>
          cases m with
          | party i u =>
            dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
              adaptiveClosedProtoComp, UC.adaptiveRouter, UC.adaptLeakReal, UC.adaptLeakIdeal,
              UC.AdaptiveProtocol.recordSnapshot, StateT.run]
            by_cases hi : i ∈ s₂.corrupted <;> fin_cases i <;>
              simp only [hi, ite_true, ite_false] <;> exact rhl_pure ⟨htok _, rfl, rfl⟩
          | corrupt i =>
            dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp,
              adaptiveClosedProtoComp, UC.adaptiveRouter, UC.adaptLeakReal, UC.adaptLeakIdeal,
              UC.AdaptiveProtocol.corruptionReport, StateT.run]
            by_cases hi : i ∈ s₂.corrupted <;> simp only [hi, ite_true, ite_false] <;>
              exact rhl_pure ⟨htok _, rfl, rfl⟩
          | net u =>
            exact rhl_pure ⟨htok _, rfl, rfl⟩ }

/-- Unconditional all-fuel `0`-error static `Option Bool` equality between `UC.adaptLeakReal` and
`UC.adaptLeakIdeal` in `adaptiveTypedPushSystem .static` (including timeout mass at `none`). -/
theorem eval_run_adaptiveTypedPushSystem_static_adaptLeak_eq {AdvQ AdvR : Type}
    (A : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit AdvQ AdvR)
    (Z : UC.AdaptiveEnvironment 2 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem .static UC.adaptLeakReal A Z κ) z fuel).eval =
      (run (adaptiveTypedPushSystem .static UC.adaptLeakIdeal A Z κ) z fuel).eval :=
  eval_run_eq_of_componentSim (adaptLeakStaticSim A Z κ) z fuel

/-- Unconditional all-fuel `0`-error static `Option Bool` equality between
`UC.adaptLeakReal.toStatic` and `UC.adaptLeakIdeal.toStatic` in `ucTypedPushSystem` (reusing
`StaticBridge.eval_run_adaptiveTypedPushSystem_ofStatic`). -/
theorem eval_run_ucTypedPushSystem_adaptLeak_eq {AdvQ AdvR : Type}
    (A : UC.ExecAdversary 2 Unit Bool Unit Unit AdvQ AdvR) (C : ℕ → Finset (Fin 2))
    (Z : UC.Environment 2 Unit Bool AdvQ AdvR) (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (ucTypedPushSystem UC.adaptLeakReal.toStatic A (C κ) Z κ) z fuel).eval =
      (run (ucTypedPushSystem UC.adaptLeakIdeal.toStatic A (C κ) Z κ) z fuel).eval := by
  rw [← eval_run_adaptiveTypedPushSystem_ofStatic .static UC.adaptLeakReal A C Z κ z fuel,
    ← eval_run_adaptiveTypedPushSystem_ofStatic .static UC.adaptLeakIdeal A C Z κ z fuel]
  exact eval_run_adaptiveTypedPushSystem_static_adaptLeak_eq _ _ κ z fuel

/-! ### Exact `9`-step real execution of `UC.adaptLeakReal` -/

private abbrev adaptLeakD :=
  UC.adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
    (fun _ => ∅) Unit Unit

private abbrev adaptLeakSysR (κ : ℕ) :=
  adaptiveTypedPushSystem .adaptive UC.adaptLeakReal adaptLeakD UC.adaptLeakEnv κ

private def adaptLeakCont1 :
    Unit → ProbOracleComp (UC.adaptiveExecSpec 2 Unit Bool
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit)) Bool :=
  fun _ =>
    ProbOracleComp.query (spec := UC.adaptiveExecSpec 2 Unit Bool _ _)
      (.inr (.corrupt 0)) >>= fun _ =>
    ProbOracleComp.query (spec := UC.adaptiveExecSpec 2 Unit Bool _ _)
      (.inl (.party 1 ())) >>= fun (out : Option Bool) => pure (out == some true)

private def adaptLeakCont2 :
    UC.AdaptiveNetR Bool Unit Unit → ProbOracleComp (UC.adaptiveExecSpec 2 Unit Bool
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit)) Bool :=
  fun _ =>
    ProbOracleComp.query (spec := UC.adaptiveExecSpec 2 Unit Bool _ _)
      (.inl (.party 1 ())) >>= fun (out : Option Bool) => pure (out == some true)

private def adaptLeakCont3 :
    Option Bool → ProbOracleComp (UC.adaptiveExecSpec 2 Unit Bool
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit)) Bool :=
  fun out => pure (out == some true)

private theorem runFrom_adaptLeak_step_env {κ : ℕ} {f : ℕ}
    {ts : SchedulerState (adaptiveEnvSig 2 Unit Bool _ _) (adaptiveNodeSig 2 Unit Bool _ _ _ _ _)}
    {st : SystemState (adaptLeakSysR κ)} {d o e'}
    (ho : ts.output = none) (ht : ts.token = .env d)
    (hh : (adaptiveEnvComp UC.adaptLeakEnv κ).handle d st.env = pure (o, e')) :
    runFrom (adaptLeakSysR κ) (f + 1) ts st =
      runFrom (adaptLeakSysR κ) f (ts.stepEnv (adaptLeakSysR κ).wiring o)
        ⟨e', st.node⟩ := by
  rw [runFrom_succ]
  rw [show step (adaptLeakSysR κ) ts st =
      (fun (x : EnvOutcome _ × _) => (ts.stepEnv (adaptLeakSysR κ).wiring x.1, ⟨x.2, st.node⟩)) <$>
        (adaptiveEnvComp UC.adaptLeakEnv κ).handle d st.env by
    simp only [step, ho, ht, bind_pure_comp]; rfl]
  rw [hh, map_pure, pure_bind]

private theorem runFrom_adaptLeak_step_node {κ : ℕ} {f : ℕ} {i : PushRole} {inp o s'}
    {ts : SchedulerState (adaptiveEnvSig 2 Unit Bool _ _) (adaptiveNodeSig 2 Unit Bool _ _ _ _ _)}
    {st : SystemState (adaptLeakSysR κ)}
    (ho : ts.output = none) (ht : ts.token = .node i inp) (hh : i ∉ ts.halted)
    (hs : ((adaptLeakSysR κ).comp i).handle inp (st.node i) = pure (o, s')) :
    runFrom (adaptLeakSysR κ) (f + 1) ts st =
      runFrom (adaptLeakSysR κ) f (ts.stepNode (adaptLeakSysR κ).wiring i o)
        (st.updateNode i s') := by
  rw [runFrom_succ]
  rw [show step (adaptLeakSysR κ) ts st =
      (fun (x : PushOutcome _ × _) =>
        (ts.stepNode (adaptLeakSysR κ).wiring i x.1, st.updateNode i x.2)) <$>
        ((adaptLeakSysR κ).comp i).handle inp (st.node i) by
    simp only [step, ho, ht, ite_eq_right hh, bind_pure_comp]]
  rw [hs, map_pure, pure_bind]

private theorem runFrom_adaptLeak_real_tail (κ f : ℕ) (ts : SchedulerState _ _)
    (ho : ts.output = none)
    (ht : ts.token = .node .proto ⟨PushProtoIn.partyQuery, UC.AdaptivePartyQ.party 1 ()⟩)
    (hh : ts.halted = ∅) :
    let sP₂ : (adaptiveProtoComp .adaptive UC.adaptLeakReal κ ∅).State :=
      ⟨(true, true), {0}, fun _ => [(), ()]⟩
    ((fun x => x.1.output) <$> runFrom (adaptLeakSysR κ) f ts
      (SystemState.mk (S := adaptLeakSysR κ) (some ⟨.inl (.party 1 ()), adaptLeakCont3⟩)
        (fun i => PushRole.casesOn i (AdaptiveAdvState.idle PUnit.unit) sP₂))).eval =
      PMF.pure (if 2 ≤ f then some true else none) := by
  intro sP₂
  let sP₃ : (adaptiveProtoComp .adaptive UC.adaptLeakReal κ ∅).State :=
    ⟨(true, true), {0}, fun _ => [(), (), ()]⟩
  let mkSt := fun e a p => SystemState.mk (S := adaptLeakSysR κ) e
    (fun i => PushRole.casesOn i a p)
  have h8 : ∀ f', runFrom (adaptLeakSysR κ) (f' + 1) ts
      (mkSt (some ⟨.inl (.party 1 ()), adaptLeakCont3⟩) (.idle ()) sP₂) =
      runFrom (adaptLeakSysR κ) f'
        (ts.stepNode (adaptLeakSysR κ).wiring .proto (.emit .partyReply (.party (some true))))
        (mkSt (some ⟨.inl (.party 1 ()), adaptLeakCont3⟩) (.idle ()) sP₃) := fun _ =>
    (runFrom_adaptLeak_step_node (i := .proto)
      (o := .emit .partyReply (.party (some true))) (s' := sP₃)
      ho ht (by simp [hh]) rfl).trans
      (congrArg (runFrom (adaptLeakSysR κ) _ _)
        (congrArg (SystemState.mk _) (funext fun i => by cases i <;> rfl)))
  have h9 : ∀ f' ts', ts'.output = none →
      ts'.token = .env (.deliver ⟨.partyReply, .party (some true)⟩) →
      runFrom (adaptLeakSysR κ) (f' + 1) ts'
        (mkSt (some ⟨.inl (.party 1 ()), adaptLeakCont3⟩) (.idle ()) sP₃) =
      runFrom (adaptLeakSysR κ) f' (ts'.stepEnv (adaptLeakSysR κ).wiring (.decide true))
        (mkSt none (.idle ()) sP₃) := fun _ _ ho' ht' =>
    runFrom_adaptLeak_step_env ho' ht' rfl
  have hterm : ∀ f' ts' st, ts'.output = some true →
      runFrom (adaptLeakSysR κ) f' ts' st = pure (ts', st) := by
    intro f'
    induction f' with
    | zero => exact fun _ _ _ => rfl
    | succ f' ih =>
      intro ts' st ho'
      rw [runFrom_succ, show step (adaptLeakSysR κ) ts' st = pure (ts', st) by
        simp only [step, ho'], pure_bind]
      exact ih ts' st ho'
  match f with
  | 0 => simp [runFrom_zero, ho, ProbComp.eval_pure]
  | 1 => rw [h8 0]; simp [runFrom_zero, typed_push_simps, ho, ProbComp.eval_pure]
  | f' + 2 =>
    rw [h8 (f' + 1), h9 f' _ (by simp [typed_push_simps, ho]) rfl,
      hterm f' _ _ (by simp [typed_push_simps])]
    simp [typed_push_simps, ProbComp.eval_pure]

private theorem runFrom_adaptLeak_real_mid (κ f : ℕ) (ts : SchedulerState _ _)
    (ho : ts.output = none)
    (ht : ts.token = .node .adv ⟨PushAdvIn.advQuery, UC.AdaptiveNetQ.corrupt 0⟩)
    (hh : ts.halted = ∅) :
    let sP₁ : (adaptiveProtoComp .adaptive UC.adaptLeakReal κ ∅).State :=
      ⟨(true, false), ∅, fun _ => [(), ()]⟩
    ((fun x => x.1.output) <$> runFrom (adaptLeakSysR κ) f ts
      (SystemState.mk (S := adaptLeakSysR κ) (some ⟨.inr (.corrupt 0), adaptLeakCont2⟩)
        (fun i => PushRole.casesOn i (AdaptiveAdvState.idle PUnit.unit) sP₁))).eval =
      PMF.pure (if 6 ≤ f then some true else none) := by
  intro sP₁
  let sP₂ : (adaptiveProtoComp .adaptive UC.adaptLeakReal κ ∅).State :=
    ⟨(true, true), {0}, fun _ => [(), ()]⟩
  let mkSt := fun e a p => SystemState.mk (S := adaptLeakSysR κ) e
    (fun i => PushRole.casesOn i a p)
  have sn : ∀ {i} {inp} {o} {f'} {ts'} {e a p s' a' p'},
      ts'.output = none → ts'.token = .node i inp → ts'.halted = ∅ →
      ((adaptLeakSysR κ).comp i).handle inp (PushRole.casesOn i a p) = pure (o, s') →
      (mkSt e a p).updateNode i s' = mkSt e a' p' →
      runFrom (adaptLeakSysR κ) (f' + 1) ts' (mkSt e a p) =
        runFrom (adaptLeakSysR κ) f' (ts'.stepNode (adaptLeakSysR κ).wiring i o) (mkSt e a' p') :=
    fun ho' ht' hh' h hu => (runFrom_adaptLeak_step_node ho' ht' (by simp [hh']) h).trans
      (congrArg (runFrom (adaptLeakSysR κ) _ _) hu)
  have h4 := fun f' => sn (i := .adv) (o := .emit .netQuery (.corrupt 0))
    (e := some ⟨.inr (.corrupt 0), adaptLeakCont2⟩) (a := .idle ()) (p := sP₁)
    (s' := .waiting fun r => pure (r, ())) (a' := .waiting fun r => pure (r, ())) (p' := sP₁)
    ho ht hh rfl (congrArg (SystemState.mk _) (funext fun j => by cases j <;> rfl)) (f' := f')
  have h5 := fun f' (ts' : SchedulerState _ _) ho' ht' hh' => sn (i := .proto)
    (ts' := ts') (inp := ⟨PushProtoIn.netQuery, UC.AdaptiveNetQ.corrupt 0⟩)
    (e := some ⟨.inr (.corrupt 0), adaptLeakCont2⟩)
    (a := .waiting fun r => pure (r, ())) (p := sP₁)
    (o := .emit .netReply (.corrupt (some ⟨(), none⟩))) (s' := sP₂)
    (a' := .waiting fun r => pure (r, ())) (p' := sP₂)
    ho' ht' hh' rfl (congrArg (SystemState.mk _) (funext fun j => by cases j <;> rfl)) (f' := f')
  have h6 := fun f' (ts' : SchedulerState _ _) ho' ht' hh' => sn (i := .adv)
    (ts' := ts') (inp := ⟨PushAdvIn.netReply, UC.AdaptiveNetR.corrupt (some ⟨(), none⟩)⟩)
    (e := some ⟨.inr (.corrupt 0), adaptLeakCont2⟩)
    (a := .waiting fun r => pure (r, ())) (p := sP₂)
    (o := .emit .advReply (.corrupt (some ⟨(), none⟩))) (s' := .idle ())
    (a' := .idle ()) (p' := sP₂)
    ho' ht' hh' rfl (congrArg (SystemState.mk _) (funext fun j => by cases j <;> rfl)) (f' := f')
  have h7 : ∀ f' ts', ts'.output = none →
      ts'.token = .env (.deliver ⟨.advReply, .corrupt (some ⟨(), none⟩)⟩) →
      runFrom (adaptLeakSysR κ) (f' + 1) ts'
        (mkSt (some ⟨.inr (.corrupt 0), adaptLeakCont2⟩) (.idle ()) sP₂) =
      runFrom (adaptLeakSysR κ) f'
        (ts'.stepEnv (adaptLeakSysR κ).wiring (.emit .partyQuery (.party 1 ())))
        (mkSt (some ⟨.inl (.party 1 ()), adaptLeakCont3⟩) (.idle ()) sP₂) := fun _ _ ho' ht' =>
    runFrom_adaptLeak_step_env ho' ht' rfl
  match f with
  | 0 => simp [runFrom_zero, ho, ProbComp.eval_pure]
  | 1 => rw [h4 0]; simp [runFrom_zero, typed_push_simps, ho, ProbComp.eval_pure]
  | 2 => rw [h4 1, h5 0 _ (by simp [typed_push_simps, ho]) rfl (by simp [typed_push_simps, hh])]
         simp [runFrom_zero, typed_push_simps, ho, ProbComp.eval_pure]
  | 3 => rw [h4 2, h5 1 _ (by simp [typed_push_simps, ho]) rfl (by simp [typed_push_simps, hh]),
           h6 0 _ (by simp [typed_push_simps, ho]) rfl (by simp [typed_push_simps, hh])]
         simp [runFrom_zero, typed_push_simps, ho, ProbComp.eval_pure]
  | f' + 4 =>
    rw [h4 (f' + 3),
      h5 (f' + 2) _ (by simp [typed_push_simps, ho]) rfl (by simp [typed_push_simps, hh]),
      h6 (f' + 1) _ (by simp [typed_push_simps, ho]) rfl (by simp [typed_push_simps, hh]),
      h7 f' _ (by simp [typed_push_simps, ho]) rfl]
    simp only [show (6 ≤ f' + 4) ↔ (2 ≤ f') by omega]
    exact runFrom_adaptLeak_real_tail κ f' _ (by simp [typed_push_simps, ho])
      rfl (by simp [typed_push_simps, hh])

private theorem runFrom_adaptLeak_real_eq (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    let sP₀ : (adaptiveProtoComp .adaptive UC.adaptLeakReal κ ∅).State :=
      ⟨(false, false), ∅, fun _ => [()]⟩
    ((fun x => x.1.output) <$> runFrom (adaptLeakSysR κ) fuel (SchedulerState.initial z)
      ⟨none, fun i => PushRole.casesOn i (AdaptiveAdvState.idle PUnit.unit) sP₀⟩).eval =
      PMF.pure (if 9 ≤ fuel then some true else none) := by
  intro sP₀
  let sP₁ : (adaptiveProtoComp .adaptive UC.adaptLeakReal κ ∅).State :=
    ⟨(true, false), ∅, fun _ => [(), ()]⟩
  let mkSt := fun e a p => SystemState.mk (S := adaptLeakSysR κ) e
    (fun i => PushRole.casesOn i a p)
  have h1 : ∀ f, runFrom (adaptLeakSysR κ) (f + 1) (SchedulerState.initial z)
      (mkSt none (.idle ()) sP₀) = runFrom (adaptLeakSysR κ) f _
      (mkSt (some ⟨.inl (.party 0 ()), fun _ => adaptLeakCont1 ()⟩) (.idle ()) sP₀) := fun _ =>
    runFrom_adaptLeak_step_env rfl rfl rfl
  have h2 : ∀ f, runFrom (adaptLeakSysR κ) (f + 1)
      ((SchedulerState.initial z).stepEnv (adaptLeakSysR κ).wiring
        (.emit .partyQuery (.party 0 ())))
      (mkSt (some ⟨.inl (.party 0 ()), fun _ => adaptLeakCont1 ()⟩) (.idle ()) sP₀) =
      runFrom (adaptLeakSysR κ) f
        (((SchedulerState.initial z).stepEnv (adaptLeakSysR κ).wiring
          (.emit .partyQuery (.party 0 ()))).stepNode (adaptLeakSysR κ).wiring .proto
            (.emit .partyReply (.party none)))
        (mkSt (some ⟨.inl (.party 0 ()), fun _ => adaptLeakCont1 ()⟩) (.idle ()) sP₁) := fun _ =>
    (runFrom_adaptLeak_step_node (i := .proto)
      (o := .emit .partyReply (.party none)) (s' := sP₁) rfl rfl (Finset.notMem_empty _) rfl).trans
      (congrArg (runFrom (adaptLeakSysR κ) _ _)
        (congrArg (SystemState.mk _) (funext fun i => by cases i <;> rfl)))
  have h3 : ∀ f ts, ts.output = none → ts.token = .env (.deliver ⟨.partyReply, .party none⟩) →
      runFrom (adaptLeakSysR κ) (f + 1) ts
        (mkSt (some ⟨.inl (.party 0 ()), fun _ => adaptLeakCont1 ()⟩) (.idle ()) sP₁) =
      runFrom (adaptLeakSysR κ) f (ts.stepEnv _ (.emit .advQuery (.corrupt 0)))
        (mkSt (some ⟨.inr (.corrupt 0), adaptLeakCont2⟩) (.idle ()) sP₁) := fun _ _ ho ht =>
    runFrom_adaptLeak_step_env ho ht rfl
  match fuel with
  | 0 => simp [runFrom_zero, SchedulerState.initial, ProbComp.eval_pure]
  | 1 => rw [h1 0]; simp [runFrom_zero, SchedulerState.initial, typed_push_simps,
      ProbComp.eval_pure]
  | 2 => rw [h1 1, h2 0]; simp [runFrom_zero, SchedulerState.initial, typed_push_simps,
      ProbComp.eval_pure]
  | f' + 3 =>
    rw [h1 (f' + 2), h2 (f' + 1), h3 f' _ rfl rfl]
    simp only [show (9 ≤ f' + 3) ↔ (6 ≤ f') by omega]
    exact runFrom_adaptLeak_real_mid κ f' _ rfl rfl
      (by simp [SchedulerState.initial, typed_push_simps])

/-- **Exact `9`-step threshold on `UC.adaptLeakReal`:** against `UC.adaptLeakEnv` and the dummy
adversary starting from `∅`, `adaptiveTypedPushSystem .adaptive` times out with probability `1`
for every `fuel < 9` and outputs `some true` with probability `1` for every `9 ≤ fuel` (sharper than
`ucPullBridgeFuel 3 1 = 13`). -/
theorem eval_run_adaptiveTypedPushSystem_adaptLeak_real (κ : ℕ) (z : List Bool) (fuel : ℕ) :
    (run (adaptiveTypedPushSystem .adaptive UC.adaptLeakReal
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv κ) z fuel).eval =
      PMF.pure (if 9 ≤ fuel then some true else none) := by
  have hinit : (initSystem (adaptLeakSysR κ)).eval =
      PMF.pure (SystemState.mk none fun i =>
        PushRole.casesOn i (AdaptiveAdvState.idle PUnit.unit)
          (UC.AdaptiveRouterState.mk (false, false) ∅ fun _ => [()])) := by
    rw [eval_init_adaptiveTypedPushSystem]
    simp only [adaptLeakD, UC.adaptiveDummyAdversary, Machine.id, UC.adaptiveRouter,
      UC.adaptLeakReal, UC.AdaptiveProtocol.applyInitialCorruptions, List.finRange_succ,
      List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map,
      Finset.notMem_empty, ite_false]
    rfl
  rw [eval_run, hinit, PMF.pure_bind, ← ProbComp.eval_map]
  exact runFrom_adaptLeak_real_eq κ z fuel

/-! ### Unbounded-simulator, arbitrary-fuel `= 1` and `1 / 2` separations -/

private def adaptLeakIdealTokOk
    (tok : ActiveToken
      (adaptiveEnvSig 2 Unit Bool (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
      (adaptiveNodeSig 2 Unit Bool Unit Unit Unit
        (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))) : Prop :=
  match tok with
  | .env (.deliver ⟨.partyReply, .party o⟩) => o ≠ some true
  | _ => True

private def adaptLeakIdealContOk :
    Option (AdaptiveEnvCont 2 Unit Bool (UC.AdaptiveNetQ 2 Unit Unit)
      (UC.AdaptiveNetR Bool Unit Unit)) → Prop
  | none => True
  | some ⟨.inl (.party 0 _), cont⟩ => cont = fun _ => adaptLeakCont1 ()
  | some ⟨.inr (.corrupt 0), cont⟩ => cont = adaptLeakCont2
  | some ⟨.inl (.party 1 _), cont⟩ => cont = adaptLeakCont3
  | some _ => False

private theorem eq_of_mem_pure_prod {α β : Type} {a a' : α} {b b' : β}
    (h : (a, b) ∈ (pure (a', b') : ProbComp (α × β)).eval.support) : a = a' ∧ b = b' := by
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at h
  exact Prod.mk.inj h

private theorem adaptLeakIdeal_env_pres
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (ts : SchedulerState _ _)
    (st : SystemState (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ))
    (d) (o) (e')
    (ho : ts.output = none) (ht : ts.token = .env d) (htok : adaptLeakIdealTokOk ts.token)
    (hcont : adaptLeakIdealContOk st.env)
    (he : (o, e') ∈ ((adaptiveEnvComp UC.adaptLeakEnv κ).handle d st.env).eval.support) :
    (ts.stepEnv (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ).wiring o).output ≠ some true ∧
      adaptLeakIdealTokOk (ts.stepEnv (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
        UC.adaptLeakEnv κ).wiring o).token ∧
      adaptLeakIdealContOk e' := by
  have htokD : adaptLeakIdealTokOk (.env d) := ht ▸ htok
  cases d with
  | start z =>
    rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩
    exact ⟨by simp [typed_push_simps, ho], trivial, rfl⟩
  | resume =>
    cases hst : st.env <;> rw [hst] at he hcont <;> rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩
    · exact ⟨by simp [typed_push_simps], htok, trivial⟩
    · exact ⟨by simp [typed_push_simps], htok, hcont⟩
  | deliver msg =>
    rcases msg with ⟨p, val⟩
    cases hst : st.env with
    | none =>
      rw [hst] at he
      cases p with
      | partyReply =>
        cases val <;> rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩ <;>
          exact ⟨by simp [typed_push_simps], htok, trivial⟩
      | advReply =>
        rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩
        exact ⟨by simp [typed_push_simps], htok, trivial⟩
    | some c =>
      rw [hst] at he hcont
      rcases c with ⟨⟨⟨i, u⟩ | _⟩ | q, cont⟩
      · cases p with
        | partyReply =>
          cases val with
          | status _ => rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩
                        exact ⟨by simp [typed_push_simps], htok, hcont⟩
          | party o' =>
            dsimp only [adaptLeakIdealTokOk] at htokD
            fin_cases i
            · dsimp only [adaptLeakIdealContOk] at hcont; subst hcont
              rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩
              exact ⟨by simp [typed_push_simps, ho], trivial, rfl⟩
            · dsimp only [adaptLeakIdealContOk] at hcont; subst hcont
              rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩
              exact ⟨by simp [typed_push_simps, htokD], htok, trivial⟩
        | advReply =>
          rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩
          exact ⟨by simp [typed_push_simps], htok, hcont⟩
      · exact False.elim hcont
      · cases p with
        | partyReply =>
          cases val <;> rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩ <;>
            exact ⟨by simp [typed_push_simps], htok, hcont⟩
        | advReply =>
          cases q with
          | party _ _ | net _ => exact False.elim hcont
          | corrupt i =>
            fin_cases i
            · dsimp only [adaptLeakIdealContOk] at hcont; subst hcont
              rcases eq_of_mem_pure_prod he with ⟨rfl, rfl⟩
              exact ⟨by simp [typed_push_simps, ho], trivial, rfl⟩
            · exact False.elim hcont

private theorem adaptLeakIdeal_node_pres
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (ts : SchedulerState _ _)
    (i : PushRole) (inp) (o) (s')
    (s : ((adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ).comp i).State)
    (ho : ts.output ≠ some true)
    (hs : (o, s') ∈ (((adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ).comp i).handle inp s).eval.support) :
    (ts.stepNode (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ).wiring i o).output ≠ some true ∧
      adaptLeakIdealTokOk (ts.stepNode (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
        UC.adaptLeakEnv κ).wiring i o).token := by
  have hout : (ts.stepNode (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ).wiring i o).output = ts.output := by
    cases o <;> rfl
  rw [hout]
  refine ⟨ho, ?_⟩
  cases i with
  | adv =>
    cases o with
    | yield | halt => trivial
    | emit p _ => cases p <;> trivial
  | proto =>
    rcases inp with ⟨_ | _, m⟩
    · cases m with
      | status =>
        rcases eq_of_mem_pure_prod hs with ⟨rfl, rfl⟩
        trivial
      | party j u =>
        dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
          UC.adaptiveRouter, UC.adaptLeakIdeal, UC.AdaptiveProtocol.recordSnapshot,
          StateT.run, Machine.closeProgram] at hs
        by_cases hj : j ∈ s.corrupted
        · simp only [hj, ite_true, OracleComp.interpret_pure, pure_bind] at hs
          rcases eq_of_mem_pure_prod hs with ⟨rfl, rfl⟩
          change ¬ (none : Option Bool) = some true
          decide
        · fin_cases j <;>
            simp only [hj, ite_false, OracleComp.interpret_bind, OracleComp.interpret_pure,
              pure_bind, bind_assoc] at hs <;>
            rcases eq_of_mem_pure_prod hs with ⟨rfl, rfl⟩
          · change ¬ (none : Option Bool) = some true; decide
          · change ¬ (some false : Option Bool) = some true; decide
    · dsimp only [adaptiveTypedPushSystem, execSystem, adaptiveProtoComp, adaptiveClosedProtoComp,
        UC.adaptiveRouter, UC.adaptLeakIdeal, UC.AdaptiveProtocol.recordSnapshot,
        UC.AdaptiveProtocol.corruptionReport, StateT.run, Machine.closeProgram] at hs
      cases m with
      | party j u =>
        by_cases hj : j ∈ s.corrupted <;> fin_cases j <;>
          simp only [hj, ite_true, ite_false, OracleComp.interpret_bind, OracleComp.interpret_pure,
            pure_bind, bind_assoc] at hs <;>
          rcases eq_of_mem_pure_prod hs with ⟨rfl, rfl⟩ <;> trivial
      | corrupt j =>
        by_cases hj : j ∈ s.corrupted <;>
          simp only [hj, OracleComp.interpret_pure, pure_bind] at hs <;>
          rcases eq_of_mem_pure_prod hs with ⟨rfl, rfl⟩ <;> trivial
      | net u =>
        simp only [OracleComp.interpret_pure, pure_bind] at hs
        rcases eq_of_mem_pure_prod hs with ⟨rfl, rfl⟩
        trivial

private theorem adaptLeakIdeal_step_pres
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (ts ts' : SchedulerState _ _)
    (st st' : SystemState (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ))
    (hInv : ts.output ≠ some true ∧ adaptLeakIdealTokOk ts.token ∧ adaptLeakIdealContOk st.env)
    (hm : (ts', st') ∈ (step (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ) ts st).eval.support) :
    ts'.output ≠ some true ∧ adaptLeakIdealTokOk ts'.token ∧ adaptLeakIdealContOk st'.env := by
  obtain ⟨ho, htok, hcont⟩ := hInv
  cases hOut : ts.output with
  | some v =>
    simp only [step, hOut, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hm
    rcases hm with ⟨rfl, rfl⟩
    exact ⟨ho, htok, hcont⟩
  | none =>
    rcases hT : ts.token with d | ⟨i, inp⟩
    · simp only [step, hOut, hT, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hm
      rcases hm with ⟨⟨o, e'⟩, he, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact adaptLeakIdeal_env_pres S κ ts st d o e' hOut hT htok hcont he
    · by_cases hH : i ∈ ts.halted
      · simp only [step, hOut, hT, ite_eq_left hH, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact ⟨by simp, trivial, hcont⟩
      · simp only [step, hOut, hT, ite_eq_right hH, ProbComp.eval_bind, ProbComp.eval_pure,
          PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hm
        rcases hm with ⟨⟨o, s'⟩, hs, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hnp := adaptLeakIdeal_node_pres S κ ts i inp o s' _ ho hs
        exact ⟨hnp.1, hnp.2, hcont⟩

/-- Against **every** (even unbounded, randomized) simulator `S` and **every** scheduler fuel
`fuel₂ : ℕ` (including `fuel₂ < ucPullBridgeFuel`), `UC.adaptLeakIdeal` with `UC.adaptLeakEnv`
outputs `false` with probability `1`. -/
theorem eval_exec_adaptiveTypedPushSystem_adaptLeak_ideal
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (z : List Bool) (fuel₂ : ℕ) :
    (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv κ) z fuel₂).eval =
      PMF.pure false := by
  have hiter : ∀ (f : ℕ) ts st,
      (ts.output ≠ some true ∧ adaptLeakIdealTokOk ts.token ∧ adaptLeakIdealContOk st.env) →
      ∀ x ∈ (runFrom (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
        UC.adaptLeakEnv κ) f ts st).eval.support, x.1.output ≠ some true := by
    intro f
    induction f with
    | zero =>
      intro ts st h x hx
      supp_cases hx [runFrom_zero]
      exact h.1
    | succ f ih =>
      intro ts st h x hx
      rw [runFrom_succ] at hx
      supp_cases hx with ⟨⟨ts₁, st₁⟩, h₁, h₂⟩
      exact ih ts₁ st₁ (adaptLeakIdeal_step_pres S κ ts ts₁ st st₁ h h₁) x h₂
  have hnone : (run (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ) z fuel₂).eval (some true) = 0 := by
    refine (PMF.apply_eq_zero_iff _ _).mpr fun hm => ?_
    rw [eval_run, eval_init_adaptiveTypedPushSystem] at hm
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨_, ⟨sA, _, sP, _, rfl⟩, x, hr, hEq⟩
    exact hiter fuel₂ _ _
      ⟨by simp [SchedulerState.initial], by simp [SchedulerState.initial, adaptLeakIdealTokOk],
        by simp [adaptLeakIdealContOk]⟩ x hr hEq
  have ht : (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ) z fuel₂).eval true = 0 := by
    rw [eval_exec, PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun o => ?_
    cases o with
    | none => simp
    | some b => cases b <;> simp [hnone]
  have hsum := Cslib.Probability.PMF.toReal_true_add_toReal_false
    (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S UC.adaptLeakEnv κ) z fuel₂).eval
  rw [ht, ENNReal.toReal_zero, zero_add] at hsum
  have hf : (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
      UC.adaptLeakEnv κ) z fuel₂).eval false = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp hsum
  ext b
  cases b <;> simp [ht, hf]

/-- **Exact `= 1` adaptive separation in `UC.TypedPush`:** for **every** (even unbounded,
randomized) simulator `S`, every `κ`, every `z`, every `9 ≤ fuel₁`, and **every** ideal fuel
`fuel₂ : ℕ`, `UC.adaptLeakEnv` distinguishes `UC.adaptLeakReal` (with dummy adversary from `∅`) from
`(UC.adaptLeakIdeal, S)` with exact advantage `1`. -/
theorem adaptiveTypedPush_adaptLeak_advantage_eq_one
    (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
      (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
    (κ : ℕ) (z : List Bool) {fuel₁ : ℕ} (hf₁ : 9 ≤ fuel₁) (fuel₂ : ℕ) :
    Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakReal
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv κ) z fuel₁).eval
      (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakIdeal S
        UC.adaptLeakEnv κ) z fuel₂).eval = 1 := by
  have hreal : (exec (adaptiveTypedPushSystem .adaptive UC.adaptLeakReal
      (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.adaptLeakEnv κ) z fuel₁).eval =
      PMF.pure true := by
    rw [eval_exec, eval_run_adaptiveTypedPushSystem_adaptLeak_real, ite_eq_left hf₁, PMF.pure_map]
    rfl
  rw [hreal, eval_exec_adaptiveTypedPushSystem_adaptLeak_ideal, Game.advantage_pure_true_left,
    Game.failProbability_eq, Game.succProbability_pure_false, tsub_zero]

/-- **Strict static-vs-adaptive separation in `UC.TypedPush`:** `UC.adaptLeakReal.toStatic` and
`UC.adaptLeakIdeal.toStatic` are `0`-error indistinguishable in `ucTypedPushGame` at **every**
scheduler fuel `fuel : ℕ` (for every static adversary `A`, schedule `C`, and `Within`), yet in
`adaptiveTypedPushGame .adaptive` no simulator `S` (even unbounded) at any ideal fuel `fuel₂` can
achieve error `< 1` at real fuel `9 ≤ fuel₁`. -/
theorem ucTypedPush_static_and_not_adaptive_adaptLeak :
    (∀ {AdvQ AdvR : Type} {Resource : Type*}
        (A : UC.ExecAdversary 2 Unit Bool Unit Unit AdvQ AdvR)
        (fuel : ℕ → List Bool → ℕ)
        (Within : ℕ → Resource → UC.UCTest 2 Unit Bool AdvQ AdvR → Prop),
      Game.IndistinguishableWithin
        (ucTypedPushGame UC.adaptLeakReal.toStatic A fuel)
        (ucTypedPushGame UC.adaptLeakIdeal.toStatic A fuel)
        Within (fun _ _ => 0)) ∧
    (∀ (S : UC.AdaptiveAdversary 2 Unit Bool Unit Unit Unit
          (UC.AdaptiveNetQ 2 Unit Unit) (UC.AdaptiveNetR Bool Unit Unit))
        (fuel₁ fuel₂ : ℕ → List Bool → ℕ)
        (κ : ℕ) (z : List Bool) {ε : ℝ≥0},
      9 ≤ fuel₁ κ z → ε < 1 →
      ¬ (Game.advantage
          (adaptiveTypedPushGame .adaptive UC.adaptLeakReal
            (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) fuel₁ ⟨UC.adaptLeakEnv, z⟩ κ)
          (adaptiveTypedPushGame .adaptive UC.adaptLeakIdeal S fuel₂ ⟨UC.adaptLeakEnv, z⟩ κ) ≤
        ε)) :=
  ⟨fun A fuel _ _ _ test _ => by
      dsimp only [ucTypedPushGame, typedPushGame]
      rw [eval_exec, eval_exec, eval_run_ucTypedPushSystem_adaptLeak_eq A
        (fun _ => test.corrupted) test.env _ test.aux _, Game.advantage_self],
    fun S _ _ κ z _ hf₁ hε hle => by
      rw [adaptiveTypedPushGame, adaptiveTypedPushGame, typedPushGame, typedPushGame,
        adaptiveTypedPush_adaptLeak_advantage_eq_one S κ z hf₁ _] at hle
      exact not_le_of_gt hε hle⟩

/-- **Exact `1 / 2` adaptive separation on `UC.staticVsAdaptReal` vs. `UC.staticVsAdaptIdeal`:**
at real fuel `ucPullBridgeFuel 3 1 ≤ fuel₁` and ideal fuel `ucPullBridgeFuel 3 tS ≤ fuel₂` for any
simulator `S` with external query bound `tS`, `UC.sepAdaptEnv` achieves advantage exactly `1 / 2`.
-/
theorem adaptiveTypedPush_sepAdapt_advantage_eq_half
    (S : UC.AdaptiveAdversary 1 Unit Unit Unit Unit Bool
      (UC.AdaptiveNetQ 1 Unit Unit) (UC.AdaptiveNetR Unit Unit Bool))
    (κ : ℕ) (z : List Bool) {tS fuel₁ fuel₂ : ℕ}
    (hS : ∀ q s, ProbOracleComp.IsQueryBounded (((S.machine κ).handle q).run s) tS)
    (hf₁ : ucPullBridgeFuel 3 1 ≤ fuel₁) (hf₂ : ucPullBridgeFuel 3 tS ≤ fuel₂) :
    Game.advantage
      (exec (adaptiveTypedPushSystem .adaptive UC.staticVsAdaptReal
        (UC.adaptiveDummyAdversary (fun _ => ∅) Unit Unit) UC.sepAdaptEnv κ) z fuel₁).eval
      (exec (adaptiveTypedPushSystem .adaptive UC.staticVsAdaptIdeal S UC.sepAdaptEnv κ) z
        fuel₂).eval = 1 / 2 := by
  have hZ : ProbOracleComp.IsQueryBounded (UC.sepAdaptEnv κ z) 3 := by
    simpa only [Polynomial.eval_C] using
      (UC.sepAdaptEnv_polyBounded κ z).of_le fun q => by cases q <;> simp
  have hD : ∀ q s, ProbOracleComp.IsQueryBounded
      ((((UC.adaptiveDummyAdversary (n := 1) (In := Unit) (Out := Unit) (View := Bool)
        (fun _ => ∅) Unit Unit).machine κ).handle q).run s) 1 :=
    fun _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)
  rw [eval_exec_adaptiveTypedPushSystem .adaptive UC.staticVsAdaptReal _ _ κ z hZ hD hf₁,
    eval_exec_adaptiveTypedPushSystem .adaptive UC.staticVsAdaptIdeal S _ κ z hZ hS hf₂]
  exact UC.adaptiveAdvantage_sepAdapt_eq_half S κ z

end Separations

/-! ### Closed non-vacuous witnesses -/

private example :
    let D := UC.adaptiveDummyAdversary (n := 2) (In := Unit) (Out := Bool) (View := Unit)
      (fun _ => ∅) Unit Unit
    (run (adaptiveTypedPushSystem .adaptive UC.adaptLeakReal D UC.adaptLeakEnv 0) [] 8).eval =
      PMF.pure none ∧
    Game.advantage
      (adaptiveTypedPushGame .adaptive UC.adaptLeakReal D (fun _ _ => 9) ⟨UC.adaptLeakEnv, []⟩ 0)
      (adaptiveTypedPushGame .adaptive UC.adaptLeakIdeal D (fun _ _ => 0) ⟨UC.adaptLeakEnv, []⟩ 0) =
      1 :=
  ⟨by rw [eval_run_adaptiveTypedPushSystem_adaptLeak_real]; norm_num,
    adaptiveTypedPush_adaptLeak_advantage_eq_one _ 0 [] le_rfl 0⟩

private example :
    ∃ S_st : UC.ExecAdversary 2 Unit Bool Unit Unit
        (UC.RoutedNetQ 2 Unit Unit) (UC.RoutedNetR Bool Unit),
      (∀ κ C', (S_st κ C').IsBounded (Polynomial.X.eval (κ + 1))) ∧
      Game.IndistinguishableWithin
        (ucTypedPushGame UC.adaptLeakReal.toStatic
          (fun _ _ => Machine.id _) (fun _ _ => ucPullBridgeFuel 3 1))
        (ucTypedPushGame UC.adaptLeakIdeal.toStatic S_st (fun κ _ => ucPullBridgeFuel 3 (κ + 1)))
        (fun κ (_ : Unit) test => UC.ucWithinCalls κ 3 test) (fun _ _ => 0) := by
  have hst : UC.AdaptiveEmulatesWithin .static UC.adaptLeakReal UC.adaptLeakIdeal
      Polynomial.X (fun _ _ _ => 0) := fun _ _ A pA hA =>
    ⟨A, pA, hA, fun κ => by simp only [Polynomial.eval_X]; omega, fun Z _ _ κ z => by
      rw [UC.adaptiveAdvantage, UC.adaptiveExec_static_adaptLeak_eq]
      exact (Game.advantage_self _).le⟩
  exact adaptiveEmulatesWithin_to_ucTypedPush_of_unitErasing rfl hst
    (fun _ _ => Machine.id _) (fun _ => 1)
    (fun _ _ => ⟨.pure _ 1, fun _ _ => (OracleComp.isCostBounded_map_iff ..).mpr (.query _)⟩)
    (fun _ _ => 3) (fun _ _ _ hw => hw)
    (fun _ _ _ _ => le_rfl)
    (fun κ _ _ _ => by simp only [Polynomial.eval_X]; exact le_rfl)

end Cslib.Crypto.Protocols.UC.TypedPush
