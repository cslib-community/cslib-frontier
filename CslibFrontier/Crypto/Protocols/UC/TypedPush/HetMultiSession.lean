/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.TypedPush.HetMultiSession.PullBridge
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Option.Compare

/-!
# Push-Semantics Heterogeneous Multi-Session Equivalence, Composition, and Sharpness

Re-exporting `CslibFrontier/Crypto/Protocols/UC/TypedPush/HetMultiSession/Defs.lean` and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/HetMultiSession/PullBridge.lean`, this module lifts
fixed-arity (`Fin m`, including `m = 0`) heterogeneous multi-session UC multiplexing to
`UC.TypedPush`, mirroring `CslibFrontier/Crypto/Protocols/UC/TypedPush/JointState.lean`. It proves
lazy-vs-eager and `(1, 1)` parallel equivalences, factor-`3` mux/demux and one-sided factor-`5`
round-trip laws across arbitrary port bijections `(eIn, eOut)` (covering `pushHetMux`/`pushHetDemux`
and two-channel `hetProtoPortSig`), `(1, 1)` congruence, unconditional and absorbed `Fin m` hybrid
composition, `BurstSim` lifting, factor-`1` multiplexed replacement, and lazy/parallel pull-to-push
bridges to `UC.hetSessionRouter` and `UC.composeHetFamily`, plus closed inline witnesses.

## Model boundary and differences from [Canetti2020]

Independent library-original results (motivated by [Canetti2020], §3.1.2 and §6.1–§6.3, and
[BrzuskaDFKK2018]); this module does **not** prove Canetti's PPT ITM UC theorem (Theorem 22) and
claims no ITM UC equivalence. Native push theorems hold in `UC.TypedPush`'s statistical,
unbounded-local-computation, call-bounded, finite-fuel, single-token push runtime over fixed `Fin m`
(depth-1, no dynamic spawning, import tokens, adaptive corruptions, automatic simultaneous adversary
session notifications, or built-in protocol/adversary/simulator split). Fuel factors `3`, `5`, and
`n * (3 * k_out)` are sufficient, not per-instance minima. See
`UC.TypedPush.HetMultiSession.PullBridge` for `ExecCut` uniform strict-PPT and wrapper boundaries.

## Main results

* `eval_run_plugSystem_pushHetMultiSession_eq_eager`,
  `eval_run_plugSystem_parHetSession_eq_pushHetMultiSession`: exact lazy-vs-eager and `(1, 1)`
  parallel-vs-single-node `run` equalities at every fuel.
* `eval_run_plugSystem_parHet_portRouter_le`, `eval_run_plugSystem_parHet_portRouter_eq`,
  `eval_run_plugSystem_parHet_demux_le`, `eval_run_plugSystem_parHet_demux_eq`,
  `eval_run_plugSystem_parHet_roundtrip_eq`: factor-`3` mux/demux and factor-`5` round-trip laws.
* `eval_run_plugSystem_pushHetMultiSession_congr`, `advantage_plugSystem_parHetSession_le_sum`,
  `advantage_plugSystem_parHetSession_le_sum_absorb`,
  `typedPush_parHetSession_indistinguishableWithin`,
  `typedPush_parHet_burstSim_indistinguishableWithin`, `advantage_plugSystem_parHet_portRouter_le`,
  `typedPush_parHet_portRouter_indistinguishableWithin_tail`,
  `typedPush_parHet_portRouter_indistinguishableWithin`: congruence, `Fin m` hybrid composition,
  `BurstSim` lift, and factor-`1` multiplexed composition.
* `eval_run_execSystem_pushHetMultiSession_ucProtoComp`,
  `eval_run_pushHetMultiSession_ucHetEnvComp`,
  `eval_exec_parHetSession_eq_composeHetFamily_dummy`: lazy/parallel pull-to-push bridges.

## Interface lemmas

* `eval_exec_plugSystem_parHet_portRouter_eq`, `eval_exec_plugSystem_parHet_demux_eq`: Boolean
  `exec` companions of the exact mux/demux `run` equivalences.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], §3.1.2, §6.1–§6.3 (motivation only).
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018] (motivation only).
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto
open Cslib.Probability
open scoped ENNReal NNReal

/-! ### Section 1: Lazy-vs-eager and exact `(1, 1)` parallel equivalences -/

section KernelAndLazy

private def bareCtx {bdrySig : PortSig} (Z : EnvComponent bdrySig.dual) :
    AmbientContext bdrySig.dual (fun _ : Empty => bdrySig) bdrySig where
  env := Z
  outComp := Empty.elim
  fromEnv p := .toSub p
  fromOuter := Empty.elim
  fromSub q := .toEnv q

private theorem eval_run_close_eq_bare {Sub : Type} [DecidableEq Sub] [FinEnum Sub]
    {bdrySig : PortSig} {subSig : Sub → PortSig} (sub : SubSystem bdrySig subSig)
    (Z : EnvComponent bdrySig.dual) (aux : List Bool) (fuel : ℕ) :
    (run (sub.close Z) aux fuel).eval =
      (run (plugSystem (bareCtx Z) sub) aux fuel).eval := by
  let e : Empty ⊕ Sub ≃ Sub := Equiv.emptySum Empty Sub
  have hSig : (fun j => Sum.elim (fun _ : Empty => bdrySig) subSig (e.symm j)) = subSig := rfl
  have hd : ∀ {M} (d : WireDest bdrySig.dual subSig M),
      HEq (reindexDest e (plugSubDest (bareCtx Z).fromSub d)) d := fun d => by
    cases d with
    | toEnv _ _ => exact reindexDest_toEnv_heq e hSig
    | toNode _ _ _ => exact reindexDest_toNode_heq e hSig rfl HEq.rfl
  rw [← eval_run_reindexSystem e]
  exact (congrArg ProbComp.eval (run_congr_sig hSig
    (reindexSystem e (plugSystem (bareCtx Z) sub)) (sub.close Z) rfl
    (fun _ => HEq.rfl) (fun q => hd (sub.entry q))
    (fun i p₁ _ hp => eq_of_heq hp ▸ hd (sub.wiring.fromSub i p₁)) aux fuel)).symm

private theorem eval_runFrom_comm_kernel {N : Type} [DecidableEq N] {eSig : PortSig}
    {nSig : N → PortSig} {S₁ S₂ : TypedSystem eSig nSig} (L : SysCfg S₁ → PMF (SysCfg S₂))
    (hOne : ∀ x, (L x).bind (fun y => (step S₂ y.1 y.2).eval) = (step S₁ x.1 x.2).eval.bind L)
    (f : ℕ) (x : SysCfg S₁) :
    (L x).bind (fun y => (runFrom S₂ f y.1 y.2).eval) = (runFrom S₁ f x.1 x.2).eval.bind L := by
  induction f generalizing x with
  | zero => simp [runFrom_zero]
  | succ f ih =>
    simp only [runFrom_succ, ProbComp.eval_bind, PMF.bind_bind]
    rw [← PMF.bind_bind (L x), hOne x, PMF.bind_bind]
    exact congrArg _ (funext ih)

private theorem eval_run_single_of_kernel {Out : Type} [DecidableEq Out] [FinEnum Out]
    {envSig bdrySig : PortSig} {outSig : Out → PortSig}
    (ctx : AmbientContext envSig outSig bdrySig) {C₁ C₂ : PushComponent bdrySig}
    (K : C₁.State → PMF C₂.State) (hInit : C₂.init.eval = C₁.init.eval.bind K)
    (hStep : ∀ inp s₁, (K s₁).bind (fun s₂ => (C₂.handle inp s₂).eval) =
      (C₁.handle inp s₁).eval.bind fun y => (K y.2).map fun s₂ => (y.1, s₂))
    (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx (singleSubSystem C₂)) aux fuel).eval =
      (run (plugSystem ctx (singleSubSystem C₁)) aux fuel).eval := by
  let S₁ := plugSystem ctx (singleSubSystem C₁)
  let S₂ := plugSystem ctx (singleSubSystem C₂)
  let mk (C : PushComponent bdrySig) e (no : ∀ o, (ctx.outComp o).State) (s : C.State) :
      SystemState (plugSystem ctx (singleSubSystem C)) := ⟨e, fun | .inl o => no o | .inr _ => s⟩
  let liftK (x : SysCfg S₁) : PMF (SysCfg S₂) :=
    (K (x.2.node (.inr ()))).map fun s₂ => (x.1, mk C₂ x.2.env (fun o => x.2.node (.inl o)) s₂)
  have hOne : ∀ x : SysCfg S₁, (liftK x).bind (fun y => (step S₂ y.1 y.2).eval) =
      (step S₁ x.1 x.2).eval.bind liftK := fun ⟨ts, st⟩ => by
    cases ho : ts.output with
    | some _ => simp [liftK, step_of_output_isSome _ (ts := ts) (by simp [ho]), pmf_norm,
                  ← PMF.bind_pure_comp]
    | none =>
      cases ht : ts.token with
      | env d =>
        simp only [liftK, step_env _ ho ht, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
        exact PMF.bind_comm _ (ctx.env.handle d st.env).eval _
      | node i inp =>
        by_cases hh : i ∈ ts.halted
        · simp [liftK, step_node_of_mem_halted _ ho ht hh, pmf_norm, ← PMF.bind_pure_comp]
        · let m2 (v : C₂.State) : SystemState S₂ := mk C₂ st.env (fun o => st.node (.inl o)) v
          simp only [liftK, step_node_of_not_mem_halted _ ho ht hh, pmf_norm,
            ← PMF.bind_pure_comp, Function.comp_def]
          rcases i with o | ⟨⟩
          · refine (PMF.bind_comm _ ((ctx.outComp o).handle inp (st.node (.inl o))).eval _).trans
              (congrArg _ (funext fun ⟨out, s'⟩ => ?_))
            rw [SystemState.updateNode_node_ne st (i := .inl o) (j := .inr ()) Sum.inr_ne_inl s']
            exact congrArg _ (funext fun s₂ => congrArg
              (fun u => PMF.pure (_, SystemState.mk (S := S₂) st.env u)) (funext fun
                | .inr () => Function.update_of_ne Sum.inr_ne_inl s' (m2 s₂).node
                | .inl o' => (Function.update_apply_of_injective (m2 s₂).node Sum.inl_injective
                    o s' o').trans
                    (Function.update_apply_of_injective st.node Sum.inl_injective o s' o').symm))
          · have hm2 (a s₂' : C₂.State) : ∀ u, (m2 a).updateNode (.inr u) s₂' = m2 s₂' := fun ⟨⟩ =>
              congrArg (SystemState.mk (S := S₂) st.env) (funext fun
                | .inl _ => Function.update_of_ne (a' := Sum.inr ()) Sum.inl_ne_inr s₂' (m2 a).node
                | .inr ⟨⟩ => Function.update_self (Sum.inr ()) s₂' (m2 a).node)
            refine (congrArg _ (funext fun a => congrArg _ (funext fun y : _ × C₂.State =>
              congrArg (fun u => PMF.pure (_, u)) (hm2 a y.2 _)))).trans ?_
            refine (PMF.bind_bind (K _) (fun s₂ => (C₂.handle inp s₂).eval) _).symm.trans ?_
            rw [hStep inp (st.node (.inr ()))]
            refine (PMF.bind_bind ..).trans (congrArg _ (funext fun ⟨_, s₁'⟩ =>
              (PMF.bind_map ..).trans ?_))
            refine (congrArg (fun v => (K v).bind _) (st.updateNode_node_self (.inr ())
              s₁').symm).trans (congrArg _ (funext fun x => congrArg (fun g => PMF.pure
                (_, mk C₂ st.env g x)) (funext fun o =>
                  (st.updateNode_node_ne (i := .inr ()) (j := .inl o) Sum.inl_ne_inr s₁').symm)))
  simp only [eval_run, eval_initSystem_plugSystem, eval_initState_singleSubSystem, hInit,
    pmf_norm, Function.comp_def]
  refine congrArg _ (funext fun e => congrArg _ (funext fun no => congrArg _ (funext fun s => ?_)))
  have h := congrArg (PMF.map fun y : SysCfg S₂ => y.1.output)
    (eval_runFrom_comm_kernel liftK hOne fuel (SchedulerState.initial aux, mk C₁ e no s))
  simp only [liftK, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def] at h
  refine (Eq.trans (congrArg (K s).bind (funext fun _ => congrArg (fun u => (runFrom S₂ fuel
    (.initial aux) (SystemState.mk (S := S₂) e u)).eval.map (·.1.output)) ?_)) h).trans
    (((congrArg _ (funext fun a : SysCfg S₁ => (PMF.bind_pure_comp (fun _ => a.1.output)
      _).symm.trans (PMF.bind_const _ _))).trans (PMF.bind_pure_comp (fun a : SysCfg S₁ =>
      a.1.output) _)).trans (congrArg (fun u => (runFrom S₁ fuel (.initial aux)
      (SystemState.mk (S := S₁) e u)).eval.map (·.1.output)) ?_))
  all_goals exact funext fun | .inl _ | .inr _ => rfl

private noncomputable def hetLazyKernel {m : ℕ} {sig : Fin m → PortSig}
    (F : (j : Fin m) → PushComponent (sig j))
    (s : PushHetSessionState fun j => Option (F j).State) :
    PMF (PushHetSessionState fun j => (F j).State) :=
  (ProbComp.eval (OracleComp.pi fun j : Fin m => (F j).init)).map
    fun vec => ⟨fun j => (s.sessions j).getD (vec j), s.halted⟩

private theorem hetLazyKernel_step {m : ℕ} {sig : Fin m → PortSig}
    (F : (j : Fin m) → PushComponent (sig j)) (inp : PortInput (hetMultiPortSig sig))
    (s : PushHetSessionState fun j => Option (F j).State) :
    (hetLazyKernel F s).bind (fun s₂ => ((pushHetMultiSessionEager F).handle inp s₂).eval) =
      ((pushHetMultiSession F).handle inp s).eval.bind fun y =>
        (hetLazyKernel F y.2).map fun s₂ => (y.1, s₂) := by
  rcases inp with ⟨⟨j, p⟩, msg⟩
  dsimp only [hetLazyKernel, pushHetMultiSession, pushHetMultiSessionEager]
  by_cases hh : j ∈ s.halted
  · simp [hh, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
  · have hupd (v₁ v₂ : (i : Fin m) → (F i).State) (hv : ∀ i, i ≠ j → v₁ i = v₂ i)
        (st' : (F j).State) :
        Function.update (fun i => (s.sessions i).getD (v₁ i)) j st' =
          fun i => (Function.update s.sessions j (some st') i).getD (v₂ i) :=
      funext fun i => by
        by_cases hi : i = j
        · subst hi
          simp
        · simp [hi, hv i hi]
    cases hs : s.sessions j with
    | some st =>
      simp only [hh, ↓reduceIte, hs, Option.elim_some, Option.getD_some, pmf_norm,
        ← PMF.bind_pure_comp, Function.comp_def]
      refine (PMF.bind_comm _ ((F j).handle ⟨p, msg⟩ st).eval _).trans
        (congrArg _ (funext fun ⟨o, st'⟩ => congrArg _ (funext fun vec => ?_)))
      cases o <;> simp only [hupd vec vec (fun _ _ => rfl) st']
    | none =>
      conv_lhs => rw [← ProbComp.eval_bind_pi_update (fun i : Fin m => (F i).init) j]
      simp only [hh, ↓reduceIte, hs, Option.elim_none, Option.getD_none, Function.update_self,
        pmf_norm, ← PMF.bind_pure_comp, Function.comp_def]
      refine congrArg _ (funext fun st₀ =>
        (PMF.bind_comm _ ((F j).handle ⟨p, msg⟩ st₀).eval _).trans
          (congrArg _ (funext fun ⟨o, st'⟩ => congrArg _ (funext fun vec => ?_))))
      cases o <;> simp only [hupd _ vec (fun i hi => Function.update_of_ne hi st₀ vec) st']

private theorem eval_run_plugSystem_pushHet_relabel_eq_eager {Out : Type} [DecidableEq Out]
    [FinEnum Out] {m : ℕ} {envSig jointSig : PortSig} {outSig : Out → PortSig}
    {sig : Fin m → PortSig} (ctx : AmbientContext envSig outSig jointSig)
    (F : (j : Fin m) → PushComponent (sig j))
    (eIn : PortInput (hetMultiPortSig sig) ≃ PortInput jointSig)
    (eOut : PortInput (hetMultiPortSig sig).dual ≃ PortInput jointSig.dual)
    (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx (singleSubSystem ((pushHetMultiSession F).relabel eIn eOut)))
        aux fuel).eval =
      (run (plugSystem ctx (singleSubSystem ((pushHetMultiSessionEager F).relabel eIn eOut)))
        aux fuel).eval := by
  let mo : PushOutcome (hetMultiPortSig sig) → PushOutcome jointSig := fun
    | .emit q v => .emit (eOut ⟨q, v⟩).1 (eOut ⟨q, v⟩).2 | .yield => .yield | .halt => .halt
  refine (eval_run_single_of_kernel ctx (hetLazyKernel F)
    (by simp [PushComponent.relabel, pushHetMultiSession, pushHetMultiSessionEager,
      hetLazyKernel, pmf_norm, ← PMF.bind_pure_comp, Function.comp_def])
    (fun inp s => ?_) aux fuel).symm
  let f (a : PushOutcome (hetMultiPortSig sig) × PushHetSessionState fun j => (F j).State) :=
    (mo a.1, a.2)
  have h := congrArg (PMF.map f) (hetLazyKernel_step F (eIn.symm inp) s)
  simp only [PushComponent.relabel, pmf_norm]
  exact ((congrArg _ (funext fun _ => (congrArg _ (funext fun ⟨o, _⟩ => by cases o <;> rfl)).trans
    (PMF.bind_pure_comp f _))).trans (PMF.map_bind ..).symm).trans (h.trans ((PMF.map_bind ..).trans
      (congrArg _ (funext fun ⟨o, _⟩ => (PMF.map_comp ..).trans
        (congrArg (PMF.map · _) (funext fun _ => by cases o <;> rfl))))))

/-- **Exact lazy-vs-eager equivalence**: `pushHetMultiSession F` and `pushHetMultiSessionEager F`
have identical `run` distributions at every fuel in any `AmbientContext` (including `m = 0`). -/
theorem eval_run_plugSystem_pushHetMultiSession_eq_eager {Out : Type} [DecidableEq Out]
    [FinEnum Out] {m : ℕ} {envSig : PortSig} {outSig : Out → PortSig} {sig : Fin m → PortSig}
    (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))
    (F : (j : Fin m) → PushComponent (sig j)) (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx (singleSubSystem (pushHetMultiSession F))) aux fuel).eval =
      (run (plugSystem ctx (singleSubSystem (pushHetMultiSessionEager F))) aux fuel).eval :=
  (eval_run_single_of_kernel ctx (hetLazyKernel F)
    (by simp [pushHetMultiSession, pushHetMultiSessionEager, hetLazyKernel, pmf_norm,
      ← PMF.bind_pure_comp, Function.comp_def])
    (hetLazyKernel_step F) aux fuel).symm

/-- **Exact `(1, 1)` parallel-vs-multiplexed equivalence**: `parHetSessionSubSystem F` and
`singleSubSystem (pushHetMultiSession F)` agree at every fuel (no router-hop fuel factor). -/
theorem eval_run_plugSystem_parHetSession_eq_pushHetMultiSession {Out : Type} [DecidableEq Out]
    [FinEnum Out] {m : ℕ} {envSig : PortSig} {outSig : Out → PortSig} {sig : Fin m → PortSig}
    (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))
    (F : (j : Fin m) → PushComponent (sig j)) (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx (parHetSessionSubSystem F)) aux fuel).eval =
      (run (plugSystem ctx (singleSubSystem (pushHetMultiSession F))) aux fuel).eval :=
  (eval_run_burst_eq_of_one (stepBurstSimPlugSystemOfOne ctx (subBurstCouplingParHetToEager F)
      (fun p => ⟨p.session, p.port, rfl, rfl⟩) (fun p => ⟨(), p, rfl, rfl⟩)).toBurstSim aux fuel
    (exists_init_coupling_plugSystem_of_one ctx (subBurstCouplingParHetToEager F)
      (fun p => ⟨p.session, p.port, rfl, rfl⟩) (fun p => ⟨(), p, rfl, rfl⟩) aux)).trans
    (eval_run_plugSystem_pushHetMultiSession_eq_eager ctx F aux fuel).symm

end KernelAndLazy

/-! ### Section 2: Factor-`3` multiplexing/demultiplexing and factor-`5` round-trip -/

section MuxEquiv

private theorem run_eq_of_two_sided {N₁ N₂ : Type} [DecidableEq N₁] [FinEnum N₁]
    [DecidableEq N₂] [FinEnum N₂] {e₁ e₂ : PortSig} {n₁ : N₁ → PortSig} {n₂ : N₂ → PortSig}
    {S₁ : TypedSystem e₁ n₁} {S₂ : TypedSystem e₂ n₂} {k f₁ f₂ : ℕ} (hk : 1 ≤ k) (aux : List Bool)
    (hle : (∀ n b, (run S₁ aux n).eval (some b) ≤ (run S₂ aux (n * k)).eval (some b)) ∧
      (∀ t b, (run S₂ aux t).eval (some b) ≤ (run S₁ aux t).eval (some b)))
    (hnone : (run S₁ aux f₁).eval none = 0) (hfuel : f₁ * k ≤ f₂) :
    (run S₂ aux f₂).eval = (run S₁ aux f₁).eval :=
  PMF.ext_of_apply_some fun b => le_antisymm
    ((hle.2 f₂ b).trans (congrArg (· (some b))
      (eval_run_eq_of_none_eq_zero S₁ aux hnone ((Nat.le_mul_of_pos_right f₁ hk).trans hfuel))).le)
    ((hle.1 f₁ b).trans (eval_run_some_mono S₂ aux hfuel b))

variable {Out : Type} [DecidableEq Out] [FinEnum Out] {m : ℕ}
  {envSig jointSig : PortSig} {outSig : Out → PortSig} {sig : Fin m → PortSig}
  (F : (j : Fin m) → PushComponent (sig j))
  (eIn : PortInput (hetMultiPortSig sig) ≃ PortInput jointSig)
  (eOut : PortInput (hetMultiPortSig sig).dual ≃ PortInput jointSig.dual) (aux : List Bool)

/-- Two-sided factor-`3` fuel-scaled output inequalities between `parHetSessionSubSystem F` and
`portRouterContext`-multiplexed lazy `(pushHetMultiSession F).relabel eIn eOut` (instantiating
directly to `pushHetMux sig` and to `hetProtoPortSig`). -/
theorem eval_run_plugSystem_parHet_portRouter_le
    (ctx : AmbientContext envSig outSig (hetMultiPortSig sig)) :
    let R := portRouterContext eIn eOut.symm
    (∀ n b, (run (plugSystem ctx (parHetSessionSubSystem F)) aux n).eval (some b) ≤
      (run (plugSystem ctx (R.plugSub (singleSubSystem
        ((pushHetMultiSession F).relabel eIn eOut)))) aux (n * 3)).eval (some b)) ∧
    (∀ t b, (run (plugSystem ctx (R.plugSub (singleSubSystem
        ((pushHetMultiSession F).relabel eIn eOut)))) aux t).eval (some b) ≤
      (run (plugSystem ctx (parHetSessionSubSystem F)) aux t).eval (some b)) := by
  intro R
  have heq : ∀ f, (run (plugSystem ctx (R.plugSub (singleSubSystem
      ((pushHetMultiSession F).relabel eIn eOut)))) aux f).eval =
      (run (plugSystem ctx (R.plugSub (singleSubSystem
        ((pushHetMultiSessionEager F).relabel eIn eOut)))) aux f).eval := fun f => by
    rw [← eval_run_plugSystem_compose, eval_run_plugSystem_pushHet_relabel_eq_eager,
      eval_run_plugSystem_compose]
  let c := subBurstCouplingParHetToMux F eIn eOut
  simpa only [heq, R, show max 1 3 = 3 from rfl] using eval_run_burst_le
    (stepBurstSimPlugSystemOfOne ctx c (fun p => ⟨p.session, p.port, rfl, rfl⟩)
      (fun p => ⟨.inl (), .inl p, rfl, rfl⟩)).toBurstSim aux
    (exists_init_coupling_plugSystem_of_one ctx c (fun p => ⟨p.session, p.port, rfl, rfl⟩)
      (fun p => ⟨.inl (), .inl p, rfl, rfl⟩) aux)

/-- **Exact heterogeneous multiplexing equivalence (`run`)**: zero-loss equality at every
`f_mux ≥ f_par * 3` once `plugSystem ctx (parHetSessionSubSystem F)` has zero timeout at `f_par`. -/
theorem eval_run_plugSystem_parHet_portRouter_eq
    (ctx : AmbientContext envSig outSig (hetMultiPortSig sig)) {f_par f_mux : ℕ}
    (hnone : (run (plugSystem ctx (parHetSessionSubSystem F)) aux f_par).eval none = 0)
    (hfuel : f_par * 3 ≤ f_mux) :
    (run (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub
        (singleSubSystem ((pushHetMultiSession F).relabel eIn eOut)))) aux f_mux).eval =
      (run (plugSystem ctx (parHetSessionSubSystem F)) aux f_par).eval :=
  run_eq_of_two_sided (by omega) aux
    (eval_run_plugSystem_parHet_portRouter_le F eIn eOut aux ctx) hnone hfuel

/-- Boolean `exec` companion of `eval_run_plugSystem_parHet_portRouter_eq`. -/
theorem eval_exec_plugSystem_parHet_portRouter_eq
    (ctx : AmbientContext envSig outSig (hetMultiPortSig sig)) {f_par f_mux : ℕ}
    (hnone : (run (plugSystem ctx (parHetSessionSubSystem F)) aux f_par).eval none = 0)
    (hfuel : f_par * 3 ≤ f_mux) :
    (exec (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub
        (singleSubSystem ((pushHetMultiSession F).relabel eIn eOut)))) aux f_mux).eval =
      (exec (plugSystem ctx (parHetSessionSubSystem F)) aux f_par).eval := by
  rw [eval_exec, eval_exec,
    eval_run_plugSystem_parHet_portRouter_eq F eIn eOut aux ctx hnone hfuel]

/-- Reverse two-sided factor-`3` fuel-scaled output inequalities between relabeled lazy
`pushHetMultiSession F` and `portRouterContext`-demultiplexed `parHetSessionSubSystem F`
(instantiating directly to `pushHetDemux sig` and to `hetProtoPortSig`). -/
theorem eval_run_plugSystem_parHet_demux_le
    (ctx : AmbientContext envSig outSig jointSig) :
    let D := portRouterContext eIn.symm eOut
    (∀ n b, (run (plugSystem ctx (singleSubSystem
        ((pushHetMultiSession F).relabel eIn eOut))) aux n).eval (some b) ≤
      (run (plugSystem ctx (D.plugSub (parHetSessionSubSystem F))) aux (n * 3)).eval (some b)) ∧
    (∀ t b, (run (plugSystem ctx (D.plugSub (parHetSessionSubSystem F))) aux t).eval (some b) ≤
      (run (plugSystem ctx (singleSubSystem
        ((pushHetMultiSession F).relabel eIn eOut))) aux t).eval (some b)) := by
  let c := subBurstCouplingHetEagerToDemux F eIn eOut
  simpa only [eval_run_plugSystem_pushHet_relabel_eq_eager, show max 1 3 = 3 from rfl] using
    eval_run_burst_le
    (stepBurstSimPlugSystemOfOne ctx c (fun p => ⟨(), p, rfl, rfl⟩)
      (fun p => ⟨.inl (), .inl p, rfl, rfl⟩)).toBurstSim aux
    (exists_init_coupling_plugSystem_of_one ctx c (fun p => ⟨(), p, rfl, rfl⟩)
      (fun p => ⟨.inl (), .inl p, rfl, rfl⟩) aux)

/-- **Exact heterogeneous demultiplexing equivalence (`run`)**: zero-loss equality at every
`f_demux ≥ f_joint * 3` once the relabeled lazy `pushHetMultiSession` run has zero timeout at
`f_joint`. -/
theorem eval_run_plugSystem_parHet_demux_eq
    (ctx : AmbientContext envSig outSig jointSig) {f_joint f_demux : ℕ}
    (hnone : (run (plugSystem ctx (singleSubSystem
      ((pushHetMultiSession F).relabel eIn eOut))) aux f_joint).eval none = 0)
    (hfuel : f_joint * 3 ≤ f_demux) :
    (run (plugSystem ctx ((portRouterContext eIn.symm eOut).plugSub
        (parHetSessionSubSystem F))) aux f_demux).eval =
      (run (plugSystem ctx (singleSubSystem
        ((pushHetMultiSession F).relabel eIn eOut))) aux f_joint).eval :=
  run_eq_of_two_sided (by omega) aux
    (eval_run_plugSystem_parHet_demux_le F eIn eOut aux ctx) hnone hfuel

/-- Boolean `exec` companion of `eval_run_plugSystem_parHet_demux_eq`. -/
theorem eval_exec_plugSystem_parHet_demux_eq
    (ctx : AmbientContext envSig outSig jointSig) {f_joint f_demux : ℕ}
    (hnone : (run (plugSystem ctx (singleSubSystem
      ((pushHetMultiSession F).relabel eIn eOut))) aux f_joint).eval none = 0)
    (hfuel : f_joint * 3 ≤ f_demux) :
    (exec (plugSystem ctx ((portRouterContext eIn.symm eOut).plugSub
        (parHetSessionSubSystem F))) aux f_demux).eval =
      (exec (plugSystem ctx (singleSubSystem
        ((pushHetMultiSession F).relabel eIn eOut))) aux f_joint).eval := by
  rw [eval_exec, eval_exec, eval_run_plugSystem_parHet_demux_eq F eIn eOut aux ctx hnone hfuel]

/-- **One-sided factor-`5` round-trip cancellation for `parHetSessionSubSystem`**: inverse
`portRouterContext` demux/mux layers preserve `run` at every `f_rt ≥ f_par * 5` assuming zero
timeout only on the unwrapped run. -/
theorem eval_run_plugSystem_parHet_roundtrip_eq
    (ctx : AmbientContext envSig outSig (hetMultiPortSig sig)) {f_par f_rt : ℕ}
    (hnone : (run (plugSystem ctx (parHetSessionSubSystem F)) aux f_par).eval none = 0)
    (hfuel : f_par * 5 ≤ f_rt) :
    (run (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub
        ((portRouterContext eIn.symm eOut).plugSub (parHetSessionSubSystem F)))) aux f_rt).eval =
      (run (plugSystem ctx (parHetSessionSubSystem F)) aux f_par).eval :=
  let c := subBurstCouplingHetEagerToDemux F eIn eOut
  run_eq_of_two_sided (k := 5) (by omega) aux
    (eval_run_burst_le (stepBurstSimParHetOfJointCoupling ctx eIn eOut c).toBurstSim aux
      (exists_init_coupling_parHetOfJointCoupling ctx eIn eOut c aux)) hnone hfuel

end MuxEquiv

/-! ### Section 3: Congruence, `Fin m` hybrid composition, and factor-`1` replacement -/

section Composition

variable {Out : Type} [DecidableEq Out] [FinEnum Out] {m : ℕ}
  {envSig : PortSig} {outSig : Out → PortSig} {sig : Fin m → PortSig}
  (ctx : AmbientContext envSig outSig (hetMultiPortSig sig))

/-- **Per-session `(1, 1)` congruence for `pushHetMultiSession`**: a dependent family of `(1, 1)`
`SubBurstCoupling`s yields identical `run` distributions at every fuel in any `AmbientContext`. -/
theorem eval_run_plugSystem_pushHetMultiSession_congr
    {F₁ F₂ : (j : Fin m) → PushComponent (sig j)}
    (c : (j : Fin m) → SubBurstCoupling (singleSubSystem (F₁ j)) (singleSubSystem (F₂ j)) 1 1)
    (aux : List Bool) (fuel : ℕ) :
    (run (plugSystem ctx (singleSubSystem (pushHetMultiSession F₁))) aux fuel).eval =
      (run (plugSystem ctx (singleSubSystem (pushHetMultiSession F₂))) aux fuel).eval := by
  rw [← eval_run_plugSystem_parHetSession_eq_pushHetMultiSession,
    ← eval_run_plugSystem_parHetSession_eq_pushHetMultiSession]
  have hhyb : ∀ k, k ≤ m →
      (run (plugSystem ctx (parHetSessionSubSystem (Game.hybridFamily F₁ F₂ k))) aux fuel).eval =
        (run (plugSystem ctx (parHetSessionSubSystem F₁)) aux fuel).eval := by
    intro k
    induction k with
    | zero => exact fun _ => by rw [Game.hybridFamily_zero]
    | succ k ih =>
      intro hk
      let j : Fin m := ⟨k, hk⟩
      have h1 := eval_run_plugSystem_hetSlotSubCtx ctx (Game.hybridFamily F₁ F₂ j.val) j (F₁ j)
        aux fuel
      have h2 := eval_run_plugSystem_hetSlotSubCtx ctx (Game.hybridFamily F₁ F₂ j.val) j (F₂ j)
        aux fuel
      rw [Game.update_hybridFamily_real] at h1
      rw [Game.update_hybridFamily_ideal] at h2
      refine h2.symm.trans ((eval_run_burst_eq_of_one
        (stepBurstSimPlugSystemOfOne (hetSlotCtx ctx F₁ F₂ j) (c j)
          (fun p => ⟨(), p, rfl, rfl⟩) (fun p => ⟨(), p, rfl, rfl⟩)).toBurstSim aux fuel
        (exists_init_coupling_plugSystem_of_one (hetSlotCtx ctx F₁ F₂ j) (c j)
          (fun p => ⟨(), p, rfl, rfl⟩) (fun p => ⟨(), p, rfl, rfl⟩) aux)).symm.trans
        (h1.trans (ih (Nat.le_of_succ_le hk))))
  simpa only [Game.hybridFamily_self] using (hhyb m le_rfl).symm

/-- **Unconditional exact-fuel `Fin m` hybrid telescoping** into `hetSlotCtx ctx F₁ F₂ j` (no
`OuterExitsWithin` premise; `0` when `m = 0`). -/
theorem advantage_plugSystem_parHetSession_le_sum
    (F₁ F₂ : (j : Fin m) → PushComponent (sig j)) (aux : List Bool) (fuel : ℕ) :
    Game.advantage
        (typedPushGame (plugSystem ctx (parHetSessionSubSystem F₁)) aux fuel)
        (typedPushGame (plugSystem ctx (parHetSessionSubSystem F₂)) aux fuel) ≤
      ∑ j : Fin m, Game.advantage
        (typedPushGame (plugSystem (hetSlotCtx ctx F₁ F₂ j) (singleSubSystem (F₁ j))) aux fuel)
        (typedPushGame (plugSystem (hetSlotCtx ctx F₁ F₂ j) (singleSubSystem (F₂ j)))
          aux fuel) := by
  let g (k : ℕ) : Game :=
    typedPushGame (plugSystem ctx (parHetSessionSubSystem (Game.hybridFamily F₁ F₂ k))) aux fuel
  have htel := Game.advantage_hybrid_le_sum g m
  rw [(Fin.sum_univ_eq_sum_range (fun k => Game.advantage (g k) (g (k + 1))) m).symm] at htel
  simp only [g, Game.hybridFamily_zero, Game.hybridFamily_self] at htel
  refine htel.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  dsimp only [typedPushGame, hetSlotCtx]
  rw [eval_exec, eval_exec, eval_exec, eval_exec,
    eval_run_plugSystem_hetSlotSubCtx ctx _ j (F₁ j) aux fuel,
    eval_run_plugSystem_hetSlotSubCtx ctx _ j (F₂ j) aux fuel,
    Game.update_hybridFamily_real, Game.update_hybridFamily_ideal]

/-- **Absorbed `Fin m` hybrid bound**: under per-slot `OuterExitsWithin` at `k_out j` and
`n j * k_out j ≤ fuel`, reduces to `m` standalone `subSystemGame` advantages against `hetSlotHopEnv`
plus per-slot `max` timeout tails (via `advantage_plugSystem_le_of_absorbEnv`). -/
theorem advantage_plugSystem_parHetSession_le_sum_absorb
    (F₁ F₂ : (j : Fin m) → PushComponent (sig j))
    {Inv : (j : Fin m) → AbsorbState (hetSlotCtx ctx F₁ F₂ j) → Prop} {k_out n : Fin m → ℕ}
    (hOuter : ∀ j, (hetSlotCtx ctx F₁ F₂ j).OuterExitsWithin (Inv j) (k_out j))
    (aux : List Bool) {fuel : ℕ} (hfuel : ∀ j, n j * k_out j ≤ fuel) :
    Game.advantage
        (typedPushGame (plugSystem ctx (parHetSessionSubSystem F₁)) aux fuel)
        (typedPushGame (plugSystem ctx (parHetSessionSubSystem F₂)) aux fuel) ≤
      ∑ j : Fin m,
        let Zj := hetSlotHopEnv ctx F₁ F₂ (k_out j) j
        (Game.advantage (subSystemGame (singleSubSystem (F₁ j)) (Zj, aux) (n j))
            (subSystemGame (singleSubSystem (F₂ j)) (Zj, aux) (n j)) +
          max (Game.succProbability (typedPushTimeoutGame ((singleSubSystem (F₁ j)).close Zj)
                aux (n j)))
            (Game.succProbability (typedPushTimeoutGame ((singleSubSystem (F₂ j)).close Zj)
                aux (n j)))) :=
  (advantage_plugSystem_parHetSession_le_sum ctx F₁ F₂ aux fuel).trans
    (Finset.sum_le_sum fun j _ => advantage_plugSystem_le_of_absorbEnv (hetSlotCtx ctx F₁ F₂ j)
      (singleSubSystem (F₁ j)) (singleSubSystem (F₂ j)) (hOuter j) aux (n j) (hfuel j) (hfuel j))

/-- **Concrete `Fin m` heterogeneous hybrid composition (with per-slot `max` timeout tails)**: lifts
per-slot standalone `subSystemGame` `ε j`-indistinguishability to `parHetSessionSubSystem F₁` vs.
`F₂` via `hetSlotHopEnv`. Discharge `hTransfer` for `EnvComponent.IsBounded` via
`isBounded_hetSlotHopEnv`. -/
theorem typedPush_parHetSession_indistinguishableWithin {ResourceOut : Type*}
    {ResourceSub : Fin m → Type*} {F₁ F₂ : (j : Fin m) → PushComponent (sig j)}
    {Inv : (j : Fin m) → AbsorbState (hetSlotCtx ctx F₁ F₂ j) → Prop} {k_out : Fin m → ℕ}
    (hOuter : ∀ j, (hetSlotCtx ctx F₁ F₂ j).OuterExitsWithin (Inv j) (k_out j))
    {WithinOut : ℕ → ResourceOut → List Bool → Prop}
    {WithinSub : (j : Fin m) → ℕ → ResourceSub j → EnvComponent (sig j).dual × List Bool → Prop}
    {mapRes : (j : Fin m) → ℕ → ResourceOut → ResourceSub j}
    {ε : (j : Fin m) → ℕ → ResourceSub j → ℝ≥0}
    {tail₁ tail₂ : Fin m → ℕ → ResourceOut → ℝ≥0}
    (hSlot : ∀ j, Game.IndistinguishableWithin (subSystemGame (singleSubSystem (F₁ j)))
      (subSystemGame (singleSubSystem (F₂ j))) (WithinSub j) (ε j))
    (hTransfer : ∀ j n r aux, WithinOut n r aux →
      WithinSub j n (mapRes j n r) (hetSlotHopEnv ctx F₁ F₂ (k_out j) j, aux))
    (f : ℕ → ℕ) (hf : ∀ j n r aux, WithinOut n r aux → n * k_out j ≤ f n)
    (hTail₁ : ∀ j, Game.SuccWithin (typedPushTimeoutGame ((singleSubSystem (F₁ j)).close
      (hetSlotHopEnv ctx F₁ F₂ (k_out j) j))) WithinOut (tail₁ j))
    (hTail₂ : ∀ j, Game.SuccWithin (typedPushTimeoutGame ((singleSubSystem (F₂ j)).close
      (hetSlotHopEnv ctx F₁ F₂ (k_out j) j))) WithinOut (tail₂ j)) :
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame (plugSystem ctx (parHetSessionSubSystem F₁)) aux (f n))
      (fun aux n => typedPushGame (plugSystem ctx (parHetSessionSubSystem F₂)) aux (f n))
      WithinOut
      (fun n r => ∑ j : Fin m, (ε j n (mapRes j n r) + max (tail₁ j n r) (tail₂ j n r))) :=
  fun n r aux hw =>
    (advantage_plugSystem_parHetSession_le_sum_absorb ctx F₁ F₂ hOuter aux
      (fun j => hf j n r aux hw)).trans
      (Finset.sum_le_sum fun j _ => add_le_add (hSlot j n (mapRes j n r) _ (hTransfer j n r aux hw))
        (max_le_max (hTail₁ j n r aux hw) (hTail₂ j n r aux hw)))

variable {Sub : Type} [DecidableEq Sub] [FinEnum Sub] {jointSig : PortSig}
  {subSig : Sub → PortSig} (F : (j : Fin m) → PushComponent (sig j))
  (eIn : PortInput (hetMultiPortSig sig) ≃ PortInput jointSig)
  (eOut : PortInput (hetMultiPortSig sig).dual ≃ PortInput jointSig.dual)

/-- Lift an arbitrary `BurstSim` from relabeled lazy `pushHetMultiSession F` to `πHat` inside
`ctx.compose (portRouterContext eIn eOut.symm)` to concrete `Game.IndistinguishableWithin` against
`parHetSessionSubSystem F` at fuel `(3 * k) * n`. -/
theorem typedPush_parHet_burstSim_indistinguishableWithin {Resource : Type*} {k : ℕ}
    (πHat : SubSystem jointSig subSig)
    {Within : ℕ → Resource → List Bool → Prop} {tail : ℕ → Resource → ℝ≥0}
    (bs : BurstSim
      (plugSystem (ctx.compose (portRouterContext eIn eOut.symm))
        (singleSubSystem ((pushHetMultiSession F).relabel eIn eOut)))
      (plugSystem (ctx.compose (portRouterContext eIn eOut.symm)) πHat) k)
    (hInit : ∀ n r aux, Within n r aux →
      ∃ μ₀ : PMF (SystemState (plugSystem (ctx.compose (portRouterContext eIn eOut.symm))
            (singleSubSystem ((pushHetMultiSession F).relabel eIn eOut))) ×
          SystemState (plugSystem (ctx.compose (portRouterContext eIn eOut.symm)) πHat)),
        (∀ st ∈ μ₀.support, bs.Rel (SchedulerState.initial aux, st.1)
          (SchedulerState.initial aux, st.2)) ∧
        μ₀.map Prod.fst = (initSystem (plugSystem (ctx.compose (portRouterContext eIn eOut.symm))
          (singleSubSystem ((pushHetMultiSession F).relabel eIn eOut)))).eval ∧
        μ₀.map Prod.snd =
          (initSystem (plugSystem (ctx.compose (portRouterContext eIn eOut.symm)) πHat)).eval)
    (hTail : Game.SuccWithin (typedPushTimeoutGame (plugSystem ctx (parHetSessionSubSystem F)))
      Within tail) :
    Game.IndistinguishableWithin
      (typedPushGame (plugSystem ctx (parHetSessionSubSystem F)))
      (fun aux n => typedPushGame
        (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub πHat)) aux ((3 * k) * n))
      Within tail := by
  intro n r aux hw
  have hm := eval_run_plugSystem_parHet_portRouter_le F eIn eOut aux ctx
  have hb := eval_run_burst_le bs aux (hInit n r aux hw)
  let sPar := plugSystem ctx (parHetSessionSubSystem F)
  let sHat := plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub πHat)
  have hlo : (run sPar aux n).eval (some true) ≤ (run sHat aux ((3 * k) * n)).eval (some true) := by
    rw [show (3 * k) * n = n * 3 * k by ring, ← eval_run_plugSystem_compose]
    exact (hm.1 n true).trans ((congrArg (· (some true))
      (eval_run_plugSystem_compose ..).symm).le.trans (hb.1 (n * 3) true))
  have hhi : (run sHat aux ((3 * k) * n)).eval (some true) ≤
      (run sPar aux n).eval (some true) + (run sPar aux n).eval none := by
    cases k with
    | zero => simp [sHat, eval_run_zero]
    | succ k =>
      rw [← eval_run_plugSystem_compose]
      exact (hb.2 _ true).trans ((congrArg (· (some true))
        (eval_run_plugSystem_compose ..)).le.trans ((hm.2 _ true).trans
          (eval_run_some_le_add_none sPar aux (Nat.le_mul_of_pos_left n (by omega)) true)))
  have hadv := Game.advantage_le_of_apply_le (game1 := typedPushGame sPar aux n)
    (game2 := typedPushGame sHat aux ((3 * k) * n)) (PMF.apply_ne_top (run sPar aux n).eval none)
    (by simpa only [eval_typedPushGame_true] using hlo.trans le_self_add)
    (by simpa only [eval_typedPushGame_true] using hhi)
  have ht := hTail n r aux hw
  rw [Game.succProbability, eval_typedPushTimeoutGame_true] at ht
  exact NNReal.coe_le_coe.mp (hadv.trans (NNReal.coe_le_coe.mpr ht))

/-- **Pointwise factor-`1` multiplexed composition**: for outer-burst-bounded `ctx` (`k_out`) and
`f₁, f₂ ≥ n * (3 * k_out)`, bounds `πHat` vs. `parHetSessionSubSystem F` by the standalone
`subSystemGame` advantage against relabeled lazy `pushHetMultiSession F` plus `max` timeout tail. -/
theorem advantage_plugSystem_parHet_portRouter_le (πHat : SubSystem jointSig subSig)
    {InvOut : AbsorbState ctx → Prop} {k_out f₁ f₂ : ℕ}
    (hOuter : ctx.OuterExitsWithin InvOut k_out) (aux : List Bool) (n : ℕ)
    (hf₁ : n * (3 * k_out) ≤ f₁) (hf₂ : n * (3 * k_out) ≤ f₂) :
    let Z' := (portRouterEnvCtx (ctx.absorbEnv k_out) eIn eOut.symm).absorbEnv 3
    let fHat := singleSubSystem ((pushHetMultiSession F).relabel eIn eOut)
    Game.advantage
        (typedPushGame (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub πHat)) aux f₁)
        (typedPushGame (plugSystem ctx (parHetSessionSubSystem F)) aux f₂) ≤
      Game.advantage (subSystemGame πHat (Z', aux) n) (subSystemGame fHat (Z', aux) n) +
      max (Game.succProbability (typedPushTimeoutGame (πHat.close Z') aux n))
        (Game.succProbability (typedPushTimeoutGame (fHat.close Z') aux n)) := by
  intro Z' fHat
  let rCtx := portRouterEnvCtx (ctx.absorbEnv k_out) eIn eOut.symm
  have hk : 1 ≤ k_out := by
    obtain ⟨a, ha⟩ := ctx.initAbsorbState.eval.support_nonempty
    cases k_out with
    | zero =>
      exact (hOuter.2 .resume a (hOuter.1 a ha) (none, a)
        (by simp [AmbientContext.runOuterBurst])).elim
    | succ _ => exact Nat.succ_pos _
  have hcl {S : Type} {sS : S → PortSig} (sub : SubSystem jointSig sS) :
      ((portRouterContext eIn eOut.symm).plugSub sub).close (ctx.absorbEnv k_out) =
        plugSystem rCtx sub :=
    congrArg₂ (TypedSystem.mk (ctx.absorbEnv k_out)) (funext fun | .inl _ | .inr _ => rfl)
      (congrArg (Wiring.mk _) (funext fun | .inl _ | .inr _ => rfl))
  have hR := outerExitsWithin_portRouterEnvCtx (ctx.absorbEnv k_out) eIn eOut.symm
  have hπ := hcl πHat ▸ eval_run_absorbEnv_le ctx ((portRouterContext eIn eOut.symm).plugSub πHat)
    hOuter aux
  have hF := hcl fHat ▸ eval_run_absorbEnv_le ctx ((portRouterContext eIn eOut.symm).plugSub fHat)
    hOuter aux
  have hm := eval_run_plugSystem_parHet_portRouter_le F eIn eOut aux ctx
  have h3 {f : ℕ} (hf : n * (3 * k_out) ≤ f) : n * 3 ≤ f :=
    (Nat.le_mul_of_pos_right (n * 3) hk).trans (by rwa [Nat.mul_assoc])
  have htr {N₁ N₂ : Type} [DecidableEq N₁] [FinEnum N₁] [DecidableEq N₂] [FinEnum N₂]
      {e₁ e₂ : PortSig} {s₁ : N₁ → PortSig} {s₂ : N₂ → PortSig}
      {S₁ : TypedSystem e₁ s₁} {S₂ : TypedSystem e₂ s₂} {a b : ℕ}
      (h : (run S₁ aux a).eval (some true) ≤ (run S₂ aux b).eval (some true)) :
      (Game.succProbability (typedPushGame S₁ aux a) : ℝ) ≤
        Game.succProbability (typedPushGame S₂ aux b) := by
    simpa only [Game.coe_succProbability, eval_typedPushGame_true] using
      ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
  have hA₁ : (Game.advantage (typedPushGame (plugSystem rCtx πHat) aux f₁)
      (typedPushGame (plugSystem rCtx fHat) aux (n * 3)) : ℝ) ≤ _ :=
    NNReal.coe_le_coe.mpr (advantage_plugSystem_le_of_absorbEnv rCtx πHat fHat hR aux n
      (h3 hf₁) le_rfl)
  have hA₂ : (Game.advantage (typedPushGame (plugSystem rCtx πHat) aux (n * 3))
      (typedPushGame (plugSystem rCtx fHat) aux (f₂ * 3)) : ℝ) ≤ _ :=
    NNReal.coe_le_coe.mpr (advantage_plugSystem_le_of_absorbEnv rCtx πHat fHat hR aux n
      le_rfl ((h3 hf₂).trans (by omega)))
  rw [Game.coe_advantage] at hA₁ hA₂
  rw [abs_sub_comm] at hA₂
  rw [← NNReal.coe_le_coe, Game.coe_advantage]
  have hπl := htr ((hπ.1 (n * 3) true).trans
    (eval_run_some_mono _ aux (by rwa [Nat.mul_assoc] : n * 3 * k_out ≤ f₁) true))
  have hFl := htr (((hF.1 (n * 3) true).trans
    (eval_run_some_mono _ aux (by rwa [Nat.mul_assoc] : n * 3 * k_out ≤ f₂) true)).trans
    (hm.2 f₂ true))
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_sub (htr (hπ.2 f₁ true)) hFl).trans ((le_abs_self _).trans hA₁),
      (sub_le_sub (htr ((hm.1 f₂ true).trans (hF.2 (f₂ * 3) true))) hπl).trans
        ((le_abs_self _).trans hA₂)⟩

variable {ResourceOut ResourceSub : Type*} {πHat : SubSystem jointSig subSig}
  {InvOut : AbsorbState ctx → Prop} {k_out : ℕ}
  {WithinOut : ℕ → ResourceOut → List Bool → Prop}
  {WithinSub : ℕ → ResourceSub → EnvComponent jointSig.dual × List Bool → Prop}
  {mapRes : ℕ → ResourceOut → ResourceSub} {ε : ℕ → ResourceSub → ℝ≥0}

/-- **Concrete factor-`1` heterogeneous multiplexed composition (with `max` timeout tail)**. -/
theorem typedPush_parHet_portRouter_indistinguishableWithin_tail
    (hOuter : ctx.OuterExitsWithin InvOut k_out) {tail₁ tail₂ : ℕ → ResourceOut → ℝ≥0}
    (hSub : Game.IndistinguishableWithin (subSystemGame πHat)
      (subSystemGame (singleSubSystem ((pushHetMultiSession F).relabel eIn eOut))) WithinSub ε)
    (hTransfer : ∀ n r aux, WithinOut n r aux → WithinSub n (mapRes n r)
      ((portRouterEnvCtx (ctx.absorbEnv k_out) eIn eOut.symm).absorbEnv 3, aux))
    (f₁ f₂ : ℕ → ℕ) (hf₁ : ∀ n r aux, WithinOut n r aux → n * (3 * k_out) ≤ f₁ n)
    (hf₂ : ∀ n r aux, WithinOut n r aux → n * (3 * k_out) ≤ f₂ n)
    (hTail₁ : Game.SuccWithin (typedPushTimeoutGame (πHat.close
      ((portRouterEnvCtx (ctx.absorbEnv k_out) eIn eOut.symm).absorbEnv 3))) WithinOut tail₁)
    (hTail₂ : Game.SuccWithin (typedPushTimeoutGame
      ((singleSubSystem ((pushHetMultiSession F).relabel eIn eOut)).close
        ((portRouterEnvCtx (ctx.absorbEnv k_out) eIn eOut.symm).absorbEnv 3))) WithinOut tail₂) :
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame
        (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub πHat)) aux (f₁ n))
      (fun aux n => typedPushGame (plugSystem ctx (parHetSessionSubSystem F)) aux (f₂ n))
      WithinOut (fun n r => ε n (mapRes n r) + max (tail₁ n r) (tail₂ n r)) := fun n r aux hw =>
  (advantage_plugSystem_parHet_portRouter_le ctx F eIn eOut πHat hOuter aux n
    (hf₁ n r aux hw) (hf₂ n r aux hw)).trans
    (add_le_add (hSub n (mapRes n r) _ (hTransfer n r aux hw))
      (max_le_max (hTail₁ n r aux hw) (hTail₂ n r aux hw)))

/-- **Concrete factor-`1` heterogeneous multiplexed composition (exact zero-timeout)**. -/
theorem typedPush_parHet_portRouter_indistinguishableWithin
    (hOuter : ctx.OuterExitsWithin InvOut k_out)
    (hSub : Game.IndistinguishableWithin (subSystemGame πHat)
      (subSystemGame (singleSubSystem ((pushHetMultiSession F).relabel eIn eOut))) WithinSub ε)
    (hTransfer : ∀ n r aux, WithinOut n r aux → WithinSub n (mapRes n r)
      ((portRouterEnvCtx (ctx.absorbEnv k_out) eIn eOut.symm).absorbEnv 3, aux))
    (f₁ f₂ : ℕ → ℕ) (hf₁ : ∀ n r aux, WithinOut n r aux → n * (3 * k_out) ≤ f₁ n)
    (hf₂ : ∀ n r aux, WithinOut n r aux → n * (3 * k_out) ≤ f₂ n)
    (hnone₁ : ∀ n r aux, WithinOut n r aux → (run (πHat.close
      ((portRouterEnvCtx (ctx.absorbEnv k_out) eIn eOut.symm).absorbEnv 3)) aux n).eval none = 0)
    (hnone₂ : ∀ n r aux, WithinOut n r aux → (run
      ((singleSubSystem ((pushHetMultiSession F).relabel eIn eOut)).close
        ((portRouterEnvCtx (ctx.absorbEnv k_out) eIn eOut.symm).absorbEnv 3)) aux n).eval
      none = 0) :
    Game.IndistinguishableWithin
      (fun aux n => typedPushGame
        (plugSystem ctx ((portRouterContext eIn eOut.symm).plugSub πHat)) aux (f₁ n))
      (fun aux n => typedPushGame (plugSystem ctx (parHetSessionSubSystem F)) aux (f₂ n))
      WithinOut (fun n r => ε n (mapRes n r)) := by
  simpa only [max_self, add_zero] using
    typedPush_parHet_portRouter_indistinguishableWithin_tail ctx F eIn eOut hOuter hSub hTransfer
      f₁ f₂ hf₁ hf₂ (tail₁ := fun _ _ => 0) (tail₂ := fun _ _ => 0)
      (fun n r aux hw => by
        simp [Game.succProbability, eval_typedPushTimeoutGame_true, hnone₁ n r aux hw])
      (fun n r aux hw => by
        simp [Game.succProbability, eval_typedPushTimeoutGame_true, hnone₂ n r aux hw])

end Composition

/-! ### Section 4: Lazy and parallel pull-to-push bridges -/

section PullBridges

/-- **Native-adversary pull-to-push bridge to `UC.hetSessionRouter`**: for every `m : ℕ`, every
`fuel : ℕ`, and arbitrary native push `A` and `Z` (including on `UC.corruptRouter`-refused
queries), relabeling lazy `pushHetMultiSession (fun j => ucProtoComp (σ j) κ C)` onto the
two-channel `ucHetProtoSig` matches `ucHetSessionRouterComp σ κ C` identically in `execSystem`. -/
theorem eval_run_execSystem_pushHetMultiSession_ucProtoComp {m n : ℕ}
    {SubIn SubOut NQ NR : Fin m → Type} {AdvQ AdvR : Type}
    (σ : (j : Fin m) → UC.Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n))
    (A : PushComponent (pushAdvSig AdvQ AdvR
      (HetSessionMsg fun j => UC.RoutedNetQ n (SubIn j) (NQ j))
      (HetSessionMsg fun j => UC.RoutedNetR (SubOut j) (NR j))))
    (Z : EnvComponent (pushEnvSig (HetSessionMsg fun j => Fin n × SubIn j)
      (HetSessionMsg fun j => Option (SubOut j)) AdvQ AdvR))
    (aux : List Bool) (fuel : ℕ) :
    (run (execSystem ((pushHetMultiSession fun j => ucProtoComp (σ j) κ C).relabel
        (hetProtoInputEquiv _ _ _ _) (hetProtoOutputEquiv _ _ _ _)) A Z) aux fuel).eval =
      (run (execSystem (ucHetSessionRouterComp σ κ C) A Z) aux fuel).eval := by
  let eIn := hetProtoInputEquiv (fun j => Fin n × SubIn j) (fun j => Option (SubOut j))
    (fun j => UC.RoutedNetQ n (SubIn j) (NQ j)) (fun j => UC.RoutedNetR (SubOut j) (NR j))
  let eOut := hetProtoOutputEquiv (fun j => Fin n × SubIn j) (fun j => Option (SubOut j))
    (fun j => UC.RoutedNetQ n (SubIn j) (NQ j)) (fun j => UC.RoutedNetR (SubOut j) (NR j))
  let ctx : AmbientContext _ (fun _ : Unit => pushAdvSig AdvQ AdvR _ _)
      (ucHetProtoSig n SubIn SubOut NQ NR) :=
    { env := Z, outComp := fun _ => A
      fromEnv := fun | .partyQuery => .toSub .partyQuery | .advQuery => .toOuter () .advQuery
      fromOuter := fun | (), .advReply => .toEnv .advReply | (), .netQuery => .toSub .netQuery
      fromSub := fun | .partyReply => .toEnv .partyReply | .netReply => .toNode () .netReply }
  let e : Unit ⊕ Unit ≃ PushRole :=
    ⟨fun | .inl () => .adv | .inr () => .proto, fun | .adv => .inl () | .proto => .inr (),
      fun | .inl () | .inr () => rfl, fun | .adv | .proto => rfl⟩
  have hSig : (fun r => Sum.elim (fun _ : Unit => pushAdvSig AdvQ AdvR _ _)
      (fun _ : Unit => ucHetProtoSig n SubIn SubOut NQ NR) (e.symm r)) =
      pushNodeSig _ _ AdvQ AdvR _ _ := funext fun | .adv | .proto => rfl
  have hplug (P : PushComponent (ucHetProtoSig n SubIn SubOut NQ NR)) :
      (run (execSystem P A Z) aux fuel).eval =
        (run (plugSystem ctx (singleSubSystem P)) aux fuel).eval := by
    rw [← eval_run_reindexSystem e]
    refine (congrArg ProbComp.eval (run_congr_sig hSig
      (reindexSystem e (plugSystem ctx (singleSubSystem P))) (execSystem P A Z) rfl
      (fun | .adv | .proto => HEq.rfl)
      (fun q => by cases q <;> exact reindexDest_toNode_heq e hSig rfl HEq.rfl)
      (fun i p₁ _ hp => ?_) aux fuel)).symm
    cases i <;> cases eq_of_heq hp <;> cases p₁ <;>
      first | exact reindexDest_toEnv_heq e hSig | exact reindexDest_toNode_heq e hSig rfl HEq.rfl
  rw [hplug, hplug, eval_run_plugSystem_pushHet_relabel_eq_eager ctx _ eIn eOut]
  refine eval_run_single_of_kernel ctx (fun sl => PMF.pure (PushHetSessionState.mk sl ∅))
    (by simp [PushComponent.relabel, pushHetMultiSessionEager, ucHetSessionRouterComp,
      UC.hetSessionRouter, SSP.parFinDep, UC.corruptRouter, ucProtoComp, ← PMF.bind_pure_comp,
      Function.comp_def])
    (fun inp sl => ?_) aux fuel
  rcases inp with ⟨_ | _, ⟨j, req⟩⟩ <;>
    simp only [PushComponent.relabel, eIn, eOut, hetProtoInputEquiv, hetProtoOutputEquiv,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, pushHetMultiSessionEager, ucHetSessionRouterComp,
      UC.hetSessionRouter, SSP.parFinDep, StateT.run, ucProtoComp, Finset.notMem_empty,
      ↓reduceIte, Machine.closeProgram_map, pmf_norm, Function.comp_def] <;>
    rfl

/-- **Lazy pull-to-push bridge for `UC.hetSessionRouter.run`**: running lazy
`pushHetMultiSession (fun j => ucProtoComp (σ j) κ C)` against `ucHetEnvComp prog` at
`2 * b + 1 ≤ fuel` matches `(UC.hetSessionRouter C fun j => σ j κ C).run (prog z)`. -/
theorem eval_run_pushHetMultiSession_ucHetEnvComp {m n : ℕ}
    {SubIn SubOut NQ NR : Fin m → Type}
    (σ : (j : Fin m) → UC.Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (κ : ℕ) (C : Finset (Fin n))
    (prog : List Bool → ProbOracleComp (UC.hetSessionSpec n SubIn SubOut
      (fun j => UC.RoutedNetQ n (SubIn j) (NQ j))
      (fun j => UC.RoutedNetR (SubOut j) (NR j))) Bool)
    (z : List Bool) {b fuel : ℕ} (hb : ProbOracleComp.IsQueryBounded (prog z) b)
    (hfuel : 2 * b + 1 ≤ fuel) :
    (run ((singleSubSystem (pushHetMultiSession fun j => ucProtoComp (σ j) κ C)).close
        (ucHetEnvComp prog)) z fuel).eval =
      ((UC.hetSessionRouter C fun j => σ j κ C).run (prog z)).eval.map some := by
  rw [eval_run_close_eq_bare, eval_run_plugSystem_pushHetMultiSession_eq_eager,
    ← eval_run_close_eq_bare]
  exact eval_run_pushHetMultiSessionEager_ucHetEnvComp σ κ C prog z hb hfuel

/-- **Direct bridge from `parHetSessionSubSystem` to `UC.exec (UC.composeHetFamily ρ σ)`**: closing
the `m` independent push nodes `ucProtoComp (σ j) κ C` with
`ucHetEnvComp (UC.absorbHetMultiHybrid C ρ Z κ)` at `2 * (max 1 tρ * bZ) + 1 ≤ fuel` yields the
exact output distribution of `UC.exec (UC.composeHetFamily ρ σ) (UC.dummyAdversary n _ _) C Z κ z`.
-/
theorem eval_exec_parHetSession_eq_composeHetFamily_dummy {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut NQ NR : Fin m → Type}
    (ρ : UC.HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (σ : (j : Fin m) → UC.Protocol n (SubIn j) (SubOut j) (NQ j) (NR j))
    (C : Finset (Fin n))
    (Z : UC.Environment n In Out
      (UC.RoutedNetQ n In (UC.HetMultiNetQ m NetQ fun i => UC.RoutedNetQ n (SubIn i) (NQ i)))
      (UC.RoutedNetR Out (NetR ⊕ ((i : Fin m) × UC.RoutedNetR (SubOut i) (NR i)))))
    (κ : ℕ) (z : List Bool) {bZ tρ fuel : ℕ}
    (hZ : ProbOracleComp.IsQueryBounded (Z κ z) bZ)
    (hρ : (ρ κ C).IsExtQueryBounded tρ) (hfuel : 2 * (max 1 tρ * bZ) + 1 ≤ fuel) :
    (exec ((parHetSessionSubSystem fun j => ucProtoComp (σ j) κ C).close
        (ucHetEnvComp (UC.absorbHetMultiHybrid C ρ Z κ))) z fuel).eval =
      (UC.exec (UC.composeHetFamily ρ σ) (UC.dummyAdversary n _ _) C Z κ z).eval := by
  have hlift {α : Type} {p : ProbOracleComp (UC.hetMultiPartySpec m n SubIn SubOut) α}
      (hp : ProbOracleComp.IsQueryBounded p tρ) :
      ProbOracleComp.IsQueryBounded
        (UC.liftHetMultiParty (NQ := fun i => UC.RoutedNetQ n (SubIn i) (NQ i))
          (NR := fun i => UC.RoutedNetR (SubOut i) (NR i)) p) (max 1 tρ) :=
    (hp.interpret fun
      | .inl k => OracleComp.IsCostBounded.query (Sum.inl k)
      | .inr _ => OracleComp.IsCostBounded.query (Sum.inr _)).mono (le_max_right _ _)
  let W := UC.pkgMultiHybridWrap (NQ := fun i => UC.RoutedNetQ n (SubIn i) (NQ i))
    (UC.hetReplyPkg m SubOut NR).inj (ρ κ C)
  have hW : (UC.routeCorrupt C W).IsExtQueryBounded (max 1 tρ) := fun q (s : (ρ κ C).State) => by
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | oq | ⟨j, sq⟩ <;>
      dsimp only [UC.routeCorrupt, UC.routeNet, W, UC.pkgMultiHybridWrap]
    · split_ifs
      · exact .pure _ _
      · exact hlift (hρ (.inl (i, x)) s)
    · split_ifs
      · rw [StateT.run_map]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hlift (hρ (.inl (i, x)) s))
      · exact .pure _ _
    · rw [StateT.run_map]
      refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
      change ProbOracleComp.IsQueryBounded
        (UC.liftHetMultiParty ((Sum.inl <$> (ρ κ C).handle (.inr oq)).run s)) (max 1 tρ)
      rw [StateT.run_map, UC.liftHetMultiParty_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hlift (hρ (.inr oq) s))
    · rw [StateT.run_map, StateT.run_lift, bind_pure_comp, Functor.map_map, Functor.map_map]
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.query _)).mono (le_max_left _ _)
  rw [eval_exec, eval_run_close_eq_bare, eval_run_plugSystem_parHetSession_eq_pushHetMultiSession,
    ← eval_run_close_eq_bare, eval_run_pushHetMultiSession_ucHetEnvComp σ κ C _ z
      (Machine.isExtQueryBounded_link hW hZ) hfuel, PMF.map_comp, UC.exec_composeHetFamily_dummy]
  exact PMF.map_id _

end PullBridges

/-! ### Section 5: Concise closed non-vacuity and boundary witnesses -/

section Witnesses

private abbrev exSig : Fin 2 → PortSig
  | ⟨0, _⟩ => { InPort := Unit, inMsg := fun _ => Bool, OutPort := Unit, outMsg := fun _ => Bool }
  | ⟨_ + 1, _⟩ => { InPort := Bool, inMsg := fun _ => ℕ, OutPort := Unit, outMsg := fun _ => ℕ }

private def exFam : (j : Fin 2) → PushComponent (exSig j)
  | ⟨0, _⟩ => PushComponent.stateless fun ⟨(), b⟩ => if (b : Bool) then .emit () true else .halt
  | ⟨_ + 1, _⟩ => PushComponent.ofPure ℕ 0 fun ⟨add, k⟩ s =>
      if (add : Bool) then (.emit () (s + (k : ℕ)), s + (k : ℕ)) else (.emit () s, s)

private def exHaltEnv : EnvComponent (hetMultiPortSig exSig).dual :=
  EnvComponent.ofPure ℕ 0 fun d k => match d, k with
    | .start _, _ => (.emit ⟨0, ()⟩ false, 1)
    | .resume, 1 => (.emit ⟨0, ()⟩ true, 2)
    | .resume, 2 => (.emit ⟨1, true⟩ (7 : ℕ), 3)
    | .deliver ⟨⟨1, ()⟩, v⟩, 3 => (.decide (Nat.beq v 7), 4)
    | _, _ => (.decide false, 4)

/-- Witness 1 (`m = 2` distinct `Unit/Bool` vs. `Bool/ℕ` ports, halt isolation, mux/demux
round-trip, and `m = 0` zero-budget collapse). -/
private example : ∀ fuel : ℕ,
    let c := bareCtx exHaltEnv
    let s0 : Fin 0 → PortSig := Fin.elim0
    let F0 : (j : Fin 0) → PushComponent (s0 j) := fun j => j.elim0
    let Z0 : EnvComponent (hetMultiPortSig s0).dual := EnvComponent.stateless fun _ => .decide true
    (exec (plugSystem c ((pushHetMux exSig).plugSub (singleSubSystem ((pushHetMultiSession
      exFam).relabel (hetMuxInputEquiv _) (hetMuxOutputEquiv _))))) [] 21).eval = PMF.pure true ∧
      (run (plugSystem c ((pushHetMux exSig).plugSub ((pushHetDemux exSig).plugSub
        (parHetSessionSubSystem exFam)))) [] 35).eval = PMF.pure (some true) ∧
      ((pushHetMultiSession F0).relabel (hetMuxInputEquiv s0) (hetMuxOutputEquiv s0)).IsBounded 0 ∧
      (run (plugSystem (bareCtx Z0) (parHetSessionSubSystem F0)) [] fuel).eval =
        (run (plugSystem (bareCtx Z0) ((pushHetMux s0).plugSub (singleSubSystem
          (PushComponent.stateless fun _ => .yield)))) [] fuel).eval := by
  intro fuel c s0 F0 Z0
  let S := plugSystem c (parHetSessionSubSystem exFam)
  have hpar : (run S [] 7).eval = PMF.pure (some true) := by
    rw [run, ProbComp.eval_map, eval_runFull_of_pure_init S [] 7
      ⟨(0 : ℕ), fun | .inl o => o.elim | .inr ⟨0, _⟩ => () | .inr ⟨_ + 1, _⟩ => (0 : ℕ)⟩ rfl
      (fun | .inl o => o.elim | .inr ⟨0, _⟩ => rfl | .inr ⟨_ + 1, _⟩ => rfl),
      runFrom_succ_env_of_pure _ _ rfl rfl rfl,
      runFrom_succ_node_of_pure _ _ rfl rfl (Finset.notMem_empty _) rfl,
      runFrom_succ_env_of_pure _ _ rfl rfl rfl,
      runFrom_succ_node_of_mem_halted _ _ rfl rfl (Finset.mem_insert_self _ _),
      runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_succ_node_of_pure _ _ rfl rfl
        (show Sum.inr (1 : Fin 2) ∉ (insert (.inr 0) ∅ : Finset (Empty ⊕ Fin 2)) by decide) rfl,
      runFrom_succ_env_of_pure _ _ rfl rfl rfl, runFrom_zero, ProbComp.eval_pure, PMF.pure_map]
    rfl
  refine ⟨by rw [pushHetMux, eval_exec_plugSystem_parHet_portRouter_eq exFam _ _ [] c (f_par := 7)
      (by simp [hpar, S]) le_rfl, eval_exec, show (run (plugSystem c _) [] 7).eval = _ from hpar,
      PMF.pure_map, Option.getD_some],
    (eval_run_plugSystem_parHet_roundtrip_eq exFam _ _ [] c (f_par := 7) (by simp [hpar, S])
      le_rfl).trans hpar, PushComponent.isBounded_relabel _ _ (by
      simpa using isBounded_pushHetMultiSession (F := F0) (t := Fin.elim0) fun j => j.elim0),
    eval_run_plugSystem_hetMulti_zero (bareCtx Z0) _ _ [] fuel⟩

/-- Witness 2 (`pushHetMux` sharpness `8` vs. `9`, `hetSlotHopEnv` zero budget, and refused-query
lazy-touch separation on `C = {0}` leaving slot `1` untouched). -/
private example :
    let Zp := hetRepeatProbeEnv (sig := exSig) 1 true (3 : ℕ) 2
    let sPar := (parHetSessionSubSystem exFam).close Zp
    let sMux := ((pushHetMux exSig).plugSub (singleSubSystem ((pushHetMultiSession exFam).relabel
      (hetMuxInputEquiv exSig) (hetMuxOutputEquiv exSig)))).close Zp
    let σ : (j : Fin 2) → UC.Protocol 1 Unit Bool Unit Unit := fun _ _ _ =>
      ⟨Bool, pure false, fun | .inl _ => pure (some false) | .inr _ => pure ()⟩
    let sL : PushHetSessionState fun k => Option (σ k 0 {0}).State := ⟨fun _ => none, ∅⟩
    Game.advantage (typedPushGame sPar [] 8) (typedPushGame sMux [] 8) = 1 ∧
      Game.advantage (typedPushGame sPar [] 9) (typedPushGame sMux [] 9) = 0 ∧
      (hetSlotHopEnv (bareCtx Zp) exFam exFam 5 0).IsBounded 0 ∧
      (∀ y ∈ ((pushHetMultiSession fun k => ucProtoComp (σ k) 0 {0}).handle
          ⟨⟨0, .partyQuery⟩, (0, ())⟩ sL).eval.support,
        y.1 = .emit ⟨0, .partyReply⟩ none ∧ (y.2.sessions 0).isSome ∧ y.2.sessions 1 = none) := by
  intro Zp sPar sMux σ sL
  have hE : ∀ st, ∀ y ∈ ((exFam 1).handle ⟨true, (3 : ℕ)⟩ st).eval.support,
      ∃ qp vp, y.1 = .emit qp vp := fun st y hy => by
    change y ∈ (pure (PushOutcome.emit () (Nat.add st 3), Nat.add st 3) :
      ProbComp _).eval.support at hy
    rw [ProbComp.eval_pure] at hy
    exact ⟨(), Nat.add st 3, congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).mp hy)⟩
  rcases eval_run_pushHetMux_fuel_sharp exFam 1 true (3 : ℕ) hE 2 [] 8 with ⟨_, _, h8adv⟩
  rcases eval_run_pushHetMux_fuel_sharp exFam 1 true (3 : ℕ) hE 2 [] 9 with ⟨h9p, h9m, _⟩
  have hB : ∀ j : Fin 2, (exFam j).IsBounded 0 := fun
    | ⟨0, _⟩ | ⟨_ + 1, _⟩ => PushComponent.isBounded_ofPure _ _ _
  rcases (eval_handle_pushHetMultiSession_ucProtoComp_refused σ 0 {0} 0 0 () sL
    (Finset.notMem_empty _) ⟨fun _ => false, ∅⟩ (Finset.notMem_empty _)).1 (by simp) with ⟨_, hRef⟩
  refine ⟨h8adv (by omega) le_rfl, ?_, by
      simpa using isBounded_hetSlotHopEnv (bareCtx Zp) 5 0 (t := 0)
        (EnvComponent.isBounded_ofPure _ _ _) (fun o => o.elim) (fun i _ => hB i) (fun i _ => hB i),
    fun y hy => ?_⟩
  · rw [← NNReal.coe_inj, Game.coe_advantage]
    simp [sPar, sMux, Zp, Game.coe_succProbability, eval_typedPushGame_true, h9p, h9m]
  · rcases (PMF.mem_support_map_iff _ _ _).mp (hRef ▸ hy) with ⟨_, _, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

end Witnesses

end Cslib.Crypto.Protocols.UC.TypedPush
