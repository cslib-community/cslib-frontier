/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousChannel
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Typed-Push (`UC.TypedPush`) Plain-Model Impossibility for `fanon`

This module lifts the plain-model anonymous-channel impossibility and quantitative unlinkability
trade-off of `CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousChannel.lean` into the
statically typed three-role push runtime (`UC.TypedPush`), proving stronger **push-native**
impossibility against **every native `PushComponent` simulator** `S` at **every ideal step budget
`fuelS`** (with no `ucAdvComp` wrapper, no simulator query bound, and no ideal fuel threshold).

All definitions and results are original library formulations (no cited theorem and no
computational hardness assumption).

## Structure of the push-native argument

1. **Exact push-native client-permutation invariance of `fanon`
   (`eval_run_fanonPushSystem_permuteEnv`, `eval_exec_fanonPushSystem_permuteEnv`,
   `fanonPushSystem_clientPerm_indistinguishableWithin`):**
   Constructing a factor-`1` `BurstSim` coupling that relabels client indices by `sigma` in the
   environment's pending `.partyQuery` tokens and continuations and in `fanon`'s `AnonState` via
   `AnonState.mapClients sigma` while leaving any native `PushComponent` simulator `S` untouched,
   we prove exact `Option Bool` and `Bool` output-distribution invariance for every native push
   simulator `S` and every step budget `fuel`.
2. **Real-world typed-push execution laws (`eval_exec_plainAnonPush_senderEmitEnv`,
   `eval_exec_plainAnonPush_permute_senderEmitEnv_eq_false`):**
   Since `senderEmitEnv sched c1 m` makes at most `sched.length + 2` external queries and
   `dummyAdversary` makes at most `1` external query per activation, the real typed-push run matches
   `UC.exec` once `ucPullBridgeFuel (sched.length + 2) 1 <= fuelR`, while the swapped-client run
   `permuteEnv (Equiv.swap c1 c2) (senderEmitEnv sched c1 m)` evaluates to `PMF.pure false` at
   **every** `fuelR : N`.
3. **Push-native quantitative trade-off and impossibility (`emitProb_le_typedPush_advantage_add`,
   `deliverProb_sum_le_one_add_typedPush_advantage`,
   `deliverProb_add_le_one_add_typedPush_advantage`,
   `not_plainAnon_fanon_typedPush_indistinguishableWithin_lt`, `not_typedPush_realizes_fanon`):**
   Combining (1), (2), and the information-theoretic silence bound yields the exact quantitative
   completeness-vs-unlinkability trade-off and asymptotic impossibility against every native push
   simulator `S`, using the stronger per-`(C, Z)` negligible error quantifier order.

## Scope and model boundary

Fixed `n + 1` parties, static corruption `C : Finset (Fin (n + 1))`, single session. The protocol
and ideal functionality are embedded pull components (`ucProtoComp`), and the distinguishing
environments are embedded pull environments (`ucEnvComp`), whereas the ideal simulator `S` is an
arbitrary native `PushComponent` with no query or fuel restriction. As in the pull model, the
completeness premise applies to single-active-client schedules without activating `c2` over a
sender-tagged network with independent party initialization; no equivalence with interactive
Turing machine UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.TypedPush.FanonPushSimulator`,
  `Cslib.Crypto.Protocols.UC.TypedPush.PlainAnonPushAdversary`,
  `Cslib.Crypto.Protocols.UC.TypedPush.AnonPushEnvironment`: native push participant abbreviations.
* `Cslib.Crypto.Protocols.UC.TypedPush.fanonPushSystem`,
  `Cslib.Crypto.Protocols.UC.TypedPush.plainAnonPushSystem`: three-role push systems for `fanon`
  and `PlainAnonProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.TypedPush.eval_run_fanonPushSystem_permuteEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_fanonPushSystem_permuteEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.fanonPushSystem_clientPerm_indistinguishableWithin`:
  exact `0`-error push-native client-permutation invariance of `fanon` against every native push
  simulator at every step budget.
* `Cslib.Crypto.Protocols.UC.TypedPush.extQueryBounded_senderEmitEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_plainAnonPush_senderEmitEnv`,
  `Cslib.Crypto.Protocols.UC.TypedPush.eval_exec_plainAnonPush_permute_senderEmitEnv_eq_false`:
  real-world typed-push execution laws for `senderEmitEnv` and its swapped peer.
* `Cslib.Crypto.Protocols.UC.TypedPush.emitProb_le_typedPush_advantage_add`,
  `Cslib.Crypto.Protocols.UC.TypedPush.deliverProb_sum_le_one_add_typedPush_advantage`,
  `Cslib.Crypto.Protocols.UC.TypedPush.deliverProb_add_le_one_add_typedPush_advantage`:
  push-native quantitative trade-offs against every native push simulator.
* `Cslib.Crypto.Protocols.UC.TypedPush.not_plainAnon_fanon_typedPush_indistinguishableWithin_lt`,
  `Cslib.Crypto.Protocols.UC.TypedPush.not_typedPush_realizes_fanon`: concrete and asymptotic
  push-native UC impossibility of realizing `fanon` in the plain model.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC.TypedPush

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open OracleComp (sumHandler)
open scoped NNReal

/-! ### Native three-role push systems for `fanon` and `PlainAnonProtocol` -/

section Systems

/-- Native push simulator for `fanon n reqDom repDom` with control port `(Q, R)`: any
`PushComponent` over the adversary port signature, with no `ucAdvComp` wrapper or query bound. -/
abbrev FanonPushSimulator (n : ℕ) (Q R : Type) : Type 1 :=
  PushComponent (ucAdvSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR Q R)

/-- Native push adversary against a `PlainAnonProtocol n Msg` with control port `(Q, R)`. -/
abbrev PlainAnonPushAdversary (n : ℕ) (Msg Q R : Type) : Type 1 :=
  PushComponent (ucAdvSig (n + 1) AnonInput AnonOutput
    (PlainAnonNetQ n Msg) (PlainAnonNetR n Msg) Q R)

/-- Native push environment for the `(n + 1)`-party anonymous-channel interface. -/
abbrev AnonPushEnvironment (n : ℕ) (Q R : Type) : Type 1 :=
  EnvComponent (ucEnvSig (n + 1) AnonInput AnonOutput Q R)

/-- Three-role push system running `fanon n reqDom repDom` against a native simulator `S` and
native environment `Z`. -/
abbrev fanonPushSystem {Q R : Type} (n : ℕ) (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (S : FanonPushSimulator n Q R) (Z : AnonPushEnvironment n Q R) :=
  execSystem (ucProtoComp (fanon n reqDom repDom).toProtocol κ C) S Z

/-- Three-role push system running `P.toProtocol` against a native adversary `A` and native
environment `Z`. -/
abbrev plainAnonPushSystem {n : ℕ} {Msg Q R : Type} (P : PlainAnonProtocol n Msg) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (A : PlainAnonPushAdversary n Msg Q R)
    (Z : AnonPushEnvironment n Q R) :=
  execSystem (ucProtoComp P.toProtocol κ C) A Z

end Systems

/-! ### Push-native client-permutation invariance of `fanon` -/

section PushPermInvariance

variable {n : ℕ} {Q R : Type}

private abbrev permExecProg (σ : Equiv.Perm (Fin (n + 1))) {α : Type}
    (prog : ProbOracleComp (UC.execSpec (n + 1) AnonInput AnonOutput Q R) α) :
    ProbOracleComp (UC.execSpec (n + 1) AnonInput AnonOutput Q R) α :=
  OracleComp.interpret
    (sumHandler
      (fun k => OracleComp.query
        (spec := probOracleSpec (UC.execSpec (n + 1) AnonInput AnonOutput Q R)) (.inl k))
      (fun
        | .inl (i, x) =>
          ProbOracleComp.query (spec := UC.execSpec (n + 1) AnonInput AnonOutput Q R)
            (.inl (σ i, x))
        | .inr a =>
          ProbOracleComp.query (spec := UC.execSpec (n + 1) AnonInput AnonOutput Q R) (.inr a)))
    prog

private def mapCompStep (σ : Equiv.Perm (Fin (n + 1))) :
    UC.CompStep (UC.execSpec (n + 1) AnonInput AnonOutput Q R) Bool →
    UC.CompStep (UC.execSpec (n + 1) AnonInput AnonOutput Q R) Bool
  | .done b => .done b
  | .wait (.inl (i, x)) cont => .wait (.inl (σ i, x)) (fun o => permExecProg σ (cont o))
  | .wait (.inr a) cont => .wait (.inr a) (fun r => permExecProg σ (cont r))

private theorem advance_permExecProg (σ : Equiv.Perm (Fin (n + 1)))
    (prog : ProbOracleComp (UC.execSpec (n + 1) AnonInput AnonOutput Q R) Bool) :
    UC.advance (permExecProg σ prog) = mapCompStep σ <$> UC.advance prog := by
  induction prog with
  | pure b => rfl
  | liftBind u cont ih =>
    rcases u with k | ⟨i, x⟩ | a
    · change (ProbComp.unifFin k >>= fun v => UC.advance (permExecProg σ (cont v))) = _
      simp only [ih]
      rfl
    · rfl
    · rfl

private def mapEnvCont (σ : Equiv.Perm (Fin (n + 1))) :
    Option (UCEnvCont (n + 1) AnonInput AnonOutput Q R) →
    Option (UCEnvCont (n + 1) AnonInput AnonOutput Q R)
  | none => none
  | some ⟨.inl (i, x), cont⟩ => some ⟨.inl (σ i, x), fun o => permExecProg σ (cont o)⟩
  | some ⟨.inr a, cont⟩ => some ⟨.inr a, fun r => permExecProg σ (cont r)⟩

private def mapActiveToken (σ : Equiv.Perm (Fin (n + 1))) :
    ActiveToken (ucEnvSig (n + 1) AnonInput AnonOutput Q R)
      (ucNodeSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR Q R) →
    ActiveToken (ucEnvSig (n + 1) AnonInput AnonOutput Q R)
      (ucNodeSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR Q R)
  | .env d => .env d
  | .node .adv inp => .node .adv inp
  | .node .proto ⟨.partyQuery, (i, x)⟩ => .node .proto ⟨.partyQuery, (σ i, x)⟩
  | .node .proto ⟨.netQuery, rq⟩ => .node .proto ⟨.netQuery, rq⟩

private def mapEnvOutcome (σ : Equiv.Perm (Fin (n + 1))) :
    EnvOutcome (ucEnvSig (n + 1) AnonInput AnonOutput Q R) →
    EnvOutcome (ucEnvSig (n + 1) AnonInput AnonOutput Q R)
  | .decide b => .decide b
  | .emit .partyQuery (i, x) => .emit .partyQuery (σ i, x)
  | .emit .advQuery a => .emit .advQuery a

private theorem ucEnvAction_mapCompStep (σ : Equiv.Perm (Fin (n + 1)))
    (cs : UC.CompStep (UC.execSpec (n + 1) AnonInput AnonOutput Q R) Bool) :
    ucEnvAction (mapCompStep σ cs) =
      (mapEnvOutcome σ (ucEnvAction cs).1, mapEnvCont σ (ucEnvAction cs).2) := by
  rcases cs with b | ⟨⟨i, x⟩ | a, cont⟩ <;> rfl

private theorem ucEnvComp_handle_perm (σ : Equiv.Perm (Fin (n + 1)))
    (Z : Environment (n + 1) AnonInput AnonOutput Q R) (κ : ℕ)
    (d : EnvDelivery (ucEnvSig (n + 1) AnonInput AnonOutput Q R))
    (sE : Option (UCEnvCont (n + 1) AnonInput AnonOutput Q R)) :
    (ucEnvComp (permuteEnv σ Z) κ).handle d (mapEnvCont σ sE) =
      (fun y => (mapEnvOutcome σ y.1, mapEnvCont σ y.2)) <$> (ucEnvComp Z κ).handle d sE := by
  have hcomp (prog : ProbOracleComp (UC.execSpec (n + 1) AnonInput AnonOutput Q R) Bool) :
      ucEnvAction <$> UC.advance (permExecProg σ prog) =
        (fun y => (mapEnvOutcome σ y.1, mapEnvCont σ y.2)) <$>
          (ucEnvAction <$> UC.advance prog) := by
    rw [advance_permExecProg, Functor.map_map, Functor.map_map]
    exact congrArg (· <$> _) (funext fun cs => ucEnvAction_mapCompStep σ cs)
  rcases d with z | ⟨p, m⟩ | _
  · have hpe : permuteEnv σ Z κ z = permExecProg σ (Z κ z) :=
      congrArg (fun h => OracleComp.interpret h (Z κ z))
        (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
    change ucEnvAction <$> UC.advance (permuteEnv σ Z κ z) = _
    rw [hpe]
    exact hcomp (Z κ z)
  · cases p <;> rcases sE with _ | ⟨⟨_, _⟩ | _, cont⟩ <;> first | exact hcomp (cont m) | rfl
  · rfl

private theorem ucProtoComp_fanon_handle_party (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (i : Fin (n + 1)) (x : AnonInput) (sP : AnonState n) :
    (ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle ⟨.partyQuery, (σ i, x)⟩
        (sP.mapClients σ) =
      (fun y => (y.1, y.2.mapClients σ)) <$>
        (ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle ⟨.partyQuery, (i, x)⟩ sP := by
  have hmem : σ i ∈ C ↔ i ∈ C :=
    ⟨fun h => by rwa [← σ.injective (hfix (σ i) h)], fun h => by rwa [hfix i h]⟩
  simp only [ucProtoComp]
  by_cases hi : i ∈ C
  · have hsi : σ i ∈ C := hmem.mpr hi
    simp only [corruptRouter_handle_inl_of_mem _ _ hi, corruptRouter_handle_inl_of_mem _ _ hsi]
    rfl
  · have hsi : σ i ∉ C := fun h => hi (hmem.mp h)
    simp only [corruptRouter_handle_inl_of_notMem _ _ hi,
      corruptRouter_handle_inl_of_notMem _ _ hsi, IdealFunctionality.toProtocol, fanon,
      StateT.run, ProbOracleComp.sample_pure]
    rw [fanonOnInput_client_mapClients reqDom repDom σ h0 i x sP]
    rfl

private theorem ucProtoComp_fanon_handle_net (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (σ : Equiv.Perm (Fin (n + 1)))
    (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (rq : RoutedNetQ (n + 1) AnonInput AnonBackQ) (sP : AnonState n) :
    (ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle ⟨.netQuery, rq⟩ (sP.mapClients σ) =
      (fun y => (y.1, y.2.mapClients σ)) <$>
        (ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle ⟨.netQuery, rq⟩ sP := by
  simp only [ucProtoComp]
  rcases rq with ⟨j, x⟩ | q
  · by_cases hj : j ∈ C
    · have h1 : (((corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).handle
          (.inr (.inl (j, x)))).run (sP.mapClients σ)) =
          pure (.inl (fanonOnInput reqDom repDom j x (sP.mapClients σ)).1,
            (fanonOnInput reqDom repDom j x (sP.mapClients σ)).2) := by
        simp only [corruptRouter_handle_inr_inl_of_mem _ _ hj, IdealFunctionality.toProtocol, fanon,
          StateT.run, ProbOracleComp.sample_pure]
        rfl
      have h2 : (((corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).handle
          (.inr (.inl (j, x)))).run sP) =
          pure (.inl (fanonOnInput reqDom repDom j x sP).1,
            (fanonOnInput reqDom repDom j x sP).2) := by
        simp only [corruptRouter_handle_inr_inl_of_mem _ _ hj, IdealFunctionality.toProtocol, fanon,
          StateT.run, ProbOracleComp.sample_pure]
        rfl
      have hstep := fanonOnInput_client_mapClients reqDom repDom σ h0 j x sP
      rw [hfix j hj] at hstep
      rw [h1, h2, hstep]
      rfl
    · simp only [corruptRouter_handle_inr_inl_of_notMem _ _ hj]
      rfl
  · have h1 : (((corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).handle
        (.inr (.inr q))).run (sP.mapClients σ)) =
        pure (.inr (fanonOnBackdoor q (sP.mapClients σ)).1,
          (fanonOnBackdoor q (sP.mapClients σ)).2) := by
      simp only [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, fanon, StateT.run,
        ProbOracleComp.sample_pure]
      rfl
    have h2 : (((corruptRouter C ((fanon n reqDom repDom).toProtocol κ C)).handle
        (.inr (.inr q))).run sP) =
        pure (.inr (fanonOnBackdoor q sP).1, (fanonOnBackdoor q sP).2) := by
      simp only [corruptRouter_handle_inr_inr, IdealFunctionality.toProtocol, fanon, StateT.run,
        ProbOracleComp.sample_pure]
      rfl
    rw [h1, h2, fanonOnBackdoor_mapClients σ q sP]
    rfl

private theorem pmf_map_fst_pair {α β γ : Type*} (p : PMF α) (f : α → β) (g : α → γ) :
    (p.map fun a => (f a, g a)).map Prod.fst = p.bind fun a => PMF.pure (f a) := by
  simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]

private theorem pmf_map_snd_pair {α β γ : Type*} (p : PMF α) (f : α → β) (g : α → γ) :
    (p.map fun a => (f a, g a)).map Prod.snd = p.bind fun a => PMF.pure (g a) := by
  simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]

private def FanonPermRel (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (S : FanonPushSimulator n Q R)
    (σ : Equiv.Perm (Fin (n + 1))) (Z : Environment (n + 1) AnonInput AnonOutput Q R)
    (x₁ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ)))
    (x₂ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ))) : Prop :=
  x₂.1.output = x₁.1.output ∧
  x₂.1.halted = x₁.1.halted ∧
  x₂.1.token = mapActiveToken σ x₁.1.token ∧
  x₂.2.env = mapEnvCont σ x₁.2.env ∧
  x₂.2.node .adv = x₁.2.node .adv ∧
  x₂.2.node .proto = (x₁.2.node .proto).mapClients σ

private theorem fanonPerm_step_halted (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (S : FanonPushSimulator n Q R)
    (σ : Equiv.Perm (Fin (n + 1))) (Z : Environment (n + 1) AnonInput AnonOutput Q R)
    {x₁ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ))}
    {x₂ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ))}
    (hrel : FanonPermRel reqDom repDom κ C S σ Z x₁ x₂) (ho₁ : x₁.1.output = none)
    {r : PushRole}
    {inp₁ inp₂ : PortInput (ucNodeSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR Q R r)}
    (htk₁ : x₁.1.token = .node r inp₁) (htk₂ : x₂.1.token = .node r inp₂)
    (hh₁ : r ∈ x₁.1.halted) :
    BurstStepMatch 1 (FanonPermRel reqDom repDom κ C S σ Z) x₁ x₂ := by
  rcases hrel with ⟨hout, hhalted, _, henv, hadv, hproto⟩
  have ho₂ : x₂.1.output = none := hout.trans ho₁
  have hh₂ : r ∈ x₂.1.halted := hhalted ▸ hh₁
  refine BurstSim.step_of_eq le_rfl _
    (PMF.pure (({ x₁.1 with token := .env .resume }, x₁.2),
      ({ x₂.1 with token := .env .resume }, x₂.2))) ?_ ?_ ?_
  · intro pair hp
    cases (PMF.mem_support_pure_iff _ _).mp hp
    exact ⟨hout, hhalted, rfl, henv, hadv, hproto⟩
  · rw [step_node_of_mem_halted _ ho₁ htk₁ hh₁ x₁.2, ProbComp.eval_pure, PMF.pure_map]
  · rw [step_node_of_mem_halted _ ho₂ htk₂ hh₂ x₂.2, ProbComp.eval_pure, PMF.pure_map]

private theorem fanonPerm_step_env (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (S : FanonPushSimulator n Q R)
    (σ : Equiv.Perm (Fin (n + 1))) (Z : Environment (n + 1) AnonInput AnonOutput Q R)
    {x₁ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ))}
    {x₂ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ))}
    (hrel : FanonPermRel reqDom repDom κ C S σ Z x₁ x₂) (ho₁ : x₁.1.output = none)
    {d : EnvDelivery (ucEnvSig (n + 1) AnonInput AnonOutput Q R)}
    (htk₁ : x₁.1.token = .env d) :
    BurstStepMatch 1 (FanonPermRel reqDom repDom κ C S σ Z) x₁ x₂ := by
  rcases hrel with ⟨hout, hhalted, htok, henv, hadv, hproto⟩
  have ho₂ : x₂.1.output = none := hout.trans ho₁
  have htk₂ : x₂.1.token = .env d := by rw [htok, htk₁]; rfl
  let S₁ := fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ)
  let S₂ := fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ)
  let next₁ (y : EnvOutcome (ucEnvSig (n + 1) AnonInput AnonOutput Q R) ×
      Option (UCEnvCont (n + 1) AnonInput AnonOutput Q R)) : SysCfg S₁ :=
    (x₁.1.stepEnv S₁.wiring y.1, { x₁.2 with env := y.2 })
  let next₂ (y : EnvOutcome (ucEnvSig (n + 1) AnonInput AnonOutput Q R) ×
      Option (UCEnvCont (n + 1) AnonInput AnonOutput Q R)) : SysCfg S₂ :=
    (x₂.1.stepEnv S₂.wiring (mapEnvOutcome σ y.1), { x₂.2 with env := mapEnvCont σ y.2 })
  refine BurstSim.step_of_eq le_rfl _
    (((ucEnvComp Z κ).handle d x₁.2.env).eval.map fun y => (next₁ y, next₂ y)) ?_ ?_ ?_
  · intro pair hp
    rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨⟨out, sE'⟩, _, rfl⟩
    rcases out with ⟨_ | _, _⟩ | _
    · exact ⟨hout, hhalted, rfl, rfl, hadv, hproto⟩
    · exact ⟨hout, hhalted, rfl, rfl, hadv, hproto⟩
    · exact ⟨rfl, hhalted, htok, rfl, hadv, hproto⟩
  · rw [step_env S₁ ho₁ htk₁ x₁.2, ProbComp.eval_bind]
    erw [pmf_map_fst_pair]
    rfl
  · rw [step_env S₂ ho₂ htk₂ x₂.2, ProbComp.eval_bind]
    erw [pmf_map_snd_pair]
    have hsub : ((ucEnvComp (permuteEnv σ Z) κ).handle d x₂.2.env).eval =
        (((ucEnvComp Z κ).handle d x₁.2.env).eval).map fun y =>
          (mapEnvOutcome σ y.1, mapEnvCont σ y.2) := by
      rw [henv, ucEnvComp_handle_perm σ Z κ d x₁.2.env]
      exact ProbComp.eval_map _ _
    change (((ucEnvComp Z κ).handle d x₁.2.env).eval.bind fun y => PMF.pure (next₂ y)) =
      ((ucEnvComp (permuteEnv σ Z) κ).handle d x₂.2.env).eval.bind _
    rw [hsub]
    simp only [PMF.map, ProbComp.eval_pure]
    erw [PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun _ => by
      dsimp only [Function.comp_def, next₂]
      symm
      erw [PMF.pure_bind])

private theorem fanonPerm_step_adv (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (S : FanonPushSimulator n Q R)
    (σ : Equiv.Perm (Fin (n + 1))) (Z : Environment (n + 1) AnonInput AnonOutput Q R)
    {x₁ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ))}
    {x₂ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ))}
    (hrel : FanonPermRel reqDom repDom κ C S σ Z x₁ x₂) (ho₁ : x₁.1.output = none)
    {inp : PortInput (ucAdvSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR Q R)}
    (htk₁ : x₁.1.token = .node .adv inp) (hh₁ : PushRole.adv ∉ x₁.1.halted) :
    BurstStepMatch 1 (FanonPermRel reqDom repDom κ C S σ Z) x₁ x₂ := by
  rcases hrel with ⟨hout, hhalted, htok, henv, hadv, hproto⟩
  have ho₂ : x₂.1.output = none := hout.trans ho₁
  have htk₂ : x₂.1.token = .node .adv inp := by rw [htok, htk₁]; rfl
  have hh₂ : PushRole.adv ∉ x₂.1.halted := hhalted ▸ hh₁
  let S₁ := fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ)
  let S₂ := fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ)
  let next₁ (y : PushOutcome (ucAdvSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR Q R) ×
      S.State) : SysCfg S₁ :=
    (x₁.1.stepNode S₁.wiring .adv y.1, x₁.2.updateNode .adv y.2)
  let next₂ (y : PushOutcome (ucAdvSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR Q R) ×
      S.State) : SysCfg S₂ :=
    (x₂.1.stepNode S₂.wiring .adv y.1, x₂.2.updateNode .adv y.2)
  refine BurstSim.step_of_eq le_rfl _
    ((S.handle inp (x₁.2.node .adv)).eval.map fun y => (next₁ y, next₂ y)) ?_ ?_ ?_
  · intro pair hp
    rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨⟨out, sS'⟩, _, rfl⟩
    have hndA : (next₂ (out, sS')).2.node .adv = (next₁ (out, sS')).2.node .adv :=
      (SystemState.updateNode_node_self x₂.2 .adv sS').trans
        (SystemState.updateNode_node_self x₁.2 .adv sS').symm
    have hndP : (next₂ (out, sS')).2.node .proto =
        ((next₁ (out, sS')).2.node .proto).mapClients σ :=
      (SystemState.updateNode_node_ne x₂.2 (by decide : PushRole.proto ≠ .adv) sS').trans
        (hproto.trans (congrArg (AnonState.mapClients σ)
          (SystemState.updateNode_node_ne x₁.2 (by decide : PushRole.proto ≠ .adv) sS').symm))
    rcases out with ⟨_ | _, m⟩ | _ | _
    · exact ⟨hout, hhalted, rfl, henv, hndA, hndP⟩
    · exact ⟨hout, hhalted, rfl, henv, hndA, hndP⟩
    · exact ⟨hout, hhalted, rfl, henv, hndA, hndP⟩
    · exact ⟨hout, by simp only [next₁, next₂, SchedulerState.stepNode, hhalted], rfl, henv,
        hndA, hndP⟩
  · rw [step_node_of_not_mem_halted S₁ ho₁ htk₁ hh₁ x₁.2, ProbComp.eval_bind, pmf_map_fst_pair]
    rfl
  · rw [step_node_of_not_mem_halted S₂ ho₂ htk₂ hh₂ x₂.2, ProbComp.eval_bind, pmf_map_snd_pair]
    change (S.handle inp (x₁.2.node .adv)).eval.bind (fun y => PMF.pure (next₂ y)) =
      (S.handle inp (x₂.2.node .adv)).eval.bind _
    rw [hadv]
    rfl

private theorem fanonPerm_step_proto (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (S : FanonPushSimulator n Q R)
    (σ : Equiv.Perm (Fin (n + 1)))
    (Z : Environment (n + 1) AnonInput AnonOutput Q R)
    {x₁ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ))}
    {x₂ : SysCfg (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ))}
    (hrel : FanonPermRel reqDom repDom κ C S σ Z x₁ x₂) (ho₁ : x₁.1.output = none)
    {inp₁ inp₂ : PortInput (ucProtoSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR)}
    (htk₁ : x₁.1.token = .node .proto inp₁) (htk₂ : x₂.1.token = .node .proto inp₂)
    (hh₁ : PushRole.proto ∉ x₁.1.halted)
    (hhandle : (ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle inp₂
        ((x₁.2.node .proto).mapClients σ) =
      (fun y => (y.1, y.2.mapClients σ)) <$>
        (ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle inp₁ (x₁.2.node .proto)) :
    BurstStepMatch 1 (FanonPermRel reqDom repDom κ C S σ Z) x₁ x₂ := by
  rcases hrel with ⟨hout, hhalted, _, henv, hadv, hproto⟩
  have ho₂ : x₂.1.output = none := hout.trans ho₁
  have hh₂ : PushRole.proto ∉ x₂.1.halted := hhalted ▸ hh₁
  let S₁ := fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ)
  let S₂ := fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ)
  let next₁ (y : PushOutcome (ucProtoSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR) ×
      AnonState n) : SysCfg S₁ :=
    (x₁.1.stepNode S₁.wiring .proto y.1, x₁.2.updateNode .proto y.2)
  let next₂ (y : PushOutcome (ucProtoSig (n + 1) AnonInput AnonOutput AnonBackQ AnonBackR) ×
      AnonState n) : SysCfg S₂ :=
    (x₂.1.stepNode S₂.wiring .proto y.1, x₂.2.updateNode .proto (y.2.mapClients σ))
  refine BurstSim.step_of_eq le_rfl _
    (((ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle inp₁
      (x₁.2.node .proto)).eval.map fun y => (next₁ y, next₂ y)) ?_ ?_ ?_
  · intro pair hp
    rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨⟨out, sP'⟩, _, rfl⟩
    have hndA : (next₂ (out, sP')).2.node .adv = (next₁ (out, sP')).2.node .adv :=
      (SystemState.updateNode_node_ne x₂.2 (by decide : PushRole.adv ≠ .proto)
        (sP'.mapClients σ)).trans
        (hadv.trans
          (SystemState.updateNode_node_ne x₁.2 (by decide : PushRole.adv ≠ .proto) sP').symm)
    have hndP : (next₂ (out, sP')).2.node .proto =
        ((next₁ (out, sP')).2.node .proto).mapClients σ :=
      (SystemState.updateNode_node_self x₂.2 .proto (sP'.mapClients σ)).trans
        (congrArg (AnonState.mapClients σ) (SystemState.updateNode_node_self x₁.2 .proto sP').symm)
    rcases out with ⟨_ | _, m⟩ | _ | _
    · exact ⟨hout, hhalted, rfl, henv, hndA, hndP⟩
    · exact ⟨hout, hhalted, rfl, henv, hndA, hndP⟩
    · exact ⟨hout, hhalted, rfl, henv, hndA, hndP⟩
    · exact ⟨hout, by simp only [next₁, next₂, SchedulerState.stepNode, hhalted], rfl, henv,
        hndA, hndP⟩
  · rw [step_node_of_not_mem_halted S₁ ho₁ htk₁ hh₁ x₁.2, ProbComp.eval_bind]
    erw [pmf_map_fst_pair]
    rfl
  · rw [step_node_of_not_mem_halted S₂ ho₂ htk₂ hh₂ x₂.2, ProbComp.eval_bind]
    erw [pmf_map_snd_pair]
    have hsub : ((ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle inp₂
        (x₂.2.node .proto)).eval =
        (((ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle inp₁
          (x₁.2.node .proto)).eval).map fun y => (y.1, y.2.mapClients σ) := by
      rw [hproto, hhandle]
      exact ProbComp.eval_map _ _
    change (((ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle inp₁
      (x₁.2.node .proto)).eval).bind (fun y => PMF.pure (next₂ y)) =
      (((ucProtoComp (fanon n reqDom repDom).toProtocol κ C).handle inp₂
        (x₂.2.node .proto)).eval).bind _
    rw [hsub]
    simp only [PMF.map, ProbComp.eval_pure]
    erw [PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun _ => by
      dsimp only [Function.comp_def, next₂]
      symm
      erw [PMF.pure_bind])

private def fanonPermBurstSim (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (S : FanonPushSimulator n Q R)
    (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) AnonInput AnonOutput Q R) :
    BurstSim
      (fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ))
      (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ)) 1 where
  Rel := FanonPermRel reqDom repDom κ C S σ Z
  output_eq h := h.1.symm
  step_match := by
    intro x₁ x₂ hrel ho₁
    rcases htk₁ : x₁.1.token with d | ⟨r, inp⟩
    · exact fanonPerm_step_env reqDom repDom κ C S σ Z hrel ho₁ htk₁
    · cases r with
      | adv =>
        have htk₂ : x₂.1.token = .node .adv inp := by rw [hrel.2.2.1, htk₁]; rfl
        by_cases hh : PushRole.adv ∈ x₁.1.halted
        · exact fanonPerm_step_halted reqDom repDom κ C S σ Z hrel ho₁ htk₁ htk₂ hh
        · exact fanonPerm_step_adv reqDom repDom κ C S σ Z hrel ho₁ htk₁ hh
      | proto =>
        rcases inp with ⟨_ | _, q⟩
        · rcases q with ⟨i, x⟩
          have htk₂ : x₂.1.token = .node .proto ⟨.partyQuery, (σ i, x)⟩ := by
            rw [hrel.2.2.1, htk₁]; rfl
          by_cases hh : PushRole.proto ∈ x₁.1.halted
          · exact fanonPerm_step_halted reqDom repDom κ C S σ Z hrel ho₁ htk₁ htk₂ hh
          · exact fanonPerm_step_proto reqDom repDom κ C S σ Z hrel ho₁ htk₁ htk₂ hh
              (ucProtoComp_fanon_handle_party reqDom repDom κ C σ h0 hfix i x (x₁.2.node .proto))
        · have htk₂ : x₂.1.token = .node .proto ⟨.netQuery, q⟩ := by
            rw [hrel.2.2.1, htk₁]; rfl
          by_cases hh : PushRole.proto ∈ x₁.1.halted
          · exact fanonPerm_step_halted reqDom repDom κ C S σ Z hrel ho₁ htk₁ htk₂ hh
          · exact fanonPerm_step_proto reqDom repDom κ C S σ Z hrel ho₁ htk₁ htk₂ hh
              (ucProtoComp_fanon_handle_net reqDom repDom κ C σ h0 hfix q (x₁.2.node .proto))

/-- **Exact push-native client-permutation invariance (`run`):** for every native `PushComponent`
simulator `S`, every client permutation `sigma` fixing issuer `0` and `C`, every embedded
environment `Z`, and every step budget `fuel`, the `Option Bool` run law of `fanonPushSystem` is
identical under `permuteEnv sigma Z`. -/
theorem eval_run_fanonPushSystem_permuteEnv (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (S : FanonPushSimulator n Q R)
    (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) AnonInput AnonOutput Q R) (aux : List Bool) (fuel : ℕ) :
    (run (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ)) aux fuel).eval =
      (run (fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ)) aux fuel).eval := by
  let bs := fanonPermBurstSim reqDom repDom κ C S σ h0 hfix Z
  symm
  refine eval_run_burst_eq_of_one bs aux fuel ?_
  let S₁ := fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ)
  let S₂ := fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ)
  let mk₁ (sS : S.State) : SystemState S₁ :=
    ⟨none, fun r => PushRole.casesOn r sS { secParam := κ }⟩
  let mk₂ (sS : S.State) : SystemState S₂ :=
    ⟨none, fun r => PushRole.casesOn r sS { secParam := κ }⟩
  refine ⟨S.init.eval.map fun sS => (mk₁ sS, mk₂ sS), ?_, ?_, ?_⟩
  · intro pair hp
    rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨sS, _, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [eval_initSystem_execSystem]
    simp only [ucEnvComp, ucProtoComp, IdealFunctionality.toProtocol, fanon, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, mk₁]
    rfl
  · rw [eval_initSystem_execSystem]
    simp only [ucEnvComp, ucProtoComp, IdealFunctionality.toProtocol, fanon, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, mk₂]
    rfl

/-- **Exact push-native client-permutation invariance (`exec` / `typedPushGame`):** for every native
`PushComponent` simulator `S` and every step budget `fuel`, `typedPushGame` of `fanonPushSystem`
is invariant under `permuteEnv sigma Z`. -/
theorem eval_exec_fanonPushSystem_permuteEnv (reqDom repDom : ℕ → List Bool → Bool) (κ : ℕ)
    (C : Finset (Fin (n + 1))) (S : FanonPushSimulator n Q R)
    (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    (Z : Environment (n + 1) AnonInput AnonOutput Q R) (aux : List Bool) (fuel : ℕ) :
    typedPushGame (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (permuteEnv σ Z) κ))
        aux fuel =
      typedPushGame (fanonPushSystem n reqDom repDom κ C S (ucEnvComp Z κ)) aux fuel := by
  simp only [typedPushGame, eval_exec,
    eval_run_fanonPushSystem_permuteEnv reqDom repDom κ C S σ h0 hfix Z aux fuel]

/-- Concrete `0`-error push-native client-permutation indistinguishability of `fanon` against
every native `PushComponent` simulator `S` across arbitrary `{Resource : Type*}` and `Within`. -/
theorem fanonPushSystem_clientPerm_indistinguishableWithin
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1)))
    (S : ℕ → FanonPushSimulator n Q R) (fuel : ℕ → List Bool → ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (h0 : σ 0 = 0) (hfix : ∀ i ∈ C, σ i = i)
    {Resource : Type*}
    (Within : ℕ → Resource → (Environment (n + 1) AnonInput AnonOutput Q R × List Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun p κ => typedPushGame
        (fanonPushSystem n reqDom repDom κ C (S κ) (ucEnvComp (permuteEnv σ p.1) κ))
        p.2 (fuel κ p.2))
      (fun p κ => typedPushGame
        (fanonPushSystem n reqDom repDom κ C (S κ) (ucEnvComp p.1 κ)) p.2 (fuel κ p.2))
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ _ p _ =>
    eval_exec_fanonPushSystem_permuteEnv reqDom repDom κ C (S κ) σ h0 hfix p.1 p.2 (fuel κ p.2)

end PushPermInvariance

/-! ### Real-world typed-push execution laws and push-native impossibility -/

section PushImpossibility

variable {n : ℕ} {Msg : Type}

private theorem extQueryBounded_of_total {ι α : Type} {spec : ι → Type}
    {prog : ProbOracleComp spec α} {b : ℕ} (h : OracleComp.IsQueryBounded prog b) :
    ProbOracleComp.IsQueryBounded prog b := by
  induction h with
  | pure a m => exact .pure a m
  | liftBind u cont m _ ih =>
    rcases u with k | q
    · exact (OracleComp.IsCostBounded.liftBind (Sum.inl k) cont m ih).mono (by simp)
    · exact OracleComp.IsCostBounded.liftBind (Sum.inr q) cont m ih

/-- `senderEmitEnv sched c m` makes at most `sched.length + 2` external queries. -/
theorem extQueryBounded_senderEmitEnv (sched : List (AnonSchedStep n)) (c : Fin (n + 1))
    (m : List Bool) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.IsQueryBounded (senderEmitEnv (Msg := Msg) sched c m κ z) (sched.length + 2) :=
  extQueryBounded_of_total (isQueryBounded_senderEmitEnv (Msg := Msg) sched c m κ z)

/-- Real-world typed-push execution law for `senderEmitEnv` against `dummyAdversary`: matches
`UC.exec` once `fuel >= ucPullBridgeFuel (sched.length + 2) 1`. -/
theorem eval_exec_plainAnonPush_senderEmitEnv (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (sched : List (AnonSchedStep n)) (c : Fin (n + 1)) (m : List Bool)
    (κ : ℕ) (aux : List Bool) {fuel : ℕ}
    (hfuel : ucPullBridgeFuel (sched.length + 2) 1 ≤ fuel) :
    typedPushGame
        (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
          (senderEmitEnv sched c m) κ) aux fuel =
      (UC.exec P.toProtocol (dummyAdversary (n + 1) _ _) C (senderEmitEnv sched c m) κ aux).eval :=
  eval_exec_ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
    (senderEmitEnv sched c m) κ aux (extQueryBounded_senderEmitEnv sched c m κ aux)
    (fun q s => extQueryBounded_of_total ((Machine.isBounded_id _).2 q s))
    hfuel

/-- Swapped-client real-world typed-push law: outputs `PMF.pure false` at **every** `fuel : N`. -/
theorem eval_exec_plainAnonPush_permute_senderEmitEnv_eq_false (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)} (hne : c₁ ≠ c₂)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    (m : List Bool) (κ : ℕ) (aux : List Bool) (fuel : ℕ) :
    typedPushGame
        (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
          (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m)) κ) aux fuel =
      PMF.pure false :=
  eval_exec_ucTypedPushSystem_eq_pure_false_of_pull_false P.toProtocol
    (dummyAdversary (n + 1) _ _) C (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m))
    κ aux (eval_exec_real_permute_senderEmitEnv_eq_false P C hne sched hsched m κ aux) fuel

/-- **Push-native passive traffic-analysis bound:** for every native `PushComponent` simulator `S`,
every ideal step budget `fuelS : N`, and every real step budget
`fuelR >= ucPullBridgeFuel (sched.length + 2) 1`, `P.emitProb` is bounded by the sum of push
distinguishing advantages on `senderEmitEnv` and its `c1 <-> c2` swap. -/
theorem emitProb_le_typedPush_advantage_add (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool)
    (S : FanonPushSimulator n
      (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
      (RoutedNetR AnonOutput (PlainAnonNetR n Msg)))
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    (m : List Bool) (κ : ℕ) (aux : List Bool) {fuelR : ℕ} (fuelS : ℕ)
    (hfuelR : ucPullBridgeFuel (sched.length + 2) 1 ≤ fuelR) :
    P.emitProb sched C κ c₁ m ≤
      Game.advantage
        (typedPushGame
          (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
            (senderEmitEnv sched c₁ m) κ) aux fuelR)
        (typedPushGame
          (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (senderEmitEnv sched c₁ m) κ))
          aux fuelS) +
      Game.advantage
        (typedPushGame
          (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
            (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m)) κ) aux fuelR)
        (typedPushGame
          (fanonPushSystem n reqDom repDom κ C S
            (ucEnvComp (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m)) κ))
          aux fuelS) := by
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap c₁ c₂
  have h0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hc₁0.symm hc₂0.symm
  have hfix : ∀ i ∈ C, σ i = i := fun i hi =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hc₁C (h ▸ hi)) (fun h => hc₂C (h ▸ hi))
  have hideal := eval_exec_fanonPushSystem_permuteEnv reqDom repDom κ C S σ h0 hfix
    (senderEmitEnv sched c₁ m) aux fuelS
  have hreal := eval_exec_plainAnonPush_senderEmitEnv P C sched c₁ m κ aux hfuelR
  have hswap := eval_exec_plainAnonPush_permute_senderEmitEnv_eq_false P C hne sched hsched m κ
    aux fuelR
  have htri := Game.advantage_triangle
    (typedPushGame
      (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
        (senderEmitEnv sched c₁ m) κ) aux fuelR)
    (typedPushGame
      (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (senderEmitEnv sched c₁ m) κ))
      aux fuelS)
    (typedPushGame
      (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
        (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m)) κ) aux fuelR)
  rw [hswap, Game.advantage_pure_false, hreal,
    exec_real_senderEmitEnv_aux_indep P C sched c₁ m κ aux []] at htri
  rw [PlainAnonProtocol.emitProb, hreal,
    exec_real_senderEmitEnv_aux_indep P C sched c₁ m κ aux [],
    Game.advantage_comm (typedPushGame (ucTypedPushSystem P.toProtocol _ C _ κ) aux fuelR),
    hideal, hswap]
  exact htri

private theorem sched_avoid_of_valid_push {c₁ c₂ : Fin (n + 1)} {sched : List (AnonSchedStep n)}
    (hsched : ∀ st ∈ sched, st.Valid c₁ c₂) :
    ∀ st ∈ sched, match st with
      | .otherInput j _ => j ≠ c₁
      | .deliverOther src _ => src ≠ c₁
      | _ => True := fun st hm => by
  have h := hsched st hm
  cases st with
  | clientInput _ | deliverClient _ => trivial
  | otherInput _ _ => exact h.1
  | deliverOther _ _ => exact h

/-- **Push-native quantitative completeness-vs-unlinkability trade-off (`k` payloads):** against
every native `PushComponent` simulator `S`, every ideal fuel `fuelS`, and every real fuel
`fuelR >= ucPullBridgeFuel (sched.length + 2) 1`. -/
theorem deliverProb_sum_le_one_add_typedPush_advantage (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool)
    (S : FanonPushSimulator n
      (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
      (RoutedNetR AnonOutput (PlainAnonNetR n Msg)))
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m) (κ : ℕ) (aux : List Bool)
    {fuelR : ℕ} (fuelS : ℕ) (hfuelR : ucPullBridgeFuel (sched.length + 2) 1 ≤ fuelR) :
    ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j) ≤
      1 + ∑ j : Fin k,
        (Game.advantage
          (typedPushGame
            (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
              (senderEmitEnv sched c₁ (m j)) κ) aux fuelR)
          (typedPushGame
            (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (senderEmitEnv sched c₁ (m j)) κ))
            aux fuelS) +
         Game.advantage
          (typedPushGame
            (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
              (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) κ) aux fuelR)
          (typedPushGame
            (fanonPushSystem n reqDom repDom κ C S
              (ucEnvComp (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) κ))
            aux fuelS)) :=
  (deliverProb_sum_le_one_add_emitProb P C κ hc₁0 sched (sched_avoid_of_valid_push hsched)
    hinj).trans <|
    add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
      emitProb_le_typedPush_advantage_add P reqDom repDom S C hc₁0 hc₂0 hne hc₁C hc₂C sched hsched
        (m j) κ aux fuelS hfuelR)

/-- Two-payload specialization of `deliverProb_sum_le_one_add_typedPush_advantage`. -/
theorem deliverProb_add_le_one_add_typedPush_advantage (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool)
    (S : FanonPushSimulator n
      (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
      (RoutedNetR AnonOutput (PlainAnonNetR n Msg)))
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {m₀ m₁ : List Bool} (hm : m₀ ≠ m₁) (κ : ℕ) (aux : List Bool)
    {fuelR : ℕ} (fuelS : ℕ) (hfuelR : ucPullBridgeFuel (sched.length + 2) 1 ≤ fuelR) :
    P.deliverProb sched C κ c₁ m₀ + P.deliverProb sched C κ c₁ m₁ ≤
      1 +
      Game.advantage
        (typedPushGame
          (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
            (senderEmitEnv sched c₁ m₀) κ) aux fuelR)
        (typedPushGame
          (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (senderEmitEnv sched c₁ m₀) κ))
          aux fuelS) +
      Game.advantage
        (typedPushGame
          (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
            (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m₀)) κ) aux fuelR)
        (typedPushGame
          (fanonPushSystem n reqDom repDom κ C S
            (ucEnvComp (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m₀)) κ))
          aux fuelS) +
      Game.advantage
        (typedPushGame
          (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
            (senderEmitEnv sched c₁ m₁) κ) aux fuelR)
        (typedPushGame
          (fanonPushSystem n reqDom repDom κ C S (ucEnvComp (senderEmitEnv sched c₁ m₁) κ))
          aux fuelS) +
      Game.advantage
        (typedPushGame
          (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
            (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m₁)) κ) aux fuelR)
        (typedPushGame
          (fanonPushSystem n reqDom repDom κ C S
            (ucEnvComp (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ m₁)) κ))
          aux fuelS) := by
  let m : Fin 2 → List Bool := ![m₀, m₁]
  have hinj : Function.Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [m, hm.symm]
  have h := deliverProb_sum_le_one_add_typedPush_advantage P reqDom repDom S C hc₁0 hc₂0 hne
    hc₁C hc₂C sched hsched hinj κ aux fuelS hfuelR
  simpa only [Fin.sum_univ_two, m, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc] using h

/-- **Concrete push-native `Game.IndistinguishableWithin` refutation:** against every native push
simulator `S`, every ideal fuel schedule `fuelS`, and every real fuel `fuelR >= ucPullBridgeFuel
(sched.length + 2) 1`, whenever `1 + 2 * k * eps kappa r < sum_j deliverProb`. -/
theorem not_plainAnon_fanon_typedPush_indistinguishableWithin_lt (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool)
    (S : ℕ → FanonPushSimulator n
      (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
      (RoutedNetR AnonOutput (PlainAnonNetR n Msg)))
    (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m)
    {κ : ℕ} (aux : List Bool) (fuelR fuelS : ℕ → ℕ)
    (hfuelR : ucPullBridgeFuel (sched.length + 2) 1 ≤ fuelR κ)
    {Resource : Type*}
    (Within : ℕ → Resource → Environment (n + 1) AnonInput AnonOutput
      (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
      (RoutedNetR AnonOutput (PlainAnonNetR n Msg)) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (r : Resource)
    (hAdmit : ∀ j : Fin k, Within κ r (senderEmitEnv sched c₁ (m j)))
    (hAdmitSwap : ∀ j : Fin k,
      Within κ r (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))))
    (hgap : 1 + 2 * (k : ℝ≥0) * ε κ r < ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j)) :
    ¬ Game.IndistinguishableWithin
      (fun Z κ' => typedPushGame
        (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C Z κ') aux (fuelR κ'))
      (fun Z κ' => typedPushGame
        (fanonPushSystem n reqDom repDom κ' C (S κ') (ucEnvComp Z κ')) aux (fuelS κ'))
      Within ε := by
  intro hind
  refine not_lt_of_ge ?_ hgap
  have htr := deliverProb_sum_le_one_add_typedPush_advantage P reqDom repDom (S κ) C hc₁0 hc₂0 hne
    hc₁C hc₂C sched hsched hinj κ aux (fuelS κ) hfuelR
  calc
    ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j)
      ≤ 1 + ∑ _j : Fin k, (2 * ε κ r) :=
        htr.trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ =>
          (add_le_add (hind κ r _ (hAdmit j)) (hind κ r _ (hAdmitSwap j))).trans_eq
            (two_mul _).symm))
    _ = 1 + 2 * (k : ℝ≥0) * ε κ r := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem negligible_finset_sum_push {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ≥0) (hf : ∀ i ∈ s, Negligible (f i)) :
    Negligible (fun κ => ∑ i ∈ s, f i κ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (show Negligible (fun _ => 0) from fun _ => by simp)
  | @insert a s ha ih =>
    have hsum : (fun κ => ∑ i ∈ insert a s, f i κ) = fun κ => f a κ + ∑ i ∈ s, f i κ :=
      funext fun κ => Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Asymptotic push-native impossibility of realizing `fanon` (per-`(C, Z)` quantifier order):**
no native `PushComponent` simulator family `S` (with arbitrary ideal fuel schedule `fuelS`) can
simulate `dummyAdversary` against `P` in `UC.TypedPush` with per-environment negligible error once
`P`'s single-active-client completeness across `k` distinct payloads eventually exceeds `1 + c`
(`c > 0`). -/
theorem not_typedPush_realizes_fanon (P : PlainAnonProtocol n Msg)
    (reqDom repDom : ℕ → List Bool → Bool) (C : Finset (Fin (n + 1))) {c₁ c₂ : Fin (n + 1)}
    (hc₁0 : c₁ ≠ 0) (hc₂0 : c₂ ≠ 0) (hne : c₁ ≠ c₂)
    (hc₁C : c₁ ∉ C) (hc₂C : c₂ ∉ C)
    (sched : List (AnonSchedStep n)) (hsched : ∀ st ∈ sched, st.Valid c₁ c₂)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, 1 + c ≤ ∑ j : Fin k, P.deliverProb sched C κ c₁ (m j)) :
    ¬ ∃ (S : ℕ → Finset (Fin (n + 1)) → FanonPushSimulator n
          (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
          (RoutedNetR AnonOutput (PlainAnonNetR n Msg)))
        (fuelS : ℕ → List Bool → ℕ),
        ∀ (C' : Finset (Fin (n + 1)))
          (Z : Environment (n + 1) AnonInput AnonOutput
            (RoutedNetQ (n + 1) AnonInput (PlainAnonNetQ n Msg))
            (RoutedNetR AnonOutput (PlainAnonNetR n Msg)))
          (pZ : Polynomial ℕ), Z.PolyBounded pZ →
          ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
            ∀ (κ : ℕ) (z : List Bool) {fuelR : ℕ},
              ucPullBridgeFuel (pZ.eval κ) 1 ≤ fuelR →
              Game.advantage
                (typedPushGame
                  (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C' Z κ) z fuelR)
                (typedPushGame
                  (fanonPushSystem n reqDom repDom κ C' (S κ C') (ucEnvComp Z κ)) z
                  (fuelS κ z)) ≤ ν κ := by
  rintro ⟨S, fuelS, hsim⟩
  have hex : ∀ j : Fin k, ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
      ∀ κ,
        Game.advantage
          (typedPushGame
            (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
              (senderEmitEnv sched c₁ (m j)) κ) [] (ucPullBridgeFuel (sched.length + 2) 1))
          (typedPushGame
            (fanonPushSystem n reqDom repDom κ C (S κ C)
              (ucEnvComp (senderEmitEnv sched c₁ (m j)) κ)) [] (fuelS κ [])) +
        Game.advantage
          (typedPushGame
            (ucTypedPushSystem P.toProtocol (dummyAdversary (n + 1) _ _) C
              (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) κ) []
            (ucPullBridgeFuel (sched.length + 2) 1))
          (typedPushGame
            (fanonPushSystem n reqDom repDom κ C (S κ C)
              (ucEnvComp (permuteEnv (Equiv.swap c₁ c₂) (senderEmitEnv sched c₁ (m j))) κ)) []
            (fuelS κ [])) ≤ ν κ := by
    intro j
    obtain ⟨ν₁, hν₁_neg, hν₁⟩ := hsim C _ _ (senderEmitEnv_polyBounded sched c₁ (m j))
    obtain ⟨ν₂, hν₂_neg, hν₂⟩ := hsim C _ _
      ((senderEmitEnv_polyBounded sched c₁ (m j)).permuteEnv (Equiv.swap c₁ c₂))
    refine ⟨fun κ => ν₁ κ + ν₂ κ, hν₁_neg.add hν₂_neg, fun κ => add_le_add
      (hν₁ κ [] (by simp only [Polynomial.eval_C, le_rfl]))
      (hν₂ κ [] (by simp only [Polynomial.eval_C, le_rfl]))⟩
  choose ν hν_neg hν_le using hex
  have hsum_neg : Negligible (fun κ => ∑ j : Fin k, ν j κ) :=
    negligible_finset_sum_push Finset.univ ν fun j _ => hν_neg j
  have ht : Filter.Tendsto (fun κ => ∑ j : Fin k, ν j κ) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hsum_neg 0
  obtain ⟨κ, hκ_comp, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  refine not_lt_of_ge ?_ (add_lt_add_of_le_of_lt (le_refl (1 : ℝ≥0)) hκ_lt)
  exact hκ_comp.trans
    ((deliverProb_sum_le_one_add_typedPush_advantage P reqDom repDom (S κ C) C hc₁0 hc₂0 hne
      hc₁C hc₂C sched hsched hinj κ [] (fuelS κ []) le_rfl).trans
      (add_le_add le_rfl (Finset.sum_le_sum fun j _ => hν_le j κ)))

end PushImpossibility

/-- Closed non-vacuous push-native witness: `directPlainAnonProtocol 2` refutes both concrete
`Game.IndistinguishableWithin` at error `1/5` (with real fuel `ucPullBridgeFuel 3 1 = 13`) and
asymptotic push-native realization of `fanon 2` against every native `PushComponent` simulator at
every ideal step budget. -/
private example :
    let P := directPlainAnonProtocol 2
    let dom : ℕ → List Bool → Bool := fun _ _ => true
    (∀ (S : ℕ → FanonPushSimulator 2
          (RoutedNetQ 3 AnonInput (PlainAnonNetQ 2 (List Bool)))
          (RoutedNetR AnonOutput (PlainAnonNetR 2 (List Bool))))
        (fuelS : ℕ → ℕ),
      ¬ Game.IndistinguishableWithin
        (fun Z κ' => typedPushGame
          (ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) ∅ Z κ') [] 13)
        (fun Z κ' => typedPushGame
          (fanonPushSystem 2 dom dom κ' ∅ (S κ') (ucEnvComp Z κ')) [] (fuelS κ'))
        (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q)
        (fun _ _ => (1 : ℝ≥0) / 5)) ∧
    (¬ ∃ (S : ℕ → Finset (Fin 3) → FanonPushSimulator 2
          (RoutedNetQ 3 AnonInput (PlainAnonNetQ 2 (List Bool)))
          (RoutedNetR AnonOutput (PlainAnonNetR 2 (List Bool))))
        (fuelS : ℕ → List Bool → ℕ),
        ∀ (C' : Finset (Fin 3))
          (Z : Environment 3 AnonInput AnonOutput
            (RoutedNetQ 3 AnonInput (PlainAnonNetQ 2 (List Bool)))
            (RoutedNetR AnonOutput (PlainAnonNetR 2 (List Bool))))
          (pZ : Polynomial ℕ), Z.PolyBounded pZ →
          ∃ ν : ℕ → ℝ≥0, Negligible ν ∧
            ∀ (κ : ℕ) (z : List Bool) {fuelR : ℕ},
              ucPullBridgeFuel (pZ.eval κ) 1 ≤ fuelR →
              Game.advantage
                (typedPushGame
                  (ucTypedPushSystem P.toProtocol (dummyAdversary 3 _ _) C' Z κ) z fuelR)
                (typedPushGame
                  (fanonPushSystem 2 dom dom κ C' (S κ C') (ucEnvComp Z κ)) z
                  (fuelS κ z)) ≤ ν κ) := by
  intro P dom
  have hsched : ∀ st ∈ ([.deliverClient 0] : List (AnonSchedStep 2)), st.Valid 1 2 := by
    intro st hm
    simp only [List.mem_singleton] at hm
    subst hm
    trivial
  let m : Fin 2 → List Bool := ![[false], [true]]
  have hinj : Function.Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [m]
  have hcomp : ∀ κ, ∑ j : Fin 2, P.deliverProb [.deliverClient 0] ∅ κ 1 (m j) = 2 := fun κ => by
    dsimp only [P]
    simp only [Fin.sum_univ_two, m,
      directPlainAnonProtocol_deliverProb_eq_one 2 ∅ κ (c := 1) (by decide) (by decide) (by decide)]
    norm_num
  refine ⟨fun S fuelS => not_plainAnon_fanon_typedPush_indistinguishableWithin_lt P dom dom S ∅
      (by decide) (by decide) (by decide) (by decide) (by decide) [.deliverClient 0] hsched hinj
      (κ := 0) [] (fun _ => 13) fuelS (by decide)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' []) q) (fun _ _ => (1 : ℝ≥0) / 5) 3
      (fun j => isQueryBounded_senderEmitEnv [.deliverClient 0] 1 (m j) 0 [])
      (fun j => isQueryBounded_permuteEnv _
        (isQueryBounded_senderEmitEnv [.deliverClient 0] 1 (m j) 0 []))
      (by rw [hcomp 0]; norm_num),
    not_typedPush_realizes_fanon P dom dom ∅ (by decide) (by decide) (by decide) (by decide)
      (by decide) [.deliverClient 0] hsched hinj (c := 1) zero_lt_one
      (Filter.Eventually.of_forall fun κ => by rw [hcomp κ]; norm_num)⟩

end Cslib.Crypto.Protocols.UC.TypedPush
