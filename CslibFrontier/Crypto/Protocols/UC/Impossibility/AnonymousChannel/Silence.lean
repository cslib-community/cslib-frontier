/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.AnonymousChannel.Defs
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Information-Theoretic Silence Bound for Plain-Model Anonymous Channels

This module proves the no-communication (silence) inequality used by
`CslibFrontier/Crypto/Protocols/UC/Impossibility/AnonymousChannel.lean`: in any plain-model
distributed protocol `P : PlainAnonProtocol n Msg` over a sender-tagged point-to-point network,
for any static corruption set `C`, any client `c != 0`, any multi-round schedule `sched` whose
`otherInput` and `deliverOther` steps avoid `c`, and any `k` pairwise-distinct request payloads
`m : Fin k -> List Bool`,

`sum_j P.deliverProb sched C kappa c (m j) <= 1 + sum_j P.emitProb sched C kappa c (m j)`.

On the event that `outbox c` remains empty throughout `.sendReq (m j)` and `sched`, every
`deliverClient` step is a no-op and every other party's local state, inbox, and outbox evolve
identically to an `m`-independent silent run `runSilentEnd`; hence the silent delivery
probabilities across pairwise-distinct payloads sum to at most `1`.

All definitions and results are original library infrastructure (no cited theorem and no
computational hardness assumption).

## Main results

* `Cslib.Crypto.Protocols.UC.deliverProb_le_silent_add_emitProb`: single-payload silence bound
  relating delivery probability to the `m`-independent silent issuer distribution and packet
  emission probability.
* `Cslib.Crypto.Protocols.UC.deliverProb_sum_le_one_add_emitProb`: `k`-payload information-theoretic
  silence (no-communication) bound.
* `Cslib.Crypto.Protocols.UC.deliverProb_add_le_one_add_emitProb`: 2-payload specialization for
  `m0 != m1`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped NNReal ENNReal

section Silence

variable {n : ℕ} {Msg : Type}

private abbrev PlainState (P : PlainAnonProtocol n Msg) :=
  DistributedState (n + 1) P.PartyState (PlainAnonNetState n Msg)

private abbrev PlainRouter (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1))) (κ : ℕ) :=
  corruptRouter C (P.toProtocol κ C)

private def AgreeOffClient (P : PlainAnonProtocol n Msg) (c : Fin (n + 1))
    (s₁ s₂ : PlainState P) : Prop :=
  s₁.net.outbox c = [] ∧
  (∀ j, j ≠ c → s₁.parties j = s₂.parties j) ∧
  (∀ j, j ≠ c → s₁.net.inbox j = s₂.net.inbox j) ∧
  (∀ j, j ≠ c → s₁.net.outbox j = s₂.net.outbox j)

private def stripClientSched : List (AnonSchedStep n) → List (AnonSchedStep n)
  | [] => []
  | .clientInput _ :: rest => stripClientSched rest
  | .deliverClient _ :: rest => stripClientSched rest
  | .otherInput j x :: rest => .otherInput j x :: stripClientSched rest
  | .deliverOther src idx :: rest => .deliverOther src idx :: stripClientSched rest

private noncomputable def pollIssuerOut (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (s : PlainState P) : PMF (Option AnonOutput) :=
  (Machine.closeEval (((PlainRouter P C κ).handle (.inl (0, .pollReq))).run s)).map Prod.fst

private noncomputable def runSchedEnd (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (c : Fin (n + 1)) (sched : List (AnonSchedStep n)) (s : PlainState P) :
    PMF (PlainState P) :=
  (Machine.closeEval ((PlainRouter P C κ).runFrom (runAnonSched (Msg := Msg) c sched) s)).map
    Prod.snd

private noncomputable def runSilentEnd (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (c : Fin (n + 1)) (sched : List (AnonSchedStep n)) (s : PlainState P) :
    PMF (PlainState P) :=
  (Machine.closeEval ((PlainRouter P C κ).runFrom
    (runAnonSched (Msg := Msg) c (stripClientSched sched)) s)).map Prod.snd

private theorem outbox_nonempty_monotone_end (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) (c : Fin (n + 1)) (sched : List (AnonSchedStep n))
    (s : PlainState P) (hne : s.net.outbox c ≠ []) :
    ∀ s' ∈ (runSchedEnd P C κ c sched s).support, s'.net.outbox c ≠ [] := by
  have hparty : ∀ (i : Fin (n + 1)) (x : AnonInput) (st : PlainState P),
      st.net.outbox c ≠ [] → ∀ out st',
      (out, st') ∈ (Machine.closeEval (((PlainRouter P C κ).handle (.inl (i, x))).run st)).support →
      st'.net.outbox c ≠ [] := by
    intro i x st hst out st' hm
    rw [plainAnon_handle_party] at hm
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte] at hm
      uc_norm at hm
      cases (PMF.mem_support_pure_iff _ _).mp hm
      exact hst
    · simp only [hi, ↓reduceIte] at hm
      uc_norm at hm
      supp_cases hm with ⟨res, _, hEq⟩
      cases (PMF.mem_support_pure_iff _ _).mp hEq
      by_cases hic : c = i
      · subst hic
        dsimp only
        simp only [Function.update_self, ne_eq, List.append_eq_nil_iff, not_and]
        exact fun hnil => absurd hnil hst
      · dsimp only
        rwa [Function.update_of_ne hic]
  induction sched generalizing s with
  | nil =>
    intro s' hm
    uc_norm [runSchedEnd, runAnonSched] at hm
    exact ((PMF.mem_support_pure_iff _ _).mp hm) ▸ hne
  | cons st rest ih =>
    intro s' hm
    cases st with
    | clientInput x =>
      uc_norm [runSchedEnd, runAnonSched, queryParty] at hm
      supp_cases hm with ⟨⟨out, s₁⟩, hs₁, hs₂⟩
      exact ih s₁ (hparty c x s hne out s₁ hs₁) s' hs₂
    | otherInput j x =>
      uc_norm [runSchedEnd, runAnonSched, queryParty] at hm
      supp_cases hm with ⟨⟨out, s₁⟩, hs₁, hs₂⟩
      exact ih s₁ (hparty j x s hne out s₁ hs₁) s' hs₂
    | deliverClient idx =>
      uc_norm [runSchedEnd, runAnonSched, queryAdv] at hm
      rw [plainAnon_handle_net] at hm
      uc_norm at hm
      exact ih _ (by rwa [plainAnon_outbox_preserve_net]) s' hm
    | deliverOther src idx =>
      uc_norm [runSchedEnd, runAnonSched, queryAdv] at hm
      rw [plainAnon_handle_net] at hm
      uc_norm at hm
      exact ih _ (by rwa [plainAnon_outbox_preserve_net]) s' hm

private theorem quiet_step_otherParty (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) {c j : Fin (n + 1)} (hjc : j ≠ c) (x : AnonInput)
    {s₁ s₂ : PlainState P} (hag : AgreeOffClient P c s₁ s₂)
    (f₁ f₂ : Option AnonOutput × PlainState P → PMF Bool)
    (hf : ∀ out st₁ st₂, AgreeOffClient P c st₁ st₂ → f₁ (out, st₁) true ≤ f₂ (out, st₂) true) :
    ((Machine.closeEval (((PlainRouter P C κ).handle (.inl (j, x))).run s₁)).bind f₁) true ≤
      ((Machine.closeEval (((PlainRouter P C κ).handle (.inl (j, x))).run s₂)).bind f₂) true := by
  rw [plainAnon_handle_party, plainAnon_handle_party]
  by_cases hj : j ∈ C
  · simp only [hj, ↓reduceIte]
    uc_norm
    exact hf none s₁ s₂ hag
  · simp only [hj, ↓reduceIte, hag.2.1 j hjc, hag.2.2.1 j hjc]
    uc_norm
    refine Probability.PMF.bind_apply_mono_on_support _ true fun res _ => ?_
    refine hf res.out _ _ ⟨?_, ?_, ?_, ?_⟩
    · dsimp only; rw [Function.update_of_ne hjc.symm]; exact hag.1
    · intro k hkc
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hkj, hag.2.1 k hkc]
    · intro k hkc
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hkj, hag.2.2.1 k hkc]
    · intro k hkc
      by_cases hkj : k = j
      · subst hkj; simp only [Function.update_self, hag.2.2.2 k hkc]
      · simp only [Function.update_of_ne hkj, hag.2.2.2 k hkc]

private theorem agreeOffClient_deliverOther (P : PlainAnonProtocol n Msg) {c src : Fin (n + 1)}
    (hsrc : src ≠ c) (idx : ℕ) {s₁ s₂ : PlainState P} (hag : AgreeOffClient P c s₁ s₂) :
    AgreeOffClient P c
      { s₁ with net := (plainAnonNetStep (.deliver src idx) s₁.net).2 }
      { s₂ with net := (plainAnonNetStep (.deliver src idx) s₂.net).2 } := by
  refine ⟨by rw [plainAnon_outbox_preserve_net]; exact hag.1, hag.2.1, ?_, ?_⟩
  · intro k hkc
    simp only [plainAnonNetStep, hag.2.2.2 src hsrc]
    cases (s₂.net.outbox src)[idx]? with
    | none => exact hag.2.2.1 k hkc
    | some pkt =>
      rcases pkt with ⟨dst, msg⟩
      by_cases hkd : k = dst
      · subst hkd; simp only [Function.update_self, hag.2.2.1 k hkc]
      · simp only [Function.update_of_ne hkd, hag.2.2.1 k hkc]
  · intro k hkc
    rw [plainAnon_outbox_preserve_net, plainAnon_outbox_preserve_net]
    exact hag.2.2.2 k hkc

private theorem agreeOffClient_of_clientStep (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) (c : Fin (n + 1)) (x : AnonInput)
    {s₁ s₂ st₁ : PlainState P} (hag : AgreeOffClient P c s₁ s₂) (out : Option AnonOutput)
    (hm : (out, st₁) ∈ (Machine.closeEval
      (((PlainRouter P C κ).handle (.inl (c, x))).run s₁)).support)
    (hem : st₁.net.outbox c = []) : AgreeOffClient P c st₁ s₂ := by
  rw [plainAnon_handle_party] at hm
  by_cases hc : c ∈ C
  · simp only [hc, ↓reduceIte] at hm
    uc_norm at hm
    cases (PMF.mem_support_pure_iff _ _).mp hm
    exact hag
  · simp only [hc, ↓reduceIte] at hm
    uc_norm at hm
    supp_cases hm with ⟨res, _, hEq⟩
    cases (PMF.mem_support_pure_iff _ _).mp hEq
    exact ⟨hem,
      fun k hkc => by update_simp; exact hag.2.1 k hkc,
      fun k hkc => by update_simp; exact hag.2.2.1 k hkc,
      fun k hkc => by update_simp; exact hag.2.2.2 k hkc⟩

private theorem quiet_clientStep_le (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (c : Fin (n + 1)) (x : AnonInput)
    {s₁ s₂ : PlainState P} (hag : AgreeOffClient P c s₁ s₂)
    (f₁ : PlainState P → PMF Bool) (B : ℝ≥0∞)
    (hEmpty : ∀ st₁, AgreeOffClient P c st₁ s₂ → f₁ st₁ true ≤ B)
    (hNonempty : ∀ st₁, st₁.net.outbox c ≠ [] → f₁ st₁ true = 0) :
    ((Machine.closeEval (((PlainRouter P C κ).handle (.inl (c, x))).run s₁)).bind
      fun y => f₁ y.2) true ≤ B := by
  refine Probability.PMF.bind_apply_le_on_support _ fun y hm => ?_
  rcases y with ⟨out, st₁⟩
  by_cases hem : st₁.net.outbox c = []
  · exact hEmpty st₁ (agreeOffClient_of_clientStep P C κ c x hag out hm hem)
  · rw [hNonempty st₁ hem]; exact zero_le

private noncomputable def quietPoll (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (c : Fin (n + 1)) (E : Option AnonOutput → Bool) (s : PlainState P) : PMF Bool :=
  if (s.net.outbox c).isEmpty then (pollIssuerOut P C κ s).map E else PMF.pure false

private theorem quietPoll_eq_zero_of_nonempty (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) (c : Fin (n + 1)) (E : Option AnonOutput → Bool)
    (sched : List (AnonSchedStep n)) (st₁ : PlainState P) (hne : st₁.net.outbox c ≠ []) :
    ((runSchedEnd P C κ c sched st₁).bind (quietPoll P C κ c E)) true = 0 := by
  rw [PMF.bind_apply, tsum_eq_zero_iff]
  intro s'
  by_cases hs' : s' ∈ (runSchedEnd P C κ c sched st₁).support
  · have hne' := outbox_nonempty_monotone_end P C κ c sched st₁ hne s' hs'
    have hf : (s'.net.outbox c).isEmpty = false := by
      cases h : s'.net.outbox c with
      | nil => exact absurd h hne'
      | cons _ _ => rfl
    simp [quietPoll, hf]
  · have h0 : runSchedEnd P C κ c sched st₁ s' = 0 := by
      simpa only [PMF.mem_support_iff, not_not] using hs'
    simp [h0]

private theorem quiet_runSchedEnd_le_silent (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) {c : Fin (n + 1)} (hc0 : c ≠ 0)
    (sched : List (AnonSchedStep n))
    (hsched : ∀ st ∈ sched, match st with
      | .otherInput j _ => j ≠ c
      | .deliverOther src _ => src ≠ c
      | _ => True)
    (E : Option AnonOutput → Bool) {s₁ s₂ : PlainState P} (hag : AgreeOffClient P c s₁ s₂) :
    ((Machine.closeEval ((PlainRouter P C κ).runFrom (runAnonSched (Msg := Msg) c sched) s₁)).bind
      fun x => quietPoll P C κ c E x.2) true ≤
      ((Machine.closeEval ((PlainRouter P C κ).runFrom
        (runAnonSched (Msg := Msg) c (stripClientSched sched)) s₂)).bind
        fun x => (pollIssuerOut P C κ x.2).map E) true := by
  induction sched generalizing s₁ s₂ with
  | nil =>
    uc_norm [stripClientSched, runAnonSched, quietPoll, hag.1, pollIssuerOut]
    exact quiet_step_otherParty P C κ hc0.symm .pollReq hag _ _ fun _ _ _ _ => le_rfl
  | cons st rest ih =>
    have hrest : ∀ st' ∈ rest, match st' with
        | .otherInput j _ => j ≠ c | .deliverOther src _ => src ≠ c | _ => True :=
      fun st' hm => hsched st' (List.mem_cons_of_mem _ hm)
    cases st with
    | clientInput x =>
      uc_norm [stripClientSched, runAnonSched, queryParty]
      exact quiet_clientStep_le P C κ c x hag _ _ (fun _ hag₁ => ih hrest hag₁) fun st₁ hne => by
        have hq := quietPoll_eq_zero_of_nonempty P C κ c E rest st₁ hne
        uc_norm [runSchedEnd] at hq
        exact hq
    | deliverClient idx =>
      uc_norm [stripClientSched, runAnonSched, queryAdv, PlainRouter]
      erw [plainAnon_closeEval_net P C κ (.deliver c idx) s₁]
      uc_norm [plainAnonNetStep, hag.1]
      exact ih hrest hag
    | otherInput j x =>
      uc_norm [stripClientSched, runAnonSched, queryParty]
      exact quiet_step_otherParty P C κ (hsched _ (List.mem_cons_self ..)) x hag _ _
        fun _ _ _ hag' => ih hrest hag'
    | deliverOther src idx =>
      uc_norm [stripClientSched, runAnonSched, queryAdv, PlainRouter]
      erw [plainAnon_closeEval_net P C κ (.deliver src idx) s₁,
        plainAnon_closeEval_net P C κ (.deliver src idx) s₂]
      uc_norm
      exact ih hrest (agreeOffClient_deliverOther P (hsched _ (List.mem_cons_self ..)) idx hag)

/-- `m`-independent distribution of issuer `0`'s output when client `c`'s steps are omitted from
`sched`. -/
noncomputable def silentIssuerDist (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) (c : Fin (n + 1)) (sched : List (AnonSchedStep n)) :
    PMF (Option AnonOutput) :=
  (P.toProtocol κ C).init.eval.bind fun s₀ =>
    (runSilentEnd P C κ c sched s₀).bind (pollIssuerOut P C κ)

private noncomputable def midSchedDist (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (c : Fin (n + 1)) (sched : List (AnonSchedStep n)) (m : List Bool) :
    PMF (PlainState P) :=
  (P.toProtocol κ C).init.eval.bind fun s₀ =>
    (Machine.closeEval (((PlainRouter P C κ).handle (.inl (c, .sendReq m))).run s₀)).bind
      fun y => runSchedEnd P C κ c sched y.2

private theorem eval_deliverCheckEnv_eq (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (c : Fin (n + 1)) (sched : List (AnonSchedStep n)) (m : List Bool) :
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) C (deliverCheckEnv sched c m) κ []).eval =
      (midSchedDist P C κ c sched m).bind fun s => (pollIssuerOut P C κ s).map (isReqPayload m) :=
  by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, deliverCheckEnv, midSchedDist,
    runSchedEnd, pollIssuerOut, queryParty]

private theorem eval_senderEmitEnv_eq (P : PlainAnonProtocol n Msg) (C : Finset (Fin (n + 1)))
    (κ : ℕ) (c : Fin (n + 1)) (sched : List (AnonSchedStep n)) (m : List Bool) :
    (exec P.toProtocol (dummyAdversary (n + 1) _ _) C (senderEmitEnv sched c m) κ []).eval =
      (midSchedDist P C κ c sched m).map fun s => !(s.net.outbox c).isEmpty := by
  uc_norm [exec_dummyAdversary, Machine.run, Machine.link, senderEmitEnv, midSchedDist,
    runSchedEnd, queryParty, queryAdv]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun y₂ => ?_)))
  rw [show (Machine.closeProgram (((corruptRouter C (P.toProtocol κ C)).handle
    (.inr (.inr (.readOutbox c)))).run y₂.2)).eval =
    PMF.pure (.inr (.outbox (y₂.2.net.outbox c)), y₂.2) from
    plainAnon_closeEval_net P C κ (.readOutbox c) y₂.2]
  uc_norm

/-- Single-payload silence bound: delivery probability on payload `m` is at most the `m`-independent
silent issuer match probability plus client `c`'s packet-emission probability. -/
theorem deliverProb_le_silent_add_emitProb (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) {c : Fin (n + 1)} (hc0 : c ≠ 0)
    (sched : List (AnonSchedStep n))
    (hsched : ∀ st ∈ sched, match st with
      | .otherInput j _ => j ≠ c
      | .deliverOther src _ => src ≠ c
      | _ => True)
    (m : List Bool) :
    P.deliverProb sched C κ c m ≤
      Game.succProbability ((silentIssuerDist P C κ c sched).map (isReqPayload m)) +
      P.emitProb sched C κ c m := by
  rw [PlainAnonProtocol.deliverProb, PlainAnonProtocol.emitProb, eval_deliverCheckEnv_eq,
    eval_senderEmitEnv_eq, ← ENNReal.coe_le_coe, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal]
  refine (show ((midSchedDist P C κ c sched m).bind fun s =>
        (pollIssuerOut P C κ s).map (isReqPayload m)) true ≤
      ((midSchedDist P C κ c sched m).bind (quietPoll P C κ c (isReqPayload m))) true +
        ((midSchedDist P C κ c sched m).map fun s => !(s.net.outbox c).isEmpty) true by
    rw [PMF.bind_apply, PMF.bind_apply, PMF.map_apply, ← tsum_add]
    refine tsum_le_tsum fun s => ?_
    cases he : (s.net.outbox c).isEmpty with
    | true => simp [quietPoll, he]
    | false =>
      simp only [quietPoll, he, Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false,
        Bool.not_false, mul_zero, zero_add]
      exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ true)).trans (add_le_add ?_ le_rfl)
  simp only [midSchedDist, silentIssuerDist, PMF.bind_bind, PMF.map_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun s₀ hs₀ => ?_
  have hnet₀ : s₀.net.outbox c = [] := by
    rw [(PMF.mem_support_pure_iff _ _).mp ((P.toDistributed.mem_support_init_iff κ s₀).mp hs₀).2]
    rfl
  exact quiet_clientStep_le P C κ c (.sendReq m)
    ⟨hnet₀, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ _ _
    (fun _ hag₁ => by
      uc_norm [runSchedEnd, runSilentEnd]
      exact quiet_runSchedEnd_le_silent P C κ hc0 sched hsched (isReqPayload m) hag₁)
    (fun st₁ hne => quietPoll_eq_zero_of_nonempty P C κ c (isReqPayload m) sched st₁ hne)

private theorem sum_tsum_ennreal {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∑' a, f i a = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih, tsum_add]

private theorem sum_succProbability_isReqPayload_le_one {k : ℕ} (μ : PMF (Option AnonOutput))
    {m : Fin k → List Bool} (hinj : Function.Injective m) :
    ∑ j : Fin k, Game.succProbability (μ.map (isReqPayload (m j))) ≤ 1 := by
  rw [← ENNReal.coe_le_coe]
  push_cast
  simp only [Game.coe_succProbability_ennreal, PMF.map_apply]
  rw [sum_tsum_ennreal]
  refine (tsum_le_tsum fun out => ?_).trans (PMF.tsum_coe μ).le
  cases out with
  | none => simp [isReqPayload]
  | some o =>
    cases o with
    | handle _ | reply _ => simp [isReqPayload]
    | req _ p =>
      by_cases hex : ∃ j : Fin k, p = m j
      · rcases hex with ⟨j₀, rfl⟩
        rw [Finset.sum_eq_single j₀]
        · simp [isReqPayload]
        · intro j _ hjne
          have hpne : m j₀ ≠ m j := fun h => hjne (hinj h).symm
          simp [isReqPayload, hpne]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      · rw [Finset.sum_eq_zero fun j _ => by
          have hpne : p ≠ m j := fun h => hex ⟨j, h⟩
          simp [isReqPayload, hpne]]
        exact zero_le

/-- **Information-theoretic silence (no-communication) bound (`k` payloads):** for any `k`
pairwise-distinct payloads `m : Fin k -> List Bool`, the sum of single-active-client delivery
completeness probabilities is bounded by `1` plus the sum of client `c`'s packet-emission
probabilities. -/
theorem deliverProb_sum_le_one_add_emitProb (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) {c : Fin (n + 1)} (hc0 : c ≠ 0)
    (sched : List (AnonSchedStep n))
    (hsched : ∀ st ∈ sched, match st with
      | .otherInput j _ => j ≠ c
      | .deliverOther src _ => src ≠ c
      | _ => True)
    {k : ℕ} {m : Fin k → List Bool} (hinj : Function.Injective m) :
    ∑ j : Fin k, P.deliverProb sched C κ c (m j) ≤
      1 + ∑ j : Fin k, P.emitProb sched C κ c (m j) := by
  calc
    ∑ j : Fin k, P.deliverProb sched C κ c (m j)
      ≤ ∑ j : Fin k, (Game.succProbability
            ((silentIssuerDist P C κ c sched).map (isReqPayload (m j))) +
          P.emitProb sched C κ c (m j)) :=
        Finset.sum_le_sum fun j _ =>
          deliverProb_le_silent_add_emitProb P C κ hc0 sched hsched (m j)
    _ = (∑ j : Fin k, Game.succProbability
            ((silentIssuerDist P C κ c sched).map (isReqPayload (m j)))) +
          ∑ j : Fin k, P.emitProb sched C κ c (m j) := Finset.sum_add_distrib
    _ ≤ 1 + ∑ j : Fin k, P.emitProb sched C κ c (m j) :=
      add_le_add (sum_succProbability_isReqPayload_le_one (silentIssuerDist P C κ c sched) hinj)
        le_rfl

/-- Two-payload specialization of `deliverProb_sum_le_one_add_emitProb` for `m0 != m1`. -/
theorem deliverProb_add_le_one_add_emitProb (P : PlainAnonProtocol n Msg)
    (C : Finset (Fin (n + 1))) (κ : ℕ) {c : Fin (n + 1)} (hc0 : c ≠ 0)
    (sched : List (AnonSchedStep n))
    (hsched : ∀ st ∈ sched, match st with
      | .otherInput j _ => j ≠ c
      | .deliverOther src _ => src ≠ c
      | _ => True)
    {m₀ m₁ : List Bool} (hm : m₀ ≠ m₁) :
    P.deliverProb sched C κ c m₀ + P.deliverProb sched C κ c m₁ ≤
      1 + P.emitProb sched C κ c m₀ + P.emitProb sched C κ c m₁ := by
  let m : Fin 2 → List Bool := ![m₀, m₁]
  have hinj : Function.Injective m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [m, hm.symm]
  have h := deliverProb_sum_le_one_add_emitProb P C κ hc0 sched hsched hinj
  simpa only [Fin.sum_univ_two, m, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc] using h

end Silence

end Cslib.Crypto.Protocols.UC
