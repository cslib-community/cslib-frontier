/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Impossibility.DuplexChannel
public import CslibFrontier.Crypto.Protocols.UC.TypedPush.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Probability.PMF.Support

/-!
# `UC.TypedPush` Pull-Bridge Lift for Duplex Channel MITM Impossibility

Lifts the plain-model unauthenticated MITM forgery and substitution bounds of
`CslibFrontier/Crypto/Protocols/UC/Impossibility/DuplexChannel.lean` into `UC.TypedPush` via
`ucTypedPushGame` (`CslibFrontier/Crypto/Protocols/UC/TypedPush/Concrete.lean` and
`CslibFrontier/Crypto/Protocols/UC/TypedPush/PullBridge.lean`).

The real-side equalities use external-query bounds (`Machine.isExtQueryBounded_id` and
`isExtQueryBounded_mitmForgeEnv` / `isExtQueryBounded_mitmTamperEnv`) together with
`ucPullBridgeFuel`. On the ideal side (`fauthDuplex dom`), both `mitmForgeEnv` and `mitmTamperEnv`
evaluate to `PMF.pure false` unconditionally for every simulator `S` and every scheduler fuel
`fuelI`, with no simulator query bound or fuel hypothesis needed.

Scope: this lifts strictly through the embedded pull-bridge wrappers (`ucAdvComp`, `ucEnvComp`);
arbitrary native `PushComponent` adversaries and environments outside the pull-bridge embedding
are not covered.

## Main results

* `ucTypedPushGame_real_mitmForge_eq`, `ucTypedPushGame_fauthDuplex_mitmForge_eq_pure_false`,
  `deliverProb_le_typedPush_advantage_mitmForge`,
  `deliverProb_le_of_typedPush_indistinguishableWithin_mitmForge`,
  `not_typedPush_indistinguishableWithin_fauthDuplex_forge`,
  `not_typedPush_realizes_fauthDuplex_forge`:
  `UC.TypedPush` forgery bounds and concrete/asymptotic impossibility (all in
  `Cslib.Crypto.Protocols.UC.DuplexChannel.TypedPush`).
* `ucTypedPushGame_real_mitmTamper_eq`, `ucTypedPushGame_fauthDuplex_mitmTamper_eq_pure_false`,
  `deliverProb_le_typedPush_advantage_mitmTamper`,
  `deliverProb_le_of_typedPush_indistinguishableWithin_mitmTamper`,
  `not_typedPush_indistinguishableWithin_fauthDuplex_tamper`,
  `not_typedPush_realizes_fauthDuplex_tamper`:
  `UC.TypedPush` substitution bounds and concrete/asymptotic impossibility.
-/

namespace Cslib.Crypto.Protocols.UC.DuplexChannel.TypedPush

open Polynomial
open Cslib.Crypto.Protocols.UC.TypedPush
open scoped NNReal

/-- Adversary type matching `fauthDuplex` and the unauthenticated network interface. -/
public abbrev DuplexAdv (Msg : Type) :=
  ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
    (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
    (RoutedNetR (List Bool) (DuplexNetR Msg))

private abbrev DuplexSys (Msg : Type) (dom : ℕ → List Bool → Bool) (S : DuplexAdv Msg)
    (Z : DuplexEnv Msg) (κ : ℕ) :=
  ucTypedPushSystem (fauthDuplex dom).toProtocol S ∅ Z κ

/-! ### Unconditional ideal-side `PMF.pure false` invariant for `fauthDuplex` -/

private def SafeDuplexProg {Msg : Type} (dir : Fin 2) (w? : Option (List Bool))
    (w : List Bool) : DuplexProg Msg Bool → Prop
  | .pure b => b = false
  | .liftBind (.inl _) k => ∀ a, SafeDuplexProg dir w? w (k a)
  | .liftBind (.inr (.inl (j, .send _))) k => j ≠ dir ∧ ∀ r, SafeDuplexProg dir w? w (k r)
  | .liftBind (.inr (.inl (j, .recv))) k =>
    if j = 1 - dir then ∀ r, (r = none ∨ r = w?) → SafeDuplexProg dir w? w (k r)
    else ∀ r, SafeDuplexProg dir w? w (k r)
  | .liftBind (.inr (.inr _)) k => ∀ r, SafeDuplexProg dir w? w (k r)

private def EnvQuerySafe {Msg : Type} (dir : Fin 2) (w? : Option (List Bool)) (w : List Bool)
    (q : (Fin 2 × AuthInput) ⊕ RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
    (cont : execSpec 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)) q → DuplexProg Msg Bool) : Prop :=
  match q with
  | .inl (j, .recv) =>
    if j = 1 - dir then ∀ r, (r = none ∨ r = w?) → SafeDuplexProg dir w? w (cont r)
    else ∀ r, SafeDuplexProg dir w? w (cont r)
  | _ => ∀ r, SafeDuplexProg dir w? w (cont r)

private theorem safeDuplexProg_bind_noSend {Msg α : Type} (dir : Fin 2) (w? : Option (List Bool))
    (w : List Bool) {p : DuplexProg Msg α} {k : α → DuplexProg Msg Bool}
    (hp : ProbOracleComp.QueriesSatisfy (fun q => match q with
        | .inl (j, .send _) => j ≠ dir
        | _ => True) p)
    (hk : ∀ a, SafeDuplexProg dir w? w (k a)) :
    SafeDuplexProg dir w? w (p >>= k) := by
  induction p using OracleComp.induction with
  | pure a => exact hk a
  | query_bind u f ih =>
    have hq := (OracleComp.QueriesSatisfy.liftBind_iff (q := u)).mp hp
    rcases u with n | q
    · exact fun a => ih a (hq.2 a)
    · rcases q with ⟨j, x⟩ | aq
      · cases x with
        | send _ => exact ⟨hq.1, fun r => ih r (hq.2 r)⟩
        | recv =>
          change if j = 1 - dir then ∀ r, (r = none ∨ r = w?) → SafeDuplexProg dir w? w (f r >>= k)
            else ∀ r, SafeDuplexProg dir w? w (f r >>= k)
          split_ifs
          · exact fun r _ => ih r (hq.2 r)
          · exact fun r => ih r (hq.2 r)
      · exact fun r => ih r (hq.2 r)

private theorem safeDuplexProg_mitmBody {Msg : Type} (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (κ : ℕ) (inp : Fin 2 → AuthInput) (w? : Option (List Bool)) (w : List Bool)
    (hne : w? ≠ some w) :
    SafeDuplexProg dir w? w
      (do let stS ← ProbOracleComp.sample ((P.party dir).initState κ)
          mitmRelayLoop P dir κ inp P.sched stS
          let out ← queryParty (1 - dir) .recv
          return decide (out = some w)) := by
  let NoSend : (Fin 2 × AuthInput) ⊕ RoutedNetQ 2 AuthInput (DuplexNetQ Msg) → Prop :=
    fun q => match q with | .inl (j, .send _) => j ≠ dir | _ => True
  have hno_loop : ∀ (sched : List DuplexRelayStep) (stS : PlainDuplexPartyState (P.party dir)),
      ProbOracleComp.QueriesSatisfy NoSend (mitmRelayLoop P dir κ inp sched stS) := fun sched => by
    induction sched with
    | nil => exact fun _ => OracleComp.QueriesSatisfy.pure _
    | cons step rest ih =>
      intro stS
      cases step with
      | input i =>
        dsimp only [mitmRelayLoop]
        split_ifs
        · exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => ih _
        · refine (ProbOracleComp.QueriesSatisfy.query
            (q := Sum.inl (1 - dir, inp (1 - dir))) ?_).bind fun _ => ih _
          cases inp (1 - dir) with
          | send _ => exact (by fin_cases dir <;> decide : (1 - dir : Fin 2) ≠ dir)
          | recv => trivial
      | relay src =>
        dsimp only [mitmRelayLoop]
        split_ifs
        · cases stS.popPending.1 with
          | none => exact ih _
          | some _ => exact (ProbOracleComp.QueriesSatisfy.query trivial).bind fun _ => ih _
        · refine (ProbOracleComp.QueriesSatisfy.query
            (q := Sum.inr (Sum.inr (DuplexNetQ.recv (1 - dir)))) trivial).bind fun r => ?_
          rcases r with _ | ((_ | _) | _) <;> try exact ih stS
          exact (ProbOracleComp.QueriesSatisfy.sample _).bind fun _ => ih _
  refine safeDuplexProg_bind_noSend dir w? w (ProbOracleComp.QueriesSatisfy.sample _) fun stS => ?_
  refine safeDuplexProg_bind_noSend dir w? w (hno_loop P.sched stS) fun _ => ?_
  change if 1 - dir = 1 - dir then
    ∀ r, (r = none ∨ r = w?) → SafeDuplexProg dir w? w (pure (decide (r = some w)))
  else ∀ r, SafeDuplexProg dir w? w (pure (decide (r = some w)))
  rw [ite_eq_left rfl]
  rintro (_ | v) h
  · rfl
  · rcases h with h | h
    · cases h
    · have hvw : v ≠ w := fun eq => hne (eq ▸ h.symm)
      rw [show decide (some v = some w) = false by simp [hvw]]
      rfl

private def SafeCompStep {Msg : Type} (dir : Fin 2) (w? : Option (List Bool)) (w : List Bool) :
    UC.CompStep (execSpec 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg))) Bool → Prop
  | .done b => b = false
  | .wait (.inl (j, .send _)) k => j ≠ dir ∧ ∀ r, SafeDuplexProg dir w? w (k r)
  | .wait q k => EnvQuerySafe dir w? w q k

private theorem mem_support_advance_safe {Msg : Type} (dir : Fin 2) (w? : Option (List Bool))
    (w : List Bool) {p : DuplexProg Msg Bool} (hp : SafeDuplexProg dir w? w p)
    {cs : UC.CompStep _ Bool} (hcs : cs ∈ (UC.advance p).eval.support) :
    SafeCompStep dir w? w cs := by
  induction p using OracleComp.induction with
  | pure b =>
    rw [UC.advance_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcs
    subst hcs
    exact hp
  | query_bind u f ih =>
    rcases u with n | q
    · rw [show UC.advance (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) f) =
          ProbComp.unifFin n >>= fun a => UC.advance (f a) from rfl,
        ProbComp.eval_bind, PMF.mem_support_bind_iff] at hcs
      obtain ⟨a, _, ha⟩ := hcs
      exact ih a (hp a) ha
    · rw [UC.advance_query, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hcs
      subst hcs
      rcases q with ⟨j, x⟩ | _
      · cases x <;> exact hp
      · exact hp

private theorem duplex_backdoor_preserves (dir : Fin 2) (w? : Option (List Bool))
    (q : DuplexBackdoor) (sD : DuplexState) (h : (sD.get dir).msg = w?) :
    ((DuplexState.backdoor q sD).2.get dir).msg = w? := by
  cases q with
  | leak _ => exact h
  | release j =>
    by_cases hj : j = dir
    · subst hj
      simp only [DuplexState.backdoor, AuthSlot.release, DuplexState.get_set_self]
      split_ifs <;> exact h
    · simpa only [DuplexState.backdoor, DuplexState.get_set_of_ne _ (Ne.symm hj)] using h

private structure SafeSysInv {Msg : Type} (dom : ℕ → List Bool → Bool) (S : DuplexAdv Msg)
    (Z : DuplexEnv Msg) (κ : ℕ) (dir : Fin 2) (w? : Option (List Bool)) (w : List Bool)
    (ts : SchedulerState
      (ucEnvSig 2 AuthInput (List Bool)
        (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
        (RoutedNetR (List Bool) (DuplexNetR Msg)))
      (ucNodeSig 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
        (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
        (RoutedNetR (List Bool) (DuplexNetR Msg))))
    (st : SystemState (DuplexSys Msg dom S Z κ)) : Prop where
  out_ne_true : ts.output ≠ some true
  slot_eq : ((st.node .proto).get dir).msg = w?
  start_safe : ts.output = none → ∀ z', ts.token = .env (.start z') →
    SafeDuplexProg dir w? w (Z κ z')
  env_safe : ∀ q cont, st.env = some ⟨q, cont⟩ → EnvQuerySafe dir w? w q cont
  party_tok_safe : ts.output = none → ∀ j x,
    ts.token = .node PushRole.proto ⟨PushProtoIn.partyQuery, (j, x)⟩ →
    (∀ v, x = .send v → j ≠ dir) ∧ ∃ cont, st.env = some ⟨.inl (j, x), cont⟩
  reply_safe : ts.output = none → ∀ r, ts.token = .env (.deliver ⟨.partyReply, r⟩) →
    (∃ cont, st.env = some ⟨.inl (1 - dir, .recv), cont⟩) → r = none ∨ r = w?

private abbrev EnvStepPost {Msg : Type} (dir : Fin 2) (w? : Option (List Bool)) (w : List Bool)
    (o : EnvOutcome (ucEnvSig 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg))))
    (e' : Option (UCEnvCont 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)))) : Prop :=
  (∀ b, o = .decide b → b = false) ∧
  (∀ q cont, e' = some ⟨q, cont⟩ → EnvQuerySafe dir w? w q cont) ∧
  (∀ j x, o = .emit .partyQuery (j, x) →
    (∀ v, x = .send v → j ≠ dir) ∧ ∃ cont, e' = some ⟨.inl (j, x), cont⟩)

private theorem safeSysInv_mk_quiet {Msg : Type} {dom : ℕ → List Bool → Bool} {S : DuplexAdv Msg}
    {Z : DuplexEnv Msg} {κ : ℕ} {dir : Fin 2} {w? : Option (List Bool)} {w : List Bool}
    {ts' : SchedulerState (ucEnvSig 2 AuthInput (List Bool)
        (RoutedNetQ 2 AuthInput (DuplexNetQ Msg)) (RoutedNetR (List Bool) (DuplexNetR Msg)))
      (ucNodeSig 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))
        (RoutedNetQ 2 AuthInput (DuplexNetQ Msg)) (RoutedNetR (List Bool) (DuplexNetR Msg)))}
    {st' : SystemState (DuplexSys Msg dom S Z κ)}
    (hout : ts'.output ≠ some true)
    (hslot : ((st'.node PushRole.proto : DuplexState).get dir).msg = w?)
    (henv : ∀ q cont, st'.env = some ⟨q, cont⟩ → EnvQuerySafe dir w? w q cont)
    (hnostart : ts'.output = none → ∀ z, ts'.token ≠ .env (.start z))
    (hnoparty : ts'.output = none → ∀ j x, ts'.token ≠ .node .proto ⟨.partyQuery, (j, x)⟩)
    (hnoreply : ts'.output = none → ∀ r, ts'.token ≠ .env (.deliver ⟨.partyReply, r⟩)) :
    SafeSysInv dom S Z κ dir w? w ts' st' :=
  ⟨hout, hslot, fun ho z h => (hnostart ho z h).elim, henv,
    fun ho j x h => (hnoparty ho j x h).elim, fun ho r h _ => (hnoreply ho r h).elim⟩

private theorem env_advance_safe {Msg : Type} (dir : Fin 2) (w? : Option (List Bool))
    (w : List Bool) (prog : DuplexProg Msg Bool) (hp : SafeDuplexProg dir w? w prog)
    {o e'} (hs : (o, e') ∈ (ucEnvAction <$> UC.advance prog).eval.support) :
    EnvStepPost dir w? w o e' := by
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hs
  obtain ⟨cs, hcs, heq⟩ := hs
  have hsafe := mem_support_advance_safe dir w? w hp hcs
  cases cs with
  | done b =>
    simp only [ucEnvAction, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨fun _ h => by
      cases h
      exact hsafe, (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | wait q k =>
    rcases q with ⟨j, x⟩ | aq
    · simp only [ucEnvAction, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨(fun _ h => by cases h), ?_, ?_⟩
      · intro q' cont hq
        obtain ⟨rfl, hk⟩ := Sigma.mk.inj (Option.some.inj hq)
        cases eq_of_heq hk
        cases x
        · exact hsafe.2
        · exact hsafe
      · intro j' x' h
        simp only [EnvOutcome.emit.injEq] at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h.2)
        refine ⟨fun v hv => ?_, ⟨k, rfl⟩⟩
        subst hv
        exact hsafe.1
    · simp only [ucEnvAction, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨(fun _ h => by cases h), ?_, (fun _ _ h => by cases h)⟩
      intro q' cont hq
      obtain ⟨rfl, hk⟩ := Sigma.mk.inj (Option.some.inj hq)
      cases eq_of_heq hk
      exact hsafe

private theorem safeSysInv_stepEnv_emitAdv {Msg : Type} {dom : ℕ → List Bool → Bool}
    {S : DuplexAdv Msg} {Z : DuplexEnv Msg} {κ : ℕ} {dir : Fin 2} {w? : Option (List Bool)}
    {w : List Bool} {ts : SchedulerState _ _} {st' : SystemState (DuplexSys Msg dom S Z κ)}
    (ho : ts.output = none) (m : RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
    (hslot : ((st'.node PushRole.proto : DuplexState).get dir).msg = w?)
    (henv : ∀ q cont, st'.env = some ⟨q, cont⟩ → EnvQuerySafe dir w? w q cont) :
    SafeSysInv dom S Z κ dir w? w
      (SchedulerState.stepEnv (DuplexSys Msg dom S Z κ).wiring ts (.emit .advQuery m)) st' := by
  refine safeSysInv_mk_quiet (by simp [ho, typed_push_simps]) hslot henv ?_ ?_ ?_ <;>
    simp [DuplexSys, ucTypedPushSystem, execSystem, typed_push_simps, pushWiring,
      ActiveToken.ofDest]

private theorem stepNode_proto_net_inv {Msg : Type} {dom : ℕ → List Bool → Bool}
    {S : DuplexAdv Msg} {Z : DuplexEnv Msg} {κ : ℕ} {dir : Fin 2} {w? : Option (List Bool)}
    {w : List Bool} {ts : SchedulerState _ _} {st : SystemState (DuplexSys Msg dom S Z κ)}
    (hinv : SafeSysInv dom S Z κ dir w? w ts st) (ho : ts.output = none) (r)
    (s' : ((DuplexSys Msg dom S Z κ).comp PushRole.proto).State)
    (hs' : ((s' : DuplexState).get dir).msg = w?) :
    SafeSysInv dom S Z κ dir w? w
      (SchedulerState.stepNode (DuplexSys Msg dom S Z κ).wiring PushRole.proto ts
        (PushOutcome.emit PushProtoOut.netReply r))
      (st.updateNode PushRole.proto s') := by
  refine safeSysInv_mk_quiet (by simp [ho, typed_push_simps])
    (by rw [SystemState.updateNode_node_self]; exact hs') hinv.env_safe ?_ ?_ ?_ <;>
    simp [DuplexSys, ucTypedPushSystem, execSystem, typed_push_simps, pushWiring,
      ActiveToken.ofDest]

private theorem safeSysInv_step_env {Msg : Type} (dom : ℕ → List Bool → Bool) (S : DuplexAdv Msg)
    (Z : DuplexEnv Msg) (κ : ℕ) (dir : Fin 2) (w? : Option (List Bool)) (w : List Bool)
    {ts : SchedulerState _ _} {st : SystemState (DuplexSys Msg dom S Z κ)}
    (hinv : SafeSysInv dom S Z κ dir w? w ts st)
    (ho : ts.output = none) {d} (ht : ts.token = .env d)
    {y : SchedulerState _ _ × SystemState (DuplexSys Msg dom S Z κ)}
    (hy : y ∈ (step (DuplexSys Msg dom S Z κ) ts st).eval.support) :
    SafeSysInv dom S Z κ dir w? w y.1 y.2 := by
  rw [step_env (DuplexSys Msg dom S Z κ) ho ht st, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hy
  obtain ⟨⟨o, e'⟩, hoe, hy⟩ := hy
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
  subst hy
  have hnoop (h : (o, e') ∈ (pure (.decide false, st.env) :
      ProbComp (_ × _)).eval.support) : EnvStepPost dir w? w o e' := by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa [ProbComp.eval_pure] using h)
    exact ⟨fun _ hb => by cases hb; rfl, hinv.env_safe, fun _ _ he => nomatch he⟩
  have hres : EnvStepPost dir w? w o e' := by
    rcases d with z' | ⟨p, m⟩ | _
    · exact env_advance_safe dir w? w (Z κ z') (hinv.start_safe ho z' ht) hoe
    · cases p <;> rcases hsE : st.env with _ | ⟨⟨j, x⟩ | aq, cont⟩ <;> rw [hsE] at hoe
      all_goals try exact hnoop (by
        simpa [DuplexSys, ucTypedPushSystem, execSystem, ucEnvComp, hsE] using hoe)
      · refine env_advance_safe dir w? w (cont m) ?_ hoe
        have h := hinv.env_safe _ _ hsE
        cases x with
        | send _ => exact h m
        | recv =>
          by_cases hj : j = 1 - dir
          · subst hj
            simp only [EnvQuerySafe, ↓reduceIte] at h
            exact h m (hinv.reply_safe ho m ht ⟨cont, hsE⟩)
          · simp only [EnvQuerySafe, hj, ↓reduceIte] at h
            exact h m
      · exact env_advance_safe dir w? w (cont m) (hinv.env_safe _ _ hsE m) hoe
    · exact hnoop (by simpa [DuplexSys, ucTypedPushSystem, execSystem, ucEnvComp] using hoe)
  cases o with
  | decide b =>
    exact safeSysInv_mk_quiet (by simp [hres.1 b rfl, typed_push_simps]) hinv.slot_eq hres.2.1
      (fun h => by simp [typed_push_simps] at h) (fun h => by simp [typed_push_simps] at h)
      (fun h => by simp [typed_push_simps] at h)
  | emit p msg =>
    cases p
    · refine ⟨by simp [ho, typed_push_simps], hinv.slot_eq,
        fun _ _ hz => by simp [DuplexSys, ucTypedPushSystem, execSystem, typed_push_simps,
          pushWiring, ActiveToken.ofDest] at hz, hres.2.1, fun _ j x hj => ?_,
        fun _ _ hr => by simp [DuplexSys, ucTypedPushSystem, execSystem, typed_push_simps,
          pushWiring, ActiveToken.ofDest] at hr⟩
      simp only [DuplexSys, ucTypedPushSystem, execSystem, SchedulerState.stepEnv,
        typed_push_simps, pushWiring, ActiveToken.ofDest, ActiveToken.node.injEq,
        true_and] at hj
      cases eq_of_heq hj
      exact hres.2.2 j x rfl
    · exact safeSysInv_stepEnv_emitAdv ho msg hinv.slot_eq hres.2.1

private theorem proto_mem_partyQuery {Msg : Type} (dom : ℕ → List Bool → Bool)
    (S : DuplexAdv Msg) (Z : DuplexEnv Msg) (κ : ℕ) (j : Fin 2) (x : AuthInput)
    (s : ((DuplexSys Msg dom S Z κ).comp PushRole.proto).State)
    {o s'} (h : (o, s') ∈ (((DuplexSys Msg dom S Z κ).comp PushRole.proto).handle
      ⟨PushProtoIn.partyQuery, (j, x)⟩ s).eval.support) :
    o = PushOutcome.emit PushProtoOut.partyReply (DuplexState.input dom j x s).1 ∧
    s' = (DuplexState.input dom j x s).2 := by
  have hH : (((DuplexSys Msg dom S Z κ).comp PushRole.proto).handle
      ⟨PushProtoIn.partyQuery, (j, x)⟩ s).eval =
    PMF.pure (PushOutcome.emit PushProtoOut.partyReply (DuplexState.input dom j x s).1,
      (DuplexState.input dom j x s).2) := by
    simp only [DuplexSys, ucTypedPushSystem, execSystem, ucProtoComp,
      UC.corruptRouter_handle_inl_of_notMem _ _ (Finset.notMem_empty j),
      fauthDuplex, IdealFunctionality.toProtocol, StateT.run, ProbOracleComp.sample_pure]
    rfl
  rw [hH] at h
  exact Prod.mk.inj (Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ h))

private theorem proto_mem_netInl {Msg : Type} (dom : ℕ → List Bool → Bool)
    (S : DuplexAdv Msg) (Z : DuplexEnv Msg) (κ : ℕ) (j : Fin 2) (x : AuthInput)
    (s : ((DuplexSys Msg dom S Z κ).comp PushRole.proto).State)
    {o s'} (h : (o, s') ∈ (((DuplexSys Msg dom S Z κ).comp PushRole.proto).handle
      ⟨PushProtoIn.netQuery, Sum.inl (j, x)⟩ s).eval.support) :
    o = PushOutcome.emit PushProtoOut.netReply (Sum.inl none) ∧ s' = s := by
  have hH : (((DuplexSys Msg dom S Z κ).comp PushRole.proto).handle
      ⟨PushProtoIn.netQuery, Sum.inl (j, x)⟩ s).eval =
    PMF.pure (PushOutcome.emit PushProtoOut.netReply (Sum.inl none), s) := by
    simp only [DuplexSys, ucTypedPushSystem, execSystem, ucProtoComp,
      UC.corruptRouter_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty j), StateT.run]
    rfl
  rw [hH, PMF.mem_support_pure_iff] at h
  exact Prod.mk.inj h

private theorem proto_mem_netInr {Msg : Type} (dom : ℕ → List Bool → Bool)
    (S : DuplexAdv Msg) (Z : DuplexEnv Msg) (κ : ℕ) (bq : DuplexBackdoor)
    (s : ((DuplexSys Msg dom S Z κ).comp PushRole.proto).State)
    {o s'} (h : (o, s') ∈ (((DuplexSys Msg dom S Z κ).comp PushRole.proto).handle
      ⟨PushProtoIn.netQuery, Sum.inr bq⟩ s).eval.support) :
    o = PushOutcome.emit PushProtoOut.netReply (Sum.inr (DuplexState.backdoor bq s).1) ∧
    s' = (DuplexState.backdoor bq s).2 := by
  have hH : (((DuplexSys Msg dom S Z κ).comp PushRole.proto).handle
      ⟨PushProtoIn.netQuery, Sum.inr bq⟩ s).eval =
    PMF.pure (PushOutcome.emit PushProtoOut.netReply (Sum.inr (DuplexState.backdoor bq s).1),
      (DuplexState.backdoor bq s).2) := by
    simp only [DuplexSys, ucTypedPushSystem, execSystem, ucProtoComp,
      UC.corruptRouter_handle_inr_inr, fauthDuplex, IdealFunctionality.toProtocol, StateT.run,
      ProbOracleComp.sample_pure]
    rfl
  rw [hH] at h
  exact Prod.mk.inj (Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ h))

private theorem safeSysInv_step_proto {Msg : Type} (dom : ℕ → List Bool → Bool) (S : DuplexAdv Msg)
    (Z : DuplexEnv Msg) (κ : ℕ) (dir : Fin 2) (w? : Option (List Bool)) (w : List Bool)
    {ts : SchedulerState _ _} {st : SystemState (DuplexSys Msg dom S Z κ)}
    (hinv : SafeSysInv dom S Z κ dir w? w ts st)
    (ho : ts.output = none) {inp} (ht : ts.token = .node .proto inp)
    (hhal : PushRole.proto ∉ ts.halted)
    {y : SchedulerState _ _ × SystemState (DuplexSys Msg dom S Z κ)}
    (hy : y ∈ (step (DuplexSys Msg dom S Z κ) ts st).eval.support) :
    SafeSysInv dom S Z κ dir w? w y.1 y.2 := by
  rw [step_node_of_not_mem_halted (DuplexSys Msg dom S Z κ) ho ht hhal st, ProbComp.eval_bind,
    PMF.mem_support_bind_iff] at hy
  obtain ⟨⟨o, s'⟩, hos, hy⟩ := hy
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
  subst hy
  rcases inp with ⟨p, q⟩
  cases p with
  | partyQuery =>
    rcases q with ⟨j, x⟩
    rcases proto_mem_partyQuery dom S Z κ j x (st.node PushRole.proto) hos with ⟨rfl, rfl⟩
    obtain ⟨hnoSend, cont, hcont⟩ := hinv.party_tok_safe ho j x ht
    have hslot' : ((DuplexState.input dom j x (st.node .proto)).2.get dir).msg = w? := by
      let sD : DuplexState := st.node PushRole.proto
      have hsD : (sD.get dir).msg = w? := hinv.slot_eq
      cases x with
      | recv => exact hsD
      | send v =>
        change ((sD.set j (AuthSlot.submit (dom sD.secParam) v (sD.get j))).get dir).msg = w?
        rw [DuplexState.get_set_of_ne _ (Ne.symm (hnoSend v rfl))]
        exact hsD
    refine ⟨by simp [ho, typed_push_simps],
      by change (((st.updateNode PushRole.proto _).node PushRole.proto).get dir).msg = w?
         rw [SystemState.updateNode_node_self]
         exact hslot',
      fun _ _ h => by simp [DuplexSys, ucTypedPushSystem, execSystem, typed_push_simps,
        pushWiring, ActiveToken.ofDest] at h, hinv.env_safe,
      fun _ _ _ h => by simp [DuplexSys, ucTypedPushSystem, execSystem, typed_push_simps,
        pushWiring, ActiveToken.ofDest] at h, fun _ r hr ⟨_, hcont'⟩ => ?_⟩
    simp only [DuplexSys, ucTypedPushSystem, execSystem, SchedulerState.stepNode, typed_push_simps,
      pushWiring, ActiveToken.ofDest, ActiveToken.env.injEq, EnvDelivery.deliver.injEq,
      Sigma.mk.injEq] at hr
    rcases hr with ⟨_, rfl⟩
    rw [show (st.updateNode PushRole.proto _).env = st.env from rfl, hcont] at hcont'
    cases hcont'
    simp only [DuplexState.input, sub_sub_cancel (1 : Fin 2) dir, AuthSlot.read, hinv.slot_eq]
    split_ifs <;> [exact .inr rfl; exact .inl rfl]
  | netQuery =>
    rcases q with ⟨j, x⟩ | bq
    · rcases proto_mem_netInl dom S Z κ j x (st.node PushRole.proto) hos with ⟨rfl, rfl⟩
      exact stepNode_proto_net_inv hinv ho _ _ hinv.slot_eq
    · rcases proto_mem_netInr dom S Z κ bq (st.node PushRole.proto) hos with ⟨rfl, rfl⟩
      exact stepNode_proto_net_inv hinv ho _ _
        (duplex_backdoor_preserves dir w? bq (st.node .proto) hinv.slot_eq)

private theorem safeSysInv_step {Msg : Type} (dom : ℕ → List Bool → Bool) (S : DuplexAdv Msg)
    (Z : DuplexEnv Msg) (κ : ℕ) (dir : Fin 2) (w? : Option (List Bool)) (w : List Bool)
    {ts : SchedulerState _ _} {st : SystemState (DuplexSys Msg dom S Z κ)}
    (hinv : SafeSysInv dom S Z κ dir w? w ts st)
    {y : SchedulerState _ _ × SystemState (DuplexSys Msg dom S Z κ)}
    (hy : y ∈ (step (DuplexSys Msg dom S Z κ) ts st).eval.support) :
    SafeSysInv dom S Z κ dir w? w y.1 y.2 := by
  cases ho : ts.output with
  | some _ =>
    rw [step_of_output_isSome (DuplexSys Msg dom S Z κ) (by simp [ho]) st, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hy
    subst hy
    exact hinv
  | none =>
    cases ht : ts.token with
    | env _ => exact safeSysInv_step_env dom S Z κ dir w? w hinv ho ht hy
    | node i _ =>
      by_cases hhal : i ∈ ts.halted
      · rw [step_node_of_mem_halted (DuplexSys Msg dom S Z κ) ho ht hhal st, ProbComp.eval_pure,
          PMF.mem_support_pure_iff] at hy
        subst hy
        exact safeSysInv_mk_quiet (by simp [ho, typed_push_simps]) hinv.slot_eq hinv.env_safe
          (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
      · cases i with
        | proto => exact safeSysInv_step_proto dom S Z κ dir w? w hinv ho ht hhal hy
        | adv =>
          rw [step_node_of_not_mem_halted (DuplexSys Msg dom S Z κ) ho ht hhal st,
            ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy
          obtain ⟨⟨o, _⟩, _, hy⟩ := hy
          rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
          subst hy
          refine safeSysInv_mk_quiet (by cases o <;> simp [ho, typed_push_simps])
            (by simpa only [SystemState.updateNode_node_ne _ (by decide : PushRole.proto ≠ .adv)]
              using hinv.slot_eq) hinv.env_safe ?_ ?_ ?_ <;>
          · intro _ _
            cases o with
            | yield | halt => simp [typed_push_simps]
            | emit p _ => cases p <;> simp [DuplexSys, ucTypedPushSystem, execSystem,
                typed_push_simps, pushWiring, ActiveToken.ofDest]

private theorem safeSysInv_iter_ne_true {Msg : Type} (dom : ℕ → List Bool → Bool)
    (S : DuplexAdv Msg) (Z : DuplexEnv Msg) (κ : ℕ) (dir : Fin 2)
    (w? : Option (List Bool)) (w : List Bool) (f : ℕ)
    {ts : SchedulerState _ _} {st : SystemState (DuplexSys Msg dom S Z κ)}
    (hinv : SafeSysInv dom S Z κ dir w? w ts st)
    {y : SchedulerState _ _ × SystemState (DuplexSys Msg dom S Z κ)}
    (hy : y ∈ (runFrom (DuplexSys Msg dom S Z κ) f ts st).eval.support) :
    y.1.output ≠ some true := by
  induction f generalizing ts st with
  | zero =>
    rw [runFrom_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    exact hinv.out_ne_true
  | succ f ih =>
    rw [runFrom_succ, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    exact ih (safeSysInv_step dom S Z κ dir w? w hinv hx) hy

private theorem eval_exec_fauthDuplex_eq_pure_false_of_init {Msg : Type}
    (dom : ℕ → List Bool → Bool) (S : DuplexAdv Msg) (Z : DuplexEnv Msg) (κ : ℕ)
    (z : List Bool) (fuel : ℕ)
    (hinit : ∀ (sA : (S κ ∅).State) (sP : DuplexState), sP = { secParam := κ } →
      ∀ y ∈ (runFrom (DuplexSys Msg dom S Z κ) fuel (SchedulerState.initial z)
        (SystemState.mk none (fun i => PushRole.casesOn i (UCAdvState.idle sA) sP))).eval.support,
        y.1.output ≠ some true) :
    (TypedPush.exec (DuplexSys Msg dom S Z κ) z fuel).eval = PMF.pure false := by
  rw [TypedPush.eval_exec]
  refine Probability.PMF.map_eq_pure_iff.mpr fun r hr => ?_
  rw [eval_run, PMF.mem_support_bind_iff] at hr
  obtain ⟨st₀, hst₀, hr⟩ := hr
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨⟨ts, st⟩, hts, rfl⟩ := hr
  rw [eval_init_ucTypedPushSystem, PMF.mem_support_bind_iff] at hst₀
  obtain ⟨sA, _, hst₀⟩ := hst₀
  rw [PMF.mem_support_map_iff] at hst₀
  obtain ⟨sP, hsP, rfl⟩ := hst₀
  have hsP_eq : sP = { secParam := κ } := by
    simp only [fauthDuplex, IdealFunctionality.toProtocol, ProbComp.eval_pure] at hsP
    exact Set.mem_singleton_iff.mp (PMF.support_pure _ ▸ hsP)
  have hnot := hinit sA sP hsP_eq (ts, st) hts
  cases ho : ts.output with
  | none => rfl
  | some b => cases b <;> [rfl; exact absurd ho hnot]

/-! ### Forgery `UC.TypedPush` bounds and impossibility -/

/-- Exact pull-to-push equality for the real execution of `mitmForgeEnv` using `IsExtQueryBounded`
and `ucPullBridgeFuel`. -/
public theorem ucTypedPushGame_real_mitmForge_eq {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (fuel : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hfuel : ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuel κ z) :
    ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuel
        ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ =
      deliverGame P dir (inp κ) (w κ) κ := by
  rw [ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuel
    (isExtQueryBounded_mitmForgeEnv P dir inp w κ z)
    (Machine.isExtQueryBounded_id _) hfuel]
  exact eval_exec_real_mitmForgeEnv P dir inp w κ z

/-- Unconditional ideal-world `PMF.pure false` law for `mitmForgeEnv` in `UC.TypedPush`, holding
for every domain `dom`, simulator `S`, scheduler fuel `fuelI`, `kappa`, and `z`. -/
public theorem ucTypedPushGame_fauthDuplex_mitmForge_eq_pure_false {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (S : DuplexAdv Msg)
    (fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool) :
    ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
        ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ = PMF.pure false := by
  refine eval_exec_fauthDuplex_eq_pure_false_of_init dom S (mitmForgeEnv P dir inp w)
    κ z (fuelI κ z) fun sA sP hsP y hy => ?_
  have hw0 : (sP.get dir).msg = none := by
    rw [hsP]
    fin_cases dir <;> rfl
  exact safeSysInv_iter_ne_true dom S _ κ dir none (w κ) (fuelI κ z)
    ⟨by simp [SchedulerState.initial], hw0, fun _ z' hz => by
        cases hz
        exact safeDuplexProg_mitmBody P dir κ (inp κ) none (w κ) (by simp),
      fun _ _ h => by simp at h,
      fun _ _ _ h => by simp [SchedulerState.initial, typed_push_simps] at h,
      fun _ _ h => by simp [SchedulerState.initial, typed_push_simps] at h⟩ hy

/-- Quantitative `UC.TypedPush` advantage bound from `mitmForgeEnv` (no simulator query bound or
ideal-side fuel hypothesis). -/
public theorem deliverProb_le_typedPush_advantage_mitmForge {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (S : DuplexAdv Msg)
    (fuelR fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuelR κ z) :
    deliverProb P dir (inp κ) (w κ) κ ≤
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ)
        (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
          ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ) := by
  have h := Game.succProbability_le_add_of_advantage_le
    (g₀ := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
      ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ)
    (g₁ := ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
      ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ) le_rfl
  rw [show Game.succProbability (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
        ⟨∅, mitmForgeEnv P dir inp w, z⟩ κ) = 0 by
      rw [ucTypedPushGame_fauthDuplex_mitmForge_eq_pure_false dom P dir inp w S fuelI κ z,
        Game.succProbability_pure_false], zero_add] at h
  rw [deliverProb, ← ucTypedPushGame_real_mitmForge_eq P dir inp w fuelR κ z hfuelR]
  exact h

/-- Concrete `Game.IndistinguishableWithin` bound for `ucTypedPushGame` from `mitmForgeEnv`. -/
public theorem deliverProb_le_of_typedPush_indistinguishableWithin_mitmForge {Msg : Type}
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (S : DuplexAdv Msg)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (z : List Bool)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuelR κ z)
    (hW : Within κ r ⟨∅, mitmForgeEnv P dir inp w, z⟩)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI) Within ε) :
    deliverProb P dir (inp κ) (w κ) κ ≤ ε κ r :=
  (deliverProb_le_typedPush_advantage_mitmForge dom P dir inp w S fuelR fuelI κ z hfuelR).trans
    (hInd κ r _ hW)

/-- Concrete `UC.TypedPush` forgery impossibility against `fauthDuplex dom`. -/
public theorem not_typedPush_indistinguishableWithin_fauthDuplex_forge {Msg : Type}
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool) (S : DuplexAdv Msg)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (z : List Bool)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuelR κ z)
    (hW : Within κ r ⟨∅, mitmForgeEnv P dir inp w, z⟩)
    (hgap : ε κ r < deliverProb P dir (inp κ) (w κ) κ) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI) Within ε :=
  fun hInd => not_lt_of_ge
    (deliverProb_le_of_typedPush_indistinguishableWithin_mitmForge
      dom P dir inp w S fuelR fuelI z hfuelR hW hInd)
    hgap

/-- Asymptotic `UC.TypedPush` forgery impossibility using the per-`(C, Z)` quantifier order
(`forall C Z, Z.PolyBounded pZ -> exists eps, Negligible eps /\ ...`), requiring no simulator
query bound or ideal-side fuel hypothesis. -/
public theorem not_typedPush_realizes_fauthDuplex_forge {Msg : Type}
    (dom : ℕ → List Bool → Bool) {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ}
    (hP : ∀ κ, P.IsBounded κ (pP.eval κ)) (dir : Fin 2)
    (inp : ℕ → Fin 2 → AuthInput) (w : ℕ → List Bool)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfuelR : ∀ κ z, ucPullBridgeFuel (P.sched.length + 1) 1 ≤ fuelR κ z)
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ deliverProb P dir (inp κ) (w κ) κ) :
    ¬ ∃ (S : DuplexAdv Msg), ∀ (pZ : Polynomial ℕ) (C : Finset (Fin 2)) (Z : DuplexEnv Msg),
      Z.PolyBounded pZ → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ z,
        Game.advantage
          (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
          (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ε κ := by
  rintro ⟨S, hsim⟩
  obtain ⟨ε, hε_neg, hε⟩ := hsim (pP + Polynomial.C P.sched.length * (pP + 1) + 1)
    ∅ (mitmForgeEnv P dir inp w) (mitmForgeEnv_polyBounded hP inp w)
  obtain ⟨κ, hκ_complete, hκ_lt⟩ := (hcomplete.and
    (by simpa only [pow_zero, one_mul] using (hε_neg 0).eventually_lt_const hc)).exists
  exact not_lt_of_ge
    (hκ_complete.trans
      ((deliverProb_le_typedPush_advantage_mitmForge dom P dir inp w S fuelR fuelI κ []
          (hfuelR κ [])).trans
        (hε κ [])))
    hκ_lt

/-! ### Substitution `UC.TypedPush` bounds and impossibility -/

/-- Exact pull-to-push equality for the real execution of `mitmTamperEnv` using
`IsExtQueryBounded` and `ucPullBridgeFuel`. -/
public theorem ucTypedPushGame_real_mitmTamper_eq {Msg : Type} (P : PlainDuplexProtocol Msg)
    (dir : Fin 2) (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (fuel : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hfuel : ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuel κ z) :
    ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuel
        ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ =
      deliverGame P dir (inp κ) (w₁ κ) κ := by
  rw [ucTypedPushGame_eq_ucGame P.toProtocol (dummyAdversary 2 _ _) fuel
    (isExtQueryBounded_mitmTamperEnv P dir w₀ inp w₁ κ z)
    (Machine.isExtQueryBounded_id _) hfuel]
  exact eval_exec_real_mitmTamperEnv P dir w₀ inp w₁ κ z

private theorem tamper_init_ne_true {Msg : Type} (dom : ℕ → List Bool → Bool)
    (P : PlainDuplexProtocol Msg) (dir : Fin 2) (w₀ : ℕ → List Bool)
    (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool) (S : DuplexAdv Msg)
    (κ : ℕ) (z : List Bool) (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ)
    (fuel : ℕ) (sA : (S κ ∅).State) {sP : DuplexState} (hsP : sP = { secParam := κ })
    {y : SchedulerState _ _ ×
      SystemState (DuplexSys Msg dom S (mitmTamperEnv P dir w₀ inp w₁) κ)}
    (hy : y ∈ (runFrom (DuplexSys Msg dom S (mitmTamperEnv P dir w₀ inp w₁) κ) fuel
      (SchedulerState.initial z)
      (SystemState.mk none (fun i => PushRole.casesOn i (UCAdvState.idle sA) sP))).eval.support) :
    y.1.output ≠ some true := by
  have hadv : UC.advance (mitmTamperEnv P dir w₀ inp w₁ κ z) =
      pure (.wait (.inl (dir, .send (w₀ κ))) (fun _ => mitmBody P dir κ (inp κ) (w₁ κ))) :=
    UC.advance_query _ _
  match fuel with
  | 0 =>
    rw [runFrom_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    simp [SchedulerState.initial]
  | 1 =>
    rw [runFrom_succ_env _ 0 (d := .start z) rfl rfl, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hy
    obtain ⟨⟨_, _⟩, h1, hy⟩ := hy
    rw [runFrom_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hy
    subst hy
    simp only [DuplexSys, ucTypedPushSystem, execSystem, ucEnvComp, hadv,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.support_pure] at h1
    cases h1
    simp [SchedulerState.initial, typed_push_simps]
  | f + 2 =>
    rw [runFrom_succ_env _ (f + 1) (d := .start z) rfl rfl, ProbComp.eval_bind,
      PMF.mem_support_bind_iff] at hy
    obtain ⟨⟨_, _⟩, h1, hy⟩ := hy
    simp only [DuplexSys, ucTypedPushSystem, execSystem, ucEnvComp, hadv,
      ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, PMF.support_pure] at h1
    cases h1
    rw [runFrom_succ_node _ f
      (i := PushRole.proto) (input := ⟨PushProtoIn.partyQuery, (dir, AuthInput.send (w₀ κ))⟩)
      rfl rfl (by simp [SchedulerState.initial]),
      ProbComp.eval_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨⟨_, _⟩, h2, hy⟩ := hy
    have hem : sP.get dir = {} := by
      rw [hsP]
      fin_cases dir <;> rfl
    rcases proto_mem_partyQuery dom S (mitmTamperEnv P dir w₀ inp w₁) κ dir
      (AuthInput.send (w₀ κ)) sP h2 with ⟨rfl, rfl⟩
    have hslot1 : ((DuplexState.input dom dir (.send (w₀ κ)) sP).2.get dir).msg = some (w₀ κ) := by
      have hem0 : ({ secParam := κ } : DuplexState).get dir = {} := by fin_cases dir <;> rfl
      simp [DuplexState.input, AuthSlot.submit, hsP, hem0, hdom]
    exact safeSysInv_iter_ne_true dom S _ κ dir (some (w₀ κ)) (w₁ κ) f
      ⟨by simp [SchedulerState.stepNode, SchedulerState.stepEnv, SchedulerState.initial,
            typed_push_simps],
        by exact (by dsimp only [SystemState.updateNode]; exact hslot1),
        fun _ _ h => by simp [DuplexSys, ucTypedPushSystem, execSystem, SchedulerState.stepNode,
          SchedulerState.stepEnv, typed_push_simps, pushWiring, ActiveToken.ofDest] at h,
        fun q cont hq => by
          dsimp only [SystemState.updateNode] at hq
          cases hq
          exact fun _ => safeDuplexProg_mitmBody P dir κ (inp κ) (some (w₀ κ)) (w₁ κ)
            (fun h => hne (Option.some.inj h).symm),
        fun _ _ _ h => by simp [DuplexSys, ucTypedPushSystem, execSystem, SchedulerState.stepNode,
          SchedulerState.stepEnv, typed_push_simps, pushWiring, ActiveToken.ofDest] at h,
        fun _ _ _ h => by
          rcases h with ⟨_, hc⟩
          dsimp only [SystemState.updateNode] at hc
          exact absurd (Prod.mk.inj (Sum.inl.inj (Sigma.mk.inj (Option.some.inj hc)).1)).1.symm
            (by fin_cases dir <;> decide)⟩ hy

/-- Unconditional ideal-world `PMF.pure false` law for `mitmTamperEnv` in `UC.TypedPush`, holding
for every simulator `S` and every scheduler fuel `fuelI` whenever `dom kappa (w0 kappa) = true`
and `w1 kappa != w0 kappa`. -/
public theorem ucTypedPushGame_fauthDuplex_mitmTamper_eq_pure_false {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : DuplexAdv Msg) (fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ) :
    ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
        ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ = PMF.pure false :=
  eval_exec_fauthDuplex_eq_pure_false_of_init dom S (mitmTamperEnv P dir w₀ inp w₁)
    κ z (fuelI κ z) fun sA _ hsP _ hy =>
      tamper_init_ne_true dom P dir w₀ inp w₁ S κ z hdom hne (fuelI κ z) sA hsP hy

/-- Quantitative `UC.TypedPush` advantage bound from `mitmTamperEnv`. -/
public theorem deliverProb_le_typedPush_advantage_mitmTamper {Msg : Type}
    (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : DuplexAdv Msg) (fuelR fuelI : ℕ → List Bool → ℕ) (κ : ℕ) (z : List Bool)
    (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuelR κ z) :
    deliverProb P dir (inp κ) (w₁ κ) κ ≤
      Game.advantage
        (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
          ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ)
        (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
          ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ) := by
  have h := Game.succProbability_le_add_of_advantage_le
    (g₀ := ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR
      ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ)
    (g₁ := ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
      ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ) le_rfl
  rw [show Game.succProbability (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI
        ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩ κ) = 0 by
      rw [ucTypedPushGame_fauthDuplex_mitmTamper_eq_pure_false
          dom P dir w₀ inp w₁ S fuelI κ z hdom hne,
        Game.succProbability_pure_false], zero_add] at h
  rw [deliverProb, ← ucTypedPushGame_real_mitmTamper_eq P dir w₀ inp w₁ fuelR κ z hfuelR]
  exact h

/-- Concrete `Game.IndistinguishableWithin` bound for `ucTypedPushGame` from `mitmTamperEnv`. -/
public theorem deliverProb_le_of_typedPush_indistinguishableWithin_mitmTamper {Msg : Type}
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : DuplexAdv Msg) (fuelR fuelI : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (z : List Bool)
    (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuelR κ z)
    (hW : Within κ r ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩)
    (hInd : Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI) Within ε) :
    deliverProb P dir (inp κ) (w₁ κ) κ ≤ ε κ r :=
  (deliverProb_le_typedPush_advantage_mitmTamper
      dom P dir w₀ inp w₁ S fuelR fuelI κ z hdom hne hfuelR).trans
    (hInd κ r _ hW)

/-- Concrete `UC.TypedPush` substitution impossibility against `fauthDuplex dom`. -/
public theorem not_typedPush_indistinguishableWithin_fauthDuplex_tamper {Msg : Type}
    {Resource : Type*} (dom : ℕ → List Bool → Bool) (P : PlainDuplexProtocol Msg) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (S : DuplexAdv Msg) (fuelR fuelI : ℕ → List Bool → ℕ)
    {Within : ℕ → Resource → UCTest 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput (DuplexNetQ Msg))
      (RoutedNetR (List Bool) (DuplexNetR Msg)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {κ : ℕ} {r : Resource} (z : List Bool)
    (hdom : dom κ (w₀ κ) = true) (hne : w₁ κ ≠ w₀ κ)
    (hfuelR : ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuelR κ z)
    (hW : Within κ r ⟨∅, mitmTamperEnv P dir w₀ inp w₁, z⟩)
    (hgap : ε κ r < deliverProb P dir (inp κ) (w₁ κ) κ) :
    ¬ Game.IndistinguishableWithin
      (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR)
      (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI) Within ε :=
  fun hInd => not_lt_of_ge
    (deliverProb_le_of_typedPush_indistinguishableWithin_mitmTamper
      dom P dir w₀ inp w₁ S fuelR fuelI z hdom hne hfuelR hW hInd)
    hgap

/-- Asymptotic `UC.TypedPush` substitution impossibility using the per-`(C, Z)` quantifier order
(`forall C Z, Z.PolyBounded pZ -> exists eps, Negligible eps /\ ...`), requiring no simulator
query bound or ideal-side fuel hypothesis. -/
public theorem not_typedPush_realizes_fauthDuplex_tamper {Msg : Type}
    (dom : ℕ → List Bool → Bool) {P : PlainDuplexProtocol Msg} {pP : Polynomial ℕ}
    (hP : ∀ κ, P.IsBounded κ (pP.eval κ)) (dir : Fin 2)
    (w₀ : ℕ → List Bool) (inp : ℕ → Fin 2 → AuthInput) (w₁ : ℕ → List Bool)
    (fuelR fuelI : ℕ → List Bool → ℕ)
    (hfuelR : ∀ κ z, ucPullBridgeFuel (P.sched.length + 2) 1 ≤ fuelR κ z)
    {c : ℝ≥0} (hc : 0 < c)
    (hdom : ∀ᶠ κ in Filter.atTop, dom κ (w₀ κ) = true)
    (hne : ∀ᶠ κ in Filter.atTop, w₁ κ ≠ w₀ κ)
    (hcomplete : ∀ᶠ κ in Filter.atTop, c ≤ deliverProb P dir (inp κ) (w₁ κ) κ) :
    ¬ ∃ (S : DuplexAdv Msg), ∀ (pZ : Polynomial ℕ) (C : Finset (Fin 2)) (Z : DuplexEnv Msg),
      Z.PolyBounded pZ → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ z,
        Game.advantage
          (ucTypedPushGame P.toProtocol (dummyAdversary 2 _ _) fuelR ⟨C, Z, z⟩ κ)
          (ucTypedPushGame (fauthDuplex dom).toProtocol S fuelI ⟨C, Z, z⟩ κ) ≤ ε κ := by
  rintro ⟨S, hsim⟩
  obtain ⟨ε, hε_neg, hε⟩ := hsim (pP + Polynomial.C P.sched.length * (pP + 1) + 2)
    ∅ (mitmTamperEnv P dir w₀ inp w₁) (mitmTamperEnv_polyBounded hP w₀ inp w₁)
  obtain ⟨κ, ⟨⟨hκ_dom, hκ_ne⟩, hκ_complete⟩, hκ_lt⟩ :=
    (((hdom.and hne).and hcomplete).and
      (by simpa only [pow_zero, one_mul] using (hε_neg 0).eventually_lt_const hc)).exists
  exact not_lt_of_ge
    (hκ_complete.trans
      ((deliverProb_le_typedPush_advantage_mitmTamper dom P dir w₀ inp w₁ S fuelR fuelI κ []
          hκ_dom hκ_ne (hfuelR κ [])).trans
        (hε κ [])))
    hκ_lt

/-! ### Non-vacuous concrete `UC.TypedPush` witnesses -/

private def tpTrivialParty : PlainDuplexParty (List Bool) :=
  ⟨Unit, fun _ => pure (),
    fun _ x _ => match x with | .send w => pure (none, some w, ()) | .recv => pure (none, none, ()),
    fun _ m _ => pure (some m, none, ())⟩
private def tpTrivialProtocol (dir : Fin 2) : PlainDuplexProtocol (List Bool) :=
  ⟨tpTrivialParty, tpTrivialParty, [.input dir, .relay dir]⟩
private theorem tpTrivialProtocol_isBounded (dir : Fin 2) (κ : ℕ) :
    (tpTrivialProtocol dir).IsBounded κ 0 := by
  have hp : tpTrivialParty.IsBounded κ 0 := ⟨OracleComp.IsCostBounded.pure _ 0,
    fun x _ => by cases x <;> exact OracleComp.IsCostBounded.pure _ 0,
    fun _ _ => OracleComp.IsCostBounded.pure _ 0⟩
  exact ⟨hp, hp⟩
private theorem deliverProb_tpTrivialProtocol (dir : Fin 2) (w : List Bool) (κ : ℕ) :
    deliverProb (tpTrivialProtocol dir) dir (duplexInputs dir w) w κ = 1 := by
  rw [deliverProb, Game.succProbability_eq_one_iff]
  have h : honestDuplexRun (tpTrivialProtocol dir) dir (duplexInputs dir w) κ = pure (some w) := by
    fin_cases dir <;> rfl
  simp [deliverGame, h, ProbComp.eval_pure]
private example :
    ¬ ∃ (S : DuplexAdv (List Bool)),
      ∀ (pZ : Polynomial ℕ) (C : Finset (Fin 2)) (Z : DuplexEnv (List Bool)),
        Z.PolyBounded pZ → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ z,
          Game.advantage
            (ucTypedPushGame (tpTrivialProtocol 0).toProtocol (dummyAdversary 2 _ _)
              (fun _ _ => ucPullBridgeFuel ((tpTrivialProtocol 0).sched.length + 1) 1)
              ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fauthDuplex (fun _ _ => true)).toProtocol S
              (fun _ _ => 0) ⟨C, Z, z⟩ κ) ≤ ε κ :=
  not_typedPush_realizes_fauthDuplex_forge (fun _ _ => true) (pP := 0)
    (fun κ => by simpa using tpTrivialProtocol_isBounded 0 κ) 0
    (fun _ => duplexInputs 0 [true]) (fun _ => [true])
    (fun _ _ => ucPullBridgeFuel ((tpTrivialProtocol 0).sched.length + 1) 1)
    (fun _ _ => 0) (fun _ _ => le_rfl) zero_lt_one
    (Filter.Eventually.of_forall fun κ => by rw [deliverProb_tpTrivialProtocol])
private example :
    ¬ ∃ (S : DuplexAdv (List Bool)),
      ∀ (pZ : Polynomial ℕ) (C : Finset (Fin 2)) (Z : DuplexEnv (List Bool)),
        Z.PolyBounded pZ → ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ z,
          Game.advantage
            (ucTypedPushGame (tpTrivialProtocol 1).toProtocol (dummyAdversary 2 _ _)
              (fun _ _ => ucPullBridgeFuel ((tpTrivialProtocol 1).sched.length + 2) 1)
              ⟨C, Z, z⟩ κ)
            (ucTypedPushGame (fauthDuplex (fun _ _ => true)).toProtocol S
              (fun _ _ => 0) ⟨C, Z, z⟩ κ) ≤ ε κ :=
  not_typedPush_realizes_fauthDuplex_tamper (fun _ _ => true) (pP := 0)
    (fun κ => by simpa using tpTrivialProtocol_isBounded 1 κ) 1
    (fun _ => [false]) (fun _ => duplexInputs 1 [true]) (fun _ => [true])
    (fun _ _ => ucPullBridgeFuel ((tpTrivialProtocol 1).sched.length + 2) 1)
    (fun _ _ => 0) (fun _ _ => le_rfl) zero_lt_one
    (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => by decide)
    (Filter.Eventually.of_forall fun κ => by rw [deliverProb_tpTrivialProtocol])
end Cslib.Crypto.Protocols.UC.DuplexChannel.TypedPush
