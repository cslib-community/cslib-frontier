/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Defs
import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Handlers
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Activations of the authenticated-channel execution machines

This module computes single-activation equations for two closed execution machines of the
authenticated channel from signatures: the protocol `authChannelProtocol` over `fsig` behind
static-corruption routing (`authRealMachine`), and the authenticated channel `fauth` with the
simulator `authChannelSim` (`authIdealMachine`). Both machines are deterministic, and
`authChannelSim_polyBounded` establishes an oracle-call upper bound of `3` per activation.

These equations and call bounds are library infrastructure only; UC emulation/realization of
`fauth` is not proved in this module and is left to follow-up work tracked under #8377.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authRealMachine`, `Cslib.Crypto.Protocols.UC.authIdealMachine`: the
  two machines.
* `Cslib.Crypto.Protocols.UC.authIdealNet`: one activation of the simulator machine on a network
  query.

## Main results

* `Cslib.Crypto.Protocols.UC.authRealMachine_handle_inl_of_mem`,
  `Cslib.Crypto.Protocols.UC.authRealMachine_handle_sender`,
  `Cslib.Crypto.Protocols.UC.authRealMachine_handle_receiver`,
  `Cslib.Crypto.Protocols.UC.authRealMachine_handle_inr_inl`,
  `Cslib.Crypto.Protocols.UC.authRealMachine_handle_net`: the activations of the protocol
  machine.
* `Cslib.Crypto.Protocols.UC.authIdealMachine_handle_inl_of_notMem`,
  `Cslib.Crypto.Protocols.UC.authIdealMachine_handle_inl_of_mem`,
  `Cslib.Crypto.Protocols.UC.authIdealMachine_handle_inr_inl`,
  `Cslib.Crypto.Protocols.UC.authIdealMachine_handle_net`: the activations of the simulator
  machine.
* `Cslib.Crypto.Protocols.UC.authChannelSim_polyBounded`: the simulator makes at most three calls
  in each activation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### The protocol machine -/

/-- The closed machine of the real execution with the dummy adversary: the protocol over the
signature functionality behind static-corruption routing. Its state is the protocol state and the
state of `fsig`. -/
abbrev authRealMachine (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty
      (protocolSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) :=
  corruptRouter C (compose (authChannelProtocol D) fsig.toProtocol κ C)

section Real

variable (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))

/-- Library infrastructure (no cited result): the program of a script of an honest party, run
against `fsig` behind the routing, computes `SigScript.run`. -/
private theorem runFrom_sigScript {σ : Type} {i : Fin 2} (hi : i ∉ C) (t : SigScript σ)
    (e : SigState) :
    (corruptRouter C (fsig.toProtocol κ C)).runFrom (liftParty (t.program i)) e =
      pure (t.run i e) := by
  induction t generalizing e with
  | done s => rfl
  | call x next ih =>
    rw [SigScript.program]
    erw [liftParty_bind, liftParty_query, Machine.runFrom_bind, Machine.runFrom_query,
      fsig_router_party, pure_bind]
    simp only [sigRoutedCall, hi, ↓reduceIte]
    exact ih _ _

/-- Library infrastructure (no cited result): the program of the honest sender. -/
private theorem authChannelProtocol_handle_sender (h0 : (0 : Fin 2) ∉ C) (x : AuthInput)
    (p : AuthChanState) :
    ((authChannelProtocol D κ C).handle (.inl (0, x))).run p =
      (fun s' => ((none : Option (List Bool)), s')) <$>
        ((p.clean D κ).onSend D κ x).program 0 := by
  change (if (0 : Fin 2) ∈ C then _ else _) = _
  simp only [h0, ↓reduceIte]
  rfl

/-- Library infrastructure (no cited result): the program of the honest receiver. -/
private theorem authChannelProtocol_handle_receiver (h1 : (1 : Fin 2) ∉ C) (x : AuthInput)
    (p : AuthChanState) :
    ((authChannelProtocol D κ C).handle (.inl (1, x))).run p =
      pure ((p.clean D κ).output x, p.clean D κ) := by
  change (if (1 : Fin 2) ∈ C then _ else _) = _
  simp only [h1, ↓reduceIte]
  rfl

/-- Library infrastructure (no cited result): the program of a corrupted party is not run. -/
private theorem authChannelProtocol_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : AuthInput)
    (p : AuthChanState) :
    ((authChannelProtocol D κ C).handle (.inl (i, x))).run p =
      pure ((none : Option (List Bool)), p) := by
  change (if i ∈ C then _ else _) = _
  simp only [hi, ↓reduceIte]
  rfl

/-- An input for a corrupted party does not reach the protocol. -/
theorem authRealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : AuthInput)
    (s : AuthChanState × SigState) :
    ((authRealMachine D κ C).handle (.inl (i, x))).run s =
      pure ((none : Option (List Bool)), s) := by
  rw [corruptRouter_handle_inl_of_mem C _ hi]
  rfl

/-- An activation of an honest party in the protocol machine runs the program of the party
against `fsig` behind static-corruption routing. -/
private theorem authRealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C) (x : AuthInput)
    (p : AuthChanState) (e : SigState) :
    ((authRealMachine D κ C).handle (.inl (i, x))).run (p, e) =
      Equiv.prodAssoc _ _ _ <$>
        (corruptRouter C (fsig.toProtocol κ C)).runFrom
          (liftParty (((authChannelProtocol D κ C).handle (.inl (i, x))).run p)) e := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  rfl

/-- An activation of the honest sender in the protocol machine is `authChanSend`. -/
theorem authRealMachine_handle_sender (h0 : (0 : Fin 2) ∉ C) (x : AuthInput) (p : AuthChanState)
    (e : SigState) :
    ((authRealMachine D κ C).handle (.inl (0, x))).run (p, e) =
      pure ((none : Option (List Bool)), authChanSend D κ x (p, e)) := by
  rw [authRealMachine_handle_inl_of_notMem D κ C h0, authChannelProtocol_handle_sender D κ C h0]
  erw [liftParty_map, Machine.runFrom_map, runFrom_sigScript κ C h0]
  rfl

/-- An activation of the honest receiver in the protocol machine returns the accepted message
and makes no call. -/
theorem authRealMachine_handle_receiver (h1 : (1 : Fin 2) ∉ C) (x : AuthInput)
    (p : AuthChanState) (e : SigState) :
    ((authRealMachine D κ C).handle (.inl (1, x))).run (p, e) =
      pure ((p.clean D κ).output x, (p.clean D κ, e)) := by
  rw [authRealMachine_handle_inl_of_notMem D κ C h1, authChannelProtocol_handle_receiver D κ C h1]
  rfl

/-- An input that the adversary routes to a party of the protocol returns `none`: the program of a
corrupted party is not run, and an honest party is not reachable from the network. -/
theorem authRealMachine_handle_inr_inl (i : Fin 2) (x : AuthInput) (p : AuthChanState)
    (e : SigState) :
    ((authRealMachine D κ C).handle (.inr (.inl (i, x)))).run (p, e) =
      pure ((Sum.inl none : AuthChanRealR), (p, e)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    refine (StateT.run_map _ _ _).trans ?_
    change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C (fsig.toProtocol κ C)).runFrom
        (liftParty (((authChannelProtocol D κ C).handle (.inl (i, x))).run p)) e) = _
    rw [authChannelProtocol_handle_inl_of_mem D κ C hi]
    rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    rfl

/-- Library infrastructure (no cited result): a query to the embedded key-registration channel,
run against `fsig` behind the routing, is the routed step of `fauth D.key` from the normal
form. -/
private theorem runFrom_authChannelProtocol_reg (q : RoutedNetQ 2 AuthInput AuthBackdoor)
    (p : AuthChanState) (e : SigState) :
    (corruptRouter C (fsig.toProtocol κ C)).runFrom
        (liftParty (((authChannelProtocol D κ C).handle (.inr (.inl q))).run p)) e =
      pure (((Sum.inl (authRouted D.key C q (p.clean D κ).reg).1 : AuthChanNetR),
        ({ p.clean D κ with reg := (authRouted D.key C q (p.clean D κ).reg).2 } :
          AuthChanState)), e) := by
  change (corruptRouter C (fsig.toProtocol κ C)).runFrom (liftParty
    ((fun y : RoutedNetR (List Bool) (Option (List Bool)) × AuthState =>
        (((Sum.inl y.1 : AuthChanNetR), { p.clean D κ with reg := y.2 }) :
          AuthChanNetR × AuthChanState)) <$>
      ProbOracleComp.sample (((fauth D.key).routedStep C q).run (p.clean D κ).reg))) e = _
  rw [fauth_routedStep_run]
  rfl

/-- Library infrastructure (no cited result): a wire query, run against `fsig` behind the
routing, is `authWireStep` from the normal form. -/
private theorem runFrom_authChannelProtocol_wire (w : AuthWireQ) (p : AuthChanState)
    (e : SigState) :
    (corruptRouter C (fsig.toProtocol κ C)).runFrom
        (liftParty (((authChannelProtocol D κ C).handle (.inr (.inr w))).run p)) e =
      pure (((Sum.inr ((p.clean D κ).wireReply w) : AuthChanNetR),
        (authWireStep D κ C w (p.clean D κ, e)).1), (authWireStep D κ C w (p.clean D κ, e)).2) := by
  change (corruptRouter C (fsig.toProtocol κ C)).runFrom (liftParty
    (if w.party ∈ C then
      pure ((Sum.inr ((p.clean D κ).wireReply w) : AuthChanNetR), p.clean D κ)
    else (fun s' => ((Sum.inr ((p.clean D κ).wireReply w) : AuthChanNetR), s')) <$>
      ((p.clean D κ).onWire D κ w).program w.party)) e = _
  by_cases hw : w.party ∈ C
  · simp only [hw, ↓reduceIte, authWireStep]
    rfl
  · simp only [hw, ↓reduceIte, authWireStep]
    erw [liftParty_map, Machine.runFrom_map, runFrom_sigScript κ C hw]
    rfl

/-- A network activation of the protocol machine is `authChanStep`. -/
theorem authRealMachine_handle_net (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    (p : AuthChanState) (e : SigState) :
    ((authRealMachine D κ C).handle (.inr (.inr a))).run (p, e) =
      pure ((Sum.inr (authChanStep D κ C a (p, e)).1 : AuthChanRealR),
        (authChanStep D κ C a (p, e)).2) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  rcases a with (q | w) | b
  · change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C (fsig.toProtocol κ C)).runFrom
        (liftParty ((Sum.inl <$> (authChannelProtocol D κ C).handle (.inr (.inl q))).run p)) e) = _
    erw [StateT.run_map, liftParty_map, Machine.runFrom_map, runFrom_authChannelProtocol_reg]
    rfl
  · change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C (fsig.toProtocol κ C)).runFrom
        (liftParty ((Sum.inl <$> (authChannelProtocol D κ C).handle (.inr (.inr w))).run p)) e) = _
    erw [StateT.run_map, liftParty_map, Machine.runFrom_map, runFrom_authChannelProtocol_wire]
    rfl
  · change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C (fsig.toProtocol κ C)).runFrom
        ((StateT.lift (Sum.inr <$> queryAdv b)).run p) e) = _
    erw [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
      fsig_router_net]
    rfl

end Real

/-! ### The simulator machine -/

/-- The closed machine of the ideal execution: the simulator `authChannelSim D` in front of
`fauth` behind static-corruption routing. Its state is the simulator's copies and the state of
`fauth`. -/
abbrev authIdealMachine (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (execSpec 2 AuthInput (List Bool) AuthChanRealQ AuthChanRealR) :=
  execMachine (fauth D.msg).toProtocol (authChannelSim D) κ C

/-- A network activation of the simulator on the query `a`, as a function of the state of its
copies and of `fauth`: it brings the copies up to date with the recorded word, applies
`authChanStep`, and brings `fauth` up to date with the copies. -/
@[expose] def authIdealNet (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))
    (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) :
    AuthChanSimState × AuthState →
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) × (AuthChanSimState × AuthState)
  | (s, f) =>
    ((authChanStep D κ C a (authChanObserve D κ C f.slot.msg s)).1,
      ((authChanStep D κ C a (authChanObserve D κ C f.slot.msg s)).2,
        (authChanFlush C (authChanStep D κ C a (authChanObserve D κ C f.slot.msg s)).2).foldl
          (fun f q => (authRouted D.msg C q f).2) f))

section Ideal

variable (D : AuthChanDomains) (κ : ℕ) (C : Finset (Fin 2))

/-- An input of an honest party in the ideal execution is the party step of `fauth`. -/
theorem authIdealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C) (x : AuthInput)
    (s : AuthChanSimState) (f : AuthState) :
    ((authIdealMachine D κ C).handle (.inl (i, x))).run (s, f) =
      pure ((AuthState.input D.msg i x f).1, (s, (AuthState.input D.msg i x f).2)) :=
  (execMachine_handle_inl_of_notMem (fauth D.msg).toProtocol (authChannelSim D) κ C hi x
    (s, f)).trans rfl

/-- An input of a corrupted party in the ideal execution returns `none` and changes nothing. -/
theorem authIdealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : AuthInput)
    (s : AuthChanSimState) (f : AuthState) :
    ((authIdealMachine D κ C).handle (.inl (i, x))).run (s, f) =
      pure ((none : Option (List Bool)), (s, f)) :=
  congrFun (execMachine_handle_inl_of_mem (fauth D.msg).toProtocol (authChannelSim D) κ C hi x)
    (s, f)

/-- The simulator answers an input routed to a party with `none`, without a call. -/
theorem authIdealMachine_handle_inr_inl (q : Fin 2 × AuthInput) (s : AuthChanSimState)
    (f : AuthState) :
    ((authIdealMachine D κ C).handle (.inr (.inl q))).run (s, f) =
      pure ((Sum.inl none : AuthChanRealR), (s, f)) :=
  rfl

/-- Library infrastructure (no cited result): one network call of the simulator against `fauth`
behind the routing, with its reply mapped by `g`. -/
private theorem runFrom_fauth_call {β : Type}
    (g : RoutedNetR (List Bool) (Option (List Bool)) → β)
    (q : RoutedNetQ 2 AuthInput AuthBackdoor) (f : AuthState) :
    (corruptRouter C ((fauth D.msg).toProtocol κ C)).runFrom (liftNet (g <$> queryNet q)) f =
      pure (g (authRouted D.msg C q f).1, (authRouted D.msg C q f).2) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_map, Machine.runFrom_map, Machine.liftRightProgram_query,
    Machine.runFrom_query, IdealFunctionality.routedStep_eq_corruptRouter,
    fauth_routedStep_run]
  rfl

/-- Library infrastructure (no cited result): a list of calls against `fauth` folds the routed
step over the list. -/
private theorem runFrom_fauth_callAll (qs : List (RoutedNetQ 2 AuthInput AuthBackdoor))
    (f : AuthState) :
    (corruptRouter C ((fauth D.msg).toProtocol κ C)).runFrom (liftNet (padCallAll qs)) f =
      pure ((), qs.foldl (fun f q => (authRouted D.msg C q f).2) f) := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    rw [padCallAll, List.foldlM_cons]
    exact (runFrom_liftNet_bind_of_pure _ _ (runFrom_fauth_call D κ C (fun _ => ()) q f)).trans
      (ih _)

/-- Library infrastructure (no cited result): the program of the simulator on a network query. -/
private theorem authChannelSim_handle_net (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    (s : AuthChanSimState) :
    ((authChannelSim D κ C).handle (.inr a)).run s =
      (authLeaked <$> queryNet (.inr .leak)) >>= fun w =>
        padCallAll (authChanFlush C (authChanStep D κ C a (authChanObserve D κ C w s)).2) >>=
          fun _ => pure ((Sum.inr (authChanStep D κ C a (authChanObserve D κ C w s)).1 :
            AuthChanRealR), (authChanStep D κ C a (authChanObserve D κ C w s)).2) :=
  rfl

/-- A network activation of the simulator machine is `authIdealNet`. -/
theorem authIdealMachine_handle_net (a : AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
    (s : AuthChanSimState) (f : AuthState) :
    ((authIdealMachine D κ C).handle (.inr (.inr a))).run (s, f) =
      pure ((Sum.inr (authIdealNet D κ C a (s, f)).1 : AuthChanRealR),
        (authIdealNet D κ C a (s, f)).2) := by
  refine (execMachine_handle_inr (fauth D.msg).toProtocol (authChannelSim D) κ C (.inr a)
    (s, f)).trans ?_
  rw [authChannelSim_handle_net]
  refine (congrArg (_ <$> ·) ((runFrom_liftNet_bind_of_pure _ _
    (runFrom_fauth_call D κ C authLeaked (.inr .leak) f)).trans
      ((runFrom_liftNet_bind_of_pure _ _ (runFrom_fauth_callAll D κ C _ _)).trans rfl))).trans ?_
  rfl

end Ideal

/-! ### The cost of the simulator -/

/-- The simulator's closing calls `authChanFlush` are at most two. -/
private theorem length_authChanFlush_le (C : Finset (Fin 2)) (s : AuthChanSimState) :
    (authChanFlush C s).length ≤ 2 := by
  obtain ⟨p, e⟩ := s
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> cases hl : p.latched <;>
    simp [authChanFlush, h0, h1, hl]

/-- Library infrastructure (no cited result): the simulator `authChannelSim` makes at most three
calls in each activation: one to read the recorded word, and at most two closing calls. -/
theorem authChannelSim_polyBounded (D : AuthChanDomains) : (authChannelSim D).PolyBounded 3 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with x | a
  · exact OracleComp.IsCostBounded.pure _ _
  · have hb : 1 + (2 + 0) ≤ (3 : Polynomial ℕ).eval κ := by
      rw [Polynomial.eval_ofNat]
      exact Nat.le_refl 3
    refine OracleComp.IsCostBounded.mono ?_ hb
    refine Eq.mpr (congrArg (fun m => OracleComp.IsCostBounded (fun _ => 1) m (1 + (2 + 0)))
      (authChannelSim_handle_net D κ C a s)) ?_
    refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query _)).bind fun w => ?_
    have hf : ∀ (_ : Unit) (q : RoutedNetQ 2 AuthInput AuthBackdoor),
        OracleComp.IsCostBounded (fun _ => 1) ((fun _ => ()) <$>
          queryNet (NetR := RoutedNetR (List Bool) (Option (List Bool))) q) 1 := fun _ q =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    have hcall := OracleComp.IsCostBounded.foldlM hf ()
      (authChanFlush C (authChanStep D κ C a (authChanObserve D κ C w s)).2)
    rw [Nat.mul_one] at hcall
    exact (hcall.mono (length_authChanFlush_le C _)).bind
      fun _ => OracleComp.IsCostBounded.pure _ _

end Cslib.Crypto.Protocols.UC
