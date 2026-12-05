/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Activations of the `(fke, fauth)`-hybrid one-time-pad execution machines

The security proof of the one-time-pad secure channel compares two closed machines: the
`(fke, fauth)`-hybrid protocol `padHybridProtocol P` behind static-corruption routing
(`padRealMachine`), and the functionality `fsmt` with the simulator `padSimWith`
(`padIdealMachine`). This module computes one activation of each machine as a function of the
state.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authRouted`, `Cslib.Crypto.Protocols.UC.keRouted`,
  `Cslib.Crypto.Protocols.UC.smtRouted`: static-corruption routing of `fauth`, `fke`, and `fsmt`.
* `Cslib.Crypto.Protocols.UC.padSubPack`, `Cslib.Crypto.Protocols.UC.padRealPack`: packing
  `(PadState, AuthState, KeState)` into the state of `padRealMachine`.
* `Cslib.Crypto.Protocols.UC.padRealSender`, `Cslib.Crypto.Protocols.UC.padRealReceiver`,
  `Cslib.Crypto.Protocols.UC.padRealNet`: one activation of the protocol machine.
* `Cslib.Crypto.Protocols.UC.padIdealNet`, `Cslib.Crypto.Protocols.UC.padDraws`: one activation of
  the simulator machine on a subroutine network query.

## Main results

* `Cslib.Crypto.Protocols.UC.padRealMachine_handle_sender`,
  `Cslib.Crypto.Protocols.UC.padRealMachine_handle_receiver`,
  `Cslib.Crypto.Protocols.UC.padRealMachine_handle_outer`,
  `Cslib.Crypto.Protocols.UC.padRealMachine_handle_net`: activations of the protocol machine.
* `Cslib.Crypto.Protocols.UC.padIdealMachine_handle_net`: activation of the simulator machine on a
  subroutine network query.
* `Cslib.Crypto.Protocols.UC.padProtocol_polyBounded`,
  `Cslib.Crypto.Protocols.UC.padSim_polyBounded`: polynomial call bounds for `padProtocol` and
  `padSim`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Routing of step functions -/

private theorem IdealFunctionality.routedStep_run_pure {n : ℕ} {In Out BackQ BackR : Type}
    (G : IdealFunctionality n In Out BackQ BackR) (C : Finset (Fin n))
    {onIn : Fin n → In → G.State → Option Out × G.State}
    {onBack : BackQ → G.State → BackR × G.State}
    (hIn : ∀ i x s, (G.onInput i x).run s = pure (onIn i x s))
    (hBack : ∀ q s, (G.onBackdoor q).run s = pure (onBack q s))
    (q : RoutedNetQ n In BackQ) (s : G.State) :
    (G.routedStep C q).run s = pure (routedPure C onIn onBack q s) := by
  rcases q with ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · simp only [IdealFunctionality.routedStep, routedPure, routeNet, hi, ↓reduceIte]
      rw [StateT.run_map, hIn, map_pure]
      rfl
    · simp only [IdealFunctionality.routedStep, routedPure, routeNet, hi, ↓reduceIte]
      rfl
  · simp only [IdealFunctionality.routedStep, routedPure, routeNet]
    rw [StateT.run_map, hBack, map_pure]
    rfl

/-- The routed step of `fauth dom` as a function of the state. -/
abbrev authRouted (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) :
    RoutedNetQ 2 AuthInput AuthBackdoor → AuthState →
      RoutedNetR (List Bool) (Option (List Bool)) × AuthState :=
  routedPure C (AuthState.input dom) AuthState.backdoor

/-- The routed step of `fke` with key domain `dom` as a function of the state. -/
abbrev keRouted (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) :
    RoutedNetQ 2 Unit KeBackdoor → KeState → RoutedNetR (List Bool) (Bool × Bool) × KeState :=
  routedPure C (fun i _ => KeState.input i) (KeState.backdoor dom)

/-- The routed step of `fsmt dom` as a function of the state. -/
abbrev smtRouted (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) :
    RoutedNetQ 2 SmtInput SmtBackdoor → SmtState → RoutedNetR (List Bool) SmtStatus × SmtState :=
  routedPure C (SmtState.input dom) SmtState.backdoor

private theorem fauth_routedStep_run (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 AuthInput AuthBackdoor) (s : AuthState) :
    ((fauth dom).routedStep C q).run s = pure (authRouted dom C q s) :=
  (fauth dom).routedStep_run_pure C (onIn := AuthState.input dom) (onBack := AuthState.backdoor)
    (fun _ _ _ => rfl) (fun _ _ => rfl) q s

private theorem fke_routedStep_run (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool)
    (C : Finset (Fin 2)) (q : RoutedNetQ 2 Unit KeBackdoor) (s : KeState) :
    ((fke keyGen dom).routedStep C q).run s = pure (keRouted dom C q s) :=
  (fke keyGen dom).routedStep_run_pure C (onIn := fun i _ => KeState.input i)
    (onBack := KeState.backdoor dom) (fun _ _ _ => rfl) (fun _ _ => rfl) q s

private theorem fsmt_routedStep_run (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 SmtInput SmtBackdoor) (s : SmtState) :
    ((fsmt dom).routedStep C q).run s = pure (smtRouted dom C q s) :=
  (fsmt dom).routedStep_run_pure C (onIn := SmtState.input dom) (onBack := SmtState.backdoor)
    (fun _ _ _ => rfl) (fun _ _ => rfl) q s

/-! ### Packing the real state and one activation as a function -/

/-- The combined state type of the `(fke, fauth)` subroutine router. -/
abbrev PadSubState (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) : Type :=
  (j : Fin 2) → (corruptRouter C (padSubProtocols P j κ C)).State

/-- Pack a `KeState` (session `0`) and an `AuthState` (session `1`) into `PadSubState`. -/
def padSubPack (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (e : KeState) (a : AuthState) :
    PadSubState P κ C
  | 0 => e
  | 1 => a

/-- Pack `(PadState, AuthState, KeState)` into the state of `padRealMachine`. -/
def padRealPack (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    PadState × AuthState × KeState → PadState × PadSubState P κ C
  | (p, a, e) => (p, padSubPack P κ C e a)

private theorem update_padSubPack_zero (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))
    (e e' : KeState) (a : AuthState) :
    Function.update (padSubPack P κ C e a) 0 e' = padSubPack P κ C e' a := by
  funext j
  fin_cases j <;> rfl

private theorem update_padSubPack_one (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))
    (e : KeState) (a a' : AuthState) :
    Function.update (padSubPack P κ C e a) 1 a' = padSubPack P κ C e a' := by
  funext j
  fin_cases j <;> rfl

/-- An activation of the honest sender in the `(fke, fauth)`-hybrid protocol, on the input `x`:
the next states of `padProtocol`, `fauth`, and `fke`. The sender's output is always `none`. -/
def padRealSender (P : PadScheme) (κ : ℕ) (x : SmtInput) :
    PadState × AuthState × KeState → PadState × AuthState × KeState
  | (p, a, e) =>
    let p₁ := (p.clean P κ).record P κ x
    if p₁.pending.isSome && !p₁.sent then
      match (KeState.input 0 e).1, p₁.pending with
      | some k, some m =>
        ({ p₁ with sent := true },
          (AuthState.input P.ctDom 0 (.send (P.mask κ k m)) a).2,
          (KeState.input 0 e).2)
      | _, _ => (p₁, a, (KeState.input 0 e).2)
    else (p₁, a, e)

/-- An activation of the honest receiver in the `(fke, fauth)`-hybrid protocol: its output and
the next states of `padProtocol`, `fauth`, and `fke`. -/
def padRealReceiver (P : PadScheme) (κ : ℕ) :
    PadState × AuthState × KeState → Option (List Bool) × (PadState × AuthState × KeState)
  | (p, a, e) =>
    ((KeState.input 1 e).1.bind fun k =>
        (AuthState.input P.ctDom 1 .recv a).1.map (P.unmask κ k),
      (p.clean P κ, a, (KeState.input 1 e).2))

/-- A subroutine network activation of the `(fke, fauth)`-hybrid protocol for corrupted parties `C`:
session `0` steps `fke`, session `1` steps `fauth`. -/
def padRealNet (P : PadScheme) (C : Finset (Fin 2)) :
    (j : Fin 2) → RoutedNetQ 2 (padSubIn j) (padSubBackQ j) →
      PadState × AuthState × KeState →
        RoutedNetR (padSubOut j) (padSubBackR j) × (PadState × AuthState × KeState)
  | 0, b, (p, a, e) =>
    ((keRouted P.keyDom C b e).1, (p, a, (keRouted P.keyDom C b e).2))
  | 1, q, (p, a, e) =>
    ((authRouted P.ctDom C q a).1, (p, (authRouted P.ctDom C q a).2, e))

/-- The simulator's step on its copy of subroutine `j` as a pure function. -/
def PadSimState.stepSubP (P : PadScheme) (C : Finset (Fin 2)) (s : PadSimState) :
    (j : Fin 2) → RoutedNetQ 2 (padSubIn j) (padSubBackQ j) →
      RoutedNetR (padSubOut j) (padSubBackR j) × PadSimState
  | 0, b => ((keRouted P.keyDom C b s.ke).1, { s with ke := (keRouted P.keyDom C b s.ke).2 })
  | 1, a => ((authRouted P.ctDom C a s.auth).1,
      { s with auth := (authRouted P.ctDom C a s.auth).2 })

/-- Library infrastructure (no cited result): the simulator's step on its copies returns
`PadSimState.stepSubP`. -/
theorem PadSimState.stepSub_eq_pure (P : PadScheme) (C : Finset (Fin 2)) (s : PadSimState)
    (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) :
    s.stepSub P C j a = pure (s.stepSubP P C j a) := by
  fin_cases j
  · simp only [PadSimState.stepSub, PadSimState.stepSubP, fke_routedStep_run]
    rfl
  · simp only [PadSimState.stepSub, PadSimState.stepSubP, fauth_routedStep_run]
    rfl

/-- The effect of `padFetch b` on `fsmt` behind the routing for `C`: with `b`, the message is
delivered and read as the receiver. -/
def padFetchP (dom : ℕ → List Bool → Bool) (C : Finset (Fin 2)) (b : Bool) (f : SmtState) :
    Option (List Bool) × SmtState :=
  if b then
    (padOutput (smtRouted dom C (.inl (1, .recv)) (SmtState.backdoor .deliver f).2).1,
      (smtRouted dom C (.inl (1, .recv)) (SmtState.backdoor .deliver f).2).2)
  else (none, f)

/-- Whether the simulator draws a ciphertext in a network activation from the given state of its
copies and of `fsmt`: both parties are honest, the message is live, and the channel copy holds no
word yet. -/
def padDraws (C : Finset (Fin 2)) : PadSimState × SmtState → Bool
  | (s, f) =>
    (s.observe C (SmtState.backdoor .status f).1).needsCt C (SmtState.backdoor .status f).1 &&
      decide ((1 : Fin 2) ∉ C)

/-- A subroutine network activation of the simulator on session `j` and query `a`, as a function of
the ciphertext `c` it draws (used only when `padDraws` holds). -/
def padIdealNet (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) (c : List Bool)
    (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) :
    PadSimState × SmtState →
      RoutedNetR (padSubOut j) (padSubBackR j) × (PadSimState × SmtState)
  | (s, f) =>
    let st := (SmtState.backdoor .status f).1
    let s₁ := s.observe C st
    let g := padFetchP P.msgDom C (s₁.needsCt C st && decide ((1 : Fin 2) ∈ C)) f
    let s₂ := s₁.materialise P κ C (s₁.needsCt C st) g.1 c
    let y := s₂.stepSubP P C j a
    (y.1, (y.2, (y.2.flush P κ C).foldl (fun f q => (smtRouted P.msgDom C q f).2) g.2))

/-! ### The protocol machine -/

/-- The closed machine of the real execution with the dummy adversary: `padHybridProtocol P`
behind static-corruption routing. -/
abbrev padRealMachine (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (protocolSpec 2 SmtInput (List Bool) PadRealQ PadRealR) :=
  corruptRouter C (padHybridProtocol P κ C)

section Real

variable (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))

private theorem hetRouter_poll_ke {i : Fin 2} (hi : i ∉ C) (e : KeState) (a : AuthState) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle
        ⟨0, .inl (i, ())⟩).run (padSubPack P κ C e a) =
      pure ((KeState.input i e).1, padSubPack P κ C (KeState.input i e).2 a) := by
  erw [SSP.parFinDep_handle]
  change (fun x : Option (List Bool) × KeState =>
      (x.1, Function.update (padSubPack P κ C e a) 0 x.2)) <$>
    ((corruptRouter C ((fke P.keyGen P.keyDom).toProtocol κ C)).handle (.inl (i, ()))).run e = _
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  change (fun x : Option (List Bool) × KeState =>
      (x.1, Function.update (padSubPack P κ C e a) 0 x.2)) <$>
    pure (KeState.input i e) = _
  rw [map_pure, update_padSubPack_zero]

private theorem hetRouter_poll_auth {i : Fin 2} (hi : i ∉ C) (x : AuthInput)
    (e : KeState) (a : AuthState) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle
        ⟨1, .inl (i, x)⟩).run (padSubPack P κ C e a) =
      pure ((AuthState.input P.ctDom i x a).1,
        padSubPack P κ C e (AuthState.input P.ctDom i x a).2) := by
  erw [SSP.parFinDep_handle]
  change (fun y : Option (List Bool) × AuthState =>
      (y.1, Function.update (padSubPack P κ C e a) 1 y.2)) <$>
    ((corruptRouter C ((fauth P.ctDom).toProtocol κ C)).handle (.inl (i, x))).run a = _
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  change (fun y : Option (List Bool) × AuthState =>
      (y.1, Function.update (padSubPack P κ C e a) 1 y.2)) <$>
    pure (AuthState.input P.ctDom i x a) = _
  rw [map_pure, update_padSubPack_one]

private theorem padProtocol_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : SmtInput)
    (p : PadState) :
    ((padProtocol P κ C).handle (.inl (i, x))).run p = pure ((none : Option (List Bool)), p) := by
  change (if i ∈ C then _ else _) = _
  simp only [hi, ↓reduceIte]
  rfl

private theorem padProtocol_handle_sender (h0 : (0 : Fin 2) ∉ C) (x : SmtInput) (p : PadState) :
    ((padProtocol P κ C).handle (.inl (0, x))).run p =
      let p₁ := (p.clean P κ).record P κ x
      if p₁.pending.isSome && !p₁.sent then
        ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut) ⟨0, 0, ()⟩ >>=
          fun r =>
            match r, p₁.pending with
            | some k, some m =>
              ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut)
                ⟨1, 0, .send (P.mask κ k m)⟩ >>= fun _ =>
                pure ((none : Option (List Bool)), { p₁ with sent := true })
            | _, _ => pure ((none : Option (List Bool)), p₁)
      else pure ((none : Option (List Bool)), p₁) := by
  change (if (0 : Fin 2) ∈ C then _ else _) = _
  simp only [h0, ↓reduceIte]
  rfl

private theorem padProtocol_handle_receiver (h1 : (1 : Fin 2) ∉ C) (x : SmtInput) (p : PadState) :
    ((padProtocol P κ C).handle (.inl (1, x))).run p =
      ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut) ⟨0, 1, ()⟩ >>=
        fun r =>
          ProbOracleComp.query (spec := hetMultiPartySpec 2 2 padSubIn padSubOut) ⟨1, 1, .recv⟩ >>=
            fun c => pure (r.bind fun k => c.map (P.unmask κ k), p.clean P κ) := by
  change (if (1 : Fin 2) ∈ C then _ else _) = _
  simp only [h1, ↓reduceIte]
  rfl

/-- An input for a corrupted party does not reach the protocol. -/
theorem padRealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : SmtInput)
    (s : PadState × PadSubState P κ C) :
    ((padRealMachine P κ C).handle (.inl (i, x))).run s =
      pure ((none : Option (List Bool)), s) := by
  rw [corruptRouter_handle_inl_of_mem C _ hi]
  rfl

private theorem padRealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C) (x : SmtInput)
    (p : PadState) (sub : PadSubState P κ C) :
    ((padRealMachine P κ C).handle (.inl (i, x))).run (p, sub) =
      Equiv.prodAssoc _ _ _ <$>
        (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom
          (liftHetMultiParty (((padProtocol P κ C).handle (.inl (i, x))).run p)) sub := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  rfl

/-- An activation of the honest sender in the protocol machine is `padRealSender`. -/
theorem padRealMachine_handle_sender (h0 : (0 : Fin 2) ∉ C) (x : SmtInput) (p : PadState)
    (a : AuthState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inl (0, x))).run (padRealPack P κ C (p, a, e)) =
      pure ((none : Option (List Bool)), padRealPack P κ C (padRealSender P κ x (p, a, e))) := by
  dsimp only [padRealPack]
  erw [padRealMachine_handle_inl_of_notMem P κ C h0, padProtocol_handle_sender P κ C h0]
  simp only [padRealSender]
  split_ifs with hw
  · dsimp only [liftHetMultiParty]
    erw [OracleComp.interpret_bind, OracleComp.interpret_query, Machine.runFrom_bind,
      Machine.runFrom_query, hetRouter_poll_ke P κ C h0, pure_bind]
    cases hk : (KeState.input 0 e).1 with
    | none => rfl
    | some k =>
      cases hm : ((p.clean P κ).record P κ x).pending with
      | none => rfl
      | some m =>
        erw [OracleComp.interpret_bind, OracleComp.interpret_query, Machine.runFrom_bind,
          Machine.runFrom_query, hetRouter_poll_auth P κ C h0, pure_bind]
        rfl
  · rfl

/-- An activation of the honest receiver in the protocol machine is `padRealReceiver`. -/
theorem padRealMachine_handle_receiver (h1 : (1 : Fin 2) ∉ C) (x : SmtInput) (p : PadState)
    (a : AuthState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inl (1, x))).run (padRealPack P κ C (p, a, e)) =
      pure ((padRealReceiver P κ (p, a, e)).1,
        padRealPack P κ C (padRealReceiver P κ (p, a, e)).2) := by
  dsimp only [padRealPack]
  erw [padRealMachine_handle_inl_of_notMem P κ C h1, padProtocol_handle_receiver P κ C h1]
  dsimp only [liftHetMultiParty]
  erw [OracleComp.interpret_bind, OracleComp.interpret_query, Machine.runFrom_bind,
    Machine.runFrom_query, hetRouter_poll_ke P κ C h1, pure_bind]
  erw [OracleComp.interpret_bind, OracleComp.interpret_query, Machine.runFrom_bind,
    Machine.runFrom_query, hetRouter_poll_auth P κ C h1, pure_bind]
  rfl

/-- An input that the adversary routes to a party of the protocol returns `none`. -/
theorem padRealMachine_handle_inr_inl (i : Fin 2) (x : SmtInput) (p : PadState)
    (sub : PadSubState P κ C) :
    ((padRealMachine P κ C).handle (.inr (.inl (i, x)))).run (p, sub) =
      pure ((Sum.inl none : PadRealR), (p, sub)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    refine (StateT.run_map _ _ _).trans ?_
    change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom
        (liftHetMultiParty (((padProtocol P κ C).handle (.inl (i, x))).run p)) sub) = _
    rw [padProtocol_handle_inl_of_mem P κ C hi]
    rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
    rfl

/-- The protocol's own no-op network port returns `()` and normalizes `PadState`. -/
theorem padRealMachine_handle_outer (p : PadState) (a : AuthState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inr (.inr (.outer ())))).run (padRealPack P κ C (p, a, e)) =
      pure ((Sum.inr (Sum.inl ()) : PadRealR), padRealPack P κ C (p.clean P κ, a, e)) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  rfl

private theorem hetRouter_net_ke (q : RoutedNetQ 2 Unit KeBackdoor) (e : KeState) (a : AuthState) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle
        ⟨0, .inr q⟩).run (padSubPack P κ C e a) =
      pure ((keRouted P.keyDom C q e).1,
        padSubPack P κ C (keRouted P.keyDom C q e).2 a) := by
  erw [SSP.parFinDep_handle]
  change (fun x : RoutedNetR (List Bool) (Bool × Bool) × KeState =>
      (x.1, Function.update (padSubPack P κ C e a) 0 x.2)) <$>
    ((corruptRouter C ((fke P.keyGen P.keyDom).toProtocol κ C)).handle (.inr q)).run e = _
  erw [IdealFunctionality.routedStep_eq_corruptRouter, fke_routedStep_run]
  simp only [update_padSubPack_zero]
  rfl

private theorem hetRouter_net_auth (q : PadNetQ) (e : KeState) (a : AuthState) :
    ((hetSessionRouter C fun j => padSubProtocols P j κ C).handle
        ⟨1, .inr q⟩).run (padSubPack P κ C e a) =
      pure ((authRouted P.ctDom C q a).1,
        padSubPack P κ C e (authRouted P.ctDom C q a).2) := by
  erw [SSP.parFinDep_handle]
  change (fun x : PadNetR × AuthState =>
      (x.1, Function.update (padSubPack P κ C e a) 1 x.2)) <$>
    ((corruptRouter C ((fauth P.ctDom).toProtocol κ C)).handle (.inr q)).run a = _
  erw [IdealFunctionality.routedStep_eq_corruptRouter, fauth_routedStep_run]
  simp only [update_padSubPack_one]
  rfl

/-- A subroutine network activation of the protocol machine is `padRealNet`. -/
theorem padRealMachine_handle_net (j : Fin 2) (q : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
    (p : PadState) (a : AuthState) (e : KeState) :
    ((padRealMachine P κ C).handle (.inr (.inr (.sub j q)))).run (padRealPack P κ C (p, a, e)) =
      pure ((Sum.inr (Sum.inr ⟨j, (padRealNet P C j q (p, a, e)).1⟩) : PadRealR),
        padRealPack P κ C (padRealNet P C j q (p, a, e)).2) := by
  rw [corruptRouter_handle_inr_inr]
  refine (StateT.run_map _ _ _).trans ?_
  fin_cases j
  · change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom
        ((StateT.lift ((fun r => (Sum.inr ⟨(0 : Fin 2), r⟩ : PadHetNetR)) <$>
          ProbOracleComp.query (spec := hetSessionSpec 2 padSubIn padSubOut
            (fun i => RoutedNetQ 2 (padSubIn i) (padSubBackQ i))
            (fun i => RoutedNetR (padSubOut i) (padSubBackR i))) ⟨(0 : Fin 2), Sum.inr q⟩)).run p)
          (padSubPack P κ C e a)) = _
    erw [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
      hetRouter_net_ke P κ C]
    rfl
  · change _ <$> (Equiv.prodAssoc _ _ _ <$>
      (hetSessionRouter C fun j => padSubProtocols P j κ C).runFrom
        ((StateT.lift ((fun r => (Sum.inr ⟨(1 : Fin 2), r⟩ : PadHetNetR)) <$>
          ProbOracleComp.query (spec := hetSessionSpec 2 padSubIn padSubOut
            (fun i => RoutedNetQ 2 (padSubIn i) (padSubBackQ i))
            (fun i => RoutedNetR (padSubOut i) (padSubBackR i))) ⟨(1 : Fin 2), Sum.inr q⟩)).run p)
          (padSubPack P κ C e a)) = _
    erw [StateT.run_lift, Machine.runFrom_bind, Machine.runFrom_map, Machine.runFrom_query,
      hetRouter_net_auth P κ C]
    rfl

end Real

/-! ### The simulator machine -/

/-- The closed machine of the ideal execution: the simulator `padSimWith P gen` in front of `fsmt`
behind static-corruption routing. -/
abbrev padIdealMachine (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) :
    Machine OracleSpec.empty (execSpec 2 SmtInput (List Bool) PadRealQ PadRealR) :=
  execMachine (fsmt P.msgDom).toProtocol (padSimWith P gen) κ C

section Ideal

variable (P : PadScheme) (gen : ℕ → ProbComp (List Bool)) (κ : ℕ) (C : Finset (Fin 2))

/-- An input of an honest party in the ideal execution is the party step of `fsmt`. -/
theorem padIdealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C) (x : SmtInput)
    (s : PadSimState) (f : SmtState) :
    ((padIdealMachine P gen κ C).handle (.inl (i, x))).run (s, f) =
      pure ((SmtState.input P.msgDom i x f).1, (s, (SmtState.input P.msgDom i x f).2)) :=
  (execMachine_handle_inl_of_notMem (fsmt P.msgDom).toProtocol (padSimWith P gen) κ C hi x
    (s, f)).trans rfl

/-- An input of a corrupted party in the ideal execution returns `none` and changes nothing. -/
theorem padIdealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C) (x : SmtInput)
    (s : PadSimState) (f : SmtState) :
    ((padIdealMachine P gen κ C).handle (.inl (i, x))).run (s, f) =
      pure ((none : Option (List Bool)), (s, f)) :=
  congrFun (execMachine_handle_inl_of_mem (fsmt P.msgDom).toProtocol (padSimWith P gen) κ C hi x)
    (s, f)

/-- The simulator answers an input routed to a party with `none`, without a call. -/
theorem padIdealMachine_handle_inr_inl (q : Fin 2 × SmtInput) (s : PadSimState) (f : SmtState) :
    ((padIdealMachine P gen κ C).handle (.inr (.inl q))).run (s, f) =
      pure ((Sum.inl none : PadRealR), (s, f)) :=
  rfl

/-- The simulator answers an outer no-op query with `()`, without a call. -/
theorem padIdealMachine_handle_outer (s : PadSimState) (f : SmtState) :
    ((padIdealMachine P gen κ C).handle (.inr (.inr (.outer ())))).run (s, f) =
      pure ((Sum.inr (Sum.inl ()) : PadRealR), (s, f)) :=
  rfl

private theorem runFrom_fsmt_queryNet (q : RoutedNetQ 2 SmtInput SmtBackdoor) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom (liftNet (queryNet q)) f =
      pure (smtRouted P.msgDom C q f) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_query, Machine.runFrom_query,
    IdealFunctionality.routedStep_eq_corruptRouter, fsmt_routedStep_run]
  rfl

private theorem runFrom_padStatus (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
        (liftNet (padStatus <$> queryNet (.inr .status))) f =
      pure ((SmtState.backdoor .status f).1, f) := by
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_map, Machine.runFrom_map, runFrom_fsmt_queryNet]
  rfl

private theorem runFrom_padFetch (b : Bool) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom (liftNet (padFetch b)) f =
      pure (padFetchP P.msgDom C b f) := by
  cases b
  · rfl
  · change (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
      (liftNet (queryNet (.inr .deliver) >>= fun _ => padOutput <$> queryNet (.inl (1, .recv))))
      f = _
    refine (runFrom_liftNet_bind_of_pure _ _ (runFrom_fsmt_queryNet P κ C (.inr .deliver) f)).trans
      ?_
    dsimp only [liftNet]
    erw [Machine.liftRightProgram_map, Machine.runFrom_map, runFrom_fsmt_queryNet]
    rfl

private theorem runFrom_padCallAll (qs : List (RoutedNetQ 2 SmtInput SmtBackdoor)) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom (liftNet (padCallAll qs)) f =
      pure ((), qs.foldl (fun f q => (smtRouted P.msgDom C q f).2) f) := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih =>
    rw [padCallAll, List.foldlM_cons]
    have hstep :
        (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
            (liftNet ((fun _ => ()) <$> queryNet q)) f =
          pure ((), (smtRouted P.msgDom C q f).2) := by
      dsimp only [liftNet]
      erw [Machine.liftRightProgram_map, Machine.runFrom_map, runFrom_fsmt_queryNet]
      rfl
    exact (runFrom_liftNet_bind_of_pure _ _ hstep).trans (ih _)

private theorem padSimWith_handle_net (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (s : PadSimState) :
    ((padSimWith P gen κ C).handle (.inr (.sub j a))).run s =
      (padStatus <$> queryNet (.inr .status)) >>= fun st =>
        padFetch ((s.observe C st).needsCt C st && decide ((1 : Fin 2) ∈ C)) >>= fun got =>
          ProbOracleComp.sample
              (if (s.observe C st).needsCt C st && decide ((1 : Fin 2) ∉ C) then gen κ
                else pure []) >>= fun c =>
            ProbOracleComp.sample
                (((s.observe C st).materialise P κ C ((s.observe C st).needsCt C st) got c).stepSub
                  P C j a) >>= fun y =>
              padCallAll (y.2.flush P κ C) >>= fun _ =>
                pure ((Sum.inr (Sum.inr ⟨j, y.1⟩) : PadRealR), y.2) :=
  rfl

private theorem runFrom_padSim_tail (s₂ : PadSimState) (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (f₁ : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
        (liftNet (ProbOracleComp.sample (s₂.stepSub P C j a) >>= fun y =>
          padCallAll (y.2.flush P κ C) >>= fun _ =>
            pure ((Sum.inr (Sum.inr ⟨j, y.1⟩) : PadRealR), y.2))) f₁ =
      pure (((Sum.inr (Sum.inr ⟨j, (s₂.stepSubP P C j a).1⟩) : PadRealR),
          (s₂.stepSubP P C j a).2),
        ((s₂.stepSubP P C j a).2.flush P κ C).foldl
          (fun f q => (smtRouted P.msgDom C q f).2) f₁) := by
  rw [PadSimState.stepSub_eq_pure]
  change (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
    (liftNet (padCallAll ((s₂.stepSubP P C j a).2.flush P κ C) >>= fun _ =>
      pure ((Sum.inr (Sum.inr ⟨j, (s₂.stepSubP P C j a).1⟩) : PadRealR),
        (s₂.stepSubP P C j a).2))) f₁ = _
  refine (runFrom_liftNet_bind_of_pure _ _ (runFrom_padCallAll P κ C _ f₁)).trans ?_
  rfl

private theorem runFrom_padSimWith_handle_net (j : Fin 2)
    (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j)) (s : PadSimState) (f : SmtState) :
    (corruptRouter C ((fsmt P.msgDom).toProtocol κ C)).runFrom
        (liftNet (((padSimWith P gen κ C).handle (.inr (.sub j a))).run s)) f =
      ProbOracleComp.sample (if padDraws C (s, f) then gen κ else pure []) >>= fun c =>
        pure (match padIdealNet P κ C c j a (s, f) with
          | (r, s', f') => (((Sum.inr (Sum.inr ⟨j, r⟩) : PadRealR), s'), f')) := by
  rw [padSimWith_handle_net]
  refine (runFrom_liftNet_bind_of_pure _ _ (runFrom_padStatus P κ C f)).trans ?_
  refine (runFrom_liftNet_bind_of_pure _ _ (runFrom_padFetch P κ C _ f)).trans ?_
  dsimp only [liftNet]
  erw [Machine.liftRightProgram_bind, Machine.runFrom_bind, Machine.liftRightProgram_sample,
    Machine.runFrom_sample, bind_map_left]
  refine bind_congr fun c => ?_
  exact (runFrom_padSim_tail P κ C _ j a _).trans rfl

/-- A subroutine network activation of the simulator machine: draws a ciphertext from `gen` when
`padDraws` holds, and the reply and next state are `padIdealNet` of the ciphertext. -/
theorem padIdealMachine_handle_net (j : Fin 2) (a : RoutedNetQ 2 (padSubIn j) (padSubBackQ j))
    (s : PadSimState) (f : SmtState) :
    Machine.closeEval (((padIdealMachine P gen κ C).handle (.inr (.inr (.sub j a)))).run (s, f)) =
      (if padDraws C (s, f) then gen κ else pure []).eval.map fun c =>
        ((Sum.inr (Sum.inr ⟨j, (padIdealNet P κ C c j a (s, f)).1⟩) : PadRealR),
          (padIdealNet P κ C c j a (s, f)).2) := by
  refine (congrArg Machine.closeEval (execMachine_handle_inr (fsmt P.msgDom).toProtocol
    (padSimWith P gen) κ C (.inr (.sub j a)) (s, f))).trans ?_
  erw [Machine.closeEval_map, runFrom_padSimWith_handle_net, Machine.closeEval_bind,
    Machine.closeEval_sample, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun c => PMF.pure_map _ _)

end Ideal

/-! ### Call budgets of the protocol and the simulator -/

/-- Every activation of `padProtocol P` makes at most `2` subroutine calls. -/
theorem padProtocol_polyBounded (P : PadScheme) : (padProtocol P).PolyBounded 2 := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rw [Polynomial.eval_ofNat]
  rcases q with ⟨i, x⟩ | ⟨⟩
  · change OracleComp.IsCostBounded (fun _ => 1) (if i ∈ C then _ else _) 2
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ _
    · simp only [hi, ↓reduceIte]
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]
        by_cases hw : (((s.clean P κ).record P κ x).pending.isSome &&
            !((s.clean P κ).record P κ x).sent) = true
        · simp only [hw, ↓reduceIte]
          have htail : ∀ r : Option (List Bool),
              OracleComp.IsCostBounded (fun _ => 1)
                (match r, ((s.clean P κ).record P κ x).pending with
                  | some k, some m => do
                      let _ ← ProbOracleComp.query
                        (spec := hetMultiPartySpec 2 2 padSubIn padSubOut)
                        ⟨1, 0, .send (P.mask κ k m)⟩
                      pure ((none : Option (List Bool)),
                        { (s.clean P κ).record P κ x with sent := true })
                  | _, _ => pure ((none : Option (List Bool)), (s.clean P κ).record P κ x)) 1 := by
            intro r
            cases r with
            | none => exact OracleComp.IsCostBounded.pure _ 1
            | some k =>
              cases ((s.clean P κ).record P κ x).pending with
              | none => exact OracleComp.IsCostBounded.pure _ 1
              | some m =>
                exact (OracleComp.IsCostBounded.query _).bind fun _ =>
                  OracleComp.IsCostBounded.pure _ 0
          exact ((OracleComp.IsCostBounded.query _).bind htail).mono (by decide)
        · simp only [hw]
          exact OracleComp.IsCostBounded.pure _ _
      · simp only [hi0, ↓reduceIte]
        exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  · exact OracleComp.IsCostBounded.pure _ _

private theorem PadSimState.length_flush_le (P : PadScheme) (κ : ℕ) (C : Finset (Fin 2))
    (s : PadSimState) : (s.flush P κ C).length ≤ 3 := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C <;> cases ho : s.ke.out0 <;>
    cases hd : s.due <;> cases hk : s.ke.key <;> cases hm : s.auth.slot.msg <;>
    simp [PadSimState.flush, h0, h1, ho, hd, hk, hm]

private theorem isQueryBounded_padFetch (b : Bool) : (padFetch b).IsQueryBounded 2 := by
  unfold padFetch
  split_ifs
  · exact (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact OracleComp.IsCostBounded.pure _ _

private theorem padSimWith_polyBounded (P : PadScheme) (gen : ℕ → ProbComp (List Bool))
    (p : Polynomial ℕ) (hgen : ∀ κ, (gen κ).IsQueryBounded (p.eval κ)) :
    (padSimWith P gen).PolyBounded (p + 6) := by
  intro κ C
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with x | ⟨⟩ | ⟨j, a⟩
  · exact OracleComp.IsCostBounded.pure _ _
  · exact OracleComp.IsCostBounded.pure _ _
  · have hb : 1 + (2 + (p.eval κ + (0 + (3 + 0)))) ≤ (p + 6).eval κ := by
      have h6 : (p + 6).eval κ = p.eval κ + 6 := by
        simp only [Polynomial.eval_add, Polynomial.eval_ofNat]
      omega
    refine OracleComp.IsCostBounded.mono ?_ hb
    refine Eq.mpr (congrArg (fun m => OracleComp.IsCostBounded (fun _ => 1) m
      (1 + (2 + (p.eval κ + (0 + (3 + 0))))))
      (padSimWith_handle_net (P := P) (gen := gen) (κ := κ) (C := C) j a s)) ?_
    refine ((OracleComp.isCostBounded_map_iff _ _ _).mpr
      (OracleComp.IsCostBounded.query _)).bind fun st => ?_
    refine (isQueryBounded_padFetch _).bind fun got => ?_
    refine (Machine.isQueryBounded_sample ?_).bind fun c => ?_
    · split_ifs
      · exact hgen κ
      · exact OracleComp.IsCostBounded.pure _ _
    refine (Machine.isQueryBounded_sample ?_).bind fun y => ?_
    · rw [PadSimState.stepSub_eq_pure]
      exact OracleComp.IsCostBounded.pure _ _
    have hcall : (padCallAll (R := RoutedNetR (List Bool) SmtStatus)
        (y.2.flush P κ C)).IsQueryBounded (y.2.flush P κ C).length := by
      have hf : ∀ (_ : Unit) (q : RoutedNetQ 2 SmtInput SmtBackdoor),
          ((fun _ => ()) <$> queryNet (NetR := RoutedNetR (List Bool) SmtStatus) q).IsQueryBounded
            1 := fun _ q =>
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
      simpa only [padCallAll, Nat.mul_one] using
        OracleComp.IsCostBounded.foldlM hf () (y.2.flush P κ C)
    exact (hcall.mono (PadSimState.length_flush_le P κ C _)).bind
      fun _ => OracleComp.IsCostBounded.pure _ _

/-- Library infrastructure (no cited result): the simulator `padSim` is polynomially bounded when
the ciphertext sampler of the pad is. -/
theorem padSim_polyBounded (P : PadScheme) (p : Polynomial ℕ)
    (hct : ∀ κ, (P.ctGen κ).IsQueryBounded (p.eval κ)) : (padSim P).PolyBounded (p + 6) :=
  padSimWith_polyBounded P P.ctGen p hct

end Cslib.Crypto.Protocols.UC
