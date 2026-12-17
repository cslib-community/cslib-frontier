/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAuthChannel.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT simulator certificates for the authenticated channel over signatures

This module certifies the simulator `authChannelSim D` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Defs.lean` in the uniform
strict-PPT word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#1212, #5293, #8377) at the
ports of `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Ports.lean`
(`authIdealNetPort` to `authChannelRealNetPort`).

Because `authChannelSim D` pairs an `AuthChanState` (embedding key-registration `fauth D.key`) with
a shared `SigState` copy of `fsig`, arbitrary off-invariant pre-states can store unbounded accepted
words that transitions copy across components (`p.pending` into `fsig.sign`, `p.reg.slot.msg` into
`fsig.verifyTable`, or `fsig.vk` into `p.reg`), and `fsig` returns stored table entries uncut. Under
`AuthChanDomains.Efficient` (polynomial-time decidability and a polynomial per-`κ` length bound on
`D.msg`, `D.key`, `D.sig`), `AuthChanState.clean` clamps every protocol-state word to polynomial
length in `κ`, giving:

* an unconditional strict-PPT certificate `authChannelSimCertificate` (`isPPT_authChannelSim`); and
* uniform strict PPT of the composed simulator `compSim (authChannelSim D) A` for every
  `SteadyAdversaryAdmissible authChannelRealNetPort control A` via
  `PPTCertificate.isPPT_comp_of_steady` (`isPPT_compSim_authChannelSim`).

## Model boundary

All certificates hold in this library's two-party, static-corruption, pull-based uniform strict-PPT
word model; no equivalence to the interactive Turing machine formulation of [Canetti2020] or
[Canetti2004] is claimed. Removing the `SteadyAdversaryAdmissible` condition on general adversaries
is tracked in #5293.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthChanDomains.Efficient`: uniform polynomial-time and polynomial
  word-length conditions for `AuthChanDomains`.
* `Cslib.Crypto.Protocols.UC.authChannelSimCertificate`: strict-PPT certificate of `authChannelSim
  D` using `authChanSimStateDecoder` from
  `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Ports.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_authChannelSim`: `authChannelSim D` is uniform strict PPT from
  `authIdealNetPort` to `authChannelRealNetPort`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_authChannelSim`: `compSim (authChannelSim D) A` is
  uniform strict PPT for every `SteadyAdversaryAdmissible` adversary `A`.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004]
  (Cryptology ePrint Archive, Report 2003/239; August 15, 2004 revision; section locator not
  verified): authenticated channel over signatures and registered keys.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: polynomial time in the UC
  framework. The word-port strict-PPT model here is a library construction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Domain efficiency hypothesis -/

/-- Uniform polynomial-time decidability and polynomial word-length bounds for `AuthChanDomains`
(`msg`, `key`, and `sig`), needed to certify `authChannelSim D` in the uniform strict-PPT word
model (#1212, #5293). -/
structure AuthChanDomains.Efficient (D : AuthChanDomains) : Prop where
  /-- The message-domain predicate is computable in polynomial time in `(1^κ, w)`. -/
  msg_poly : ComputableInPolyTime (fun x : ℕ × List Bool => D.msg x.1 x.2)
    (encProd encUnary encBits) encBool
  /-- The key-domain predicate is computable in polynomial time in `(1^κ, w)`. -/
  key_poly : ComputableInPolyTime (fun x : ℕ × List Bool => D.key x.1 x.2)
    (encProd encUnary encBits) encBool
  /-- The signature-domain predicate is computable in polynomial time in `(1^κ, w)`. -/
  sig_poly : ComputableInPolyTime (fun x : ℕ × List Bool => D.sig x.1 x.2)
    (encProd encUnary encBits) encBool
  /-- Every admitted message, key, or signature at security parameter `κ` has length at most
  `ℓ.eval κ`. -/
  dom_length : ∃ ℓ : Polynomial ℕ,
    ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ

/-! ### Polynomial-time helpers for `authChannelSim` -/

section PolyTimeHelpers

private abbrev PTime {α β : Type} (f : α → β) (ea : α ↪ List Bool) (eb : β ↪ List Bool) :=
  ComputableInPolyTime f ea eb

private abbrev F2 := Finset (Fin 2)
private noncomputable abbrev encF2 : F2 ↪ List Bool := encFinite F2
private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2
private abbrev encOB : Option (List Bool) ↪ List Bool := encSilentOption encBits

private abbrev authChanSimCodec : WordCodec AuthChanSimState :=
  WordCodec.ofDecoder authChanSimStateDecoder

private def sigKeyOf : Option SigOutput → Option (List Bool)
  | some (.key pk) => some pk
  | _ => none

private def sigSigOf : Option SigOutput → Option (List Bool)
  | some (.signature σ) => some σ
  | _ => none

private def sigVerOf : Option SigOutput → Option Bool
  | some (.verified b) => some b
  | _ => none

@[local fun_prop]
private theorem computable_fsigOnInput_at {γ : Type} {encIn : γ ↪ List Bool}
    (i : Fin 2) {q : γ → SigInput} {e : γ → SigState}
    (hq : PTime q encIn encSigInput) (he : PTime e encIn encSigState) :
    PTime (fun a => fsigOnInput i (q a) (e a)) encIn
      (encProd (encSilentOption sigIOPort.reply) encSigState) := by
  have h := computable_fsigOnInput
  have hq' : PTime q encIn sigIOPort.query := hq.of_enc_eq fun _ => rfl
  exact h.comp (g := fun a => ((i, q a), e a)) (by realize_ppt [sigPartyPort, WordPort.party])

@[local fun_prop]
private theorem computable_sigKeyOf_at {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → Option SigOutput} (hr : PTime r encIn (encSilentOption sigIOPort.reply)) :
    PTime (fun a => sigKeyOf (r a)) encIn encOB := by
  have _ := encSigOutput_key_payload?_polyTime
  have hr' : PTime r encIn (encOption encSigOutput) := hr.of_enc_eq fun _ => rfl
  exact (by realize_ppt :
      PTime (fun a => (r a).elim none encSigOutput_key_payload?) encIn encOB).of_enc_eq
    fun a => by rcases r a with _ | (_ | _ | _) <;> rfl

@[local fun_prop]
private theorem computable_sigSigOf_at {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → Option SigOutput} (hr : PTime r encIn (encSilentOption sigIOPort.reply)) :
    PTime (fun a => sigSigOf (r a)) encIn encOB := by
  have _ := encSigOutput_signature_payload?_polyTime
  have hr' : PTime r encIn (encOption encSigOutput) := hr.of_enc_eq fun _ => rfl
  exact (by realize_ppt :
      PTime (fun a => (r a).elim none encSigOutput_signature_payload?) encIn encOB).of_enc_eq
    fun a => by rcases r a with _ | (_ | _ | _) <;> rfl

@[local fun_prop]
private theorem computable_sigVerOf_at {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → Option SigOutput} (hr : PTime r encIn (encSilentOption sigIOPort.reply)) :
    PTime (fun a => sigVerOf (r a)) encIn (encSilentOption encBool) := by
  have _ := encSigOutput_verified_payload?_polyTime
  have hr' : PTime r encIn (encOption encSigOutput) := hr.of_enc_eq fun _ => rfl
  exact (by realize_ppt :
      PTime (fun a => (r a).elim none encSigOutput_verified_payload?) encIn
        (encSilentOption encBool)).of_enc_eq
    fun a => by rcases r a with _ | (_ | _ | _) <;> rfl

private theorem computable_authChanClean {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : ℕ × AuthChanState => x.2.clean D x.1)
      (encProd encUnary encAuthChanState) encAuthChanState := by
  have _ := hD.msg_poly
  have _ := hD.key_poly
  have _ := hD.sig_poly
  refine (by realize_ppt :
      PTime (fun x : ℕ × AuthChanState =>
        ({ reg := { secParam := x.1
                    slot := if x.2.reg.slot.msg.elim true (D.key x.1) then x.2.reg.slot else {} }
           pending := x.2.pending.elim none fun m => if D.msg x.1 m then some m else none
           keyed := x.2.keyed
           wire := x.2.wire.elim none fun w =>
             if D.msg x.1 w.1 && D.sig x.1 w.2 then some w else none
           candidate := x.2.candidate.elim none fun m => if D.msg x.1 m then some m else none
           latched := x.2.latched.elim none fun m =>
             if D.msg x.1 m then some m else none } : AuthChanState))
        (encProd encUnary encAuthChanState) encAuthChanState).of_enc_eq fun ⟨κ, s⟩ => ?_
  dsimp only [AuthChanState.clean]
  rcases s with ⟨⟨_, ⟨mk, _⟩⟩, p, _, w, c, l⟩
  cases mk <;> cases p <;> cases w <;> cases c <;> cases l <;> rfl

private theorem authChanSend_send_eq (D : AuthChanDomains) (κ : ℕ) (m : List Bool)
    (p : AuthChanState) (e : SigState) :
    authChanSend D κ (.send m) (p, e) =
      let p₁ := p.clean D κ
      if p₁.pending.isNone && D.msg κ m then
        ({ p₁ with pending := some m }, (fsigOnInput 0 .keyGen e).2)
      else (p₁, e) := by
  dsimp only [authChanSend, AuthChanState.onSend, AuthChanState.fresh]
  cases (p.clean D κ).pending <;> cases D.msg κ m <;> simp [SigScript.run]

private theorem computable_authChanObserve {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : (ℕ × F2) × Option (List Bool) × AuthChanSimState =>
        authChanObserve D x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encUnary encF2) (encProd encOB encAuthChanSimState))
      encAuthChanSimState := by
  have _ := computable_authChanClean hD
  have _ := hD.msg_poly
  refine (by realize_ppt [encAuthChanSimState] :
      PTime (fun x : (ℕ × F2) × Option (List Bool) × AuthChanSimState =>
        let p₁ := x.2.2.1.clean D x.1.1
        x.2.1.elim (p₁, x.2.2.2) fun m =>
          if decide ((0 : Fin 2) ∈ x.1.2) then (p₁, x.2.2.2)
          else if p₁.pending.isNone && D.msg x.1.1 m then
            ({ p₁ with pending := some m }, (fsigOnInput 0 .keyGen x.2.2.2).2)
          else (p₁, x.2.2.2))
        (encProd (encProd encUnary encF2) (encProd encOB encAuthChanSimState))
        encAuthChanSimState).of_enc_eq fun ⟨⟨κ, C⟩, w, ⟨p, e⟩⟩ => congrArg encAuthChanSimState ?_
  cases w with
  | none => rfl
  | some m =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [authChanObserve, Option.elim_some, h0, decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, authChanSend_send_eq]

private theorem computable_authRouted {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : (F2 × AuthState) × RoutedNetQ 2 AuthInput AuthBackdoor =>
        authRouted D.key x.1.1 x.2 x.1.2)
      (encProd (encProd encF2 encAuthState) authIdealNetPort.query)
      (encProd authIdealNetPort.reply encAuthState) := by
  have _ := computable_authState_input hD.key_poly
  have _ := computable_authState_backdoor
  have _ : PTime (fun p : (F2 × AuthState) × (Fin 2 × AuthInput) =>
      if p.2.1 ∈ p.1.1 then
        (Sum.inl (AuthState.input D.key p.2.1 p.2.2 p.1.2).1,
          (AuthState.input D.key p.2.1 p.2.2 p.1.2).2)
      else (Sum.inl none, p.1.2))
      (encProd (encProd encF2 encAuthState) authPartyPort.query)
      (encProd authIdealNetPort.reply encAuthState) := by
    unfold authIdealNetPort WordPort.sum
    realize_ppt
  refine (by realize_ppt [authIdealNetPort, WordPort.sum] :
      PTime (fun x : (F2 × AuthState) × RoutedNetQ 2 AuthInput AuthBackdoor =>
        x.2.elim
          (fun q => if q.1 ∈ x.1.1 then
            (Sum.inl (AuthState.input D.key q.1 q.2 x.1.2).1,
              (AuthState.input D.key q.1 q.2 x.1.2).2)
            else (Sum.inl none, x.1.2))
          (fun b => (Sum.inr (AuthState.backdoor b x.1.2).1,
            (AuthState.backdoor b x.1.2).2)))
        (encProd (encProd encF2 encAuthState) authIdealNetPort.query)
        (encProd authIdealNetPort.reply encAuthState)).of_enc_eq fun ⟨⟨C, s⟩, q⟩ => by
    rcases q with ⟨i, inp⟩ | b
    · simp only [Sum.elim_inl, authRouted, routedPure_inl]
    · rfl

private theorem computable_sigRoutedNet :
    PTime (fun x : (F2 × SigState) × RoutedNetQ 2 SigInput SigBackQ =>
        sigRoutedNet x.1.1 x.2 x.1.2)
      (encProd (encProd encF2 encSigState) sigIdealNetPort.query)
      (encProd sigIdealNetPort.reply encSigState) := by
  have _ := computable_fsigOnInput
  have _ := computable_fsigOnBackdoor
  refine (by realize_ppt [sigIdealNetPort, WordPort.sum] :
      PTime (fun x : (F2 × SigState) × RoutedNetQ 2 SigInput SigBackQ =>
        x.2.elim
          (fun q => if q.1 ∈ x.1.1 then
            (Sum.inl (fsigOnInput q.1 q.2 x.1.2).1, (fsigOnInput q.1 q.2 x.1.2).2)
            else (Sum.inl none, x.1.2))
          (fun b => (Sum.inr (fsigOnBackdoor b x.1.2).1,
            (fsigOnBackdoor b x.1.2).2)))
        (encProd (encProd encF2 encSigState) sigIdealNetPort.query)
        (encProd sigIdealNetPort.reply encSigState)).of_enc_eq fun ⟨⟨C, e⟩, q⟩ => by
    rcases q with ⟨i, inp⟩ | b
    · simp only [Sum.elim_inl, sigRoutedNet_inl]
    · simp only [Sum.elim_inr, sigRoutedNet_inr]

private def wireDeliverB (D : AuthChanDomains) (κ : ℕ) (C : F2)
    (p : AuthChanState) (e : SigState) (m σ : List Bool) : AuthChanSimState :=
  if (1 : Fin 2) ∈ C then (p, e)
  else match p.reg.slot.read with
    | some pk =>
      if p.latched.isNone && p.candidate.isNone && D.msg κ m then
        ({ p with candidate := some m }, (fsigOnInput 1 (.verify pk m σ) e).2)
      else (p, e)
    | none => (p, e)

private def wireTickSenderB (D : AuthChanDomains) (κ : ℕ) (C : F2)
    (p : AuthChanState) (e : SigState) : AuthChanSimState :=
  if (0 : Fin 2) ∈ C then (p, e)
  else match p.pending with
    | none => (p, e)
    | some m =>
      if p.keyed then
        if p.wire.isNone then
          let res := fsigOnInput 0 .pollSign e
          match sigSigOf res.1 with
          | some σ => (if D.sig κ σ then { p with wire := some (m, σ) } else p, res.2)
          | none => (p, res.2)
        else (p, e)
      else
        let res := fsigOnInput 0 .pollKey e
        match sigKeyOf res.1 with
        | some pk => (p.register D pk, (fsigOnInput 0 (.sign m) res.2).2)
        | none => (p, res.2)

private def wireTickReceiverB (C : F2) (p : AuthChanState) (e : SigState) : AuthChanSimState :=
  if (1 : Fin 2) ∈ C then (p, e)
  else match p.candidate with
    | none => (p, e)
    | some m =>
      if p.latched.isNone then
        let res := fsigOnInput 1 .pollVerify e
        match sigVerOf res.1 with
        | some true => ({ p with latched := some m, candidate := none }, res.2)
        | some false => ({ p with candidate := none }, res.2)
        | none => (p, res.2)
      else (p, e)

private theorem authWireStep_eq (D : AuthChanDomains) (κ : ℕ) (C : F2) (w : AuthWireQ)
    (p : AuthChanState) (e : SigState) :
    authWireStep D κ C w (p, e) =
      (AuthWireQ.equivSum w).elim (fun _ => (p, e))
        (Sum.elim (fun ms => wireDeliverB D κ C p e ms.1 ms.2)
          (Sum.elim (fun _ => wireTickSenderB D κ C p e)
            (fun _ => wireTickReceiverB C p e))) := by
  cases w with
  | read =>
    dsimp only [authWireStep, AuthWireQ.party, AuthChanState.onWire,
      AuthWireQ.equivSum, Equiv.coe_fn_mk, SigScript.run]
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte, Sum.elim_inl]
  | deliver m σ =>
    dsimp only [authWireStep, AuthWireQ.party, AuthChanState.onWire, AuthChanState.onDeliver,
      wireDeliverB, AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      cases p.reg.slot.read with
      | none => rfl
      | some pk => split_ifs <;> rfl
  | tickSender =>
    dsimp only [authWireStep, AuthWireQ.party, AuthChanState.onWire, AuthChanState.senderTick,
      wireTickSenderB, AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      cases p.pending with
      | none => rfl
      | some m =>
        split_ifs
        · dsimp only [SigScript.run]
          cases (fsigOnInput 0 .pollSign e).1 with
          | none => rfl
          | some r => cases r <;> rfl
        · rfl
        · dsimp only [SigScript.run]
          cases (fsigOnInput 0 .pollKey e).1 with
          | none => rfl
          | some r => cases r <;> rfl
  | tickReceiver =>
    dsimp only [authWireStep, AuthWireQ.party, AuthChanState.onWire, AuthChanState.receiverTick,
      wireTickReceiverB, AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      cases p.candidate with
      | none => rfl
      | some m =>
        split_ifs
        · dsimp only [SigScript.run]
          cases (fsigOnInput 1 .pollVerify e).1 with
          | none => rfl
          | some r =>
            cases r with
            | verified b => cases b <;> rfl
            | _ => rfl
        · rfl

private theorem computable_wireDeliverB {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : (ℕ × F2) × AuthChanSimState × (List Bool × List Bool) =>
        wireDeliverB D x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2)
      (encProd (encProd encUnary encF2) (encProd encAuthChanSimState encWirePair))
      encAuthChanSimState := by
  have _ := hD.msg_poly
  have _ := computable_authSlot_read
  refine (by realize_ppt [encAuthChanSimState] :
      PTime (fun x : (ℕ × F2) × AuthChanSimState × (List Bool × List Bool) =>
        if (1 : Fin 2) ∈ x.1.2 then x.2.1
        else x.2.1.1.reg.slot.read.elim x.2.1 fun pk =>
          if x.2.1.1.latched.isNone && x.2.1.1.candidate.isNone && D.msg x.1.1 x.2.2.1 then
            ({ x.2.1.1 with candidate := some x.2.2.1 },
              (fsigOnInput 1 (.verify pk x.2.2.1 x.2.2.2) x.2.1.2).2)
          else x.2.1)
        (encProd (encProd encUnary encF2) (encProd encAuthChanSimState encWirePair))
        encAuthChanSimState).of_enc_eq fun ⟨⟨κ, C⟩, ⟨p, e⟩, ⟨m, σ⟩⟩ =>
      congrArg encAuthChanSimState ?_
  dsimp only [wireDeliverB]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
  cases p.reg.slot.read <;> rfl

@[local fun_prop]
private theorem computable_authRegSend_at {D : AuthChanDomains} (hD : D.Efficient)
    {γ : Type} {encIn : γ ↪ List Bool} {pk : γ → List Bool} {s : γ → AuthState}
    (hpk : PTime pk encIn encBits) (hs : PTime s encIn encAuthState) :
    PTime (fun a => (AuthState.input D.key 0 (.send (pk a)) (s a)).2) encIn encAuthState := by
  have _ : PTime AuthInput.send encBits authIn.query :=
    (ComputableInPolyTime.optionSome encBits).of_enc_eq fun _ => rfl
  have harg : PTime (fun a => (((0 : Fin 2), AuthInput.send (pk a)), s a)) encIn
      (encProd authPartyPort.query encAuthState) := by
    unfold authPartyPort WordPort.party
    realize_ppt
  exact (ComputableInPolyTime.snd _ _).comp ((computable_authState_input hD.key_poly).comp harg)

private theorem computable_wireTickSenderB {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : (ℕ × F2) × AuthChanSimState =>
        wireTickSenderB D x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encUnary encF2) encAuthChanSimState) encAuthChanSimState := by
  have _ := hD.sig_poly
  refine (by realize_ppt [encAuthChanSimState] :
      PTime (fun x : (ℕ × F2) × AuthChanSimState =>
        if (0 : Fin 2) ∈ x.1.2 then x.2
        else x.2.1.pending.elim x.2 fun m =>
          if x.2.1.keyed then
            if x.2.1.wire.isNone then
              let res := fsigOnInput 0 .pollSign x.2.2
              (sigSigOf res.1).elim (x.2.1, res.2) fun σ =>
                (if D.sig x.1.1 σ then { x.2.1 with wire := some (m, σ) } else x.2.1, res.2)
            else x.2
          else
            let res := fsigOnInput 0 .pollKey x.2.2
            (sigKeyOf res.1).elim (x.2.1, res.2) fun pk =>
              ({ x.2.1 with reg := (AuthState.input D.key 0 (.send pk) x.2.1.reg).2,
                            keyed := true },
                (fsigOnInput 0 (.sign m) res.2).2))
        (encProd (encProd encUnary encF2) encAuthChanSimState)
        encAuthChanSimState).of_enc_eq fun ⟨⟨κ, C⟩, ⟨p, e⟩⟩ => congrArg encAuthChanSimState ?_
  dsimp only [wireTickSenderB]
  by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
  cases hp : p.pending with
  | none => rfl
  | some m =>
    dsimp only [Option.elim_some]
    by_cases hk : p.keyed <;> simp only [hk, Bool.false_eq_true, ↓reduceIte]
    · by_cases hw : p.wire.isNone <;> simp only [hw, Bool.false_eq_true, ↓reduceIte]
      cases sigSigOf (fsigOnInput 0 .pollSign e).1 <;> rfl
    · cases sigKeyOf (fsigOnInput 0 .pollKey e).1 with
      | none => rfl
      | some pk => dsimp only [AuthChanState.register]; simp only [hp]; rfl

private theorem computable_wireTickReceiverB :
    PTime (fun x : F2 × AuthChanSimState => wireTickReceiverB x.1 x.2.1 x.2.2)
      (encProd encF2 encAuthChanSimState) encAuthChanSimState := by
  refine (by realize_ppt [encAuthChanSimState] :
      PTime (fun x : F2 × AuthChanSimState =>
        if (1 : Fin 2) ∈ x.1 then x.2
        else x.2.1.candidate.elim x.2 fun m =>
          if x.2.1.latched.isNone then
            let res := fsigOnInput 1 .pollVerify x.2.2
            (sigVerOf res.1).elim (x.2.1, res.2) fun b =>
              if b then ({ x.2.1 with latched := some m, candidate := none }, res.2)
              else ({ x.2.1 with candidate := none }, res.2)
          else x.2)
        (encProd encF2 encAuthChanSimState) encAuthChanSimState).of_enc_eq fun ⟨C, ⟨p, e⟩⟩ =>
      congrArg encAuthChanSimState ?_
  dsimp only [wireTickReceiverB]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
  cases p.candidate with
  | none => rfl
  | some m =>
    dsimp only [Option.elim_some]
    by_cases hl : p.latched.isNone <;> simp only [hl, Bool.false_eq_true, ↓reduceIte]
    cases sigVerOf (fsigOnInput 1 .pollVerify e).1 with
    | none => rfl
    | some b => cases b <;> rfl

private def wireStepOut (D : AuthChanDomains) (κ : ℕ) (C : F2) (wq : AuthWireQ)
    (s : AuthChanSimState) : Option (List Bool × List Bool) × AuthChanSimState :=
  (s.1.wireReply wq, authWireStep D κ C wq s)

private theorem computable_wireStepOut {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : ((ℕ × F2) × AuthChanSimState) × AuthWireQ =>
        wireStepOut D x.1.1.1 x.1.1.2 x.2 x.1.2)
      (encProd (encProd (encProd encUnary encF2) encAuthChanSimState) authWirePort.query)
      (encProd authWirePort.reply encAuthChanSimState) := by
  have _ := computable_wireDeliverB hD
  have _ := computable_wireTickSenderB hD
  have _ := computable_wireTickReceiverB
  have _ : PTime AuthWireQ.equivSum
      authWirePort.query (encSum encUnit (encSum encWirePair (encSum encUnit encUnit))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  refine (by realize_ppt [authWirePort, WordPort.ofDecoder] :
      PTime (fun x : ((ℕ × F2) × AuthChanSimState) × AuthWireQ =>
        ((AuthWireQ.equivSum x.2).elim (fun _ => x.1.2.1.wire)
          (Sum.elim (fun _ => none) (Sum.elim (fun _ => none) fun _ => none)),
         (AuthWireQ.equivSum x.2).elim (fun _ => x.1.2)
          (Sum.elim (fun ms => wireDeliverB D x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 ms.1 ms.2)
            (Sum.elim (fun _ => wireTickSenderB D x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2)
              (fun _ => wireTickReceiverB x.1.1.2 x.1.2.1 x.1.2.2)))))
        (encProd (encProd (encProd encUnary encF2) encAuthChanSimState) authWirePort.query)
        (encProd authWirePort.reply encAuthChanSimState)).of_enc_eq fun ⟨⟨⟨κ, C⟩, ⟨p, e⟩⟩, w⟩ => ?_
  dsimp only [wireStepOut]
  rw [authWireStep_eq]
  cases w <;> rfl

private theorem computable_authChanStep {D : AuthChanDomains} (hD : D.Efficient) :
    PTime (fun x : ((ℕ × F2) × AuthChanSimState) ×
        (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) =>
        authChanStep D x.1.1.1 x.1.1.2 x.2 x.1.2)
      (encProd (encProd (encProd encUnary encF2) encAuthChanSimState) authChanSubPort.query)
      (encProd authChanSubPort.reply encAuthChanSimState) := by
  have _ := computable_authChanClean hD
  have _ := computable_authRouted hD
  have _ := computable_sigRoutedNet
  have _ := computable_wireStepOut hD
  refine (by realize_ppt [authChanSubPort, authChanRawPort, WordPort.sum, encAuthChanSimState] :
      PTime (fun x : ((ℕ × F2) × AuthChanSimState) ×
          (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ) =>
        x.2.elim
          (fun rawQ =>
            let pc := x.1.2.1.clean D x.1.1.1
            rawQ.elim
              (fun aq =>
                let res := authRouted D.key x.1.1.2 aq pc.reg
                (.inl (.inl res.1), ({ pc with reg := res.2 }, x.1.2.2)))
              (fun wq =>
                let res := wireStepOut D x.1.1.1 x.1.1.2 wq (pc, x.1.2.2)
                (.inl (.inr res.1), res.2)))
          (fun sq =>
            let res := sigRoutedNet x.1.1.2 sq x.1.2.2
            (.inr res.1, (x.1.2.1, res.2))))
        (encProd (encProd (encProd encUnary encF2) encAuthChanSimState) authChanSubPort.query)
        (encProd authChanSubPort.reply encAuthChanSimState)).of_enc_eq
      fun ⟨⟨⟨κ, C⟩, ⟨p, e⟩⟩, q⟩ => by
    rcases q with (_ | _) | _ <;> rfl

private theorem computable_authLeaked :
    PTime authLeaked authIdealNetPort.reply encOB := by
  unfold authIdealNetPort WordPort.sum
  refine (by realize_ppt : PTime (Sum.elim (fun _ => none) id)
      (WordPort.sum authPartyPort authBack).reply encOB).of_enc_eq fun r => ?_
  cases r <;> rfl

private theorem isOraclePPTOn_authChanFlush :
    IsOraclePPTOn (Operation := Unit) (encProd encP encAuthChanSimState) encUnit
      (fun x => ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) x.1.replyBound
        (queryNetAll (authChanFlush x.1.corrupted x.2))) := by
  have _ : PTime (fun w : List Bool => (Sum.inl ((0 : Fin 2), AuthInput.send w) :
      RoutedNetQ 2 AuthInput AuthBackdoor)) encBits authIdealNetPort.query := by
    have _ : PTime AuthInput.send encBits authIn.query :=
      (ComputableInPolyTime.optionSome encBits).of_enc_eq fun _ => rfl
    unfold authIdealNetPort authPartyPort WordPort.party WordPort.sum
    realize_ppt
  let callU (p : PPTParam 2) (q : RoutedNetQ 2 AuthInput AuthBackdoor) :=
    (fun _ => ()) <$> ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) p.replyBound
      (queryNet q)
  have _ : IsOraclePPTOn (Operation := Unit) (encProd encP authIdealNetPort.query) encUnit
      (fun a => callU a.1 a.2) :=
    (authIdealNetPort.isOraclePPTOn_netCall (by realize_ppt) (by realize_ppt)).map (by realize_ppt)
  refine (by realize_ppt [authIdealNetPort, WordPort.sum, encAuthChanSimState] :
      IsOraclePPTOn (encProd encP encAuthChanSimState) encUnit fun x =>
        x.2.1.latched.elim (pure ()) fun m =>
          if (1 : Fin 2) ∈ x.1.corrupted then pure ()
          else if (0 : Fin 2) ∈ x.1.corrupted then do
            let _ ← callU x.1 (.inl (0, .send m))
            callU x.1 (.inr .release)
          else callU x.1 (.inr .release)).of_eq fun ⟨p, ⟨s, e⟩⟩ => ?_
  dsimp only [authChanFlush]
  cases s.latched with
  | none => rfl
  | some m =>
    by_cases h1 : (1 : Fin 2) ∈ p.corrupted
    · simp only [Option.elim_some, h1, ↓reduceIte]; rfl
    · by_cases h0 : (0 : Fin 2) ∈ p.corrupted
      · simp only [Option.elim_some, h1, h0, ↓reduceIte, callU, queryNetAll, List.foldlM_cons,
          List.foldlM_nil, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_pure, pure_bind, Function.comp_def, map_eq_bind_pure_comp,
          bind_assoc]
      · simp only [Option.elim_some, h1, h0, ↓reduceIte, callU, queryNetAll, List.foldlM_cons,
          List.foldlM_nil, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_pure, Function.comp_def, map_eq_bind_pure_comp, bind_pure]

private theorem isPPTOn_authChannelSim_init (D : AuthChanDomains) :
    IsPPTOn encP encBits
      (fun p => authChanSimCodec.enc <$> (authChannelSim D p.secParam p.corrupted).init) := by
  have hinit : PTime (fun p : PPTParam 2 => encAuthChanSimState
      ({ reg := { secParam := p.secParam } },
        { signerCorrupt := decide ((0 : Fin 2) ∈ p.corrupted) }))
      encP encBits := by
    realize_ppt [encAuthChanSimState]
  exact hinit.isPPTOn.congr fun p => by
    simp only [authChannelSim, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]

private theorem isOraclePPTOn_authChannelSim_handle {D : AuthChanDomains} (hD : D.Efficient) :
    IsOraclePPTOn (encHandlerCall encP (encFinite Unit) encBits) (encProd encBits encBits)
      (fun x => wordHandle (authChannelSim D) (WordInterface.net authIdealNetPort)
        (WordInterface.net authChannelRealNetPort) (fun _ _ => authChanSimCodec)
        x.1 x.2.1 x.2.2) := by
  have _ := computable_authLeaked
  have _ := computable_authChanObserve hD
  have _ := computable_authChanStep hD
  have _ := isOraclePPTOn_authChanFlush
  have _ : PTime authChanSimCodec.decode encBits encAuthChanSimState :=
    authChanSimStateDecoder.computableInPolyTime.of_enc_eq fun _ => rfl
  have _ : PTime authChanSimCodec.enc encAuthChanSimState encBits := .of_eq fun _ => rfl
  have hcall : IsOraclePPTOn (Operation := Unit) encP authIdealNetPort.reply
      (fun p => ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) p.replyBound
        (queryNet (.inr .leak))) :=
    authIdealNetPort.isOraclePPTOn_netCall (by
      unfold authIdealNetPort authBack WordPort.sum WordPort.ofDecoder
      realize_ppt) (by realize_ppt)
  have _ : PTime (fun w : List Bool => authChannelRealNetPort.queryDecoder.decode w)
      encBits (encSum authPartyPort.query authChanSubPort.query) :=
    authChannelRealNetPort.queryDecoder.computableInPolyTime.of_enc_eq fun _ => rfl
  refine (by realize_ppt [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum,
        encHandlerCall] :
      IsOraclePPTOn (encHandlerCall encP (encFinite Unit) encBits) (encProd encBits encBits)
        fun x =>
          let s := authChanSimCodec.decode x.2.2
          (authChannelRealNetPort.queryDecoder.decode x.2.1.2).elim
            (fun _ => pure (authChannelRealNetPort.reply (.inl none), authChanSimCodec.enc s))
            (fun a => do
              let w ← authLeaked <$> ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort)
                x.1.replyBound (queryNet (.inr .leak))
              let y := authChanStep D x.1.secParam x.1.corrupted a
                (authChanObserve D x.1.secParam x.1.corrupted w s)
              let _ ← ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) x.1.replyBound
                (queryNetAll (authChanFlush x.1.corrupted y.2))
              pure (authChannelRealNetPort.reply (.inr y.1),
                authChanSimCodec.enc y.2))).of_eq fun ⟨p, ⟨_, req⟩, sw⟩ => ?_
  dsimp only [wordHandle, WordInterface.net, authChannelSim]
  cases hq : authChannelRealNetPort.queryDecoder.decode req with
  | inl i =>
    simp only [Sum.elim_inl]
    rfl
  | inr a =>
    dsimp only [ProbOracleComp.lowerWith, StateT.run]
    simp only [Sum.elim_inr, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_pure, map_bind, map_pure]
    rfl

end PolyTimeHelpers

/-! ### Encoded state-growth and reply-length bounds -/

section LengthBounds

private def optBitsLen : Option (List Bool) → ℕ
  | none => 0
  | some w => w.length + 1

private theorem length_encSilentOption_bits (o : Option (List Bool)) :
    (encSilentOption encBits o).length = optBitsLen o := by
  cases o <;> rfl

private theorem length_encAuthChanSimState (p : AuthChanState) (e : SigState) :
    (encAuthChanSimState (p, e)).length =
      2 * (encAuthChanState p).length + (encSigState e).length + 1 := by
  enc_len [encAuthChanSimState]

private def AuthChanStateBounded (κ B : ℕ) (p : AuthChanState) : Prop :=
  p.reg.secParam = κ ∧
    (∀ pk, p.reg.slot.msg = some pk → pk.length ≤ B) ∧
    (∀ m, p.pending = some m → m.length ≤ B) ∧
    (∀ m σ, p.wire = some (m, σ) → m.length ≤ B ∧ σ.length ≤ B) ∧
    (∀ m, p.candidate = some m → m.length ≤ B) ∧
    (∀ m, p.latched = some m → m.length ≤ B)

private theorem authChanStateBounded_clean {D : AuthChanDomains} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (κ : ℕ) (p : AuthChanState) :
    AuthChanStateBounded κ (ℓ.eval κ) (p.clean D κ) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro pk hpk
    dsimp only [AuthChanState.clean] at hpk
    split_ifs at hpk with hk
    rw [hpk] at hk
    exact hℓ κ pk (.inr (.inl hk))
  · intro m hm
    obtain ⟨_, hdom⟩ := Option.filter_eq_some_iff.mp hm
    exact hℓ κ m (.inl hdom)
  · intro m σ hw
    obtain ⟨-, hdom⟩ := Option.filter_eq_some_iff.mp hw
    obtain ⟨hm, hs⟩ := Bool.and_eq_true _ _ |>.mp hdom
    exact ⟨hℓ κ m (.inl hm), hℓ κ σ (.inr (.inr hs))⟩
  · intro m hm
    obtain ⟨_, hdom⟩ := Option.filter_eq_some_iff.mp hm
    exact hℓ κ m (.inl hdom)
  · intro m hm
    obtain ⟨_, hdom⟩ := Option.filter_eq_some_iff.mp hm
    exact hℓ κ m (.inl hdom)

private theorem length_encAuthChanState_of_bounded {κ B : ℕ} {p : AuthChanState}
    (hp : AuthChanStateBounded κ B p) :
    (encAuthChanState p).length ≤ 4 * κ + 15 * B + 26 := by
  obtain ⟨hsec, hreg, hpend, hwire, hcand, hlatch⟩ := hp
  have optLe : ∀ {o : Option (List Bool)}, (∀ w, o = some w → w.length ≤ B) →
      optBitsLen o ≤ B + 1 := fun {o} ho => by
    cases o with
    | none => exact Nat.zero_le _
    | some w => exact Nat.succ_le_succ (ho w rfl)
  have h1 := optLe hreg
  have h2 := optLe hpend
  have h3 : (encSilentOption encWirePair p.wire).length ≤ 3 * B + 2 := by
    cases hw : p.wire with
    | none => exact Nat.zero_le _
    | some w =>
      obtain ⟨hL, hR⟩ := hwire w.1 w.2 hw
      have hwlen : (encSilentOption encWirePair (some w)).length =
          2 * w.1.length + w.2.length + 2 := by
        enc_len [encWirePair]
      omega
  have h4 := optLe hcand
  have h5 := optLe hlatch
  rw [length_encAuthChanState, length_encAuthState, hsec,
    length_encSilentOption_bits, length_encSilentOption_bits,
    length_encSilentOption_bits, length_encSilentOption_bits]
  omega

private theorem length_encSigState_fsigPoll_le (i : Fin 2) (q : SigInput)
    (hq : sigInputWordSize q = 0) (e : SigState) :
    (encSigState (fsigOnInput i q e).2).length ≤ (encSigState e).length + 12 := by
  have hs := length_encSigState_fsigOnInput_le i q e
  rw [hq] at hs
  omega

private theorem authChanObserve_bounds {D : AuthChanDomains} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (κ : ℕ) (C : F2) (w : Option (List Bool)) (p : AuthChanState) (e : SigState) :
    let res := authChanObserve D κ C w (p, e)
    AuthChanStateBounded κ (ℓ.eval κ) res.1 ∧
      (encSigState res.2).length ≤ (encSigState e).length + 12 := by
  have hclean := authChanStateBounded_clean hℓ κ p
  cases w with
  | none => exact ⟨hclean, Nat.le_add_right _ _⟩
  | some m =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [authChanObserve, h0, ↓reduceIte]
      exact ⟨hclean, Nat.le_add_right _ _⟩
    · simp only [authChanObserve, h0, ↓reduceIte, authChanSend_send_eq]
      split_ifs with hfresh
      · obtain ⟨-, hdm⟩ := Bool.and_eq_true _ _ |>.mp hfresh
        refine ⟨⟨hclean.1, hclean.2.1, fun m' hm' => ?_, hclean.2.2.2⟩, ?_⟩
        · obtain rfl := Option.some.inj hm'
          exact hℓ κ m (.inl hdm)
        · exact length_encSigState_fsigPoll_le 0 .keyGen rfl e
      · exact ⟨hclean, Nat.le_add_right _ _⟩

private theorem length_deliver_le_realQuery (m σ : List Bool) :
    m.length + σ.length ≤
      (authChannelRealNetPort.query (.inr (.inl (.inr (.deliver m σ))))).length := by
  enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum,
    authChanRawPort, authWirePort, WordPort.ofDecoder, AuthWireQ.equivSum,
    Equiv.coe_fn_mk, Equiv.coe_toEmbedding, Function.Embedding.trans_apply, encWirePair]

private theorem length_sigQuery_le_realQuery (b : RoutedNetQ 2 SigInput SigBackQ) :
    (sigIdealNetPort.query b).length ≤
      (authChannelRealNetPort.query (.inr (.inr b))).length := by
  enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum]

private theorem length_authRouted_reply_le {B : ℕ} (D : AuthChanDomains) (C : F2)
    (q : RoutedNetQ 2 AuthInput AuthBackdoor) (r : AuthState)
    (hr : ∀ pk, r.slot.msg = some pk → pk.length ≤ B) :
    (authIdealNetPort.reply (authRouted D.key C q r).1).length ≤ B + 4 := by
  rcases q with ⟨i, x⟩ | b
  · cases x with
    | send w =>
      by_cases hi : i ∈ C <;>
        enc_len [authRouted, routedPure_inl, hi, ↓reduceIte, AuthState.input, authIdealNetPort,
          WordPort.sum, WordPort.party, authIn]
    | recv =>
      by_cases hi : i ∈ C
      · simp only [authRouted, routedPure_inl, hi, ↓reduceIte, AuthState.input, AuthSlot.read]
        by_cases hi1 : i = 1
        · simp only [hi1, ↓reduceIte]
          split_ifs
          · cases hm : r.slot.msg with
            | none => enc_len [authIdealNetPort, WordPort.sum, WordPort.party, authIn]
            | some pk =>
              have hpk := hr pk hm
              enc_len [authIdealNetPort, WordPort.sum, WordPort.party, authIn]
          · enc_len [authIdealNetPort, WordPort.sum, WordPort.party, authIn]
        · enc_len [hi1, ↓reduceIte, authIdealNetPort, WordPort.sum, WordPort.party, authIn]
      · enc_len [authRouted, routedPure_inl, hi, ↓reduceIte, authIdealNetPort, WordPort.sum,
          WordPort.party, authIn]
  · cases b with
    | release =>
      enc_len [authRouted, routedPure_inr, AuthState.backdoor, authIdealNetPort, WordPort.sum,
        authBack, WordPort.ofDecoder]
    | leak =>
      cases hm : r.slot.msg with
      | none =>
        enc_len [authRouted, routedPure_inr, AuthState.backdoor, hm, authIdealNetPort,
          WordPort.sum, authBack, WordPort.ofDecoder]
      | some pk =>
        have hpk := hr pk hm
        enc_len [authRouted, routedPure_inr, AuthState.backdoor, hm, authIdealNetPort,
          WordPort.sum, authBack, WordPort.ofDecoder]

private theorem wireDeliverB_bounds {D : AuthChanDomains} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {C : F2} {p : AuthChanState} {e : SigState} (m σ : List Bool)
    (hp : AuthChanStateBounded κ (ℓ.eval κ) p) :
    let res := wireDeliverB D κ C p e m σ
    AuthChanStateBounded κ (ℓ.eval κ) res.1 ∧
      (encSigState res.2).length ≤ (encSigState e).length +
        8 * ℓ.eval κ +
        8 * (authChannelRealNetPort.query (.inr (.inl (.inr (.deliver m σ))))).length + 24 := by
  have hp0 := hp
  obtain ⟨hsec, hreg, hpend, hwire, hcand, hlatch⟩ := hp
  dsimp only [wireDeliverB]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [h1, ↓reduceIte]; exact ⟨hp0, by omega⟩
  · simp only [h1, ↓reduceIte]
    cases hr : p.reg.slot.read with
    | none => dsimp only; exact ⟨hp0, by omega⟩
    | some pk =>
      dsimp only
      split_ifs with hc
      · obtain ⟨_, hdm⟩ := Bool.and_eq_true _ _ |>.mp hc
        have hpk : pk.length ≤ ℓ.eval κ := by
          dsimp only [AuthSlot.read] at hr
          split_ifs at hr
          exact hreg pk hr
        have hs := length_encSigState_fsigOnInput_le 1 (.verify pk m σ) e
        have hsz : sigInputWordSize (.verify pk m σ) = pk.length + m.length + σ.length := rfl
        have hq := length_deliver_le_realQuery m σ
        refine ⟨⟨hsec, hreg, hpend, hwire, fun m' hm' => ?_, hlatch⟩, by dsimp only; omega⟩
        obtain rfl := Option.some.inj hm'
        exact hℓ κ m (.inl hdm)
      · exact ⟨hp0, by dsimp only; omega⟩

private theorem wireTickSenderB_bounds {D : AuthChanDomains} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    {κ : ℕ} {C : F2} {p : AuthChanState} {e : SigState}
    (hp : AuthChanStateBounded κ (ℓ.eval κ) p) :
    let res := wireTickSenderB D κ C p e
    AuthChanStateBounded κ (ℓ.eval κ) res.1 ∧
      (encSigState res.2).length ≤ (encSigState e).length + 8 * ℓ.eval κ + 24 := by
  have hp0 := hp
  obtain ⟨hsec, hreg, hpend, hwire, hcand, hlatch⟩ := hp
  dsimp only [wireTickSenderB]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]; exact ⟨hp0, by omega⟩
  · simp only [h0, ↓reduceIte]
    cases hpm : p.pending with
    | none => dsimp only; exact ⟨hp0, by omega⟩
    | some m =>
      dsimp only
      have hm := hpend m hpm
      split_ifs
      · have hs := length_encSigState_fsigPoll_le 0 .pollSign rfl e
        cases hsig : sigSigOf (fsigOnInput 0 .pollSign e).1 with
        | none => dsimp only; exact ⟨hp0, by omega⟩
        | some σ =>
          dsimp only
          by_cases hds : D.sig κ σ <;> simp only [hds, ↓reduceIte]
          · refine ⟨⟨hsec, hreg, fun m' hm' => ?_, fun m' σ' hw' => ?_, hcand, hlatch⟩,
              by omega⟩
            · obtain rfl := Option.some.inj hm'
              exact hm
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hw')
              exact ⟨hm, hℓ κ σ (.inr (.inr hds))⟩
          · exact ⟨hp0, by omega⟩
      · exact ⟨hp0, by change (encSigState e).length ≤ _; omega⟩
      · have hs1 := length_encSigState_fsigPoll_le 0 .pollKey rfl e
        have hs2 := length_encSigState_fsigOnInput_le 0 (.sign m) (fsigOnInput 0 .pollKey e).2
        have hsz2 : sigInputWordSize (.sign m) = m.length := rfl
        cases hpk : sigKeyOf (fsigOnInput 0 .pollKey e).1 with
        | none => dsimp only; exact ⟨hp0, by omega⟩
        | some pk =>
          dsimp only
          have hrf := AuthState.input_facts D.key 0 (.send pk) p.reg
          refine ⟨⟨hrf.1.trans hsec, fun pk' hpk' => ?_, hpend, hwire, hcand, hlatch⟩, by omega⟩
          rcases hrf.2.2.2 pk' hpk' with hprev | hnew
          · exact hreg pk' hprev
          · rw [hsec] at hnew
            exact hℓ κ pk' (.inr (.inl hnew.2.2))

private theorem wireTickReceiverB_bounds {B : ℕ} {C : F2} {p : AuthChanState} {e : SigState}
    {κ : ℕ} (hp : AuthChanStateBounded κ B p) :
    let res := wireTickReceiverB C p e
    AuthChanStateBounded κ B res.1 ∧
      (encSigState res.2).length ≤ (encSigState e).length + 12 := by
  dsimp only [wireTickReceiverB]
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
  · exact ⟨hp, Nat.le_add_right _ _⟩
  · cases hcm : p.candidate with
    | none => exact ⟨hp, Nat.le_add_right _ _⟩
    | some m =>
      by_cases hlat : p.latched.isNone <;> simp only [hlat, ↓reduceIte]
      · have hpol := length_encSigState_fsigPoll_le 1 .pollVerify rfl e
        cases hver : sigVerOf (fsigOnInput 1 .pollVerify e).1 with
        | none => dsimp only; exact ⟨hp, hpol⟩
        | some b =>
          cases b <;> dsimp only
          · exact ⟨⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, (fun _ h => by cases h),
              hp.2.2.2.2.2⟩, hpol⟩
          · exact ⟨⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, (fun _ h => by cases h),
              fun _ hm => Option.some.inj hm ▸ hp.2.2.2.2.1 m hcm⟩, hpol⟩
      · exact ⟨hp, Nat.le_add_right _ _⟩

private theorem authChanStep_wire_bounds {D : AuthChanDomains} {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (κ : ℕ) (C : F2) (w : AuthWireQ) (p : AuthChanState) (e : SigState)
    (hp : AuthChanStateBounded κ (ℓ.eval κ) p) :
    let res := authWireStep D κ C w (p, e)
    AuthChanStateBounded κ (ℓ.eval κ) res.1 ∧
      (encSigState res.2).length ≤ (encSigState e).length +
        8 * ℓ.eval κ +
        8 * (authChannelRealNetPort.query (.inr (.inl (.inr w)))).length + 24 := by
  dsimp only
  rw [authWireStep_eq]
  cases w with
  | read =>
    simp only [AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inl]
    exact ⟨hp, by omega⟩
  | deliver m σ =>
    simp only [AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
    exact wireDeliverB_bounds hℓ m σ hp
  | tickSender =>
    simp only [AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
    have h := wireTickSenderB_bounds hℓ (C := C) (e := e) hp
    exact ⟨h.1, by omega⟩
  | tickReceiver =>
    simp only [AuthWireQ.equivSum, Equiv.coe_fn_mk, Sum.elim_inr]
    have h := wireTickReceiverB_bounds (C := C) (e := e) hp
    exact ⟨h.1, by omega⟩

private theorem authChanSim_step_auth_bounds (D : AuthChanDomains) {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (κ : ℕ) (C : F2) (aq : RoutedNetQ 2 AuthInput AuthBackdoor)
    (s₀ s₁ : AuthChanSimState)
    (_hpb : AuthChanStateBounded κ (ℓ.eval κ) s₁.1)
    (he : (encSigState s₁.2).length ≤ (encSigState s₀.2).length + 12) :
    let K := 8 * κ + 38 * ℓ.eval κ + 89
    let y := authChanStep D κ C (.inl (.inl aq)) s₁
    (authChannelRealNetPort.reply (.inr y.1)).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inl (.inl aq)))).length + 1) ∧
      (encAuthChanSimState y.2).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inl (.inl aq)))).length + 1) := by
  intro K
  have hcl := authChanStateBounded_clean hℓ κ s₁.1
  have hrf := authRouted_facts D.key C aq (s₁.1.clean D κ).reg
  have hpb2 : AuthChanStateBounded κ (ℓ.eval κ)
      ({ s₁.1.clean D κ with reg := (authRouted D.key C aq (s₁.1.clean D κ).reg).2 }) := by
    refine ⟨hrf.1.trans hcl.1, fun pk hpk => ?_, hcl.2.2.1, hcl.2.2.2.1,
      hcl.2.2.2.2.1, hcl.2.2.2.2.2⟩
    rcases hrf.2.2.2 pk hpk with hprev | hnew
    · exact hcl.2.1 pk hprev
    · rw [hcl.1] at hnew
      exact hℓ κ pk (.inr (.inl hnew))
  have hpLen := length_encAuthChanState_of_bounded hpb2
  have hrep := length_authRouted_reply_le D C aq (s₁.1.clean D κ).reg hcl.2.1
  have hrepL : (authChannelRealNetPort.reply (.inr (.inl (.inl
      (authRouted D.key C aq (s₁.1.clean D κ).reg).1)))).length ≤ ℓ.eval κ + 7 := by
    enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum, authChanRawPort]
  have hKm : K ≤ K * ((authChannelRealNetPort.query (.inr (.inl (.inl aq)))).length + 1) :=
    Nat.le_mul_of_pos_right K (Nat.succ_pos _)
  rcases s₀ with ⟨ps, es⟩
  dsimp only [authChanStep] at *
  rw [length_encAuthChanSimState, length_encAuthChanSimState]
  exact ⟨by omega, by omega⟩

private theorem authChanSim_step_wire_bounds (D : AuthChanDomains) {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (κ : ℕ) (C : F2) (wq : AuthWireQ) (s₀ s₁ : AuthChanSimState)
    (he : (encSigState s₁.2).length ≤ (encSigState s₀.2).length + 12) :
    let K := 8 * κ + 38 * ℓ.eval κ + 89
    let y := authChanStep D κ C (.inl (.inr wq)) s₁
    (authChannelRealNetPort.reply (.inr y.1)).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inl (.inr wq)))).length + 1) ∧
      (encAuthChanSimState y.2).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inl (.inr wq)))).length + 1) := by
  intro K
  have hcl := authChanStateBounded_clean hℓ κ s₁.1
  have hwire := authChanStep_wire_bounds hℓ κ C wq (s₁.1.clean D κ) s₁.2 hcl
  have hpLen := length_encAuthChanState_of_bounded hwire.1
  have hrepL : (authChannelRealNetPort.reply (.inr (.inl (.inr
      ((s₁.1.clean D κ).wireReply wq))))).length ≤ 3 * ℓ.eval κ + 6 := by
    cases wq with
    | deliver _ _ | tickSender | tickReceiver =>
      enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum,
        authChanRawPort, authWirePort, WordPort.ofDecoder, AuthChanState.wireReply]
    | read =>
      cases hw : (s₁.1.clean D κ).wire with
      | none =>
        enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum,
          authChanRawPort, authWirePort, WordPort.ofDecoder, AuthChanState.wireReply, hw]
      | some pair =>
        obtain ⟨hm, hs⟩ := hcl.2.2.2.1 pair.1 pair.2 hw
        enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum,
          authChanRawPort, authWirePort, WordPort.ofDecoder, AuthChanState.wireReply, hw]
  have h8m : 8 * (authChannelRealNetPort.query (.inr (.inl (.inr wq)))).length ≤
      K * (authChannelRealNetPort.query (.inr (.inl (.inr wq)))).length :=
    Nat.mul_le_mul_right _ (by omega)
  rcases s₀ with ⟨ps, es⟩
  dsimp only [authChanStep] at *
  rw [length_encAuthChanSimState, length_encAuthChanSimState]
  simp only [Nat.mul_add, Nat.mul_one]
  exact ⟨by omega, by omega⟩

private theorem authChanSim_step_sig_bounds (D : AuthChanDomains) {ℓ : Polynomial ℕ}
    (κ : ℕ) (C : F2) (sq : RoutedNetQ 2 SigInput SigBackQ) (s₀ s₁ : AuthChanSimState)
    (hpb : AuthChanStateBounded κ (ℓ.eval κ) s₁.1)
    (he : (encSigState s₁.2).length ≤ (encSigState s₀.2).length + 12) :
    let K := 8 * κ + 38 * ℓ.eval κ + 89
    let y := authChanStep D κ C (.inr sq) s₁
    (authChannelRealNetPort.reply (.inr y.1)).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inr sq))).length + 1) ∧
      (encAuthChanSimState y.2).length ≤
        (encAuthChanSimState s₀).length +
          K * ((authChannelRealNetPort.query (.inr (.inr sq))).length + 1) := by
  intro K
  have hpLen := length_encAuthChanState_of_bounded hpb
  have hq := length_sigQuery_le_realQuery sq
  have h12m : 12 * (authChannelRealNetPort.query (.inr (.inr sq))).length ≤
      K * (authChannelRealNetPort.query (.inr (.inr sq))).length :=
    Nat.mul_le_mul_right _ (by omega)
  rcases s₀ with ⟨ps, es⟩
  dsimp only [authChanStep] at *
  rcases sq with ⟨i, x⟩ | b
  · rw [sigRoutedNet_inl]
    split_ifs with hi
    · have hsR := length_reply_fsigOnInput_le i x s₁.2
      have hsE := length_encSigState_fsigOnInput_le i x s₁.2
      have hxs := sigInputWordSize_le_query x
      have hxi : (sigIOPort.query x).length ≤ (sigIdealNetPort.query (.inl (i, x))).length := by
        enc_len [sigIdealNetPort, WordPort.sum, sigPartyPort, WordPort.party]
      have hrepL : (authChannelRealNetPort.reply (.inr (.inr
          (.inl (fsigOnInput i x s₁.2).1)))).length ≤ (encSigState s₁.2).length + 3 := by
        enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum, sigIdealNetPort]
      rw [length_encAuthChanSimState, length_encAuthChanSimState]
      simp only [Nat.mul_add, Nat.mul_one]
      exact ⟨by omega, by omega⟩
    · have hrepL :
          (authChannelRealNetPort.reply (.inr (.inr (.inl (none : Option SigOutput))))).length =
            3 := rfl
      have hKm : K ≤ K * ((authChannelRealNetPort.query (.inr (.inr (.inl (i, x))))).length + 1) :=
        Nat.le_mul_of_pos_right K (Nat.succ_pos _)
      rw [length_encAuthChanSimState, length_encAuthChanSimState]
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  · rw [sigRoutedNet_inr]
    have hsR := length_reply_fsigOnBackdoor_le b s₁.2
    have hsE := length_encSigState_fsigOnBackdoor_le b s₁.2
    have hqb : (sigBackPort.query b).length ≤ (sigIdealNetPort.query (.inr b)).length := by
      enc_len [sigIdealNetPort, WordPort.sum]
    have hrepL :
        (authChannelRealNetPort.reply (.inr (.inr (.inr (fsigOnBackdoor b s₁.2).1)))).length ≤
          (encSigState s₁.2).length + 3 := by
      enc_len [authChannelRealNetPort, Computational.outerNetPort, WordPort.sum, sigIdealNetPort]
    rw [length_encAuthChanSimState, length_encAuthChanSimState]
    simp only [Nat.mul_add, Nat.mul_one]
    exact ⟨by omega, by omega⟩

private theorem authChannelSim_step_bounds (D : AuthChanDomains) {ℓ : Polynomial ℕ}
    (hℓ : ∀ κ w, D.msg κ w ∨ D.key κ w ∨ D.sig κ w → w.length ≤ ℓ.eval κ)
    (p : PPTParam 2) (q : AuthChanRealQ) (s : AuthChanSimState)
    (y : AuthChanRealR × AuthChanSimState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort)
      p.replyBound (((authChannelSim D p.secParam p.corrupted).handle q).run s))) :
    let K := 8 * p.secParam + 38 * ℓ.eval p.secParam + 89
    (authChannelRealNetPort.reply y.1).length ≤
        (encAuthChanSimState s).length + K * ((authChannelRealNetPort.query q).length + 1) ∧
      (encAuthChanSimState y.2).length ≤
        (encAuthChanSimState s).length + K * ((authChannelRealNetPort.query q).length + 1) := by
  intro K
  rcases q with i | a
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hy
    have hrepL : (authChannelRealNetPort.reply (.inl (none : Option (List Bool)))).length = 1 := rfl
    have hKm : 1 ≤ K * ((authChannelRealNetPort.query (.inl i)).length + 1) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right K (Nat.succ_pos _))
    dsimp only
    omega
  · simp only [authChannelSim, StateT.run, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_map, ProbOracleComp.simulate_pure] at hy
    supp_cases hy with ⟨w, -, -, -, rfl⟩
    obtain ⟨hpb1, he1⟩ := authChanObserve_bounds hℓ p.secParam p.corrupted w s.1 s.2
    rcases a with (aq | wq) | sq
    · exact authChanSim_step_auth_bounds D hℓ p.secParam p.corrupted aq s _ hpb1 he1
    · exact authChanSim_step_wire_bounds D hℓ p.secParam p.corrupted wq s _ he1
    · exact authChanSim_step_sig_bounds D p.secParam p.corrupted sq s _ hpb1 he1

end LengthBounds

/-! ### Simulator certificates -/

private theorem polyBounded_authChannelSim_rate (ℓ : Polynomial ℕ) :
    PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => 8 * p.secParam + 38 * ℓ.eval p.secParam + 89) := by
  have hell : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length)
      (fun p => ℓ.eval p.secParam) :=
    PolyBounded.of_polynomiallyBounded_comp (Cslib.PolynomiallyBounded.polynomial_eval ℓ)
      (by growth_poly)
  growth_poly [hell]

/-- Library construction (no cited definition): uniform strict polynomial-time certificate of the
simulator `authChannelSim D` between `authIdealNetPort` and `authChannelRealNetPort`, under
`AuthChanDomains.Efficient D` (#1212, #5293, #8377). Uses `authChanSimStateDecoder` from
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAuthChannel/Ports.lean`. -/
noncomputable def authChannelSimCertificate (D : AuthChanDomains) (hD : D.Efficient) :
    PPTCertificate (authChannelSim D)
      (WordInterface.net authIdealNetPort) (WordInterface.net authChannelRealNetPort) :=
  let ℓ := Classical.choose hD.dom_length
  let rate (p : PPTParam 2) := 8 * p.secParam + 38 * ℓ.eval p.secParam + 89
  let qlen (w : List Bool) :=
    (authChannelRealNetPort.query (authChannelRealNetPort.queryDecoder.decode w)).length + 1
  have hrate : PolyBounded (fun p : PPTParam 2 => (encPPTParam 2 p).length) rate :=
    polyBounded_authChannelSim_rate ℓ
  have hqlen : PolyBounded List.length qlen :=
    authChannelRealNetPort.queryDecoder.computableInPolyTime.encoding_comp.polyBounded_length.add
      (.const 1)
  { codec _ _ := authChanSimCodec
    init := isPPTOn_authChannelSim_init D
    handle := isOraclePPTOn_authChannelSim_handle hD
    normalize := WordCodec.computable_normalize_ofDecoder authChanSimStateDecoder
    growth p w := rate p * qlen w
    growth_poly := (hrate.comp (by growth_poly)).mul (hqlen.comp (by growth_poly))
    preserve p req s result hresult := by
      unfold wordHandle at hresult
      dsimp only at hresult
      obtain ⟨y, hy0, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
      let s₀ : AuthChanSimState := s
      have hy : y ∈ OracleComp.support
          (ProbOracleComp.lowerWith (WordInterface.net authIdealNetPort) p.replyBound
            (((authChannelSim D p.secParam p.corrupted).handle
              (authChannelRealNetPort.queryDecoder.decode req.2)).run s₀)) :=
        (authChanSimCodec.decode_enc s₀) ▸ hy0
      exact (authChannelSim_step_bounds D (Classical.choose_spec hD.dom_length) p
        (authChannelRealNetPort.queryDecoder.decode req.2) s₀ y hy).2 }

/-- Library infrastructure (no cited result): `authChannelSim D` is uniform strict PPT over
`authIdealNetPort` and `authChannelRealNetPort` under `AuthChanDomains.Efficient D` (#1212, #5293,
#8377). -/
theorem isPPT_authChannelSim (D : AuthChanDomains) (hD : D.Efficient) :
    (authChannelSim D).IsPPT authIdealNetPort authChannelRealNetPort :=
  ⟨authChannelSimCertificate D hD⟩

/-- Library infrastructure (no cited result): composing `authChannelSim D` with any
`SteadyAdversaryAdmissible authChannelRealNetPort control` adversary `A` yields a uniform strict-PPT
ideal adversary `compSim (authChannelSim D) A` over `authIdealNetPort` and `control` via
`PPTCertificate.isPPT_comp_of_steady` (#1212, #5293, #8377). -/
theorem isPPT_compSim_authChannelSim (D : AuthChanDomains) (hD : D.Efficient) {Q R : Type}
    {control : WordPort Q R}
    {A : ExecAdversary 2 AuthInput (List Bool)
      (AuthChanNetQ ⊕ RoutedNetQ 2 SigInput SigBackQ)
      (AuthChanNetR ⊕ RoutedNetR SigOutput SigBackR) Q R}
    (hA : SteadyAdversaryAdmissible authChannelRealNetPort control A) :
    (compSim (authChannelSim D) A).IsPPT authIdealNetPort control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  obtain ⟨ℓ, hℓ⟩ := hD.dom_length
  obtain ⟨c, d, hcd⟩ := (polyBounded_authChannelSim_rate ℓ).exists_le
  let K (p : PPTParam 2) := c * ((encPPTParam 2 p).length + 1) ^ d
  have hK : ComputableInPolyTime K (encPPTParam 2) encUnary := by polytime
  refine a.isPPT_comp_of_steady (authChannelSimCertificate D hD) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) K hK fun p q s y hy => ?_
  have h := authChannelSim_step_bounds D hℓ p q s y hy
  have hmul := Nat.mul_le_mul_right ((authChannelRealNetPort.query q).length + 1) (hcd p)
  exact ⟨h.1.trans (Nat.add_le_add_left hmul _), h.2.trans (Nat.add_le_add_left hmul _)⟩

end Cslib.Crypto.Protocols.UC
