/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Shared strict-PPT adapter for `AuthState`-backed functionalities

This module proves `IdealFunctionality.isPPT_of_authAdapter`, a reusable uniform strict-PPT
certificate builder for two-party functionalities backed by `AuthState`, `AuthState.input`, and
`AuthState.backdoor` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`) through
`WordPort`s presenting party inputs as `Option (List Bool)` and backdoor queries as `Bool`.

Shared for `AuthSlot`-based functionalities such as `freg`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/KeyRegistration.lean`) in the uniform strict-PPT
word model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#5293, #8377); no equivalence to the
interactive Turing machine formulation of [Canetti2020] is claimed.

## Main results

* `Cslib.Crypto.Protocols.UC.IdealFunctionality.isPPT_of_authAdapter`: uniform strict-PPT
  certificate builder for any `AuthState`-backed functionality adapted to `AuthState.input` and
  `AuthState.backdoor`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: Section 3.2 (polynomial time) and
  the message authentication functionality. The word-port strict-PPT model here is a library
  construction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Private state encoding, transition computability, and growth bounds -/

private dec_structure encAuthChannelSlot authChannelSlotDecoder : AuthSlot where
  msg : (Decoder.option Decoder.bits),
  released : Decoder.bool

private dec_structure encAuthChannelState authChannelStateDecoder : AuthState where
  secParam : Decoder.unary,
  slot : authChannelSlotDecoder

private def authChannelStateCodec : WordCodec AuthState :=
  WordCodec.ofDecoder authChannelStateDecoder

private theorem length_encAuthChannelState (s : AuthState) :
    (encAuthChannelState s).length =
      2 * s.secParam + 2 * (encSilentOption encBits s.slot.msg).length + 3 := by
  simp only [encAuthChannelState_apply, encAuthChannelStateFields, encAuthChannelSlot_apply,
    encAuthChannelSlotFields, length_encProd, encUnary_apply, List.length_replicate,
    encBool_apply, List.length_cons, List.length_nil]
  omega

private theorem computable_authState_input {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool)
    {Q : Type} {encQ : Q ↪ List Bool}
    {toAuth : Q → AuthInput} {toOpt : Q → Option (List Bool)}
    (hto : ∀ q, toAuth q = Option.elim (toOpt q) .recv .send)
    (hopt : ComputableInPolyTime toOpt encQ (encSilentOption encBits)) :
    ComputableInPolyTime
      (fun x : (Fin 2 × Q) × AuthState => AuthState.input dom x.1.1 (toAuth x.1.2) x.2)
      (encProd (encProd (encFinEnum (Fin 2)) encQ) encAuthChannelState)
      (encProd (encSilentOption encBits) encAuthChannelState) := by
  let encIn := encProd (encProd (encFinEnum (Fin 2)) encQ) encAuthChannelState
  have hq : ComputableInPolyTime (fun x : (Fin 2 × Q) × AuthState => x.1) encIn
      (encProd (encFinEnum (Fin 2)) encQ) :=
    ComputableInPolyTime.fst (encProd (encFinEnum (Fin 2)) encQ) encAuthChannelState
  have hi : ComputableInPolyTime (fun x : (Fin 2 × Q) × AuthState => x.1.1) encIn
      (encFinEnum (Fin 2)) :=
    (ComputableInPolyTime.fst (encFinEnum (Fin 2)) encQ).comp hq
  have hx : ComputableInPolyTime (fun x : (Fin 2 × Q) × AuthState => toOpt x.1.2) encIn
      (encSilentOption encBits) :=
    hopt.comp ((ComputableInPolyTime.snd (encFinEnum (Fin 2)) encQ).comp hq)
  have hs : ComputableInPolyTime (fun x : (Fin 2 × Q) × AuthState => x.2) encIn
      encAuthChannelState :=
    ComputableInPolyTime.snd (encProd (encFinEnum (Fin 2)) encQ) encAuthChannelState
  have hvalid : ComputableInPolyTime
      (fun p : ((Fin 2 × Q) × AuthState) × List Bool => dom p.1.2.secParam p.2)
      (encProd encIn encBits) encBool :=
    hdom.comp ((encAuthChannelState_secParam_polyTime
      (hs.comp (ComputableInPolyTime.fst encIn encBits))).prod
      (ComputableInPolyTime.snd encIn encBits))
  have hrecv : ComputableInPolyTime
      (fun x : (Fin 2 × Q) × AuthState => AuthState.input dom x.1.1 .recv x.2) encIn
      (encProd (encSilentOption encBits) encAuthChannelState) := by
    simp only [AuthState.input, AuthSlot.read]; polytime
  have hsend : ComputableInPolyTime
      (fun p : ((Fin 2 × Q) × AuthState) × List Bool =>
        AuthState.input dom p.1.1.1 (.send p.2) p.1.2)
      (encProd encIn encBits) (encProd (encSilentOption encBits) encAuthChannelState) := by
    simp only [AuthState.input, AuthSlot.submit, ← Option.not_isSome]; polytime
  exact (hx.optionElimWithInput
    (body := fun x w => AuthState.input dom x.1.1 (.send w) x.2)
    hrecv hsend).of_enc_eq fun x => by
      rw [hto x.1.2]
      cases toOpt x.1.2 <;> rfl

private theorem computable_authState_backdoor {B : Type} {encB : B ↪ List Bool}
    {toBack : B → AuthBackdoor} {toBool : B → Bool}
    (hto : ∀ b, toBack b = if toBool b then .release else .leak)
    (hbool : ComputableInPolyTime toBool encB encBool) :
    ComputableInPolyTime
      (fun x : B × AuthState => AuthState.backdoor (toBack x.1) x.2)
      (encProd encB encAuthChannelState)
      (encProd (encSilentOption encBits) encAuthChannelState) := by
  let E := encProd encB encAuthChannelState
  have hq : ComputableInPolyTime (fun x : B × AuthState => toBool x.1) E encBool :=
    hbool.comp (ComputableInPolyTime.fst encB encAuthChannelState)
  have hrelease : ComputableInPolyTime
      (fun x : B × AuthState => AuthState.backdoor .release x.2) E
      (encProd (encSilentOption encBits) encAuthChannelState) := by
    simp only [AuthState.backdoor, AuthSlot.release]; polytime
  have hleak : ComputableInPolyTime
      (fun x : B × AuthState => AuthState.backdoor .leak x.2) E
      (encProd (encSilentOption encBits) encAuthChannelState) := by
    simp only [AuthState.backdoor]; polytime
  exact (hq.ite' hrelease hleak).of_enc_eq fun x => by
    rw [hto x.1]
    cases toBool x.1 <;> rfl

private theorem length_encAuthChannelState_input_le (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (x : AuthInput) (s : AuthState) :
    (encAuthChannelState (AuthState.input dom i x s).2).length ≤
      (encAuthChannelState s).length +
        2 * (match x with | .recv => 0 | .send w => w.length + 1) := by
  cases x with
  | recv => exact Nat.le_add_right _ _
  | send w =>
    simp only [AuthState.input, AuthSlot.submit]
    split_ifs
    · simp only [length_encAuthChannelState, encSilentOption_some, List.length_cons, encBits_apply]
      omega
    · exact Nat.le_add_right _ _
    · omega

private theorem length_encAuthChannelState_backdoor (q : AuthBackdoor) (s : AuthState) :
    (encAuthChannelState (AuthState.backdoor q s).2).length = (encAuthChannelState s).length := by
  cases q with
  | leak => rfl
  | release =>
    simp only [AuthState.backdoor, AuthSlot.release]
    split_ifs <;> simp only [length_encAuthChannelState]

/-! ### Reusable strict-PPT adapter -/

open Cslib.Probability in
/-- Uniform strict-PPT certificate for any two-party `AuthState`-backed functionality whose
transitions adapt to `AuthState.input` and `AuthState.backdoor` through `WordPort`s presenting
party inputs as `Option (List Bool)` and backdoor queries as `Bool`. -/
theorem IdealFunctionality.isPPT_of_authAdapter {In BackQ : Type}
    {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool)
    (ioPort : WordPort In (List Bool)) (backPort : WordPort BackQ (Option (List Bool)))
    (toAuth : In → AuthInput) (toOpt : In → Option (List Bool))
    (htoIn : ∀ q, toAuth q = Option.elim (toOpt q) .recv .send)
    (hopt : ComputableInPolyTime toOpt ioPort.query (encSilentOption encBits))
    (hlenIn : ∀ q w, toAuth q = .send w → w.length + 1 ≤ (ioPort.query q).length)
    (toBack : BackQ → AuthBackdoor) (toBool : BackQ → Bool)
    (htoBack : ∀ b, toBack b = if toBool b then .release else .leak)
    (hbool : ComputableInPolyTime toBool backPort.query encBool)
    (hrepIn : ioPort.reply = encBits)
    (hrepBack : backPort.reply = encSilentOption encBits) :
    ({ State := AuthState
       init := fun κ _ => pure { secParam := κ }
       onInput := fun i x s => pure (AuthState.input dom i (toAuth x) s)
       onBackdoor := fun q s => pure (AuthState.backdoor (toBack q) s) } :
      IdealFunctionality 2 In (List Bool) BackQ (Option (List Bool))).IsPPT
      (WordPort.party ioPort) backPort := by
  let partyPort := WordPort.party (n := 2) ioPort
  let F : IdealFunctionality 2 In (List Bool) BackQ (Option (List Bool)) :=
    { State := AuthState
      init := fun κ _ => pure { secParam := κ }
      onInput := fun i x s => pure (AuthState.input dom i (toAuth x) s)
      onBackdoor := fun q s => pure (AuthState.backdoor (toBack q) s) }
  have hdec := authChannelStateDecoder.computableInPolyTime
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => ({ secParam := p.1 } : AuthState))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encAuthChannelState := by polytime
  have hin : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (fun r : Option (List Bool) × AuthState =>
          (partyPort.reply r.1, encAuthChannelState r.2))
          (AuthState.input dom (partyPort.queryDecoder.decode p.1).1
            (toAuth (partyPort.queryDecoder.decode p.1).2)
            (authChannelStateDecoder.decode p.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    ((computable_authState_input hdom htoIn hopt).comp
      ((partyPort.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst encBits encBits)).prod
        (hdec.comp (ComputableInPolyTime.snd encBits encBits)))).of_enc_eq fun _ => by
      simp only [partyPort, WordPort.party, hrepIn]; rfl
  have hback : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (fun r : Option (List Bool) × AuthState =>
          (backPort.reply r.1, encAuthChannelState r.2))
          (AuthState.backdoor (toBack (backPort.queryDecoder.decode p.1))
            (authChannelStateDecoder.decode p.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    ((computable_authState_backdoor htoBack hbool).comp
      ((backPort.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst encBits encBits)).prod
        (hdec.comp (ComputableInPolyTime.snd encBits encBits)))).of_enc_eq fun _ => by
      simp only [hrepBack]; rfl
  refine ⟨{
    stateCodec := authChannelStateCodec
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := hin.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, authChannelStateCodec, StateT.run, map_pure]; rfl
    onBackdoor := hback.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, authChannelStateCodec, StateT.run, map_pure]
    normalize := hdec.encoding_comp
    growth := fun req => 2 * ((partyPort.query (partyPort.queryDecoder.decode req)).length + 1)
    growth_poly := (PolyBounded.const 2).mul
      (partyPort.queryDecoder.computableInPolyTime.polyBounded_length.add
        (PolyBounded.const 1))
    preserve_onInput := fun req (s : AuthState) (result : Option (List Bool) × AuthState) hres => by
      change result ∈ (PMF.pure (AuthState.input dom _ (toAuth _) s)).support at hres
      rw [PMF.mem_support_pure_iff] at hres; subst hres
      change (encAuthChannelState _).length ≤ (encAuthChannelState s).length + _
      refine (length_encAuthChannelState_input_le dom _ _ s).trans ?_
      cases hq : toAuth (partyPort.queryDecoder.decode req).2 with
      | recv => dsimp only; omega
      | send w =>
        have hlen : w.length + 2 ≤
            (partyPort.query (partyPort.queryDecoder.decode req)).length := by
          have hx := hlenIn (partyPort.queryDecoder.decode req).2 w hq
          change _ ≤ (encProd (encFinEnum (Fin 2)) ioPort.query
            (partyPort.queryDecoder.decode req)).length
          simp only [length_encProd]
          omega
        dsimp only; omega
    preserve_onBackdoor := fun req (s : AuthState) (result : Option (List Bool) × AuthState)
        hres => by
      change result ∈ (PMF.pure (AuthState.backdoor (toBack _) s)).support at hres
      rw [PMF.mem_support_pure_iff] at hres; subst hres
      exact (length_encAuthChannelState_backdoor _ s).le.trans (Nat.le_add_right _ _) }⟩

end Cslib.Crypto.Protocols.UC
