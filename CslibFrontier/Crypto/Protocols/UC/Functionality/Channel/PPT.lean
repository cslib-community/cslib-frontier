/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime

/-!
# Shared binary codecs, polytime transitions, and strict-PPT certificate for `fauth`

Exports the shared binary state encodings and total decoders (`encAuthSlot`, `authSlotDecoder`,
`encAuthState`, `authStateDecoder`) for `AuthSlot` and `AuthState`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`), polynomial-time computability
lemmas for `AuthSlot.{submit,release,read}`, `AuthState.input`, and `AuthState.backdoor`,
encoded-length lemmas, and the uniform strict-PPT theorem `fauth_isPPT` on
`(WordPort.party authIn, authBack)` in the word model of
`CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#5293, #8377; no equivalence to the interactive
Turing machine formulation of [Canetti2020] is claimed).

Shared across `fauth_isPPT`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Certificates.lean`,
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/SimBounds.lean`, and
`CslibFrontier/Crypto/Protocols/UC/Constructions/DHKeyExchange/SimStep.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encAuthSlot`, `Cslib.Crypto.Protocols.UC.authSlotDecoder`: framed
  tuple encoding and total decoder for `AuthSlot` `(msg, released)`.
* `Cslib.Crypto.Protocols.UC.encAuthState`, `Cslib.Crypto.Protocols.UC.authStateDecoder`: framed
  tuple encoding and total decoder for `AuthState` `(secParam, slot)`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encAuthSlot`,
  `Cslib.Crypto.Protocols.UC.length_encAuthState`,
  `Cslib.Crypto.Protocols.UC.length_encAuthState_input_le`,
  `Cslib.Crypto.Protocols.UC.length_encAuthState_backdoor`: exact encoded lengths and transition
  length bounds.
* `Cslib.Crypto.Protocols.UC.computable_authSlot_submit`,
  `Cslib.Crypto.Protocols.UC.computable_authSlot_release`,
  `Cslib.Crypto.Protocols.UC.computable_authSlot_read`,
  `Cslib.Crypto.Protocols.UC.computable_authState_input`,
  `Cslib.Crypto.Protocols.UC.computable_authState_backdoor`: polynomial-time transition lemmas.
* `Cslib.Crypto.Protocols.UC.fauth_isPPT`: uniform strict-PPT certificate for `fauth dom`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: Section 3.2 (polynomial time) and
  the message authentication functionality. The word-port strict-PPT model here is a library
  construction.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Shared binary codecs and length lemmas for `AuthSlot` and `AuthState` -/

/-- Binary encoding and total decoder for `AuthSlot` in declaration field order `(msg, released)`
via `encProd (encSilentOption encBits) encBool`. Because `(encBool b).length = 1` for both `b`,
toggling `released` preserves encoded length
`2 * (encSilentOption encBits t.msg).length + 2`. -/
dec_structure encAuthSlot authSlotDecoder : AuthSlot where
  msg : (Decoder.option Decoder.bits),
  released : Decoder.bool

/-- Binary encoding and total decoder for `AuthState` in declaration field order `(secParam, slot)`
via `encProd encUnary encAuthSlot`. -/
dec_structure encAuthState authStateDecoder : AuthState where
  secParam : Decoder.unary,
  slot : authSlotDecoder

/-- Exact encoded length of `AuthSlot` under `encAuthSlot`. -/
theorem length_encAuthSlot (t : AuthSlot) :
    (encAuthSlot t).length = 2 * (encSilentOption encBits t.msg).length + 2 := by
  simp only [encAuthSlot_apply, encAuthSlotFields, length_encProd, encBool_apply,
    List.length_singleton]

/-- Exact encoded length of `AuthState` under `encAuthState`. -/
theorem length_encAuthState (s : AuthState) :
    (encAuthState s).length =
      2 * s.secParam + 2 * (encSilentOption encBits s.slot.msg).length + 3 := by
  simp only [encAuthState_apply, encAuthStateFields, length_encProd, encUnary_apply,
    List.length_replicate, length_encAuthSlot]
  omega

/-- Encoded-state growth bound for `AuthState.input`. -/
theorem length_encAuthState_input_le (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (x : AuthInput) (s : AuthState) :
    (encAuthState (AuthState.input dom i x s).2).length ≤
      (encAuthState s).length + 2 * (match x with | .recv => 0 | .send w => w.length + 1) := by
  cases x with
  | recv => exact Nat.le_add_right _ _
  | send w =>
    simp only [AuthState.input, AuthSlot.submit]
    split_ifs
    · simp only [length_encAuthState, encSilentOption_some, List.length_cons, encBits_apply]
      omega
    · exact Nat.le_add_right _ _
    · omega

/-- `AuthState.backdoor` preserves encoded state length under `encAuthState`. -/
theorem length_encAuthState_backdoor (q : AuthBackdoor) (s : AuthState) :
    (encAuthState (AuthState.backdoor q s).2).length = (encAuthState s).length := by
  cases q with
  | leak => rfl
  | release =>
    simp only [AuthState.backdoor, AuthSlot.release]
    split_ifs <;> simp only [length_encAuthState]

/-! ### Polynomial-time computability for `AuthSlot` and `AuthState` transitions -/

/-- `AuthSlot.submit (dom κ)` is computable in polynomial time in `((κ, w), t)`. -/
theorem computable_authSlot_submit {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × AuthSlot => x.2.submit (dom x.1.1) x.1.2)
      (encProd (encProd encUnary encBits) encAuthSlot) encAuthSlot :=
  (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.optionIsNone
      (by fun_prop : ComputableInPolyTime (fun x : (ℕ × List Bool) × AuthSlot => x.2.msg) _
        (encSilentOption encBits)))
    (hdom.comp (ComputableInPolyTime.fst _ _))).ite'
    (by fun_prop) (ComputableInPolyTime.snd _ _)

/-- `AuthSlot.release` is computable in polynomial time under `encAuthSlot`. -/
theorem computable_authSlot_release :
    ComputableInPolyTime AuthSlot.release encAuthSlot encAuthSlot :=
  ((encAuthSlot_msg_polyTime .id').optionIsSome.ite'
    (encAuthSlot_mk_polyTime (encAuthSlot_msg_polyTime .id') (.const true))
    .id').of_enc_eq fun ⟨m, _⟩ => by cases m <;> rfl

/-- `AuthSlot.read` is computable in polynomial time under `encAuthSlot`. -/
theorem computable_authSlot_read :
    ComputableInPolyTime AuthSlot.read encAuthSlot (encSilentOption encBits) :=
  (encAuthSlot_released_polyTime .id').ite' (encAuthSlot_msg_polyTime .id') (.const none)

/-- `AuthState.input dom` is computable in polynomial time over `authPartyPort.query` and
`encAuthState`. -/
theorem computable_authState_input {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun x : (Fin 2 × AuthInput) × AuthState => AuthState.input dom x.1.1 x.1.2 x.2)
      (encProd authPartyPort.query encAuthState)
      (encProd authPartyPort.reply encAuthState) := by
  let encIn := encProd authPartyPort.query encAuthState
  have hi : ComputableInPolyTime (fun x : (Fin 2 × AuthInput) × AuthState => x.1.1) encIn
      (encFinEnum (Fin 2)) :=
    (ComputableInPolyTime.fst (encFinEnum (Fin 2)) authIn.query).comp
      (ComputableInPolyTime.fst authPartyPort.query encAuthState)
  have hopt : ComputableInPolyTime
      (fun x : (Fin 2 × AuthInput) × AuthState => AuthInput.equivOption x.1.2) encIn
      (encSilentOption encBits) :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime AuthInput.equivOption authIn.query (encSilentOption encBits)).comp
      ((ComputableInPolyTime.snd (encFinEnum (Fin 2)) authIn.query).comp
        (ComputableInPolyTime.fst authPartyPort.query encAuthState))
  have hs : ComputableInPolyTime (fun x : (Fin 2 × AuthInput) × AuthState => x.2) encIn
      encAuthState :=
    ComputableInPolyTime.snd authPartyPort.query encAuthState
  have hi1 : ComputableInPolyTime (fun x : (Fin 2 × AuthInput) × AuthState => decide (x.1.1 = 1))
      encIn encBool :=
    (ComputableInPolyTime.of_finite fun i : Fin 2 => decide (i = 1)).comp hi
  have hrecv : ComputableInPolyTime
      (fun x : (Fin 2 × AuthInput) × AuthState => AuthState.input dom x.1.1 .recv x.2)
      encIn (encProd authPartyPort.reply encAuthState) :=
    ((hi1.ite' (computable_authSlot_read.comp (encAuthState_slot_polyTime hs))
      (.const none)).prod hs).of_enc_eq fun x => congrArg
        (encProd authPartyPort.reply encAuthState)
        (by by_cases h1 : x.1.1 = 1 <;> simp [AuthState.input, h1])
  have hs' := hs.comp (ComputableInPolyTime.fst encIn encBits)
  have hi0 : ComputableInPolyTime
      (fun p : ((Fin 2 × AuthInput) × AuthState) × List Bool => decide (p.1.1.1 = 0))
      (encProd encIn encBits) encBool :=
    ((ComputableInPolyTime.of_finite fun i : Fin 2 => decide (i = 0)).comp hi).comp
      (ComputableInPolyTime.fst encIn encBits)
  have hsub := (computable_authSlot_submit hdom).comp
    (((encAuthState_secParam_polyTime hs').prod (ComputableInPolyTime.snd encIn encBits)).prod
      (encAuthState_slot_polyTime hs'))
  have hsend : ComputableInPolyTime
      (fun p : ((Fin 2 × AuthInput) × AuthState) × List Bool =>
        AuthState.input dom p.1.1.1 (.send p.2) p.1.2)
      (encProd encIn encBits) (encProd authPartyPort.reply encAuthState) :=
    ((ComputableInPolyTime.const (encOut := authPartyPort.reply) none).prod
      (hi0.ite' (encAuthState_mk_polyTime (encAuthState_secParam_polyTime hs') hsub)
        hs')).of_enc_eq fun p => congrArg (encProd authPartyPort.reply encAuthState)
      (by by_cases h0 : p.1.1.1 = 0 <;> simp [AuthState.input, h0])
  exact (hopt.optionElimWithInput
    (body := fun x w => AuthState.input dom x.1.1 (.send w) x.2)
    hrecv hsend).of_enc_eq fun x => by cases x.1.2 <;> rfl

/-- `AuthState.backdoor` is computable in polynomial time over `authBack.query` and
`encAuthState`. -/
theorem computable_authState_backdoor :
    ComputableInPolyTime
      (fun x : AuthBackdoor × AuthState => AuthState.backdoor x.1 x.2)
      (encProd authBack.query encAuthState)
      (encProd authBack.reply encAuthState) := by
  let E := encProd authBack.query encAuthState
  have hbool : ComputableInPolyTime
      (fun x : AuthBackdoor × AuthState => AuthBackdoor.equivBool x.1) E encBool :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime AuthBackdoor.equivBool authBack.query encBool).comp
      (ComputableInPolyTime.fst authBack.query encAuthState)
  have hs : ComputableInPolyTime (fun x : AuthBackdoor × AuthState => x.2) E encAuthState :=
    ComputableInPolyTime.snd authBack.query encAuthState
  have hrelease : ComputableInPolyTime
      (fun x : AuthBackdoor × AuthState => AuthState.backdoor .release x.2)
      E (encProd authBack.reply encAuthState) :=
    (ComputableInPolyTime.const (encOut := authBack.reply) none).prod
      (encAuthState_mk_polyTime (encAuthState_secParam_polyTime hs)
        (computable_authSlot_release.comp (encAuthState_slot_polyTime hs)))
  have hleak : ComputableInPolyTime
      (fun x : AuthBackdoor × AuthState => AuthState.backdoor .leak x.2)
      E (encProd authBack.reply encAuthState) :=
    ((encAuthSlot_msg_polyTime (encAuthState_slot_polyTime hs)).of_enc_eq fun _ => rfl).prod hs
  exact (hbool.ite' hrelease hleak).of_enc_eq fun x => by cases x.1 <;> rfl

/-! ### Uniform strict-PPT theorem for `fauth` -/

open Cslib.Probability in
/-- `fauth dom` is uniform strict PPT on `(WordPort.party authIn, authBack)` in this library's
word-port UC model whenever `dom` is decidable in polynomial time in the unary security parameter
and the message word. -/
theorem fauth_isPPT {dom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => dom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    (fauth dom).IsPPT (WordPort.party authIn) authBack := by
  have hdec := authStateDecoder.computableInPolyTime
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => ({ secParam := p.1 } : AuthState))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encAuthState := by polytime
  have hin : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (fun r : Option (List Bool) × AuthState =>
          (authPartyPort.reply r.1, encAuthState r.2))
          (AuthState.input dom (authPartyPort.queryDecoder.decode p.1).1
            (authPartyPort.queryDecoder.decode p.1).2 (authStateDecoder.decode p.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    ((computable_authState_input hdom).comp
      ((authPartyPort.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst encBits encBits)).prod
        (hdec.comp (ComputableInPolyTime.snd encBits encBits)))).of_enc_eq fun _ => rfl
  have hback : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (fun r : Option (List Bool) × AuthState =>
          (authBack.reply r.1, encAuthState r.2))
          (AuthState.backdoor (authBack.queryDecoder.decode p.1) (authStateDecoder.decode p.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (computable_authState_backdoor.comp
      ((authBack.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst encBits encBits)).prod
        (hdec.comp (ComputableInPolyTime.snd encBits encBits)))).of_enc_eq fun _ => rfl
  refine ⟨{
    stateCodec := WordCodec.ofDecoder authStateDecoder
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := hin.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, WordCodec.ofDecoder, fauth, StateT.run,
        map_pure]; rfl
    onBackdoor := hback.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, WordCodec.ofDecoder, fauth, StateT.run, map_pure]; rfl
    normalize := hdec.encoding_comp
    growth := fun req =>
      2 * ((authPartyPort.query (authPartyPort.queryDecoder.decode req)).length + 1)
    growth_poly := (PolyBounded.const 2).mul
      (authPartyPort.queryDecoder.computableInPolyTime.polyBounded_length.add
        (PolyBounded.const 1))
    preserve_onInput := fun req (s : AuthState) result hres => by
      change result ∈ (PMF.pure (AuthState.input dom _ _ s)).support at hres
      rw [PMF.mem_support_pure_iff] at hres; subst hres
      refine (length_encAuthState_input_le dom _ _ s).trans ?_
      cases hq : (authPartyPort.queryDecoder.decode req).2 with
      | recv => simp only [WordCodec.ofDecoder]; omega
      | send w =>
        have hlen : w.length + 2 ≤
            (authPartyPort.query (authPartyPort.queryDecoder.decode req)).length := by
          change w.length + 2 ≤ (encProd (encFinEnum (Fin 2)) authIn.query
            (authPartyPort.queryDecoder.decode req)).length
          have hw : (authIn.query (.send w)).length = w.length + 1 := rfl
          simp only [length_encProd, hq, hw]; omega
        simp only [WordCodec.ofDecoder]; omega
    preserve_onBackdoor := fun req (s : AuthState) result hres => by
      change result ∈ (PMF.pure (AuthState.backdoor _ s)).support at hres
      rw [PMF.mem_support_pure_iff] at hres; subst hres
      exact (length_encAuthState_backdoor _ s).le.trans (Nat.le_add_right _ _) }⟩

end Cslib.Crypto.Protocols.UC
