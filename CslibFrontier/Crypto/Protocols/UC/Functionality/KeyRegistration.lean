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
# Ideal key registration (`freg`)

This module defines a two-party ideal key-registration functionality `freg` for the pull-based
static-corruption UC execution model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`,
motivated by the certification-authority / key-registration functionality of [Canetti2004]
(August 15, 2004 revision; locator not verified). Party `0 : Fin 2` registers one public key, and
party `1 : Fin 2` retrieves it.

`freg` is introduced as the setup functionality for the planned UC authenticated-channel
construction over ideal signatures and key registration (`UC/Constructions/UCAuthChannel/`,
follow-up PRs of this series; `#8377`, `#5293`).

```
+-----------------------------------------------------------------------------+
|  Functionality freg(pkDom)  [two parties: 0 (registrant), 1 (retriever)]    |
+-----------------------------------------------------------------------------+
|  Init(κ, C):   store secParam := κ, slot := { msg := none, released := ff } |
|                                                                             |
|  Party 0 — register pk:                                                     |
|    if slot.msg = none ∧ pkDom κ pk then slot.msg := some pk; reply none     |
|    (first valid key wins; party 1 calling register is ignored)              |
|                                                                             |
|  Party 1 — retrieve:                                                        |
|    if slot.released then reply slot.msg else reply none                     |
|    (party 0 calling retrieve is ignored)                                    |
|                                                                             |
|  Backdoor — poll:     reply slot.msg                                        |
|  Backdoor — release:  if slot.msg.isSome then slot.released := tt;          |
|                       reply none                                            |
+-----------------------------------------------------------------------------+
```

## Relation to `fauth` and deviations from [Canetti2004]

`freg pkDom` has the exact shape of the single-message authenticated channel `fauth pkDom` of
`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean` under a renaming of constructors
(`register`, `retrieve`, and `poll` for `send`, `recv`, and `leak`), reusing `AuthSlot`, and its
word ports `regIOPort` and `regBackPort` encode identically to `authIn` and `authBack` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Ports.lean`. Separate
key-registration types are kept here so the registration vocabulary stays distinct from message
transmission when `freg` (setup) and `fauth` (target) appear together in the planned hybrid
authenticated-channel construction, and `freg_isPPT` supplies a uniform strict-PPT certificate for
this `AuthSlot`-based functionality shape.

`freg` is a library construction in this repository's UC execution model rather than a literal
transcription of [Canetti2004]:

* **Pull-based backdoor & single irrevocable release**: in `Execution.lean`, functionalities do not
  push notifications or ask the adversary to approve each retrieval. Instead, the first valid
  registration is recorded immediately, the adversary polls via `RegBackQ.poll` and grants
  visibility once via an irrevocable `RegBackQ.release`, and party `1` polls via
  `RegInput.retrieve`.
* **Static corruption & two fixed parties**: the corruption set `C : Finset (Fin 2)` is fixed
  before execution; `freg` does not branch on `C` (when `0 ∈ C`, `corruptRouter C` routes party
  `0`'s `register` port to the adversary), and retrieval is restricted to the fixed party `1`.
* **Single key & fixed domain**: the first valid registration in `pkDom κ` is recorded and
  immutable; out-of-domain or subsequent registrations are ignored.
* **Word-port strict PPT**: `freg_isPPT` is proved in this library's uniform strict-PPT word-port
  model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, multi-tape Turing machines on
  `regPartyPort`/`regBackPort`); no equivalence with the interactive Turing machine formulation of
  [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.RegInput`, `Cslib.Crypto.Protocols.UC.RegOutput`,
  `Cslib.Crypto.Protocols.UC.RegBackQ`, `Cslib.Crypto.Protocols.UC.RegBackR`,
  `Cslib.Crypto.Protocols.UC.RegState`: party inputs/outputs, backdoor queries/replies, and state.
* `Cslib.Crypto.Protocols.UC.fregOnInput`, `Cslib.Crypto.Protocols.UC.fregOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.freg`: deterministic step functions and ideal functionality.
* `Cslib.Crypto.Protocols.UC.RegInput.equivOption`, `Cslib.Crypto.Protocols.UC.RegBackQ.equivBool`,
  `Cslib.Crypto.Protocols.UC.regIOPort`, `Cslib.Crypto.Protocols.UC.regPartyPort`,
  `Cslib.Crypto.Protocols.UC.regBackPort`: total word ports for `freg`.

## Main results

* `Cslib.Crypto.Protocols.UC.freg_polyBounded`: `freg` has polynomial call budget `0`.
* `Cslib.Crypto.Protocols.UC.freg_isPPT`: `freg pkDom` is uniform strict PPT on
  `(regPartyPort, regBackPort)` whenever `pkDom` is decidable in polynomial time.

## References

* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  August 15, 2004 revision (Cryptology ePrint Archive, Paper 2003/239; locator not verified):
  certification authority / key registration.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution, emulation, and
  polynomial time. The pull-based word-port model here is a construction of this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### The functionality -/

/-- Party inputs to `freg`: party `0` registers the public key `pk` (`register pk`), and party `1`
polls for the released key (`retrieve`). An input of the other party has no effect. -/
inductive RegInput : Type
  | register (pk : List Bool)
  | retrieve
  deriving DecidableEq, Repr

/-- Party outputs of `freg`: the released public key. -/
abbrev RegOutput : Type := List Bool

/-- Backdoor queries of `freg`: read the registered key (`poll`), or release it to party `1`
(`release`). -/
inductive RegBackQ : Type
  | poll
  | release
  deriving DecidableEq, Repr

/-- Backdoor replies of `freg`: the registered key, if there is one and the query was `poll`. -/
abbrev RegBackR : Type := Option (List Bool)

/-- The state of `freg`: the security parameter and the registration slot. -/
structure RegState : Type where
  /-- The security parameter, stored at initialization; it fixes the key domain. -/
  secParam : ℕ
  /-- The registration: the registered key, and whether it has been released. -/
  slot : AuthSlot := {}
  deriving DecidableEq, Repr

/-- The step of `freg` on the input `x` of party `i`: the party's output and the next state. Only
party `0` registers, and only party `1` retrieves. The first key in `pkDom s.secParam` wins. -/
@[expose] def fregOnInput (pkDom : ℕ → List Bool → Bool) (i : Fin 2) (x : RegInput)
    (s : RegState) : Option RegOutput × RegState :=
  match x with
  | .register pk =>
    (none, if i = 0 then { s with slot := s.slot.submit (pkDom s.secParam) pk } else s)
  | .retrieve => (if i = 1 then s.slot.read else none, s)

/-- The step of `freg` on the backdoor query `q`: the reply and the next state. -/
@[expose] def fregOnBackdoor (q : RegBackQ) (s : RegState) : RegBackR × RegState :=
  match q with
  | .poll => (s.slot.msg, s)
  | .release => (none, { s with slot := s.slot.release })

/-- Single-key registration from party `0` to party `1` for a key domain `pkDom`: two parties,
static corruption, one key, pull-based backdoor. Structurally, `freg pkDom` is `fauth pkDom`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`) with `register`, `retrieve`, and
`poll` in place of `send`, `recv`, and `leak`. Party `0` registers a key of `pkDom κ` (first valid
registration wins); the adversary reads the key via `poll` and grants visibility via a single
irrevocable `release`; party `1` polls via `retrieve`.

This is a library construction in the pull-based static-corruption UC execution model motivated by
[Canetti2004] (August 15, 2004 revision; locator not verified), not a literal transcription of the
paper's push-based multi-party certification authority. -/
@[expose] def freg (pkDom : ℕ → List Bool → Bool) :
    IdealFunctionality 2 RegInput RegOutput RegBackQ RegBackR where
  State := RegState
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (fregOnInput pkDom i x s)
  onBackdoor q s := pure (fregOnBackdoor q s)

/-! ### Call budget -/

/-- `freg` is deterministic and has polynomial call budget `0`. -/
theorem freg_polyBounded (pkDom : ℕ → List Bool → Bool) :
    (freg pkDom).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Word ports -/

/-- Party inputs of `freg` as an optional word: `retrieve` is `none`, and `register pk` is
`some pk`. -/
@[expose] port_equiv RegInput.equivOption : RegInput ≃ Option (List Bool) where
  | .retrieve <=> none
  | .register pk <=> some pk

/-- Backdoor queries of `freg` as a bit: `poll` is `false`, and `release` is `true`. -/
@[expose] port_equiv RegBackQ.equivBool : RegBackQ ≃ Bool where
  | .poll <=> false
  | .release <=> true

/-- The word port of the party interface of `freg` for one party: `retrieve` encodes as `[]`,
`register pk` as `true :: pk`, and outputs as raw bit strings. -/
@[expose] def regIOPort : WordPort RegInput RegOutput :=
  .ofDecoder ((Decoder.option Decoder.bits).mapEquiv RegInput.equivOption) Decoder.bits

/-- The word port of the party interface of `freg` for parties `0` and `1`. -/
abbrev regPartyPort : WordPort (Fin 2 × RegInput) (Option RegOutput) := WordPort.party regIOPort

/-- The word port of the backdoor of `freg`: queries as one bit, replies as an optional word. -/
@[expose] def regBackPort : WordPort RegBackQ RegBackR :=
  .ofDecoder (Decoder.bool.mapEquiv RegBackQ.equivBool) (Decoder.option Decoder.bits)

/-! ### Private state codec, transitions, and growth bounds for `freg_isPPT` -/

private dec_structure encRegSlot regSlotDecoder : AuthSlot where
  msg : (Decoder.option Decoder.bits),
  released : Decoder.bool

private dec_structure encRegState regStateDecoder : RegState where
  secParam : Decoder.unary,
  slot : regSlotDecoder

private theorem computable_fregOnInput {pkDom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => pkDom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    ComputableInPolyTime
      (fun x : (Fin 2 × RegInput) × RegState => fregOnInput pkDom x.1.1 x.1.2 x.2)
      (encProd regPartyPort.query encRegState) (encProd regPartyPort.reply encRegState) := by
  let encIn := encProd regPartyPort.query encRegState
  have hq : ComputableInPolyTime (fun x : (Fin 2 × RegInput) × RegState => x.1) encIn
      regPartyPort.query := ComputableInPolyTime.fst regPartyPort.query encRegState
  have hi : ComputableInPolyTime (fun x : (Fin 2 × RegInput) × RegState => x.1.1) encIn
      (encFinEnum (Fin 2)) :=
    (ComputableInPolyTime.fst (encFinEnum (Fin 2)) regIOPort.query).comp hq
  have hx : ComputableInPolyTime
      (fun x : (Fin 2 × RegInput) × RegState => RegInput.equivOption x.1.2) encIn
      (encSilentOption encBits) :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime RegInput.equivOption regIOPort.query (encSilentOption encBits)).comp
      ((ComputableInPolyTime.snd (encFinEnum (Fin 2)) regIOPort.query).comp hq)
  have hs : ComputableInPolyTime (fun x : (Fin 2 × RegInput) × RegState => x.2) encIn
      encRegState := ComputableInPolyTime.snd regPartyPort.query encRegState
  have hvalid : ComputableInPolyTime
      (fun p : ((Fin 2 × RegInput) × RegState) × List Bool => pkDom p.1.2.secParam p.2)
      (encProd encIn encBits) encBool :=
    hdom.comp ((encRegState_secParam_polyTime
      (hs.comp (ComputableInPolyTime.fst encIn encBits))).prod
      (ComputableInPolyTime.snd encIn encBits))
  have hretrieve : ComputableInPolyTime
      (fun x : (Fin 2 × RegInput) × RegState => fregOnInput pkDom x.1.1 .retrieve x.2) encIn
      (encProd (encSilentOption encBits) encRegState) := by
    simp only [fregOnInput, AuthSlot.read]; polytime
  have hregister : ComputableInPolyTime
      (fun p : ((Fin 2 × RegInput) × RegState) × List Bool =>
        fregOnInput pkDom p.1.1.1 (.register p.2) p.1.2)
      (encProd encIn encBits) (encProd (encSilentOption encBits) encRegState) := by
    simp only [fregOnInput, AuthSlot.submit, ← Option.not_isSome]; polytime
  exact (hx.optionElimWithInput
    (body := fun x pk => fregOnInput pkDom x.1.1 (.register pk) x.2)
    hretrieve hregister).of_enc_eq fun x => by cases x.1.2 <;> rfl

private theorem computable_fregOnBackdoor :
    ComputableInPolyTime (fun x : RegBackQ × RegState => fregOnBackdoor x.1 x.2)
      (encProd regBackPort.query encRegState) (encProd regBackPort.reply encRegState) := by
  let E := encProd regBackPort.query encRegState
  have hq : ComputableInPolyTime (fun x : RegBackQ × RegState => RegBackQ.equivBool x.1) E
      encBool :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime RegBackQ.equivBool regBackPort.query encBool).comp
      (ComputableInPolyTime.fst regBackPort.query encRegState)
  have hrelease : ComputableInPolyTime
      (fun x : RegBackQ × RegState => fregOnBackdoor .release x.2) E
      (encProd (encSilentOption encBits) encRegState) := by
    simp only [fregOnBackdoor, AuthSlot.release]; polytime
  have hpoll : ComputableInPolyTime
      (fun x : RegBackQ × RegState => fregOnBackdoor .poll x.2) E
      (encProd (encSilentOption encBits) encRegState) := by
    simp only [fregOnBackdoor]; polytime
  exact (hq.ite' hrelease hpoll).of_enc_eq fun x => by rcases x with ⟨_ | _, _⟩ <;> rfl

private theorem length_encRegState (s : RegState) :
    (encRegState s).length =
      2 * s.secParam + 2 * (encSilentOption encBits s.slot.msg).length + 3 := by
  simp only [encRegState_apply, encRegStateFields, encRegSlot_apply, encRegSlotFields,
    length_encProd, encUnary_apply, List.length_replicate, encBool_apply, List.length_cons,
    List.length_nil]
  omega

private theorem length_encRegState_fregOnInput_le (pkDom : ℕ → List Bool → Bool) (i : Fin 2)
    (x : RegInput) (s : RegState) :
    (encRegState (fregOnInput pkDom i x s).2).length ≤
      (encRegState s).length + 2 * ((regPartyPort.query (i, x)).length + 1) := by
  cases x with
  | retrieve => exact Nat.le_add_right _ _
  | register pk =>
    simp only [fregOnInput, AuthSlot.submit]
    split_ifs
    · have hq : pk.length + 2 ≤ (regPartyPort.query (i, .register pk)).length := by
        change _ ≤ (encProd (encFinEnum (Fin 2)) regIOPort.query (i, .register pk)).length
        have hx : (regIOPort.query (.register pk)).length = pk.length + 1 := rfl
        simp only [length_encProd, hx]; omega
      simp only [length_encRegState, encSilentOption_some, List.length_cons, encBits_apply]; omega
    · exact Nat.le_add_right _ _
    · omega

private theorem length_encRegState_fregOnBackdoor (q : RegBackQ) (s : RegState) :
    (encRegState (fregOnBackdoor q s).2).length = (encRegState s).length := by
  cases q with
  | poll => rfl
  | release =>
    simp only [fregOnBackdoor, AuthSlot.release]
    split_ifs <;> simp only [length_encRegState]

/-! ### Strict polynomial time -/

open Cslib.Probability in
/-- `freg pkDom` is uniform strict PPT in this library's word-port UC model whenever `pkDom` is
decidable in polynomial time in the unary security parameter and the key word. No length bound on
`pkDom` is required because per-activation state growth is bounded linearly in the normalized
request length. -/
theorem freg_isPPT {pkDom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => pkDom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    (freg pkDom).IsPPT regPartyPort regBackPort := by
  let codec : WordCodec RegState := .ofDecoder regStateDecoder
  have hdec := regStateDecoder.computableInPolyTime
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => ({ secParam := p.1 } : RegState))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encRegState := by polytime
  have hin : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (fun r : Option RegOutput × RegState => (regPartyPort.reply r.1, encRegState r.2))
          (fregOnInput pkDom (regPartyPort.queryDecoder.decode p.1).1
            (regPartyPort.queryDecoder.decode p.1).2 (regStateDecoder.decode p.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    ((computable_fregOnInput hdom).comp
      ((regPartyPort.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst encBits encBits)).prod
        (hdec.comp (ComputableInPolyTime.snd encBits encBits)))).of_enc_eq fun _ => rfl
  have hback : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (fun r : RegBackR × RegState => (regBackPort.reply r.1, encRegState r.2))
          (fregOnBackdoor (regBackPort.queryDecoder.decode p.1) (regStateDecoder.decode p.2)))
      (encProd encBits encBits) (encProd encBits encBits) :=
    (computable_fregOnBackdoor.comp
      ((regBackPort.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst encBits encBits)).prod
        (hdec.comp (ComputableInPolyTime.snd encBits encBits)))).of_enc_eq fun _ => rfl
  refine ⟨{
    stateCodec := codec
    init := isPPTOn_iff_encoded.mp hinit.isPPTOn
    onInput := hin.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, freg, codec, StateT.run, map_pure]; rfl
    onBackdoor := hback.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, freg, codec, StateT.run, map_pure]; rfl
    normalize := hdec.encoding_comp
    growth := fun req =>
      2 * ((regPartyPort.query (regPartyPort.queryDecoder.decode req)).length + 1)
    growth_poly := (PolyBounded.const 2).mul
      (regPartyPort.queryDecoder.computableInPolyTime.polyBounded_length.add
        (PolyBounded.const 1))
    preserve_onInput := fun req (s : RegState) (result : Option RegOutput × RegState) hres => by
      change result ∈ (PMF.pure (fregOnInput pkDom _ _ s)).support at hres
      rw [PMF.mem_support_pure_iff] at hres; subst hres
      exact length_encRegState_fregOnInput_le pkDom _ _ s
    preserve_onBackdoor := fun req (s : RegState) (result : RegBackR × RegState) hres => by
      change result ∈ (PMF.pure (fregOnBackdoor _ s)).support at hres
      rw [PMF.mem_support_pure_iff] at hres; subst hres
      exact (length_encRegState_fregOnBackdoor _ s).le.trans (Nat.le_add_right _ _) }⟩

end Cslib.Crypto.Protocols.UC
