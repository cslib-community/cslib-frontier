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
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT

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

`freg pkDom` adapts the single-message authenticated channel `fauth pkDom` of
`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean` under `RegInput.equivAuth` and
`RegBackQ.equivAuth`, aliasing `RegState` to `AuthState` and delegating `fregOnInput` and
`fregOnBackdoor` directly to `AuthState.input` and `AuthState.backdoor`. Its word ports `regIOPort`
and `regBackPort` encode identically to `authIn` and `authBack` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel/Ports.lean`, keeping the
registration vocabulary syntactically distinct from message transmission when `freg` (setup) and
`fauth` (target) appear together in the planned hybrid authenticated-channel construction, while
`freg_isPPT` delegates to the shared strict-PPT adapter `IdealFunctionality.isPPT_of_authAdapter` in
`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/PPT.lean`.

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
  `Cslib.Crypto.Protocols.UC.RegState`: party inputs/outputs, backdoor queries/replies, and state
  alias (`AuthState`).
* `Cslib.Crypto.Protocols.UC.RegInput.equivAuth`, `Cslib.Crypto.Protocols.UC.RegBackQ.equivAuth`:
  equivalences adapting key-registration vocabulary to `AuthInput` and `AuthBackdoor`.
* `Cslib.Crypto.Protocols.UC.fregOnInput`, `Cslib.Crypto.Protocols.UC.fregOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.freg`: step wrappers delegating to `AuthState.input` /
  `AuthState.backdoor` and the ideal functionality.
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

/-- The state of `freg`: an alias for `AuthState` (`secParam` and `AuthSlot`). -/
abbrev RegState : Type := AuthState

/-- Equivalence adapting registration inputs (`RegInput`) to `fauth` inputs (`AuthInput`), mapping
`register pk` to `send pk` and `retrieve` to `recv`. -/
@[expose] port_equiv RegInput.equivAuth : RegInput ≃ AuthInput where
  | .register pk <=> .send pk
  | .retrieve <=> .recv

/-- Equivalence adapting registration backdoor queries (`RegBackQ`) to `fauth` backdoor queries
(`AuthBackdoor`), mapping `poll` to `leak` and `release` to `release`. -/
@[expose] port_equiv RegBackQ.equivAuth : RegBackQ ≃ AuthBackdoor where
  | .poll <=> .leak
  | .release <=> .release

/-- The step of `freg` on the input `x` of party `i`, delegating directly to `AuthState.input`
via `RegInput.equivAuth`. -/
@[expose] def fregOnInput (pkDom : ℕ → List Bool → Bool) (i : Fin 2) (x : RegInput)
    (s : RegState) : Option RegOutput × RegState :=
  AuthState.input pkDom i (RegInput.equivAuth x) s

/-- The step of `freg` on the backdoor query `q`, delegating directly to `AuthState.backdoor` via
`RegBackQ.equivAuth`. -/
@[expose] def fregOnBackdoor (q : RegBackQ) (s : RegState) : RegBackR × RegState :=
  AuthState.backdoor (RegBackQ.equivAuth q) s

/-- Single-key registration from party `0` to party `1` for a key domain `pkDom`: two parties,
static corruption, one key, pull-based backdoor. Adapts `fauth pkDom`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel.lean`) via `RegInput.equivAuth` and
`RegBackQ.equivAuth` (`register`, `retrieve`, and `poll` for `send`, `recv`, and `leak`). Party `0`
registers a key of `pkDom κ` (first valid registration wins); the adversary reads the key via
`poll` and grants visibility via a single irrevocable `release`; party `1` polls via `retrieve`.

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

/-! ### Strict polynomial time -/

/-- `freg pkDom` is uniform strict PPT in this library's word-port UC model whenever `pkDom` is
decidable in polynomial time in the unary security parameter and the key word. No length bound on
`pkDom` is required because per-activation state growth is bounded linearly in the normalized
request length, reusing `IdealFunctionality.isPPT_of_authAdapter` on `AuthState`. -/
theorem freg_isPPT {pkDom : ℕ → List Bool → Bool}
    (hdom : ComputableInPolyTime (fun x : ℕ × List Bool => pkDom x.1 x.2)
      (encProd encUnary encBits) encBool) :
    (freg pkDom).IsPPT regPartyPort regBackPort :=
  IdealFunctionality.isPPT_of_authAdapter hdom regIOPort regBackPort
    (fun x => RegInput.equivAuth x) (fun x => RegInput.equivOption x)
    (fun q => by cases q <;> rfl)
    (ComputableInPolyTime.of_eq fun _ => rfl)
    (fun q w hq => by
      cases q with
      | retrieve =>
        change AuthInput.recv = .send w at hq
        cases hq
      | register pk =>
        change AuthInput.send pk = .send w at hq
        cases hq
        have hx : (regIOPort.query (.register w)).length = w.length + 1 := rfl
        omega)
    (fun q => RegBackQ.equivAuth q) (fun q => RegBackQ.equivBool q)
    (fun b => by cases b <;> rfl)
    (ComputableInPolyTime.of_eq fun _ => rfl)
    rfl rfl

end Cslib.Crypto.Protocols.UC
