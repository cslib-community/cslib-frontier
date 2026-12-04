/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel.PPT
import CslibFrontier.Tactic.PolyTime

/-!
# Behavioral, codec, and efficiency tests for `fauth` (`Channel/Ports`, `Channel/PPT`)

Strict `module`-mode client exercising `fauth`, `authIn`, `authBack`, `encAuthSlot`,
`encAuthState`, and `fauth_isPPT` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Channel/`) on
the bounded-length message domain `fun κ w => decide (w.length ≤ κ)`:
* initialization of `fauth` into `AuthState`, valid submission by party `0`, adversary `leak`,
  pre-release `recv` returning `none`, post-release `recv` returning the recorded word;
* empty-slot `release` being a no-op (and not exposing a subsequent submission), first-write-wins
  immutability (ignoring a second submission), wrong-party immunity (party `1` cannot send;
  party `0` cannot receive), and out-of-domain rejection;
* concrete `authIn` and `authBack` wire-encoding round-trips;
* `encAuthSlot` / `encAuthState` wire-layout preservation and total decoder round-trips;
* concrete non-vacuity of `fauth_isPPT` on a polytime domain.
-/

namespace CslibFrontierTests.Crypto.UCChannelPPT

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-- End-to-end initialization, empty-slot release no-op, honest send, adversary leak,
pre/post-release receive, first-write-wins immutability, wrong-party immunity, and out-of-domain
rejection at `κ = 2`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let s0 : AuthState := { secParam := 2 }
    let sRel0 := (AuthState.backdoor .release s0).2
    let s1 := (AuthState.input lenDom 0 (.send [true]) s0).2
    let s2 := (AuthState.backdoor .release s1).2
    ((fauth lenDom).toProtocol 2 ∅).init = pure s0 ∧
      sRel0 = s0 ∧
      (AuthState.input lenDom 1 .recv
        (AuthState.input lenDom 0 (.send [true]) sRel0).2).1 = none ∧
      s1 = { secParam := 2, slot := { msg := some [true] } } ∧
      (AuthState.backdoor .leak s1).1 = some [true] ∧
      (AuthState.input lenDom 1 .recv s1).1 = none ∧
      (AuthState.input lenDom 1 .recv s2).1 = some [true] ∧
      (AuthState.input lenDom 0 .recv s2).1 = none ∧
      (AuthState.input lenDom 0 (.send [false]) s1).2 = s1 ∧
      (AuthState.input lenDom 1 (.send [false]) s0).2 = s0 ∧
      (AuthState.input lenDom 0 (.send [true, true, true]) s0).2 = s0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wire-encoding layout and total-decoder round-trips on `authIn` and `authBack`. -/
example :
    authIn.query .recv = [] ∧
      authIn.query (.send [true, false]) = [true, true, false] ∧
      authIn.queryDecoder.decode [true, true, false] = .send [true, false] ∧
      authBack.query .leak = [false] ∧
      authBack.query .release = [true] ∧
      authBack.queryDecoder.decode [true] = .release :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Shared `encAuthSlot` and `encAuthState` preserve the framed tuple layout
`(unary secParam, (option bits msg, bool released))` and round-trip via their total decoders. -/
example :
    let slot : AuthSlot := { msg := some [true, false], released := true }
    let st : AuthState := { secParam := 2, slot := slot }
    encAuthSlot slot = encProd (encSilentOption encBits) encBool (some [true, false], true) ∧
      encAuthState st = encProd encUnary (encProd (encSilentOption encBits) encBool)
        (2, (some [true, false], true)) ∧
      authSlotDecoder.decode (encAuthSlot slot) = slot ∧
      authStateDecoder.decode (encAuthState st) = st :=
  ⟨rfl, rfl, authSlotDecoder.decode_enc _, authStateDecoder.decode_enc _⟩

/-- Concrete non-vacuity of `fauth_isPPT` on bounded-length messages. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    (fauth lenDom).IsPPT (WordPort.party authIn) authBack :=
  fauth_isPPT (ComputableInPolyTime.unary_le' (by polytime) (by polytime))

end CslibFrontierTests.Crypto.UCChannelPPT
