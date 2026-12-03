/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Crypto.Protocols.UC.Functionality.KeyRegistration
import CslibFrontier.Tactic.PolyTime

/-!
# Behavioral and efficiency tests for ideal key registration (`freg`)

Strict `module`-mode client exercising `freg`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/KeyRegistration.lean`) on the bounded-length key
domain `fun κ w => decide (w.length ≤ κ)`:
* initialization of `freg` into `RegState`, valid registration by party `0`, adversary `poll`,
  pre-release `retrieve` returning `none`, post-release `retrieve` returning the registered key;
* empty-slot `release` being a no-op (and not exposing a subsequent registration), first-write-wins
  immutability (ignoring a second registration), wrong-party immunity (party `1` cannot register;
  party `0` cannot retrieve), and out-of-domain rejection;
* concrete `regIOPort` and `regBackPort` wire-encoding round-trips;
* non-vacuity of `freg_isPPT` on a concrete polytime key domain.
-/

namespace CslibFrontierTests.Crypto.KeyRegistration

open Cslib.Crypto.Protocols.UC Turing.MultiTapeTM

/-- End-to-end initialization, empty-slot release no-op, honest registration, adversary poll,
pre/post-release retrieval, first-write-wins immutability, wrong-party immunity, and out-of-domain
rejection at `κ = 2`. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    let s0 : RegState := { secParam := 2 }
    let sRel0 := (fregOnBackdoor .release s0).2
    let s1 := (fregOnInput lenDom 0 (.register [true]) s0).2
    let s2 := (fregOnBackdoor .release s1).2
    ((freg lenDom).toProtocol 2 ∅).init = pure s0 ∧
      sRel0 = s0 ∧
      (fregOnInput lenDom 1 .retrieve
        (fregOnInput lenDom 0 (.register [true]) sRel0).2).1 = none ∧
      s1 = { secParam := 2, slot := { msg := some [true] } } ∧
      (fregOnBackdoor .poll s1).1 = some [true] ∧
      (fregOnInput lenDom 1 .retrieve s1).1 = none ∧
      (fregOnInput lenDom 1 .retrieve s2).1 = some [true] ∧
      (fregOnInput lenDom 0 .retrieve s2).1 = none ∧
      (fregOnInput lenDom 0 (.register [false]) s1).2 = s1 ∧
      (fregOnInput lenDom 1 (.register [false]) s0).2 = s0 ∧
      (fregOnInput lenDom 0 (.register [true, true, true]) s0).2 = s0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wire-encoding layout and total-decoder round-trips on `regIOPort` and `regBackPort`. -/
example :
    regIOPort.query .retrieve = [] ∧
      regIOPort.query (.register [true, false]) = [true, true, false] ∧
      regIOPort.queryDecoder.decode [true, true, false] = .register [true, false] ∧
      regBackPort.query .poll = [false] ∧
      regBackPort.query .release = [true] ∧
      regBackPort.queryDecoder.decode [true] = .release :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete non-vacuity of `freg_isPPT` on bounded-length keys. -/
example :
    let lenDom : ℕ → List Bool → Bool := fun κ w => decide (w.length ≤ κ)
    (freg lenDom).IsPPT regPartyPort regBackPort :=
  freg_isPPT (ComputableInPolyTime.unary_le' (by polytime) (by polytime))

end CslibFrontierTests.Crypto.KeyRegistration
