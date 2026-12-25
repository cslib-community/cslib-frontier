/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Equiv
meta import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core

/-!
# Tests for the word-state simulator of `hComProtocol0`

Boundary witnesses for `hComSim0Word` at `cap = 1`, `κ = 1`. The `#guard` commands run the
simulator with an all-zero coin source, which also witnesses that its sampling steps are
executable. The last example realizes the word-state functionality `fHComWord` with the word-state
simulator.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.UCHComSimWord

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.HCom
open Cslib.Probability
open scoped NNReal

/-- Run a probabilistic program with every coin equal to zero. -/
meta def runZero {α : Type} (p : ProbComp α) : α :=
  OracleComp.interpret (m := Id) (fun n => (0 : Fin (n + 1))) p

/-- State of a corrupted verifier's OT session `0` at choice bit `δ`, after slot `0` with masked bit
`true` has been opened to `v` with tag bit `t` in that session. -/
meta def opened (δ v t : Bool) : HComSimWordState :=
  { committerSetup := true
    sub := { choice := [(0, δ)] }
    sentD := [(0, true)]
    openEqs := [(0, ⟨[true], v, t⟩)] }

/-- The delivered main bit of session `0` with zero coins. -/
meta def deliveredMain (s : HComSimWordState) : Option (List Bool) :=
  ((runZero (s.subCorruptVerifier 1 1 0 (.inr .deliver))).2.delQ.lookup 0).map fun q => q.main

-- The recorded opening determines the delivered bit: `Q[0] = t ⊕ (δ ∧ (d ⊕ v))`.
#guard [false, true].all fun δ => [false, true].all fun v => [false, true].all fun t =>
  deliveredMain (opened δ v t) == some [t ^^ (δ && (true ^^ v))]

-- An unconstrained session is delivered from the coins, a session outside `{0, …, 4κ - 1}` or
-- without a choice bit is not delivered.
#guard deliveredMain { opened true true true with openEqs := [] } == some [false]
#guard deliveredMain { opened true true true with sub := {} } == none
#guard (runZero ((opened true true true).subCorruptVerifier 1 1 4 (.inr .deliver))).2 ==
  opened true true true

-- Contradictory constraints cannot arise from `openTagLoopWord`; the sampler still answers.
#guard deliveredMain { opened false true true with
  openEqs := [(0, ⟨[true], true, true⟩), (0, ⟨[true], true, false⟩)] } == some []

-- Opening the same slot again repeats the recorded tag bit in session `0` and draws the others.
#guard (runZero (openTagLoopWord 1 [0] [true] true [(0, true)] [] [(0, ⟨[true], true, true⟩)]
  4)).1 == [(3, false), (2, false), (1, false), (0, true)]

-- After delivery the tag bit is determined by the delivered output.
#guard (runZero (openTagLoopWord 1 [0] [true] true [(0, false)] [(0, ⟨true, [true], [false]⟩)] []
  1)).1 == [(0, false)]

-- The codec restores a state in which every kind of field is populated.
#guard
  let s := { opened true false true with
    setupResp := some ([[true]], ([false], [[true, false]]))
    sentOpen := [([0, 2], (true, [false]))]
    delQ := [(1, ⟨true, [true], [false]⟩)]
    chalEs := some [[true]], recvD := [(3, false)], recvOpen := [([3], true)], aborted := true
    deltaKnown := [true, false], deltaVals := [false], extractedU := some [true] }
  hComSimWordStateDecoder.decode (encHComSimWordState s) == s

-- The strict majority needs more than half of the entries.
example :
    strictMajorityWord [[true], [false], [true]] = some [true] ∧
      strictMajorityWord [[true], [false]] = none ∧ strictMajorityWord [] = none := by
  decide

-- Slots outside the capacity and repeated slots cancel in the indicator word.
example : linVecWord 3 [0, 2, 5, 2] = [true, false, false] := by
  decide

-- `startCommitterSetup` fills exactly the `4κ` sessions, keeps existing messages, and is inert
-- when committer `0` is corrupted.
example :
    let s : HComSimWordState := { sub := { msgs := [(1, ([true, true], [false, false]))] } }
    let s' := (s.netStartCommitterSetup 1 1 ∅).2
    (s'.sub.toSub 2 0).ot.senderMsgs = some ⟨[false, false], [false, false]⟩ ∧
      (s'.sub.toSub 2 1).ot.senderMsgs = some ⟨[true, true], [false, false]⟩ ∧
      (s'.sub.toSub 2 4).ot.senderMsgs = none ∧
      (s.netStartCommitterSetup 1 1 {0}).2 = s :=
  ⟨rfl, rfl, rfl, rfl⟩

-- The interpretation reads the head entry of a duplicated key and pads short bit strings.
example :
    let s : HComSimWordState :=
      { sentD := [(0, true), (0, false)], deltaKnown := [false, true], extractedU := some [true] }
    (s.toSimState 2 1).sentD 0 = some true ∧ (s.toSimState 2 1).sentD 1 = none ∧
      (s.toSimState 2 1).deltaKnown = {1} ∧
      (s.toSimState 2 1).extractedU = some ![true, false] := by
  decide

/-- The word-state simulator compiles for a computable capacity schedule. -/
def sim : HComSim := hComSim0Word fun κ => κ + 1

-- `hComSim0Word` is a simulator for the word-state functionality, with the concrete error
-- `(κ + 1) · 2⁻ᵏ` and the call budget of `hComSim0`.
example (cap : ℕ → ℕ) :
    RealizesWithin (hComProtocol0 cap) (fHComWord 0 cap) (compSimPoly (4 * Polynomial.X + 3))
      (fun _ _ κ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  EmulatesDummyWithin.emulatesWithin
    ⟨hComSim0Word cap, hComSim0Word_polyBounded cap, fun C Z _ _ κ z => by
      rw [advantage, eval_exec_fHComWord_hComSim0Word_eq]
      exact advantage_hCom0_dummy_le cap C Z κ z⟩

end CslibFrontierTests.UCHComSimWord
