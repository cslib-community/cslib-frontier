/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify the `rfl` `enc_structure` layouts of private
-- `LinearNTIME.DescTape` / `LinearNTIME.encDescTape`, `LinearNTIME.InTapeCheckIn` /
-- `LinearNTIME.encInTapeCheckIn`, `LinearNTIME.WorkLoopState` / `LinearNTIME.encWorkLoopState`,
-- and `LinearNTIME.ValidTranscriptIn` / `LinearNTIME.encValidTranscriptIn` in
-- `Hierarchy.LinearNondeterministicTime` without exposing private declarations.
import all CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime

/-!
# Encoding-word regression test for `Hierarchy.LinearNondeterministicTime`

Checks by `rfl` that:
* private `LinearNTIME.encDescTape` on `DescTape` agrees bit-for-bit with the former
  `encProd eDesc encUnary` tuple encoding;
* private `LinearNTIME.encWorkLoopState` on `WorkLoopState` agrees bit-for-bit with the former
  `encProd eDesc (encProd (encList encBits) (encProd encUnary encBool))` tuple encoding;
* private flattened `LinearNTIME.encInTapeCheckIn` (on `InTapeCheckIn`) and
  `LinearNTIME.encValidTranscriptIn` (on `ValidTranscriptIn`) match their expected right-nested
  `encProd` layouts.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.Hierarchy.LinearNTIMEEnc

open Cslib.Complexity.LinearNTIME Turing.MultiTapeTM Turing.MultiTapeTM.Universal

example (x : DescTape) :
    encDescTape x = encProd eDesc encUnary (x.desc, x.tapeIdx) := rfl

example (x : InTapeCheckIn) :
    encInTapeCheckIn x =
      encProd eDesc (encProd encBits (encList encBits)) (x.desc, x.rawIn, x.trace) := rfl

example (x : WorkLoopState) :
    encWorkLoopState x =
      encProd eDesc (encProd (encList encBits) (encProd encUnary encBool))
        (x.desc, x.trace, x.tapeIdx, x.ok) := rfl

example (x : ValidTranscriptIn) :
    encValidTranscriptIn x =
      encProd eDesc (encProd encBits (encProd encNat encBits))
        (x.desc, x.rawIn, x.budget, x.rawTrace) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.Hierarchy.LinearNTIMEEnc
