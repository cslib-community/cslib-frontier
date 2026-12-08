/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Update

set_option linter.privateModule false

/-!
# Tests for the deterministic PMAC0 evaluator

The valid example checks both positions of a two-block message, zero-padding of
short inner replies and the outer reply cap. The invalid example rejects a partial block.
The update fixtures cover a second-block edit, a large binary position, and width zero.
-/

namespace Cslib.Crypto.PRF.Tests

-- Two zero blocks and mask one give 001 and 010. The inner function drops the leading
-- zero, and padding the replies on the right gives 010 XOR 100 = 110.
example :
    pmac0WordEval (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 3) (fun _ => 3)
      (fun _ word => word.drop 1) (fun _ digest => digest ++ [true])
      ⟨0, [true], [], [], [false, false, false, false, false, false]⟩ =
      [true, true, false] := by decide

example :
    pmac0WordEval (fun _ => 5) (fun _ => 2) (fun _ => 3) (fun _ => 1) (fun _ => 1)
      (fun _ _ => [true]) (fun _ digest => digest)
      ⟨0, [true], [], [], [true]⟩ = [] := by decide

private def updateInner (_ word : List Bool) : List Bool :=
  [BitString.binaryValue word == 2 || BitString.binaryValue word == 3]

private def updateOuter (key digest : List Bool) : List Bool :=
  [key.headD false ^^ digest.headD false]

-- Position one shifts the old and new blocks to 3 and 4. At position zero both
-- encoded blocks would give the same contribution, leaving the old tag unchanged.
example :
    pmac0WordUpdate (fun _ => 5) (fun _ => 3) (fun _ => 1) (fun _ => 1)
      updateInner updateOuter updateOuter
      ⟨0, [true], [], [true], 1, [false, false, true], [false, true, false], [false]⟩ =
      [true] := by decide

-- Since 2^40 is congruent to 1 modulo 5, this edit has the same affine shift as position one.
example :
    pmac0WordUpdate (fun _ => 5) (fun _ => 3) (fun _ => 1) (fun _ => 1)
      updateInner updateOuter updateOuter
      ⟨0, [true], [], [true], 2 ^ 40, [false, false, true], [false, true, false], [false]⟩ =
      [true] := by decide

-- With modulus one and width zero, replacing the only residue leaves the empty-word tag.
example :
    pmac0WordUpdate (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1)
      (fun _ _ => [true]) updateOuter updateOuter
      ⟨0, [true], [], [true], 0, [], [], [true]⟩ =
      pmac0WordEval (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1)
        (fun _ _ => [true]) updateOuter ⟨0, [true], [], [true], []⟩ := by decide

end Cslib.Crypto.PRF.Tests
