/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: local-only (test suite)

import CslibFrontier.Crypto.Primitives.PRF.PMAC0

set_option linter.privateModule false

/-!
# Tests for the PMAC0 tag update

The second block receives twice the mask. Replacing it changes the digest and the tag.
-/

namespace Cslib.Crypto.PRF.Tests

private def key : PMAC0Key 5 Unit Bool := ⟨1, (), true⟩

private def inner (_ : Unit) (a : ZMod 5) : BitString 1 := fun _ => decide (a = 3)

private def outer (k : Bool) (tag : BitString 1) : BitString 1 := tag + (fun _ => k)

private def message : {xs : List (ZMod 5) // xs.length ≤ 2} := ⟨[0, 1], by decide⟩

-- The shifted blocks are 1 and 3. The outer function flips the one-bit digest.
example : pmac0 inner outer key message 0 = false := by decide

-- The edited second block shifts to 4, so the new digest is zero and the tag is one.
example :
    pmac0Update inner outer outer key (pmac0 inner outer key message) (1 : Fin 2) 1 2 0 = true := by
  decide

end Cslib.Crypto.PRF.Tests
