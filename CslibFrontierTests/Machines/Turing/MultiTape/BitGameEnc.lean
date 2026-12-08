/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Private `enc_structure` word-preservation tests require access to private definitions.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitGame

/-!
# Encoding word-preservation tests for `InSpace.BitGame`

Checks that the `enc_structure` encodings introduced for the bit-game recursion frame, stack,
register, and decision records produce bit-for-bit identical words to their former nested `encProd`
tuple encodings.
-/

namespace Turing.MultiTapeTM.ComputableInSpace

example (move : Bool) (ret : Option Bool) :
    encGameFrame ⟨move, ret⟩ = encProd encBool (encSilentOption encBool) (move, ret) := rfl

example (move : Bool) (ret : Option Bool) (moves : List Bool) :
    encGameStack ⟨⟨move, ret⟩, moves⟩ =
      encProd (encProd encBool (encSilentOption encBool)) (encList encBool)
        ((move, ret), moves) := rfl

example (move : Bool) (ret : Option Bool) (moves : List Bool) (u : Unit) :
    encGameReg ⟨⟨⟨move, ret⟩, moves⟩, u⟩ =
      encProd (encProd (encProd encBool (encSilentOption encBool)) (encList encBool)) encUnit
        (((move, ret), moves), u) := rfl

example (move ret player : Bool) :
    encGameDecision ⟨move, ret, player⟩ =
      encProd encBool (encProd encBool encBool) (move, (ret, player)) := rfl

end Turing.MultiTapeTM.ComputableInSpace
