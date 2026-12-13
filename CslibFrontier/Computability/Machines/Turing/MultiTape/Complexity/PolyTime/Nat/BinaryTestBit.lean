/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Bit extraction on binary naturals at a binary index

Extracts a bit `n.testBit i` of a binary natural `n` at a binary position `i` in polynomial time
by shifting right and masking the least significant bit, complementing
`Turing.MultiTapeTM.ComputableInPolyTime.binary_testBit` (which takes the bit index in unary).
Automation registration (`@[fun_prop]`) stays local to clients that use binary bit indices so
unary-index `testBit` proof search remains unambiguous.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.binary_testBit_binary`: `n.testBit i` for computed
  binary `n` and `i`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Read the bit of a computed binary number at a computed binary position. -/
theorem binary_testBit_binary {α : Type} {input : α ↪ List Bool} {n i : α → ℕ}
    (hn : ComputableInPolyTime n input encNat)
    (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => (n a).testBit (i a)) input encBool :=
  bne (binary_and' (const 1) (binary_shiftRight' hn hi)) (const 0)

end Turing.MultiTapeTM.ComputableInPolyTime
