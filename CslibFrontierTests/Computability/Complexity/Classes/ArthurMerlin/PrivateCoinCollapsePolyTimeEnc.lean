/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encDecCtx` (`DecCtx`) and `encDecIdx` (`DecIdx`), along with `encMsgCtx` (`MsgCtx`), in
-- `Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.PolyTime`.
import all CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PrivateCoinCollapse.PolyTime

/-!
# Encoding layout tests for `PrivateCoinCollapse.PolyTime`

Checked equalities verifying that `encDecCtx` (`DecCtx`, embedding `encMsgCtx` for `MsgCtx`) and
`encDecIdx` (`DecIdx`) match their former `encProd` layouts bit-for-bit.
-/

namespace Cslib.Complexity.PrivateCoinCollapse

open Turing.MultiTapeTM

example {α : Type} (enc : α ↪ List Bool) (ctx : MsgCtx α) (m2 : List Bool) :
    encDecCtx α enc ⟨ctx, m2⟩ = encProd (encMsgCtx α enc) encBits (ctx, m2) := rfl

example {α : Type} (enc : α ↪ List Bool) (d : DecCtx α) (a' : ℕ) :
    encDecIdx α enc ⟨d, a'⟩ = encProd (encDecCtx α enc) encUnary (d, a') := rfl

end Cslib.Complexity.PrivateCoinCollapse
