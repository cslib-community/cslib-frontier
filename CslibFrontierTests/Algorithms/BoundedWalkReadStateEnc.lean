/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `BoundedWalk` `ReadState` `enc_structure` migrations without exposing private declarations.
import all CslibFrontier.Algorithms.Reachability.DoubleCounting.Scan.BoundedWalk

/-!
# Encoding-word regression tests for private `BoundedWalk` `ReadState` records

Checks by `rfl` that `encRegisterFields`, `encReadChoice`, `encReadCall`, and `encDispatchContext`
(declared via `private enc_structure`) agree bit-for-bit with their former right-nested `encProd`
tuple encodings.
-/

namespace CslibFrontierTests.BoundedWalkReadStateEnc

open Turing.DoubleCounting.BoundedWalk Turing.MultiTapeTM

-- `encRegisterFields` agrees bit-for-bit with the former right-nested triple encoding.
example (r : RegisterFields) :
    encRegisterFields r =
      encProd encNat (encProd encNat encNat) (r.current, r.target, r.fuel) := rfl

-- `encReadChoice` agrees bit-for-bit with the former pair encoding.
example (c : ChoiceFields) :
    encReadChoice c =
      encProd encRegisterFields Turing.DoubleCounting.NondeterministicChoice.encState
        (c.regs, c.reader) := rfl

-- `encReadCall` agrees bit-for-bit with `encCallFields encRegisterFields encNat encCallee`.
example {τ : Type} (encCallee : τ ↪ List Bool) (c : CallFields τ) :
    encReadCall encCallee c =
      encCallFields encRegisterFields encNat encCallee
        (c.regs, c.dest, c.remaining, c.callee) := rfl

-- `encDispatchContext` agrees bit-for-bit with the former right-nested 4-tuple encoding.
example {κ : Type} (encContext : κ ↪ List Bool) (d : DispatchContext κ) :
    encDispatchContext encContext d =
      encProd encContext (encProd encNat encAnswer)
        (d.context, d.dimension, d.reply, d.selector) := rfl

end CslibFrontierTests.BoundedWalkReadStateEnc
