/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `Cascade.ChildRoutingPPT` `RouterCall` `enc_structure` migration without exposing private
-- declarations.
import all CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.ChildRoutingPPT

/-!
# Encoding-word regression test for private `RouterCall`

Checks by `rfl` that `encRouterCall` (declared via `private enc_structure`) agrees bit-for-bit
with the former `encHandlerCall` tuple encoding.
-/

namespace CslibFrontierTests.Crypto.CascadeRouterCall

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

-- `encRouterCall` agrees bit-for-bit with the former `encHandlerCall` tuple encoding.
example (x : RouterCall) :
    encRouterCall x =
      encHandlerCall encRouterCaller (encFinEnum Unit) encRouterState
        (x.caller, x.request, x.state) := rfl

end CslibFrontierTests.Crypto.CascadeRouterCall
