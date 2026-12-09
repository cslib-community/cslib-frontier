/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encoding
-- `encViewRedInput` (on private structure `ViewRedInput`) in `Crypto.Computational.GMW.Simulator`
-- matches the former nested `encProd` layout bit-for-bit.
import all CslibFrontier.Crypto.Computational.GMW.Simulator

/-!
# Encoding word-preservation tests for `GMW.Simulator`

Checked equality verifying that the private `enc_structure` encoding `encViewRedInput` (for
`ViewRedInput`) in `CslibFrontier.Crypto.Computational.GMW.Simulator` produces the exact same
encoded words as the former nested `encProd` tuple encoding.
-/

namespace Cslib.Crypto.GMW

open Turing.MultiTapeTM

example {α γ : Type} (enc : α ↪ List Bool) (encAux : γ ↪ List Bool)
    (n : ℕ) (a : α) (w : List Bool) (aux : γ) :
    encViewRedInput α γ enc encAux ⟨n, a, w, aux⟩ =
      encProd encUnary (encProd enc (encProd encBits encAux)) (n, (a, (w, aux))) := rfl

end Cslib.Crypto.GMW
