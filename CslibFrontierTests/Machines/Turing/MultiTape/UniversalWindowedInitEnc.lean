/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encoding `eMid` matches
-- the former nested-pair tuple encoding bit-for-bit.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedInit

/-!
# Encoding-preservation tests for `Universal.WindowedInit`

Checked equality confirming that `eMid` on `MidState` produces the exact same bitstring as the
former nested-pair tuple encoding.
-/

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Universal.Windowed

example (d : Desc) (t : ℕ) (xs : List (Option ℕ)) :
    eMid ⟨d, t, xs⟩ = encProd eDesc (encProd encUnary (encList eSym)) (d, t, xs) :=
  rfl
