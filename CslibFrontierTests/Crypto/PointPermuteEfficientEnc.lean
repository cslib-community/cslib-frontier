/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Crypto.Primitives.Garbling.PointPermute.Efficient

/-!
# Encoding-preservation tests for `Crypto.Primitives.Garbling.PointPermute.Efficient`

Checked equality confirming that `encEvalGatePar` produces the exact same bitstring as the former
nested-pair tuple encoding.
-/

open Cslib.Crypto.Garbling Cslib.Crypto.Garbling.PointPermute Turing.MultiTapeTM

example (k w : ℕ) (body : List Bool) :
    encEvalGatePar ⟨k, w, body⟩ = encProd encUnary (encProd encUnary encBits) (k, w, body) :=
  rfl
