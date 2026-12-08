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

Checked equalities confirming that `encEvalGatePar`, `encGarbleInput`, `encRowArgs`, and
`encRowInput` produce the exact same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Crypto.Garbling Cslib.Crypto.Garbling.PointPermute Turing.MultiTapeTM

example (k w : ℕ) (body : List Bool) :
    encEvalGatePar ⟨k, w, body⟩ = encProd encUnary (encProd encUnary encBits) (k, w, body) :=
  rfl

example (k : ℕ) (f : ValidCircuit) (coins : List Bool) :
    encGarbleInput ⟨k, f, coins⟩ =
      encProd encUnary (encProd encValidCircuit encBits) (k, f, coins) :=
  rfl

example (g a b i : ℕ) :
    encRowArgs ⟨g, a, b, i⟩ =
      encProd encUnary (encProd encUnary (encProd encUnary encUnary)) (g, a, b, i) :=
  rfl

example (k : ℕ) (f : ValidCircuit) (coins : List Bool) (g a b i : ℕ) :
    encRowInput ⟨⟨k, f, coins⟩, ⟨g, a, b, i⟩⟩ =
      encProd (encProd encUnary (encProd encValidCircuit encBits))
        (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))
        ((k, f, coins), (g, a, b, i)) :=
  rfl
