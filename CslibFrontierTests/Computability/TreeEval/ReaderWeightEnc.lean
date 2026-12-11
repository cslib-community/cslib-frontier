/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Computability.TreeEval.Reader.Cert.Weight

/-!
# Encoding-preservation tests for `TreeEval.Reader.Cert.Weight`

Checked equalities confirming that all eight private `enc_structure` encodings produce the exact
same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.TreeEval.Reader Turing.MultiTapeTM

example (p k o : ℕ) :
    encHalfParams ⟨p, k, o⟩ = encNat3 (p, k, o) :=
  rfl

example (p k o : ℕ) (x : List ℕ) :
    encHalfCtx ⟨⟨p, k, o⟩, x⟩ = encProd encNat3 (encList encNat) ((p, k, o), x) :=
  rfl

example (j a : ℕ) :
    encHalfAcc ⟨j, a⟩ = encProd encNat encNat (j, a) :=
  rfl

example (p k o : ℕ) (x : List ℕ) (j a : ℕ) :
    encHalf ⟨⟨⟨p, k, o⟩, x⟩, ⟨j, a⟩⟩ =
      encProd (encProd encNat3 (encList encNat)) (encProd encNat encNat) (((p, k, o), x), (j, a)) :=
  rfl

example (p k o : ℕ) (x : List ℕ) (n : ℕ) :
    encHalfIn ⟨⟨⟨p, k, o⟩, x⟩, n⟩ =
      encProd (encProd encNat3 (encList encNat)) encNat (((p, k, o), x), n) :=
  rfl

example (p ℓ k : ℕ) :
    encWeightParams ⟨p, ℓ, k⟩ = encNat3 (p, ℓ, k) :=
  rfl

example (x y : List ℕ) :
    encWeightRegs ⟨x, y⟩ = encProd (encList encNat) (encList encNat) (x, y) :=
  rfl

example (p ℓ k : ℕ) (x y : List ℕ) :
    encWeightInput ⟨⟨p, ℓ, k⟩, ⟨x, y⟩⟩ = encWeightIn ((p, ℓ, k), x, y) :=
  rfl
