/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings in
-- `Crypto.Computational.MerkleTree` match the former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Crypto.Computational.MerkleTree

/-!
# Encodings of `MerkleTree` internal polynomial-time records

Checked equalities verifying that the 7 `enc_structure` encodings in
`CslibFrontier.Crypto.Computational.MerkleTree` produce the exact same encoded words as the former
tuple encodings.
-/

open Cslib.Crypto Turing.MultiTapeTM

example (lvl path : List (List Bool)) (pos : ℕ) :
    encMerklePathState ⟨lvl, pos, path⟩ =
      encProd (encList encBits) (encProd encUnary (encList encBits)) (lvl, pos, path) := rfl

example (k : List Bool) (leaves : List (List Bool)) (i : ℕ) :
    encMerklePathIn ⟨k, leaves, i⟩ =
      encProd encBits (encProd (encList encBits) encUnary) (k, leaves, i) := rfl

example (hist : List (List Bool)) (pos : ℕ) :
    encMerkleInputsState ⟨hist, pos⟩ = encProd (encList encBits) encUnary (hist, pos) := rfl

example (k leaf : List Bool) (i : ℕ) (path : List (List Bool)) :
    encMerkleRootIn ⟨k, leaf, i, path⟩ =
      encProd encBits (encProd encBits (encProd encUnary (encList encBits)))
        (k, leaf, i, path) := rfl

example (l r : List Bool) :
    encLeafPair ⟨l, r⟩ = encProd encBits encBits (l, r) := rfl

example (p₁ p₂ : List (List Bool)) :
    encPathPair ⟨p₁, p₂⟩ = encProd (encList encBits) (encList encBits) (p₁, p₂) := rfl

example (k l₁ l₂ : List Bool) (i : ℕ) (p₁ p₂ : List (List Bool)) :
    encCollisionIn ⟨k, ⟨l₁, l₂⟩, i, ⟨p₁, p₂⟩⟩ =
      encProd encBits (encProd (encProd encBits encBits)
        (encProd encUnary (encProd (encList encBits) (encList encBits))))
        (k, (l₁, l₂), i, (p₁, p₂)) := rfl
