/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encMerklePathState` and `encMerklePathIn` in `Crypto.Computational.MerkleTree` match the
-- former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Crypto.Computational.MerkleTree

/-!
# Encodings of `MerkleTree` internal polynomial-time records

Checked equalities verifying that `encMerklePathState` and `encMerklePathIn` in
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
