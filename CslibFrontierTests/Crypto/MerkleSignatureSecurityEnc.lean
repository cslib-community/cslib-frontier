/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encPlantedHeader`, `encPlantedTarget`, and `encPlantedCaller` (on private structures
-- `PlantedHeader`, `PlantedTarget`, and `PlantedCaller`) in `MerkleSignature.Security` match
-- their former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Crypto.Computational.MerkleSignature.Security

/-!
# Encoding word-preservation tests for `MerkleSignature.Security`

Checked equalities verifying that the private `enc_structure` encodings `encPlantedHeader`,
`encPlantedTarget`, and `encPlantedCaller` (for `PlantedHeader`, `PlantedTarget`, and
`PlantedCaller`) produce the exact same encoded words as their former nested `encProd` tuple
encodings.
-/

namespace Cslib.Crypto.MerkleSignature

open Turing.MultiTapeTM

example (n : ℕ) (vk : List Bool) :
    encPlantedHeader ⟨n, vk⟩ = encProd encUnary encBits (n, vk) := rfl

example (n : ℕ) (vk : List Bool) (leaf : ℕ) :
    encPlantedTarget ⟨⟨n, vk⟩, leaf⟩ =
      encProd (encProd encUnary encBits) encUnary ((n, vk), leaf) := rfl

example (n : ℕ) (vk : List Bool) (leaf : ℕ) (k : List Bool)
    (keys : List (List Bool × List Bool)) :
    encPlantedCaller ⟨⟨⟨n, vk⟩, leaf⟩, k, keys⟩ =
      encProd (encProd (encProd encUnary encBits) encUnary)
        (encProd encBits (encList (encProd encBits encBits)))
        (((n, vk), leaf), (k, keys)) := rfl

end Cslib.Crypto.MerkleSignature
