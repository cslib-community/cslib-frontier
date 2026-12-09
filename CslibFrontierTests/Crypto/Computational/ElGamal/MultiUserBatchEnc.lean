/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify the layouts of private `enc_structure` encodings
-- `encRawMultiDDHInput`, `encRawBatchPostIn`, and `encBatchQueryStepIn` (on private structures
-- `RawMultiDDHInput`, `RawBatchPostIn`, and `BatchQueryStepIn`) in
-- `Crypto.Computational.ElGamal.MultiUser.Batch`.
import all CslibFrontier.Crypto.Computational.ElGamal.MultiUser.Batch

/-!
# Encoding layout tests for `Crypto.Computational.ElGamal.MultiUser.Batch`

Checked equalities verifying that `encRawMultiDDHInput` (`RawMultiDDHInput`) matches its former
nested `encProd` layout bit-for-bit, and verifying the purely private layouts of
`encRawBatchPostIn` (`RawBatchPostIn`, flattened) and `encBatchQueryStepIn`
(`BatchQueryStepIn`, framed over `encRawBatchPostIn`).
-/

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Turing.MultiTapeTM

example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (rawBlocks : List (List Bool × List (List Bool × List Bool))) :
    encRawMultiDDHInput F ⟨n, d, rawBlocks⟩ =
      encProd encUnary (encProd F.encDesc
        (encList (encProd encBits (encList (encProd encBits encBits))))) (n, (d, rawBlocks)) :=
  rfl

example (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (rawBlocks : List (List Bool × List (List Bool × List Bool)))
    (choice : MultiUserChoiceOut) :
    encRawBatchPostIn F ⟨n, d, rawBlocks, choice⟩ =
      encProd encUnary (encProd F.encDesc
        (encProd (encList (encProd encBits (encList (encProd encBits encBits))))
          encMultiUserChoiceOut))
        (n, (d, (rawBlocks, choice))) :=
  rfl

example (F : PrimeOrderGroupFamily) (post : RawBatchPostIn F)
    (query : MultiUserChallengeQuery) (queryIdx : ℕ) :
    encBatchQueryStepIn F ⟨post, query, queryIdx⟩ =
      encProd (encRawBatchPostIn F) (encProd encMultiUserChallengeQuery encUnary)
        (post, (query, queryIdx)) :=
  rfl

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
