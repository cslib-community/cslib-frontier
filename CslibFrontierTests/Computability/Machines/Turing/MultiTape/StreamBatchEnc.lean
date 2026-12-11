/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encGatherTable` and `encGatherInput` (on private structures `GatherTable` and `GatherInput`)
-- in `Complexity.BigO.StreamBatch` match their former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamBatch

/-!
# Encoding word-preservation tests for `Complexity.BigO.StreamBatch`

Checked equalities verifying that the private `enc_structure` encodings `encGatherTable` and
`encGatherInput` (for `GatherTable` and `GatherInput`) produce bit-for-bit identical words to
their former nested `encProd` tuple encodings.
-/

namespace Turing.MultiTapeTM

example {β : Type} (encB : β ↪ List Bool) (dflt : β) (table : List β) :
    encGatherTable β encB ⟨dflt, table⟩ =
      encProd encB (encList encB) (dflt, table) := rfl

example {β : Type} (encB : β ↪ List Bool) (dflt : β) (table : List β) (queries : List ℕ) :
    encGatherInput β encB ⟨⟨dflt, table⟩, queries⟩ =
      encProd (encProd encB (encList encB)) (encList encNat) ((dflt, table), queries) := rfl

end Turing.MultiTapeTM
