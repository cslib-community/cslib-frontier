/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings
-- `encEdgeParams`, `encEdgePair`, `encEdgeIn`, `encWordsHeader`, and `encWordsIn` (on private
-- structures `EdgeParams`, `EdgePair`, `EdgeIn`, `WordsHeader`, and `WordsIn`) in
-- `Computability.PolyTime.PacketPacking` match their former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Computability.PolyTime.PacketPacking

/-!
# Encoding word-preservation tests for `PolyTime.PacketPacking`

Checked equalities verifying that the private `enc_structure` encodings `encEdgeParams`,
`encEdgePair`, `encEdgeIn`, `encWordsHeader`, and `encWordsIn` (for `EdgeParams`, `EdgePair`,
`EdgeIn`, `WordsHeader`, and `WordsIn`) produce the exact same encoded words as their former
nested `encProd` tuple encodings.
-/

namespace Cslib.PacketPacking

open Turing.MultiTapeTM

example (a r : ℕ) :
    encEdgeParams ⟨a, r⟩ = encProd encUnary encNat (a, r) := rfl

example (a r : ℕ) (rowWord colWord : List ℕ) :
    encEdgePair ⟨⟨a, r⟩, rowWord, colWord⟩ =
      encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat))
        ((a, r), (rowWord, colWord)) := rfl

example (a r : ℕ) (rowWord colWord : List ℕ) (c : ℕ) :
    encEdgeIn ⟨⟨⟨a, r⟩, rowWord, colWord⟩, c⟩ =
      encProd (encProd (encProd encUnary encNat) (encProd (encList encNat) (encList encNat)))
        encUnary (((a, r), (rowWord, colWord)), c) := rfl

example (a r : ℕ) (rowWords colWords : List (List ℕ)) :
    encWordsHeader ⟨⟨a, r⟩, rowWords, colWords⟩ =
      encProd (encProd encUnary encNat)
        (encProd (encList (encList encNat)) (encList (encList encNat)))
        ((a, r), (rowWords, colWords)) := rfl

example (a r : ℕ) (rowWords colWords : List (List ℕ)) (edges : List (ℕ × ℕ)) :
    encWordsIn ⟨⟨⟨a, r⟩, rowWords, colWords⟩, edges⟩ =
      encWordsInput (((a, r), (rowWords, colWords)), edges) := rfl

end Cslib.PacketPacking
