/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.BonehFranklinIBE

/-!
# Tests for Boneh–Franklin `BasicIdent`

Executable concrete checks over `ZMod 7` using `LinearMap.mul (ZMod 7) (ZMod 7)` for
`Cslib.Crypto.BonehFranklinIBE`:

1. **Completeness, pairing verification, and key uniqueness:** exhaustive `∀ r m : ZMod 7`
   correctness at `(s = 2, qid = 4)`, `Ciphertext` `DecidableEq`, `pair_extractKey`, and
   uniqueness of `extractKey` under nondegenerate `pair`.
2. **Wrong-key failures and commitment surjectivity:** wrong-identity, wrong-master-secret,
   general mismatched-key, and tampered-`u` decryption failures, plus exhaustive surjectivity of
   `r ↦ (bf7.encrypt ... r 3).u` over `ZMod 7`.
3. **Boundary regimes:** `r = 0` collapse (`ct.u = 0` and every `sk` recovers `m`) and
   degenerate `bfZero7` (`pair = 0`) failure of right-nondegeneracy, key uniqueness, and
   wrong-identity rejection.
-/

-- This test module exports no public fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehFranklinIBE

open Cslib.Crypto.BonehFranklinIBE

/-- Nondegenerate `ZMod 7` pairing parameters with `g₁ = 3` and multiplication pairing. -/
private def bf7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  ⟨3, LinearMap.mul (ZMod 7) (ZMod 7)⟩

/-- Degenerate `ZMod 7` pairing parameters with `pair = 0`. -/
private def bfZero7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  ⟨3, 0⟩

/-- Injective mask function `H7 z = z + 2` on `ZMod 7`. -/
private def H7 (z : ZMod 7) : ZMod 7 :=
  z + 2

/-- Sample `BasicIdent` ciphertext for `s = 2`, `qid = 4`, `r = 5`, `m = 3`. -/
private def ct7 : Ciphertext (ZMod 7) (ZMod 7) :=
  bf7.encrypt H7 (bf7.mpk 2) 4 5 3

/-- Executable completeness, `Ciphertext` decidable equality, pairing check, and key
uniqueness over `ZMod 7`. -/
example :
    bf7.mpk 2 = 6 ∧
      extractKey (2 : ZMod 7) (4 : ZMod 7) = 1 ∧
      ct7 ≠ ⟨ct7.u, ct7.v + 1⟩ ∧
      (∀ r m : ZMod 7,
        bf7.decrypt H7 (extractKey (2 : ZMod 7) 4)
          (bf7.encrypt H7 (bf7.mpk 2) 4 r m) = m) ∧
      bf7.pair bf7.g₁ (extractKey (2 : ZMod 7) 4) = bf7.pair (bf7.mpk 2) 4 ∧
      (∀ sk : ZMod 7,
        bf7.pair bf7.g₁ sk = bf7.pair (bf7.mpk 2) 4 →
          sk = extractKey (2 : ZMod 7) 4) := by
  decide

/-- Executable wrong-identity, wrong-master-secret, general mismatched-key, and tampered-`u`
decryption failures, plus ephemeral `ct.u` surjectivity over `ZMod 7`. -/
example :
    bf7.decrypt H7 (extractKey (2 : ZMod 7) 5) ct7 ≠ 3 ∧
      bf7.decrypt H7 (extractKey (3 : ZMod 7) 4) ct7 ≠ 3 ∧
      (∀ sk : ZMod 7,
        bf7.pair bf7.g₁ sk ≠ bf7.pair (bf7.mpk 2) 4 → bf7.decrypt H7 sk ct7 ≠ 3) ∧
      bf7.decrypt H7 (extractKey (2 : ZMod 7) 4) ⟨ct7.u + 1, ct7.v⟩ ≠ 3 ∧
      Finset.univ.image (fun r : ZMod 7 => (bf7.encrypt H7 (bf7.mpk 2) 4 r 3).u) =
        Finset.univ := by
  decide

/-- Zero-randomness boundary: `r = 0` collapses `ct.u` to `0`, so every `sk` recovers `m`. -/
example :
    (bf7.encrypt H7 (bf7.mpk 2) 4 0 3).u = 0 ∧
      (∀ sk : ZMod 7, bf7.decrypt H7 sk (bf7.encrypt H7 (bf7.mpk 2) 4 0 3) = 3) := by
  decide

/-- Degenerate `pair = 0` boundary: nondegeneracy and key uniqueness fail, and a wrong-identity
key decrypts `bfZero7` ciphertexts. -/
example :
    (∃ y : ZMod 7, bfZero7.pair bfZero7.g₁ y = 0 ∧ y ≠ 0) ∧
      (∀ sk : ZMod 7, bfZero7.pair bfZero7.g₁ sk = bfZero7.pair (bfZero7.mpk 2) 4) ∧
      (extractKey (2 : ZMod 7) (5 : ZMod 7) ≠ extractKey (2 : ZMod 7) 4) ∧
      bfZero7.decrypt H7 (extractKey (2 : ZMod 7) 5)
          (bfZero7.encrypt H7 (bfZero7.mpk 2) 4 5 3) =
        3 := by
  decide

end CslibFrontierTests.Crypto.BonehFranklinIBE
