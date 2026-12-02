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
2. **Malleability, failures, and commitment surjectivity:** two-time-pad mask cancellation,
   additive CCA shift `⟨ct.u, ct.v + 3⟩`, wrong-identity / wrong-key / tampered-`u` failure, and
   exhaustive surjectivity of `r ↦ (bf7.encrypt ... r 3).u` over `ZMod 7`.
3. **Degenerate `bfZero7` boundary:** breakdown of right-nondegeneracy, failure of key
   uniqueness, and wrong-identity decryption collision when `pair = 0`.
-/

namespace CslibFrontierTests.Crypto.BonehFranklinIBE

open Cslib.Crypto.BonehFranklinIBE

public section

/-- Nondegenerate `ZMod 7` pairing parameters with `g₁ = 3` and multiplication pairing. -/
@[expose] def bf7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  ⟨3, LinearMap.mul (ZMod 7) (ZMod 7)⟩

/-- Degenerate `ZMod 7` pairing parameters with `pair = 0`. -/
@[expose] def bfZero7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  ⟨3, 0⟩

/-- Injective mask function `H7 z = z + 2` on `ZMod 7`. -/
@[expose] def H7 (z : ZMod 7) : ZMod 7 :=
  z + 2

/-- Sample `BasicIdent` ciphertext for `s = 2`, `qid = 4`, `r = 5`, `m = 3`. -/
@[expose] def ct7 : Ciphertext (ZMod 7) (ZMod 7) :=
  bf7.encrypt H7 (bf7.mpk 2) 4 5 3

/-- Executable completeness, `Ciphertext` decidable equality, pairing check, and key
uniqueness over `ZMod 7`. -/
theorem bf_encrypt_decrypt_and_key_eq_zmod7 :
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

/-- Executable two-time-pad cancellation, additive malleability, wrong-identity / wrong-key /
tampered-ciphertext failures, and ephemeral `ct.u` surjectivity over `ZMod 7`. -/
theorem bf_malleability_failures_and_u_surj_zmod7 :
    (bf7.encrypt H7 (bf7.mpk 2) 4 5 6).v - (bf7.encrypt H7 (bf7.mpk 2) 4 5 1).v = 6 - 1 ∧
      bf7.decrypt H7 (extractKey (2 : ZMod 7) 4) ⟨ct7.u, ct7.v + 3⟩ = 3 + 3 ∧
      bf7.decrypt H7 (extractKey (2 : ZMod 7) 5) ct7 ≠ 3 ∧
      bf7.decrypt H7 (extractKey (3 : ZMod 7) 4) ct7 ≠ 3 ∧
      bf7.decrypt H7 (extractKey (2 : ZMod 7) 4) ⟨ct7.u + 1, ct7.v⟩ ≠ 3 ∧
      Finset.univ.image (fun r : ZMod 7 => (bf7.encrypt H7 (bf7.mpk 2) 4 r 3).u) =
        Finset.univ := by
  decide

/-- Degenerate `pair = 0` boundary: nondegeneracy and key uniqueness fail, and a wrong-identity
key decrypts `bfZero7` ciphertexts. -/
theorem bf_zeroPair_degenerate_boundary_zmod7 :
    (∃ y : ZMod 7, bfZero7.pair bfZero7.g₁ y = 0 ∧ y ≠ 0) ∧
      (∀ sk : ZMod 7, bfZero7.pair bfZero7.g₁ sk = bfZero7.pair (bfZero7.mpk 2) 4) ∧
      (extractKey (2 : ZMod 7) (5 : ZMod 7) ≠ extractKey (2 : ZMod 7) 4) ∧
      bfZero7.decrypt H7 (extractKey (2 : ZMod 7) 5)
          (bfZero7.encrypt H7 (bfZero7.mpk 2) 4 5 3) =
        3 := by
  decide

end

end CslibFrontierTests.Crypto.BonehFranklinIBE
