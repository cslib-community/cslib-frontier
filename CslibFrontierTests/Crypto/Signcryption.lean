/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (test suite)

public import CslibFrontier.Crypto.Protocols.Signcryption

/-!
# Tests for Fixed-Group Algebraic Core of Zheng Signcryption (SDSS1 and SDSS2)

Executable `decide` checks, two-fork key extraction, and negative/forgery boundary witnesses for
`Cslib.Crypto.Protocols.Signcryption`:

1. **Completeness and `DecidableEq (Ciphertext _ _)` over `ZMod 7`:** `signcrypt1`/`unsigncrypt1`
   (`ct1Sample = ⟨0, 0, 4⟩`, `m = 4`) and `signcrypt2`/`unsigncrypt2` (`ct2Sample = ⟨1, 1, 3⟩`
   with `r = 1 ≠ 0`, `m = 5`) roundtrip concretely while distinguishing distinct ciphertexts.
2. **Two-fork sender extraction over `ZMod 7`:** equal recovered keys on distinct transcripts
   extract `xA = 3` (`3 • 2 = 6`) via `extractSK1` (`(0, 4)`, `(1, 3)`) and `extractSK2`
   (`(1, 3)`, `(3, 4)`).
3. **Negative and forgery boundaries:** zero-denominator collapses (`m = 1` for `SDSS1`, `m = 6` for
   `SDSS2`), keyless `c.s = 0` forgery `⟨4 + kdf7 0, hash7 0 4, 0⟩` rejection on both
   `unsigncrypt1` and `unsigncrypt2`, `yA`-independent `c.r = 0` rejection on `unsigncrypt2`,
   wrong-sender (`yA' = 2 • 2 ≠ 3 • 2`) and wrong-recipient (`xB' = 2 ≠ 5`) rejection, tampered
   `ct`/`r`/`s` rejection, and `g = 0` key degeneracy.
-/

namespace CslibFrontierTests.Crypto.Signcryption

open Cslib.Crypto.Protocols.Signcryption

public section

/-- Toy hash function `H7 K m = 2 * K + m + 1` over `ZMod 7`. -/
@[expose] def hash7 (K m : ZMod 7) : ZMod 7 :=
  2 * K + m + 1

/-- Toy KDF `kdf7 K = 3 * K` over `ZMod 7`. -/
@[expose] def kdf7 (K : ZMod 7) : ZMod 7 :=
  3 * K

/-- Sample `SDSS1` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 4`). -/
@[expose] def ct1Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 4

/-- Sample `SDSS2` ciphertext over `ZMod 7` (`g = 2`, `xA = 3`, `xB = 5`, `k = 5`, `m = 5`,
with nonzero commitment `r = 1`). -/
@[expose] def ct2Sample : Ciphertext (ZMod 7) 7 :=
  signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 5

/-- `SDSS1` and `SDSS2` concrete completeness, recovered key checks, and `Ciphertext`
`DecidableEq` checks over `ZMod 7`. -/
theorem sdss_completeness_and_decidable_eq :
    recoverKey1 (2 : ZMod 7) (3 • 2) 5 ct1Sample.r ct1Sample.s = (1 : ZMod 7) ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ct1Sample = some 4 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5 ct2Sample.r ct2Sample.s = (1 : ZMod 7) ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ct2Sample = some 5 ∧
      (ct1Sample = ⟨0, 0, 4⟩) ∧
      (ct2Sample = ⟨1, 1, 3⟩) ∧
      (ct1Sample ≠ ⟨0, 0, 5⟩) := by
  decide +kernel

/-- Two-fork extraction recovers `xA = 3` (`3 • 2 = 6`) for both `SDSS1` and `SDSS2` over
`ZMod 7`. -/
theorem two_fork_sender_extraction :
    recoverKey1 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 4 =
        recoverKey1 (q := 7) (2 : ZMod 7) (3 • 2) 5 1 3 ∧
      extractSK1 (q := 7) 0 4 1 3 = 3 ∧
      extractSK1 (q := 7) 0 4 1 3 • (2 : ZMod 7) = 3 • 2 ∧
      recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 1 3 =
        recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 3 4 ∧
      extractSK2 (q := 7) 1 3 3 4 = 3 ∧
      extractSK2 (q := 7) 1 3 3 4 • (2 : ZMod 7) = 3 • 2 := by
  decide +kernel

/-- Sharp negative boundaries: zero-denominator collapses (`m = 1` for `SDSS1`, `m = 6` for
`SDSS2`), `c.s = 0` keyless forgery rejection on both schemes, `c.r = 0` rejection on `SDSS2`,
wrong-sender (`yA' = 2 • 2`) and wrong-recipient (`xB' = 2`) rejection, tampered `ct`/`r`/`s`,
and `g = 0` degeneracy. -/
theorem negative_boundaries :
    (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      recoverKey1 (2 : ZMod 7) (3 • 2) 5
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).r
          (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1).s = 0 ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 (signcrypt1 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 1) = none ∧
      (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).r
          (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6).s = 0 ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 (signcrypt2 hash7 kdf7 (5 • (2 : ZMod 7)) 3 5 6) = none ∧
      recoverKey1 (2 : ZMod 7) (3 • 2) 5 (hash7 0 4) 0 = 0 ∧
      recoverKey2 (2 : ZMod 7) (3 • 2) 5 (hash7 0 4) 0 = 0 ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨4 + kdf7 0, hash7 0 4, 0⟩ = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨4 + kdf7 0, hash7 0 4, 0⟩ = none ∧
      recoverKey2 (q := 7) (2 : ZMod 7) (3 • 2) 5 0 1 = 5 • 2 ∧
      hash7 (5 • (2 : ZMod 7)) 0 = 0 ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨0 + kdf7 (5 • (2 : ZMod 7)), 0, 1⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (2 • 2) 5 ct1Sample = none ∧
      unsigncrypt2 hash7 kdf7 2 (2 • 2) 5 ct2Sample = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 2 ct1Sample = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 2 ct2Sample = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct + 1, ct1Sample.r, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r + 1, ct1Sample.s⟩ = none ∧
      unsigncrypt1 hash7 kdf7 2 (3 • 2) 5 ⟨ct1Sample.ct, ct1Sample.r, ct1Sample.s + 1⟩ = none ∧
      unsigncrypt2 hash7 kdf7 2 (3 • 2) 5 ⟨ct2Sample.ct + 1, ct2Sample.r, ct2Sample.s⟩ = none ∧
      recoverKey1 (0 : ZMod 7) (3 • 0) 5 ct1Sample.r ct1Sample.s = 0 ∧
      recoverKey2 (0 : ZMod 7) (3 • 0) 5 ct2Sample.r ct2Sample.s = 0 := by
  decide +kernel

end

end CslibFrontierTests.Crypto.Signcryption
