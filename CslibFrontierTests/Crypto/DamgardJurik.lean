/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.DamgardJurik
import Mathlib.Tactic.NormNum.Prime

/-!
# Damgård–Jurik encryption: checked instances

Concrete runs for the modulus `n = 15 = 3 * 5` with expansion parameter `s = 2`, so plaintexts
live in `ZMod 225` and ciphertexts in `ZMod 3375` (`2 < minFac 15 = 3`). The secret exponent is
`d = φ(15) = 8`.

1. **Extraction beyond Paillier**: `djExtract` recovers the exponents `17`, `42` and `224` of
   `(1 + 15) ^ m` modulo `3375`, and `(1 + 15) ^ 17 ≠ (1 + 15) ^ 2`, although `17 ≡ 2 mod 15`.
2. **Encryption and decryption** with the randomness `2` and `7`: decryption of `0`, `17` and
   `224`, the sum `17 + 42 = 59` and the multiple `3 * 17 = 51`; and the hypotheses of `dec_enc`
   for these parameters.
3. **The case `s = 1`** agrees with the Paillier function `L` on `(1 + 15) ^ 7`.
4. **Boundaries**: for `s = 3 = minFac 15`, `3!` is not a unit modulo `15` and the extraction
   returns a wrong exponent for `(1 + 15) ^ 3`; and the non-unit blinding factor `3` makes
   decryption of an encryption of `17` return `163`.
-/

public section

namespace CslibFrontierTests.Crypto.DamgardJurik

open Cslib.Crypto Cslib.Crypto.DamgardJurik

/-- The unit `a` of `ZMod (15 ^ 3)`, for `a` coprime to `15`. -/
@[expose] def u (a : ℕ) (h : a.Coprime (15 ^ (2 + 1)) := by decide) : (ZMod (15 ^ (2 + 1)))ˣ :=
  ZMod.unitOfCoprime a h

/-! ### Extraction beyond Paillier -/

example :
    djExtract 15 2 ((1 + 15 : ZMod (15 ^ (2 + 1))) ^ 17) = 17 ∧
      djExtract 15 2 ((1 + 15 : ZMod (15 ^ (2 + 1))) ^ 42) = 42 ∧
      djExtract 15 2 ((1 + 15 : ZMod (15 ^ (2 + 1))) ^ 224) = 224 ∧
      (1 + 15 : ZMod (15 ^ (2 + 1))) ^ 17 ≠ (1 + 15) ^ 2 := by
  decide +kernel

/-! ### Encryption and decryption -/

example :
    dec 8 (enc (0 : ZMod (15 ^ 2)) (u 7)) = 0 ∧
      dec 8 (enc (17 : ZMod (15 ^ 2)) (u 2)) = 17 ∧
      dec 8 (enc (224 : ZMod (15 ^ 2)) (u 2)) = 224 ∧
      dec 8 (enc (17 : ZMod (15 ^ 2)) (u 2) * enc 42 (u 7)) = 59 ∧
      dec 8 (enc (17 : ZMod (15 ^ 2)) (u 2) ^ 3) = 51 := by
  decide +kernel

/-- For `n = 15`, `s = 2` and `d = 8`, the hypotheses of `dec_enc` hold, so decryption inverts
encryption for every plaintext and every unit. -/
theorem dec_enc_fifteen (m : ZMod (15 ^ 2)) (r : (ZMod (15 ^ (2 + 1)))ˣ) :
    dec 8 (enc m r) = m := by
  have hs : 2 < Nat.minFac 15 := by norm_num
  have htot : Nat.totient 15 ∣ 8 := by decide
  exact dec_enc (by norm_num) hs htot (by decide) m r

/-! ### The case `s = 1` -/

example :
    (djExtract 15 1 ((1 + 15 : ZMod (15 ^ 2)) ^ 7)).val =
        (Paillier.logOneAdd 15 ((1 + 15 : ZMod (15 ^ 2)) ^ 7)).val ∧
      (djExtract 15 1 ((1 + 15 : ZMod (15 ^ 2)) ^ 7)).val = 7 := by
  decide +kernel

/-! ### Boundaries -/

/-- For `s = 3 = minFac 15`, `3!` is not coprime to `15`, and the extraction misreads the
exponent of `(1 + 15) ^ 3`. -/
theorem djExtract_three_wrong :
    ¬ (Nat.factorial 3).Coprime 15 ∧
      djExtract 15 3 ((1 + 15 : ZMod (15 ^ (3 + 1))) ^ 3) ≠ 3 := by
  refine ⟨by decide, ?_⟩
  decide +kernel

-- A non-unit blinding factor: with `r = 3`, `gcd(3, 15) = 3`, decryption of the "encryption"
-- of `17` returns `163`.
example :
    Nat.gcd 3 15 = 3 ∧
      dec (n := 15) (s := 2) 8
        ((1 + 15 : ZMod (15 ^ (2 + 1))) ^ 17 * 3 ^ (15 ^ 2)) = 163 := by
  decide +kernel

end CslibFrontierTests.Crypto.DamgardJurik
