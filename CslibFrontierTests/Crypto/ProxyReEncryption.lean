/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.ProxyReEncryption
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Proxy re-encryption: checked instances

An ordinary `module` client of `CslibFrontier.Crypto.Computational.ProxyReEncryption`. The checks
are by `decide +kernel`, because inverses in `ZMod q` do not reduce under plain `decide`.

* Bidirectional scheme (`ZMod 7`, generator `3`): a minimal single-point re-encryption/decryption
  executability check, plus negative/boundary witnesses for a wrong secret key and the zero key
  (showing `a ≠ 0` cannot be dropped).
* Unidirectional scheme (`ZMod 11`, `G = GT = ZMod 11`, multiplication pairing, generator `2`):
  the concrete non-vacuity instance `afgh11`, a minimal target-generator/re-encryption-key
  executability check, the zero-key witness at level 2, and `zeroPairing11` (showing that with the
  zero pairing the ciphertext body is the message itself while correctness identities still hold).
-/

public section

namespace CslibFrontierTests.Crypto.ProxyReEncryption

open Cslib.Crypto.ProxyReEncryption

/-! ### The bidirectional scheme over `ZMod 7` -/

/-- The public key of secret key `a` for the generator `3`. -/
def pk7 (a : ZMod 7) : ZMod 7 := a • (3 : ZMod 7)

/-- Minimal executability check: a re-encrypted ciphertext of `4` from `2` to `5` decrypts to
`4`. -/
example :
    BBS.dec (q := 7) 5 (BBS.reEnc (BBS.rk (2 : ZMod 7) 5) (BBS.enc (q := 7) 3 (pk7 2) 4 6)) =
      4 := by
  decide +kernel

/-- A wrong key decrypts to another message: the ciphertext of `4` for `2` decrypts under `5`
to `5`. -/
example : BBS.dec (q := 7) 5 (BBS.enc (q := 7) 3 (pk7 2) 4 6) = 5 := by decide +kernel

/-- The zero key: the public key is `0`, the first component of every ciphertext is `0`, the
ciphertext of `4` decrypts to `1`, and the re-encryption key to any party is `0`. -/
example :
    pk7 0 = 0 ∧ (∀ m r : ZMod 7, (BBS.enc 3 (pk7 0) m r).fst = 0) ∧
      BBS.dec (q := 7) 0 (BBS.enc (q := 7) 3 (pk7 0) 4 6) = 1 ∧ BBS.rk (0 : ZMod 7) 5 = 0 := by
  decide +kernel

/-! ### The unidirectional scheme over `ZMod 11` -/

/-- `G = GT = ZMod 11` with multiplication as the pairing and generator `2`, so `Z = 4`. -/
def afgh11 : AFGH.Params 11 (ZMod 11) (ZMod 11) where
  g := 2
  pair := LinearMap.mul (ZMod 11) (ZMod 11)

/-- The public key of secret key `a`. -/
def pk11 (a : ZMod 11) : ZMod 11 := a • afgh11.g

/-- Minimal executability check: `afgh11.Z = 4` and `afgh11.rk 3 5 = 7`. -/
example : afgh11.Z = 4 ∧ afgh11.rk 3 5 = 7 := by decide +kernel

/-- The zero key at the second level: the ciphertext of `5` decrypts to `2`. -/
example : afgh11.dec2 0 (afgh11.enc2 (pk11 0) 5 2) = 2 := by decide +kernel

/-- `afgh11` with the zero pairing. -/
def zeroPairing11 : AFGH.Params 11 (ZMod 11) (ZMod 11) :=
  { afgh11 with pair := 0 }

/-- With the zero pairing nothing is hidden: the body of every ciphertext is the message. The
correctness identities do not need a nondegenerate pairing, so re-encryption and decryption still
return the message. -/
example :
    (∀ m r : ZMod 11, (zeroPairing11.enc2 (pk11 3) m r).snd = m) ∧
      ∀ m r : ZMod 11,
        BBS.dec (q := 11) 5 (zeroPairing11.reEnc (zeroPairing11.rk 3 5)
          (zeroPairing11.enc2 (pk11 3) m r)) = m := by
  decide +kernel

end CslibFrontierTests.Crypto.ProxyReEncryption
