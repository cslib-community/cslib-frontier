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

* The bidirectional scheme over `ZMod 7` with generator `3` and keys `2`, `5`, `4`: decryption on
  every message and randomness, a two-hop chain, re-encryption there and back on every ciphertext,
  the key values, both collusion identities and a homomorphic sum.
* The unidirectional scheme over `ZMod 11` with `G = GT = ZMod 11`, multiplication as the pairing,
  generator `2` and keys `3`, `5`: both decryptions, re-encryption as an identity of ciphertexts
  on every message and randomness, a homomorphic sum re-encrypted, and the weak key.
* Negative witnesses. A wrong key decrypts to another message. The zero key gives the public key
  `0`, a first component that is always `0`, and wrong decryption, so the hypothesis `a ≠ 0`
  cannot be dropped. With the zero pairing the body of a ciphertext is the message itself: nothing
  is hidden, although decryption and re-encryption stay correct.
-/

public section

namespace CslibFrontierTests.Crypto.ProxyReEncryption

open Cslib.Crypto.ProxyReEncryption

/-! ### The bidirectional scheme over `ZMod 7` -/

/-- The public key of secret key `a` for the generator `3`. -/
def pk7 (a : ZMod 7) : ZMod 7 := a • (3 : ZMod 7)

/-- Every message is recovered under the key `2`, for every randomness. -/
example : ∀ m r : ZMod 7, BBS.dec (q := 7) 2 (BBS.enc 3 (pk7 2) m r) = m := by decide +kernel

/-- The keys: `2⁻¹ * 5 = 6`, and collusion recovers `5` from `2` and `2` from `5`. -/
example :
    BBS.rk (2 : ZMod 7) 5 = 6 ∧ (2 : ZMod 7) * BBS.rk 2 5 = 5 ∧
      (5 : ZMod 7) * (BBS.rk 2 5)⁻¹ = 2 := by
  decide +kernel

/-- Two hops, from `2` to `5` to `4`, then decryption under `4`. -/
example : ∀ m r : ZMod 7,
    BBS.dec (q := 7) 4
      (BBS.reEnc (BBS.rk (5 : ZMod 7) 4)
        (BBS.reEnc (BBS.rk (2 : ZMod 7) 5) (BBS.enc 3 (pk7 2) m r))) = m := by
  decide +kernel

/-- Re-encryption from `2` to `5` and back is the identity on every pair of group elements. -/
example : ∀ ct : ZMod 7 × ZMod 7,
    BBS.reEnc (BBS.rk (5 : ZMod 7) 2) (BBS.reEnc (BBS.rk (2 : ZMod 7) 5) ct) = ct := by
  decide +kernel

/-- The sum of the ciphertexts of `4` and `5` under the key `2`. -/
def sum7 : ZMod 7 × ZMod 7 :=
  BBS.enc (q := 7) 3 (pk7 2) 4 6 + BBS.enc (q := 7) 3 (pk7 2) 5 1

/-- The sum decrypts to `4 + 5 = 2`, also after re-encryption to `5`. -/
example :
    BBS.dec (q := 7) 2 sum7 = 2 ∧
      BBS.dec (q := 7) 5 (BBS.reEnc (BBS.rk (2 : ZMod 7) 5) sum7) = 2 := by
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

/-- The target public key of secret key `b`. -/
def pkT11 (b : ZMod 11) : ZMod 11 := b • afgh11.Z

example : afgh11.Z = 4 ∧ afgh11.rk 3 5 = 7 := by decide +kernel

/-- Both levels decrypt every message for every randomness. -/
example :
    (∀ m r : ZMod 11, afgh11.dec2 3 (afgh11.enc2 (pk11 3) m r) = m) ∧
      ∀ m r : ZMod 11, BBS.dec (q := 11) 5 (BBS.enc afgh11.Z (pkT11 5) m r) = m := by
  decide +kernel

/-- Re-encryption from `3` to `5` turns each second-level ciphertext into the first-level
ciphertext with the same message and randomness. -/
example : ∀ m r : ZMod 11,
    afgh11.reEnc (afgh11.rk 3 5) (afgh11.enc2 (pk11 3) m r) =
      BBS.enc afgh11.Z (pkT11 5) m r := by
  decide +kernel

/-- The sum of second-level ciphertexts of `5` and `9`, re-encrypted, decrypts under `5` to
`5 + 9 = 3`. -/
example :
    BBS.dec (q := 11) 5 (afgh11.reEnc (afgh11.rk 3 5)
      (afgh11.enc2 (pk11 3) 5 2 + afgh11.enc2 (pk11 3) 9 8)) = 3 := by
  decide +kernel

/-- Collusion: the delegatee `5` and the proxy compute the weak key `3⁻¹ • g = 8` of the
delegator, which decrypts every second-level ciphertext of `3`. -/
example :
    (5 : ZMod 11)⁻¹ • afgh11.rk 3 5 = 8 ∧ (3 : ZMod 11)⁻¹ • afgh11.g = 8 ∧
      ∀ m r : ZMod 11, afgh11.dec2Weak 8 (afgh11.enc2 (pk11 3) m r) = m := by
  decide +kernel

/-- A wrong key at the first level: the ciphertext of `5` for `5` decrypts under `3` to `7`. -/
example : BBS.dec (q := 11) 3 (BBS.enc (q := 11) afgh11.Z (pkT11 5) 5 2) = 7 := by
  decide +kernel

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
