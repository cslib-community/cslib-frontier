/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Nonce-based symmetric encryption syntax and correctness

This lightweight leaf module defines the core syntax of a deterministic nonce-based symmetric
cipher with associated data (`NonceCipher`, [BonehShoup2023], Section 5.5, printed pp. 201–202,
and Section 9.5, printed p. 378) together with its decryption-correctness predicate (`Correct`).

It publicly imports only `CslibFrontier.Init`, so protocol specifications and typed AEAD
constructions can depend on `NonceCipher` without pulling in Turing-machine encodings or
asymptotic complexity-theoretic security games (which live in
`CslibFrontier.Crypto.Computational.Encryption.NonceBased` and re-export this module).

## Main definitions

* `Cslib.Crypto.NonceCipher`: deterministic nonce-based cipher with associated data.
* `Cslib.Crypto.NonceCipher.Correct`: decryption inverts encryption on all inputs.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (syntax and correctness, printed pp. 201–202) and Section 9.5 (associated-data
  syntax, printed p. 378).
-/

public section

namespace Cslib.Crypto

/-- A deterministic nonce-based symmetric cipher with key space `K`, message space `M`,
associated-data space `D`, ciphertext space `C`, and nonce space `N` ([BonehShoup2023],
Section 5.5, printed pp. 201–202, for `D = Unit`; Section 9.5, printed p. 378, with associated
data). -/
structure NonceCipher (K M D C N : Type) where
  /-- Deterministically encrypt message `m` with associated data `d` and nonce `nonce` under key
  `k`. -/
  encrypt : K → M → D → N → C
  /-- Deterministically decrypt ciphertext `c` with associated data `d` and nonce `nonce` under
  key `k`, returning `none` on rejection. -/
  decrypt : K → C → D → N → Option M

namespace NonceCipher

variable {K M D C N : Type}

/-- Perfect decryption correctness ([BonehShoup2023], Section 5.5, printed p. 202; Section 9.5,
printed p. 378): decrypting a ciphertext under the same key, associated data, and nonce recovers
the plaintext. -/
@[expose]
def Correct (E : NonceCipher K M D C N) : Prop :=
  ∀ k m d nonce, E.decrypt k (E.encrypt k m d nonce) d nonce = some m

end NonceCipher

end Cslib.Crypto
