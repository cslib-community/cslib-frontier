/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The simp set `aead_simps`

Declares the simp set `aead_simps` in a file of its own because a simp attribute cannot be applied
in the file that declares it. `CslibFrontier.Crypto.Computational.Encryption.AEADAutomation`
populates `aead_simps` and registers the companion `scoped grind` rules for symmetric authenticated
encryption, Encrypt-then-MAC, plaintext integrity, IND-CPA, and ciphertext integrity.

## Main definitions

* `aead_simps`: simplifies `SymmetricCipher` decryption/length checks, `encryptThenMAC` framed
  decryption and ciphertext-space checks, `SymmetricCPA` validity/oracle guards, and AE/1AE
  security decompositions.
-/

public meta section

/-- The simp set `aead_simps` normalizes symmetric authenticated-encryption expressions across
`SymmetricCipher` (`decryptChecked`, `ctSpace`, one-time oracle policies), `SymmetricCPA`
(`blockPairValid`, `symmetricCPAReplyOn`), `encryptThenMAC` framed decryption and ciphertext-space
checks, and `AuthenticatedEncryption` / `OneTimeAuthenticatedEncryption` decompositions. -/
register_simp_attr aead_simps

end
