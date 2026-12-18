/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Canright

/-!
# Collected results: FIPS 197 AES S-box equivalence of OpenTitan's Canright composite-field circuit
-/

register_result "fips197-aes-canright-sbox-equivalence" where
  title := "OpenTitan's Canright composite-field S-box agrees with the FIPS 197 AES S-box and is \
    invertible on every byte"
  topic := "cryptography"
  sources := [
    { paper := NIST2023FIPS197,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Crypto.AES.Canright.sbox_eq,
    Cslib.Crypto.AES.Canright.invSbox_sbox,
    Cslib.Crypto.AES.Canright.sbox_invSbox
  ]
  scope := "Kernel-checked exhaustive byte equivalence between OpenTitan's Canright tower-field \
    AES S-box transcription (GF(2⁸) ⊃ GF(2⁴) ⊃ GF(2²) normal-basis arithmetic from \
    lowRISC/opentitan aes_sbox_canright_pkg.sv / aes_sbox_canright.sv, commit 5b9b6845) and \
    Cslib.Crypto.AES.sbox (the FIPS 197 GF(2⁸) inverse plus affine map). sbox_eq holds on every \
    natural number via its low 8 bits; invSbox_sbox and sbox_invSbox establish two-sided \
    invertibility on every byte x < 256. Covers the S-box layer rather than full AES round-key \
    expansion or PRP security."
