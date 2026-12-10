/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Native

/-!
# Encoding-preservation tests for `SIS.ModuleEncryption.Native`

Checked equalities confirming that all eleven private `enc_structure` encodings produce the exact
same bitstrings as the former nested-pair tuple encodings.
-/

open Cslib.Crypto Turing.MultiTapeTM

example (k n : ℕ) :
    encLweDims ⟨k, n⟩ = encProd encUnary encUnary (k, n) :=
  rfl

example (k n q : ℕ) :
    encLweModParams ⟨⟨k, n⟩, q⟩ = encProd (encProd encUnary encUnary) encNat ((k, n), q) :=
  rfl

example (m s e : List Bool) :
    encKeyGenPayloads ⟨m, s, e⟩ = encProd encBits (encProd encBits encBits) (m, s, e) :=
  rfl

example (k n q : ℕ) (m s e : List Bool) :
    keyGenInputEncoding ⟨⟨⟨k, n⟩, q⟩, ⟨m, s, e⟩⟩ =
      encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd encBits (encProd encBits encBits)) (((k, n), q), m, s, e) :=
  rfl

example (d q : ℕ) :
    encLenMod ⟨d, q⟩ = encProd encUnary encNat (d, q) :=
  rfl

example (d q : ℕ) (rows : List (List ℕ)) (s e : List ℤ) :
    encKeyGenCoeffIn ⟨⟨d, q⟩, rows, s, e⟩ =
      encProd (encProd encUnary encNat)
        (encProd (encList (encList encNat)) (encProd (encList encIntBin) (encList encIntBin)))
        ((d, q), rows, s, e) :=
  rfl

example (s ct : List Bool) :
    encDecryptPayloads ⟨s, ct⟩ = encProd encBits encBits (s, ct) :=
  rfl

example (k n q : ℕ) (s ct : List Bool) :
    decryptInputEncoding ⟨⟨⟨k, n⟩, q⟩, ⟨s, ct⟩⟩ =
      encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd encBits encBits) (((k, n), q), s, ct) :=
  rfl

example (k n q : ℕ) (ctRows : List (List ℕ)) (s : List ℤ) :
    encDecryptBitsIn ⟨⟨⟨k, n⟩, q⟩, ctRows, s⟩ =
      encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd (encList (encList encNat)) (encList encIntBin)) (((k, n), q), ctRows, s) :=
  rfl

example (n q : ℕ) (vRow : List ℕ) :
    encDecryptEnvHdr ⟨⟨n, q⟩, vRow⟩ =
      encProd (encProd encUnary encNat) (encList encNat) ((n, q), vRow) :=
  rfl

example (n q : ℕ) (vRow : List ℕ) (prods : List (List ℕ)) :
    decryptEnvEncoding ⟨⟨⟨n, q⟩, vRow⟩, prods⟩ =
      encProd (encProd (encProd encUnary encNat) (encList encNat)) (encList (encList encNat))
        (((n, q), vRow), prods) :=
  rfl
