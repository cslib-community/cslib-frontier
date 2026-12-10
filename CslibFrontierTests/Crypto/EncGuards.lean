/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that private `enc_structure` encodings across Merkle,
-- Module-LWE/SIS, AnonymousToken, and UOV match their former nested `encProd` layouts bit-for-bit.
import all CslibFrontier.Crypto.Computational.MerkleSignature.Security
import all CslibFrontier.Crypto.Computational.MerkleTree
import all CslibFrontier.Crypto.Computational.SIS.Module.MatrixSampling
import all CslibFrontier.Crypto.Computational.SIS.ModuleEncryption.Native
import all CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
import all CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.SimLoops
import all CslibFrontier.Crypto.Protocols.UOV.HashAndSignPolyTime.SaltedPrograms

/-!
# Encoding word-preservation tests for Merkle, Module-Lattice, AnonymousToken, and UOV

Checked `rfl` equalities verifying that private `enc_structure` encodings in
`MerkleSignature.Security`, `MerkleTree`, `SIS.ModuleEncryption.Native`,
`SIS.Module.MatrixSampling`, `AnonymousToken.ROBridgePolyTime.Core`,
`AnonymousToken.UnlinkabilityPolyTime.SimLoops`, and `UOV.HashAndSignPolyTime.SaltedPrograms`
produce the exact same bitstrings as their former nested `encProd` tuple encodings.
-/

namespace CslibFrontierTests.Crypto.EncGuards

open Turing.MultiTapeTM

section MerkleSignature
open Cslib.Crypto.MerkleSignature

example (n : ℕ) (vk : List Bool) :
    encPlantedHeader ⟨n, vk⟩ = encProd encUnary encBits (n, vk) := rfl

example (n : ℕ) (vk : List Bool) (leaf : ℕ) :
    encPlantedTarget ⟨⟨n, vk⟩, leaf⟩ =
      encProd (encProd encUnary encBits) encUnary ((n, vk), leaf) := rfl

example (n : ℕ) (vk : List Bool) (leaf : ℕ) (k : List Bool)
    (keys : List (List Bool × List Bool)) :
    encPlantedCaller ⟨⟨⟨n, vk⟩, leaf⟩, k, keys⟩ =
      encProd (encProd (encProd encUnary encBits) encUnary)
        (encProd encBits (encList (encProd encBits encBits)))
        (((n, vk), leaf), (k, keys)) := rfl

end MerkleSignature

section MerkleAndModule
open Cslib.Crypto

example (lvl path : List (List Bool)) (pos : ℕ) :
    encMerklePathState ⟨lvl, pos, path⟩ =
      encProd (encList encBits) (encProd encUnary (encList encBits)) (lvl, pos, path) := rfl

example (k : List Bool) (leaves : List (List Bool)) (i : ℕ) :
    encMerklePathIn ⟨k, leaves, i⟩ =
      encProd encBits (encProd (encList encBits) encUnary) (k, leaves, i) := rfl

example (k n : ℕ) :
    encLweDims ⟨k, n⟩ = encProd encUnary encUnary (k, n) := rfl

example (k n q : ℕ) :
    encLweModParams ⟨⟨k, n⟩, q⟩ = encProd (encProd encUnary encUnary) encNat ((k, n), q) := rfl

example (m s e : List Bool) :
    encKeyGenPayloads ⟨m, s, e⟩ = encProd encBits (encProd encBits encBits) (m, s, e) := rfl

example (k n q : ℕ) (m s e : List Bool) :
    keyGenInputEncoding ⟨⟨⟨k, n⟩, q⟩, ⟨m, s, e⟩⟩ =
      encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd encBits (encProd encBits encBits)) (((k, n), q), m, s, e) := rfl

example (d q : ℕ) :
    encLenMod ⟨d, q⟩ = encProd encUnary encNat (d, q) := rfl

example (d q : ℕ) (rows : List (List ℕ)) (s e : List ℤ) :
    encKeyGenCoeffIn ⟨⟨d, q⟩, rows, s, e⟩ =
      encProd (encProd encUnary encNat)
        (encProd (encList (encList encNat)) (encProd (encList encIntBin) (encList encIntBin)))
        ((d, q), rows, s, e) := rfl

example (s ct : List Bool) :
    encDecryptPayloads ⟨s, ct⟩ = encProd encBits encBits (s, ct) := rfl

example (k n q : ℕ) (s ct : List Bool) :
    decryptInputEncoding ⟨⟨⟨k, n⟩, q⟩, ⟨s, ct⟩⟩ =
      encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd encBits encBits) (((k, n), q), s, ct) := rfl

example (k n q : ℕ) (ctRows : List (List ℕ)) (s : List ℤ) :
    encDecryptBitsIn ⟨⟨⟨k, n⟩, q⟩, ctRows, s⟩ =
      encProd (encProd (encProd encUnary encUnary) encNat)
        (encProd (encList (encList encNat)) (encList encIntBin)) (((k, n), q), ctRows, s) := rfl

example (n q : ℕ) (vRow : List ℕ) :
    encDecryptEnvHdr ⟨⟨n, q⟩, vRow⟩ =
      encProd (encProd encUnary encNat) (encList encNat) ((n, q), vRow) := rfl

example (n q : ℕ) (vRow : List ℕ) (prods : List (List ℕ)) :
    decryptEnvEncoding ⟨⟨⟨n, q⟩, vRow⟩, prods⟩ =
      encProd (encProd (encProd encUnary encNat) (encList encNat)) (encList (encList encNat))
        (((n, q), vRow), prods) := rfl

example (rows cols deg bitWidth : ℕ) :
    encSamplerParams ⟨rows, cols, deg, bitWidth⟩ =
      encProd encUnary (encProd encUnary (encProd encUnary encUnary))
        (rows, cols, deg, bitWidth) := rfl

example (rows cols deg modulus : ℕ) (coeffs : List (List (List ℕ))) :
    encExpandInput ⟨rows, cols, deg, modulus, coeffs⟩ =
      encProd encUnary
        (encProd encUnary
          (encProd encUnary (encProd encNat (encList (encList (encList encNat))))))
        (rows, cols, deg, modulus, coeffs) := rfl

end MerkleAndModule

section AnonymousToken
open Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.Unlinkability

example (d : ℕ) (n : ℕ) (iv : List Bool) (openKeys coms : List (List Bool))
    (hidden : Fin (2 ^ d)) (tr : WordLeafTrace d) :
    encCollectOpenIn d ⟨n, iv, openKeys, coms, hidden, tr⟩ =
      encProd encUnary (encProd encBits (encProd (encList encBits) (encProd (encList encBits)
        (encProd (encFinEnum (Fin (2 ^ d))) (encWordLeafTrace d)))))
        (n, iv, openKeys, coms, hidden, tr) := rfl

example (n : ℕ) (hs : WordUnlinkHidingState) (cStar : List Bool) :
    encResumeAfterComCtx ⟨n, hs, cStar⟩ =
      encProd encUnary (encProd encWordUnlinkHidingState encBits) (n, hs, cStar) := rfl

end AnonymousToken

section UOV
open Cslib.Crypto.UOV.HashAndSign

example (secParam : ℕ) (pk coins : List Bool) :
    encSaltedPSCaller ⟨secParam, pk, coins⟩ =
      encProd encUnary (encProd encBits encBits) (secParam, pk, coins) := rfl

example (secParam : ℕ) (pk target : List Bool) (guess : ℕ) (coins : List Bool) :
    encSaltedInvCaller ⟨secParam, pk, target, guess, coins⟩ =
      encProd encUnary (encProd encBits (encProd encBits (encProd encUnary encBits)))
        (secParam, pk, target, guess, coins) := rfl

end UOV

end CslibFrontierTests.Crypto.EncGuards
