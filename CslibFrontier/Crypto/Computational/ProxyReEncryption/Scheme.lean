/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxyReEncryption
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Proxy Re-Encryption Schemes (`BBS` and `AFGH`)

This module lifts the fixed-group algebraic identities of
`CslibFrontier/Crypto/Computational/ProxyReEncryption.lean` to uniform strict-PPT (`IsPPTOn` /
`ComputableInPolyTime`) word-level algorithms with support-level decryption, re-encryption, and
collusion correctness over `PrimeOrderGroupFamily` and `PairingGroupFamily`:

1. **Bidirectional Blaze–Bleumer–Strauss (`Cslib.Crypto.ProxyReEncryption.BBS`)** over a
   `PrimeOrderGroupFamily` `F`: single-key and fixed two-party key generation (`bbsKeyGen`,
   `bbsPreKeyGen`), re-keying (`bbsReKeyGen`), encoded group-element encryption/re-encryption/
   decryption (`bbsEncryptEncoded`, `bbsReEncrypt`, `bbsDecryptEncoded`), single-bit interfaces
   using `PrimeOrderGroupFamily.encodeBit`, and framed bitwise word operations (`bbsWordEncrypt`,
   `bbsWordReEncrypt`, `bbsWordDecrypt`).
2. **Unidirectional Ateniese–Fu–Green–Hohenberger (`Cslib.Crypto.ProxyReEncryption.AFGH`)** over a
   `PairingGroupFamily` `P` (requiring `P.G₁ = P.G₀.self` for level-1 and re-encryption
   correctness): key and re-key generation (`afghKeyGen`, `afghReKeyGen`, `afghTargetPk`), level-1
   and level-2 encoded/bit/word encryption, re-encryption, decryption, proxy-delegatee collusion
   weak-key recovery (`afghColludeWeakKey`, `afghDecrypt₂WeakEncoded`), and fixed-party published
   re-key bundle generators (`afghLevel1PreKeyGen`, `afghLevel2PreKeyGen`).

## Main definitions

* `Cslib.Crypto.ProxyReEncryption.BBS.bbsKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsReKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsDecryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordDecrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsPreKeyGen`: word-level `BBS` algorithms and two-party
  published-re-key bundle generator.
* `Cslib.Crypto.ProxyReEncryption.AFGH.afghKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghReKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghEncrypt₁Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₁Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghEncrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghColludeWeakKey`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₂WeakEncoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordEncrypt₁`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordEncrypt₂`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₁`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₂`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghLevel1PreKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghLevel2PreKeyGen`: word-level `AFGH` algorithms and
  fixed-party published-re-key bundle generators.

## Main results

* `Cslib.Crypto.ProxyReEncryption.BBS.bbsDecryptEncoded_bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsReEncrypt_bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsDecryptEncoded_bbsReEncrypt_bbsEncryptEncoded`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordDecrypt_bbsWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.bbsWordDecrypt_bbsWordReEncrypt_bbsWordEncrypt`:
  encoded and multi-bit word correctness and re-encryption correctness for `BBS`.
* `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₁Encoded_afghEncrypt₁Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghReEncrypt_afghEncrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₁Encoded_afghReEncrypt_afghEncrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₂Encoded_afghEncrypt₂Encoded`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₁_afghWordEncrypt₁`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₂_afghWordEncrypt₂`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.afghWordDecrypt₁_afghWordReEncrypt_afghWordEncrypt₂`, and
`Cslib.Crypto.ProxyReEncryption.AFGH.afghDecrypt₂WeakEncoded_afghColludeWeakKey_afghEncrypt₂Encoded`
  for encoded, multi-bit word, re-encryption, and collusion weak-key decryption correctness.
* `Cslib.Crypto.ProxyReEncryption.BBS.isPPTOn_bbsKeyGen`,
  `Cslib.Crypto.ProxyReEncryption.BBS.isPPTOn_bbsWordEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.computableInPolyTime_bbsWordReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.BBS.computableInPolyTime_bbsWordDecrypt`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.isPPTOn_afghWordEncrypt₁`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.isPPTOn_afghWordEncrypt₂`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.computableInPolyTime_afghWordReEncrypt`,
  `Cslib.Crypto.ProxyReEncryption.AFGH.computableInPolyTime_afghWordDecrypt₂`: uniform strict-PPT
  and deterministic polynomial-time certificates.

## References

* M. Blaze, G. Bleumer, and M. Strauss, "Divertible Protocols and Atomic Proxy Cryptography",
  EUROCRYPT 1998.
* G. Ateniese, K. Fu, M. Green, and S. Hohenberger, "Improved Proxy Re-Encryption Schemes with
  Applications to Secure Distributed Storage", NDSS 2005.
-/

public section

namespace Cslib.Crypto.ProxyReEncryption

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared bundle encodings and private efficiency/correctness helpers -/

section SharedHelpers

/-- Nested `encProd` word encoding of three bit strings (two-party published re-key bundles). -/
abbrev encPreTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Nested `encProd` word encoding of four bit strings (`AFGH` level-1 published re-key bundles). -/
abbrev encPreQuad : (List Bool × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits encPreTriple

private theorem natCast_modInv_prime {q a : ℕ} (hq : q.Prime) (ha1 : 1 ≤ a) (hlt : a < q) :
    ((BinaryGcd.modInv a q : ℕ) : ZMod q) = (a : ZMod q)⁻¹ :=
  BinaryGcd.natCast_modInv_eq_inv hq.pos
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha1 hlt)).symm

private theorem decide_ne_encode_zero_of_eq_bit (F : PrimeOrderGroupFamily) (d : F.Desc)
    {w : List Bool} {b : Bool} (hw : w = F.encode d (F.bitElement d b)) :
    decide (w ≠ F.encode d 0) = b := by
  rw [hw]
  cases b <;> simp [PrimeOrderGroupFamily.bitElement, (F.encode_injective d).eq_iff,
    F.generator_ne_zero d]

private theorem computableInPolyTime_keyedBitwiseMap {β : Type} {encB : β ↪ List Bool}
    {stepFn : ℕ → List Bool → List Bool → β}
    (hstepFn : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => stepFn x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encB) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => (frames x.2.2).map (stepFn x.1 x.2.1))
      (encKeyedInput encBits) (encList encB) := by
  let E := encKeyedInput encBits
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hframes := computableInPolyTime_frames.comp hrest.snd'
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × List Bool => stepFn q.1.1 q.1.2.1 q.2)
      (encProd E encBits) encB := by
    have hin := ComputableInPolyTime.fst E encBits
    exact hstepFn.comp (hin.fst'.prod (hin.snd'.fst'.prod (ComputableInPolyTime.snd E encBits)))
  exact ComputableInPolyTime.mapWithInput hframes hstep

private theorem computableInPolyTime_keyedBitwiseReEncrypt
    {reEnc : ℕ → List Bool → List Bool → List Bool}
    (hre : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => reEnc x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bitwiseReEncrypt (reEnc x.1) x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  (computableInPolyTime_keyedBitwiseMap hre).encoding_comp

private theorem computableInPolyTime_keyedBitwiseDecrypt
    {decBit : ℕ → List Bool → List Bool → Bool}
    (hdec : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => decBit x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBool) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bitwiseDecrypt (decBit x.1) x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  ComputableInPolyTime.listToBits.comp (computableInPolyTime_keyedBitwiseMap hdec)

private theorem isPPTOn_bitOfEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {encFn : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    (henc : IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => encFn x.1 x.2.1 x.2.2)) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => encFn x.1 x.2.1 (F.encodeBit (d x.1) x.2.2)) := by
  have := F.computableInPolyTime_encodeBit
  dsimp only [encKeyedInput] at henc ⊢
  realize_ppt

private theorem computableInPolyTime_decBitOfEncoded {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {decFn : ℕ → List Bool → List Bool → List Bool}
    (hdec : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => decFn x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => decide (decFn x.1 x.2.1 x.2.2 ≠ F.encode (d x.1) 0))
      (encKeyedInput encBits) encBool := by
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  exact (ComputableInPolyTime.decide_not
    (ComputableInPolyTime.decide_eq' hdec (F.computableInPolyTime_encode_zero hd1))).of_enc_eq
    fun _ => by simp

private theorem isPPTOn_twoKeys
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {post : (ℕ × (List Bool × List Bool)) × (List Bool × List Bool) → List Bool × List Bool}
    (hkg : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hpost : ComputableInPolyTime post
      (encProd (encProd encUnary (encProd encBits encBits)) (encProd encBits encBits))
      (encProd encBits encBits)) :
    IsPPTOn encUnary (encProd encBits encBits) (fun n => do
      let keysA ← keyGen n
      let keysB ← keyGen n
      return post ((n, keysA), keysB)) := by
  realize_ppt

private theorem isPPTOn_preEncryptUndelimit {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encFn : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (henc : IsPPTOn (encKeyedInput encMsg) encBits (fun x => encFn x.1 x.2.1 x.2.2)) :
    IsPPTOn (encKeyedInput encMsg) encBits
      (fun x : ℕ × List Bool × Msg => encFn x.1 (undelimit x.2.1) x.2.2) := by
  dsimp only [encKeyedInput] at henc ⊢
  realize_ppt

private theorem isPPTOn_elGamalMaskEncrypt (F : PrimeOrderGroupFamily) (C : F.Companion)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits (fun x : ℕ × List Bool × List Bool => do
      let r ← F.sampleExp x.1 (d x.1)
      let c₁ := F.smul (d x.1, r, dropDelimited x.2.1)
      let c₂ := C.toFamily.add (d x.1, x.2.2,
        C.toFamily.smul (d x.1, r, C.toFamily.encode (d x.1) (C.generator (d x.1))))
      return encProd encBits encBits (c₁, c₂)) := by
  have := hd
  have hc₁ : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => F.smul (d q.1.1, q.2, dropDelimited q.1.2.1))
      (encProd (encKeyedInput encBits) encNat) encBits := by
    dsimp only [encKeyedInput]; polytime
  have hc₂ : ComputableInPolyTime
      (fun q : (ℕ × List Bool × List Bool) × ℕ => C.toFamily.add (d q.1.1, q.1.2.2,
        C.toFamily.smul (d q.1.1, q.2, C.toFamily.encode (d q.1.1) (C.generator (d q.1.1)))))
      (encProd (encKeyedInput encBits) encNat) encBits := by
    dsimp only [encKeyedInput]; polytime
  exact (F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
    (hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits)))).bind_with
    (hc₁.prod hc₂).encoding_comp.isPPTOn

private theorem computableInPolyTime_reKeyExp {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool =>
        BinaryGcd.modInv (ofBits x.2.1) (F.order (d x.1)) * ofBits x.2.2 % F.order (d x.1))
      (encKeyedInput encBits) encNat := by
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hord := F.computableInPolyTime_order.comp
    (hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits)))
  exact ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.binary_modInv' (ComputableInPolyTime.bitsToNat.comp hrest.fst') hord)
      (ComputableInPolyTime.bitsToNat.comp hrest.snd')) hord

private theorem isPPTOn_preKeyBundle2
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {reKeyGen : ℕ → List Bool → List Bool → List Bool}
    (hkg : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hrk : ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => reKeyGen x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits) :
    IsPPTOn encUnary (encProd encBits encBits) (fun n => do
      let keysA ← keyGen n
      let keysB ← keyGen n
      let rkAB := reKeyGen n keysA.2 keysB.2
      return (encProd encBits (encProd encBits encBits) (keysA.1, keysB.1, rkAB),
        encProd encBits encBits (keysA.2, keysB.2))) := by
  have hn := (ComputableInPolyTime.fst encUnary (encProd encBits encBits)).comp
    (ComputableInPolyTime.fst _ (encProd encBits encBits))
  have hkA := (ComputableInPolyTime.snd encUnary (encProd encBits encBits)).comp
    (ComputableInPolyTime.fst _ (encProd encBits encBits))
  have hkB := ComputableInPolyTime.snd (encProd encUnary (encProd encBits encBits))
    (encProd encBits encBits)
  have hrk' := hrk.comp (hn.prod (hkA.snd'.prod hkB.snd'))
  exact isPPTOn_twoKeys hkg ((hkA.fst'.prod (hkB.fst'.prod hrk')).encoding_comp.prod
    (hkA.snd'.prod hkB.snd').encoding_comp)

private theorem map_undelimit_twoKeyBundle {keyGen : ProbComp (List Bool × List Bool)}
    {rest : (List Bool × List Bool) → (List Bool × List Bool) → List Bool × List Bool} :
    (ProbComp.eval (do
        let k₁ ← keyGen
        let k₂ ← keyGen
        return (encProd encBits encBits (k₁.1, (rest k₁ k₂).1), (rest k₁ k₂).2))).map
      (undelimit ∘ Prod.fst) =
      (ProbComp.eval keyGen).map Prod.fst := by
  simp only [pmf_norm, undelimit_encProd, encBits_apply, PMF.bind_const]
  exact PMF.bind_pure_comp _ _

end SharedHelpers

/-! ### Bidirectional Blaze–Bleumer–Strauss (`BBS`) word-level scheme -/

namespace BBS

variable (F : PrimeOrderGroupFamily)

/-- Word-level `BBS` key generation for group schedule `d`: samples nonzero `a ← F.sampleNonzeroExp`
and returns `(encProd F.encDesc encBits (d n, encode (a • g)), encNat a)`. -/
noncomputable def bbsKeyGen (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let a ← F.sampleNonzeroExp n (d n)
  let pk := encProd F.encDesc encBits
    (d n, F.smul (d n, a, F.encode (d n) (F.generator (d n))))
  return (pk, encNat a)

/-- Word-level `BBS` re-encryption key generation from `skA` to `skB`: computes
`a⁻¹ * b mod (F.order (d n))` and encodes it as `encNat`. -/
@[expose] def bbsReKeyGen (d : ℕ → F.Desc) (n : ℕ) (skA skB : List Bool) : List Bool :=
  encNat (BinaryGcd.modInv (ofBits skA) (F.order (d n)) * ofBits skB % F.order (d n))

/-- Word-level `BBS` encryption of an encoded group element `m` under `pk`: samples randomness
`r ← sampleExp` and outputs `encProd encBits encBits (r • pkElem, m + r • g)`. -/
noncomputable def bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ) (pk m : List Bool) :
    ProbComp (List Bool) := do
  let r ← F.sampleExp n (d n)
  let u := dropDelimited pk
  let c₁ := F.smul (d n, r, u)
  let c₂ := F.add (d n, m, F.smul (d n, r, F.encode (d n) (F.generator (d n))))
  return encProd encBits encBits (c₁, c₂)

/-- Word-level `BBS` re-encryption with key word `rk`: multiplies the first ciphertext component
by `ofBits rk`. -/
@[expose] def bbsReEncrypt (d : ℕ → F.Desc) (n : ℕ) (rk ct : List Bool) : List Bool :=
  encProd encBits encBits (F.smul (d n, ofBits rk, undelimit ct), dropDelimited ct)

/-- Word-level `BBS` decryption of ciphertext `ct` under `sk`: computes `c₂ - sk⁻¹ • c₁`. -/
@[expose] def bbsDecryptEncoded (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) : List Bool :=
  let invA := BinaryGcd.modInv (ofBits sk) (F.order (d n))
  F.wordSub (d n) (dropDelimited ct) (F.smul (d n, invA, undelimit ct))

/-- Single-bit `BBS` encryption: maps `false ↦ 0` and `true ↦ F.generator (d n)` via `F.encodeBit`.
-/
@[expose] noncomputable def bbsEncryptBit (d : ℕ → F.Desc) (n : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  bbsEncryptEncoded F d n pk (F.encodeBit (d n) b)

/-- Single-bit `BBS` decryption: checks whether the decrypted group encoding differs from `0`. -/
@[expose] def bbsDecryptBit (d : ℕ → F.Desc) (n : ℕ) (sk ct : List Bool) : Bool :=
  decide (bbsDecryptEncoded F d n sk ct ≠ F.encode (d n) 0)

/-- Multi-bit `BBS` encryption via `Encryption.bitwiseEncrypt`. -/
noncomputable abbrev bbsWordEncrypt (d : ℕ → F.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (bbsEncryptBit F d)

/-- Multi-bit `BBS` re-encryption across framed bit ciphertexts via `Encryption.bitwiseReEncrypt`.
-/
@[expose] def bbsWordReEncrypt (d : ℕ → F.Desc) (n : ℕ) (rk ct : List Bool) : List Bool :=
  bitwiseReEncrypt (bbsReEncrypt F d n) rk ct

/-- Multi-bit `BBS` decryption via `Encryption.bitwiseDecrypt`. -/
abbrev bbsWordDecrypt (d : ℕ → F.Desc) (n : ℕ) : List Bool → List Bool → List Bool :=
  bitwiseDecrypt (bbsDecryptBit F d n)

/-- Fixed two-party published-re-key bundle generator for `BBS`: samples independent honest keys
`(pkA, skA)` and `(pkB, skB)` together with `rkAB = bbsReKeyGen skA skB`, publishing
`(pkA, pkB, rkAB)` (with `undelimit pkBundle = pkA`) and keeping `(skA, skB)` secret. -/
noncomputable def bbsPreKeyGen (d : ℕ → F.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keysA ← bbsKeyGen F d n
  let keysB ← bbsKeyGen F d n
  let rkAB := bbsReKeyGen F d n keysA.2 keysB.2
  return (encProd encBits (encProd encBits encBits) (keysA.1, keysB.1, rkAB),
    encProd encBits encBits (keysA.2, keysB.2))

/-- Encryption under a `bbsPreKeyGen` public bundle: encrypts under `undelimit pkBundle = pkA`. -/
@[expose] noncomputable def bbsPreEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    (pkBundle m : List Bool) : ProbComp (List Bool) :=
  bbsEncryptEncoded F d n (undelimit pkBundle) m

/-- Single-bit encryption under a `bbsPreKeyGen` public bundle. -/
@[expose] noncomputable def bbsPreEncryptBit (d : ℕ → F.Desc) (n : ℕ)
    (pkBundle : List Bool) (b : Bool) : ProbComp (List Bool) :=
  bbsEncryptBit F d n (undelimit pkBundle) b

variable {F}

/-- `bbsKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsKeyGen {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (bbsKeyGen F d) := by
  unfold bbsKeyGen
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary encNat)
  have hpk : ComputableInPolyTime
      (fun p : ℕ × ℕ => encProd F.encDesc encBits
        (d p.1, F.smul (d p.1, p.2, F.encode (d p.1) (F.generator (d p.1)))))
      (encProd encUnary encNat) encBits := by
    have := hd1
    polytime
  exact (F.isPPTOn_sampleNonzeroExp (ComputableInPolyTime.id' (encIn := encUnary)) hd).bind_with
    (hpk.prod (ComputableInPolyTime.snd encUnary encNat).encoding_comp).isPPTOn

/-- `bbsReKeyGen` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsReKeyGen {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => bbsReKeyGen F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  (computableInPolyTime_reKeyExp hd).encoding_comp

/-- `bbsEncryptEncoded` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsEncryptEncoded {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => bbsEncryptEncoded F d x.1 x.2.1 x.2.2) :=
  isPPTOn_elGamalMaskEncrypt F F.self hd

/-- `bbsReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsReEncrypt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => bbsReEncrypt F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  have := hd
  dsimp only [encKeyedInput]
  polytime [bbsReEncrypt]

/-- `bbsDecryptEncoded` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsDecryptEncoded {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsDecryptEncoded F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  have := hd
  dsimp only [encKeyedInput]
  polytime [bbsDecryptEncoded]

/-- `bbsEncryptBit` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsEncryptBit {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => bbsEncryptBit F d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitOfEncoded hd (isPPTOn_bbsEncryptEncoded hd)

/-- `bbsDecryptBit` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsDecryptBit {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsDecryptBit F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBool :=
  computableInPolyTime_decBitOfEncoded hd (computableInPolyTime_bbsDecryptEncoded hd)

/-- `bbsWordEncrypt` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsWordEncrypt {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => bbsWordEncrypt F d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitwiseEncrypt (isPPTOn_bbsEncryptBit hd)

/-- `bbsWordReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsWordReEncrypt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsWordReEncrypt F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_keyedBitwiseReEncrypt (computableInPolyTime_bbsReEncrypt hd)

/-- `bbsWordDecrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_bbsWordDecrypt {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => bbsWordDecrypt F d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_keyedBitwiseDecrypt (computableInPolyTime_bbsDecryptBit hd)

/-- `bbsPreKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsPreKeyGen {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (bbsPreKeyGen F d) :=
  isPPTOn_preKeyBundle2 (isPPTOn_bbsKeyGen hd) (computableInPolyTime_bbsReKeyGen hd)

/-- `bbsPreEncryptEncoded` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsPreEncryptEncoded {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => bbsPreEncryptEncoded F d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_bbsEncryptEncoded hd)

/-- `bbsPreEncryptBit` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_bbsPreEncryptBit {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => bbsPreEncryptBit F d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_bbsEncryptBit hd)

/-- Unpacking a valid `bbsKeyGen` public/secret pair gives `(a, a • g)` with `1 ≤ a < order` and
`(a : ZMod (F.order (d n))) ≠ 0`. -/
theorem bbsKeyGen_spec (d : ℕ → F.Desc) (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support) :
    ∃ a : ℕ, 1 ≤ a ∧ a < F.order (d n) ∧ (a : ZMod (F.order (d n))) ≠ 0 ∧
      keys.1 = encProd F.encDesc encBits
        (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n))) ∧
      keys.2 = encNat a := by
  supp_cases hkeys [bbsKeyGen] with ⟨a, ha, rfl⟩
  obtain ⟨h1, hlt⟩ := F.mem_support_sampleNonzeroExp n (d n) ha
  exact ⟨a, h1, hlt, F.natCast_ne_zero_of_mem_sampleNonzeroExp n (d n) ha,
    by simp only [F.smul_encode], rfl⟩

/-- Re-key specification: on keys `(a, b)` from `bbsKeyGen`, `bbsReKeyGen` produces `encNat` of
`BBS.rk (a : ZMod q) (b : ZMod q)`. -/
theorem bbsReKeyGen_spec (d : ℕ → F.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support) :
    ∃ a b : ℕ, 1 ≤ a ∧ a < F.order (d n) ∧ 1 ≤ b ∧ b < F.order (d n) ∧
      keysA.2 = encNat a ∧ keysB.2 = encNat b ∧
      bbsReKeyGen F d n keysA.2 keysB.2 =
        encNat (BBS.rk (a : ZMod (F.order (d n))) (b : ZMod (F.order (d n)))).val := by
  obtain ⟨a, ha1, haq, _, _, hskA⟩ := bbsKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, _, _, hskB⟩ := bbsKeyGen_spec d n hB
  refine ⟨a, b, ha1, haq, hb1, hbq, hskA, hskB, ?_⟩
  have : NeZero (F.order (d n)) := ⟨(F.prime_order (d n)).ne_zero⟩
  have hinv := natCast_modInv_prime (F.prime_order (d n)) ha1 haq
  simp only [bbsReKeyGen, hskA, hskB, ofBits_encNat, BBS.rk]
  rw [← ZMod.val_natCast_of_lt (Nat.mod_lt _ (F.prime_order (d n)).pos)]
  congr 2
  push_cast [ZMod.natCast_mod, hinv]
  rfl

/-- Support characterization of `bbsEncryptEncoded` on an honest public key and encoded message. -/
theorem mem_support_bbsEncryptEncoded_iff (d : ℕ → F.Desc) (n : ℕ) (a : ℕ) (m : F.Carrier (d n))
    (ct : List Bool) :
    ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n
        (encProd F.encDesc encBits
          (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n))))
        (F.encode (d n) m))).support ↔
      ∃ r ∈ (ProbComp.eval (F.sampleExp n (d n))).support,
        ct = encProd encBits encBits
          (F.encode (d n)
            (BBS.enc (F.generator (d n)) ((a : ZMod (F.order (d n))) • F.generator (d n)) m
              (r : ZMod (F.order (d n)))).1,
           F.encode (d n)
            (BBS.enc (F.generator (d n)) ((a : ZMod (F.order (d n))) • F.generator (d n)) m
              (r : ZMod (F.order (d n)))).2) := by
  simp only [bbsEncryptEncoded, BBS.enc, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, dropDelimited_encProd_encBits,
    F.smul_encode, smul_smul, F.add_encode, eq_comm (a := ct)]

/-- Output distribution of `bbsEncryptEncoded` on public key `(d n, F.encode (d n) (α • g))`. -/
theorem eval_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    (α : ZMod (F.order (d n))) (m : List Bool) :
    ProbComp.eval (bbsEncryptEncoded F d n
        (encProd F.encDesc encBits (d n, F.encode (d n) (α • F.generator (d n)))) m) =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (F.encode (d n) ((α * (r : ZMod (F.order (d n)))) • F.generator (d n)),
            F.add (d n, m, F.encode (d n) ((r : ZMod (F.order (d n))) • F.generator (d n))))) := by
  simp only [bbsEncryptEncoded, pmf_norm, dropDelimited_encProd_encBits, F.smul_encode,
    smul_smul, mul_comm _ α]

/-- Public-bundle distribution of `bbsPreKeyGen F d n`. -/
theorem eval_bbsPreKeyGen_fst (d : ℕ → F.Desc) (n : ℕ) :
    (ProbComp.eval (bbsPreKeyGen F d n)).map Prod.fst =
      (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (F.sampleNonzeroExp n (d n))).bind fun b =>
          let pkA := encProd F.encDesc encBits
            (d n, F.encode (d n) ((a : ZMod (F.order (d n))) • F.generator (d n)))
          let pkB := encProd F.encDesc encBits
            (d n, F.encode (d n) ((b : ZMod (F.order (d n))) • F.generator (d n)))
          let rk := encNat (BinaryGcd.modInv a (F.order (d n)) * b % F.order (d n))
          PMF.pure (encPreTriple (pkA, pkB, rk)) := by
  simp only [bbsPreKeyGen, bbsKeyGen, bbsReKeyGen, pmf_norm, ofBits_encNat, F.smul_encode]

/-- Unpacking `undelimit` on the public bundle of `bbsPreKeyGen` recovers the `bbsKeyGen` public-key
marginal. -/
theorem map_undelimit_bbsPreKeyGen (d : ℕ → F.Desc) (n : ℕ) :
    (ProbComp.eval (bbsPreKeyGen F d n)).map (undelimit ∘ Prod.fst) =
      (ProbComp.eval (bbsKeyGen F d n)).map Prod.fst :=
  map_undelimit_twoKeyBundle
    (rest := fun k₁ k₂ => (encProd encBits encBits (k₂.1, bbsReKeyGen F d n k₁.2 k₂.2),
      encProd encBits encBits (k₁.2, k₂.2)))

/-- Unpacking `bbsPreEncryptEncoded` on `(pkA, pkB, rk)`. -/
theorem eval_bbsPreEncryptEncoded_bundle (d : ℕ → F.Desc) (n : ℕ)
    (pkA pkB rk m : List Bool) :
    ProbComp.eval (bbsPreEncryptEncoded F d n (encPreTriple (pkA, pkB, rk)) m) =
      ProbComp.eval (bbsEncryptEncoded F d n pkA m) := by
  simp only [bbsPreEncryptEncoded, undelimit_encProd, encBits_apply]

/-- Shared decoding identity for encoded `BBS.enc` ciphertexts under secret exponent `a`. -/
private theorem bbsDecryptEncoded_of_bbsEnc (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) (n : ℕ)
    {a : ℕ} (ha1 : 1 ≤ a) (haq : a < F.order (d n)) (hane : (a : ZMod (F.order (d n))) ≠ 0)
    (m : F.Carrier (d n)) (r : ZMod (F.order (d n))) :
    bbsDecryptEncoded F d n (encNat a)
      (encProd encBits encBits
        (F.encode (d n) (BBS.enc (F.generator (d n))
          ((a : ZMod (F.order (d n))) • F.generator (d n)) m r).1,
         F.encode (d n) (BBS.enc (F.generator (d n))
          ((a : ZMod (F.order (d n))) • F.generator (d n)) m r).2)) = F.encode (d n) m := by
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  have hinv := natCast_modInv_prime (F.prime_order (d n)) ha1 haq
  simp only [bbsDecryptEncoded, ofBits_encNat, undelimit_encProd,
    dropDelimited_encProd_encBits, encBits_apply, F.smul_encode, hinv, F.wordSub_encode]
  exact congrArg (F.encode (d n)) (BBS.dec_enc (F.generator (d n)) m hane r)

/-- **Word-level `BBS` decryption correctness**: decrypting any ciphertext in the support of
`bbsEncryptEncoded` under `keys.1` with `keys.2` recovers `F.encode (d n) m`. -/
theorem bbsDecryptEncoded_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n keys.1 (F.encode (d n) m))).support) :
    bbsDecryptEncoded F d n keys.2 ct = F.encode (d n) m := by
  obtain ⟨a, ha1, haq, hane, hpk, hsk⟩ := bbsKeyGen_spec d n hkeys
  rw [hpk] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_bbsEncryptEncoded_iff d n a m ct).mp hct
  rw [hsk]
  exact bbsDecryptEncoded_of_bbsEnc F d n ha1 haq hane m r

/-- **Word-level `BBS` re-encryption identity**: applying `bbsReEncrypt` with `bbsReKeyGen skA skB`
turns a ciphertext for `A` into the corresponding `BBS.enc` ciphertext for `B`. -/
theorem bbsReEncrypt_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n keysA.1 (F.encode (d n) m))).support) :
    ∃ r : ZMod (F.order (d n)), ∃ b : ℕ, 1 ≤ b ∧ b < F.order (d n) ∧
      (b : ZMod (F.order (d n))) ≠ 0 ∧ keysB.2 = encNat b ∧
      bbsReEncrypt F d n (bbsReKeyGen F d n keysA.2 keysB.2) ct =
        encProd encBits encBits
          (F.encode (d n) (BBS.enc (F.generator (d n))
            ((b : ZMod (F.order (d n))) • F.generator (d n)) m r).1,
           F.encode (d n) (BBS.enc (F.generator (d n))
            ((b : ZMod (F.order (d n))) • F.generator (d n)) m r).2) := by
  obtain ⟨a, _, _, hane, hpkA, hskA⟩ := bbsKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, hbne, _, hskB⟩ := bbsKeyGen_spec d n hB
  obtain ⟨a', b', _, _, _, _, hskA', hskB', hrk⟩ := bbsReKeyGen_spec d n hA hB
  have haeq : a' = a := encNat.injective (hskA'.symm.trans hskA)
  have hbeq : b' = b := encNat.injective (hskB'.symm.trans hskB)
  rw [hpkA] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_bbsEncryptEncoded_iff d n a m ct).mp hct
  have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
  refine ⟨r, b, hb1, hbq, hbne, hskB, ?_⟩
  simp only [bbsReEncrypt, hrk, ofBits_encNat, undelimit_encProd,
    dropDelimited_encProd_encBits, encBits_apply, F.smul_encode, ZMod.natCast_zmod_val, haeq, hbeq]
  exact congrArg (fun p => encProd encBits encBits (F.encode (d n) p.1, F.encode (d n) p.2))
    (BBS.reEnc_enc (F.generator (d n)) m hane (b : ZMod (F.order (d n))) r)

/-- **Word-level `BBS` re-encrypted decryption correctness**: decrypting a re-encrypted ciphertext
under `keysB.2` recovers `F.encode (d n) m`. -/
theorem bbsDecryptEncoded_bbsReEncrypt_bbsEncryptEncoded (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (m : F.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptEncoded F d n keysA.1 (F.encode (d n) m))).support) :
    bbsDecryptEncoded F d n keysB.2
        (bbsReEncrypt F d n (bbsReKeyGen F d n keysA.2 keysB.2) ct) =
      F.encode (d n) m := by
  obtain ⟨r, b, hb1, hbq, hbne, hskB, hre⟩ := bbsReEncrypt_bbsEncryptEncoded d n hA hB m hct
  rw [hre, hskB]
  exact bbsDecryptEncoded_of_bbsEnc F d n hb1 hbq hbne m r

/-- Single-bit `BBS` decryption recovers directly encrypted bits. -/
theorem bbsDecryptBit_bbsEncryptBit (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptBit F d n keys.1 b)).support) :
    bbsDecryptBit F d n keys.2 ct = b :=
  decide_ne_encode_zero_of_eq_bit F (d n) <|
    bbsDecryptEncoded_bbsEncryptEncoded d n hkeys (F.bitElement (d n) b)
      (by simpa only [bbsEncryptBit, F.encodeBit_eq_encode_bitElement] using hct)

/-- Single-bit `BBS` decryption recovers a re-encrypted ciphertext bit under `keysB.2`. -/
theorem bbsDecryptBit_bbsReEncrypt_bbsEncryptBit (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsEncryptBit F d n keysA.1 b)).support) :
    bbsDecryptBit F d n keysB.2
        (bbsReEncrypt F d n (bbsReKeyGen F d n keysA.2 keysB.2) ct) = b :=
  decide_ne_encode_zero_of_eq_bit F (d n) <|
    bbsDecryptEncoded_bbsReEncrypt_bbsEncryptEncoded d n hA hB (F.bitElement (d n) b)
      (by simpa only [bbsEncryptBit, F.encodeBit_eq_encode_bitElement] using hct)

/-- Multi-bit `BBS` decryption correctness on direct ciphertexts. -/
theorem bbsWordDecrypt_bbsWordEncrypt (d : ℕ → F.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsWordEncrypt F d n keys.1 bits)).support) :
    bbsWordDecrypt F d n keys.2 ct = bits :=
  bitwiseDecrypt_bitwiseEncrypt (fun b _ h => bbsDecryptBit_bbsEncryptBit d n hkeys b h) bits hct

/-- Multi-bit `BBS` decryption correctness after proxy re-encryption from `keysA` to `keysB`. -/
theorem bbsWordDecrypt_bbsWordReEncrypt_bbsWordEncrypt (d : ℕ → F.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (hB : keysB ∈ (ProbComp.eval (bbsKeyGen F d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bbsWordEncrypt F d n keysA.1 bits)).support) :
    bbsWordDecrypt F d n keysB.2
        (bbsWordReEncrypt F d n (bbsReKeyGen F d n keysA.2 keysB.2) ct) = bits :=
  bitwiseDecrypt_bitwiseReEncrypt_bitwiseEncrypt
    (fun b _ h => bbsDecryptBit_bbsReEncrypt_bbsEncryptBit d n hA hB b h) bits hct

end BBS

/-! ### Unidirectional Ateniese–Fu–Green–Hohenberger (`AFGH`) word-level scheme -/

namespace AFGH

variable (P : PairingGroupFamily)

/-- Word-level `AFGH` key generation: samples nonzero `a` and outputs `(encProd P.G₀.encDesc encBits
(d n, encode (a • g₀)), encNat a)`. -/
noncomputable abbrev afghKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) :=
  BBS.bbsKeyGen P.G₀ d n

/-- Word-level `AFGH` re-encryption key from `skA` to `skB`: computes
`P.G₀.encode d ((a⁻¹ * b) • g₀)` in `G₀`. -/
@[expose] def afghReKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) (skA skB : List Bool) : List Bool :=
  let k := BinaryGcd.modInv (ofBits skA) (P.G₀.order (d n)) * ofBits skB % P.G₀.order (d n)
  P.G₀.smul (d n, k, P.G₀.encode (d n) (P.G₀.generator (d n)))

/-- Derived target-group public key `e(pk, g₀)` for level-1 `AFGH` encryption. -/
@[expose] def afghTargetPk (d : ℕ → P.G₀.Desc) (n : ℕ) (pk : List Bool) : List Bool :=
  P.pairEncoded (d n, dropDelimited pk, P.G₀.encode (d n) (P.G₀.generator (d n)))

/-- Word-level `AFGH` level-1 encryption of an encoded target-group element `m` under `pk`: `BBS`
encryption in `P.GT` under `afghTargetPk P d n pk`. -/
noncomputable def afghEncrypt₁Encoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) :=
  BBS.bbsEncryptEncoded P.GT.toFamily d n
    (encProd P.G₀.encDesc encBits (d n, afghTargetPk P d n pk)) m

/-- Word-level `AFGH` level-1 decryption under `sk`: `BBS` decryption in `P.GT`. -/
abbrev afghDecrypt₁Encoded (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) :
    List Bool :=
  BBS.bbsDecryptEncoded P.GT.toFamily d n sk ct

/-- Word-level `AFGH` level-2 encryption of an encoded target-group element `m` under `pk`:
samples `r ← sampleExp` and outputs `(r • pkElem, m + r • gT)`. -/
noncomputable def afghEncrypt₂Encoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pk m : List Bool) : ProbComp (List Bool) := do
  let r ← P.G₀.sampleExp n (d n)
  let c₁ := P.G₀.smul (d n, r, dropDelimited pk)
  let c₂ := P.GT.toFamily.add
    (d n, m, P.GT.toFamily.smul (d n, r, P.GT.toFamily.encode (d n) (P.GT.generator (d n))))
  return encProd encBits encBits (c₁, c₂)

/-- Word-level `AFGH` re-encryption from level-2 to level-1: pairs the first component with `rk`. -/
@[expose] def afghReEncrypt (d : ℕ → P.G₀.Desc) (n : ℕ) (rk ct : List Bool) : List Bool :=
  encProd encBits encBits (P.pairEncoded (d n, undelimit ct, rk), dropDelimited ct)

/-- Collusion weak key `b⁻¹ • rk = a⁻¹ • g₀` recovered by proxy + delegatee `skB`. -/
@[expose] def afghColludeWeakKey (d : ℕ → P.G₀.Desc) (n : ℕ) (skB rk : List Bool) : List Bool :=
  P.G₀.smul (d n, BinaryGcd.modInv (ofBits skB) (P.G₀.order (d n)), rk)

/-- Weak level-2 decryption using `w = a⁻¹ • g₀`: computes `c₂ - pair c₁ w`. -/
@[expose] def afghDecrypt₂WeakEncoded (d : ℕ → P.G₀.Desc) (n : ℕ) (w ct : List Bool) :
    List Bool :=
  P.GT.toFamily.wordSub (d n) (dropDelimited ct) (P.pairEncoded (d n, undelimit ct, w))

/-- Honest level-2 decryption under `sk = encNat a`: computes `c₂ - a⁻¹ • pair c₁ g₀`. -/
@[expose] def afghDecrypt₂Encoded (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) : List Bool :=
  let invA := BinaryGcd.modInv (ofBits sk) (P.G₀.order (d n))
  let p := P.pairEncoded (d n, undelimit ct, P.G₀.encode (d n) (P.G₀.generator (d n)))
  P.GT.toFamily.wordSub (d n) (dropDelimited ct) (P.GT.toFamily.smul (d n, invA, p))

/-- Single-bit `AFGH` level-1 encryption (`false ↦ 0`, `true ↦ gT`). -/
@[expose] noncomputable def afghEncryptBit₁ (d : ℕ → P.G₀.Desc) (n : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  afghEncrypt₁Encoded P d n pk (P.GT.toFamily.encodeBit (d n) b)

/-- Single-bit `AFGH` level-2 encryption (`false ↦ 0`, `true ↦ gT`). -/
@[expose] noncomputable def afghEncryptBit₂ (d : ℕ → P.G₀.Desc) (n : ℕ) (pk : List Bool)
    (b : Bool) : ProbComp (List Bool) :=
  afghEncrypt₂Encoded P d n pk (P.GT.toFamily.encodeBit (d n) b)

/-- Single-bit `AFGH` level-1 decryption. -/
abbrev afghDecryptBit₁ (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) : Bool :=
  BBS.bbsDecryptBit P.GT.toFamily d n sk ct

/-- Single-bit `AFGH` level-2 decryption. -/
@[expose] def afghDecryptBit₂ (d : ℕ → P.G₀.Desc) (n : ℕ) (sk ct : List Bool) : Bool :=
  decide (afghDecrypt₂Encoded P d n sk ct ≠ P.GT.encode (d n) 0)

/-- Multi-bit `AFGH` level-1 encryption. -/
noncomputable abbrev afghWordEncrypt₁ (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (afghEncryptBit₁ P d)

/-- Multi-bit `AFGH` level-2 encryption. -/
noncomputable abbrev afghWordEncrypt₂ (d : ℕ → P.G₀.Desc) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  bitwiseEncrypt (afghEncryptBit₂ P d)

/-- Multi-bit `AFGH` re-encryption across framed level-2 bit ciphertexts. -/
@[expose] def afghWordReEncrypt (d : ℕ → P.G₀.Desc) (n : ℕ) (rk ct : List Bool) : List Bool :=
  bitwiseReEncrypt (afghReEncrypt P d n) rk ct

/-- Multi-bit `AFGH` level-1 decryption. -/
abbrev afghWordDecrypt₁ (d : ℕ → P.G₀.Desc) (n : ℕ) :
    List Bool → List Bool → List Bool :=
  bitwiseDecrypt (afghDecryptBit₁ P d n)

/-- Multi-bit `AFGH` level-2 decryption. -/
abbrev afghWordDecrypt₂ (d : ℕ → P.G₀.Desc) (n : ℕ) :
    List Bool → List Bool → List Bool :=
  bitwiseDecrypt (afghDecryptBit₂ P d n)

/-- Fixed-party level-1 published-re-key bundle generator: samples honest target delegatee `keysB`
and one fixed corrupted delegator `keysC`, publishing `(pkB, skC, pkC, rk_{C → B})` (with
`undelimit pkBundle = pkB`) and keeping `skB` secret. -/
noncomputable def afghLevel1PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keysB ← afghKeyGen P d n
  let keysC ← afghKeyGen P d n
  let rkCB := afghReKeyGen P d n keysC.2 keysB.2
  return (encProd encBits (encProd encBits (encProd encBits encBits))
    (keysB.1, keysC.2, keysC.1, rkCB), keysB.2)

/-- Level-1 encryption under `afghLevel1PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel1PreEncryptEncoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle m : List Bool) : ProbComp (List Bool) :=
  afghEncrypt₁Encoded P d n (undelimit pkBundle) m

/-- Single-bit level-1 encryption under `afghLevel1PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel1PreEncryptBit (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle : List Bool) (b : Bool) : ProbComp (List Bool) :=
  afghEncryptBit₁ P d n (undelimit pkBundle) b

/-- Fixed two-party level-2 published-re-key bundle generator: samples delegator `keysA` and honest
delegatee `keysB`, publishing `(pkA, pkB, rk_{A → B})` (with `undelimit pkBundle = pkA`) and keeping
`(skA, skB)` secret. -/
noncomputable def afghLevel2PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let keysA ← afghKeyGen P d n
  let keysB ← afghKeyGen P d n
  let rkAB := afghReKeyGen P d n keysA.2 keysB.2
  return (encProd encBits (encProd encBits encBits) (keysA.1, keysB.1, rkAB),
    encProd encBits encBits (keysA.2, keysB.2))

/-- Level-2 encryption under `afghLevel2PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel2PreEncryptEncoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle m : List Bool) : ProbComp (List Bool) :=
  afghEncrypt₂Encoded P d n (undelimit pkBundle) m

/-- Single-bit level-2 encryption under `afghLevel2PreKeyGen`'s public bundle. -/
@[expose] noncomputable def afghLevel2PreEncryptBit (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkBundle : List Bool) (b : Bool) : ProbComp (List Bool) :=
  afghEncryptBit₂ P d n (undelimit pkBundle) b

variable {P}

/-- `afghReKeyGen` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghReKeyGen {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool × List Bool => afghReKeyGen P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  have hd1 := hd.comp (ComputableInPolyTime.fst encUnary (encProd encBits encBits))
  exact P.G₀.computableInPolyTime_smul.comp
    (hd1.prod ((computableInPolyTime_reKeyExp hd).prod
      (P.G₀.computableInPolyTime_encode_generator hd1)))

/-- `afghTargetPk` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghTargetPk {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime (fun x : ℕ × List Bool => afghTargetPk P d x.1 x.2)
      (encProd encUnary encBits) encBits := by
  have := hd
  have := P.computableInPolyTime_pairEncoded
  polytime [afghTargetPk]

/-- `afghEncrypt₁Encoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghEncrypt₁Encoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghEncrypt₁Encoded P d x.1 x.2.1 x.2.2) := by
  unfold afghEncrypt₁Encoded
  have hrest := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  have hn := ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have htpk := (computableInPolyTime_afghTargetPk (P := P) hd).comp (hn.prod hrest.fst')
  exact (BBS.isPPTOn_bbsEncryptEncoded (F := P.GT.toFamily) hd).preprocess
    (hn.prod (((hd.comp hn).prod htpk).encoding_comp.prod hrest.snd'))

/-- `afghEncrypt₂Encoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghEncrypt₂Encoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghEncrypt₂Encoded P d x.1 x.2.1 x.2.2) :=
  isPPTOn_elGamalMaskEncrypt P.G₀ P.GT hd

/-- `afghReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghReEncrypt {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghReEncrypt P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  have := hd
  have := P.computableInPolyTime_pairEncoded
  dsimp only [encKeyedInput]
  polytime [afghReEncrypt]

/-- `afghColludeWeakKey` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghColludeWeakKey {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghColludeWeakKey P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  have := hd
  dsimp only [encKeyedInput]
  polytime [afghColludeWeakKey]

/-- `afghDecrypt₂WeakEncoded` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghDecrypt₂WeakEncoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghDecrypt₂WeakEncoded P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  have := hd
  have := P.computableInPolyTime_pairEncoded
  dsimp only [encKeyedInput]
  polytime [afghDecrypt₂WeakEncoded]

/-- `afghDecrypt₂Encoded` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghDecrypt₂Encoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghDecrypt₂Encoded P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits := by
  have := hd
  have := P.computableInPolyTime_pairEncoded
  dsimp only [encKeyedInput]
  polytime [afghDecrypt₂Encoded]

/-- `afghEncryptBit₁` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghEncryptBit₁ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghEncryptBit₁ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitOfEncoded (F := P.GT.toFamily) hd (isPPTOn_afghEncrypt₁Encoded hd)

/-- `afghEncryptBit₂` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghEncryptBit₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghEncryptBit₂ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitOfEncoded (F := P.GT.toFamily) hd (isPPTOn_afghEncrypt₂Encoded hd)

/-- `afghDecryptBit₂` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghDecryptBit₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghDecryptBit₂ P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBool :=
  computableInPolyTime_decBitOfEncoded (F := P.GT.toFamily) hd
    (computableInPolyTime_afghDecrypt₂Encoded hd)

/-- `afghWordEncrypt₁` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghWordEncrypt₁ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghWordEncrypt₁ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitwiseEncrypt (isPPTOn_afghEncryptBit₁ hd)

/-- `afghWordEncrypt₂` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghWordEncrypt₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghWordEncrypt₂ P d x.1 x.2.1 x.2.2) :=
  isPPTOn_bitwiseEncrypt (isPPTOn_afghEncryptBit₂ hd)

/-- `afghWordReEncrypt` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghWordReEncrypt {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghWordReEncrypt P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_keyedBitwiseReEncrypt (computableInPolyTime_afghReEncrypt hd)

/-- `afghWordDecrypt₂` is computable in polynomial time whenever `d` is. -/
theorem computableInPolyTime_afghWordDecrypt₂ {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool => afghWordDecrypt₂ P d x.1 x.2.1 x.2.2)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_keyedBitwiseDecrypt (computableInPolyTime_afghDecryptBit₂ hd)

/-- `afghLevel1PreKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghLevel1PreKeyGen {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (afghLevel1PreKeyGen P d) := by
  unfold afghLevel1PreKeyGen
  have h1 := ComputableInPolyTime.fst (encProd encUnary (encProd encBits encBits))
    (encProd encBits encBits)
  have hkC := ComputableInPolyTime.snd (encProd encUnary (encProd encBits encBits))
    (encProd encBits encBits)
  have hrk := (computableInPolyTime_afghReKeyGen hd).comp
    (h1.fst'.prod (hkC.snd'.prod h1.snd'.snd'))
  have hpub := (h1.snd'.fst'.prod
    (hkC.snd'.prod (hkC.fst'.prod hrk).encoding_comp).encoding_comp).encoding_comp
  exact isPPTOn_twoKeys
    (post := fun p => (encProd encBits (encProd encBits (encProd encBits encBits))
      (p.1.2.1, p.2.2, p.2.1, afghReKeyGen P d p.1.1 p.2.2 p.1.2.2), p.1.2.2))
    (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd) (hpub.prod h1.snd'.snd')

/-- `afghLevel1PreEncryptEncoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghLevel1PreEncryptEncoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghLevel1PreEncryptEncoded P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncrypt₁Encoded hd)

/-- `afghLevel1PreEncryptBit` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghLevel1PreEncryptBit {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghLevel1PreEncryptBit P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncryptBit₁ hd)

/-- `afghLevel2PreKeyGen` is uniformly strict PPT whenever `d` is computable in polynomial time. -/
theorem isPPTOn_afghLevel2PreKeyGen {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn encUnary (encProd encBits encBits) (afghLevel2PreKeyGen P d) :=
  isPPTOn_preKeyBundle2 (BBS.isPPTOn_bbsKeyGen (F := P.G₀) hd)
    (computableInPolyTime_afghReKeyGen hd)

/-- `afghLevel2PreEncryptEncoded` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghLevel2PreEncryptEncoded {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun x : ℕ × List Bool × List Bool => afghLevel2PreEncryptEncoded P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncrypt₂Encoded hd)

/-- `afghLevel2PreEncryptBit` is uniformly strict PPT whenever `d` is. -/
theorem isPPTOn_afghLevel2PreEncryptBit {d : ℕ → P.G₀.Desc}
    (hd : ComputableInPolyTime d encUnary P.G₀.encDesc) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun x : ℕ × List Bool × Bool => afghLevel2PreEncryptBit P d x.1 x.2.1 x.2.2) :=
  isPPTOn_preEncryptUndelimit (isPPTOn_afghEncryptBit₂ hd)

private theorem afghTargetPk_spec (hsym : P.G₁ = P.G₀.self) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) :
    afghTargetPk P (fun _ => d) 0 (encProd P.G₀.encDesc encBits
        (d, P.G₀.encode d (α • P.G₀.generator d))) =
      P.GT.encode d (α • P.GT.generator d) := by
  simpa only [afghTargetPk, dropDelimited_encProd_encBits, one_smul, mul_one] using
    P.pairEncoded_smul_smul_self hsym d α 1

private theorem afghReKeyGen_eq_encode (d : ℕ → P.G₀.Desc) (n : ℕ) {a b : ℕ}
    (ha1 : 1 ≤ a) (haq : a < P.G₀.order (d n)) :
    afghReKeyGen P d n (encNat a) (encNat b) =
      P.G₀.encode (d n)
        (((a : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
          P.G₀.generator (d n)) := by
  have hinv := natCast_modInv_prime (P.G₀.prime_order (d n)) ha1 haq
  simp only [afghReKeyGen, ofBits_encNat, P.G₀.smul_encode]
  congr 2
  push_cast [ZMod.natCast_mod, hinv]
  rfl

/-- Support characterization of `afghEncrypt₁Encoded` on an honest public key `(d n, a • g₀)`. -/
theorem mem_support_afghEncrypt₁Encoded_iff (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (a : ℕ) (m : P.GT.Carrier (d n)) (ct : List Bool) :
    ct ∈ (ProbComp.eval (afghEncrypt₁Encoded P d n
        (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))))
        (P.GT.encode (d n) m))).support ↔
      ∃ r ∈ (ProbComp.eval (P.G₀.sampleExp n (d n))).support,
        ct = encProd encBits encBits
          (P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((a : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m
              (r : ZMod (P.G₀.order (d n)))).1,
           P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((a : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m
              (r : ZMod (P.G₀.order (d n)))).2) := by
  have htpk :
      afghTargetPk P d n (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))) =
        P.GT.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) :=
    afghTargetPk_spec hsym (d n) (a : ZMod (P.G₀.order (d n)))
  simpa only [afghEncrypt₁Encoded, htpk, PrimeOrderGroupFamily.sampleExp,
    PrimeOrderGroupFamily.Companion.toFamily] using
    BBS.mem_support_bbsEncryptEncoded_iff (F := P.GT.toFamily) d n a m ct

/-- **Word-level `AFGH` level-1 decryption correctness** for symmetric pairing `P`. -/
theorem afghDecrypt₁Encoded_afghEncrypt₁Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₁Encoded P d n keys.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₁Encoded P d n keys.2 ct = P.GT.encode (d n) m := by
  obtain ⟨a, ha1, haq, hane, hpk, hsk⟩ := BBS.bbsKeyGen_spec d n hkeys
  rw [hpk] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_afghEncrypt₁Encoded_iff hsym d n a m ct).mp hct
  rw [hsk]
  exact BBS.bbsDecryptEncoded_of_bbsEnc P.GT.toFamily d n ha1 haq hane m r

/-- Support characterization of `afghEncrypt₂Encoded` on an honest public key `(d n, a • g₀)`. -/
theorem mem_support_afghEncrypt₂Encoded_iff (d : ℕ → P.G₀.Desc) (n : ℕ)
    (a : ℕ) (m : P.GT.Carrier (d n)) (ct : List Bool) :
    ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n
        (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))))
        (P.GT.encode (d n) m))).support ↔
      ∃ r ∈ (ProbComp.eval (P.G₀.sampleExp n (d n))).support,
        ct = encProd encBits encBits
          (P.G₀.encode (d n) ((r : ZMod (P.G₀.order (d n))) •
              ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n))),
           P.GT.encode (d n) (m + (r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))) := by
  simp only [afghEncrypt₂Encoded, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, dropDelimited_encProd_encBits,
    P.G₀.smul_encode, PrimeOrderGroupFamily.Companion.toFamily, P.GT.smul_encode, P.GT.add_encode,
    eq_comm (a := ct)]

/-- Output distribution of `afghEncrypt₁Encoded` on `(d n, P.G₀.encode (d n) (α • g₀))`. -/
theorem eval_afghEncrypt₁Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    (α : ZMod (P.G₀.order (d n))) (m : List Bool) :
    ProbComp.eval (afghEncrypt₁Encoded P d n
        (encProd P.G₀.encDesc encBits (d n, P.G₀.encode (d n) (α • P.G₀.generator (d n)))) m) =
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.GT.encode (d n) ((α * (r : ZMod (P.G₀.order (d n)))) • P.GT.generator (d n)),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  have htpk :
      afghTargetPk P d n (encProd P.G₀.encDesc encBits
          (d n, P.G₀.encode (d n) (α • P.G₀.generator (d n)))) =
        P.GT.encode (d n) (α • P.GT.generator (d n)) :=
    afghTargetPk_spec hsym (d n) α
  simpa only [afghEncrypt₁Encoded, htpk, PrimeOrderGroupFamily.sampleExp,
    PrimeOrderGroupFamily.Companion.toFamily] using
    BBS.eval_bbsEncryptEncoded (F := P.GT.toFamily) d n α m

/-- Output distribution of `afghEncrypt₂Encoded` on public key `(d n, P.G₀.encode (d n) u)`. -/
theorem eval_afghEncrypt₂Encoded (d : ℕ → P.G₀.Desc) (n : ℕ)
    (u : P.G₀.Carrier (d n)) (m : List Bool) :
    ProbComp.eval (afghEncrypt₂Encoded P d n
        (encProd P.G₀.encDesc encBits (d n, P.G₀.encode (d n) u)) m) =
      (ProbComp.eval (P.G₀.sampleExp n (d n))).bind fun r =>
        PMF.pure (encProd encBits encBits
          (P.G₀.encode (d n) ((r : ZMod (P.G₀.order (d n))) • u),
            P.GT.toFamily.add (d n, m,
              P.GT.encode (d n) ((r : ZMod (P.G₀.order (d n))) • P.GT.generator (d n))))) := by
  simp only [afghEncrypt₂Encoded, pmf_norm, dropDelimited_encProd_encBits, P.G₀.smul_encode,
    PrimeOrderGroupFamily.Companion.toFamily, P.GT.smul_encode]

/-- Unpacking `undelimit` on `afghLevel1PreKeyGen` recovers the `afghKeyGen` public-key marginal. -/
theorem map_undelimit_afghLevel1PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel1PreKeyGen P d n)).map (undelimit ∘ Prod.fst) =
      (ProbComp.eval (afghKeyGen P d n)).map Prod.fst :=
  map_undelimit_twoKeyBundle
    (rest := fun kB kC =>
      (encProd encBits (encProd encBits encBits) (kC.2, kC.1, afghReKeyGen P d n kC.2 kB.2), kB.2))

/-- Unpacking `undelimit` on `afghLevel2PreKeyGen` recovers the `afghKeyGen` public-key marginal. -/
theorem map_undelimit_afghLevel2PreKeyGen (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel2PreKeyGen P d n)).map (undelimit ∘ Prod.fst) =
      (ProbComp.eval (afghKeyGen P d n)).map Prod.fst :=
  map_undelimit_twoKeyBundle
    (rest := fun kA kB =>
      (encProd encBits encBits (kB.1, afghReKeyGen P d n kA.2 kB.2),
        encProd encBits encBits (kA.2, kB.2)))

/-- Unpacking `afghLevel1PreEncryptEncoded` on a 4-tuple bundle `(pkB, skC, pkC, rk)`. -/
theorem eval_afghLevel1PreEncryptEncoded_bundle (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkB skC pkC rk m : List Bool) :
    ProbComp.eval (afghLevel1PreEncryptEncoded P d n (encPreQuad (pkB, skC, pkC, rk)) m) =
      ProbComp.eval (afghEncrypt₁Encoded P d n pkB m) := by
  simp only [afghLevel1PreEncryptEncoded, undelimit_encProd, encBits_apply]

/-- Unpacking `afghLevel2PreEncryptEncoded` on a 3-tuple bundle `(pkA, pkB, rk)`. -/
theorem eval_afghLevel2PreEncryptEncoded_bundle (d : ℕ → P.G₀.Desc) (n : ℕ)
    (pkA pkB rk m : List Bool) :
    ProbComp.eval (afghLevel2PreEncryptEncoded P d n (encPreTriple (pkA, pkB, rk)) m) =
      ProbComp.eval (afghEncrypt₂Encoded P d n pkA m) := by
  simp only [afghLevel2PreEncryptEncoded, undelimit_encProd, encBits_apply]

/-- Public-bundle distribution of `afghLevel1PreKeyGen P d n` in `ZMod q` form. -/
theorem eval_afghLevel1PreKeyGen_fst (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel1PreKeyGen P d n)).map Prod.fst =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun c =>
          let pkB := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let pkC := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((c : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let rk := P.G₀.encode (d n)
            (((c : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
              P.G₀.generator (d n))
          PMF.pure (encPreQuad (pkB, encNat c, pkC, rk)) := by
  simp only [afghLevel1PreKeyGen, afghKeyGen, BBS.bbsKeyGen, pmf_norm, P.G₀.smul_encode]
  refine PMF.bind_congr_on_support _ _ _ fun b _ =>
    PMF.bind_congr_on_support _ _ _ fun c hc => ?_
  obtain ⟨hc1, hcq⟩ := P.G₀.mem_support_sampleNonzeroExp n (d n) hc
  rw [afghReKeyGen_eq_encode d n hc1 hcq]

/-- Public-bundle distribution of `afghLevel2PreKeyGen P d n` in `ZMod q` form. -/
theorem eval_afghLevel2PreKeyGen_fst (d : ℕ → P.G₀.Desc) (n : ℕ) :
    (ProbComp.eval (afghLevel2PreKeyGen P d n)).map Prod.fst =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun a =>
        (ProbComp.eval (P.G₀.sampleNonzeroExp n (d n))).bind fun b =>
          let pkA := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((a : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let pkB := encProd P.G₀.encDesc encBits
            (d n, P.G₀.encode (d n) ((b : ZMod (P.G₀.order (d n))) • P.G₀.generator (d n)))
          let rk := P.G₀.encode (d n)
            (((a : ZMod (P.G₀.order (d n)))⁻¹ * (b : ZMod (P.G₀.order (d n)))) •
              P.G₀.generator (d n))
          PMF.pure (encPreTriple (pkA, pkB, rk)) := by
  simp only [afghLevel2PreKeyGen, afghKeyGen, BBS.bbsKeyGen, pmf_norm, P.G₀.smul_encode]
  refine PMF.bind_congr_on_support _ _ _ fun a ha =>
    PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  obtain ⟨ha1, haq⟩ := P.G₀.mem_support_sampleNonzeroExp n (d n) ha
  rw [afghReKeyGen_eq_encode d n ha1 haq]

/-- **Word-level `AFGH` re-encryption identity**: `afghReEncrypt` turns a level-2 ciphertext under
`keysA` into the exact corresponding level-1 `BBS` ciphertext under `keysB` in `P.GT`. -/
theorem afghReEncrypt_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keysA.1 (P.GT.encode (d n) m))).support) :
    ∃ r : ZMod (P.G₀.order (d n)), ∃ b : ℕ, 1 ≤ b ∧ b < P.G₀.order (d n) ∧
      (b : ZMod (P.G₀.order (d n))) ≠ 0 ∧ keysB.2 = encNat b ∧
      afghReEncrypt P d n (afghReKeyGen P d n keysA.2 keysB.2) ct =
        encProd encBits encBits
          (P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((b : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m r).1,
           P.GT.encode (d n)
            (BBS.enc (P.GT.generator (d n))
              ((b : ZMod (P.G₀.order (d n))) • P.GT.generator (d n)) m r).2) := by
  obtain ⟨a, ha1, haq, hane, hpkA, hskA⟩ := BBS.bbsKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, hbne, _, hskB⟩ := BBS.bbsKeyGen_spec d n hB
  rw [hpkA] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_afghEncrypt₂Encoded_iff d n a m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  refine ⟨r, b, hb1, hbq, hbne, hskB, ?_⟩
  simp only [afghReEncrypt, hskA, hskB, afghReKeyGen_eq_encode d n ha1 haq,
    undelimit_encProd, dropDelimited_encProd_encBits, encBits_apply, smul_smul]
  rw [P.pairEncoded_smul_smul_self hsym]
  let q := P.G₀.order (d n)
  have hk : ((r : ZMod q) * (a : ZMod q)) * ((a : ZMod q)⁻¹ * (b : ZMod q)) =
      (r : ZMod q) * (b : ZMod q) := by
    calc (r : ZMod q) * (a : ZMod q) * ((a : ZMod q)⁻¹ * (b : ZMod q))
        = (a : ZMod q) * (a : ZMod q)⁻¹ * ((r : ZMod q) * (b : ZMod q)) := by ring
      _ = (r : ZMod q) * (b : ZMod q) := by rw [mul_inv_cancel₀ hane, one_mul]
  rw [hk]
  simp only [BBS.enc, smul_smul]

/-- **Word-level `AFGH` re-encrypted decryption correctness**: level-1 decryption under `keysB.2`
of a re-encrypted level-2 ciphertext recovers `P.GT.encode (d n) m`. -/
theorem afghDecrypt₁Encoded_afghReEncrypt_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keysA.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₁Encoded P d n keysB.2
        (afghReEncrypt P d n (afghReKeyGen P d n keysA.2 keysB.2) ct) =
      P.GT.encode (d n) m := by
  obtain ⟨r, b, hb1, hbq, hbne, hskB, hre⟩ :=
    afghReEncrypt_afghEncrypt₂Encoded hsym d n hA hB m hct
  rw [hre, hskB]
  exact BBS.bbsDecryptEncoded_of_bbsEnc P.GT.toFamily d n hb1 hbq hbne m r

/-- **Word-level `AFGH` level-2 decryption correctness**. -/
theorem afghDecrypt₂Encoded_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc)
    (n : ℕ) {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keys.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₂Encoded P d n keys.2 ct = P.GT.encode (d n) m := by
  obtain ⟨a, ha1, haq, hane, hpk, hsk⟩ := BBS.bbsKeyGen_spec d n hkeys
  rw [hpk] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_afghEncrypt₂Encoded_iff d n a m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let q := P.G₀.order (d n)
  have hinv := natCast_modInv_prime (P.G₀.prime_order (d n)) ha1 haq
  simp only [afghDecrypt₂Encoded, hsk, ofBits_encNat, undelimit_encProd,
    dropDelimited_encProd_encBits, encBits_apply, smul_smul]
  have hp := P.pairEncoded_smul_smul_self hsym (d n) ((r : ZMod q) * (a : ZMod q)) 1
  rw [one_smul] at hp
  rw [hp]
  have hk : (a : ZMod q)⁻¹ * ((r : ZMod q) * (a : ZMod q) * 1) = (r : ZMod q) := by
    calc (a : ZMod q)⁻¹ * ((r : ZMod q) * (a : ZMod q) * 1)
        = (a : ZMod q)⁻¹ * (a : ZMod q) * (r : ZMod q) := by ring
      _ = (r : ZMod q) := by rw [inv_mul_cancel₀ hane, one_mul]
  change P.GT.toFamily.wordSub (d n)
    (P.GT.encode (d n) (m + (r : ZMod q) • P.GT.generator (d n)))
    (P.GT.smul (d n, BinaryGcd.modInv a q,
      P.GT.encode (d n) (((r : ZMod q) * (a : ZMod q) * 1) • P.GT.generator (d n)))) =
    P.GT.encode (d n) m
  rw [P.GT.smul_encode, smul_smul, hinv, hk]
  exact (P.GT.toFamily.wordSub_encode (d n) (m + (r : ZMod q) • P.GT.generator (d n))
    ((r : ZMod q) • P.GT.generator (d n))).trans
    (congrArg (P.GT.encode (d n)) (add_sub_cancel_right m _))

/-- Collusion recovery: combining `keysB.2` and `afghReKeyGen keysA.2 keysB.2` recovers `a⁻¹ • g₀`,
which decrypts level-2 ciphertexts of `keysA` via `afghDecrypt₂WeakEncoded`. -/
theorem afghDecrypt₂WeakEncoded_afghColludeWeakKey_afghEncrypt₂Encoded (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (m : P.GT.Carrier (d n)) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncrypt₂Encoded P d n keysA.1 (P.GT.encode (d n) m))).support) :
    afghDecrypt₂WeakEncoded P d n
        (afghColludeWeakKey P d n keysB.2 (afghReKeyGen P d n keysA.2 keysB.2)) ct =
      P.GT.encode (d n) m := by
  obtain ⟨a, ha1, haq, hane, hpkA, hskA⟩ := BBS.bbsKeyGen_spec d n hA
  obtain ⟨b, hb1, hbq, hbne, _, hskB⟩ := BBS.bbsKeyGen_spec d n hB
  rw [hpkA] at hct
  obtain ⟨r, _, rfl⟩ := (mem_support_afghEncrypt₂Encoded_iff d n a m ct).mp hct
  have : Fact (P.G₀.order (d n)).Prime := ⟨P.G₀.prime_order (d n)⟩
  let q := P.G₀.order (d n)
  have hinvB := natCast_modInv_prime (P.G₀.prime_order (d n)) hb1 hbq
  simp only [afghDecrypt₂WeakEncoded, afghColludeWeakKey, hskA, hskB,
    afghReKeyGen_eq_encode d n ha1 haq, ofBits_encNat, undelimit_encProd,
    dropDelimited_encProd_encBits, encBits_apply, P.G₀.smul_encode, smul_smul]
  rw [P.pairEncoded_smul_smul_self hsym]
  change P.GT.toFamily.wordSub (d n)
    (P.GT.toFamily.encode (d n) (m + (r : ZMod q) • P.GT.generator (d n)))
    (P.GT.toFamily.encode (d n)
      ((((r : ZMod q) * (a : ZMod q)) *
        ((BinaryGcd.modInv b q : ℕ) * ((a : ZMod q)⁻¹ * (b : ZMod q)))) • P.GT.generator (d n))) =
    P.GT.encode (d n) m
  rw [hinvB, P.GT.toFamily.wordSub_encode]
  have hk : ((r : ZMod q) * (a : ZMod q)) *
      ((b : ZMod q)⁻¹ * ((a : ZMod q)⁻¹ * (b : ZMod q))) = (r : ZMod q) := by
    calc (r : ZMod q) * (a : ZMod q) * ((b : ZMod q)⁻¹ * ((a : ZMod q)⁻¹ * (b : ZMod q)))
        = ((a : ZMod q) * (a : ZMod q)⁻¹) * ((b : ZMod q) * (b : ZMod q)⁻¹) * (r : ZMod q) := by
          ring
      _ = (r : ZMod q) := by rw [mul_inv_cancel₀ hane, mul_inv_cancel₀ hbne, one_mul, one_mul]
  rw [hk, add_sub_cancel_right]

/-- Single-bit `AFGH` level-1 decryption correctness. -/
theorem afghDecryptBit₁_afghEncryptBit₁ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncryptBit₁ P d n keys.1 b)).support) :
    afghDecryptBit₁ P d n keys.2 ct = b :=
  decide_ne_encode_zero_of_eq_bit P.GT.toFamily (d n) <|
    afghDecrypt₁Encoded_afghEncrypt₁Encoded hsym d n hkeys (P.GT.toFamily.bitElement (d n) b)
      (by simpa only [afghEncryptBit₁, P.GT.toFamily.encodeBit_eq_encode_bitElement] using hct)

/-- Single-bit `AFGH` level-2 decryption correctness. -/
theorem afghDecryptBit₂_afghEncryptBit₂ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncryptBit₂ P d n keys.1 b)).support) :
    afghDecryptBit₂ P d n keys.2 ct = b :=
  decide_ne_encode_zero_of_eq_bit P.GT.toFamily (d n) <|
    afghDecrypt₂Encoded_afghEncrypt₂Encoded hsym d n hkeys (P.GT.toFamily.bitElement (d n) b)
      (by simpa only [afghEncryptBit₂, P.GT.toFamily.encodeBit_eq_encode_bitElement] using hct)

/-- Single-bit `AFGH` level-1 decryption recovers re-encrypted level-2 bit ciphertexts. -/
theorem afghDecryptBit₁_afghReEncrypt_afghEncryptBit₂ (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (b : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghEncryptBit₂ P d n keysA.1 b)).support) :
    afghDecryptBit₁ P d n keysB.2
        (afghReEncrypt P d n (afghReKeyGen P d n keysA.2 keysB.2) ct) = b :=
  decide_ne_encode_zero_of_eq_bit P.GT.toFamily (d n) <|
    afghDecrypt₁Encoded_afghReEncrypt_afghEncrypt₂Encoded hsym d n hA hB
      (P.GT.toFamily.bitElement (d n) b)
      (by simpa only [afghEncryptBit₂, P.GT.toFamily.encodeBit_eq_encode_bitElement] using hct)

/-- Multi-bit `AFGH` level-1 decryption correctness. -/
theorem afghWordDecrypt₁_afghWordEncrypt₁ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghWordEncrypt₁ P d n keys.1 bits)).support) :
    afghWordDecrypt₁ P d n keys.2 ct = bits :=
  bitwiseDecrypt_bitwiseEncrypt (fun b _ h => afghDecryptBit₁_afghEncryptBit₁ hsym d n hkeys b h)
    bits hct

/-- Multi-bit `AFGH` level-2 decryption correctness. -/
theorem afghWordDecrypt₂_afghWordEncrypt₂ (hsym : P.G₁ = P.G₀.self) (d : ℕ → P.G₀.Desc) (n : ℕ)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghWordEncrypt₂ P d n keys.1 bits)).support) :
    afghWordDecrypt₂ P d n keys.2 ct = bits :=
  bitwiseDecrypt_bitwiseEncrypt (fun b _ h => afghDecryptBit₂_afghEncryptBit₂ hsym d n hkeys b h)
    bits hct

/-- Multi-bit `AFGH` re-encryption correctness from level-2 `keysA` to level-1 `keysB`. -/
theorem afghWordDecrypt₁_afghWordReEncrypt_afghWordEncrypt₂ (hsym : P.G₁ = P.G₀.self)
    (d : ℕ → P.G₀.Desc) (n : ℕ) {keysA keysB : List Bool × List Bool}
    (hA : keysA ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (hB : keysB ∈ (ProbComp.eval (afghKeyGen P d n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (afghWordEncrypt₂ P d n keysA.1 bits)).support) :
    afghWordDecrypt₁ P d n keysB.2
        (afghWordReEncrypt P d n (afghReKeyGen P d n keysA.2 keysB.2) ct) = bits :=
  bitwiseDecrypt_bitwiseReEncrypt_bitwiseEncrypt
    (fun b _ h => afghDecryptBit₁_afghReEncrypt_afghEncryptBit₂ hsym d n hA hB b h) bits hct

end AFGH

end Cslib.Crypto.ProxyReEncryption
