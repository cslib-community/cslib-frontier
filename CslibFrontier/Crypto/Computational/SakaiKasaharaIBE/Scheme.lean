/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure -- shake: keep
import CslibFrontier.Computability.Probabilistic.PPT.Capture

/-!
# Word-level Sakai–Kasahara identity-based encryption algorithms and completeness

Word-level public keys, master secret keys, ciphertexts, uniform strict-PPT key generation,
identity secret-key extraction, encryption, and decryption for Sakai–Kasahara IBE over an
asymmetric `PairingGroupFamily`, plus decryption completeness linked to
`Cslib.Crypto.SakaiKasaharaIBE.Params.decrypt_encrypt`.

## Exponent-encoded target-group message convention

`skEncrypt` takes a natural-number message scalar `mNat : ℕ` and encodes it into the target group
`P.GT` in exponential-ElGamal style as `mNat • gT` before masking it with `r • pair g₁' g₁`.
Consequently, scalars `m₀, m₁ : ℕ` with `m₀ ≡ m₁ [MOD q]` produce identical ciphertext
distributions, and `skDecrypt` recovers the encoded target-group element word
`P.GT.encode d ((mNat : ZMod q) • gT)` rather than the integer `mNat` itself (cf.
`skDecrypt_skEncrypt`).

## Main definitions

* `Cslib.Crypto.SakaiKasaharaIBE.PublicKey`, `Cslib.Crypto.SakaiKasaharaIBE.SecretKey`,
  `Cslib.Crypto.SakaiKasaharaIBE.CiphertextWord`,
  `Cslib.Crypto.SakaiKasaharaIBE.encPublicKey`, `Cslib.Crypto.SakaiKasaharaIBE.encSecretKey`,
  `Cslib.Crypto.SakaiKasaharaIBE.encCiphertextWord`: word-level keys and ciphertexts with
  `enc_structure` bit-string encodings.
* `Cslib.Crypto.SakaiKasaharaIBE.skKeyGen`, `Cslib.Crypto.SakaiKasaharaIBE.skExtract`,
  `Cslib.Crypto.SakaiKasaharaIBE.skEncryptWord`, `Cslib.Crypto.SakaiKasaharaIBE.skEncrypt`,
  `Cslib.Crypto.SakaiKasaharaIBE.skDecrypt`: word-level Sakai–Kasahara IBE algorithms.
* `Cslib.Crypto.SakaiKasaharaIBE.subGT`: polynomial-time subtraction in `P.GT`.

## Main results

* `Cslib.Crypto.SakaiKasaharaIBE.isPPTOn_skKeyGen`,
  `Cslib.Crypto.SakaiKasaharaIBE.computableInPolyTime_skExtract`,
  `Cslib.Crypto.SakaiKasaharaIBE.computableInPolyTime_skEncryptWord`,
  `Cslib.Crypto.SakaiKasaharaIBE.isPPTOn_skEncrypt`,
  `Cslib.Crypto.SakaiKasaharaIBE.computableInPolyTime_skDecrypt`: uniform polynomial-time and
  strict-PPT certificates.
* `Cslib.Crypto.SakaiKasaharaIBE.skDecrypt_skEncryptWord`,
  `Cslib.Crypto.SakaiKasaharaIBE.skDecrypt_skEncrypt`: word-level decryption completeness
  recovering `P.GT.encode d ((mNat : ZMod q) • gT)` whenever `(s + idTag : ZMod q) ≠ 0`.
-/

public section

namespace Cslib.Crypto.SakaiKasaharaIBE

open Probability Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-! ### Word-level Sakai–Kasahara keys, ciphertexts, and encodings -/

/-- Word-level master public key `(d, g₁', s • g₂)`. -/
structure PublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded re-randomized generator `β • g₀` in `G₀`. -/
  g₁Word : List Bool
  /-- Encoded master public key `s • g₁` in `G₁`. -/
  pkWord : List Bool

/-- Encoding of `PublicKey P`: `desc` under `P.G₀.encDesc`, `g₁Word` under `encBits`, and
`pkWord` under `encBits`, framed as the nested pair `(desc, (g₁Word, pkWord))` in declaration
order. -/
enc_structure encPublicKey (P : PairingGroupFamily) : PublicKey P where
  desc : P.G₀.encDesc,
  g₁Word : encBits,
  pkWord : encBits

/-- Word-level master secret key `(d, βNat, sNat)` representing `g₁' = βNat • g₀` and `sNat`. -/
structure SecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Base generator multiplier `βNat ∈ {1, …, q - 1}`. -/
  βNat : ℕ
  /-- Master secret scalar `sNat < q`. -/
  sNat : ℕ

/-- Encoding of `SecretKey P`: `desc` under `P.G₀.encDesc`, `βNat` under `encNat`, and `sNat`
under `encNat`, framed as the nested pair `(desc, (βNat, sNat))` in declaration order. -/
enc_structure encSecretKey (P : PairingGroupFamily) : SecretKey P where
  desc : P.G₀.encDesc,
  βNat : encNat,
  sNat : encNat

/-- Word-level Sakai–Kasahara ciphertext `(uWord, vWord)` in `G₁ × GT`. -/
@[ext] structure CiphertextWord where
  /-- Encoded ephemeral header `r • (pk + id • g₁)` in `G₁`. -/
  uWord : List Bool
  /-- Encoded masked payload `m + r • pair g₁' g₁` in `GT`. -/
  vWord : List Bool

instance instDecidableEqCiphertextWord : DecidableEq CiphertextWord :=
  fun a b => decidable_of_iff (a.uWord = b.uWord ∧ a.vWord = b.vWord) CiphertextWord.ext_iff.symm

/-- Encoding of `CiphertextWord`: `uWord` under `encBits` and `vWord` under `encBits`, framed as
`(uWord, vWord)` in declaration order. -/
enc_structure encCiphertextWord : CiphertextWord where
  uWord : encBits,
  vWord : encBits

/-- Algebraic `SakaiKasaharaIBE.Params` attached to descriptor `d` and generator scalar `β`. -/
@[expose] noncomputable def toParams (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β : ZMod (P.G₀.order d)) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₁ := β • P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-! ### Word-level key generation, extraction, encryption, and decryption -/

/-- Deterministic key-pair constructor from sampled scalars `(β, s)`. -/
@[expose] def skKeyGenPair (P : PairingGroupFamily) (d : P.G₀.Desc) (β s : ℕ) :
    PublicKey P × SecretKey P :=
  (⟨d, P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d)),
      P.G₁.smul (d, s, P.G₁.toFamily.encode d (P.G₁.generator d))⟩,
    ⟨d, β, s⟩)

/-- Sample a Sakai–Kasahara master key pair `(pk, sk)` at `(n, d)`. -/
@[expose] noncomputable def skKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (PublicKey P × SecretKey P) := do
  let β ← P.G₀.sampleNonzeroExp n d
  let s ← P.G₀.sampleExp n d
  return skKeyGenPair P d β s

theorem isPPTOn_skKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd (encPublicKey P) (encSecretKey P))
      (fun input => skKeyGen P input.1 input.2) := by
  have hunit := P.G₀.isPPTOn_sampleNonzeroExp
    (ComputableInPolyTime.fst encUnary P.G₀.encDesc)
    (ComputableInPolyTime.snd encUnary P.G₀.encDesc)
  have hexp : IsPPTOn (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat
      (fun p => P.G₀.sampleExp p.1.1 p.1.2) :=
    P.G₀.isPPTOn_sampleExp
      ((ComputableInPolyTime.fst encUnary P.G₀.encDesc).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd encUnary P.G₀.encDesc).comp (ComputableInPolyTime.fst _ _))
  let encIn := encProd (encProd (encProd encUnary P.G₀.encDesc) encNat) encNat
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd := hid.fst'.fst'.snd'
  have hβ := hid.fst'.snd'
  have hs := hid.snd'
  have hg₁ := P.G₀.computableInPolyTime_smul_comp hd hβ
    (P.G₀.computableInPolyTime_encode_generator hd)
  have hpkW := P.G₁.toFamily.computableInPolyTime_smul_comp hd hs
    (P.G₁.computableInPolyTime_encode_generator hd)
  have hpk : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => (skKeyGenPair P p.1.1.2 p.1.2 p.2).1)
      encIn (encPublicKey P) :=
    encPublicKey_mk_polyTime P hd hg₁ hpkW
  have hsk : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × ℕ => (skKeyGenPair P p.1.1.2 p.1.2 p.2).2)
      encIn (encSecretKey P) :=
    encSecretKey_mk_polyTime P hd hβ hs
  unfold skKeyGen
  exact IsPPTOn.bind_with hunit (IsPPTOn.bind_with hexp (hpk.prod hsk).isPPTOn)

/-- Deterministic word-level identity key extraction: `((s + idTag)⁻¹ * β) • g₀` when
`s + idTag ≢ 0 (mod q)` and `0` otherwise. -/
@[expose] def skExtract (P : PairingGroupFamily) (sk : SecretKey P) (idTag : ℕ) : List Bool :=
  let q := P.G₀.order sk.desc
  let denom := (sk.sNat + idTag) % q
  if denom = 0 then P.G₀.encode sk.desc 0
  else
    let inv := BinaryGcd.modInv denom q
    P.G₀.smul (sk.desc, (inv * sk.βNat) % q, P.G₀.encode sk.desc (P.G₀.generator sk.desc))

@[fun_prop] theorem computableInPolyTime_skExtract (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : SecretKey P × ℕ => skExtract P p.1 p.2)
      (encProd (encSecretKey P) encNat) encBits := by
  let encIn := encProd (encSecretKey P) encNat
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd := encSecretKey_desc_polyTime P hid.fst'
  have hβ := encSecretKey_βNat_polyTime P hid.fst'
  have hs := encSecretKey_sNat_polyTime P hid.fst'
  have hm := hid.snd'
  have hq := P.G₀.computableInPolyTime_order_comp hd
  have hdenom := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hs hm) hq
  have hexp := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_modInv' hdenom hq) hβ) hq
  have hzero : ComputableInPolyTime (fun p : SecretKey P × ℕ => P.G₀.encode p.1.desc 0)
      encIn encBits := by
    have heq : (fun p : SecretKey P × ℕ => P.G₀.encode p.1.desc 0) =
        fun p => P.G₀.smul (p.1.desc, P.G₀.order p.1.desc,
          P.G₀.encode p.1.desc (P.G₀.generator p.1.desc)) := by
      funext p; rw [P.G₀.smul_encode, ZMod.natCast_self, zero_smul]
    rw [heq]
    exact P.G₀.computableInPolyTime_smul_comp hd hq (P.G₀.computableInPolyTime_encode_generator hd)
  have hnonzero := P.G₀.computableInPolyTime_smul_comp hd hexp
    (P.G₀.computableInPolyTime_encode_generator hd)
  exact (ComputableInPolyTime.decide_eq' hdenom (ComputableInPolyTime.const 0)).ite_decide
    hzero hnonzero

theorem skExtract_eq_encode (P : PairingGroupFamily) (sk : SecretKey P) (idTag : ℕ)
    (hne : ((sk.sNat + idTag : ℕ) : ZMod (P.G₀.order sk.desc)) ≠ 0) :
    skExtract P sk idTag = P.G₀.encode sk.desc
      ((toParams P sk.desc (sk.βNat : ZMod (P.G₀.order sk.desc))).extractKey
        (sk.sNat : ZMod (P.G₀.order sk.desc)) (idTag : ZMod (P.G₀.order sk.desc))) := by
  have hprime := P.G₀.prime_order sk.desc
  have hpos : 0 < P.G₀.order sk.desc := hprime.pos
  have hd0 : (sk.sNat + idTag) % P.G₀.order sk.desc ≠ 0 := by
    intro h0
    apply hne
    exact (ZMod.natCast_eq_zero_iff (sk.sNat + idTag) (P.G₀.order sk.desc)).mpr
      (Nat.dvd_of_mod_eq_zero h0)
  have hcop : Nat.Coprime ((sk.sNat + idTag) % P.G₀.order sk.desc) (P.G₀.order sk.desc) :=
    (hprime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd0) (Nat.mod_lt _ hpos))).symm
  have hinv := BinaryGcd.modInv_eq_zmod_inv_val
    (a := (sk.sNat + idTag) % P.G₀.order sk.desc) hpos hcop
  unfold skExtract Params.extractKey toParams
  simp only [hd0, ↓reduceIte, P.G₀.smul_encode, ZMod.natCast_mod, Nat.cast_mul]
  congr 1
  rw [hinv, ZMod.natCast_zmod_val, ZMod.natCast_mod, Nat.cast_add, smul_smul]

/-- Subtraction in `P.GT` via `a + (q - 1) • b`. -/
@[expose] def subGT (P : PairingGroupFamily) (d : P.G₀.Desc) (a b : List Bool) : List Bool :=
  P.GT.add (d, a, P.GT.smul (d, P.G₀.order d - 1, b))

theorem subGT_encode (P : PairingGroupFamily) (d : P.G₀.Desc) (x y : P.GT.Carrier d) :
    subGT P d (P.GT.encode d x) (P.GT.encode d y) = P.GT.encode d (x - y) := by
  have hpos : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  unfold subGT
  rw [P.GT.smul_encode, P.GT.add_encode]
  congr 1
  rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_self, zero_sub, neg_smul, one_smul,
    sub_eq_add_neg]

@[fun_prop] theorem computableInPolyTime_subGT (P : PairingGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {a b : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x => subGT P (d x) (a x) (b x)) enc encBits := by
  unfold subGT
  have hqSub := ComputableInPolyTime.binary_sub'
    (P.G₀.computableInPolyTime_order_comp hd) (ComputableInPolyTime.const 1)
  exact P.GT.toFamily.computableInPolyTime_add_comp hd ha
    (P.GT.toFamily.computableInPolyTime_smul_comp hd hqSub hb)

/-- Deterministic word-level encryption of an encoded target-group element `mWord` to `idTag`
using randomness `rNat`. -/
@[expose] def skEncryptWord (P : PairingGroupFamily) (pk : PublicKey P) (idTag rNat : ℕ)
    (mWord : List Bool) : CiphertextWord :=
  let d := pk.desc
  let g₂Word := P.G₁.toFamily.encode d (P.G₁.generator d)
  let base := P.G₁.add (d, pk.pkWord, P.G₁.smul (d, idTag, g₂Word))
  let uWord := P.G₁.smul (d, rNat, base)
  let mask := P.GT.smul (d, rNat, P.pairEncoded (d, pk.g₁Word, g₂Word))
  ⟨uWord, P.GT.add (d, mWord, mask)⟩

@[fun_prop] theorem computableInPolyTime_skEncryptWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : PublicKey P × ℕ × ℕ × List Bool => skEncryptWord P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encPublicKey P) (encProd encNat (encProd encNat encBits))) encCiphertextWord := by
  let encIn := encProd (encPublicKey P) (encProd encNat (encProd encNat encBits))
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd := encPublicKey_desc_polyTime P hid.fst'
  have hg₁ := encPublicKey_g₁Word_polyTime P hid.fst'
  have hpk := encPublicKey_pkWord_polyTime P hid.fst'
  have hidTag := hid.snd'.fst'
  have hr := hid.snd'.snd'.fst'
  have hm := hid.snd'.snd'.snd'
  have hg₂ := P.G₁.computableInPolyTime_encode_generator hd
  have hbase := P.G₁.toFamily.computableInPolyTime_add_comp hd hpk
    (P.G₁.toFamily.computableInPolyTime_smul_comp hd hidTag hg₂)
  have hu := P.G₁.toFamily.computableInPolyTime_smul_comp hd hr hbase
  have hpair := P.computableInPolyTime_pairEncoded.comp (hd.prod (hg₁.prod hg₂))
  have hmask := P.GT.toFamily.computableInPolyTime_smul_comp hd hr hpair
  have hv := P.GT.toFamily.computableInPolyTime_add_comp hd hm hmask
  exact encCiphertextWord_mk_polyTime hu hv

theorem skEncryptWord_eq (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β s : ZMod (P.G₀.order d)) (idTag rNat : ℕ) (m : P.GT.Carrier d) :
    let pk : PublicKey P :=
      ⟨d, P.G₀.encode d (β • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    let ct := (toParams P d β).encrypt (s • P.G₁.generator d) (idTag : ZMod (P.G₀.order d))
      (rNat : ZMod (P.G₀.order d)) m
    skEncryptWord P pk idTag rNat (P.GT.encode d m) =
      ⟨P.G₁.encode d ct.u, P.GT.encode d ct.v⟩ := by
  simp [skEncryptWord, Params.encrypt, toParams, P.G₁.smul_encode, P.G₁.add_encode,
    P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode]

/-- Probabilistic word-level encryption of an exponent-encoded message scalar `mNat : ℕ` to
identity tag `idTag`. Maps `mNat` into the target group `P.GT` as `mNat • gT` (so scalars
congruent modulo `q` induce identical ciphertext distributions; `skDecrypt` recovers the encoded
`P.GT` element `P.GT.encode d ((mNat : ZMod q) • gT)`, not `mNat`). -/
@[expose] noncomputable def skEncrypt (P : PairingGroupFamily) (n : ℕ) (pk : PublicKey P)
    (idTag mNat : ℕ) : ProbComp CiphertextWord := do
  let r ← P.G₀.sampleExp n pk.desc
  let mWord := P.GT.smul (pk.desc, mNat, P.GT.toFamily.encode pk.desc (P.GT.generator pk.desc))
  return skEncryptWord P pk idTag r mWord

theorem isPPTOn_skEncrypt (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd (encPublicKey P) (encProd encNat encNat)))
      encCiphertextWord (fun input => skEncrypt P input.1 input.2.1 input.2.2.1 input.2.2.2) := by
  let encIn := encProd encUnary (encProd (encPublicKey P) (encProd encNat encNat))
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd := encPublicKey_desc_polyTime P hid.snd'.fst'
  have hr := P.G₀.isPPTOn_sampleExp hid.fst' hd
  let encOut := encProd encIn encNat
  have hq := ComputableInPolyTime.id' (encIn := encOut)
  have hqd := hd.comp hq.fst'
  have hm := P.GT.toFamily.computableInPolyTime_smul_comp hqd hq.fst'.snd'.snd'.snd'
    (P.GT.computableInPolyTime_encode_generator hqd)
  have hres := (computableInPolyTime_skEncryptWord P).comp
    (hq.fst'.snd'.fst'.prod (hq.fst'.snd'.snd'.fst'.prod (hq.snd'.prod hm)))
  exact IsPPTOn.bind_with hr hres.isPPTOn

/-- Deterministic word-level decryption returning the encoded `P.GT` message element word (for
exponent-encoded ciphertexts from `skEncrypt`, `P.GT.encode d ((mNat : ZMod q) • gT)` rather than
`mNat`). -/
@[expose] def skDecrypt (P : PairingGroupFamily) (pk : PublicKey P) (skWord : List Bool)
    (ct : CiphertextWord) : List Bool :=
  subGT P pk.desc ct.vWord (P.pairEncoded (pk.desc, skWord, ct.uWord))

@[fun_prop] theorem computableInPolyTime_skDecrypt (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : PublicKey P × List Bool × CiphertextWord =>
      skDecrypt P p.1 p.2.1 p.2.2)
      (encProd (encPublicKey P) (encProd encBits encCiphertextWord)) encBits := by
  let encIn := encProd (encPublicKey P) (encProd encBits encCiphertextWord)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have hd := encPublicKey_desc_polyTime P hid.fst'
  have hu := encCiphertextWord_uWord_polyTime hid.snd'.snd'
  have hv := encCiphertextWord_vWord_polyTime hid.snd'.snd'
  have hpair := P.computableInPolyTime_pairEncoded.comp (hd.prod (hid.snd'.fst'.prod hu))
  exact computableInPolyTime_subGT P hd hv hpair

/-! ### Decryption completeness -/

theorem skDecrypt_skEncryptWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (β s : ZMod (P.G₀.order d)) (idTag rNat : ℕ) (m : P.GT.Carrier d)
    (hne : s + (idTag : ZMod (P.G₀.order d)) ≠ 0) :
    let pk : PublicKey P :=
      ⟨d, P.G₀.encode d (β • P.G₀.generator d), P.G₁.encode d (s • P.G₁.generator d)⟩
    let skWord := P.G₀.encode d ((toParams P d β).extractKey s (idTag : ZMod (P.G₀.order d)))
    skDecrypt P pk skWord (skEncryptWord P pk idTag rNat (P.GT.encode d m)) =
      P.GT.encode d m := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pk skWord
  rw [skEncryptWord_eq]
  simp only [skDecrypt, pk, skWord, P.pairEncoded_encode, subGT_encode]
  congr 1
  simpa [Params.decrypt, Params.mpk, toParams] using
    (toParams P d β).decrypt_encrypt hne (rNat : ZMod (P.G₀.order d)) m

/-- Word-level decryption completeness for exponent-encoded messages: for any key pair
`(pk, sk) ← skKeyGen` and ciphertext `ct ← skEncrypt n pk idTag mNat`, `skDecrypt` recovers the
target-group element word `P.GT.encode d ((mNat : ZMod q) • gT)` (not the scalar `mNat`) whenever
`sk.sNat + idTag ≢ 0 (mod q)`. -/
theorem skDecrypt_skEncrypt (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : PublicKey P} {sk : SecretKey P}
    (hk : (pk, sk) ∈ (ProbComp.eval (skKeyGen P n d)).support)
    (idTag mNat : ℕ) {ct : CiphertextWord}
    (he : ct ∈ (ProbComp.eval (skEncrypt P n pk idTag mNat)).support)
    (hne : ((sk.sNat + idTag : ℕ) : ZMod (P.G₀.order d)) ≠ 0) :
    skDecrypt P pk (skExtract P sk idTag) ct =
      P.GT.encode d ((mNat : ZMod (P.G₀.order d)) • P.GT.generator d) := by
  simp only [skKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hk
  rcases hk with ⟨β, _, s, _, hpksk⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpksk
  simp only [skEncrypt, skKeyGenPair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at he
  rcases he with ⟨r, _, hct⟩
  subst hct
  dsimp only [skKeyGenPair] at hne ⊢
  rw [skExtract_eq_encode P ⟨d, β, s⟩ idTag hne, P.G₀.smul_encode, P.G₁.smul_encode,
    P.GT.smul_encode]
  simpa [skKeyGenPair, P.G₀.smul_encode, P.G₁.smul_encode, Nat.cast_add] using
    skDecrypt_skEncryptWord P d (β : ZMod (P.G₀.order d)) (s : ZMod (P.G₀.order d))
      idTag r ((mNat : ZMod (P.G₀.order d)) • P.GT.generator d)
      (by simpa [Nat.cast_add] using hne)

end Cslib.Crypto.SakaiKasaharaIBE
