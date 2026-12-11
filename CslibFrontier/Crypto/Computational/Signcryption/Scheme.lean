/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Protocols.Signcryption
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.PPT

/-!
# Word-Level Computational Zheng Signcryption (`SDSS1` and `SDSS2`)

This module realizes the word-level algorithms, wire encodings (`enc_structure`), uniform strict
(oracle-)PPT certificates, and bridges to the algebraic core `Cslib.Crypto.Protocols.Signcryption`
for Zheng's discrete-logarithm signcryption schemes `SDSS1` and `SDSS2` (Zheng, CRYPTO 1997;
neither paper nor locator is registered in `references.bib`) over a
`DecodablePrimeOrderGroupFamily` `F`.

Plaintext payloads are `msgLen n`-bit strings (`BitString (msgLen n)`) masked by bitwise XOR
(`Cslib.BitString.listXor`), matching addition in the `AddCommGroup` `BitString (msgLen n)`.
The two random oracles are routed on `SigncryptOp` (`kdf` on group-element words and `hash` on
framed `(keyElem, message)` words encoded via `encSigncryptHashQuery`).

## Main definitions

* `Cslib.Crypto.Signcryption.Variant`: selector between `SDSS1` (`s = k * (r + xA)⁻¹`) and `SDSS2`
  (`s = k * (1 + xA * r)⁻¹`).
* `Cslib.Crypto.Signcryption.SigncryptOp`: random-oracle channel tag (`kdf` or `hash`).
* `Cslib.Crypto.Signcryption.SigncryptPublicKeys`, `SigncryptHashQuery`, `SigncryptKeyPair`,
  `SigncryptCiphertext`: wire records with `enc_structure` encodings.
* `Cslib.Crypto.Signcryption.isHashQuery`, `decodeHashQuery`: canonical polynomial-time membership
  test and partial decoder for `hash` oracle words.
* `Cslib.Crypto.Signcryption.signcryptKeyGenProb`, `signcryptScalar`, `signcryptOracleProb`,
  `unsigncryptOracle`: fair-coin key generation, polynomial-time scalar inversion/signing, and
  word-level signcryption / unsigncryption oracle programs.
* `Cslib.Crypto.Signcryption.signcryptROAnswer`: deterministic oracle evaluator pairing typed
  `KDF : F.Carrier d → BitString m` and `H : F.Carrier d × List Bool → ZMod (F.order d)`.

## Main results

* `Cslib.Crypto.Signcryption.isPPTOn_signcryptKeyGenProb`,
  `Cslib.Crypto.Signcryption.computableInPolyTime_signcryptScalar`,
  `Cslib.Crypto.Signcryption.isOraclePPTOn_signcryptOracleProb`,
  `Cslib.Crypto.Signcryption.isOraclePPTOn_unsigncryptOracle`: uniform strict-(oracle-)PPT
  certificates.
* `Cslib.Crypto.Signcryption.run_signcryptOracleProb_eq`,
  `Cslib.Crypto.Signcryption.run_unsigncryptOracle_eq`: exact correspondence with
  `Cslib.Crypto.Protocols.Signcryption.{signcrypt1,signcrypt2,unsigncrypt1,unsigncrypt2}`.
* `Cslib.Crypto.Signcryption.run_unsigncryptOracle_signcryptOracleProb`: support-level
  unsigncryption completeness and rejection boundaries (`c.s % q = 0`, `SDSS2` `c.r % q = 0`,
  non-canonical group words).

## References

* Yuliang Zheng, *Digital Signcryption or How to Achieve Cost(Signature & Encryption) ≪
  Cost(Signature) + Cost(Encryption)*, CRYPTO 1997.
-/

@[expose] public section

namespace Cslib.Crypto.Signcryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Scheme variant, oracle channels, and `enc_structure` wire types -/

/-- Variant of Zheng's discrete-logarithm signcryption scheme (`SDSS1` or `SDSS2`). -/
inductive Variant where
  /-- `SDSS1`: signature scalar `s = k * (r + xA)⁻¹` and key recovery `(s * xB) • (yA + r • g)`. -/
  | sdss1
  /-- `SDSS2`: signature scalar `s = k * (1 + xA * r)⁻¹`, recovery `(s * xB) • (g + r • yA)`. -/
  | sdss2
  deriving DecidableEq

/-- Random-oracle channels queried by Zheng signcryption and its adversaries. -/
inductive SigncryptOp where
  /-- Key-derivation random oracle mapping an encoded group element to a mask word. -/
  | kdf
  /-- Hash random oracle mapping `(K, m)` to a scalar modulo `F.order d`. -/
  | hash
  deriving DecidableEq

instance : FinEnum SigncryptOp :=
  FinEnum.ofList [.kdf, .hash] (by intro x; cases x <;> simp)

instance : Finite SigncryptOp :=
  Finite.of_injective (fun | .kdf => false | .hash => true)
    (by rintro (_ | _) (_ | _) <;> simp)

/-- Challenge public parameters `(d, yA, yB)` given to the adversary. -/
structure SigncryptPublicKeys (F : PrimeOrderGroupFamily) where
  /-- Public group description selecting carrier, order, and generator. -/
  groupParameters : F.Desc
  /-- Encoded sender public key `yA = xA • g`. -/
  senderPublicKey : List Bool
  /-- Encoded receiver public key `yB = xB • g`. -/
  receiverPublicKey : List Bool

/-- Framed wire encoding of `SigncryptPublicKeys`. -/
enc_structure encSigncryptPublicKeys (F : PrimeOrderGroupFamily) : SigncryptPublicKeys F where
  groupParameters : F.encDesc, senderPublicKey : encBits, receiverPublicKey : encBits

/-- Structured query `(K, m)` to the `hash` random oracle. -/
structure SigncryptHashQuery where
  /-- Encoded shared group element `K`. -/
  keyElem : List Bool
  /-- Message payload word `m`. -/
  message : List Bool
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptHashQuery`. -/
enc_structure encSigncryptHashQuery : SigncryptHashQuery where
  keyElem : encBits, message : encBits

/-- Keypair produced by `signcryptKeyGenProb`. -/
structure SigncryptKeyPair where
  /-- Encoded public key `F.encode d ((secretKey : ZMod (F.order d)) • F.generator d)`. -/
  publicKey : List Bool
  /-- Secret exponent residue modulo `F.order d`. -/
  secretKey : ℕ
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptKeyPair`. -/
enc_structure encSigncryptKeyPair : SigncryptKeyPair where
  publicKey : encBits, secretKey : encNat

/-- Word-level signcryption ciphertext `(ct, r, s)`. -/
structure SigncryptCiphertext where
  /-- XOR-masked message `m ⊕ kdf(K)` of bit length `msgLen n`. -/
  ct : List Bool
  /-- Scalar hash commitment `r` modulo `F.order d`. -/
  r : ℕ
  /-- Signature scalar `s` modulo `F.order d`. -/
  s : ℕ
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptCiphertext`. -/
enc_structure encSigncryptCiphertext : SigncryptCiphertext where
  ct : encBits, r : encNat, s : encNat

/-! ### 2. Hash-query decoding and polynomial-time group arithmetic -/

/-- Canonical test for `encSigncryptHashQuery` wire format with an in-group `keyElem`. -/
def isHashQuery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : List Bool) : Bool :=
  (w == encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩) && F.isElem (d, undelimit w)

/-- Canonical partial decoder for `hash` oracle words into `F.Carrier d × List Bool`. -/
def decodeHashQuery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : List Bool) :
    Option (F.Carrier d × List Bool) :=
  if w = encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩ then
    (F.decode d (undelimit w)).map (·, dropDelimited w)
  else
    none

theorem decodeHashQuery_eq_some_iff {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {w : List Bool} {K : F.Carrier d} {m : List Bool} :
    decodeHashQuery F d w = some (K, m) ↔ w = encSigncryptHashQuery ⟨F.encode d K, m⟩ := by
  constructor
  · intro h
    simp only [decodeHashQuery] at h
    split_ifs at h with hfmt
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨K', hdec, rfl, rfl⟩ := h
      rw [F.encode_eq_of_decode_eq_some hdec] at hfmt
      exact hfmt
  · rintro rfl
    have heq : encSigncryptHashQuery ⟨F.encode d K, m⟩ =
        encSigncryptHashQuery
          ⟨undelimit (encSigncryptHashQuery ⟨F.encode d K, m⟩),
            dropDelimited (encSigncryptHashQuery ⟨F.encode d K, m⟩)⟩ := by
      simp [encSigncryptHashQuery_apply]
    rw [decodeHashQuery, ite_eq_left heq]
    simp [encSigncryptHashQuery_apply, F.decode_encode]

theorem isHashQuery_eq_isSome_decode {F : DecodablePrimeOrderGroupFamily} (d : F.Desc)
    (w : List Bool) :
    isHashQuery F d w = (decodeHashQuery F d w).isSome := by
  simp only [isHashQuery, decodeHashQuery]
  by_cases hfmt : w = encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩
  · have hb : (w == encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩) = true :=
      beq_iff_eq.mpr hfmt
    rw [ite_eq_left hfmt, hb, Bool.true_and, Option.isSome_map]
    rfl
  · have hb : (w == encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩) = false :=
      Bool.eq_false_iff.mpr (by simpa [beq_iff_eq] using hfmt)
    rw [ite_eq_right hfmt, hb, Bool.false_and, Option.isSome_none]

private theorem polyBoolAnd {α : Type} {enc : α ↪ List Bool} {p q : α → Bool}
    (hp : ComputableInPolyTime p enc encBool) (hq : ComputableInPolyTime q enc encBool) :
    ComputableInPolyTime (fun a => p a && q a) enc encBool :=
  (hp.ite hq (ComputableInPolyTime.const false)).of_enc_eq fun a => by cases p a <;> simp

@[fun_prop] theorem computableInPolyTime_isHashQuery {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => isHashQuery F (d a) (w a)) enc encBool := by
  unfold isHashQuery
  have hre : ComputableInPolyTime
      (fun a => encSigncryptHashQuery ⟨undelimit (w a), dropDelimited (w a)⟩) enc encBits := by
    have hud := ComputableInPolyTime.undelimit.comp hw
    have hdd := ComputableInPolyTime.dropDelimited.comp hw
    exact ((hud.prod hdd).encoding_comp).of_enc_eq fun a => by
      simp [encSigncryptHashQuery_apply, encProd_apply]
  have hdecEq : ComputableInPolyTime
      (fun a => w a == encSigncryptHashQuery ⟨undelimit (w a), dropDelimited (w a)⟩)
      enc encBool :=
    (ComputableInPolyTime.decide_eq' hw hre).of_enc_eq fun a =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq]))
  exact polyBoolAnd hdecEq
    (F.computableInPolyTime_isElem_app hd (ComputableInPolyTime.undelimit.comp hw))

/-- Word-level group subtraction `x - y` implemented as `x + (order d - 1) • y`. -/
def wordSub (F : PrimeOrderGroupFamily) (d : F.Desc) (x y : List Bool) : List Bool :=
  F.add (d, x, F.smul (d, F.order d - 1, y))

theorem wordSub_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (x y : F.Carrier d) :
    wordSub F d (F.encode d x) (F.encode d y) = F.encode d (x - y) := by
  have hord : 0 < F.order d := (F.prime_order d).pos
  have hneg : ((F.order d - 1 : ℕ) : ZMod (F.order d)) = -1 := by
    have h1 : ((F.order d - 1 : ℕ) : ZMod (F.order d)) + ((1 : ℕ) : ZMod (F.order d)) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hord, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left (by simpa using h1)
  simp only [wordSub, F.smul_encode, hneg, neg_one_smul, F.add_encode, sub_eq_add_neg]

@[fun_prop] theorem computableInPolyTime_wordSub {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {x y : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hx : ComputableInPolyTime x enc encBits)
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => wordSub F (d a) (x a) (y a)) enc encBits := by
  unfold wordSub
  have hord : ComputableInPolyTime (fun a => F.order (d a) - 1) enc encNat :=
    ComputableInPolyTime.binary_sub' (F.computableInPolyTime_order_comp hd)
      (ComputableInPolyTime.const 1)
  exact F.computableInPolyTime_add_comp hd hx (F.computableInPolyTime_smul_comp hd hord hy)

/-! ### 3. Key generation, modular signature scalar, and word-level signcryption -/

/-- Fair-coin keypair generation for Zheng signcryption at group `d`. -/
noncomputable def signcryptKeyGenProb (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp SigncryptKeyPair := do
  let x ← F.sampleExp n d
  return ⟨F.smul (d, x, F.encode d (F.generator d)), x⟩

/-- `signcryptKeyGenProb` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_signcryptKeyGenProb (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) encSigncryptKeyPair
      (fun p => signcryptKeyGenProb F p.1 p.2) := by
  unfold signcryptKeyGenProb
  have hn := ComputableInPolyTime.fst encUnary F.encDesc
  have hd := ComputableInPolyTime.snd encUnary F.encDesc
  let pIn := ComputableInPolyTime.fst (encProd encUnary F.encDesc) encNat
  let hd1 := hd.comp pIn
  let hx := ComputableInPolyTime.snd (encProd encUnary F.encDesc) encNat
  have hpk : ComputableInPolyTime
      (fun p : (ℕ × F.Desc) × ℕ =>
        F.smul (p.1.2, p.2, F.encode p.1.2 (F.generator p.1.2)))
      (encProd (encProd encUnary F.encDesc) encNat) encBits :=
    F.computableInPolyTime_smul_comp hd1 hx (F.computableInPolyTime_encode_generator hd1)
  exact (F.isPPTOn_sampleExp hn hd).bind_with
    (((hpk.prod hx).encoding_comp.of_enc_eq fun p => by
      simp [encSigncryptKeyPair_apply, encProd_apply]).isPPTOn)

/-- Denominator residue modulo `F.order d`: `(r + xA) % q` for `sdss1`, `(1 + xA * r) % q` for
`sdss2`. -/
def signcryptDen (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc) (r xA : ℕ) : ℕ :=
  match v with
  | .sdss1 => (r + xA) % F.order d
  | .sdss2 => (1 + xA * r) % F.order d

@[fun_prop] theorem computableInPolyTime_signcryptDen (F : PrimeOrderGroupFamily) (v : Variant)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {r xA : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hr : ComputableInPolyTime r enc encNat)
    (hxA : ComputableInPolyTime xA enc encNat) :
    ComputableInPolyTime (fun a => signcryptDen F v (d a) (r a) (xA a)) enc encNat := by
  have hq := F.computableInPolyTime_order_comp hd
  cases v
  · exact ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' hr hxA) hq
  · exact ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 1)
        (ComputableInPolyTime.binary_mul' hxA hr)) hq

/-- Canonical `< F.order d` signature scalar `s = k * den⁻¹ mod q` (or `0` if `den = 0`). -/
def signcryptScalar (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc) (k r xA : ℕ) : ℕ :=
  let q := F.order d
  let den := signcryptDen F v d r xA
  if den = 0 then 0 else (k * BinaryGcd.modInv den q) % q

theorem signcryptScalar_lt (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (k r xA : ℕ) :
    signcryptScalar F v d k r xA < F.order d := by
  dsimp only [signcryptScalar]
  split_ifs
  · exact (F.prime_order d).pos
  · exact Nat.mod_lt _ (F.prime_order d).pos

theorem signcryptScalar_cast_eq (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (k r xA : ℕ) :
    (signcryptScalar F v d k r xA : ZMod (F.order d)) =
      match v with
      | .sdss1 => (k : ZMod (F.order d)) * ((r : ZMod (F.order d)) + xA)⁻¹
      | .sdss2 => (k : ZMod (F.order d)) * (1 + (xA : ZMod (F.order d)) * r)⁻¹ := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let den := signcryptDen F v d r xA
  have hdenCast : (den : ZMod q) =
      match v with
      | .sdss1 => (r : ZMod q) + xA
      | .sdss2 => 1 + (xA : ZMod q) * r := by
    cases v <;> simp [den, signcryptDen]
  dsimp only [signcryptScalar]
  split_ifs with h0
  · have hz : (den : ZMod q) = 0 := by simp [den, h0]
    cases v <;> simp only [← hdenCast, hz, inv_zero, mul_zero, Nat.cast_zero]
  · have hpos : 0 < den := Nat.pos_of_ne_zero h0
    have hlt : den < q := by cases v <;> exact Nat.mod_lt _ (F.prime_order d).pos
    have hcop : Nat.Coprime den q := ((Nat.Prime.coprime_iff_not_dvd (F.prime_order d)).mpr
      (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
    rw [ZMod.natCast_mod, Nat.cast_mul, BinaryGcd.modInv_eq_zmod_inv_val (F.prime_order d).pos
      hcop, ZMod.natCast_zmod_val, hdenCast]
    cases v <;> rfl

@[fun_prop] theorem computableInPolyTime_signcryptScalar (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {k r xA : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hk : ComputableInPolyTime k enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hxA : ComputableInPolyTime xA enc encNat) :
    ComputableInPolyTime (fun a => signcryptScalar F v (d a) (k a) (r a) (xA a)) enc encNat := by
  unfold signcryptScalar
  have hq := F.computableInPolyTime_order_comp hd
  have hden := computableInPolyTime_signcryptDen F v hd hr hxA
  have hzero : ComputableInPolyTime (fun a => decide (signcryptDen F v (d a) (r a) (xA a) = 0))
      enc encBool :=
    ComputableInPolyTime.decide_eq' hden (ComputableInPolyTime.const 0)
  have hinv := ComputableInPolyTime.binary_modInv' hden hq
  have hprod := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hk hinv) hq
  exact hzero.ite_decide (ComputableInPolyTime.const 0) hprod

/-- Deterministic ciphertext formation given ephemeral `k`, mask `pad`, and hash residue `r`. -/
def signcryptWithCoinsDet (F : PrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ) (d : F.Desc)
    (xA k : ℕ) (pad : List Bool) (r : ℕ) (m : List Bool) : SigncryptCiphertext :=
  ⟨BitString.listXor msgLen [m, pad], r % F.order d,
    signcryptScalar F v d k (r % F.order d) xA⟩

@[fun_prop] theorem computableInPolyTime_signcryptWithCoinsDet (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {msgLen : α → ℕ} {d : α → F.Desc}
    {xA k r : α → ℕ} {pad m : α → List Bool}
    (hmLen : ComputableInPolyTime msgLen enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) (hxA : ComputableInPolyTime xA enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (hpad : ComputableInPolyTime pad enc encBits)
    (hr : ComputableInPolyTime r enc encNat) (hm : ComputableInPolyTime m enc encBits) :
    ComputableInPolyTime
      (fun a => signcryptWithCoinsDet F v (msgLen a) (d a) (xA a) (k a) (pad a) (r a) (m a))
      enc encSigncryptCiphertext := by
  unfold signcryptWithCoinsDet
  have hct : ComputableInPolyTime
      (fun a => BitString.listXor (msgLen a) [m a, pad a]) enc encBits :=
    hmLen.bitsXorWithInput (hm.cons' (hpad.cons' (.const [])))
  have hr' : ComputableInPolyTime (fun a => r a % F.order (d a)) enc encNat :=
    ComputableInPolyTime.binary_mod' hr (F.computableInPolyTime_order_comp hd)
  have hs := computableInPolyTime_signcryptScalar F v hd hk hr' hxA
  exact ((hct.prod (hr'.prod hs)).encoding_comp).of_enc_eq fun a => by
    simp [encSigncryptCiphertext_apply, encProd_apply]

/-- Fair-coin word-level random-oracle signcryption algorithm. Truncates `.kdf` replies to
`msgLen n` and `.hash` replies to `(encNat (F.order d)).length`. -/
noncomputable def signcryptOracleProb (F : PrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (yBWord : List Bool) (xA : ℕ) (m : List Bool) :
    WordOracleComp SigncryptOp SigncryptCiphertext := do
  let k ← ProbOracleComp.sample (F.sampleExp n d)
  let shared := F.smul (d, k, yBWord)
  let pad ← List.take (msgLen n) <$> ProbOracleComp.query (.kdf, shared)
  let rWord ← List.take (encNat (F.order d)).length <$>
    ProbOracleComp.query (.hash, encSigncryptHashQuery ⟨shared, m⟩)
  return signcryptWithCoinsDet F v (msgLen n) d xA k pad (ofBits rWord) m

/-- Uniform strict oracle-PPT certificate for `signcryptOracleProb`. -/
private theorem isOraclePPTOn_signcryptHashStage (F : PrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {yBWord m : γ → List Bool} {xA : γ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hyB : ComputableInPolyTime yBWord encIn encBits)
    (hxA : ComputableInPolyTime xA encIn encNat)
    (hm : ComputableInPolyTime m encIn encBits) :
    IsOraclePPTOn (Operation := SigncryptOp) (encProd (encProd encIn encNat) encBits)
      encSigncryptCiphertext
      (fun q =>
        (fun rWord => signcryptWithCoinsDet F v (msgLen (n q.1.1)) (d q.1.1) (xA q.1.1) q.1.2
          q.2 (ofBits rWord) (m q.1.1)) <$>
          (List.take (encNat (F.order (d q.1.1))).length <$>
            ProbOracleComp.query (.hash,
              encSigncryptHashQuery ⟨F.smul (d q.1.1, q.1.2, yBWord q.1.1), m q.1.1⟩))) := by
  have hp1 : ComputableInPolyTime Prod.fst (encProd (encProd encIn encNat) encBits)
      (encProd encIn encNat) := .fst _ _
  have ha1 : ComputableInPolyTime (fun q : (γ × ℕ) × List Bool => q.1.1)
      (encProd (encProd encIn encNat) encBits) encIn :=
    (ComputableInPolyTime.fst encIn encNat).comp hp1
  have hshared : ComputableInPolyTime (fun p : γ × ℕ => F.smul (d p.1, p.2, yBWord p.1))
      (encProd encIn encNat) encBits :=
    F.computableInPolyTime_smul_comp (hd.comp (.fst _ _)) (.snd _ _) (hyB.comp (.fst _ _))
  have hhashIn : ComputableInPolyTime
      (fun q : (γ × ℕ) × List Bool =>
        encSigncryptHashQuery ⟨F.smul (d q.1.1, q.1.2, yBWord q.1.1), m q.1.1⟩)
      (encProd (encProd encIn encNat) encBits) encBits :=
    ((hshared.comp hp1).prod (hm.comp ha1)).encoding_comp.of_enc_eq fun q => by
      simp [encSigncryptHashQuery_apply, encProd_apply]
  have hordLen1 : ComputableInPolyTime
      (fun q : (γ × ℕ) × List Bool => (encNat (F.order (d q.1.1))).length)
      (encProd (encProd encIn encNat) encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp
      (F.computableInPolyTime_order_comp (hd.comp ha1))
  have hhash : IsOraclePPTOn (Operation := SigncryptOp)
      (encProd (encProd encIn encNat) encBits) encBits
      (fun q => List.take (encNat (F.order (d q.1.1))).length <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.hash, encSigncryptHashQuery ⟨F.smul (d q.1.1, q.1.2, yBWord q.1.1), m q.1.1⟩)) :=
    IsOraclePPTOn.query_take SigncryptOp.hash hhashIn hordLen1
  have hp2 : ComputableInPolyTime Prod.fst
      (encProd (encProd (encProd encIn encNat) encBits) encBits)
      (encProd (encProd encIn encNat) encBits) := .fst _ _
  have hrWord : ComputableInPolyTime Prod.snd
      (encProd (encProd (encProd encIn encNat) encBits) encBits) encBits := .snd _ _
  have ha2 : ComputableInPolyTime (fun z : ((γ × ℕ) × List Bool) × List Bool => z.1.1.1)
      (encProd (encProd (encProd encIn encNat) encBits) encBits) encIn := ha1.comp hp2
  have hdet : ComputableInPolyTime
      (fun z : ((γ × ℕ) × List Bool) × List Bool =>
        signcryptWithCoinsDet F v (msgLen (n z.1.1.1)) (d z.1.1.1) (xA z.1.1.1) z.1.1.2 z.1.2
          (ofBits z.2) (m z.1.1.1))
      (encProd (encProd (encProd encIn encNat) encBits) encBits) encSigncryptCiphertext :=
    computableInPolyTime_signcryptWithCoinsDet F v (hmsgLen.comp (hn.comp ha2)) (hd.comp ha2)
      (hxA.comp ha2) ((ComputableInPolyTime.snd encIn encNat).comp (hp1.comp hp2))
      ((ComputableInPolyTime.snd (encProd encIn encNat) encBits).comp hp2)
      (ComputableInPolyTime.bitsToNat.comp hrWord) (hm.comp ha2)
  exact hhash.map_with hdet

/-- Honest signcryption oracle `signcryptOracleProb` runs in uniform strict oracle PPT. -/
theorem isOraclePPTOn_signcryptOracleProb (F : PrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {yBWord m : γ → List Bool} {xA : γ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hyB : ComputableInPolyTime yBWord encIn encBits)
    (hxA : ComputableInPolyTime xA encIn encNat)
    (hm : ComputableInPolyTime m encIn encBits) :
    IsOraclePPTOn encIn encSigncryptCiphertext
      (fun a => signcryptOracleProb F v msgLen (n a) (d a) (yBWord a) (xA a) (m a)) := by
  have hsamp : IsOraclePPTOn (Operation := SigncryptOp) encIn encNat
      (fun a => ProbOracleComp.sample (F.sampleExp (n a) (d a))) :=
    (F.isPPTOn_sampleExp hn hd).isOraclePPTOn (Operation := SigncryptOp)
  have hshared : ComputableInPolyTime (fun p : γ × ℕ => F.smul (d p.1, p.2, yBWord p.1))
      (encProd encIn encNat) encBits :=
    F.computableInPolyTime_smul_comp (hd.comp (.fst _ _)) (.snd _ _) (hyB.comp (.fst _ _))
  have hkdf : IsOraclePPTOn (Operation := SigncryptOp) (encProd encIn encNat) encBits
      (fun p => List.take (msgLen (n p.1)) <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.kdf, F.smul (d p.1, p.2, yBWord p.1))) :=
    IsOraclePPTOn.query_take SigncryptOp.kdf hshared (hmsgLen.comp (hn.comp (.fst _ _)))
  have htail := isOraclePPTOn_signcryptHashStage F v hmsgLen hn hd hyB hxA hm
  have hmid : IsOraclePPTOn (Operation := SigncryptOp) (encProd encIn encNat) encSigncryptCiphertext
      (fun q => do
        let pad ← List.take (msgLen (n q.1)) <$>
          ProbOracleComp.query (.kdf, F.smul (d q.1, q.2, yBWord q.1))
        let rWord ← List.take (encNat (F.order (d q.1))).length <$>
          ProbOracleComp.query
            (.hash, encSigncryptHashQuery ⟨F.smul (d q.1, q.2, yBWord q.1), m q.1⟩)
        return signcryptWithCoinsDet F v (msgLen (n q.1)) (d q.1) (xA q.1) q.2 pad
          (ofBits rWord) (m q.1)) :=
    (hkdf.bind_with
      (second := fun q pad =>
        (fun rWord => signcryptWithCoinsDet F v (msgLen (n q.1)) (d q.1) (xA q.1) q.2
          pad (ofBits rWord) (m q.1)) <$>
          (List.take (encNat (F.order (d q.1))).length <$>
            ProbOracleComp.query
              (.hash, encSigncryptHashQuery ⟨F.smul (d q.1, q.2, yBWord q.1), m q.1⟩)))
      htail).congr fun _ _ _ _ => by simp [bind_pure_comp]
  exact (hsamp.bind_with
    (second := fun a k => do
      let pad ← List.take (msgLen (n a)) <$>
        ProbOracleComp.query (.kdf, F.smul (d a, k, yBWord a))
      let rWord ← List.take (encNat (F.order (d a))).length <$>
        ProbOracleComp.query
          (.hash, encSigncryptHashQuery ⟨F.smul (d a, k, yBWord a), m a⟩)
      return signcryptWithCoinsDet F v (msgLen (n a)) (d a) (xA a) k pad (ofBits rWord) (m a))
    hmid).congr fun _ _ _ _ => by simp [signcryptOracleProb]

/-- Key recovery word computed by recipient `xB` on ciphertext scalars `(r, s)`. -/
def recoverKeyWord (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc) (yAWord : List Bool)
    (xB r s : ℕ) : List Bool :=
  let base := match v with
    | .sdss1 => F.add (d, yAWord, F.smul (d, r, F.encode d (F.generator d)))
    | .sdss2 => F.add (d, F.encode d (F.generator d), F.smul (d, r, yAWord))
  F.smul (d, (s * xB) % F.order d, base)

@[fun_prop] theorem computableInPolyTime_recoverKeyWord (F : PrimeOrderGroupFamily) (v : Variant)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {yAWord : α → List Bool} {xB r s : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hyA : ComputableInPolyTime yAWord enc encBits)
    (hxB : ComputableInPolyTime xB enc encNat) (hr : ComputableInPolyTime r enc encNat)
    (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime (fun a => recoverKeyWord F v (d a) (yAWord a) (xB a) (r a) (s a))
      enc encBits := by
  unfold recoverKeyWord
  have hmul := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hs hxB)
    (F.computableInPolyTime_order_comp hd)
  cases v <;> dsimp only
  · exact F.computableInPolyTime_smul_comp hd hmul
      (F.computableInPolyTime_add_comp hd hyA
        (F.computableInPolyTime_smul_comp hd hr (F.computableInPolyTime_encode_generator hd)))
  · exact F.computableInPolyTime_smul_comp hd hmul
      (F.computableInPolyTime_add_comp hd (F.computableInPolyTime_encode_generator hd)
        (F.computableInPolyTime_smul_comp hd hr hyA))

/-- Word-level random-oracle unsigncryption with canonical key validation and scalar guards. -/
def unsigncryptOracle (F : DecodablePrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (yAWord : List Bool) (xB : ℕ) (c : SigncryptCiphertext) :
    WordOracleComp SigncryptOp (Option (List Bool)) :=
  if F.isElem (d, yAWord) && (c.s % F.order d != 0) &&
      ((v == .sdss1) || (c.r % F.order d != 0)) && (c.ct.length == msgLen n) then do
    let shared := recoverKeyWord F.toPrimeOrderGroupFamily v d yAWord xB c.r c.s
    let pad ← List.take (msgLen n) <$> ProbOracleComp.query (.kdf, shared)
    let m' := BitString.listXor (msgLen n) [c.ct, pad]
    let rWord ← List.take (encNat (F.order d)).length <$>
      ProbOracleComp.query (.hash, encSigncryptHashQuery ⟨shared, m'⟩)
    return if (ofBits rWord) % F.order d == c.r % F.order d then some m' else none
  else
    return none

private theorem computableInPolyTime_ct {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → SigncryptCiphertext} (hc : ComputableInPolyTime c encIn encSigncryptCiphertext) :
    ComputableInPolyTime (fun a => (c a).ct) encIn encBits :=
  (ComputableInPolyTime.undelimit.comp hc.encoding_comp).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    rw [encSigncryptCiphertext_apply, encSigncryptCiphertextFields, undelimit_encProd_encBits]

private theorem computableInPolyTime_r {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → SigncryptCiphertext} (hc : ComputableInPolyTime c encIn encSigncryptCiphertext) :
    ComputableInPolyTime (fun a => (c a).r) encIn encNat :=
  (ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.undelimit.comp
      (ComputableInPolyTime.dropDelimited.comp hc.encoding_comp))).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    simp [encSigncryptCiphertext_apply, encSigncryptCiphertextFields, encNat_apply]

private theorem computableInPolyTime_s {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → SigncryptCiphertext} (hc : ComputableInPolyTime c encIn encSigncryptCiphertext) :
    ComputableInPolyTime (fun a => (c a).s) encIn encNat :=
  (ComputableInPolyTime.bitsToNat.comp
    (ComputableInPolyTime.dropDelimited.comp
      (ComputableInPolyTime.dropDelimited.comp hc.encoding_comp))).of_enc_eq fun a => by
    dsimp only [Function.comp_apply]
    simp [encSigncryptCiphertext_apply, encSigncryptCiphertextFields, encNat_apply]

private theorem computableInPolyTime_unsigncryptGuard (F : DecodablePrimeOrderGroupFamily)
    (v : Variant)
    {msgLen : ℕ → ℕ} {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {yAWord : γ → List Bool} {c : γ → SigncryptCiphertext}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hyA : ComputableInPolyTime yAWord encIn encBits)
    (hc : ComputableInPolyTime c encIn encSigncryptCiphertext) :
    ComputableInPolyTime
      (fun a => F.isElem (d a, yAWord a) && ((c a).s % F.order (d a) != 0) &&
        ((v == .sdss1) || ((c a).r % F.order (d a) != 0)) &&
        ((c a).ct.length == msgLen (n a))) encIn encBool := by
  have hct := computableInPolyTime_ct hc
  have hr := computableInPolyTime_r hc
  have hs := computableInPolyTime_s hc
  have hq := F.computableInPolyTime_order_comp hd
  have hsNe : ComputableInPolyTime (fun a => (c a).s % F.order (d a) != 0) encIn encBool :=
    ((ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' hs hq)
      (ComputableInPolyTime.const 0)).ite_decide (encB := encBool)
      (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)).of_enc_eq fun a => by
        by_cases h0 : (c a).s % F.order (d a) = 0 <;> simp [h0]
  have hrNe : ComputableInPolyTime
      (fun a => (v == .sdss1) || ((c a).r % F.order (d a) != 0)) encIn encBool := by
    cases v
    · exact (ComputableInPolyTime.const true).of_enc_eq fun _ => rfl
    · exact ((ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' hr hq)
        (ComputableInPolyTime.const 0)).ite_decide (encB := encBool)
        (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)).of_enc_eq fun a => by
          by_cases h0 : (c a).r % F.order (d a) = 0 <;> simp [h0]
  have hlenEq : ComputableInPolyTime (fun a => (c a).ct.length == msgLen (n a)) encIn encBool :=
    (ComputableInPolyTime.unary_decide_eq ((ComputableInPolyTime.encoding_length encBits).comp hct)
      (hmsgLen.comp hn)).of_enc_eq fun a =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq]; rfl))
  exact polyBoolAnd (polyBoolAnd (polyBoolAnd (F.computableInPolyTime_isElem_app hd hyA) hsNe) hrNe)
    hlenEq

private theorem isOraclePPTOn_unsigncryptTail (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {yAWord : γ → List Bool} {xB : γ → ℕ} {c : γ → SigncryptCiphertext}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hyA : ComputableInPolyTime yAWord encIn encBits)
    (hxB : ComputableInPolyTime xB encIn encNat)
    (hc : ComputableInPolyTime c encIn encSigncryptCiphertext) :
    IsOraclePPTOn (Operation := SigncryptOp) (encProd encIn encBits) (encOption encBits)
      (fun p =>
        (fun rWord =>
          if (ofBits rWord) % F.order (d p.1) == (c p.1).r % F.order (d p.1) then
            some (BitString.listXor (msgLen (n p.1)) [(c p.1).ct, p.2])
          else none) <$>
          (List.take (encNat (F.order (d p.1))).length <$>
            ProbOracleComp.query (.hash, encSigncryptHashQuery
              ⟨recoverKeyWord F.toPrimeOrderGroupFamily v (d p.1) (yAWord p.1) (xB p.1) (c p.1).r
                (c p.1).s, BitString.listXor (msgLen (n p.1)) [(c p.1).ct, p.2]⟩))) := by
  have hct := computableInPolyTime_ct hc
  have hr := computableInPolyTime_r hc
  have hs := computableInPolyTime_s hc
  have hq := F.computableInPolyTime_order_comp hd
  have hshared := computableInPolyTime_recoverKeyWord F.toPrimeOrderGroupFamily v hd hyA hxB hr hs
  have hp0 : ComputableInPolyTime Prod.fst (encProd encIn encBits) encIn := .fst _ _
  have hm' : ComputableInPolyTime
      (fun p : γ × List Bool => BitString.listXor (msgLen (n p.1)) [(c p.1).ct, p.2])
      (encProd encIn encBits) encBits :=
    (hmsgLen.comp (hn.comp hp0)).bitsXorWithInput
      ((hct.comp hp0).cons' ((ComputableInPolyTime.snd encIn encBits).cons' (.const [])))
  have hhashIn : ComputableInPolyTime
      (fun p : γ × List Bool =>
        encSigncryptHashQuery
          ⟨recoverKeyWord F.toPrimeOrderGroupFamily v (d p.1) (yAWord p.1) (xB p.1)
            (c p.1).r (c p.1).s,
           BitString.listXor (msgLen (n p.1)) [(c p.1).ct, p.2]⟩)
      (encProd encIn encBits) encBits :=
    ((hshared.comp hp0).prod hm').encoding_comp.of_enc_eq fun p => by
      simp [encSigncryptHashQuery_apply, encProd_apply]
  have hordLen0 : ComputableInPolyTime
      (fun p : γ × List Bool => (encNat (F.order (d p.1))).length)
      (encProd encIn encBits) encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp (hq.comp hp0)
  have hhash : IsOraclePPTOn (Operation := SigncryptOp) (encProd encIn encBits) encBits
      (fun p => List.take (encNat (F.order (d p.1))).length <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.hash, encSigncryptHashQuery
            ⟨recoverKeyWord F.toPrimeOrderGroupFamily v (d p.1) (yAWord p.1) (xB p.1)
              (c p.1).r (c p.1).s,
             BitString.listXor (msgLen (n p.1)) [(c p.1).ct, p.2]⟩)) :=
    IsOraclePPTOn.query_take SigncryptOp.hash hhashIn hordLen0
  have hp1 : ComputableInPolyTime Prod.fst (encProd (encProd encIn encBits) encBits)
      (encProd encIn encBits) := .fst _ _
  have ha1 : ComputableInPolyTime (fun z : (γ × List Bool) × List Bool => z.1.1)
      (encProd (encProd encIn encBits) encBits) encIn := hp0.comp hp1
  have hcond : ComputableInPolyTime
      (fun z : (γ × List Bool) × List Bool =>
        (ofBits z.2) % F.order (d z.1.1) == (c z.1.1).r % F.order (d z.1.1))
      (encProd (encProd encIn encBits) encBits) encBool :=
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.bitsToNat.comp (.snd _ _))
        (hq.comp ha1))
      (ComputableInPolyTime.binary_mod' (hr.comp ha1) (hq.comp ha1))).of_enc_eq fun z =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq]; rfl))
  have hres : ComputableInPolyTime
      (fun z : (γ × List Bool) × List Bool =>
        if (ofBits z.2) % F.order (d z.1.1) == (c z.1.1).r % F.order (d z.1.1) then
          some (BitString.listXor (msgLen (n z.1.1)) [(c z.1.1).ct, z.1.2])
        else none)
      (encProd (encProd encIn encBits) encBits) (encOption encBits) :=
    hcond.ite ((ComputableInPolyTime.optionSome encBits).comp (hm'.comp hp1))
      (ComputableInPolyTime.const (none : Option (List Bool)))
  exact hhash.map_with hres

/-- Honest unsigncryption oracle `unsigncryptOracle` runs in uniform strict oracle PPT. -/
theorem isOraclePPTOn_unsigncryptOracle (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {yAWord : γ → List Bool} {xB : γ → ℕ} {c : γ → SigncryptCiphertext}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hyA : ComputableInPolyTime yAWord encIn encBits)
    (hxB : ComputableInPolyTime xB encIn encNat)
    (hc : ComputableInPolyTime c encIn encSigncryptCiphertext) :
    IsOraclePPTOn encIn (encOption encBits)
      (fun a => unsigncryptOracle F v msgLen (n a) (d a) (yAWord a) (xB a) (c a)) := by
  have hguard := computableInPolyTime_unsigncryptGuard F v hmsgLen hn hd hyA hc
  have hshared := computableInPolyTime_recoverKeyWord F.toPrimeOrderGroupFamily v hd hyA hxB
    (computableInPolyTime_r hc) (computableInPolyTime_s hc)
  have hkdf : IsOraclePPTOn (Operation := SigncryptOp) encIn encBits
      (fun a => List.take (msgLen (n a)) <$>
        ProbOracleComp.query (spec := fun _ : SigncryptOp × List Bool => List Bool)
          (.kdf, recoverKeyWord F.toPrimeOrderGroupFamily v (d a) (yAWord a) (xB a) (c a).r
            (c a).s)) :=
    IsOraclePPTOn.query_take SigncryptOp.kdf hshared (hmsgLen.comp hn)
  have htail := isOraclePPTOn_unsigncryptTail F v hmsgLen hn hd hyA hxB hc
  have hbody : IsOraclePPTOn (Operation := SigncryptOp) encIn (encOption encBits)
      (fun a => do
        let pad ← List.take (msgLen (n a)) <$> ProbOracleComp.query (.kdf,
          recoverKeyWord F.toPrimeOrderGroupFamily v (d a) (yAWord a) (xB a) (c a).r (c a).s)
        let m' := BitString.listXor (msgLen (n a)) [(c a).ct, pad]
        let rWord ← List.take (encNat (F.order (d a))).length <$>
          ProbOracleComp.query (.hash, encSigncryptHashQuery
            ⟨recoverKeyWord F.toPrimeOrderGroupFamily v (d a) (yAWord a) (xB a) (c a).r (c a).s,
              m'⟩)
        return if (ofBits rWord) % F.order (d a) == (c a).r % F.order (d a) then
          some m' else none) :=
    (hkdf.bind_with
      (second := fun a pad =>
        (fun rWord =>
          if (ofBits rWord) % F.order (d a) == (c a).r % F.order (d a) then
            some (BitString.listXor (msgLen (n a)) [(c a).ct, pad])
          else none) <$>
          (List.take (encNat (F.order (d a))).length <$>
            ProbOracleComp.query (.hash, encSigncryptHashQuery
              ⟨recoverKeyWord F.toPrimeOrderGroupFamily v (d a) (yAWord a) (xB a) (c a).r
                (c a).s, BitString.listXor (msgLen (n a)) [(c a).ct, pad]⟩)))
      htail).congr fun a State oracle s => by simp [bind_pure_comp]
  exact (IsOraclePPTOn.cond hguard hbody
    (ComputableInPolyTime.isOraclePPTOn (Operation := SigncryptOp)
      (ComputableInPolyTime.const (none : Option (List Bool))))).congr
    fun _ _ _ _ => rfl

/-! ### 4. Deterministic oracle correspondence and algebraic core bridge -/

/-- Word-level random-oracle reply for fixed typed `KDF` and `H`. -/
def signcryptROAnswer (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (KDF : F.Carrier d → BitString m) (H : F.Carrier d × List Bool → ZMod (F.order d)) :
    SigncryptOp × List Bool → List Bool
  | (.kdf, w) =>
    match F.decode d w with
    | some K => List.ofFn (KDF K)
    | none => []
  | (.hash, w) =>
    match decodeHashQuery F d w with
    | some (K, msg) => encNat (H (K, msg)).val
    | none => []

private theorem ofList_listXor_pair (m : ℕ) (a b : List Bool) :
    BitString.ofList m (BitString.listXor m [a, b]) =
      BitString.ofList m a + BitString.ofList m b := by
  have h := BitString.listXor_pair m a b
  simp [h, BitString.ofList_ofFn]

/-- Running `signcryptOracleProb` against `signcryptROAnswer` on a canonical `yB` and `msgLen n`-bit
message produces the exact protocol ciphertext of
`Protocols.Signcryption.{signcrypt1,signcrypt2}`. -/
theorem run_signcryptOracleProb_eq (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (KDF : F.Carrier d → BitString (msgLen n)) (H : F.Carrier d × List Bool → ZMod (F.order d))
    (yB : F.Carrier d) (xA : ℕ) (msg : List Bool) (hmsg : msg.length = msgLen n) :
    (signcryptOracleProb F.toPrimeOrderGroupFamily v msgLen n d (F.encode d yB) xA msg).run
        (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))) =
      (fun k : ℕ =>
        let c := match v with
          | .sdss1 => Protocols.Signcryption.signcrypt1
              (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF yB
              (xA : ZMod (F.order d)) (k : ZMod (F.order d)) (BitString.ofList (msgLen n) msg)
          | .sdss2 => Protocols.Signcryption.signcrypt2
              (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF yB
              (xA : ZMod (F.order d)) (k : ZMod (F.order d)) (BitString.ofList (msgLen n) msg)
        SigncryptCiphertext.mk (List.ofFn c.ct) c.r.val c.s.val) <$>
        F.toPrimeOrderGroupFamily.sampleExp n d := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [signcryptOracleProb, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, bind_pure_comp]
  refine congrArg (· <$> _) (funext fun k => ?_)
  have hdecHash : decodeHashQuery F d
      (encSigncryptHashQuery ⟨F.encode d ((k : ZMod (F.order d)) • yB), msg⟩) =
      some ((k : ZMod (F.order d)) • yB, msg) :=
    decodeHashQuery_eq_some_iff.mpr rfl
  have htakeR : List.take (encNat (F.order d)).length
      (encNat (H ((k : ZMod (F.order d)) • yB, msg)).val) =
      encNat (H ((k : ZMod (F.order d)) • yB, msg)).val :=
    List.take_of_length_le (length_encNat_mono (ZMod.val_lt _).le)
  simp only [F.smul_encode, signcryptROAnswer, F.decode_encode, hdecHash, htakeR,
    List.take_of_length_le (by simp : (List.ofFn (KDF _)).length ≤ msgLen n),
    signcryptWithCoinsDet, ofBits_encNat]
  have hmsgFn : List.ofFn (BitString.ofList (msgLen n) msg) = msg := BitString.ofFn_ofList hmsg
  have hct : BitString.listXor (msgLen n) [msg, List.ofFn (KDF ((k : ZMod (F.order d)) • yB))] =
      List.ofFn (BitString.ofList (msgLen n) msg + KDF ((k : ZMod (F.order d)) • yB)) := by
    rw [BitString.listXor_pair, BitString.ofList_ofFn]
  have hrlt : (H ((k : ZMod (F.order d)) • yB, msg)).val % F.order d =
      (H ((k : ZMod (F.order d)) • yB, msg)).val :=
    Nat.mod_eq_of_lt (ZMod.val_lt _)
  cases v
  · have hcast := signcryptScalar_cast_eq F.toPrimeOrderGroupFamily .sdss1 d k
      (H ((k : ZMod (F.order d)) • yB, msg)).val xA
    have hsEq : signcryptScalar F.toPrimeOrderGroupFamily .sdss1 d k
        (H ((k : ZMod (F.order d)) • yB, msg)).val xA =
        ((k : ZMod (F.order d)) *
          (H ((k : ZMod (F.order d)) • yB, msg) + (xA : ZMod (F.order d)))⁻¹).val := by
      have hv := congrArg ZMod.val hcast
      simpa only [ZMod.val_natCast_of_lt (signcryptScalar_lt _ _ _ _ _ _),
        ZMod.natCast_zmod_val] using hv
    simp only [Protocols.Signcryption.signcrypt1, hmsgFn, hct, hrlt, hsEq]
  · have hcast := signcryptScalar_cast_eq F.toPrimeOrderGroupFamily .sdss2 d k
      (H ((k : ZMod (F.order d)) • yB, msg)).val xA
    have hsEq : signcryptScalar F.toPrimeOrderGroupFamily .sdss2 d k
        (H ((k : ZMod (F.order d)) • yB, msg)).val xA =
        ((k : ZMod (F.order d)) *
          (1 + (xA : ZMod (F.order d)) * H ((k : ZMod (F.order d)) • yB, msg))⁻¹).val := by
      have hv := congrArg ZMod.val hcast
      simpa only [ZMod.val_natCast_of_lt (signcryptScalar_lt _ _ _ _ _ _),
        ZMod.natCast_zmod_val] using hv
    simp only [Protocols.Signcryption.signcrypt2, hmsgFn, hct, hrlt, hsEq]

/-- Running `unsigncryptOracle` against `signcryptROAnswer` on an encoded `yA` and a ciphertext
of length `msgLen n` agrees with `Protocols.Signcryption.{unsigncrypt1,unsigncrypt2}`. -/
theorem run_unsigncryptOracle_eq (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (KDF : F.Carrier d → BitString (msgLen n)) (H : F.Carrier d × List Bool → ZMod (F.order d))
    (yA : F.Carrier d) (xB : ℕ) (c : SigncryptCiphertext) (hcl : c.ct.length = msgLen n)
    (hs0 : c.s % F.order d ≠ 0) (hr0 : v = .sdss1 ∨ c.r % F.order d ≠ 0) :
    (unsigncryptOracle F v msgLen n d (F.encode d yA) xB c).run
        (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))) =
      pure ((match v with
        | .sdss1 => Protocols.Signcryption.unsigncrypt1
            (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF (F.generator d) yA
            (xB : ZMod (F.order d))
            ⟨BitString.ofList (msgLen n) c.ct, (c.r : ZMod (F.order d)), (c.s : ZMod (F.order d))⟩
        | .sdss2 => Protocols.Signcryption.unsigncrypt2
            (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF (F.generator d) yA
            (xB : ZMod (F.order d))
            ⟨BitString.ofList (msgLen n) c.ct, (c.r : ZMod (F.order d)), (c.s : ZMod (F.order d))⟩
        ).map List.ofFn) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hguard : (F.isElem (d, F.encode d yA) && (c.s % F.order d != 0) &&
      ((v == .sdss1) || (c.r % F.order d != 0)) && (c.ct.length == msgLen n)) = true := by
    cases hr0 with
    | inl h => subst h; simp [F.isElem_encode, hs0, hcl]
    | inr h => simp [F.isElem_encode, hs0, h, hcl]
  have hsNe : (c.s : ZMod (F.order d)) ≠ 0 := fun h =>
    hs0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.s (F.order d)).mp h))
  have hrNe : v = .sdss1 ∨ (c.r : ZMod (F.order d)) ≠ 0 := hr0.imp id fun h hz =>
    h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.r (F.order d)).mp hz))
  let K' : F.Carrier d := match v with
    | .sdss1 => Protocols.Signcryption.recoverKey1 (F.generator d) yA (xB : ZMod (F.order d))
        (c.r : ZMod (F.order d)) (c.s : ZMod (F.order d))
    | .sdss2 => Protocols.Signcryption.recoverKey2 (F.generator d) yA (xB : ZMod (F.order d))
        (c.r : ZMod (F.order d)) (c.s : ZMod (F.order d))
  have hK' : recoverKeyWord F.toPrimeOrderGroupFamily v d (F.encode d yA) xB c.r c.s =
      F.encode d K' := by
    cases v <;> simp [recoverKeyWord, K', Protocols.Signcryption.recoverKey1,
      Protocols.Signcryption.recoverKey2, F.smul_encode, F.add_encode]
  let m'Word := BitString.listXor (msgLen n) [c.ct, List.ofFn (KDF K')]
  have hm' : m'Word = List.ofFn (BitString.ofList (msgLen n) c.ct - KDF K') := by
    dsimp only [m'Word]
    rw [← BitString.ofFn_ofList (BitString.length_listXor (msgLen n) _)]
    congr 1
    rw [ofList_listXor_pair, BitString.ofList_ofFn, BitString.sub_eq_add]
  have hdecHash : decodeHashQuery F d (encSigncryptHashQuery ⟨F.encode d K', m'Word⟩) =
      some (K', m'Word) :=
    decodeHashQuery_eq_some_iff.mpr rfl
  have htakeR : List.take (encNat (F.order d)).length (encNat (H (K', m'Word)).val) =
      encNat (H (K', m'Word)).val :=
    List.take_of_length_le (length_encNat_mono (ZMod.val_lt _).le)
  dsimp only [unsigncryptOracle]
  rw [ite_eq_left hguard]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query,
    hK', signcryptROAnswer, F.decode_encode,
    List.take_of_length_le (by simp : (List.ofFn (KDF K')).length ≤ msgLen n),
    bind_pure_comp, map_pure, show BitString.listXor (msgLen n) [c.ct, List.ofFn (KDF K')] = m'Word
      from rfl, hdecHash, htakeR, ofBits_encNat]
  have hmodEq : ((H (K', m'Word)).val % F.order d == c.r % F.order d) =
      decide (H (K', m'Word) = (c.r : ZMod (F.order d))) := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
    exact Bool.eq_iff_iff.mpr (by
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; rw [← ZMod.natCast_zmod_val (H (K', m'Word)), h, ZMod.natCast_mod]
      · intro h; rw [h, ZMod.val_natCast])
  cases v
  · simp only [Protocols.Signcryption.unsigncrypt1, K'] at hmodEq ⊢
    rw [hm'] at hmodEq ⊢
    by_cases heq : H (K', List.ofFn (BitString.ofList (msgLen n) c.ct - KDF K')) =
        (c.r : ZMod (F.order d)) <;> simp [K', hsNe, heq, hmodEq]
  · rcases hrNe with h | hrNe
    · cases h
    · simp only [Protocols.Signcryption.unsigncrypt2, K'] at hmodEq ⊢
      rw [hm'] at hmodEq ⊢
      by_cases heq : H (K', List.ofFn (BitString.ofList (msgLen n) c.ct - KDF K')) =
          (c.r : ZMod (F.order d)) <;> simp [K', hsNe, hrNe, heq, hmodEq]

/-- Support-level unsigncryption completeness: an honestly signcrypted `msgLen n`-bit message with
nonzero ephemeral scalar `k`, nonzero signature denominator, and (for `SDSS2`) nonzero hash `r`
unsigncrypts back to `some msg`. -/
theorem run_unsigncryptOracle_signcryptOracleProb (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (KDF : F.Carrier d → BitString (msgLen n)) (H : F.Carrier d × List Bool → ZMod (F.order d))
    (xA xB : ℕ) (msg : List Bool) (hmsg : msg.length = msgLen n)
    {c : SigncryptCiphertext}
    (hc : c ∈ (ProbComp.eval ((signcryptOracleProb F.toPrimeOrderGroupFamily v msgLen n d
      (F.encode d ((xB : ZMod (F.order d)) • F.generator d)) xA msg).run
      (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))))).support)
    (hs0 : c.s % F.order d ≠ 0) (hr0 : v = .sdss1 ∨ c.r % F.order d ≠ 0) :
    (unsigncryptOracle F v msgLen n d (F.encode d ((xA : ZMod (F.order d)) • F.generator d))
      xB c).run (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))) =
      pure (some msg) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [run_signcryptOracleProb_eq F v msgLen n d KDF H _ xA msg hmsg, ProbComp.eval_map,
    PMF.mem_support_map_iff] at hc
  obtain ⟨k, _, rfl⟩ := hc
  have hmsgFn : List.ofFn (BitString.ofList (msgLen n) msg) = msg := BitString.ofFn_ofList hmsg
  cases v
  · set prot := Protocols.Signcryption.signcrypt1
      (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF
      ((xB : ZMod (F.order d)) • F.generator d) (xA : ZMod (F.order d)) (k : ZMod (F.order d))
      (BitString.ofList (msgLen n) msg)
    have hcl : (List.ofFn prot.ct).length = msgLen n := List.length_ofFn
    rw [run_unsigncryptOracle_eq F .sdss1 msgLen n d KDF H _ xB _ hcl hs0 hr0]
    have hsNe : prot.s ≠ 0 := fun h => hs0 (by simp [h])
    have hkNe : (k : ZMod (F.order d)) ≠ 0 := fun hk => hsNe (by
      simp [prot, Protocols.Signcryption.signcrypt1, hk])
    have hden : H ((k : ZMod (F.order d)) • ((xB : ZMod (F.order d)) • F.generator d), msg) +
        (xA : ZMod (F.order d)) ≠ 0 := fun hden => hsNe (by
      simp [prot, Protocols.Signcryption.signcrypt1, hmsgFn, hden])
    have hcomp := Protocols.Signcryption.unsigncrypt1_signcrypt1
      (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF (F.generator d)
      (xA : ZMod (F.order d)) (xB : ZMod (F.order d)) (k : ZMod (F.order d))
      (BitString.ofList (msgLen n) msg) hkNe (by simpa [hmsgFn] using hden)
    have hprotEq :
        (⟨BitString.ofList (msgLen n) (List.ofFn prot.ct),
          ((prot.r.val : ℕ) : ZMod (F.order d)),
          ((prot.s.val : ℕ) : ZMod (F.order d))⟩ :
          Protocols.Signcryption.Ciphertext (BitString (msgLen n)) (F.order d)) = prot := by
      ext <;> simp [BitString.ofList_ofFn]
    rw [hprotEq, hcomp]
    simp [hmsgFn]
  · set prot := Protocols.Signcryption.signcrypt2
      (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF
      ((xB : ZMod (F.order d)) • F.generator d) (xA : ZMod (F.order d)) (k : ZMod (F.order d))
      (BitString.ofList (msgLen n) msg)
    have hcl : (List.ofFn prot.ct).length = msgLen n := List.length_ofFn
    rw [run_unsigncryptOracle_eq F .sdss2 msgLen n d KDF H _ xB _ hcl hs0 hr0]
    have hsNe : prot.s ≠ 0 := fun h => hs0 (by simp [h])
    have hrNe : prot.r ≠ 0 := by
      rcases hr0 with h | hr0
      · cases h
      · exact fun h => hr0 (by simp [h])
    have hkNe : (k : ZMod (F.order d)) ≠ 0 := fun hk => hsNe (by
      simp [prot, Protocols.Signcryption.signcrypt2, hk])
    have hden : 1 + (xA : ZMod (F.order d)) *
        H ((k : ZMod (F.order d)) • ((xB : ZMod (F.order d)) • F.generator d), msg) ≠ 0 :=
      fun hden => hsNe (by simp [prot, Protocols.Signcryption.signcrypt2, hmsgFn, hden])
    have hcomp := Protocols.Signcryption.unsigncrypt2_signcrypt2
      (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF (F.generator d)
      (xA : ZMod (F.order d)) (xB : ZMod (F.order d)) (k : ZMod (F.order d))
      (BitString.ofList (msgLen n) msg) hkNe (by simpa [prot,
        Protocols.Signcryption.signcrypt2, hmsgFn] using hrNe) (by simpa [hmsgFn] using hden)
    have hprotEq :
        (⟨BitString.ofList (msgLen n) (List.ofFn prot.ct),
          ((prot.r.val : ℕ) : ZMod (F.order d)),
          ((prot.s.val : ℕ) : ZMod (F.order d))⟩ :
          Protocols.Signcryption.Ciphertext (BitString (msgLen n)) (F.order d)) = prot := by
      ext <;> simp [BitString.ofList_ofFn]
    rw [hprotEq, hcomp]
    simp [hmsgFn]

/-- Unsigncryption unconditionally rejects ciphertexts with `c.s % F.order d = 0`,
`c.r % F.order d = 0` in `SDSS2`, or a non-canonical sender key (`F.isElem (d, yAWord) = false`). -/
theorem run_unsigncryptOracle_reject (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (oracle : SigncryptOp × List Bool → ProbComp (List Bool))
    (yAWord : List Bool) (xB : ℕ) (c : SigncryptCiphertext)
    (hrej : F.isElem (d, yAWord) = false ∨ c.s % F.order d = 0 ∨
      (v = .sdss2 ∧ c.r % F.order d = 0)) :
    (unsigncryptOracle F v msgLen n d yAWord xB c).run oracle = (pure none : ProbComp _) := by
  have hcond : (F.isElem (d, yAWord) && (c.s % F.order d != 0) &&
      ((v == .sdss1) || (c.r % F.order d != 0)) && (c.ct.length == msgLen n)) = false := by
    rcases hrej with hyA | hs | ⟨hv, hr⟩
    · simp [hyA]
    · simp [hs]
    · subst hv; simp [hr]
  dsimp only [unsigncryptOracle]
  rw [ite_eq_right (by simpa [Bool.false_eq_true] using hcond)]
  rfl

end Cslib.Crypto.Signcryption
