/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.UnitSampling
public import CslibFrontier.Crypto.Protocols.MasseyOmura
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Word-level Massey–Omura three-pass protocol over prime-order groups

This module lifts the fixed-group algebraic core in
`CslibFrontier/Crypto/Protocols/MasseyOmura.lean` to a strict-PPT word-level three-pass protocol
over any `PrimeOrderGroupFamily` `F`.

## Source attribution and modeling differences

Figure 1 of [MasseyOmura1986] (U.S. Patent 4,567,600) describes the three-pass inverse-exponent
algebra in a finite-field multiplicative embodiment with authenticated message origin. That
algebraic core maps directly to `Protocols.MasseyOmura.run` and
`Protocols.MasseyOmura.decrypt_run` (`masseyOmuraRun_encode_eq_protocols`,
`masseyOmuraDecrypt_run`).
Relative to that patent embodiment, this formalization makes three explicit changes:
1. **Prime-order group families (`PrimeOrderGroupFamily`)**: working in `F.Carrier d` of prime
   order `q = F.order d` ensures every nonzero residue modulo `q` is invertible and eliminates the
   composite-order quadratic-residuosity and subgroup leaks documented in
   `CslibFrontier/Crypto/Protocols/MasseyOmura.lean`.
2. **Bounded clamped exponent draws (`masseyOmuraKeyGen`)**: instead of idealized uniform sampling
   from the unit group, key generation draws a bounded modular exponent `r ← F.sampleExp n d`,
   clamps non-units to `1` via `Cslib.Crypto.unitOrOne`, and computes the exact modular inverse
   `BinaryGcd.modInv e q`. Every generated `MasseyOmuraKeyPair` satisfies `encExp * decExp ≡ 1
   [MOD q]` with certainty, giving zero decryption error.
3. **Unauthenticated channel**: omitting origin authentication exposes two structural boundaries:
   * **Identity fixed point (`masseyOmuraRun_zero`)**: the group identity `0` is fixed by every key
     pair across all three passes (`⟨encode 0, encode 0, encode 0⟩`), whereas every nonzero
     plaintext `m ≠ 0` has `pass1 ≠ encode 0` (`masseyOmuraTranscript_pass1_ne_zero`).
   * **Active man-in-the-middle attack (`masseyOmuraMitM`, `masseyOmuraMitM_recovers_exact`)**:
     without entity authentication, a strict-PPT active adversary that intercepts Alice's pass 1
     (`c₁`), plays Bob using its own valid key pair `(eM, dM)`, receives Alice's pass 3 (`c₃'`),
     and applies `dM` recovers every plaintext `m : F.Carrier d` with probability `1`.

Single fresh-key passive eavesdropper transcript security (real-vs-random and two-message IND-CPA)
under `PrimeOrderGroupFamily.DDH` on the nonzero generator-exponent interface is proved in
`CslibFrontier/Crypto/Computational/MasseyOmura/Security.lean`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraKeyPairs`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOKeyPairs`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOTranscript`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraExecOutput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOExecOutput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MasseyOmuraMitMReply`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOMitMReply`: named protocol records and their
  `enc_structure` encodings.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraSampleKeys`: deterministic key-pair derivation,
  strict-PPT key generation, and shared Alice/Bob session key sampling.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraPass1`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraPass2`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraPass3`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraRun`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraDecrypt`: word-level three-pass protocol steps.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraTranscript`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraExec`: randomized strict-PPT transcript generation
  and full three-pass execution built on `masseyOmuraSampleKeys`.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraMitMChallenge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraMitMRecover`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraMitM`: strict-PPT active man-in-the-middle attack
  against unauthenticated Massey–Omura.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyPair_modEq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyPair_validKey`: every derived key pair is a
  valid modular inverse and a `Protocols.MasseyOmura.ValidKey` on `Multiplicative (F.Carrier d)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraSampleKeys`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraTranscript`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraExec`: uniform strict-PPT certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraRun_encode_eq_protocols`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraDecrypt_run`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraExec_complete`: bridge to
  `Protocols.MasseyOmura.decrypt_run` and exact completeness for every group element.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraRun_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraTranscript_pass1_ne_zero`,
  `Cslib.Crypto.PrimeOrderGroupFamily.eval_masseyOmuraTranscript_decide_pass1_eq_zero`: identity
  fixed point and non-identity first-pass separation.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraMitMChallenge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraMitM_recovers_exact`: exact `100%` plaintext
  recovery by a strict-PPT active man-in-the-middle adversary.

## References

* [J. L. Massey, J. K. Omura, *Method and Apparatus for Maintaining the Privacy of Digital Messages
  Conveyed by Public Transmission* (U.S. Patent 4,567,600, Fig. 1)][MasseyOmura1986].
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MasseyOmura (Transcript ValidKey)

/-! ### Named protocol records and `enc_structure` encodings -/

/-- A Massey–Omura exponent key pair `(encExp, decExp)`: encryption exponent `encExp` paired with
its modular-inverse decryption exponent `decExp`. -/
structure MasseyOmuraKeyPair where
  /-- Encryption exponent applied on pass 1 (Alice) or pass 2 (Bob). -/
  encExp : ℕ
  /-- Decryption exponent applied on pass 3 (Alice) or final decryption (Bob). -/
  decExp : ℕ
  deriving DecidableEq

/-- Encoding of `MasseyOmuraKeyPair` as the framed pair `(encExp, decExp)` of binary natural
numbers (`encMOKeyPair_apply`). -/
enc_structure encMOKeyPair : MasseyOmuraKeyPair where
  encExp : encNat, decExp : encNat

/-- Independent Massey–Omura key pairs sampled for Alice and Bob in one three-pass session. -/
structure MasseyOmuraKeyPairs where
  /-- Alice's exponent key pair `(eA, dA)`. -/
  alice : MasseyOmuraKeyPair
  /-- Bob's exponent key pair `(eB, dB)`. -/
  bob : MasseyOmuraKeyPair
  deriving DecidableEq

/-- Encoding of `MasseyOmuraKeyPairs` as the framed pair `(alice, bob)` of `encMOKeyPair`
(`encMOKeyPairs_apply`). -/
enc_structure encMOKeyPairs : MasseyOmuraKeyPairs where
  alice : encMOKeyPair, bob : encMOKeyPair

/-- Encoding of a three-pass word transcript `⟨pass1, pass2, pass3⟩` as the right-nested framed
triple `(pass1, (pass2, pass3))` of bit strings (`encMOTranscript_apply`). -/
enc_structure encMOTranscript : Transcript (List Bool) where
  pass1 : encBits, pass2 : encBits, pass3 : encBits

/-- Output of a full word-level Massey–Omura execution: public three-pass `transcript` together
with Bob's decrypted `plaintext` word. -/
structure MasseyOmuraExecOutput where
  /-- Public three-pass word transcript `⟨pass1, pass2, pass3⟩`. -/
  transcript : Transcript (List Bool)
  /-- Bob's decrypted plaintext word from pass 3. -/
  plaintext : List Bool
  deriving DecidableEq

/-- Encoding of `MasseyOmuraExecOutput` as the framed pair `(transcript, plaintext)`
(`encMOExecOutput_apply`). -/
enc_structure encMOExecOutput : MasseyOmuraExecOutput where
  transcript : encMOTranscript, plaintext : encBits

/-- Output of active man-in-the-middle phase 1: spoofed `pass2` word sent to Alice together with
the attacker's private decryption exponent `decExp`. -/
structure MasseyOmuraMitMReply where
  /-- Spoofed pass-2 word `eM • pass1` returned to Alice. -/
  pass2 : List Bool
  /-- Attacker's private decryption exponent `dM` retained for pass 3. -/
  decExp : ℕ
  deriving DecidableEq

/-- Encoding of `MasseyOmuraMitMReply` as the framed pair `(pass2, decExp)`
(`encMOMitMReply_apply`). -/
enc_structure encMOMitMReply : MasseyOmuraMitMReply where
  pass2 : encBits, decExp : encNat

variable (F : PrimeOrderGroupFamily)

/-! ### Key generation -/

/-- Derive a valid `MasseyOmuraKeyPair` modulo `F.order d` from raw randomness `r`: non-units are
clamped to `1` via `Cslib.Crypto.unitOrOne`, and `decExp` is the modular inverse of `encExp` modulo
`F.order d`. -/
def masseyOmuraKeyPair (d : F.Desc) (r : ℕ) : MasseyOmuraKeyPair :=
  let e := unitOrOne (F.order d) r
  ⟨e, BinaryGcd.modInv e (F.order d)⟩

/-- Casting the encryption exponent `(F.masseyOmuraKeyPair d r).encExp` into `ZMod (F.order d)`
replaces `0` by `1` and preserves every nonzero residue. -/
theorem masseyOmuraKeyPair_encExp_cast (d : F.Desc) (r : ℕ) :
    ((F.masseyOmuraKeyPair d r).encExp : ZMod (F.order d)) =
      if (r : ZMod (F.order d)) = 0 then 1 else (r : ZMod (F.order d)) := by
  unfold masseyOmuraKeyPair unitOrOne
  by_cases h2 : (r : ZMod (F.order d)) = 0
  · have hdvd : F.order d ∣ r := (ZMod.natCast_eq_zero_iff r (F.order d)).mp h2
    have hgcd : Nat.gcd r (F.order d) ≠ 1 := by
      rw [Nat.gcd_eq_right hdvd]; exact (F.prime_order d).ne_one
    simp [h2, hgcd]
  · have hndvd : ¬ F.order d ∣ r := (ZMod.natCast_eq_zero_iff r (F.order d)).not.mp h2
    have hcop : Nat.gcd r (F.order d) = 1 :=
      ((F.prime_order d).coprime_iff_not_dvd.mpr hndvd).symm
    simp [h2, hcop]

/-- The encryption exponent of `masseyOmuraKeyPair` is always coprime to the group order. -/
theorem masseyOmuraKeyPair_coprime (d : F.Desc) (r : ℕ) :
    (F.masseyOmuraKeyPair d r).encExp.Coprime (F.order d) :=
  coprime_unitOrOne (F.order d) r

/-- The encryption and decryption exponents of `masseyOmuraKeyPair` are modular inverses modulo
`F.order d`. -/
theorem masseyOmuraKeyPair_modEq_one (d : F.Desc) (r : ℕ) :
    (F.masseyOmuraKeyPair d r).encExp * (F.masseyOmuraKeyPair d r).decExp ≡ 1 [MOD F.order d] :=
  BinaryGcd.mul_modInv_modEq_one (F.prime_order d).pos (F.masseyOmuraKeyPair_coprime d r)

/-- Every key pair produced by `masseyOmuraKeyPair` satisfies `Protocols.MasseyOmura.ValidKey` on
`Multiplicative (F.Carrier d)`. -/
theorem masseyOmuraKeyPair_validKey (d : F.Desc) (r : ℕ) :
    ValidKey (Multiplicative (F.Carrier d))
      (F.masseyOmuraKeyPair d r).encExp (F.masseyOmuraKeyPair d r).decExp := by
  refine Protocols.MasseyOmura.validKey_of_modEq_card ?_
  have hcard : Nat.card (Multiplicative (F.Carrier d)) = F.order d := by
    rw [Nat.card_congr Multiplicative.toAdd, F.card_carrier d]
  rw [hcard]
  exact F.masseyOmuraKeyPair_modEq_one d r

variable {F} in
/-- `masseyOmuraKeyPair` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraKeyPair {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {r : α → ℕ} (hd : ComputableInPolyTime d enc F.encDesc)
    (hr : ComputableInPolyTime r enc encNat) :
    ComputableInPolyTime (fun a => F.masseyOmuraKeyPair (d a) (r a)) enc encMOKeyPair := by
  have hord : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by fun_prop
  have he : ComputableInPolyTime (fun a => unitOrOne (F.order (d a)) (r a)) enc encNat :=
    computableInPolyTime_unitOrOne hord hr
  exact encMOKeyPair_mk_polyTime he (ComputableInPolyTime.binary_modInv' he hord)

/-- Strict-PPT key generation for Massey–Omura over `F.Carrier d`: sample an approximate uniform
exponent via `F.sampleExp n d` and derive a guaranteed-invertible `MasseyOmuraKeyPair`. -/
noncomputable def masseyOmuraKeyGen (n : ℕ) (d : F.Desc) : ProbComp MasseyOmuraKeyPair := do
  let r ← F.sampleExp n d
  return F.masseyOmuraKeyPair d r

variable {F} in
/-- `masseyOmuraKeyGen` is uniform strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate] theorem isPPTOn_masseyOmuraKeyGen {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encMOKeyPair (fun a => F.masseyOmuraKeyGen (n a) (d a)) := by
  unfold masseyOmuraKeyGen
  have hPair : ComputableInPolyTime (fun p : α × ℕ => F.masseyOmuraKeyPair (d p.1) p.2)
      (encProd enc encNat) encMOKeyPair := by
    fun_prop
  exact (F.isPPTOn_sampleExp hn hd).bind_with hPair.isPPTOn

private lemma zmod_mul_eq_one_of_modEq (d : F.Desc) {e k : ℕ} (h : e * k ≡ 1 [MOD F.order d]) :
    (e : ZMod (F.order d)) * (k : ZMod (F.order d)) = 1 := by
  rw [← Nat.cast_mul, ← Nat.cast_one (R := ZMod (F.order d))]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

/-- Every key pair in the support of `masseyOmuraKeyGen` satisfies
`key.encExp * key.decExp ≡ 1 [MOD F.order d]`. -/
theorem masseyOmuraKeyGen_modEq_one (n : ℕ) (d : F.Desc) {key : MasseyOmuraKeyPair}
    (h : key ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support) :
    key.encExp * key.decExp ≡ 1 [MOD F.order d] := by
  simp only [masseyOmuraKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at h
  rcases h with ⟨r, _, rfl⟩
  exact F.masseyOmuraKeyPair_modEq_one d r

/-- Every key pair in the support of `masseyOmuraKeyGen` has nonzero encryption exponent modulo
`F.order d`. -/
theorem masseyOmuraKeyGen_encExp_ne_zero (n : ℕ) (d : F.Desc) {key : MasseyOmuraKeyPair}
    (h : key ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support) :
    (key.encExp : ZMod (F.order d)) ≠ 0 := by
  have h1 := F.zmod_mul_eq_one_of_modEq d (F.masseyOmuraKeyGen_modEq_one n d h)
  intro h0
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Every key pair in the support of `masseyOmuraKeyGen` is a `Protocols.MasseyOmura.ValidKey` on
`Multiplicative (F.Carrier d)`. -/
theorem masseyOmuraKeyGen_validKey (n : ℕ) (d : F.Desc) {key : MasseyOmuraKeyPair}
    (h : key ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support) :
    ValidKey (Multiplicative (F.Carrier d)) key.encExp key.decExp := by
  refine Protocols.MasseyOmura.validKey_of_modEq_card ?_
  have hcard : Nat.card (Multiplicative (F.Carrier d)) = F.order d := by
    rw [Nat.card_congr Multiplicative.toAdd, F.card_carrier d]
  rw [hcard]
  exact F.masseyOmuraKeyGen_modEq_one n d h

/-! ### Word-level three-pass protocol and bridge to `Protocols.MasseyOmura` -/

/-- Pass 1 (Alice → Bob): mask the encoded plaintext word with Alice's encryption exponent `eA`. -/
def masseyOmuraPass1 (d : F.Desc) (eA : ℕ) (msgWord : List Bool) : List Bool :=
  F.smul (d, eA, msgWord)

/-- Pass 2 (Bob → Alice): mask pass 1 with Bob's encryption exponent `eB`. -/
def masseyOmuraPass2 (d : F.Desc) (eB : ℕ) (pass1 : List Bool) : List Bool :=
  F.smul (d, eB, pass1)

/-- Pass 3 (Alice → Bob): remove Alice's mask from pass 2 using Alice's decryption exponent
`dA`. -/
def masseyOmuraPass3 (d : F.Desc) (dA : ℕ) (pass2 : List Bool) : List Bool :=
  F.smul (d, dA, pass2)

/-- Deterministic word-level three-pass protocol run producing the public transcript
`⟨c₁, c₂, c₃⟩`. -/
def masseyOmuraRun (d : F.Desc) (eA eB dA : ℕ) (msgWord : List Bool) :
    Transcript (List Bool) :=
  let c₁ := F.masseyOmuraPass1 d eA msgWord
  let c₂ := F.masseyOmuraPass2 d eB c₁
  let c₃ := F.masseyOmuraPass3 d dA c₂
  ⟨c₁, c₂, c₃⟩

/-- Bob's final decryption step on pass 3 using his decryption exponent `dB`. -/
def masseyOmuraDecrypt (d : F.Desc) (dB : ℕ) (t : Transcript (List Bool)) : List Bool :=
  F.smul (d, dB, t.pass3)

variable {F} in
/-- `masseyOmuraRun` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraRun {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {eA eB dA : α → ℕ} {msgWord : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (heA : ComputableInPolyTime eA enc encNat)
    (heB : ComputableInPolyTime eB enc encNat) (hdA : ComputableInPolyTime dA enc encNat)
    (hm : ComputableInPolyTime msgWord enc encBits) :
    ComputableInPolyTime (fun a => F.masseyOmuraRun (d a) (eA a) (eB a) (dA a) (msgWord a))
      enc encMOTranscript := by
  have hc₁ : ComputableInPolyTime (fun a => F.masseyOmuraPass1 (d a) (eA a) (msgWord a))
      enc encBits := by unfold masseyOmuraPass1; fun_prop
  have hc₂ : ComputableInPolyTime
      (fun a => F.masseyOmuraPass2 (d a) (eB a) (F.masseyOmuraPass1 (d a) (eA a) (msgWord a)))
      enc encBits := by unfold masseyOmuraPass2; fun_prop
  have hc₃ : ComputableInPolyTime
      (fun a => F.masseyOmuraPass3 (d a) (dA a)
        (F.masseyOmuraPass2 (d a) (eB a) (F.masseyOmuraPass1 (d a) (eA a) (msgWord a))))
      enc encBits := by unfold masseyOmuraPass3; fun_prop
  exact encMOTranscript_mk_polyTime hc₁ hc₂ hc₃

variable {F} in
/-- `masseyOmuraDecrypt` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraDecrypt {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dB : α → ℕ} {t : α → Transcript (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdB : ComputableInPolyTime dB enc encNat)
    (ht : ComputableInPolyTime t enc encMOTranscript) :
    ComputableInPolyTime (fun a => F.masseyOmuraDecrypt (d a) (dB a) (t a)) enc encBits := by
  unfold masseyOmuraDecrypt
  fun_prop

private lemma natCast_smul_eq_toAdd_pow (d : F.Desc) (k : ℕ) (x : F.Carrier d) :
    (k : ZMod (F.order d)) • x = Multiplicative.toAdd (Multiplicative.ofAdd x ^ k) := by
  rw [toAdd_pow, toAdd_ofAdd, Nat.cast_smul_eq_nsmul]

/-- **Bridge to `Protocols.MasseyOmura.run`**: on an encoded group element `F.encode d m`, the
word-level run computes the field-wise encodings of `Protocols.MasseyOmura.run` in
`Multiplicative (F.Carrier d)` (matching the three-pass inverse-exponent algebra of
[MasseyOmura1986], Fig. 1). -/
theorem masseyOmuraRun_encode_eq_protocols (d : F.Desc) (eA eB dA : ℕ) (m : F.Carrier d) :
    let t := Protocols.MasseyOmura.run eA eB dA (Multiplicative.ofAdd m)
    F.masseyOmuraRun d eA eB dA (F.encode d m) =
      ⟨F.encode d (Multiplicative.toAdd t.pass1),
       F.encode d (Multiplicative.toAdd t.pass2),
       F.encode d (Multiplicative.toAdd t.pass3)⟩ := by
  dsimp only [masseyOmuraRun, masseyOmuraPass1, masseyOmuraPass2, masseyOmuraPass3,
    Protocols.MasseyOmura.run]
  simp only [F.smul_encode, F.natCast_smul_eq_toAdd_pow, ofAdd_toAdd]

/-- Algebraic form of the word-level transcript when Alice's key pair satisfies
`eA * dA ≡ 1 [MOD F.order d]`: the three passes are `eA • m`, `(eA * eB) • m`, and `eB • m`. -/
theorem masseyOmuraRun_encode_eq (d : F.Desc) {eA dA : ℕ} (eB : ℕ)
    (hA : eA * dA ≡ 1 [MOD F.order d]) (m : F.Carrier d) :
    F.masseyOmuraRun d eA eB dA (F.encode d m) =
      ⟨F.encode d ((eA : ZMod (F.order d)) • m),
       F.encode d (((eA : ZMod (F.order d)) * (eB : ZMod (F.order d))) • m),
       F.encode d ((eB : ZMod (F.order d)) • m)⟩ := by
  have hinv : (dA : ZMod (F.order d)) * (eA : ZMod (F.order d)) = 1 := by
    rw [mul_comm]; exact F.zmod_mul_eq_one_of_modEq d hA
  dsimp only [masseyOmuraRun, masseyOmuraPass1, masseyOmuraPass2, masseyOmuraPass3]
  simp only [F.smul_encode, smul_smul]
  refine congrArg₂ (Transcript.mk _) ?_ ?_
  · rw [mul_comm]
  · rw [← mul_assoc, mul_comm (dA : ZMod (F.order d)), mul_assoc, hinv, mul_one]

/-- **Exact decryption correctness**: whenever Alice and Bob hold valid modular-inverse key pairs
modulo `F.order d`, Bob's word-level decryption recovers `F.encode d m` for every group element
`m : F.Carrier d`, proved via `Protocols.MasseyOmura.decrypt_run`. -/
theorem masseyOmuraDecrypt_run (d : F.Desc) {eA dA eB dB : ℕ}
    (hA : eA * dA ≡ 1 [MOD F.order d]) (hB : eB * dB ≡ 1 [MOD F.order d]) (m : F.Carrier d) :
    F.masseyOmuraDecrypt d dB (F.masseyOmuraRun d eA eB dA (F.encode d m)) = F.encode d m := by
  have hcard : Nat.card (Multiplicative (F.Carrier d)) = F.order d := by
    rw [Nat.card_congr Multiplicative.toAdd, F.card_carrier d]
  have hVA : ValidKey (Multiplicative (F.Carrier d)) eA dA :=
    Protocols.MasseyOmura.validKey_of_modEq_card (hcard.symm ▸ hA)
  have hVB : ValidKey (Multiplicative (F.Carrier d)) eB dB :=
    Protocols.MasseyOmura.validKey_of_modEq_card (hcard.symm ▸ hB)
  have hrun := F.masseyOmuraRun_encode_eq_protocols d eA eB dA m
  have hdec := Protocols.MasseyOmura.decrypt_run hVA hVB (Multiplicative.ofAdd m)
  have hdec' := congrArg Multiplicative.toAdd hdec
  dsimp only [masseyOmuraDecrypt]
  rw [hrun, F.smul_encode, F.natCast_smul_eq_toAdd_pow, ofAdd_toAdd]
  exact congrArg (F.encode d) (by simpa [Protocols.MasseyOmura.decrypt] using hdec')

/-! ### Randomized protocol execution -/

/-- Shared Alice/Bob key sampling for one Massey–Omura session: independently draw valid key pairs
for Alice and Bob via `masseyOmuraKeyGen`. -/
noncomputable def masseyOmuraSampleKeys (n : ℕ) (d : F.Desc) : ProbComp MasseyOmuraKeyPairs := do
  let alice ← F.masseyOmuraKeyGen n d
  let bob ← F.masseyOmuraKeyGen n d
  return ⟨alice, bob⟩

variable {F} in
/-- `masseyOmuraSampleKeys` is uniform strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate] theorem isPPTOn_masseyOmuraSampleKeys {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} (hn : ComputableInPolyTime n enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) :
    IsPPTOn enc encMOKeyPairs (fun a => F.masseyOmuraSampleKeys (n a) (d a)) := by
  unfold masseyOmuraSampleKeys
  have hA := isPPTOn_masseyOmuraKeyGen hn hd
  have hB : IsPPTOn (encProd enc encMOKeyPair) encMOKeyPair
      (fun p : α × MasseyOmuraKeyPair => F.masseyOmuraKeyGen (n p.1) (d p.1)) :=
    isPPTOn_masseyOmuraKeyGen (by fun_prop) (by fun_prop)
  have hPair : ComputableInPolyTime
      (fun p : (α × MasseyOmuraKeyPair) × MasseyOmuraKeyPair =>
        MasseyOmuraKeyPairs.mk p.1.2 p.2)
      (encProd (encProd enc encMOKeyPair) encMOKeyPair) encMOKeyPairs := by
    fun_prop
  exact hA.bind_with (hB.bind_with hPair.isPPTOn)

/-- Randomized strict-PPT three-pass transcript generation: sample Alice and Bob's session keys via
`masseyOmuraSampleKeys` and run the three passes on `msgWord`. -/
noncomputable def masseyOmuraTranscript (n : ℕ) (d : F.Desc) (msgWord : List Bool) :
    ProbComp (Transcript (List Bool)) := do
  let keys ← F.masseyOmuraSampleKeys n d
  return F.masseyOmuraRun d keys.alice.encExp keys.bob.encExp keys.alice.decExp msgWord

/-- Full randomized strict-PPT execution of the Massey–Omura protocol returning the public
transcript together with Bob's decrypted word. -/
noncomputable def masseyOmuraExec (n : ℕ) (d : F.Desc) (msgWord : List Bool) :
    ProbComp MasseyOmuraExecOutput := do
  let keys ← F.masseyOmuraSampleKeys n d
  let t := F.masseyOmuraRun d keys.alice.encExp keys.bob.encExp keys.alice.decExp msgWord
  return ⟨t, F.masseyOmuraDecrypt d keys.bob.decExp t⟩

variable {F} in
/-- `masseyOmuraTranscript` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_masseyOmuraTranscript {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {msgWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hm : ComputableInPolyTime msgWord enc encBits) :
    IsPPTOn enc encMOTranscript (fun a => F.masseyOmuraTranscript (n a) (d a) (msgWord a)) := by
  unfold masseyOmuraTranscript
  have hRun : ComputableInPolyTime
      (fun p : α × MasseyOmuraKeyPairs =>
        F.masseyOmuraRun (d p.1) p.2.alice.encExp p.2.bob.encExp p.2.alice.decExp (msgWord p.1))
      (encProd enc encMOKeyPairs) encMOTranscript := by
    fun_prop
  exact (isPPTOn_masseyOmuraSampleKeys hn hd).bind_with hRun.isPPTOn

variable {F} in
/-- `masseyOmuraExec` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_masseyOmuraExec {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {msgWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hm : ComputableInPolyTime msgWord enc encBits) :
    IsPPTOn enc encMOExecOutput (fun a => F.masseyOmuraExec (n a) (d a) (msgWord a)) := by
  unfold masseyOmuraExec
  have hOut : ComputableInPolyTime
      (fun p : α × MasseyOmuraKeyPairs =>
        let t := F.masseyOmuraRun (d p.1) p.2.alice.encExp p.2.bob.encExp p.2.alice.decExp
          (msgWord p.1)
        MasseyOmuraExecOutput.mk t (F.masseyOmuraDecrypt (d p.1) p.2.bob.decExp t))
      (encProd enc encMOKeyPairs) encMOExecOutput := by
    fun_prop
  exact (isPPTOn_masseyOmuraSampleKeys hn hd).bind_with hOut.isPPTOn

/-- **Exact completeness of randomized execution**: for every security parameter `n`, group
parameters `d`, and group element `m : F.Carrier d`, Bob's decrypted word equals `F.encode d m`
with probability `1` (every outcome in the support matches). -/
theorem masseyOmuraExec_complete (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    {out : MasseyOmuraExecOutput}
    (hout : out ∈ (ProbComp.eval (F.masseyOmuraExec n d (F.encode d m))).support) :
    out.plaintext = F.encode d m := by
  simp only [masseyOmuraExec, masseyOmuraSampleKeys, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hout
  rcases hout with ⟨_, ⟨keyA, hA, keyB, hB, rfl⟩, rfl⟩
  exact F.masseyOmuraDecrypt_run d
    (F.masseyOmuraKeyGen_modEq_one n d hA) (F.masseyOmuraKeyGen_modEq_one n d hB) m

/-! ### Structural boundaries: identity fixed point and active MitM attack -/

/-- **Identity fixed point**: encrypting the group identity `0` fixes all three passes at
`F.encode d 0` for every triple of exponents `(eA, eB, dA)`. -/
theorem masseyOmuraRun_zero (d : F.Desc) (eA eB dA : ℕ) :
    F.masseyOmuraRun d eA eB dA (F.encode d 0) =
      ⟨F.encode d 0, F.encode d 0, F.encode d 0⟩ := by
  dsimp only [masseyOmuraRun, masseyOmuraPass1, masseyOmuraPass2, masseyOmuraPass3]
  simp [F.smul_encode]

/-- Every transcript in the support of `masseyOmuraTranscript` on a nonzero plaintext `m ≠ 0` has
`pass1 ≠ F.encode d 0`. -/
theorem masseyOmuraTranscript_pass1_ne_zero (n : ℕ) (d : F.Desc) {m : F.Carrier d} (hm : m ≠ 0)
    {t : Transcript (List Bool)}
    (ht : t ∈ (ProbComp.eval (F.masseyOmuraTranscript n d (F.encode d m))).support) :
    t.pass1 ≠ F.encode d 0 := by
  simp only [masseyOmuraTranscript, masseyOmuraSampleKeys, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ht
  rcases ht with ⟨_, ⟨keyA, hA, _, _, rfl⟩, rfl⟩
  intro heq
  simp only [masseyOmuraRun, masseyOmuraPass1, F.smul_encode] at heq
  have hzero : (keyA.encExp : ZMod (F.order d)) • m = 0 := F.encode_injective d heq
  have hinv : (keyA.decExp : ZMod (F.order d)) * (keyA.encExp : ZMod (F.order d)) = 1 := by
    rw [mul_comm]; exact F.zmod_mul_eq_one_of_modEq d (F.masseyOmuraKeyGen_modEq_one n d hA)
  have hm0 : m = 0 := by
    calc m = (1 : ZMod (F.order d)) • m := (one_smul _ _).symm
      _ = ((keyA.decExp : ZMod (F.order d)) * (keyA.encExp : ZMod (F.order d))) • m := by
          rw [hinv]
      _ = (keyA.decExp : ZMod (F.order d)) • ((keyA.encExp : ZMod (F.order d)) • m) :=
          mul_smul _ _ _
      _ = 0 := by rw [hzero, smul_zero]
  exact hm hm0

/-- Testing `pass1 = F.encode d 0` on a `masseyOmuraTranscript` of any nonzero plaintext `m ≠ 0`
returns `false` with probability `1`. -/
theorem eval_masseyOmuraTranscript_decide_pass1_eq_zero (n : ℕ) (d : F.Desc)
    {m : F.Carrier d} (hm : m ≠ 0) :
    ((ProbComp.eval (F.masseyOmuraTranscript n d (F.encode d m))).bind fun t =>
      PMF.pure (decide (t.pass1 = F.encode d 0))) = PMF.pure false := by
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun t ht => ?_).trans
    (PMF.bind_const _ _)
  simp [F.masseyOmuraTranscript_pass1_ne_zero n d hm ht]

/-- Active man-in-the-middle phase 1: upon intercepting Alice's pass 1 (`pass1`), the attacker
generates its own valid `MasseyOmuraKeyPair` and replies with a spoofed pass 2 `eM • pass1` while
retaining `dM` as private state. -/
noncomputable def masseyOmuraMitMChallenge (n : ℕ) (d : F.Desc) (pass1 : List Bool) :
    ProbComp MasseyOmuraMitMReply := do
  let keyM ← F.masseyOmuraKeyGen n d
  return ⟨F.masseyOmuraPass2 d keyM.encExp pass1, keyM.decExp⟩

/-- Active man-in-the-middle phase 2: upon receiving Alice's pass 3 (`pass3`), the attacker
applies its own decryption exponent `dM` to recover the plaintext word. -/
def masseyOmuraMitMRecover (d : F.Desc) (dM : ℕ) (pass3 : List Bool) : List Bool :=
  F.smul (d, dM, pass3)

/-- Full active man-in-the-middle interaction against Alice with key pair `(eA, dA)` on `msgWord`:
Alice sends pass 1, the MitM impersonates Bob using `masseyOmuraMitMChallenge`, Alice unblinds
with `dA`, and the MitM recovers the plaintext with `masseyOmuraMitMRecover`. -/
noncomputable def masseyOmuraMitM (n : ℕ) (d : F.Desc) (eA dA : ℕ) (msgWord : List Bool) :
    ProbComp (List Bool) := do
  let c₁ := F.masseyOmuraPass1 d eA msgWord
  let mitm ← F.masseyOmuraMitMChallenge n d c₁
  let c₃' := F.masseyOmuraPass3 d dA mitm.pass2
  return F.masseyOmuraMitMRecover d mitm.decExp c₃'

variable {F} in
/-- The active man-in-the-middle challenge phase is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_masseyOmuraMitMChallenge {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {pass1 : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hp₁ : ComputableInPolyTime pass1 enc encBits) :
    IsPPTOn enc encMOMitMReply
      (fun a => F.masseyOmuraMitMChallenge (n a) (d a) (pass1 a)) := by
  unfold masseyOmuraMitMChallenge
  have hc₂ : ComputableInPolyTime
      (fun p : α × MasseyOmuraKeyPair => F.masseyOmuraPass2 (d p.1) p.2.encExp (pass1 p.1))
      (encProd enc encMOKeyPair) encBits := by
    unfold masseyOmuraPass2
    fun_prop
  have hStep : ComputableInPolyTime
      (fun p : α × MasseyOmuraKeyPair =>
        MasseyOmuraMitMReply.mk (F.masseyOmuraPass2 (d p.1) p.2.encExp (pass1 p.1)) p.2.decExp)
      (encProd enc encMOKeyPair) encMOMitMReply :=
    encMOMitMReply_mk_polyTime hc₂ (by fun_prop)
  exact (isPPTOn_masseyOmuraKeyGen hn hd).bind_with hStep.isPPTOn

variable {F} in
/-- The active man-in-the-middle recovery phase is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_masseyOmuraMitMRecover {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {dM : α → ℕ} {pass3 : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hdM : ComputableInPolyTime dM enc encNat)
    (hp₃ : ComputableInPolyTime pass3 enc encBits) :
    ComputableInPolyTime (fun a => F.masseyOmuraMitMRecover (d a) (dM a) (pass3 a)) enc encBits :=
  by unfold masseyOmuraMitMRecover; fun_prop

/-- **Exact active man-in-the-middle recovery**: for every valid Alice key pair
`eA * dA ≡ 1 [MOD F.order d]` and every plaintext `m : F.Carrier d`, the strict-PPT active MitM
attacker recovers `F.encode d m` with probability `1`. -/
theorem masseyOmuraMitM_recovers_exact (n : ℕ) (d : F.Desc) {eA dA : ℕ}
    (hA : eA * dA ≡ 1 [MOD F.order d]) (m : F.Carrier d) :
    ProbComp.eval (F.masseyOmuraMitM n d eA dA (F.encode d m)) = PMF.pure (F.encode d m) := by
  simp only [masseyOmuraMitM, masseyOmuraMitMChallenge, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (F.encode d m)) fun keyM hM => ?_).trans
    (PMF.bind_const _ _)
  exact congrArg PMF.pure (F.masseyOmuraDecrypt_run d hA (F.masseyOmuraKeyGen_modEq_one n d hM) m)

end Cslib.Crypto.PrimeOrderGroupFamily
