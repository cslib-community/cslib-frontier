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
over any `PrimeOrderGroupFamily` `F` (Shamir, 1980; Massey and Omura, 1983).

Because every group `F.Carrier d` has prime order `q = F.order d`, every nonzero residue modulo `q`
is invertible and there are no nontrivial proper subgroups (eliminating the composite-order
quadratic-residuosity and subgroup leaks documented in
`CslibFrontier/Crypto/Protocols/MasseyOmura.lean`). Key
generation `masseyOmuraKeyGen` draws a modular exponent `r ← F.sampleExp n d`, clamps non-units
via `Cslib.Crypto.unitOrOne`, and computes the exact modular inverse `BinaryGcd.modInv e q`. Every
generated key pair satisfies `e * k ≡ 1 [MOD q]` with certainty, giving zero decryption error.

The module also formalizes two fundamental structural boundaries of the unauthenticated three-pass
protocol:
* **Identity fixed point (`masseyOmuraRun_zero`)**: the group identity `0` is fixed by every key
  pair across all three passes (`⟨encode 0, encode 0, encode 0⟩`), so passive eavesdropper
  indistinguishability cannot include `0`.
* **Active man-in-the-middle attack (`masseyOmuraMitM`, `masseyOmuraMitM_recovers_exact`)**:
  without entity authentication, a strict-PPT active adversary that intercepts Alice's pass 1
  (`c₁`), plays Bob using its own valid key pair `(eM, dM)`, receives Alice's pass 3 (`c₃'`), and
  applies `dM` recovers every plaintext `m : F.Carrier d` with probability `1`.

Passive eavesdropper real-vs-random and IND-CPA security under `PrimeOrderGroupFamily.DDH` for
nonzero generator-exponent plaintexts are proved in
`CslibFrontier/Crypto/Computational/MasseyOmura/Security.lean`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.encMOKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMOTranscript`: encodings for key pairs and three-pass
  word transcripts.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyPair`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyGen`: deterministic key-pair derivation and
  strict-PPT key generation over `F.Carrier d`.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraPass1`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraPass2`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraPass3`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraRun`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraDecrypt`: word-level three-pass protocol steps.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraTranscript`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraExec`: randomized strict-PPT transcript generation
  and full three-pass execution.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraMitMChallenge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraMitMRecover`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraMitM`: strict-PPT active man-in-the-middle attack
  against unauthenticated Massey–Omura.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyPair_modEq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraKeyPair_validKey`: every derived key pair is a
  valid modular inverse and a `Protocols.MasseyOmura.ValidKey` on `Multiplicative (F.Carrier d)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraKeyGen`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraTranscript`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraExec`: uniform strict-PPT certificates.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraRun_encode_eq_protocols`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraDecrypt_run`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraExec_complete`: bridge to
  `Protocols.MasseyOmura.decrypt_run` and exact completeness for every group element.
* `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraRun_zero`: the identity element fixes all three
  passes under every key triple.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_masseyOmuraMitMChallenge`,
  `Cslib.Crypto.PrimeOrderGroupFamily.masseyOmuraMitM_recovers_exact`: exact `100%` plaintext
  recovery by a strict-PPT active man-in-the-middle adversary.

## References

* Adi Shamir, three-pass secret communication protocol (Shamir, 1980).
* James L. Massey and Jimmy K. Omura, three-pass commutative encryption protocol
  (Massey and Omura, 1983).
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MasseyOmura (Transcript ValidKey)

variable (F : PrimeOrderGroupFamily)

/-! ### Encodings for key pairs and three-pass transcripts -/

/-- Encoding of a Massey–Omura exponent key pair `(e, k) : ℕ × ℕ`. -/
abbrev encMOKeyPair : (ℕ × ℕ) ↪ List Bool :=
  encProd encNat encNat

/-- Encoding of a three-pass word transcript `⟨pass1, pass2, pass3⟩` as a framed triple of bit
strings. -/
def encMOTranscript : Transcript (List Bool) ↪ List Bool where
  toFun t := encProd encBits (encProd encBits encBits) (t.pass1, t.pass2, t.pass3)
  inj' t₁ t₂ h := by
    have h' := (encProd encBits (encProd encBits encBits)).injective h
    cases t₁; cases t₂
    simp only [Prod.mk.injEq] at h'
    simp [h']

/-- Unfolding lemma for `encMOTranscript`. -/
@[simp] theorem encMOTranscript_apply (t : Transcript (List Bool)) :
    encMOTranscript t = encProd encBits (encProd encBits encBits) (t.pass1, t.pass2, t.pass3) :=
  rfl

/-- Constructing a word transcript is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_transcript_mk {α : Type} {enc : α ↪ List Bool}
    {p₁ p₂ p₃ : α → List Bool} (hp₁ : ComputableInPolyTime p₁ enc encBits)
    (hp₂ : ComputableInPolyTime p₂ enc encBits) (hp₃ : ComputableInPolyTime p₃ enc encBits) :
    ComputableInPolyTime (fun a => Transcript.mk (p₁ a) (p₂ a) (p₃ a)) enc encMOTranscript :=
  .of_enc_eq (hp₁.prod (hp₂.prod hp₃)) fun _ => rfl

/-- Extracting `pass1` from an encoded word transcript is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_transcript_pass1 {α : Type} {enc : α ↪ List Bool}
    {t : α → Transcript (List Bool)} (ht : ComputableInPolyTime t enc encMOTranscript) :
    ComputableInPolyTime (fun a => (t a).pass1) enc encBits :=
  (ComputableInPolyTime.fst encBits (encProd encBits encBits)).comp
    (ComputableInPolyTime.of_enc_eq ht fun _ => rfl)

/-- Extracting `pass2` from an encoded word transcript is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_transcript_pass2 {α : Type} {enc : α ↪ List Bool}
    {t : α → Transcript (List Bool)} (ht : ComputableInPolyTime t enc encMOTranscript) :
    ComputableInPolyTime (fun a => (t a).pass2) enc encBits :=
  (ComputableInPolyTime.fst encBits encBits).comp
    ((ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp
      (ComputableInPolyTime.of_enc_eq ht fun _ => rfl))

/-- Extracting `pass3` from an encoded word transcript is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_transcript_pass3 {α : Type} {enc : α ↪ List Bool}
    {t : α → Transcript (List Bool)} (ht : ComputableInPolyTime t enc encMOTranscript) :
    ComputableInPolyTime (fun a => (t a).pass3) enc encBits :=
  (ComputableInPolyTime.snd encBits encBits).comp
    ((ComputableInPolyTime.snd encBits (encProd encBits encBits)).comp
      (ComputableInPolyTime.of_enc_eq ht fun _ => rfl))

/-! ### Key generation -/

/-- Derive a valid Massey–Omura exponent key pair `(e, k)` modulo `F.order d` from raw randomness
`r`: non-units are clamped to `1` via `Cslib.Crypto.unitOrOne`, and `k` is the modular inverse of
`e` modulo `F.order d`. -/
def masseyOmuraKeyPair (d : F.Desc) (r : ℕ) : ℕ × ℕ :=
  let e := unitOrOne (F.order d) r
  (e, BinaryGcd.modInv e (F.order d))

/-- Casting the encryption exponent `(F.masseyOmuraKeyPair d r).1` into `ZMod (F.order d)`
replaces `0` by `1` and preserves every nonzero residue. -/
theorem masseyOmuraKeyPair_fst_cast (d : F.Desc) (r : ℕ) :
    ((F.masseyOmuraKeyPair d r).1 : ZMod (F.order d)) =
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
    (F.masseyOmuraKeyPair d r).1.Coprime (F.order d) :=
  coprime_unitOrOne (F.order d) r

/-- The encryption and decryption exponents of `masseyOmuraKeyPair` are modular inverses modulo
`F.order d`. -/
theorem masseyOmuraKeyPair_modEq_one (d : F.Desc) (r : ℕ) :
    (F.masseyOmuraKeyPair d r).1 * (F.masseyOmuraKeyPair d r).2 ≡ 1 [MOD F.order d] :=
  BinaryGcd.mul_modInv_modEq_one (F.prime_order d).pos (F.masseyOmuraKeyPair_coprime d r)

/-- Every key pair produced by `masseyOmuraKeyPair` satisfies `Protocols.MasseyOmura.ValidKey` on
`Multiplicative (F.Carrier d)`. -/
theorem masseyOmuraKeyPair_validKey (d : F.Desc) (r : ℕ) :
    ValidKey (Multiplicative (F.Carrier d))
      (F.masseyOmuraKeyPair d r).1 (F.masseyOmuraKeyPair d r).2 := by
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
  exact he.prod (ComputableInPolyTime.binary_modInv' he hord)

/-- Strict-PPT key generation for Massey–Omura over `F.Carrier d`: sample an approximate uniform
exponent via `F.sampleExp n d` and derive a guaranteed-invertible key pair `(e, k)`. -/
noncomputable def masseyOmuraKeyGen (n : ℕ) (d : F.Desc) : ProbComp (ℕ × ℕ) := do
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
      (encProd enc encNat) encMOKeyPair :=
    computableInPolyTime_masseyOmuraKeyPair
      (hd.comp (ComputableInPolyTime.fst enc encNat)) (ComputableInPolyTime.snd enc encNat)
  exact (F.isPPTOn_sampleExp hn hd).bind_with hPair.isPPTOn

/-- Every key pair in the support of `masseyOmuraKeyGen` satisfies `e * k ≡ 1 [MOD F.order d]`. -/
theorem masseyOmuraKeyGen_modEq_one (n : ℕ) (d : F.Desc) {e k : ℕ}
    (h : (e, k) ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support) :
    e * k ≡ 1 [MOD F.order d] := by
  simp only [masseyOmuraKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at h
  rcases h with ⟨r, _, hr⟩
  have he : e = (F.masseyOmuraKeyPair d r).1 := congrArg Prod.fst hr
  have hk : k = (F.masseyOmuraKeyPair d r).2 := congrArg Prod.snd hr
  rw [he, hk]
  exact F.masseyOmuraKeyPair_modEq_one d r

/-- Every key pair in the support of `masseyOmuraKeyGen` has nonzero encryption exponent modulo
`F.order d`. -/
theorem masseyOmuraKeyGen_fst_ne_zero (n : ℕ) (d : F.Desc) {e k : ℕ}
    (h : (e, k) ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support) :
    (e : ZMod (F.order d)) ≠ 0 := by
  have hmod := F.masseyOmuraKeyGen_modEq_one n d h
  intro h0
  have h1 : (e : ZMod (F.order d)) * (k : ZMod (F.order d)) = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one (R := ZMod (F.order d))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Every key pair in the support of `masseyOmuraKeyGen` is a `Protocols.MasseyOmura.ValidKey` on
`Multiplicative (F.Carrier d)`. -/
theorem masseyOmuraKeyGen_validKey (n : ℕ) (d : F.Desc) {e k : ℕ}
    (h : (e, k) ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support) :
    ValidKey (Multiplicative (F.Carrier d)) e k := by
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
  exact computableInPolyTime_transcript_mk hc₁ hc₂ hc₃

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
`Multiplicative (F.Carrier d)`. -/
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
    rw [mul_comm, ← Nat.cast_mul, ← Nat.cast_one (R := ZMod (F.order d))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hA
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

/-- Randomized strict-PPT three-pass transcript generation: Alice and Bob independently sample
valid key pairs via `masseyOmuraKeyGen`, and run the three passes on `msgWord`. -/
noncomputable def masseyOmuraTranscript (n : ℕ) (d : F.Desc) (msgWord : List Bool) :
    ProbComp (Transcript (List Bool)) := do
  let keyA ← F.masseyOmuraKeyGen n d
  let keyB ← F.masseyOmuraKeyGen n d
  return F.masseyOmuraRun d keyA.1 keyB.1 keyA.2 msgWord

/-- Full randomized strict-PPT execution of the Massey–Omura protocol returning the public
transcript together with Bob's decrypted word. -/
noncomputable def masseyOmuraExec (n : ℕ) (d : F.Desc) (msgWord : List Bool) :
    ProbComp (Transcript (List Bool) × List Bool) := do
  let keyA ← F.masseyOmuraKeyGen n d
  let keyB ← F.masseyOmuraKeyGen n d
  let t := F.masseyOmuraRun d keyA.1 keyB.1 keyA.2 msgWord
  return (t, F.masseyOmuraDecrypt d keyB.2 t)

private lemma computableInPolyTime_masseyOmuraRun_keys {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {msgWord : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hm : ComputableInPolyTime msgWord enc encBits) :
    ComputableInPolyTime
      (fun p : (α × (ℕ × ℕ)) × (ℕ × ℕ) =>
        F.masseyOmuraRun (d p.1.1) p.1.2.1 p.2.1 p.1.2.2 (msgWord p.1.1))
      (encProd (encProd enc encMOKeyPair) encMOKeyPair) encMOTranscript := by
  have ha : ComputableInPolyTime (fun p : (α × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1)
      (encProd (encProd enc encMOKeyPair) encMOKeyPair) enc :=
    (ComputableInPolyTime.fst enc encMOKeyPair).comp (ComputableInPolyTime.fst _ _)
  have hkA : ComputableInPolyTime (fun p : (α × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2)
      (encProd (encProd enc encMOKeyPair) encMOKeyPair) encMOKeyPair :=
    (ComputableInPolyTime.snd enc encMOKeyPair).comp (ComputableInPolyTime.fst _ _)
  have hkB : ComputableInPolyTime (fun p : (α × (ℕ × ℕ)) × (ℕ × ℕ) => p.2)
      (encProd (encProd enc encMOKeyPair) encMOKeyPair) encMOKeyPair :=
    ComputableInPolyTime.snd _ _
  exact computableInPolyTime_masseyOmuraRun (hd.comp ha)
    ((ComputableInPolyTime.fst encNat encNat).comp hkA)
    ((ComputableInPolyTime.fst encNat encNat).comp hkB)
    ((ComputableInPolyTime.snd encNat encNat).comp hkA) (hm.comp ha)

variable {F} in
/-- `masseyOmuraTranscript` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_masseyOmuraTranscript {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {msgWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hm : ComputableInPolyTime msgWord enc encBits) :
    IsPPTOn enc encMOTranscript (fun a => F.masseyOmuraTranscript (n a) (d a) (msgWord a)) := by
  unfold masseyOmuraTranscript
  have hA : IsPPTOn enc encMOKeyPair (fun a => F.masseyOmuraKeyGen (n a) (d a)) :=
    isPPTOn_masseyOmuraKeyGen hn hd
  have hB : IsPPTOn (encProd enc encMOKeyPair) encMOKeyPair
      (fun p : α × (ℕ × ℕ) => F.masseyOmuraKeyGen (n p.1) (d p.1)) :=
    isPPTOn_masseyOmuraKeyGen (hn.comp (ComputableInPolyTime.fst enc encMOKeyPair))
      (hd.comp (ComputableInPolyTime.fst enc encMOKeyPair))
  exact hA.bind_with (hB.bind_with (F.computableInPolyTime_masseyOmuraRun_keys hd hm).isPPTOn)

variable {F} in
/-- `masseyOmuraExec` is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_masseyOmuraExec {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {msgWord : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hm : ComputableInPolyTime msgWord enc encBits) :
    IsPPTOn enc (encProd encMOTranscript encBits)
      (fun a => F.masseyOmuraExec (n a) (d a) (msgWord a)) := by
  unfold masseyOmuraExec
  have hA : IsPPTOn enc encMOKeyPair (fun a => F.masseyOmuraKeyGen (n a) (d a)) :=
    isPPTOn_masseyOmuraKeyGen hn hd
  have hB : IsPPTOn (encProd enc encMOKeyPair) encMOKeyPair
      (fun p : α × (ℕ × ℕ) => F.masseyOmuraKeyGen (n p.1) (d p.1)) :=
    isPPTOn_masseyOmuraKeyGen (hn.comp (ComputableInPolyTime.fst enc encMOKeyPair))
      (hd.comp (ComputableInPolyTime.fst enc encMOKeyPair))
  have ha : ComputableInPolyTime (fun p : (α × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1)
      (encProd (encProd enc encMOKeyPair) encMOKeyPair) enc :=
    (ComputableInPolyTime.fst enc encMOKeyPair).comp (ComputableInPolyTime.fst _ _)
  have hdB : ComputableInPolyTime (fun p : (α × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2)
      (encProd (encProd enc encMOKeyPair) encMOKeyPair) encNat :=
    (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _)
  have ht := F.computableInPolyTime_masseyOmuraRun_keys hd hm
  have hOut : ComputableInPolyTime
      (fun p : (α × (ℕ × ℕ)) × (ℕ × ℕ) =>
        let t := F.masseyOmuraRun (d p.1.1) p.1.2.1 p.2.1 p.1.2.2 (msgWord p.1.1)
        (t, F.masseyOmuraDecrypt (d p.1.1) p.2.2 t))
      (encProd (encProd enc encMOKeyPair) encMOKeyPair) (encProd encMOTranscript encBits) :=
    ht.prod (computableInPolyTime_masseyOmuraDecrypt (hd.comp ha) hdB ht)
  exact hA.bind_with (hB.bind_with hOut.isPPTOn)

/-- **Exact completeness of randomized execution**: for every security parameter `n`, group
parameters `d`, and group element `m : F.Carrier d`, Bob's decrypted word equals `F.encode d m`
with probability `1` (every outcome in the support matches). -/
theorem masseyOmuraExec_complete (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    {out : Transcript (List Bool) × List Bool}
    (hout : out ∈ (ProbComp.eval (F.masseyOmuraExec n d (F.encode d m))).support) :
    out.2 = F.encode d m := by
  simp only [masseyOmuraExec, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hout
  rcases hout with ⟨⟨eA, dA⟩, hA, ⟨eB, dB⟩, hB, rfl⟩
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

/-- Active man-in-the-middle phase 1: upon intercepting Alice's pass 1 (`pass1`), the attacker
generates its own valid key pair `(eM, dM)` and replies with a spoofed pass 2 `eM • pass1` while
retaining `dM` as private state. -/
noncomputable def masseyOmuraMitMChallenge (n : ℕ) (d : F.Desc) (pass1 : List Bool) :
    ProbComp (List Bool × ℕ) := do
  let keyM ← F.masseyOmuraKeyGen n d
  return (F.masseyOmuraPass2 d keyM.1 pass1, keyM.2)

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
  let c₃' := F.masseyOmuraPass3 d dA mitm.1
  return F.masseyOmuraMitMRecover d mitm.2 c₃'

variable {F} in
/-- The active man-in-the-middle challenge phase is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_masseyOmuraMitMChallenge {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {d : α → F.Desc} {pass1 : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hp₁ : ComputableInPolyTime pass1 enc encBits) :
    IsPPTOn enc (encProd encBits encNat)
      (fun a => F.masseyOmuraMitMChallenge (n a) (d a) (pass1 a)) := by
  unfold masseyOmuraMitMChallenge
  have ha : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.1) (encProd enc encMOKeyPair) enc :=
    ComputableInPolyTime.fst enc encMOKeyPair
  have hk : ComputableInPolyTime (fun p : α × (ℕ × ℕ) => p.2) (encProd enc encMOKeyPair)
      encMOKeyPair :=
    ComputableInPolyTime.snd enc encMOKeyPair
  have hc₂ : ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) => F.masseyOmuraPass2 (d p.1) p.2.1 (pass1 p.1))
      (encProd enc encMOKeyPair) encBits := by
    have hd' := hd.comp ha
    have heM := (ComputableInPolyTime.fst encNat encNat).comp hk
    have hp₁' := hp₁.comp ha
    unfold masseyOmuraPass2
    fun_prop
  have hStep : ComputableInPolyTime
      (fun p : α × (ℕ × ℕ) => (F.masseyOmuraPass2 (d p.1) p.2.1 (pass1 p.1), p.2.2))
      (encProd enc encMOKeyPair) (encProd encBits encNat) :=
    hc₂.prod ((ComputableInPolyTime.snd encNat encNat).comp hk)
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
  have hstep : ∀ keyM ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support,
      F.masseyOmuraMitMRecover d keyM.2
        (F.masseyOmuraPass3 d dA
          (F.masseyOmuraPass2 d keyM.1 (F.masseyOmuraPass1 d eA (F.encode d m)))) =
      F.encode d m := by
    intro ⟨eM, dM⟩ hM
    exact F.masseyOmuraDecrypt_run d hA (F.masseyOmuraKeyGen_modEq_one n d hM) m
  simp only [masseyOmuraMitM, masseyOmuraMitMChallenge, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  rw [← PMF.bind_const (ProbComp.eval (F.masseyOmuraKeyGen n d)) (PMF.pure (F.encode d m))]
  refine PMF.ext fun w => ?_
  simp only [PMF.bind_apply]
  refine tsum_congr fun keyM => ?_
  by_cases hM : keyM ∈ (ProbComp.eval (F.masseyOmuraKeyGen n d)).support
  · rw [hstep keyM hM]
  · rw [PMF.mem_support_iff, not_not] at hM; simp [hM]

end Cslib.Crypto.PrimeOrderGroupFamily
