/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.BDHE
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime.Init
import CslibFrontier.Tactic.PPT

/-!
# Word-level static IND-CPA security of Boneh–Gentry–Waters broadcast encryption

This module formalizes the word-level Boneh–Gentry–Waters (BGW) broadcast encryption key
encapsulation scheme over a pairing-group family `P : PairingGroupFamily` and proves its
asymptotic static `IND-sID-CPA` security (`DecisionBDHEHard.staticIndCpa`) via an explicit uniform
strict-PPT reduction to `DecisionBDHEHard`.

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.PublicKey`, `Cslib.Crypto.BGWBroadcastEnc.SecretKey`,
  `Cslib.Crypto.BGWBroadcastEnc.HeaderWord`: word-level key and ciphertext types with injective
  bit-string encodings.
* `Cslib.Crypto.BGWBroadcastEnc.bgwKeyGen`, `Cslib.Crypto.BGWBroadcastEnc.bgwExtract`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwCorruptedKeys`, `Cslib.Crypto.BGWBroadcastEnc.bgwEncap`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwDecap`: word-level BGW algorithms and strict-PPT certificates.
* `Cslib.Crypto.BGWBroadcastEnc.StaticAdversary`, `Cslib.Crypto.BGWBroadcastEnc.bgwRealGame`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwRandomGame`, `Cslib.Crypto.BGWBroadcastEnc.StaticINDCPA`:
  static selective-set IND-CPA game and security predicate.
* `Cslib.Crypto.BGWBroadcastEnc.bdheAdversary`: uniform strict-PPT Decision `ℓ`-BDHE reduction.

## Main results

* `Cslib.Crypto.BGWBroadcastEnc.bgwDecap_bgwEncap`: encapsulation/decapsulation correctness for
  uncorrupted users in `S`.
* `Cslib.Crypto.BGWBroadcastEnc.isPPT_bdheAdversary`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwGame_le`,
  `Cslib.Crypto.BGWBroadcastEnc.DecisionBDHEHard.staticIndCpa`: static IND-CPA security under
  `DecisionBDHEHard`.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Helper lemmas for uniform reparametrization and negation -/

private theorem natSubOne_zmod_smul {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] (x : G) : ((q - 1 : ℕ) : ZMod q) • x = -x := by
  have hcast : ((q - 1 : ℕ) : ZMod q) = (-1 : ZMod q) := by
    have hq' : q - 1 + 1 = q := Nat.sub_add_cancel (NeZero.pos q)
    have hsum : ((q - 1 : ℕ) : ZMod q) + 1 = 0 := by
      rw [show ((q - 1 : ℕ) : ZMod q) + 1 = ((q - 1 + 1 : ℕ) : ZMod q) by
        rw [Nat.cast_add, Nat.cast_one], hq', ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left hsum
  rw [hcast, neg_one_smul]

private theorem add_sum_neg_smul {q : ℕ} [NeZero q] {G : Type*} [AddCommGroup G]
    [Module (ZMod q) G] (a b : G) :
    ((q - 1 : ℕ) : ZMod q) • (((q - 1 : ℕ) : ZMod q) • a + b) = a - b := by
  rw [natSubOne_zmod_smul, natSubOne_zmod_smul, neg_add, neg_neg, sub_eq_add_neg]

/-! ### Word-level types and encodings -/

/-- Word-level BGW public key. -/
structure PublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group family parameters. -/
  desc : P.G₀.Desc
  /-- Number of supported users `ℓ`. -/
  numUsers : ℕ
  /-- Punctured `G₀` power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]`. -/
  pk₁ : List (List Bool)
  /-- Companion `G₁` power table `[g₁, α•g₁, …, α^ℓ•g₁]`. -/
  pk₂ : List (List Bool)
  /-- Public verification element `v = γ • g₁`. -/
  vWord : List Bool

/-- Wire encoding tuple type for `PublicKey`. -/
@[expose] def encPublicKeyRaw (P : PairingGroupFamily) :
    (P.G₀.Desc × ℕ × List (List Bool) × List (List Bool) × List Bool) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encUnary (encProd (encList encBits)
    (encProd (encList encBits) encBits)))

/-- Injective bit-string encoding for `PublicKey P`. -/
@[expose] def encPublicKey (P : PairingGroupFamily) : PublicKey P ↪ List Bool where
  toFun pk := encPublicKeyRaw P (pk.desc, pk.numUsers, pk.pk₁, pk.pk₂, pk.vWord)
  inj' a b h := by
    have hp := (encPublicKeyRaw P).injective h
    rcases a with ⟨d₁, n₁, p1₁, p2₁, v₁⟩
    rcases b with ⟨d₂, n₂, p1₂, p2₂, v₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- Word-level BGW master secret key. -/
structure SecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group family parameters. -/
  desc : P.G₀.Desc
  /-- Number of supported users `ℓ`. -/
  numUsers : ℕ
  /-- Master exponent representative `α : ℕ` modulo `P.G₀.order desc`. -/
  αNat : ℕ
  /-- Master exponent representative `γ : ℕ` modulo `P.G₀.order desc`. -/
  γNat : ℕ

/-- Wire encoding tuple type for `SecretKey`. -/
@[expose] def encSecretKeyRaw (P : PairingGroupFamily) :
    (P.G₀.Desc × ℕ × ℕ × ℕ) ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encUnary (encProd encNat encNat))

/-- Injective bit-string encoding for `SecretKey P`. -/
@[expose] def encSecretKey (P : PairingGroupFamily) : SecretKey P ↪ List Bool where
  toFun sk := encSecretKeyRaw P (sk.desc, sk.numUsers, sk.αNat, sk.γNat)
  inj' a b h := by
    have hp := (encSecretKeyRaw P).injective h
    rcases a with ⟨d₁, n₁, a₁, g₁⟩
    rcases b with ⟨d₂, n₂, a₂, g₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Word-level BGW broadcast ciphertext header `(c₀, c₁)` in `G₁ × G₁`. -/
structure HeaderWord where
  /-- First header component `c₀ = t • g₁`. -/
  c₀Word : List Bool
  /-- Second header component `c₁ = t • (v + ∑ j ∈ S, pk₂[ℓ - j])`. -/
  c₁Word : List Bool
  deriving DecidableEq

/-- Injective bit-string encoding for `HeaderWord`. -/
@[expose] def encHeaderWord : HeaderWord ↪ List Bool where
  toFun hdr := encProd encBits encBits (hdr.c₀Word, hdr.c₁Word)
  inj' a b h := by
    have hp := (encProd encBits encBits).injective h
    rcases a with ⟨x₁, y₁⟩
    rcases b with ⟨x₂, y₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    rfl

section PolyTimeEncodings

variable {P : PairingGroupFamily} {α : Type} {enc : α ↪ List Bool}

@[fun_prop] theorem computableInPolyTime_publicKey_mk {d : α → P.G₀.Desc} {m : α → ℕ}
    {pk₁ pk₂ : α → List (List Bool)} {v : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hm : ComputableInPolyTime m enc encUnary)
    (hp1 : ComputableInPolyTime pk₁ enc (encList encBits))
    (hp2 : ComputableInPolyTime pk₂ enc (encList encBits))
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x => PublicKey.mk (d x) (m x) (pk₁ x) (pk₂ x) (v x))
      enc (encPublicKey P) :=
  (hd.prod (hm.prod (hp1.prod (hp2.prod hv)))).of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_publicKey_desc {f : α → PublicKey P}
    (hf : ComputableInPolyTime f enc (encPublicKey P)) :
    ComputableInPolyTime (fun x => (f x).desc) enc P.G₀.encDesc :=
  (ComputableInPolyTime.fst P.G₀.encDesc _).comp (hf.of_enc_eq fun _ => rfl)

@[fun_prop] theorem computableInPolyTime_publicKey_numUsers {f : α → PublicKey P}
    (hf : ComputableInPolyTime f enc (encPublicKey P)) :
    ComputableInPolyTime (fun x => (f x).numUsers) enc encUnary :=
  ((ComputableInPolyTime.fst encUnary _).comp
    ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hf.of_enc_eq fun _ => rfl)))

@[fun_prop] theorem computableInPolyTime_publicKey_pk₁ {f : α → PublicKey P}
    (hf : ComputableInPolyTime f enc (encPublicKey P)) :
    ComputableInPolyTime (fun x => (f x).pk₁) enc (encList encBits) :=
  ((ComputableInPolyTime.fst (encList encBits) _).comp
    ((ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hf.of_enc_eq fun _ => rfl))))

@[fun_prop] theorem computableInPolyTime_publicKey_pk₂ {f : α → PublicKey P}
    (hf : ComputableInPolyTime f enc (encPublicKey P)) :
    ComputableInPolyTime (fun x => (f x).pk₂) enc (encList encBits) :=
  ((ComputableInPolyTime.fst (encList encBits) encBits).comp
    ((ComputableInPolyTime.snd (encList encBits) _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hf.of_enc_eq fun _ => rfl)))))

@[fun_prop] theorem computableInPolyTime_publicKey_vWord {f : α → PublicKey P}
    (hf : ComputableInPolyTime f enc (encPublicKey P)) :
    ComputableInPolyTime (fun x => (f x).vWord) enc encBits :=
  ((ComputableInPolyTime.snd (encList encBits) encBits).comp
    ((ComputableInPolyTime.snd (encList encBits) _).comp
      ((ComputableInPolyTime.snd encUnary _).comp
        ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hf.of_enc_eq fun _ => rfl)))))

@[fun_prop] theorem computableInPolyTime_secretKey_mk {d : α → P.G₀.Desc} {m a g : α → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hm : ComputableInPolyTime m enc encUnary)
    (ha : ComputableInPolyTime a enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => SecretKey.mk (d x) (m x) (a x) (g x))
      enc (encSecretKey P) :=
  (hd.prod (hm.prod (ha.prod hg))).of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_secretKey_desc {f : α → SecretKey P}
    (hf : ComputableInPolyTime f enc (encSecretKey P)) :
    ComputableInPolyTime (fun x => (f x).desc) enc P.G₀.encDesc :=
  (ComputableInPolyTime.fst P.G₀.encDesc _).comp (hf.of_enc_eq fun _ => rfl)

@[fun_prop] theorem computableInPolyTime_secretKey_numUsers {f : α → SecretKey P}
    (hf : ComputableInPolyTime f enc (encSecretKey P)) :
    ComputableInPolyTime (fun x => (f x).numUsers) enc encUnary :=
  ((ComputableInPolyTime.fst encUnary _).comp
    ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hf.of_enc_eq fun _ => rfl)))

@[fun_prop] theorem computableInPolyTime_secretKey_αNat {f : α → SecretKey P}
    (hf : ComputableInPolyTime f enc (encSecretKey P)) :
    ComputableInPolyTime (fun x => (f x).αNat) enc encNat :=
  ((ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hf.of_enc_eq fun _ => rfl))))

@[fun_prop] theorem computableInPolyTime_secretKey_γNat {f : α → SecretKey P}
    (hf : ComputableInPolyTime f enc (encSecretKey P)) :
    ComputableInPolyTime (fun x => (f x).γNat) enc encNat :=
  ((ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd encUnary _).comp
      ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hf.of_enc_eq fun _ => rfl))))

@[fun_prop] theorem computableInPolyTime_headerWord_mk {c₀ c₁ : α → List Bool}
    (h0 : ComputableInPolyTime c₀ enc encBits)
    (h1 : ComputableInPolyTime c₁ enc encBits) :
    ComputableInPolyTime (fun x => HeaderWord.mk (c₀ x) (c₁ x)) enc encHeaderWord :=
  (h0.prod h1).of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_headerWord_c₀Word {f : α → HeaderWord}
    (hf : ComputableInPolyTime f enc encHeaderWord) :
    ComputableInPolyTime (fun x => (f x).c₀Word) enc encBits :=
  (ComputableInPolyTime.fst encBits encBits).comp (hf.of_enc_eq fun _ => rfl)

@[fun_prop] theorem computableInPolyTime_headerWord_c₁Word {f : α → HeaderWord}
    (hf : ComputableInPolyTime f enc encHeaderWord) :
    ComputableInPolyTime (fun x => (f x).c₁Word) enc encBits :=
  (ComputableInPolyTime.snd encBits encBits).comp (hf.of_enc_eq fun _ => rfl)

end PolyTimeEncodings

/-! ### Word-level BGW algorithms and strict-PPT certificates -/

/-- Punctured `G₀` power table `[g₀, α•g₀, …, α^ℓ•g₀, [], α^(ℓ+2)•g₀, …, α^(2ℓ)•g₀]` built via
`bgwPowerTable` by blanking entry `ℓ + 1`. -/
@[expose] def bgwPk₁Table (P : PairingGroupFamily) (d : P.G₀.Desc) (α ℓ : ℕ) :
    List (List Bool) :=
  ((bgwPowerTable P.G₀ d α (ℓ + ℓ)).zipIdx).map fun p => if p.2 = ℓ + 1 then [] else p.1

theorem bgwPk₁Table_eq_bdheG₁Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (α ℓ : ℕ) :
    bgwPk₁Table P d α ℓ = bdheG₁Powers P d ℓ (α : ZMod (P.G₀.order d)) := by
  apply List.ext_getElem
  · simp [bgwPk₁Table, bdheG₁Powers, two_mul]
  · intro k hk₁ hk₂
    have hk : k ≤ 2 * ℓ := by
      simp only [bdheG₁Powers, List.length_map, List.length_range] at hk₂
      omega
    have hkSum : k ≤ ℓ + ℓ := by omega
    simp only [bgwPk₁Table, bdheG₁Powers, List.getElem_map, List.getElem_zipIdx,
      List.getElem_range, Nat.zero_add]
    split_ifs with heq
    · rfl
    · have hget := getD_bgwPowerTable P.G₀ d α (ℓ + ℓ) hkSum
      have hlen : k < (bgwPowerTable P.G₀ d α (ℓ + ℓ)).length := by
        rw [length_bgwPowerTable]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
        Option.getD_some] at hget
      exact hget

/-- Polynomial-time certificate for `bgwPk₁Table`. -/
@[fun_prop] theorem computableInPolyTime_bgwPk₁Table (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ × ℕ => bgwPk₁Table P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encNat encUnary)) (encList encBits) := by
  let encIn := encProd P.G₀.encDesc (encProd encNat encUnary)
  have hid := ComputableInPolyTime.id' (encIn := encIn)
  have htab : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ => bgwPowerTable P.G₀ p.1 p.2.1 (p.2.2 + p.2.2))
      encIn (encList encBits) :=
    (computableInPolyTime_bgwPowerTable P.G₀).comp
      ((hid.fst'.prod hid.snd'.fst').prod
        (ComputableInPolyTime.unary_add' hid.snd'.snd' hid.snd'.snd'))
  have hstep : ComputableInPolyTime
      (fun x : (P.G₀.Desc × ℕ × ℕ) × (List Bool × ℕ) =>
        if x.2.2 = x.1.2.2 + 1 then [] else x.2.1)
      (encProd encIn (encProd encBits encUnary)) encBits := by
    let encQ := encProd encIn (encProd encBits encUnary)
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hcond := ComputableInPolyTime.decide_eq' hq.snd'.snd'
      (ComputableInPolyTime.unary_add' hq.fst'.snd'.snd' (ComputableInPolyTime.const 1))
    exact (hcond.ite' (ComputableInPolyTime.const ([] : List Bool)) hq.snd'.fst').of_enc_eq
      fun _ => by simp [decide_eq_true_eq]
  exact ComputableInPolyTime.mapWith hstep .id' ((ComputableInPolyTime.zipIdx encBits).comp htab)

/-- Word-level BGW key generation for security parameter `n`, group parameters `d`, and user
count `ℓ`. -/
@[expose] noncomputable def bgwKeyGen (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (ℓ : ℕ) : ProbComp (PublicKey P × SecretKey P) := do
  let α ← P.G₀.sampleExp n d
  let γ ← P.G₀.sampleExp n d
  let v := P.G₁.smul (d, γ, P.G₁.encode d (P.G₁.generator d))
  let pk : PublicKey P := ⟨d, ℓ, bgwPk₁Table P d α ℓ, bgwPowerTable P.G₁.toFamily d α ℓ, v⟩
  return (pk, ⟨d, ℓ, α, γ⟩)

/-- Uniform strict-PPT certificate for `bgwKeyGen`. -/
theorem isPPTOn_bgwKeyGen (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encUnary))
      (encProd (encPublicKey P) (encSecretKey P))
      (fun p => bgwKeyGen P p.1 p.2.1 p.2.2) := by
  unfold bgwKeyGen
  have hα : IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encUnary)) encNat
      (fun p : ℕ × P.G₀.Desc × ℕ => P.G₀.sampleExp p.1 p.2.1) :=
    P.G₀.isPPTOn_sampleExp (ComputableInPolyTime.fst _ _)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  refine hα.bind_with ?_
  have hp := ComputableInPolyTime.id'
    (encIn := encProd (encProd encUnary (encProd P.G₀.encDesc encUnary)) encNat)
  have hγ : IsPPTOn (encProd (encProd encUnary (encProd P.G₀.encDesc encUnary)) encNat) encNat
      (fun p : (ℕ × P.G₀.Desc × ℕ) × ℕ => P.G₀.sampleExp p.1.1 p.1.2.1) :=
    P.G₀.isPPTOn_sampleExp hp.fst'.fst' hp.fst'.snd'.fst'
  refine hγ.bind_with ?_
  refine ComputableInPolyTime.isPPTOn ?_
  let encS := encProd (encProd (encProd encUnary (encProd P.G₀.encDesc encUnary)) encNat) encNat
  have hs := ComputableInPolyTime.id' (encIn := encS)
  have hd := hs.fst'.fst'.snd'.fst'
  have hℓ := hs.fst'.fst'.snd'.snd'
  have hα' := hs.fst'.snd'
  have hγ' := hs.snd'
  have hv := P.G₁.toFamily.computableInPolyTime_smul_comp hd hγ'
    (P.G₁.computableInPolyTime_encode_generator hd)
  have hpk1 := (computableInPolyTime_bgwPk₁Table P).comp (hd.prod (hα'.prod hℓ))
  have hpk2 := (computableInPolyTime_bgwPowerTable P.G₁.toFamily).comp ((hd.prod hα').prod hℓ)
  exact (computableInPolyTime_publicKey_mk hd hℓ hpk1 hpk2 hv).prod
    (computableInPolyTime_secretKey_mk hd hℓ hα' hγ')

/-- Word-level secret-key extraction for user `i` (`0`-indexed). -/
@[expose] def bgwExtract (P : PairingGroupFamily) (sk : SecretKey P) (i : ℕ) : List Bool :=
  P.G₀.smul (sk.desc, sk.γNat * expPowMod (P.G₀.order sk.desc) sk.αNat (i + 1),
    P.G₀.encode sk.desc (P.G₀.generator sk.desc))

/-- Polynomial-time certificate for `bgwExtract`. -/
@[fun_prop] theorem computableInPolyTime_bgwExtract (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : SecretKey P × ℕ => bgwExtract P p.1 p.2)
      (encProd (encSecretKey P) encUnary) encBits := by
  let encIn := encProd (encSecretKey P) encUnary
  have hp := ComputableInPolyTime.id' (encIn := encIn)
  have hsk := hp.fst'
  have hd := computableInPolyTime_secretKey_desc hsk
  have hord := P.G₀.computableInPolyTime_order_comp hd
  have hα := computableInPolyTime_secretKey_αNat hsk
  have hγ := computableInPolyTime_secretKey_γNat hsk
  have hi1 := ComputableInPolyTime.unary_add' hp.snd' (ComputableInPolyTime.const 1)
  have hexp := computableInPolyTime_expPowMod.comp ((hord.prod hα).prod hi1)
  have hmul := ComputableInPolyTime.binary_mul.comp (hγ.prod hexp)
  exact P.G₀.computableInPolyTime_smul_comp hd hmul
    (P.G₀.computableInPolyTime_encode_generator hd)

/-- List of secret keys for all uncorrupted/corrupted users outside `S` (`[]` for `i ∈ S`, and
`bgwExtract P sk i` for `i ∉ S`). -/
@[expose] def bgwCorruptedKeys (P : PairingGroupFamily) (sk : SecretKey P)
    (S : List Bool) : List (List Bool) :=
  (List.range sk.numUsers).map fun i =>
    if S.getD i false then [] else bgwExtract P sk i

/-- Polynomial-time certificate for `bgwCorruptedKeys`. -/
@[fun_prop] theorem computableInPolyTime_bgwCorruptedKeys (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : SecretKey P × List Bool => bgwCorruptedKeys P p.1 p.2)
      (encProd (encSecretKey P) encBits) (encList encBits) := by
  have hnum := computableInPolyTime_secretKey_numUsers
    (ComputableInPolyTime.fst (encSecretKey P) encBits)
  have hq := ComputableInPolyTime.id' (encIn := encProd (encProd (encSecretKey P) encBits) encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (SecretKey P × List Bool) × ℕ =>
        if q.1.2.getD q.2 false then [] else bgwExtract P q.1.1 q.2)
      (encProd (encProd (encSecretKey P) encBits) encUnary) encBits :=
    (ComputableInPolyTime.bitsGetDWithInput hq.fst'.snd' hq.snd' false).ite'
      (ComputableInPolyTime.const ([] : List Bool))
      ((computableInPolyTime_bgwExtract P).comp (hq.fst'.fst'.prod hq.snd'))
  have hmap := ComputableInPolyTime.mapWith hstep .id'
    ((ComputableInPolyTime.range.comp hnum).of_enc_eq fun _ => rfl)
  exact hmap.of_enc_eq fun _ => rfl

/-- Deterministic header encapsulation for exponent `tNat : ℕ`. -/
@[expose] noncomputable def bgwEncapHeader (P : PairingGroupFamily) (pk : PublicKey P)
    (S : List Bool) (tNat : ℕ) : HeaderWord :=
  let c₀ := P.G₁.smul (pk.desc, tNat, pk.pk₂.getD 0 [])
  let acc := bgwMaskSum P.G₁.toFamily (gEncodeBound P.G₁.toFamily pk.desc) pk.desc pk.pk₂ S
    pk.numUsers 0 pk.numUsers pk.vWord
  let c₁ := P.G₁.smul (pk.desc, tNat, acc)
  ⟨c₀, c₁⟩

/-- Deterministic session-key derivation for exponent `tNat : ℕ`. -/
@[expose] def bgwEncapKey (P : PairingGroupFamily) (pk : PublicKey P) (tNat : ℕ) : List Bool :=
  let base := P.pairEncoded (pk.desc, pk.pk₁.getD 1 [], pk.pk₂.getD pk.numUsers [])
  P.GT.smul (pk.desc, tNat, base)

/-- Polynomial-time certificate for `bgwEncapHeader`. -/
@[fun_prop] theorem computableInPolyTime_bgwEncapHeader (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : PublicKey P × List Bool × ℕ => bgwEncapHeader P p.1 p.2.1 p.2.2)
      (encProd (encPublicKey P) (encProd encBits encNat)) encHeaderWord := by
  let encIn := encProd (encPublicKey P) (encProd encBits encNat)
  have hp := ComputableInPolyTime.id' (encIn := encIn)
  have hpk := hp.fst'
  have hS := hp.snd'.fst'
  have ht := hp.snd'.snd'
  have hd := computableInPolyTime_publicKey_desc hpk
  have hℓ := computableInPolyTime_publicKey_numUsers hpk
  have hpk2 := computableInPolyTime_publicKey_pk₂ hpk
  have hv := computableInPolyTime_publicKey_vWord hpk
  have hc0w := ComputableInPolyTime.listGetDWithInput hpk2 (ComputableInPolyTime.const 0) []
  have hc0 := P.G₁.toFamily.computableInPolyTime_smul_comp hd ht hc0w
  have hcap := (computableInPolyTime_gEncodeBound P.G₁.toFamily).comp hd
  have hacc := (computableInPolyTime_bgwMaskSum P.G₁.toFamily).comp
    (hd.prod (hcap.prod (hpk2.prod (hS.prod (hℓ.prod
      ((ComputableInPolyTime.const 0).prod (hℓ.prod hv)))))))
  have hc1 := P.G₁.toFamily.computableInPolyTime_smul_comp hd ht hacc
  exact computableInPolyTime_headerWord_mk hc0 hc1

/-- Polynomial-time certificate for `bgwEncapKey`. -/
@[fun_prop] theorem computableInPolyTime_bgwEncapKey (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : PublicKey P × ℕ => bgwEncapKey P p.1 p.2)
      (encProd (encPublicKey P) encNat) encBits := by
  let encIn := encProd (encPublicKey P) encNat
  have hp := ComputableInPolyTime.id' (encIn := encIn)
  have hpk := hp.fst'
  have hd := computableInPolyTime_publicKey_desc hpk
  have hℓ := computableInPolyTime_publicKey_numUsers hpk
  have h1 := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_publicKey_pk₁ hpk)
    (ComputableInPolyTime.const 1) []
  have h2 := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_publicKey_pk₂ hpk) hℓ []
  have hbase := P.computableInPolyTime_pairEncoded.comp (hd.prod (h1.prod h2))
  exact P.GT.toFamily.computableInPolyTime_smul_comp hd hp.snd' hbase

/-- Word-level BGW broadcast encapsulation `(hdr, key)` for security parameter `n`, public key `pk`,
and receiver set `S`. -/
@[expose] noncomputable def bgwEncap (P : PairingGroupFamily) (n : ℕ) (pk : PublicKey P)
    (S : List Bool) : ProbComp (HeaderWord × List Bool) := do
  let t ← P.G₀.sampleExp n pk.desc
  return (bgwEncapHeader P pk S t, bgwEncapKey P pk t)

/-- Uniform strict-PPT certificate for `bgwEncap`. -/
theorem isPPTOn_bgwEncap (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd (encPublicKey P) encBits))
      (encProd encHeaderWord encBits)
      (fun p => bgwEncap P p.1 p.2.1 p.2.2) := by
  unfold bgwEncap
  let encIn := encProd encUnary (encProd (encPublicKey P) encBits)
  have hp := ComputableInPolyTime.id' (encIn := encIn)
  have ht : IsPPTOn encIn encNat
      (fun p : ℕ × PublicKey P × List Bool => P.G₀.sampleExp p.1 p.2.1.desc) :=
    P.G₀.isPPTOn_sampleExp hp.fst' (computableInPolyTime_publicKey_desc hp.snd'.fst')
  refine ht.bind_with ?_
  refine ComputableInPolyTime.isPPTOn ?_
  have hq := ComputableInPolyTime.id' (encIn := encProd encIn encNat)
  have hhdr := (computableInPolyTime_bgwEncapHeader P).comp
    (hq.fst'.snd'.fst'.prod (hq.fst'.snd'.snd'.prod hq.snd'))
  have hkey := (computableInPolyTime_bgwEncapKey P).comp (hq.fst'.snd'.fst'.prod hq.snd')
  exact hhdr.prod hkey

/-- Word-level BGW decapsulation for user `i` (`0`-indexed) with secret key word `d_iWord`. -/
@[expose] noncomputable def bgwDecap (P : PairingGroupFamily) (pk : PublicKey P) (S : List Bool)
    (i : ℕ) (d_iWord : List Bool) (hdr : HeaderWord) : List Bool :=
  let lhs := P.pairEncoded (pk.desc, pk.pk₁.getD (i + 1) [], hdr.c₁Word)
  let mask := bgwMaskSum P.G₀ (gEncodeBound P.G₀ pk.desc) pk.desc pk.pk₁ S pk.numUsers
    (1 + i) i d_iWord
  let rhs := P.pairEncoded (pk.desc, mask, hdr.c₀Word)
  P.GT.add (pk.desc, lhs, P.GT.smul (pk.desc, P.G₀.order pk.desc - 1, rhs))

/-- Polynomial-time certificate for `bgwDecap`. -/
@[fun_prop] theorem computableInPolyTime_bgwDecap (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : PublicKey P × List Bool × ℕ × List Bool × HeaderWord =>
        bgwDecap P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd (encPublicKey P)
        (encProd encBits (encProd encUnary (encProd encBits encHeaderWord)))) encBits := by
  let encIn := encProd (encPublicKey P)
    (encProd encBits (encProd encUnary (encProd encBits encHeaderWord)))
  have hp := ComputableInPolyTime.id' (encIn := encIn)
  have hpk := hp.fst'
  have hS := hp.snd'.fst'
  have hi := hp.snd'.snd'.fst'
  have hdi := hp.snd'.snd'.snd'.fst'
  have hhdr := hp.snd'.snd'.snd'.snd'
  have hd := computableInPolyTime_publicKey_desc hpk
  have hℓ := computableInPolyTime_publicKey_numUsers hpk
  have hpk1 := computableInPolyTime_publicKey_pk₁ hpk
  have hlhsArg := ComputableInPolyTime.listGetDWithInput hpk1
    (ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)) []
  have hlhs := P.computableInPolyTime_pairEncoded.comp
    (hd.prod (hlhsArg.prod (computableInPolyTime_headerWord_c₁Word hhdr)))
  have hcap := (computableInPolyTime_gEncodeBound P.G₀).comp hd
  have hmask := (computableInPolyTime_bgwMaskSum P.G₀).comp
    (hd.prod (hcap.prod (hpk1.prod (hS.prod (hℓ.prod
      ((ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hi).prod
        (hi.prod hdi)))))))
  have hrhs := P.computableInPolyTime_pairEncoded.comp
    (hd.prod (hmask.prod (computableInPolyTime_headerWord_c₀Word hhdr)))
  have hqSub := ComputableInPolyTime.binary_sub.comp
    ((P.G₀.computableInPolyTime_order_comp hd).prod (ComputableInPolyTime.const 1))
  have hneg := P.GT.toFamily.computableInPolyTime_smul_comp hd hqSub hrhs
  exact P.GT.toFamily.computableInPolyTime_add_comp hd hlhs hneg

/-! ### Correctness of word-level BGW encapsulation and decapsulation -/

/-- Target user subset `{j : Fin ℓ | S.getD j.val false = true}`. -/
@[expose] def targetSet (S : List Bool) (ℓ : ℕ) : Finset (Fin ℓ) :=
  Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true

private theorem bgwEncapHeader_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α γ t : ZMod (P.G₀.order d)) (S : List Bool) (tNat : ℕ)
    (ht : (tNat : ZMod (P.G₀.order d)) = t)
    (pk : PublicKey P) (hpkd : pk.desc = d) (hpkℓ : pk.numUsers = ℓ)
    (hpk2 : pk.pk₂ = bdheG₂Powers P d ℓ α)
    (hv : pk.vWord = P.G₁.encode d (γ • P.G₁.generator d)) :
    bgwEncapHeader P pk S tNat =
      ⟨P.G₁.encode d (encHeader (P.G₁.generator d) α γ (targetSet S ℓ) t).c₀,
       P.G₁.encode d (encHeader (P.G₁.generator d) α γ (targetSet S ℓ) t).c₁⟩ := by
  subst hpkd
  have hmask : bgwMaskSum P.G₁.toFamily (gEncodeBound P.G₁.toFamily pk.desc) pk.desc pk.pk₂ S
      pk.numUsers 0 pk.numUsers pk.vWord =
      P.G₁.encode pk.desc (γ • P.G₁.generator pk.desc +
        ∑ j ∈ targetSet S ℓ, pkPow (P.G₁.generator pk.desc) α (ℓ - j.val)) := by
    rw [hpkℓ, hpk2, hv]
    have hsum := bgwMaskSum_eq P.G₁.toFamily (gEncodeBound P.G₁.toFamily pk.desc) pk.desc
      (length_encode_le_gEncodeBound P.G₁.toFamily pk.desc) (bdheG₂Powers P pk.desc ℓ α) S ℓ 0 ℓ
      (γ • P.G₁.generator pk.desc) (fun j => pkPow (P.G₁.generator pk.desc) α (ℓ - j))
      (fun j hj _ _ => by
        simpa [Nat.add_zero] using getD_bdheG₂Powers P pk.desc ℓ α (Nat.sub_le ℓ j))
    rw [hsum]
    have hfin : (Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true ∧ j.val ≠ ℓ) =
        targetSet S ℓ := by
      ext j
      simp [targetSet, j.isLt.ne]
    rw [hfin]
  simp only [bgwEncapHeader, encHeader, HeaderWord.mk.injEq]
  refine ⟨?_, ?_⟩
  · rw [hpk2, getD_bdheG₂Powers P pk.desc ℓ α (Nat.zero_le _), P.G₁.smul_encode, ht]
    simp [pkPow]
  · rw [hmask, P.G₁.smul_encode, ht]

private theorem bgwEncapKey_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (α t : ZMod (P.G₀.order d)) (tNat : ℕ) (ht : (tNat : ZMod (P.G₀.order d)) = t)
    (pk : PublicKey P) (hpkd : pk.desc = d) (hpkℓ : pk.numUsers = ℓ)
    (hpk1 : pk.pk₁ = bdheG₁Powers P d ℓ α) (hpk2 : pk.pk₂ = bdheG₂Powers P d ℓ α) :
    bgwEncapKey P pk tNat = P.GT.encode d
      (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) ℓ α t) := by
  subst hpkd
  have h1le : 1 ≤ 2 * ℓ := by omega
  have h1ne : 1 ≠ ℓ + 1 := by omega
  simp only [bgwEncapKey, hpkℓ, hpk1, hpk2,
    getD_bdheG₁Powers P pk.desc ℓ α h1le h1ne,
    getD_bdheG₂Powers P pk.desc ℓ α (le_refl ℓ), P.pairEncoded_encode, P.GT.smul_encode, ht]
  congr 1
  simp only [pkPow, sessionKey, P.pair_smul_generator_smul_generator, smul_smul, pow_one,
    P.pair_generator]
  have hexp : t * (α * α ^ ℓ) = t * α ^ (ℓ + 1) := by ring
  rw [hexp]

private theorem bgwDecap_eq_decKeyWith (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α : ZMod (P.G₀.order d)) (S : List Bool) {i : ℕ} (hi : i < ℓ)
    (pk : PublicKey P) (hpkd : pk.desc = d) (hpkℓ : pk.numUsers = ℓ)
    (hpk1 : pk.pk₁ = bdheG₁Powers P d ℓ α)
    (d_i : P.G₀.Carrier d) (d_iWord : List Bool) (hdw : d_iWord = P.G₀.encode d d_i)
    (hdrElem : Header (P.G₁.Carrier d)) (hdr : HeaderWord)
    (hc0 : hdr.c₀Word = P.G₁.encode d hdrElem.c₀)
    (hc1 : hdr.c₁Word = P.G₁.encode d hdrElem.c₁) :
    bgwDecap P pk S i d_iWord hdr = P.GT.encode d
      (decKeyWith (P.pair d) (fun k _ => pkPow (P.G₀.generator d) α k)
        d_i (targetSet S ℓ) ⟨i, hi⟩ hdrElem) := by
  subst hpkd
  have hi1le : i + 1 ≤ 2 * ℓ := by omega
  have hi1ne : i + 1 ≠ ℓ + 1 := by omega
  have hmask : bgwMaskSum P.G₀ (gEncodeBound P.G₀ pk.desc) pk.desc pk.pk₁ S pk.numUsers (1 + i) i
      d_iWord = P.G₀.encode pk.desc (d_i +
        ∑ j ∈ (targetSet S ℓ).erase ⟨i, hi⟩,
          pkPow (P.G₀.generator pk.desc) α (ℓ + 1 + i - j.val)) := by
    rw [hpkℓ, hpk1, hdw]
    have hsum := bgwMaskSum_eq P.G₀ (gEncodeBound P.G₀ pk.desc) pk.desc
      (length_encode_le_gEncodeBound P.G₀ pk.desc) (bdheG₁Powers P pk.desc ℓ α) S ℓ (1 + i) i
      d_i (fun j => pkPow (P.G₀.generator pk.desc) α (ℓ + 1 + i - j)) (fun j hj _ hne => by
        have hle : ℓ + (1 + i) - j ≤ 2 * ℓ := by omega
        have hne' : ℓ + (1 + i) - j ≠ ℓ + 1 := by omega
        have hget := getD_bdheG₁Powers P pk.desc ℓ α hle hne'
        have hexp : ℓ + (1 + i) - j = ℓ + 1 + i - j := by omega
        simpa [hexp] using hget)
    rw [hsum]
    have hfin : (Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true ∧ j.val ≠ i) =
        (targetSet S ℓ).erase ⟨i, hi⟩ := by
      ext j
      simp only [targetSet, Finset.mem_erase, ne_eq, Fin.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    rw [hfin]
  unfold bgwDecap
  rw [hmask]
  simp only [hpk1, getD_bdheG₁Powers P pk.desc ℓ α hi1le hi1ne, hc1,
    P.pairEncoded_encode, hc0, P.GT.add_encode, P.GT.smul_encode]
  rw [natSubOne_zmod_smul, ← sub_eq_add_neg]
  congr 1
  dsimp only [decKeyWith]
  have hsumEq :
      (∑ j ∈ (targetSet S ℓ).erase ⟨i, hi⟩,
        pkPow (P.G₀.generator pk.desc) α (ℓ + 1 + i - j.val)) =
      ∑ j ∈ (targetSet S ℓ).erase ⟨i, hi⟩,
        if hj : j = ⟨i, hi⟩ then 0 else pkPow (P.G₀.generator pk.desc) α (ℓ + 1 + i - j.val) :=
    Finset.sum_congr rfl fun j hj =>
      (dite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hj)).symm
  rw [hsumEq]

private theorem bgwPowerTable_eq_bdheG₂Powers (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (αNat : ℕ) :
    bgwPowerTable P.G₁.toFamily d αNat ℓ = bdheG₂Powers P d ℓ (αNat : ZMod (P.G₀.order d)) := by
  apply List.ext_getElem (by simp)
  intro k hk₁ hk₂
  have hk : k ≤ ℓ := by simpa using hk₁
  have h1 := getD_bgwPowerTable P.G₁.toFamily d αNat ℓ hk
  have h2 := getD_bdheG₂Powers P d ℓ (αNat : ZMod (P.G₀.order d)) hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁,
    List.getElem?_eq_getElem hk₂, Option.getD_some] at h1 h2
  exact h1.trans h2.symm

/-- Correctness of word-level BGW encapsulation and decapsulation: whenever `(pk, sk)` comes from
`bgwKeyGen P n d ℓ` with `1 ≤ ℓ`, `i < ℓ` belongs to `S` (`S.getD i false = true`), and
`(hdr, key)` comes from `bgwEncap P n pk S`, `bgwDecap P pk S i (bgwExtract P sk i) hdr = key`. -/
theorem bgwDecap_bgwEncap (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (S : List Bool) {i : ℕ} (hi : i < ℓ) (hS : S.getD i false = true)
    {pk : PublicKey P} {sk : SecretKey P}
    (hk : (pk, sk) ∈ (ProbComp.eval (bgwKeyGen P n d ℓ)).support)
    {hdr : HeaderWord} {key : List Bool}
    (he : (hdr, key) ∈ (ProbComp.eval (bgwEncap P n pk S)).support) :
    bgwDecap P pk S i (bgwExtract P sk i) hdr = key := by
  simp only [bgwKeyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at hk
  rcases hk with ⟨αNat, _, γNat, _, rfl, rfl⟩
  simp only [bgwEncap, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, Prod.mk.injEq] at he
  rcases he with ⟨tNat, _, rfl, rfl⟩
  let q := P.G₀.order d
  let α : ZMod q := (αNat : ZMod q)
  let γ : ZMod q := (γNat : ZMod q)
  let t : ZMod q := (tNat : ZMod q)
  have hpk1 : bgwPk₁Table P d αNat ℓ = bdheG₁Powers P d ℓ α :=
    bgwPk₁Table_eq_bdheG₁Powers P d αNat ℓ
  have hpk2 : bgwPowerTable P.G₁.toFamily d αNat ℓ = bdheG₂Powers P d ℓ α :=
    bgwPowerTable_eq_bdheG₂Powers P d ℓ αNat
  have hv : P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d)) =
      P.G₁.encode d (γ • P.G₁.generator d) := P.G₁.smul_encode d γNat _
  let pk₀ : PublicKey P :=
    ⟨d, ℓ, bgwPk₁Table P d αNat ℓ, bgwPowerTable P.G₁.toFamily d αNat ℓ,
      P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩
  have henc := bgwEncapHeader_eq P d ℓ α γ t S tNat rfl pk₀ rfl rfl hpk2 hv
  have hkey := bgwEncapKey_eq P d ℓ hℓ α t tNat rfl pk₀ rfl rfl hpk1 hpk2
  have hdi : bgwExtract P ⟨d, ℓ, αNat, γNat⟩ i =
      P.G₀.encode d (userKey (P.G₀.generator d) α γ ⟨i, hi⟩) := by
    simp only [bgwExtract, P.G₀.smul_encode, userKey, Nat.cast_mul,
      expPowMod_zmod (P.G₀.prime_order d).pos]
    rfl
  have hdec := bgwDecap_eq_decKeyWith P d ℓ α S hi pk₀ rfl rfl hpk1
    (userKey (P.G₀.generator d) α γ ⟨i, hi⟩) (bgwExtract P ⟨d, ℓ, αNat, γNat⟩ i) hdi
    (encHeader (P.G₁.generator d) α γ (targetSet S ℓ) t) (bgwEncapHeader P pk₀ S tNat)
    (congrArg HeaderWord.c₀Word henc) (congrArg HeaderWord.c₁Word henc)
  rw [hdec, hkey, decKeyWith_eq_decKey_of_agree (P.pair d) (P.G₀.generator d) α
    (fun k _ => pkPow (P.G₀.generator d) α k) (fun _ _ _ _ => rfl),
    decKey_encHeader (P.pair d) (P.G₀.generator d) (P.G₁.generator d) α γ
      (S := targetSet S ℓ) (i := ⟨i, hi⟩) (by simpa [targetSet] using hS) t]

/-! ### Static IND-CPA game, uniform reduction, and security theorem -/

/-- Input bundle passed to the second stage (`distinguish`) of a `StaticAdversary`. -/
structure DistinguishInput (P : PairingGroupFamily) (State : Type) where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Generated BGW public key. -/
  pk : PublicKey P
  /-- Corrupted user secret keys (`[]` for `i ∈ S`, `bgwExtract sk i` for `i ∉ S`). -/
  corruptedKeys : List (List Bool)
  /-- Challenge ciphertext header. -/
  hdr : HeaderWord
  /-- Candidate session key (`bgwEncapKey` in real game, uniform target element in random). -/
  candKey : List Bool
  /-- Adversary state carried from `choose`. -/
  state : State

/-- Wire encoding tuple type for `DistinguishInput`. -/
@[expose] def encDistinguishInputRaw (P : PairingGroupFamily) {State : Type}
    (encState : State ↪ List Bool) :
    (ℕ × PublicKey P × List (List Bool) × HeaderWord × List Bool × State) ↪ List Bool :=
  encProd encUnary (encProd (encPublicKey P) (encProd (encList encBits)
    (encProd encHeaderWord (encProd encBits encState))))

/-- Injective bit-string encoding for `DistinguishInput P State`. -/
@[expose] def encDistinguishInput (P : PairingGroupFamily) {State : Type}
    (encState : State ↪ List Bool) : DistinguishInput P State ↪ List Bool where
  toFun x := encDistinguishInputRaw P encState
    (x.secParam, x.pk, x.corruptedKeys, x.hdr, x.candKey, x.state)
  inj' a b h := by
    have hp := (encDistinguishInputRaw P encState).injective h
    rcases a with ⟨n₁, p₁, k₁, h₁, c₁, s₁⟩
    rcases b with ⟨n₂, p₂, k₂, h₂, c₂, s₂⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

@[fun_prop] theorem computableInPolyTime_distinguishInput_mk {P : PairingGroupFamily}
    {State : Type} (encState : State ↪ List Bool) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {pk : α → PublicKey P} {keys : α → List (List Bool)}
    {hdr : α → HeaderWord} {cand : α → List Bool} {st : α → State}
    (hn : ComputableInPolyTime n enc encUnary)
    (hpk : ComputableInPolyTime pk enc (encPublicKey P))
    (hkeys : ComputableInPolyTime keys enc (encList encBits))
    (hhdr : ComputableInPolyTime hdr enc encHeaderWord)
    (hcand : ComputableInPolyTime cand enc encBits)
    (hst : ComputableInPolyTime st enc encState) :
    ComputableInPolyTime
      (fun x => DistinguishInput.mk (n x) (pk x) (keys x) (hdr x) (cand x) (st x))
      enc (encDistinguishInput P encState) :=
  (hn.prod (hpk.prod (hkeys.prod (hhdr.prod (hcand.prod hst))))).of_enc_eq fun _ => rfl

/-- Two-stage static selective-set IND-CPA adversary against word-level BGW broadcast encryption. -/
structure StaticAdversary (P : PairingGroupFamily) where
  /-- State carried from target-set selection to distinguishing. -/
  State : Type
  /-- Injective bit-string encoding of `State`. -/
  encState : State ↪ List Bool
  /-- Stage 1: given `(n, d)`, select target receiver set bitmask `S` and internal state. -/
  choose : ℕ → P.G₀.Desc → ProbComp (List Bool × State)
  /-- Stage 2: distinguish real vs. random challenge key given `(n, pk, keys, hdr, key, st)`. -/
  distinguish : DistinguishInput P State → ProbComp Bool

/-- Uniform strict-PPT predicate on `StaticAdversary P`. -/
@[expose] def StaticAdversary.IsPPT {P : PairingGroupFamily} (A : StaticAdversary P) : Prop :=
  IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits A.encState)
    (fun p => A.choose p.1 p.2) ∧
  IsPPTOn (encDistinguishInput P A.encState) encBool A.distinguish

/-- Real-key static IND-CPA game for word-level BGW broadcast encryption. -/
@[expose] noncomputable def bgwRealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let (S, st) ← ProbComp.eval (A.choose n d)
  let (pk, sk) ← ProbComp.eval (bgwKeyGen P n d (ℓ n))
  let keys := bgwCorruptedKeys P sk S
  let (hdr, key) ← ProbComp.eval (bgwEncap P n pk S)
  ProbComp.eval (A.distinguish ⟨n, pk, keys, hdr, key, st⟩)

/-- Random-key static IND-CPA game for word-level BGW broadcast encryption. -/
@[expose] noncomputable def bgwRandomGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) : Game := do
  let d ← setup n
  let (S, st) ← ProbComp.eval (A.choose n d)
  let (pk, sk) ← ProbComp.eval (bgwKeyGen P n d (ℓ n))
  let keys := bgwCorruptedKeys P sk S
  let (hdr, _) ← ProbComp.eval (bgwEncap P n pk S)
  let z ← ProbComp.eval (P.G₀.sampleExp n d)
  let key := P.GT.smul (d, z, P.GT.encode d (P.GT.generator d))
  ProbComp.eval (A.distinguish ⟨n, pk, keys, hdr, key, st⟩)

/-- Asymptotic static `IND-sID-CPA` security for word-level BGW broadcast encryption over `P`,
parameterized by user-count schedule `ℓ` and setup law `setup`. -/
@[expose] def StaticINDCPA (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : StaticAdversary P, A.IsPPT →
    Negligible fun n => Game.advantage (bgwRealGame P ℓ setup A n) (bgwRandomGame P ℓ setup A n)

/-- Pure polynomial-time simulator mapping `(inp, S, rNat)` to the simulated BGW public key,
corrupted secret keys, and challenge header word. -/
@[expose] noncomputable def bdheSimTuple (P : PairingGroupFamily) (inp : BDHEInput P)
    (S : List Bool) (rNat : ℕ) : PublicKey P × List (List Bool) × HeaderWord :=
  let d := inp.desc
  let ℓ := (inp.g₂Powers.drop 1).length
  let negR₁ := P.G₁.smul (d, P.G₀.order d - 1, P.G₁.smul (d, rNat, inp.g₂Powers.getD 0 []))
  let sum₁ := bgwMaskSum P.G₁.toFamily (gEncodeBound P.G₁.toFamily d) d inp.g₂Powers S ℓ 0 ℓ negR₁
  let vSim := P.G₁.smul (d, P.G₀.order d - 1, sum₁)
  let pkSim : PublicKey P := ⟨d, ℓ, inp.g₁Powers, inp.g₂Powers, vSim⟩
  let keysSim := (List.range ℓ).map fun i =>
    if S.getD i false then []
    else
      let negInit := P.G₀.smul (d, P.G₀.order d - 1,
        P.G₀.smul (d, rNat, inp.g₁Powers.getD (i + 1) []))
      let sum₀ := bgwMaskSum P.G₀ (gEncodeBound P.G₀ d) d inp.g₁Powers S ℓ (1 + i) i negInit
      P.G₀.smul (d, P.G₀.order d - 1, sum₀)
  let hdrSim : HeaderWord := ⟨inp.hWord, P.G₁.smul (d, rNat, inp.hWord)⟩
  (pkSim, keysSim, hdrSim)

private theorem computableInPolyTime_bdheSimKeys (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List (List Bool) × List Bool × ℕ × ℕ =>
        (List.range p.2.2.2.2).map fun i =>
          if p.2.2.1.getD i false then []
          else P.G₀.smul (p.1, P.G₀.order p.1 - 1,
            bgwMaskSum P.G₀ (gEncodeBound P.G₀ p.1) p.1 p.2.1 p.2.2.1
              p.2.2.2.2 (1 + i) i
              (P.G₀.smul (p.1, P.G₀.order p.1 - 1,
                P.G₀.smul (p.1, p.2.2.2.1, p.2.1.getD (i + 1) [])))))
      (encProd P.G₀.encDesc (encProd (encList encBits) (encProd encBits (encProd encNat encUnary))))
      (encList encBits) := by
  let encPar := encProd P.G₀.encDesc (encProd (encList encBits) (encProd encBits
    (encProd encNat encUnary)))
  have hpar := ComputableInPolyTime.id' (encIn := encPar)
  have hq := ComputableInPolyTime.id' (encIn := encProd encPar encUnary)
  have qd := hq.fst'.fst'
  have qg := hq.fst'.snd'.fst'
  have qS := hq.fst'.snd'.snd'.fst'
  have qr := hq.fst'.snd'.snd'.snd'.fst'
  have qℓ := hq.fst'.snd'.snd'.snd'.snd'
  have qi := hq.snd'
  have hqqSub := ComputableInPolyTime.binary_sub.comp
    ((P.G₀.computableInPolyTime_order_comp qd).prod (ComputableInPolyTime.const 1))
  have hcond := ComputableInPolyTime.bitsGetDWithInput qS qi false
  have hnegI := P.G₀.computableInPolyTime_smul_comp qd hqqSub
    (P.G₀.computableInPolyTime_smul_comp qd qr (ComputableInPolyTime.listGetDWithInput qg
      (ComputableInPolyTime.unary_add' qi (ComputableInPolyTime.const 1)) []))
  have hsum := (computableInPolyTime_bgwMaskSum P.G₀).comp
    (qd.prod (((computableInPolyTime_gEncodeBound P.G₀).comp qd).prod
      (qg.prod (qS.prod (qℓ.prod
        ((ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) qi).prod
          (qi.prod hnegI)))))))
  have hstep := hcond.ite' (ComputableInPolyTime.const ([] : List Bool))
    (P.G₀.computableInPolyTime_smul_comp qd hqqSub hsum)
  have hmap := ComputableInPolyTime.mapWith hstep hpar
    ((ComputableInPolyTime.range.comp hpar.snd'.snd'.snd'.snd').of_enc_eq fun _ => rfl)
  exact hmap.of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for `bdheSimTuple`. -/
@[fun_prop] theorem computableInPolyTime_bdheSimTuple (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun x : BDHEInput P × List Bool × ℕ => bdheSimTuple P x.1 x.2.1 x.2.2)
      (encProd (encBDHEInput P) (encProd encBits encNat))
      (encProd (encPublicKey P) (encProd (encList encBits) encHeaderWord)) := by
  let encIn := encProd (encBDHEInput P) (encProd encBits encNat)
  have hx := ComputableInPolyTime.id' (encIn := encIn)
  have hinp := hx.fst'
  have hS := hx.snd'.fst'
  have hr := hx.snd'.snd'
  have hd : ComputableInPolyTime (fun x : BDHEInput P × List Bool × ℕ => x.1.desc) encIn
      P.G₀.encDesc :=
    (ComputableInPolyTime.fst P.G₀.encDesc _).comp (hinp.of_enc_eq fun _ => rfl)
  have hg₁ : ComputableInPolyTime (fun x : BDHEInput P × List Bool × ℕ => x.1.g₁Powers) encIn
      (encList encBits) :=
    ((ComputableInPolyTime.fst (encList encBits) _).comp
      ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hinp.of_enc_eq fun _ => rfl)))
  have hg₂ : ComputableInPolyTime (fun x : BDHEInput P × List Bool × ℕ => x.1.g₂Powers) encIn
      (encList encBits) :=
    ((ComputableInPolyTime.fst (encList encBits) _).comp
      ((ComputableInPolyTime.snd (encList encBits) _).comp
        ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hinp.of_enc_eq fun _ => rfl))))
  have hh : ComputableInPolyTime (fun x : BDHEInput P × List Bool × ℕ => x.1.hWord) encIn
      encBits :=
    ((ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd (encList encBits) _).comp
        ((ComputableInPolyTime.snd (encList encBits) _).comp
          ((ComputableInPolyTime.snd P.G₀.encDesc _).comp (hinp.of_enc_eq fun _ => rfl)))))
  have hℓ : ComputableInPolyTime
      (fun x : BDHEInput P × List Bool × ℕ => (x.1.g₂Powers.drop 1).length) encIn encUnary :=
    (ComputableInPolyTime.length encBits).comp
      ((ComputableInPolyTime.dropUnary (encA := encBits)).comp
        (hg₂.prod (ComputableInPolyTime.const 1)))
  have hqSub := ComputableInPolyTime.binary_sub.comp
    ((P.G₀.computableInPolyTime_order_comp hd).prod (ComputableInPolyTime.const 1))
  have hvSim := P.G₁.toFamily.computableInPolyTime_smul_comp hd hqSub
    ((computableInPolyTime_bgwMaskSum P.G₁.toFamily).comp
      (hd.prod (((computableInPolyTime_gEncodeBound P.G₁.toFamily).comp hd).prod
        (hg₂.prod (hS.prod (hℓ.prod ((ComputableInPolyTime.const 0).prod (hℓ.prod
          (P.G₁.toFamily.computableInPolyTime_smul_comp hd hqSub
            (P.G₁.toFamily.computableInPolyTime_smul_comp hd hr
              (ComputableInPolyTime.listGetDWithInput hg₂
                (ComputableInPolyTime.const 0) [])))))))))))
  have hkeys := (computableInPolyTime_bdheSimKeys P).comp
    (hd.prod (hg₁.prod (hS.prod (hr.prod hℓ))))
  have hhdr := computableInPolyTime_headerWord_mk hh
    (P.G₁.toFamily.computableInPolyTime_smul_comp hd hr hh)
  exact (computableInPolyTime_publicKey_mk hd hℓ hg₁ hg₂ hvSim).prod (hkeys.prod hhdr)

/-- Uniform strict-PPT Decision `ℓ`-BDHE distinguisher built from a `StaticAdversary P`. -/
@[expose] noncomputable def bdheAdversary (P : PairingGroupFamily) (A : StaticAdversary P) :
    BDHEAdversary P := fun n inp => do
  let (S, st) ← A.choose n inp.desc
  let rNat ← P.G₀.sampleExp n inp.desc
  let (pkSim, keysSim, hdrSim) := bdheSimTuple P inp S rNat
  A.distinguish ⟨n, pkSim, keysSim, hdrSim, inp.candWord, st⟩

/-- If `A` is uniform strict-PPT, then `bdheAdversary P A` satisfies `BDHEAdversary.IsPPT`. -/
theorem isPPT_bdheAdversary (P : PairingGroupFamily) {A : StaticAdversary P} (hA : A.IsPPT) :
    (bdheAdversary P A).IsPPT := by
  unfold BDHEAdversary.IsPPT bdheAdversary
  let encIn := encProd encUnary (encBDHEInput P)
  have hp := ComputableInPolyTime.id' (encIn := encIn)
  have hd : ComputableInPolyTime (fun p : ℕ × BDHEInput P => p.2.desc) encIn P.G₀.encDesc :=
    (ComputableInPolyTime.fst P.G₀.encDesc _).comp (hp.snd'.of_enc_eq fun _ => rfl)
  refine (hA.1.preprocess (hp.fst'.prod hd)).bind_with ?_
  have hq := ComputableInPolyTime.id' (encIn := encProd encIn (encProd encBits A.encState))
  have hqd : ComputableInPolyTime (fun q : (ℕ × BDHEInput P) × List Bool × A.State => q.1.2.desc)
      _ P.G₀.encDesc :=
    (ComputableInPolyTime.fst P.G₀.encDesc _).comp (hq.fst'.snd'.of_enc_eq fun _ => rfl)
  refine (P.G₀.isPPTOn_sampleExp hq.fst'.fst' hqd).bind_with ?_
  refine hA.2.preprocess ?_
  let encR := encProd (encProd encIn (encProd encBits A.encState)) encNat
  have hr := ComputableInPolyTime.id' (encIn := encR)
  have hcand : ComputableInPolyTime (fun x => x.1.1.2.candWord) encR encBits :=
    ((ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd (encList encBits) _).comp
        ((ComputableInPolyTime.snd (encList encBits) _).comp
          ((ComputableInPolyTime.snd P.G₀.encDesc _).comp
            (hr.fst'.fst'.snd'.of_enc_eq fun _ => rfl)))))
  have hsim := (computableInPolyTime_bdheSimTuple P).comp
    (hr.fst'.fst'.snd'.prod (hr.fst'.snd'.fst'.prod hr.snd'))
  exact computableInPolyTime_distinguishInput_mk A.encState hr.fst'.fst'.fst'
    hsim.fst' hsim.snd'.fst' hsim.snd'.snd' hcand hr.fst'.snd'.snd'

private theorem bdheSim_vSim_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α r : ZMod (P.G₀.order d)) (rNat : ℕ) (hr : (rNat : ZMod (P.G₀.order d)) = r)
    (S : List Bool) :
    let γ : ZMod (P.G₀.order d) := r - ∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)
    let g₂P := bdheG₂Powers P d ℓ α
    P.G₁.smul (d, P.G₀.order d - 1,
      bgwMaskSum P.G₁.toFamily (gEncodeBound P.G₁.toFamily d) d g₂P S ℓ 0 ℓ
        (P.G₁.smul (d, P.G₀.order d - 1, P.G₁.smul (d, rNat, g₂P.getD 0 [])))) =
      P.G₁.encode d (γ • P.G₁.generator d) := by
  intro γ g₂P
  have h0 : g₂P.getD 0 [] = P.G₁.encode d (P.G₁.generator d) := by
    simpa [g₂P, pkPow] using getD_bdheG₂Powers P d ℓ α (Nat.zero_le ℓ)
  rw [h0, P.G₁.smul_encode, hr, P.G₁.smul_encode]
  have hsum := bgwMaskSum_eq P.G₁.toFamily (gEncodeBound P.G₁.toFamily d) d
    (length_encode_le_gEncodeBound P.G₁.toFamily d) g₂P S ℓ 0 ℓ
    (((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) • (r • P.G₁.generator d))
    (fun j => α ^ (ℓ - j) • P.G₁.generator d)
    (fun j hj _ _ => by
      simpa [g₂P, Nat.add_zero, pkPow] using getD_bdheG₂Powers P d ℓ α (Nat.sub_le ℓ j))
  rw [hsum, P.G₁.smul_encode, add_sum_neg_smul]
  have hfin : (Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true ∧ j.val ≠ ℓ) =
      targetSet S ℓ := by
    ext j; simp [targetSet, j.isLt.ne]
  rw [hfin]
  congr 1
  rw [show γ • P.G₁.generator d = r • P.G₁.generator d -
    (∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)) • P.G₁.generator d from sub_smul _ _ _,
    Finset.sum_smul]

private theorem bdheSim_keysSim_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α r : ZMod (P.G₀.order d)) (rNat : ℕ) (hr : (rNat : ZMod (P.G₀.order d)) = r)
    (S : List Bool) :
    let γ : ZMod (P.G₀.order d) := r - ∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)
    let g₁P := bdheG₁Powers P d ℓ α
    ((List.range ℓ).map fun i =>
      if S.getD i false then []
      else P.G₀.smul (d, P.G₀.order d - 1,
        bgwMaskSum P.G₀ (gEncodeBound P.G₀ d) d g₁P S ℓ (1 + i) i
          (P.G₀.smul (d, P.G₀.order d - 1, P.G₀.smul (d, rNat, g₁P.getD (i + 1) []))))) =
    (List.range ℓ).map fun i =>
      if S.getD i false then [] else P.G₀.encode d ((γ * α ^ (i + 1)) • P.G₀.generator d) := by
  intro γ g₁P
  apply List.ext_getElem (by simp)
  intro i hi₁ _
  have hi : i < ℓ := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_range]
  split_ifs with hSi
  · rfl
  · have hi1 : g₁P.getD (i + 1) [] = P.G₀.encode d (α ^ (i + 1) • P.G₀.generator d) := by
      simpa [g₁P, pkPow] using getD_bdheG₁Powers P d ℓ α (by omega) (by omega)
    rw [hi1, P.G₀.smul_encode, hr, P.G₀.smul_encode]
    have hsum := bgwMaskSum_eq P.G₀ (gEncodeBound P.G₀ d) d
      (length_encode_le_gEncodeBound P.G₀ d) g₁P S ℓ (1 + i) i
      (((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) • (r • (α ^ (i + 1) • P.G₀.generator d)))
      (fun j => α ^ (ℓ + 1 + i - j) • P.G₀.generator d)
      (fun j hj _ hne => by
        have hget := getD_bdheG₁Powers P d ℓ α (k := ℓ + (1 + i) - j) (by omega) (by omega)
        have hexp : ℓ + (1 + i) - j = ℓ + 1 + i - j := by omega
        simpa [g₁P, hexp, pkPow] using hget)
    rw [hsum, P.G₀.smul_encode, add_sum_neg_smul]
    congr 1
    have hfin : (Finset.univ.filter fun j : Fin ℓ => S.getD j.val false = true ∧ j.val ≠ i) =
        targetSet S ℓ := by
      ext j
      simp only [targetSet, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hjS hEq
      rw [← hEq] at hSi
      exact absurd hjS hSi
    rw [hfin]
    simp only [γ, sub_mul, sub_smul, smul_smul, Finset.sum_mul, Finset.sum_smul]
    rw [sub_right_inj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_add, show ℓ - j.val + (i + 1) = ℓ + 1 + i - j.val by omega]

private theorem bdheSimTuple_eq_real (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    (α t r : ZMod (P.G₀.order d)) (rNat : ℕ)
    (hr : (rNat : ZMod (P.G₀.order d)) = r) (S : List Bool) (candWord : List Bool) :
    let γ : ZMod (P.G₀.order d) := r - ∑ j ∈ targetSet S ℓ, α ^ (ℓ - j.val)
    let inp : BDHEInput P :=
      ⟨d, bdheG₁Powers P d ℓ α, bdheG₂Powers P d ℓ α,
        P.G₁.encode d (t • P.G₁.generator d), candWord⟩
    let pk : PublicKey P :=
      ⟨d, ℓ, bdheG₁Powers P d ℓ α, bdheG₂Powers P d ℓ α,
        P.G₁.encode d (γ • P.G₁.generator d)⟩
    let keys := (List.range ℓ).map fun i =>
      if S.getD i false then []
      else P.G₀.encode d ((γ * α ^ (i + 1)) • P.G₀.generator d)
    let hdr : HeaderWord :=
      ⟨P.G₁.encode d (t • P.G₁.generator d),
        P.G₁.encode d (t • (γ • P.G₁.generator d +
          ∑ j ∈ targetSet S ℓ, pkPow (P.G₁.generator d) α (ℓ - j.val)))⟩
    bdheSimTuple P inp S rNat = (pk, keys, hdr) := by
  intro γ inp pk keys hdr
  have hℓ : (inp.g₂Powers.drop 1).length = ℓ := by simp [inp]
  have hvSim := bdheSim_vSim_eq P d ℓ α r rNat hr S
  have hkeys := bdheSim_keysSim_eq P d ℓ α r rNat hr S
  have hhdr : (⟨inp.hWord, P.G₁.smul (d, rNat, inp.hWord)⟩ : HeaderWord) = hdr := by
    simp only [inp, hdr, HeaderWord.mk.injEq, P.G₁.smul_encode, hr]
    rw [smul_smul, mul_comm r t, ← smul_smul]
    simp [γ, sub_smul, pkPow, Finset.sum_smul]
  simp only [bdheSimTuple, hℓ, Prod.mk.injEq]
  exact ⟨by dsimp only [pk, inp]; rw [hvSim], hkeys, hhdr⟩

private noncomputable def bgwEvalTuple (P : PairingGroupFamily) (ℓ n : ℕ) (d : P.G₀.Desc)
    (A : StaticAdversary P) (S : List Bool) (st : A.State)
    (α γ t : ZMod (P.G₀.order d)) (candWord : List Bool) : Game :=
  let pk : PublicKey P :=
    ⟨d, ℓ, bdheG₁Powers P d ℓ α, bdheG₂Powers P d ℓ α, P.G₁.encode d (γ • P.G₁.generator d)⟩
  let keys := (List.range ℓ).map fun i =>
    if S.getD i false then []
    else P.G₀.encode d ((γ * α ^ (i + 1)) • P.G₀.generator d)
  let hdr : HeaderWord :=
    ⟨P.G₁.encode d (t • P.G₁.generator d),
      P.G₁.encode d (t • (γ • P.G₁.generator d +
        ∑ j ∈ targetSet S ℓ, pkPow (P.G₁.generator d) α (ℓ - j.val)))⟩
  ProbComp.eval (A.distinguish ⟨n, pk, keys, hdr, candWord, st⟩)

private theorem bgwEvalTuple_of_nats (P : PairingGroupFamily) (ℓ n : ℕ) (d : P.G₀.Desc)
    (A : StaticAdversary P) (S : List Bool) (st : A.State) (αNat γNat tNat : ℕ)
    (candWord : List Bool) :
    let pk : PublicKey P :=
      ⟨d, ℓ, bgwPk₁Table P d αNat ℓ, bgwPowerTable P.G₁.toFamily d αNat ℓ,
        P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d))⟩
    let sk : SecretKey P := ⟨d, ℓ, αNat, γNat⟩
    ProbComp.eval (A.distinguish
      ⟨n, pk, bgwCorruptedKeys P sk S, bgwEncapHeader P pk S tNat, candWord, st⟩) =
    bgwEvalTuple P ℓ n d A S st αNat γNat tNat candWord := by
  intro pk sk
  have hpk1 : bgwPk₁Table P d αNat ℓ = bdheG₁Powers P d ℓ (αNat : ZMod (P.G₀.order d)) :=
    bgwPk₁Table_eq_bdheG₁Powers P d αNat ℓ
  have hpk2 : bgwPowerTable P.G₁.toFamily d αNat ℓ =
      bdheG₂Powers P d ℓ (αNat : ZMod (P.G₀.order d)) :=
    bgwPowerTable_eq_bdheG₂Powers P d ℓ αNat
  have hv : P.G₁.smul (d, γNat, P.G₁.encode d (P.G₁.generator d)) =
      P.G₁.encode d ((γNat : ZMod (P.G₀.order d)) • P.G₁.generator d) :=
    P.G₁.smul_encode d γNat _
  have henc := bgwEncapHeader_eq P d ℓ αNat γNat tNat S tNat rfl pk rfl rfl hpk2 hv
  have hkeys : bgwCorruptedKeys P sk S = (List.range ℓ).map fun i =>
      if S.getD i false then []
      else P.G₀.encode d (((γNat : ZMod (P.G₀.order d)) *
        (αNat : ZMod (P.G₀.order d)) ^ (i + 1)) • P.G₀.generator d) := by
    simp [bgwCorruptedKeys, bgwExtract, sk, P.G₀.smul_encode,
      expPowMod_zmod (P.G₀.prime_order d).pos]
  simp only [bgwEvalTuple, pk]
  rw [henc, hkeys, hpk1, hpk2, hv]
  rfl

private theorem pmf_bind_comm3 {α β γ δ ε : Type*} (p : PMF α) (q : PMF β)
    (r : α → β → PMF γ) (s : PMF δ) (f : α → β → γ → δ → PMF ε) :
    (p.bind fun a => q.bind fun b => (r a b).bind fun c => s.bind fun d => f a b c d) =
    s.bind fun d => p.bind fun a => q.bind fun b => (r a b).bind fun c => f a b c d := by
  have h1 : ∀ a b, ((r a b).bind fun c => s.bind fun d => f a b c d) =
      s.bind fun d => (r a b).bind fun c => f a b c d := fun a b => PMF.bind_comm _ s _
  simp_rw [h1]
  have h2 : ∀ a, (q.bind fun b => s.bind fun d => (r a b).bind fun c => f a b c d) =
      s.bind fun d => q.bind fun b => (r a b).bind fun c => f a b c d :=
    fun a => PMF.bind_comm q s _
  simp_rw [h2]
  exact PMF.bind_comm p s _

private theorem bdheAdversary_eval_eq (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ n : ℕ)
    (A : StaticAdversary P) (α t : ZMod (P.G₀.order d)) (candWord : List Bool) :
    ProbComp.eval (bdheAdversary P A n ⟨d, bdheG₁Powers P d ℓ α, bdheG₂Powers P d ℓ α,
      P.G₁.encode d (t • P.G₁.generator d), candWord⟩) =
    (ProbComp.eval (A.choose n d)).bind fun p =>
    (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rNat =>
      bgwEvalTuple P ℓ n d A p.1 p.2 α
        ((rNat : ZMod (P.G₀.order d)) - ∑ j ∈ targetSet p.1 ℓ, α ^ (ℓ - j.val))
        t candWord := by
  simp only [bdheAdversary]
  simp_rw [ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨S, st⟩ => ?_)
  refine congrArg (PMF.bind _) (funext fun rNat => ?_)
  rw [bdheSimTuple_eq_real P d ℓ α t (rNat : ZMod (P.G₀.order d)) rNat rfl S candWord]
  rfl

private theorem bind_uniform_reparam {α β γ : Type*} [Fintype α] [Nonempty α]
    [AddGroup α] (s : α → α) (q : α → α → PMF β)
    (f : α → α → α → β → PMF γ) :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype α).bind fun g =>
      (PMF.uniformOfFintype α).bind fun t => (q a t).bind fun c => f a g t c) =
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype α).bind fun t =>
      (q a t).bind fun c => (PMF.uniformOfFintype α).bind fun r => f a (r - s a) t c) := by
  refine congrArg (PMF.bind (PMF.uniformOfFintype α)) (funext fun a => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype α) (PMF.uniformOfFintype α)]
  refine congrArg (PMF.bind (PMF.uniformOfFintype α)) (funext fun t => ?_)
  rw [PMF.bind_comm (PMF.uniformOfFintype α) (q a t)]
  refine congrArg (PMF.bind (q a t)) (funext fun c => ?_)
  exact (Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.subRight (s a)) _).symm

private theorem advantage_ideal_abstract (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {δ β : Type} (c : PMF δ) (q : ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF β)
    (s : δ → ZMod (P.G₀.order d) → ZMod (P.G₀.order d))
    (k : δ → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → β → Game)
    (evalAdv : ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → β → Game)
    (heval : ∀ α t cand, evalAdv α t cand =
      c.bind fun p => (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rNat =>
        k p α ((rNat : ZMod (P.G₀.order d)) - s p α) t cand) :
    Game.advantage
      (c.bind fun p => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t =>
        (q α t).bind fun cand => k p α γ t cand)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t =>
        (q α t).bind fun cand => evalAdv α t cand) ≤ 1 / 2 ^ n := by
  have hL :
      (c.bind fun p => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun γ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t =>
        (q α t).bind fun cand => k p α γ t cand) =
      (c.bind fun p => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t =>
        (q α t).bind fun cand =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r =>
          k p α (r - s p α) t cand) :=
    congrArg (PMF.bind c) (funext fun p => bind_uniform_reparam (s p) q (k p))
  have hR :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t =>
        (q α t).bind fun cand => evalAdv α t cand) =
      (c.bind fun p => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun t =>
        (q α t).bind fun cand =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rNat =>
          k p α ((rNat : ZMod (P.G₀.order d)) - s p α) t cand) := by
    simp_rw [heval]
    exact pmf_bind_comm3 _ _ q c (fun α t cand p =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun rNat =>
        k p α ((rNat : ZMod (P.G₀.order d)) - s p α) t cand)
  rw [hL, hR]
  refine Game.advantage_bind_le_nnreal c _ _ fun p => ?_
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype _) _ _ fun α => ?_
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype _) _ _ fun t => ?_
  refine Game.advantage_bind_le_nnreal (q α t) _ _ fun cand => ?_
  rw [Game.advantage_comm]
  exact P.G₀.advantage_bind_sampleExp_le n d (fun r => k p α (r - s p α) t cand)

private theorem advantage_bgwIdeal_bdhe_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ)
    (sampleCand : ∀ d : P.G₀.Desc, ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool)) :
    Game.advantage
      (do
        let d ← setup n
        let (S, st) ← ProbComp.eval (A.choose n d)
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let cand ← sampleCand d α t
        bgwEvalTuple P (ℓ n) n d A S st α γ t cand)
      (do
        let d ← setup n
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let cand ← sampleCand d α t
        let inp : BDHEInput P :=
          ⟨d, bdheG₁Powers P d (ℓ n) α, bdheG₂Powers P d (ℓ n) α,
            P.G₁.encode d (t • P.G₁.generator d), cand⟩
        ProbComp.eval (bdheAdversary P A n inp)) ≤ 1 / 2 ^ n := by
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  exact advantage_ideal_abstract P n d (ProbComp.eval (A.choose n d)) (sampleCand d)
    (fun p α => ∑ j ∈ targetSet p.1 (ℓ n), α ^ (ℓ n - j.val))
    (fun p α γ t cand => bgwEvalTuple P (ℓ n) n d A p.1 p.2 α γ t cand)
    (fun α t cand => ProbComp.eval (bdheAdversary P A n ⟨d, bdheG₁Powers P d (ℓ n) α,
      bdheG₂Powers P d (ℓ n) α, P.G₁.encode d (t • P.G₁.generator d), cand⟩))
    (bdheAdversary_eval_eq P d (ℓ n) n A)

private noncomputable def bgwIdealGame (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool))
    (n : ℕ) : Game := do
  let d ← setup n
  let (S, st) ← ProbComp.eval (A.choose n d)
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let cand ← sampleCand d α t
  bgwEvalTuple P (ℓ n) n d A S st α γ t cand

private theorem advantage_via_bgwIdeal (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P)
    (sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF (List Bool))
    (n : ℕ) (G0 bdheGame : Game) (k : ℝ≥0)
    (h1 : Game.advantage G0 (bgwIdealGame P ℓ setup A sampleCand n) ≤ k / 2 ^ n)
    (hR : bdheGame = (do
      let d ← setup n
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let cand ← sampleCand d α t
      let inp : BDHEInput P :=
        ⟨d, bdheG₁Powers P d (ℓ n) α, bdheG₂Powers P d (ℓ n) α,
          P.G₁.encode d (t • P.G₁.generator d), cand⟩
      ProbComp.eval (bdheAdversary P A n inp))) :
    Game.advantage G0 bdheGame ≤ (k + 1) / 2 ^ n := by
  have h2 := advantage_bgwIdeal_bdhe_le P ℓ setup A n sampleCand
  rw [← hR] at h2
  calc Game.advantage G0 bdheGame
      ≤ Game.advantage G0 (bgwIdealGame P ℓ setup A sampleCand n) +
          Game.advantage (bgwIdealGame P ℓ setup A sampleCand n) bdheGame :=
        Game.advantage_triangle _ _ _
    _ ≤ k / 2 ^ n + 1 / 2 ^ n := add_le_add h1 h2
    _ = (k + 1) / 2 ^ n := by rw [← add_div]

private theorem advantage_bgwReal_bdheReal_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (hℓ : ∀ n, 1 ≤ ℓ n) (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) :
    Game.advantage (bgwRealGame P ℓ setup A n)
        (bdheRealGame P ℓ setup (bdheAdversary P A) n) ≤ 4 / 2 ^ n := by
  let sampleCand (d : P.G₀.Desc) (α t : ZMod (P.G₀.order d)) : PMF (List Bool) :=
    pure (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n) α t))
  have h1 : Game.advantage (bgwRealGame P ℓ setup A n)
      (bgwIdealGame P ℓ setup A sampleCand n) ≤ 3 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    refine Game.advantage_bind_le_nnreal (ProbComp.eval (A.choose n d)) _ _ fun ⟨S, st⟩ => ?_
    have hsub := P.G₀.advantage_bind_sampleExp_triple_le n d (fun α γ t =>
      bgwEvalTuple P (ℓ n) n d A S st α γ t
        (P.GT.encode d (sessionKey (P.pair d) (P.G₀.generator d) (P.G₁.generator d) (ℓ n) α t)))
    refine le_trans (le_of_eq ?_) hsub
    congr 1
    · simp only [bgwKeyGen, bgwEncap, ProbComp.eval_bind, ProbComp.eval_pure]
      dsimp only [Bind.bind]
      simp only [PMF.bind_bind, PMF.pure_bind]
      refine congrArg (PMF.bind _) (funext fun αNat => ?_)
      refine congrArg (PMF.bind _) (funext fun γNat => ?_)
      refine congrArg (PMF.bind _) (funext fun tNat => ?_)
      have hpk1 := bgwPk₁Table_eq_bdheG₁Powers P d αNat (ℓ n)
      have hpk2 := bgwPowerTable_eq_bdheG₂Powers P d (ℓ n) αNat
      rw [bgwEncapKey_eq P d (ℓ n) (hℓ n) αNat tNat tNat rfl _ rfl rfl hpk1 hpk2,
        bgwEvalTuple_of_nats]
    · dsimp only [Bind.bind]
      refine congrArg (PMF.bind _) (funext fun α => ?_)
      refine congrArg (PMF.bind _) (funext fun γ => ?_)
      refine congrArg (PMF.bind _) (funext fun t => ?_)
      simp [sampleCand]
  simpa [show (3 : ℝ≥0) + 1 = 4 by norm_num] using
    advantage_via_bgwIdeal P ℓ setup A sampleCand n (bgwRealGame P ℓ setup A n)
      (bdheRealGame P ℓ setup (bdheAdversary P A) n) 3 h1
      (by simp [bdheRealGame, bdheRealExperiment, sampleCand])

private theorem advantage_bgwRandom_ideal_inner_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ) (n : ℕ)
    (d : P.G₀.Desc) (A : StaticAdversary P) (S : List Bool) (st : A.State) :
    let sampleCand : (d : P.G₀.Desc) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) →
        PMF (List Bool) :=
      fun d _ _ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z =>
        P.GT.encode d (z • P.GT.generator d)
    Game.advantage (do
      let (pk, sk) ← ProbComp.eval (bgwKeyGen P n d (ℓ n))
      let keys := bgwCorruptedKeys P sk S
      let (hdr, _) ← ProbComp.eval (bgwEncap P n pk S)
      let zNat ← ProbComp.eval (P.G₀.sampleExp n d)
      let key := P.GT.smul (d, zNat, P.GT.encode d (P.GT.generator d))
      ProbComp.eval (A.distinguish ⟨n, pk, keys, hdr, key, st⟩))
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let cand ← sampleCand d α t
        bgwEvalTuple P (ℓ n) n d A S st α γ t cand) ≤ 4 / 2 ^ n := by
  intro sampleCand
  let Gmid : Game := do
    let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
    let zNat ← ProbComp.eval (P.G₀.sampleExp n d)
    let key := P.GT.smul (d, zNat, P.GT.encode d (P.GT.generator d))
    bgwEvalTuple P (ℓ n) n d A S st α γ t key
  have ha : Game.advantage (do
      let (pk, sk) ← ProbComp.eval (bgwKeyGen P n d (ℓ n))
      let keys := bgwCorruptedKeys P sk S
      let (hdr, _) ← ProbComp.eval (bgwEncap P n pk S)
      let zNat ← ProbComp.eval (P.G₀.sampleExp n d)
      let key := P.GT.smul (d, zNat, P.GT.encode d (P.GT.generator d))
      ProbComp.eval (A.distinguish ⟨n, pk, keys, hdr, key, st⟩)) Gmid ≤ 3 / 2 ^ n := by
    have hsub := P.G₀.advantage_bind_sampleExp_triple_le n d (fun α γ t => do
      let zNat ← ProbComp.eval (P.G₀.sampleExp n d)
      let key := P.GT.smul (d, zNat, P.GT.encode d (P.GT.generator d))
      bgwEvalTuple P (ℓ n) n d A S st α γ t key)
    refine le_trans (le_of_eq ?_) hsub
    congr 1
    simp only [bgwKeyGen, bgwEncap, ProbComp.eval_bind, ProbComp.eval_pure]
    dsimp only [Bind.bind]
    simp only [PMF.bind_bind, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun αNat => ?_)
    refine congrArg (PMF.bind _) (funext fun γNat => ?_)
    refine congrArg (PMF.bind _) (funext fun tNat => ?_)
    refine congrArg (PMF.bind _) (funext fun zNat => ?_)
    rw [bgwEvalTuple_of_nats]
  have hb : Game.advantage Gmid (do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let γ ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let cand ← sampleCand d α t
      bgwEvalTuple P (ℓ n) n d A S st α γ t cand) ≤ 1 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun α => ?_
    refine Game.advantage_bind_le_nnreal _ _ _ fun γ => ?_
    refine Game.advantage_bind_le_nnreal _ _ _ fun t => ?_
    have hsub := P.G₀.advantage_bind_sampleExp_le n d fun z =>
      bgwEvalTuple P (ℓ n) n d A S st α γ t (P.GT.encode d (z • P.GT.generator d))
    refine le_trans (le_of_eq ?_) hsub
    congr 1
    · refine congrArg (PMF.bind _) (funext fun zNat => ?_)
      rw [P.GT.smul_encode]
    · simp [sampleCand, PMF.bind_map, Function.comp_def]
  calc _ ≤ Game.advantage _ Gmid + Game.advantage Gmid _ := Game.advantage_triangle _ _ _
    _ ≤ 3 / 2 ^ n + 1 / 2 ^ n := add_le_add ha hb
    _ = 4 / 2 ^ n := by rw [← add_div]; norm_num

private theorem advantage_bgwRandom_bdheRandom_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) :
    Game.advantage (bgwRandomGame P ℓ setup A n)
        (bdheRandomGame P ℓ setup (bdheAdversary P A) n) ≤ 5 / 2 ^ n := by
  let sampleCand (d : P.G₀.Desc) (_ _ : ZMod (P.G₀.order d)) : PMF (List Bool) :=
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z => P.GT.encode d (z • P.GT.generator d)
  have h1 : Game.advantage (bgwRandomGame P ℓ setup A n)
      (bgwIdealGame P ℓ setup A sampleCand n) ≤ 4 / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    refine Game.advantage_bind_le_nnreal (ProbComp.eval (A.choose n d)) _ _ fun ⟨S, st⟩ => ?_
    exact advantage_bgwRandom_ideal_inner_le P ℓ n d A S st
  have hR : bdheRandomGame P ℓ setup (bdheAdversary P A) n =
      (do
        let d ← setup n
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let t ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let cand ← sampleCand d α t
        let inp : BDHEInput P :=
          ⟨d, bdheG₁Powers P d (ℓ n) α, bdheG₂Powers P d (ℓ n) α,
            P.G₁.encode d (t • P.G₁.generator d), cand⟩
        ProbComp.eval (bdheAdversary P A n inp)) := by
    simp only [bdheRandomGame, bdheRandomExperiment]
    dsimp only [Bind.bind]
    refine congrArg (PMF.bind _) (funext fun d => ?_)
    refine congrArg (PMF.bind _) (funext fun α => ?_)
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    simp only [sampleCand, PMF.bind_map, Function.comp_def]
  simpa [show (4 : ℝ≥0) + 1 = 5 by norm_num] using
    advantage_via_bgwIdeal P ℓ setup A sampleCand n (bgwRandomGame P ℓ setup A n)
      (bdheRandomGame P ℓ setup (bdheAdversary P A) n) 4 h1 hR

/-- Quantitative security reduction for word-level BGW broadcast encryption: any `StaticAdversary P`
advantage between `bgwRealGame` and `bgwRandomGame` is bounded by the `DecisionBDHEHard` advantage
of `bdheAdversary P A` plus `9 / 2 ^ n`. -/
theorem advantage_bgwGame_le (P : PairingGroupFamily) (ℓ : ℕ → ℕ) (hℓ : ∀ n, 1 ≤ ℓ n)
    (setup : ℕ → PMF P.G₀.Desc) (A : StaticAdversary P) (n : ℕ) :
    Game.advantage (bgwRealGame P ℓ setup A n) (bgwRandomGame P ℓ setup A n) ≤
      Game.advantage (bdheRealGame P ℓ setup (bdheAdversary P A) n)
        (bdheRandomGame P ℓ setup (bdheAdversary P A) n) + 9 / 2 ^ n := by
  have h1 := advantage_bgwReal_bdheReal_le P ℓ hℓ setup A n
  have h2 := advantage_bgwRandom_bdheRandom_le P ℓ setup A n
  rw [Game.advantage_comm (bgwRandomGame P ℓ setup A n)] at h2
  calc Game.advantage (bgwRealGame P ℓ setup A n) (bgwRandomGame P ℓ setup A n)
      ≤ Game.advantage (bgwRealGame P ℓ setup A n)
          (bdheRealGame P ℓ setup (bdheAdversary P A) n) +
          Game.advantage (bdheRealGame P ℓ setup (bdheAdversary P A) n)
            (bgwRandomGame P ℓ setup A n) :=
        Game.advantage_triangle _ _ _
    _ ≤ 4 / 2 ^ n + (Game.advantage (bdheRealGame P ℓ setup (bdheAdversary P A) n)
          (bdheRandomGame P ℓ setup (bdheAdversary P A) n) +
          Game.advantage (bdheRandomGame P ℓ setup (bdheAdversary P A) n)
            (bgwRandomGame P ℓ setup A n)) :=
        add_le_add h1 (Game.advantage_triangle _ _ _)
    _ ≤ 4 / 2 ^ n + (Game.advantage (bdheRealGame P ℓ setup (bdheAdversary P A) n)
          (bdheRandomGame P ℓ setup (bdheAdversary P A) n) + 5 / 2 ^ n) :=
        add_le_add le_rfl (add_le_add le_rfl h2)
    _ = Game.advantage (bdheRealGame P ℓ setup (bdheAdversary P A) n)
          (bdheRandomGame P ℓ setup (bdheAdversary P A) n) + 9 / 2 ^ n := by
        ring_nf

/-- Step toward the Boneh–Gentry–Waters static IND-sID-CPA theorem: word-level Boneh–Gentry–Waters
broadcast encryption is asymptotically statically `IND-sID-CPA` secure (`StaticINDCPA P ℓ setup`)
for every polynomially bounded user-count schedule `ℓ` with `1 ≤ ℓ n` under
`DecisionBDHEHard P setup`. -/
theorem DecisionBDHEHard.staticIndCpa {P : PairingGroupFamily} {setup : ℕ → PMF P.G₀.Desc}
    (hbdhe : DecisionBDHEHard P setup) {ℓ : ℕ → ℕ} (hpoly : PolynomiallyBounded ℓ)
    (hℓ : ∀ n, 1 ≤ ℓ n) : StaticINDCPA P ℓ setup := by
  intro A hA
  have hsum : Negligible fun n =>
      Game.advantage (bdheRealGame P ℓ setup (bdheAdversary P A) n)
        (bdheRandomGame P ℓ setup (bdheAdversary P A) n) + 9 / 2 ^ n :=
    (hbdhe ℓ hpoly hℓ (bdheAdversary P A) (isPPT_bdheAdversary P hA)).add
      (negligible_const_div_two_pow 9)
  exact negligible_of_le hsum fun n => advantage_bgwGame_le P ℓ hℓ setup A n

end Cslib.Crypto.BGWBroadcastEnc
