/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Random-Oracle Group Signatures: Core Definitions and Correctness

This module defines a salted random-oracle Group Signature scheme (Bellare-Micciancio-Warinschi
style) over an abstract public-key manager-certificate, trapdoor-opener, and honest-verifier
zero-knowledge (HVZK) unique-challenge membership proof specification `SaltedGroupSigSpec`,
sharing one domain-separated salted random oracle
`H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen -> BitString kLen`:

* **Group manager / issuer**: holds `msk : MSK` (public key `mpk = spec.mpkOf msk`) and issues
  member certificates `cert = spec.issue msk id` for member identities `id : BitString kLen`.
* **Anonymous signing**: using `(mpk, opk)`, `(id, cert)`, and fresh randomness `(r, rho)`,
  computes opener ciphertext `ct = (spec.encHead opk r, id + H(a, .enc opk r))`, first-move
  commitment `com = spec.commit mpk opk id cert r rho`, challenge
  `c = H(a, .sig mpk ct m com)`, and response `z = spec.respond mpk opk id cert r rho ct m c`.
* **Public verification**: `saltedGroupSigVerify` uses only `(mpk, opk, a, H, m, sig)` (no secret
  keys) to check `spec.verifyProof`.
* **Selective opening**: `saltedGroupSigOpen` uses only `(mpk, osk, a, H, m, sig)` (no manager
  key or member keys), checks public verification and header consistency, inverts the header
  `ct.head` of the opener ciphertext `ct` of `sig` via `spec.decHead osk`, and unmasks
  `id = ct.maskedId + H(a, .enc opk r)`.

## Scope: outsider traceability only

The membership-proof relation of `SaltedGroupSigSpec` is random-oracle free, while the signer
identity is carried only by the random-oracle-masked component `ct.maskedId`. Public verification
therefore cannot bind `ct.maskedId` to the certified witness identity, and exact per-`r` HVZK makes
`(ct.head, com, resp)` identity-independent. Consequently a corrupt member holding a valid
certificate can always produce a valid signature whose ciphertext opens to any other identity
(insider framing). Binding identities against corrupt insiders requires a relation-bound
standard-model PKE/KEM for the identity ciphertext (as in Bellare-Micciancio-Warinschi) and is out
of scope here: the traceability experiments of
`CslibFrontier.Crypto.Models.AIROM.SaltedGroupSig.Games` give the adversary the opener secret key
and adaptive signing queries, but no member-corruption oracle. Similarly, signer anonymity is
CPA full-key-exposure anonymity (exposing `msk` and `opk`, with no opening oracle), rather than
BMW03 CCA anonymity with an opening oracle.

## Main definitions

* `Cslib.Crypto.AIROM.OpenerCiphertext`, `Cslib.Crypto.AIROM.OpenerCiphertext.equivProd`,
  `Cslib.Crypto.AIROM.SaltedGroupSig`: opener ciphertext and group signature structures.
* `Cslib.Crypto.AIROM.SaltedGroupSigInput`, `Cslib.Crypto.AIROM.SaltedGroupSigInput.equivSum`,
  `Cslib.Crypto.AIROM.SaltedGroupSigDomain`: domain-separated salted random-oracle input and full
  domain.
* `Cslib.Crypto.AIROM.SaltedGroupSigSpec`: abstract public-key group-manager certificate,
  opener trapdoor, and HVZK unique-challenge proof specification.
* `Cslib.Crypto.AIROM.saltedGroupSigSign`, `Cslib.Crypto.AIROM.saltedGroupSigVerify`,
  `Cslib.Crypto.AIROM.saltedGroupSigOpen`: pure signing, public verification, and selective
  opening maps, with oracle-program counterparts `saltedGroupSigSignM`, `saltedGroupSigVerifyM`,
  `saltedGroupSigOpenM` and the one-point oracle override handler `overrideHandler`.

## Main results

* `Cslib.Crypto.AIROM.saltedGroupSigVerify_sign`: exact public verification correctness.
* `Cslib.Crypto.AIROM.saltedGroupSigOpen_sign`: exact selective opening correctness.
* `Cslib.Crypto.AIROM.saltedGroupSigVerify_of_open_eq_some`,
  `Cslib.Crypto.AIROM.saltedGroupSigOpen_eq_some_iff`,
  `Cslib.Crypto.AIROM.saltedGroupSigOpen_isSome_of_verify`: opener soundness, exact
  characterization, and completeness on surjective headers.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedGroupSigSignM`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedGroupSigVerifyM`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedGroupSigOpenM`,
  `Cslib.Crypto.AIROM.isQueryBounded_overrideHandler`,
  `Cslib.Crypto.AIROM.run_saltedGroupSigSignM`,
  `Cslib.Crypto.AIROM.run_saltedGroupSigVerifyM`,
  `Cslib.Crypto.AIROM.run_saltedGroupSigOpenM`: oracle-program query bounds and evaluation laws.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Structures, Domain, and Group Signature Specification -/

/-- Opener encryption ciphertext `(head, maskedId)` hiding a `kLen`-bit member identity. -/
public structure OpenerCiphertext (CTHead : Type) (kLen : ℕ) where
  /-- Trapdoor header `spec.encHead opk r`. -/
  head : CTHead
  /-- Masked member identity `id + H(a, .enc opk r)` (coordinatewise XOR). -/
  maskedId : BitString kLen

/-- Equivalence between `OpenerCiphertext CTHead kLen` and `CTHead x BitString kLen`. -/
@[expose] public def OpenerCiphertext.equivProd (CTHead : Type) (kLen : ℕ) :
    OpenerCiphertext CTHead kLen ≃ CTHead × BitString kLen where
  toFun ct := (ct.head, ct.maskedId)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance {CTHead : Type} [Fintype CTHead] {kLen : ℕ} :
    Fintype (OpenerCiphertext CTHead kLen) :=
  Fintype.ofEquiv (CTHead × BitString kLen) (OpenerCiphertext.equivProd CTHead kLen).symm

public instance {CTHead : Type} [DecidableEq CTHead] {kLen : ℕ} :
    DecidableEq (OpenerCiphertext CTHead kLen) :=
  (OpenerCiphertext.equivProd CTHead kLen).decidableEq

/-- Salted random-oracle group signature `(ct, com, resp)`. -/
public structure SaltedGroupSig (CTHead Com Resp : Type) (kLen : ℕ) where
  /-- Opener encryption of the signer identity. -/
  ct : OpenerCiphertext CTHead kLen
  /-- First-move commitment of the anonymous membership proof. -/
  com : Com
  /-- Third-move response of the anonymous membership proof. -/
  resp : Resp
  deriving DecidableEq

/-- Domain-separated per-salt oracle input: `.enc opk r` derives the opener encryption pad,
and `.sig mpk ct m com` derives the membership-proof Fiat-Shamir challenge. -/
public inductive SaltedGroupSigInput (OPK Rnd MPK CTHead M Com : Type) (kLen : ℕ) where
  /-- Opener encryption pad query `(opk, r)`. -/
  | enc (opk : OPK) (r : Rnd)
  /-- Membership-proof Fiat-Shamir challenge query `(mpk, ct, m, com)`. -/
  | sig (mpk : MPK) (ct : OpenerCiphertext CTHead kLen) (m : M) (com : Com)
  deriving DecidableEq

/-- Equivalence between `SaltedGroupSigInput` and the explicit sum type. -/
@[expose] public def SaltedGroupSigInput.equivSum (OPK Rnd MPK CTHead M Com : Type) (kLen : ℕ) :
    SaltedGroupSigInput OPK Rnd MPK CTHead M Com kLen ≃
      (OPK × Rnd) ⊕ (MPK × OpenerCiphertext CTHead kLen × M × Com) where
  toFun
    | .enc opk r => .inl (opk, r)
    | .sig mpk ct m com => .inr (mpk, ct, m, com)
  invFun
    | .inl (opk, r) => .enc opk r
    | .inr (mpk, ct, m, com) => .sig mpk ct m com
  left_inv
    | .enc _ _ => rfl
    | .sig _ _ _ _ => rfl
  right_inv
    | .inl (_, _) => rfl
    | .inr (_, _, _, _) => rfl

public instance {OPK Rnd MPK CTHead M Com : Type} {kLen : ℕ}
    [Fintype OPK] [Fintype Rnd] [Fintype MPK] [Fintype CTHead] [Fintype M] [Fintype Com] :
    Fintype (SaltedGroupSigInput OPK Rnd MPK CTHead M Com kLen) :=
  Fintype.ofEquiv _ (SaltedGroupSigInput.equivSum OPK Rnd MPK CTHead M Com kLen).symm

/-- Full domain `Salt x SaltedGroupSigInput` of the salted group signature random oracle. -/
public abbrev SaltedGroupSigDomain (Salt OPK Rnd MPK CTHead M Com : Type) (kLen : ℕ) : Type :=
  Salt × SaltedGroupSigInput OPK Rnd MPK CTHead M Com kLen

/-- Abstract public-key group-signature specification combining:
1. Group-manager certificate issuance `(mpkOf, issue, verifyCert)`,
2. Group-opener trapdoor header `(opkOf, encHead, decHead)`, and
3. An HVZK, unique-challenge three-move anonymous membership proof
   `(commit, respond, verifyProof, simProof)`. -/
public structure SaltedGroupSigSpec
    (MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp : Type) (kLen : ℕ) where
  /-- Public group-manager key derived from manager secret key `msk`. -/
  mpkOf : MSK → MPK
  /-- Group-manager certificate issuance for member identity `id`. -/
  issue : MSK → BitString kLen → Cert
  /-- Public certificate validity predicate under `mpk`. -/
  verifyCert : MPK → BitString kLen → Cert → Bool
  /-- Manager-issued certificates always pass `verifyCert`. -/
  issue_valid : ∀ (msk : MSK) (id : BitString kLen),
    verifyCert (mpkOf msk) id (issue msk id) = true
  /-- Public opener key derived from opener secret key `osk`. -/
  opkOf : OSK → OPK
  /-- Opener encryption header map `encHead opk r`. -/
  encHead : OPK → Rnd → CTHead
  /-- Opener trapdoor header inversion `decHead osk head`. -/
  decHead : OSK → CTHead → Rnd
  /-- Opener trapdoor inversion recovers `r` from `encHead (opkOf osk) r`. -/
  decHead_encHead : ∀ (osk : OSK) (r : Rnd), decHead osk (encHead (opkOf osk) r) = r
  /-- First-move commitment of the anonymous membership proof. -/
  commit : MPK → OPK → BitString kLen → Cert → Rnd → ComRnd → Com
  /-- Third-move response of the anonymous membership proof. -/
  respond : MPK → OPK → BitString kLen → Cert → Rnd → ComRnd →
    OpenerCiphertext CTHead kLen → M → BitString kLen → Resp
  /-- Public verification of the membership proof against challenge `c` (no secret keys). -/
  verifyProof : MPK → OPK → OpenerCiphertext CTHead kLen → M → Com → BitString kLen → Resp → Bool
  /-- Honest proofs from valid certificates and matching headers always verify. -/
  complete : ∀ (mpk : MPK) (opk : OPK) (id : BitString kLen) (cert : Cert)
    (r : Rnd) (rho : ComRnd) (ct : OpenerCiphertext CTHead kLen) (m : M) (c : BitString kLen),
    verifyCert mpk id cert = true → ct.head = encHead opk r →
    verifyProof mpk opk ct m (commit mpk opk id cert r rho) c
      (respond mpk opk id cert r rho ct m c) = true
  /-- Unique-challenge soundness: at most one challenge `c` verifies a fixed transcript. -/
  uniqueChal : ∀ (mpk : MPK) (opk : OPK) (ct : OpenerCiphertext CTHead kLen) (m : M)
    (com : Com) (c₁ c₂ : BitString kLen) (z : Resp),
    verifyProof mpk opk ct m com c₁ z = true →
    verifyProof mpk opk ct m com c₂ z = true → c₁ = c₂
  /-- HVZK proof simulator depending only on public `(mpk, opk, ct, m, c)`. -/
  simProof : MPK → OPK → OpenerCiphertext CTHead kLen → M → BitString kLen → ProbComp (Com × Resp)
  /-- Exact HVZK: honest `(commit, respond)` under uniform `rho` matches `simProof`. -/
  hvzk : ∀ [Fintype ComRnd] [Nonempty ComRnd] (mpk : MPK) (opk : OPK) (id : BitString kLen)
    (cert : Cert)
    (r : Rnd) (ct : OpenerCiphertext CTHead kLen) (m : M) (c : BitString kLen),
    verifyCert mpk id cert = true → ct.head = encHead opk r →
    ProbComp.eval ((fun rho => (commit mpk opk id cert r rho,
      respond mpk opk id cert r rho ct m c)) <$> ($ᵗ ComRnd)) =
      ProbComp.eval (simProof mpk opk ct m c)

/-! ### Pure Algorithms and Exact Verification / Opening Correctness -/

section PureAlgorithms

variable {Salt MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp : Type} {kLen : ℕ}

/-- Anonymous group signing by member `id` with manager-issued certificate `cert` and explicit
randomness `(r, rho)`. -/
@[expose] public def saltedGroupSigSign
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (opk : OPK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (id : BitString kLen) (cert : Cert) (r : Rnd) (rho : ComRnd) (m : M) :
    SaltedGroupSig CTHead Com Resp kLen :=
  let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, id + H (a, .enc opk r)⟩
  let com := spec.commit mpk opk id cert r rho
  let c := H (a, .sig mpk ct m com)
  ⟨ct, com, spec.respond mpk opk id cert r rho ct m c⟩

/-- Public group signature verification using only `(mpk, opk, a, H, m, sig)` (no secret keys). -/
@[expose] public def saltedGroupSigVerify
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (opk : OPK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen) : Bool :=
  spec.verifyProof mpk opk sig.ct m sig.com (H (a, .sig mpk sig.ct m sig.com)) sig.resp

/-- Selective opening by the group opener using `(mpk, osk, a, H, m, sig)`: verifies `sig`, checks
trapdoor header consistency, and recovers the signer identity. -/
@[expose] public def saltedGroupSigOpen [DecidableEq CTHead]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (osk : OSK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen) : Option (BitString kLen) :=
  let opk := spec.opkOf osk
  if saltedGroupSigVerify spec mpk opk a H m sig then
    let ct := sig.ct
    let r := spec.decHead osk ct.head
    if spec.encHead opk r = ct.head then
      some (ct.maskedId + H (a, .enc opk r))
    else none
  else none

/-- **Exact verification correctness.** Any signature honestly produced using a manager-issued
certificate `spec.issue msk id` always passes public verification. -/
@[simp] public theorem saltedGroupSigVerify_sign
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (msk : MSK) (opk : OPK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (id : BitString kLen) (r : Rnd) (rho : ComRnd) (m : M) :
    saltedGroupSigVerify spec (spec.mpkOf msk) opk a H m
      (saltedGroupSigSign spec (spec.mpkOf msk) opk a H id (spec.issue msk id) r rho m) =
      true :=
  spec.complete (spec.mpkOf msk) opk id (spec.issue msk id) r rho _ m _
    (spec.issue_valid msk id) rfl

/-- **Exact opening correctness.** Selective opening of an honest signature always recovers the
exact signing member `some id`. -/
@[simp] public theorem saltedGroupSigOpen_sign [DecidableEq CTHead]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (msk : MSK) (osk : OSK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (id : BitString kLen) (r : Rnd) (rho : ComRnd) (m : M) :
    saltedGroupSigOpen spec (spec.mpkOf msk) osk a H m
      (saltedGroupSigSign spec (spec.mpkOf msk) (spec.opkOf osk) a H id (spec.issue msk id)
        r rho m) = some id := by
  dsimp only [saltedGroupSigOpen]
  rw [saltedGroupSigVerify_sign]
  simp [saltedGroupSigSign, spec.decHead_encHead, BitString.add_cancel_right]

/-- **Opener soundness.** Whenever selective opening attributes a signature to `some id`, the
signature passes public verification. -/
public theorem saltedGroupSigVerify_of_open_eq_some [DecidableEq CTHead]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (osk : OSK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen) {id : BitString kLen}
    (h : saltedGroupSigOpen spec mpk osk a H m sig = some id) :
    saltedGroupSigVerify spec mpk (spec.opkOf osk) a H m sig = true := by
  unfold saltedGroupSigOpen at h
  cases hv : saltedGroupSigVerify spec mpk (spec.opkOf osk) a H m sig with
  | true => rfl
  | false => simp [hv] at h

/-- **Exact opening characterization.** `saltedGroupSigOpen` returns `some id` on a signature
`⟨ct, com, resp⟩` iff public verification holds, the header `ct.head` is in the image of
`encHead (opkOf osk)`, and unmasking yields `id`. -/
public theorem saltedGroupSigOpen_eq_some_iff [DecidableEq CTHead]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (osk : OSK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (m : M) (ct : OpenerCiphertext CTHead kLen) (com : Com) (resp : Resp) (id : BitString kLen) :
    saltedGroupSigOpen spec mpk osk a H m ⟨ct, com, resp⟩ = some id ↔
      saltedGroupSigVerify spec mpk (spec.opkOf osk) a H m ⟨ct, com, resp⟩ = true ∧
      spec.encHead (spec.opkOf osk) (spec.decHead osk ct.head) = ct.head ∧
      ct.maskedId + H (a, .enc (spec.opkOf osk) (spec.decHead osk ct.head)) = id := by
  unfold saltedGroupSigOpen
  by_cases hv : saltedGroupSigVerify spec mpk (spec.opkOf osk) a H m ⟨ct, com, resp⟩ = true
  · by_cases hh : spec.encHead (spec.opkOf osk) (spec.decHead osk ct.head) = ct.head
    · simp [hv, hh]
    · simp [hv, hh]
  · simp [hv]

/-- **Opener completeness on surjective headers.** Whenever `decHead osk` is a right inverse of
`encHead (opkOf osk)`, every publicly valid signature opens cleanly to some member identity. -/
public theorem saltedGroupSigOpen_isSome_of_verify [DecidableEq CTHead]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (osk : OSK) (a : Salt)
    (hsurj : ∀ h : CTHead, spec.encHead (spec.opkOf osk) (spec.decHead osk h) = h)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen)
    (hv : saltedGroupSigVerify spec mpk (spec.opkOf osk) a H m sig = true) :
    (saltedGroupSigOpen spec mpk osk a H m sig).isSome = true := by
  simp [saltedGroupSigOpen, hv, hsurj]

/-! ### Oracle-Program Implementations and One-Point Override Handler -/

/-- Two-query oracle implementation of anonymous group signing. -/
@[expose] public noncomputable def saltedGroupSigSignM
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (opk : OPK) (a : Salt) (id : BitString kLen) (cert : Cert)
    (r : Rnd) (rho : ComRnd) (m : M) :
    ProbOracleComp (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen =>
      BitString kLen) (SaltedGroupSig CTHead Com Resp kLen) := do
  let pad ← ProbOracleComp.query (a, .enc opk r)
  let ct : OpenerCiphertext CTHead kLen := ⟨spec.encHead opk r, id + pad⟩
  let com := spec.commit mpk opk id cert r rho
  let c ← ProbOracleComp.query (a, .sig mpk ct m com)
  return ⟨ct, com, spec.respond mpk opk id cert r rho ct m c⟩

/-- One-query oracle implementation of public group verification. -/
@[expose] public noncomputable def saltedGroupSigVerifyM
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (opk : OPK) (a : Salt) (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen) :
    ProbOracleComp (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen =>
      BitString kLen) Bool := do
  let c ← ProbOracleComp.query (a, .sig mpk sig.ct m sig.com)
  return spec.verifyProof mpk opk sig.ct m sig.com c sig.resp

/-- Two-query oracle implementation of selective opening. -/
@[expose] public noncomputable def saltedGroupSigOpenM [DecidableEq CTHead]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (osk : OSK) (a : Salt) (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen) :
    ProbOracleComp (fun _ : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen =>
      BitString kLen) (Option (BitString kLen)) := do
  let opk := spec.opkOf osk
  let ok ← saltedGroupSigVerifyM spec mpk opk a m sig
  if ok then
    let ct := sig.ct
    let r := spec.decHead osk ct.head
    if spec.encHead opk r = ct.head then
      let pad ← ProbOracleComp.query (a, .enc opk r)
      return some (ct.maskedId + pad)
    else return none
  else return none

/-- `saltedGroupSigSignM` makes at most two random-oracle queries. -/
public theorem isQueryBounded_saltedGroupSigSignM
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (opk : OPK) (a : Salt) (id : BitString kLen) (cert : Cert)
    (r : Rnd) (rho : ComRnd) (m : M) :
    (saltedGroupSigSignM spec mpk opk a id cert r rho m).IsQueryBounded 2 := by
  unfold saltedGroupSigSignM
  exact ((IsQueryBounded.query _).bind fun _ =>
    (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `saltedGroupSigVerifyM` makes at most one random-oracle query. -/
public theorem isQueryBounded_saltedGroupSigVerifyM
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (opk : OPK) (a : Salt) (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen) :
    (saltedGroupSigVerifyM spec mpk opk a m sig).IsQueryBounded 1 := by
  unfold saltedGroupSigVerifyM
  exact ((IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- `saltedGroupSigOpenM` makes at most two random-oracle queries. -/
public theorem isQueryBounded_saltedGroupSigOpenM [DecidableEq CTHead]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (osk : OSK) (a : Salt) (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen) :
    (saltedGroupSigOpenM spec mpk osk a m sig).IsQueryBounded 2 := by
  rcases sig with ⟨ct, com, resp⟩
  unfold saltedGroupSigOpenM
  refine ((isQueryBounded_saltedGroupSigVerifyM spec mpk (spec.opkOf osk) a m
    ⟨ct, com, resp⟩).bind (m := 1) fun ok => ?_).mono (by omega)
  cases ok with
  | false => exact OracleComp.IsCostBounded.pure none 1
  | true =>
    dsimp only
    by_cases hh : spec.encHead (spec.opkOf osk) (spec.decHead osk ct.head) = ct.head
    · simp only [hh, ↓reduceIte]
      exact (IsQueryBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    · simp only [hh, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure none 1

/-- Running `saltedGroupSigSignM` against `H` agrees with `saltedGroupSigSign`. -/
@[simp] public theorem run_saltedGroupSigSignM
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (opk : OPK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (id : BitString kLen) (cert : Cert) (r : Rnd) (rho : ComRnd) (m : M) :
    (saltedGroupSigSignM spec mpk opk a id cert r rho m).run (fun x => pure (H x)) =
      pure (saltedGroupSigSign spec mpk opk a H id cert r rho m) := by
  simp [saltedGroupSigSignM, saltedGroupSigSign]

/-- Running `saltedGroupSigVerifyM` against `H` agrees with `saltedGroupSigVerify`. -/
@[simp] public theorem run_saltedGroupSigVerifyM
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (opk : OPK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen) :
    (saltedGroupSigVerifyM spec mpk opk a m sig).run (fun x => pure (H x)) =
      pure (saltedGroupSigVerify spec mpk opk a H m sig) := by
  simp [saltedGroupSigVerifyM, saltedGroupSigVerify]

/-- Running `saltedGroupSigOpenM` against `H` agrees with `saltedGroupSigOpen`. -/
@[simp] public theorem run_saltedGroupSigOpenM [DecidableEq CTHead]
    (spec : SaltedGroupSigSpec MPK MSK OPK OSK Cert Rnd CTHead M ComRnd Com Resp kLen)
    (mpk : MPK) (osk : OSK) (a : Salt)
    (H : SaltedGroupSigDomain Salt OPK Rnd MPK CTHead M Com kLen → BitString kLen)
    (m : M) (sig : SaltedGroupSig CTHead Com Resp kLen) :
    (saltedGroupSigOpenM spec mpk osk a m sig).run (fun x => pure (H x)) =
      pure (saltedGroupSigOpen spec mpk osk a H m sig) := by
  rcases sig with ⟨ct, com, resp⟩
  simp only [saltedGroupSigOpenM, saltedGroupSigOpen, run_bind, run_saltedGroupSigVerifyM,
    pure_bind]
  cases saltedGroupSigVerify spec mpk (spec.opkOf osk) a H m ⟨ct, com, resp⟩ with
  | false => simp
  | true =>
    by_cases hh : spec.encHead (spec.opkOf osk) (spec.decHead osk ct.head) = ct.head
    · simp [hh]
    · simp [hh]

end PureAlgorithms

/-- Stateless one-point oracle override handler returning `val` on `target` and forwarding all other
queries unchanged. -/
@[expose] public def overrideHandler {Q R : Type} [DecidableEq Q] (target : Q) (val : R) :
    Q → ProbOracleComp (fun _ : Q => R) R :=
  fun q => if q = target then pure val else ProbOracleComp.query q

/-- `overrideHandler target val` makes at most one outer oracle query per call. -/
public theorem isQueryBounded_overrideHandler {Q R : Type} [DecidableEq Q] (target : Q) (val : R)
    (q : Q) : (overrideHandler target val q).IsQueryBounded 1 := by
  unfold overrideHandler
  by_cases h : q = target
  · simp only [h, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure val 1
  · simp only [h, ↓reduceIte]
    exact IsQueryBounded.query q

end Cslib.Crypto.AIROM
