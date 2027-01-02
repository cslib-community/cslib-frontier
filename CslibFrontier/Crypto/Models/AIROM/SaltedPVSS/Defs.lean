/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.PVSS.Concrete

/-!
# Salted Random-Oracle PVSS: Domain, Scheme, Completeness, and Fork Extraction

Core definitions, completeness, and algebraic special-soundness extraction for salted
random-oracle Schoenmakers `(t + 1)`-out-of-`n` Publicly Verifiable Secret Sharing (PVSS) over a
prime-order `ZMod q`-module `(G, g, h)`.

Building directly on `Cslib.Crypto.Protocols.SecretSharing.PVSS`:

* **Dealing (`saltedPvssDeal`, `saltedPvssVerifyOn`, `saltedPvssVerify`)**: given public salt `a`,
  generators `(g, h)`, participant public keys `pk`, and sharing polynomial `f` of degree
  `<= setup.shamir.threshold`, the dealer publishes `d = PVSS.deal setup pk r secret` together with
  a parallel salted Fiat-Shamir Chaum-Pedersen DLEQ proof `pi = (t, z)` using challenge
  `c = H (dealOracleInput a pk d t)`.
* **Decryption and Reconstruction (`saltedPvssDecrypt`, `saltedPvssVerifyDec`,
  `saltedPvssReconstruct`)**: each party `i` decrypts `S_i = sk_i^(-1) * Y_i` and attaches a salted
  Chaum-Pedersen DLEQ proof using challenge `c = H (decOracleInput t a pk Y_i S_i t_dec)`; any
  authorized coalition `s` (`setup.shamir.threshold + 1 <= s.card`) reconstructs `secret * h` via
  `PVSS.reconstructShares`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSDealInput`,
  `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSDecInput`,
  `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSDomain`: domain-separated salted random-oracle input
  types for parallel dealing proofs and per-share decryption proofs.
* `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSDealProof`,
  `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSDecProof`: non-interactive proof containers.
* `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssDeal`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyOn`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerify`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssDecrypt`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyDec`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssReconstruct`: PVSS scheme algorithms.

## Main results

* `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyOn_deal`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerify_deal`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyDec_decrypt`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssReconstruct_deal`: exact dealing verification,
  decryption verification, and Lagrange reconstruction completeness.
* `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyOn_fork_extract`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssVerifyDec_fork_extract`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssReconstruct_of_forks`: algebraic special-soundness
  extraction and end-to-end verified reconstruction from accepting forks.
-/

namespace Cslib.Crypto.AIROM.SaltedPVSS

open Cslib.Crypto.Protocols.SecretSharing

/-! ### Random-Oracle Domain and Proof Containers -/

/-- Unsalted oracle input for parallel dealing Chaum-Pedersen proofs. -/
public structure SaltedPVSSDealInput (Party G : Type) (t : ℕ) where
  /-- Participant public keys `pk_i`. -/
  pk : Party → G
  /-- Dealer polynomial commitments `C_j`. -/
  commit : Fin (t + 1) → G
  /-- Encrypted shares `Y_i`. -/
  encShare : Party → G
  /-- First-round Chaum-Pedersen commitment pairs `(t1_i, t2_i)`. -/
  proofCommit : Party → G × G

public instance instDecidableEqSaltedPVSSDealInput {Party G : Type} {t : ℕ}
    [Fintype Party] [DecidableEq G] : DecidableEq (SaltedPVSSDealInput Party G t) :=
  fun x y => by
    letI : DecidableEq (Party → G) := Fintype.decidablePiFintype
    letI : DecidableEq (Fin (t + 1) → G) := Fintype.decidablePiFintype
    letI : DecidableEq (Party → G × G) := Fintype.decidablePiFintype
    exact decidable_of_iff
      (x.pk = y.pk ∧ x.commit = y.commit ∧ x.encShare = y.encShare ∧ x.proofCommit = y.proofCommit)
      (by
        cases x
        cases y
        simp)

public noncomputable instance instFintypeSaltedPVSSDealInput {Party G : Type} {t : ℕ}
    [Fintype Party] [DecidableEq Party] [Fintype G] : Fintype (SaltedPVSSDealInput Party G t) :=
  Fintype.ofEquiv ((Party → G) × (Fin (t + 1) → G) × (Party → G) × (Party → G × G))
    { toFun := fun | (pk, commit, encShare, proofCommit) => ⟨pk, commit, encShare, proofCommit⟩
      invFun := fun x => (x.pk, x.commit, x.encShare, x.proofCommit)
      left_inv := fun | (_, _, _, _) => rfl
      right_inv := fun _ => rfl }

/-- Unsalted oracle input for per-party decryption Chaum-Pedersen proofs. -/
public structure SaltedPVSSDecInput (G : Type) where
  /-- Participant public key `pk`. -/
  pk : G
  /-- Encrypted share `Y`. -/
  encShare : G
  /-- Candidate decrypted share `S`. -/
  decShare : G
  /-- First-round Chaum-Pedersen commitment pair `(t1, t2)`. -/
  proofCommit : G × G
  deriving DecidableEq

public noncomputable instance instFintypeSaltedPVSSDecInput {G : Type} [Fintype G] :
    Fintype (SaltedPVSSDecInput G) :=
  Fintype.ofEquiv (G × G × G × (G × G))
    { toFun := fun | (pk, encShare, decShare, proofCommit) => ⟨pk, encShare, decShare, proofCommit⟩
      invFun := fun x => (x.pk, x.encShare, x.decShare, x.proofCommit)
      left_inv := fun | (_, _, _, _) => rfl
      right_inv := fun _ => rfl }

/-- Domain-separated salted random-oracle domain for Schoenmakers PVSS:
`Sum.inl` handles parallel dealing proofs and `Sum.inr` handles decryption proofs. -/
public abbrev SaltedPVSSDomain (Salt Party G : Type) (t : ℕ) : Type :=
  Salt × (SaltedPVSSDealInput Party G t ⊕ SaltedPVSSDecInput G)

/-- Non-interactive parallel Chaum-Pedersen proof attached to a PVSS dealing. -/
public structure SaltedPVSSDealProof (Party G : Type) (q : ℕ) where
  /-- First-round Chaum-Pedersen commitment pair `(w_i * g, w_i * pk_i)` per party. -/
  commit : Party → G × G
  /-- Prover response `w_i + c * f(x_i)` per party. -/
  response : Party → ZMod q

/-- Non-interactive Chaum-Pedersen proof attached to a party's decrypted share. -/
public structure SaltedPVSSDecProof (G : Type) (q : ℕ) where
  /-- First-round Chaum-Pedersen commitment pair `(w * h, w * decShare)`. -/
  commit : G × G
  /-- Prover response `w + c * sk`. -/
  response : ZMod q

/-- Oracle query point for a parallel dealing proof under salt `a`, public keys `pk`, dealing `d`,
and proof commitments `proofCommit`. -/
@[expose] public def dealOracleInput {q : ℕ} {Salt Party G : Type}
    [Fintype Party] [AddCommMonoid G] [Module (ZMod q) G]
    {setup : PVSS.Setup q Party G} (a : Salt) (pk : Party → G) (d : PVSS.Dealing setup)
    (proofCommit : Party → G × G) : SaltedPVSSDomain Salt Party G setup.shamir.threshold :=
  (a, Sum.inl ⟨pk, d.commit, d.encShare, proofCommit⟩)

/-- Oracle query point for a decryption proof under salt `a`, public key `pk`, encrypted share
`encShare`, decrypted share `decShare`, and proof commitment `proofCommit`. -/
@[expose] public def decOracleInput {Salt Party G : Type} (t : ℕ) (a : Salt)
    (pk encShare decShare : G) (proofCommit : G × G) : SaltedPVSSDomain Salt Party G t :=
  (a, Sum.inr ⟨pk, encShare, decShare, proofCommit⟩)

/-! ### Salted PVSS Scheme Algorithms, Completeness, and Special-Soundness Extraction -/

section Scheme

variable {q : ℕ} [Fact q.Prime] {Salt Party G : Type}
  [Fintype Party] [AddCommGroup G] [Module (ZMod q) G]

/-- Honest salted PVSS distribution: computes `d = PVSS.deal setup pk r secret` and attaches the
parallel salted Fiat-Shamir Chaum-Pedersen proof using nonces `w : Party -> ZMod q`. -/
@[expose] public def saltedPvssDeal (setup : PVSS.Setup q Party G) (pk : Party → G)
    (a : Salt) (H : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (r : Shamir.Randomness setup.shamir) (secret : ZMod q) (w : Party → ZMod q) :
    PVSS.Dealing setup × SaltedPVSSDealProof Party G q :=
  let d := PVSS.deal setup pk r secret
  let t : Party → G × G := fun i => (w i • setup.g, w i • pk i)
  let c := H (dealOracleInput a pk d t)
  let z : Party → ZMod q := fun i =>
    w i + c * PVSS.evalPoly setup.shamir (PVSS.polyVec setup.shamir r secret) i
  (d, ⟨t, z⟩)

/-- Public verification of a salted PVSS dealing and proof over a subset `s : Finset Party`. -/
@[expose] public def saltedPvssVerifyOn [DecidableEq G] (setup : PVSS.Setup q Party G)
    (pk : Party → G) (s : Finset Party) (a : Salt)
    (H : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (d : PVSS.Dealing setup) (π : SaltedPVSSDealProof Party G q) : Bool :=
  let c := H (dealOracleInput a pk d π.commit)
  decide (∀ i ∈ s,
    PVSS.dealCheck (Function.Embedding.refl (ZMod q)) setup pk d i
      ⟨π.commit i, c, π.response i⟩ = true)

/-- Public verification of a salted PVSS dealing and proof across all parties. -/
@[expose] public def saltedPvssVerify [DecidableEq G] (setup : PVSS.Setup q Party G)
    (pk : Party → G) (a : Salt)
    (H : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (d : PVSS.Dealing setup) (π : SaltedPVSSDealProof Party G q) : Bool :=
  saltedPvssVerifyOn setup pk Finset.univ a H d π

/-- Honest salted PVSS share decryption: outputs `(sk^(-1) * encShare, proof)` with salted
Chaum-Pedersen DLEQ proof using nonce `w : ZMod q`. -/
@[expose] public def saltedPvssDecrypt (setup : PVSS.Setup q Party G) (sk : ZMod q)
    (pk encShare : G) (a : Salt)
    (H : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q) (w : ZMod q) :
    G × SaltedPVSSDecProof G q :=
  let decShare := PVSS.decryptShare sk encShare
  let t : G × G := (w • setup.h, w • decShare)
  let c := H (decOracleInput setup.shamir.threshold a pk encShare decShare t)
  (decShare, ⟨t, w + c * sk⟩)

/-- Public verification of a party's decrypted share and salted Chaum-Pedersen DLEQ proof. -/
@[expose] public def saltedPvssVerifyDec [DecidableEq G] (setup : PVSS.Setup q Party G)
    (pk encShare : G) (a : Salt)
    (H : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (decShare : G) (π : SaltedPVSSDecProof G q) : Bool :=
  let c := H (decOracleInput setup.shamir.threshold a pk encShare decShare π.commit)
  PVSS.decryptCheck (Function.Embedding.refl (ZMod q)) setup pk encShare decShare
    ⟨π.commit, c, π.response⟩

/-- Lagrange reconstruction of `secret * setup.h` from decrypted shares over `s`. -/
@[expose] public def saltedPvssReconstruct [DecidableEq Party] (setup : PVSS.Setup q Party G)
    (s : Finset Party) (S : Party → G) : G :=
  PVSS.reconstructShares setup s S

/-- **Dealing Verification Completeness (subset form).** Honest salted PVSS dealings verify on
every subset `s : Finset Party`. -/
@[simp] public theorem saltedPvssVerifyOn_deal [DecidableEq G] (setup : PVSS.Setup q Party G)
    (pk : Party → G) (s : Finset Party) (a : Salt)
    (H : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (r : Shamir.Randomness setup.shamir) (secret : ZMod q) (w : Party → ZMod q) :
    let res := saltedPvssDeal setup pk a H r secret w
    saltedPvssVerifyOn setup pk s a H res.1 res.2 = true := by
  intro res
  simp only [saltedPvssVerifyOn, decide_eq_true_eq]
  intro i _
  have hrel := PVSS.deal_dleq_relation setup pk r secret i
  simp only [res, saltedPvssDeal, PVSS.dealCheck, PVSS.dleqCheck, PVSS.dealStatement,
    Function.Embedding.refl_apply, decide_eq_true_eq, add_smul, mul_smul, hrel.1, hrel.2,
    and_self]

/-- **Dealing Verification Completeness.** Honest salted PVSS dealings verify across all parties. -/
@[simp] public theorem saltedPvssVerify_deal [DecidableEq G] (setup : PVSS.Setup q Party G)
    (pk : Party → G) (a : Salt)
    (H : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (r : Shamir.Randomness setup.shamir) (secret : ZMod q) (w : Party → ZMod q) :
    let res := saltedPvssDeal setup pk a H r secret w
    saltedPvssVerify setup pk a H res.1 res.2 = true :=
  saltedPvssVerifyOn_deal setup pk Finset.univ a H r secret w

/-- **Decryption Verification Completeness.** Honest share decryptions under `sk != 0` with
`pk = sk * setup.h` always verify. -/
public theorem saltedPvssVerifyDec_decrypt [DecidableEq G] (setup : PVSS.Setup q Party G)
    {sk : ZMod q} (hsk : sk ≠ 0) (pk encShare : G) (hpk : pk = sk • setup.h) (a : Salt)
    (H : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q) (w : ZMod q) :
    let res := saltedPvssDecrypt setup sk pk encShare a H w
    saltedPvssVerifyDec setup pk encShare a H res.1 res.2 = true := by
  intro res
  have hskS : sk • PVSS.decryptShare sk encShare = encShare := by
    simp [PVSS.decryptShare, smul_smul, mul_inv_cancel₀ hsk]
  simp only [res, saltedPvssDecrypt, saltedPvssVerifyDec, PVSS.decryptCheck, PVSS.dleqCheck,
    PVSS.decryptStatement, Function.Embedding.refl_apply, decide_eq_true_eq, add_smul, mul_smul,
    ← hpk, hskS, and_self]

/-- **Reconstruction Completeness.** Honestly decrypting any authorized `s`-subset of shares from
`saltedPvssDeal` and running `saltedPvssReconstruct` recovers the exact secret `secret * setup.h`.
-/
public theorem saltedPvssReconstruct_deal [DecidableEq Party] (setup : PVSS.Setup q Party G)
    (sk : Party → ZMod q) (pk : Party → G) (a : Salt)
    (H : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (r : Shamir.Randomness setup.shamir) (secret : ZMod q) (w wDec : Party → ZMod q)
    {s : Finset Party} (hs : Shamir.authorized setup.shamir s)
    (hsk : ∀ i ∈ s, sk i ≠ 0) (hpk : ∀ i ∈ s, pk i = sk i • setup.h) :
    let d := (saltedPvssDeal setup pk a H r secret w).1
    saltedPvssReconstruct setup s
      (fun i => (saltedPvssDecrypt setup (sk i) (pk i) (d.encShare i) a H (wDec i)).1) =
      secret • setup.h := by
  intro d
  refine PVSS.reconstruct_eq_secret_smul setup r secret hs fun i hi => ?_
  simp only [d, saltedPvssDeal, saltedPvssDecrypt, PVSS.deal, PVSS.dealEncShares,
    PVSS.decryptShare, hpk i hi, smul_smul]
  rw [← mul_assoc, mul_comm (sk i)⁻¹, mul_assoc, inv_mul_cancel₀ (hsk i hi), mul_one]

/-- **Special-Soundness Extraction for Salted Dealing Proofs.** From two accepting salted dealing
proofs sharing first-round commitment `t` under oracles `H1`, `H2` assigning distinct challenges,
Vandermonde inversion over any authorized set `s` extracts a unique degree-`<= threshold`
coefficient vector `f` explaining all commitments `d.commit j = f j * setup.g` and every encrypted
share `d.encShare i = evalPoly setup.shamir f i * pk i` for `i in s`. -/
public theorem saltedPvssVerifyOn_fork_extract [DecidableEq G] (setup : PVSS.Setup q Party G)
    (hg : setup.g ≠ 0) (pk : Party → G) {s : Finset Party}
    (hs : Shamir.authorized setup.shamir s) (a : Salt)
    (H₁ H₂ : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (d : PVSS.Dealing setup) (t : Party → G × G) (z₁ z₂ : Party → ZMod q)
    (hne : H₁ (dealOracleInput a pk d t) ≠ H₂ (dealOracleInput a pk d t))
    (h₁ : saltedPvssVerifyOn setup pk s a H₁ d ⟨t, z₁⟩ = true)
    (h₂ : saltedPvssVerifyOn setup pk s a H₂ d ⟨t, z₂⟩ = true) :
    ∃! f : Fin (setup.shamir.threshold + 1) → ZMod q,
      (∀ j, d.commit j = f j • setup.g) ∧
      (∀ i ∈ s, d.encShare i = PVSS.evalPoly setup.shamir f i • pk i) := by
  let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
  simp only [saltedPvssVerifyOn, decide_eq_true_eq] at h₁ h₂
  let forks : s → PVSS.DleqFork G (ZMod q) q := fun i =>
    ⟨t i.val, H₁ (dealOracleInput a pk d t), z₁ i.val,
      H₂ (dealOracleInput a pk d t), z₂ i.val, hne⟩
  have hforks : ∀ i : s,
      PVSS.DleqFork.AcceptsOn (Function.Embedding.refl (ZMod q)) setup.g
        (PVSS.dealStatement setup pk d i.val) (forks i) := fun i =>
    ⟨(PVSS.dealCheck_eq_accepts _ setup pk d i.val _).mp (h₁ i.val i.property),
     (PVSS.dealCheck_eq_accepts _ setup pk d i.val _).mp (h₂ i.val i.property)⟩
  obtain ⟨f, hfc, hfe⟩ := PVSS.extract_poly_of_dleq (Function.Embedding.refl (ZMod q))
    setup pk d hs forks hforks
  exact ⟨f, ⟨hfc, hfe hg⟩, fun f' hf' =>
    PVSS.extract_poly_unique_of_ne_zero setup hg d hf'.1 hfc⟩

/-- **Special-Soundness Extraction for Salted Decryption Proofs.** From two accepting salted
decryption proofs sharing commitment `t` under oracles `H1`, `H2` assigning distinct challenges,
when `pk != 0` and `encShare = beta * pk`, the decrypted share equals `beta * setup.h`. -/
public theorem saltedPvssVerifyDec_fork_extract [DecidableEq G] (setup : PVSS.Setup q Party G)
    {pk : G} (hpk : pk ≠ 0) (β : ZMod q) (encShare decShare : G) (henc : encShare = β • pk)
    (a : Salt) (H₁ H₂ : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (t : G × G) (z₁ z₂ : ZMod q)
    (hne : H₁ (decOracleInput setup.shamir.threshold a pk encShare decShare t) ≠
      H₂ (decOracleInput setup.shamir.threshold a pk encShare decShare t))
    (h₁ : saltedPvssVerifyDec setup pk encShare a H₁ decShare ⟨t, z₁⟩ = true)
    (h₂ : saltedPvssVerifyDec setup pk encShare a H₂ decShare ⟨t, z₂⟩ = true) :
    decShare = β • setup.h := by
  let : NeZero q := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hfork : PVSS.DleqFork.AcceptsOn (Function.Embedding.refl (ZMod q)) setup.h
      (PVSS.decryptStatement pk encShare decShare)
      ⟨t, H₁ (decOracleInput setup.shamir.threshold a pk encShare decShare t), z₁,
        H₂ (decOracleInput setup.shamir.threshold a pk encShare decShare t), z₂, hne⟩ :=
    ⟨(PVSS.decryptCheck_eq_accepts _ setup pk encShare decShare _).mp h₁,
     (PVSS.decryptCheck_eq_accepts _ setup pk encShare decShare _).mp h₂⟩
  exact PVSS.decShare_eq_of_dleq (Function.Embedding.refl (ZMod q)) setup hpk β encShare decShare
    henc _ hfork

/-- **Verified Reconstruction from Salted Forks.** Combining dealing and decryption forks across an
authorized set `s` with nonzero public keys recovers `f 0 * setup.h`, where `f` is the unique
polynomial explaining `d.commit`. -/
public theorem saltedPvssReconstruct_of_forks [DecidableEq Party] [DecidableEq G]
    (setup : PVSS.Setup q Party G) (hg : setup.g ≠ 0) (pk : Party → G) {s : Finset Party}
    (hs : Shamir.authorized setup.shamir s) (hpk : ∀ i ∈ s, pk i ≠ 0) (a : Salt)
    (H₁ H₂ : SaltedPVSSDomain Salt Party G setup.shamir.threshold → ZMod q)
    (d : PVSS.Dealing setup) (tDeal : Party → G × G) (zDeal₁ zDeal₂ : Party → ZMod q)
    (hneDeal : H₁ (dealOracleInput a pk d tDeal) ≠ H₂ (dealOracleInput a pk d tDeal))
    (hDeal₁ : saltedPvssVerifyOn setup pk s a H₁ d ⟨tDeal, zDeal₁⟩ = true)
    (hDeal₂ : saltedPvssVerifyOn setup pk s a H₂ d ⟨tDeal, zDeal₂⟩ = true)
    (S : Party → G) (tDec : Party → G × G) (zDec₁ zDec₂ : Party → ZMod q)
    (hneDec : ∀ i ∈ s,
      H₁ (decOracleInput setup.shamir.threshold a (pk i) (d.encShare i) (S i) (tDec i)) ≠
      H₂ (decOracleInput setup.shamir.threshold a (pk i) (d.encShare i) (S i) (tDec i)))
    (hDec₁ : ∀ i ∈ s,
      saltedPvssVerifyDec setup (pk i) (d.encShare i) a H₁ (S i) ⟨tDec i, zDec₁ i⟩ = true)
    (hDec₂ : ∀ i ∈ s,
      saltedPvssVerifyDec setup (pk i) (d.encShare i) a H₂ (S i) ⟨tDec i, zDec₂ i⟩ = true) :
    ∃! f : Fin (setup.shamir.threshold + 1) → ZMod q,
      (∀ j, d.commit j = f j • setup.g) ∧
      saltedPvssReconstruct setup s S = f 0 • setup.h := by
  obtain ⟨f, ⟨hfc, hfe⟩, _⟩ := saltedPvssVerifyOn_fork_extract setup hg pk hs a H₁ H₂ d
    tDeal zDeal₁ zDeal₂ hneDeal hDeal₁ hDeal₂
  have hpoly : PVSS.polyVec setup.shamir (fun k : Fin setup.shamir.threshold => f k.succ) (f 0) =
      f := funext (Fin.cases rfl fun _ => rfl)
  refine ⟨f, ⟨hfc, PVSS.reconstruct_eq_secret_smul setup (fun k => f k.succ) (f 0) hs fun i hi =>
    hpoly.symm ▸ saltedPvssVerifyDec_fork_extract setup (hpk i hi)
      (PVSS.evalPoly setup.shamir f i) (d.encShare i) (S i) (hfe i hi) a H₁ H₂ (tDec i)
      (zDec₁ i) (zDec₂ i) (hneDec i hi) (hDec₁ i hi) (hDec₂ i hi)⟩,
    fun f' hf' => PVSS.extract_poly_unique_of_ne_zero setup hg d hf'.1 hfc⟩

end Scheme

end Cslib.Crypto.AIROM.SaltedPVSS
