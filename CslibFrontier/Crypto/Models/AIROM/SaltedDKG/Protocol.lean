/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen

/-!
# Threshold Feldman and Pedersen DKG with Complaint Verification

Algebraic protocol layer for `n`-party threshold Feldman and Pedersen Distributed Key Generation
(DKG) over a field `F` acting on an additive commutative group `[AddCommGroup G] [Module F G]` with
generator `g : G` (and optional Pedersen generator `h : G`), reusing
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman` and
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen`.

Here `params : Shamir.Params F Party` sets quorum size `t = params.threshold + 1`: any coalition
`S` with `Shamir.authorized params S` reconstructs the joint secret key, while any static corrupt
coalition `I` satisfies `I.card <= params.threshold` (`< t` corrupt parties).

1. **Feldman dealer rounds and complaint handling (`FeldmanDealerRound`, `feldmanDealerQualified`,
   `feldmanEffShare`):** each dealer broadcasts commitments `C_k`, sends private shares, receives
   complaints `complaints : Finset Party`, and broadcasts openings `response i` for complained
   parties. Invalid openings disqualify the dealer; honest dealers always qualify even under
   spurious complaints (`feldmanDealerQualified_honest`).
2. **Pedersen dealer rounds and complaint handling (`PedersenDealerRound`,
   `pedersenDealerQualified`, `pedersenEffShare`):** analogous complaint verification for Pedersen
   share pairs `(value, blinding)` against `Pedersen.verifyShare`.
3. **Joint qualified-set aggregation and consistency:** over any qualified dealer set
   `Q : Finset Party`, `dkgJointCommit`, `dkgPublicKey`, and `dkgPartyShare` combine dealer
   commitments and effective shares. We prove exact joint share verification, secret-to-public-key
   consistency, cross-coalition secret uniqueness for `g != 0` (Feldman), explicit discrete-log
   cross-coalition secret uniqueness for `g != 0` (Feldman), explicit discrete-log
   witness extraction from inconsistent verified Pedersen reconstructions, and combined
   Pedersen-Feldman qualified-set consistency. Perfect Pedersen hiding of an honest dealer's
   commitment view under `|I| <= params.threshold` is provided directly by
   `Shamir.Pedersen.coalitionViewDist_eq`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDKG.DealerCoins`: secret and Pedersen blinding dealing coins.
* `Cslib.Crypto.AIROM.SaltedDKG.FeldmanDealerRound`,
  `Cslib.Crypto.AIROM.SaltedDKG.feldmanDealerQualified`,
  `Cslib.Crypto.AIROM.SaltedDKG.feldmanEffShare`: Feldman dealer round, complaint qualification,
  and effective shares.
* `Cslib.Crypto.AIROM.SaltedDKG.PedersenDealerRound`,
  `Cslib.Crypto.AIROM.SaltedDKG.pedersenDealerQualified`,
  `Cslib.Crypto.AIROM.SaltedDKG.pedersenEffShare`: Pedersen dealer round, complaint qualification,
  and effective share pairs.
* `Cslib.Crypto.AIROM.SaltedDKG.dkgJointCommit`,
  `Cslib.Crypto.AIROM.SaltedDKG.dkgPublicKey`,
  `Cslib.Crypto.AIROM.SaltedDKG.dkgPartyShare`: qualified-set aggregation helpers.

## Main results

* `Cslib.Crypto.AIROM.SaltedDKG.feldmanDealerQualified_honest`,
  `Cslib.Crypto.AIROM.SaltedDKG.pedersenDealerQualified_honest`: honest dealer completeness under
  arbitrary (possibly spurious) complaints.
* `Cslib.Crypto.AIROM.SaltedDKG.verifyShare_feldmanEffShare_of_qualified`,
  `Cslib.Crypto.AIROM.SaltedDKG.verifyShare_pedersenEffShare_of_qualified`: effective share
  verification for qualified dealers under the honest complaint rule.
* `Cslib.Crypto.AIROM.SaltedDKG.feldman_dealer_existsUnique_poly`,
  `Cslib.Crypto.AIROM.SaltedDKG.feldman_dealer_reconstruct_eq`: unique polynomial binding and
  secret consistency per Feldman dealer round with verified effective shares when `g != 0`.
* `Cslib.Crypto.AIROM.SaltedDKG.verifyShare_dkgPartyShare`,
  `Cslib.Crypto.AIROM.SaltedDKG.dkg_reconstruct_smul_eq_pk`,
  `Cslib.Crypto.AIROM.SaltedDKG.dkg_reconstruct_eq_of_verified`,
  `Cslib.Crypto.AIROM.SaltedDKG.dkg_honest_reconstruct_eq`: exact qualified-set share
  verification, secret reconstruction, and public-key consistency.
* `Cslib.Crypto.AIROM.SaltedDKG.pedersen_dkg_reconstruct_eq_pk`,
  `Cslib.Crypto.AIROM.SaltedDKG.pedersen_dkg_extractDLog`,
  `Cslib.Crypto.AIROM.SaltedDKG.pedersen_feldman_dkg_consistent`: Pedersen consistency, DLog
  extraction, and joint Pedersen-Feldman public-key consistency.
-/

namespace Cslib.Crypto.AIROM.SaltedDKG

open Cslib.Crypto.Protocols.SecretSharing

/-! ### Dealing Coins and Dealer Rounds -/

/-- Complete honest dealing coins for a single dealer in Pedersen-Feldman DKG: secret polynomial
`(secret, secretTail)` and Pedersen blinding polynomial `(blind, blindTail)`. Setting `h = 0`
recovers pure Feldman commitments. -/
public structure DealerCoins {F Party : Type} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) where
  /-- Dealer's additive contribution to the joint secret key. -/
  secret : F
  /-- Degree-`1..params.threshold` tail coefficients of the dealer's secret sharing polynomial. -/
  secretTail : Shamir.Randomness params
  /-- Constant term of the dealer's Pedersen blinding polynomial. -/
  blind : F
  /-- Degree-`1..params.threshold` tail coefficients of the Pedersen blinding polynomial. -/
  blindTail : Shamir.Randomness params

/-- One Feldman DKG dealer's broadcast commitment, private sent shares, complaint set, and
broadcast complaint responses. -/
public structure FeldmanDealerRound (F Party G : Type) [Field F] [Fintype Party]
    (params : Shamir.Params F Party) where
  /-- Broadcast Feldman commitment vector `C_k = a_k * g`. -/
  commit : Fin (params.threshold + 1) → G
  /-- Private secret shares sent to each party. -/
  sentShare : Party → F
  /-- Set of parties raising a complaint against this dealer. -/
  complaints : Finset Party
  /-- Broadcast share openings answering complaints. -/
  response : Party → Option F

/-- One Pedersen DKG dealer's broadcast commitment, private share pairs, complaint set, and
broadcast complaint responses. -/
public structure PedersenDealerRound (F Party G : Type) [Field F] [Fintype Party]
    (params : Shamir.Params F Party) where
  /-- Broadcast Pedersen commitment vector `P_k = a_k * g + b_k * h`. -/
  commit : Fin (params.threshold + 1) → G
  /-- Private `(value, blinding)` share pairs sent to each party. -/
  sentShare : Party → Shamir.Pedersen.Share F
  /-- Set of parties raising a complaint against this dealer. -/
  complaints : Finset Party
  /-- Broadcast share-pair openings answering complaints. -/
  response : Party → Option (Shamir.Pedersen.Share F)

section Protocol

variable {F Party G : Type} [Field F]

/-! ### Effective Shares and Qualified-Set Aggregation -/

/-- Effective Feldman share accepted for party `i`: the broadcast opening if `i` complained and
an opening was supplied, else the privately received share. -/
@[expose] public def feldmanEffShare [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (msg : FeldmanDealerRound F Party G params) (i : Party) : F :=
  if i ∈ msg.complaints then (msg.response i).getD (msg.sentShare i) else msg.sentShare i

/-- Effective Pedersen share pair accepted for party `i`: the broadcast opening if `i` complained
and an opening was supplied, else the privately received share pair. -/
@[expose] public def pedersenEffShare [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (msg : PedersenDealerRound F Party G params) (i : Party) :
    Shamir.Pedersen.Share F :=
  if i ∈ msg.complaints then (msg.response i).getD (msg.sentShare i) else msg.sentShare i

/-- Party `i`'s joint share summed across qualified dealers `Q`. -/
@[expose] public def dkgPartyShare (Q : Finset Party) (shares : Party → Party → F) (i : Party) :
    F :=
  ∑ j ∈ Q, shares j i

section AddCommMonoid

variable [AddCommMonoid G] [Module F G]

/-- Joint coefficient-wise commitment vector summed over qualified dealers `Q`. -/
@[expose] public def dkgJointCommit {d : ℕ} (Q : Finset Party)
    (commits : Party → Fin (d + 1) → G) (k : Fin (d + 1)) : G :=
  ∑ j ∈ Q, commits j k

/-- Joint DKG public key `sum j in Q, commits j 0` over qualified dealers `Q`. -/
@[expose] public def dkgPublicKey {d : ℕ} (Q : Finset Party)
    (commits : Party → Fin (d + 1) → G) : G :=
  ∑ j ∈ Q, commits j 0

/-- `dkgPublicKey` is the degree-`0` entry of `dkgJointCommit`. -/
@[simp] public theorem dkgPublicKey_eq_jointCommit_zero {d : ℕ} (Q : Finset Party)
    (commits : Party → Fin (d + 1) → G) :
    dkgPublicKey Q commits = dkgJointCommit Q commits 0 := rfl

/-- Evaluating `dkgJointCommit Q commits` at `x` equals the sum of individual evaluations. -/
public theorem evalCommit_dkgJointCommit {d : ℕ} (Q : Finset Party)
    (commits : Party → Fin (d + 1) → G) (x : F) :
    Shamir.Feldman.evalCommit (dkgJointCommit Q commits) x =
      ∑ j ∈ Q, Shamir.Feldman.evalCommit (commits j) x := by
  simp only [Shamir.Feldman.evalCommit, dkgJointCommit, Finset.smul_sum]
  exact Finset.sum_comm

/-! ### Feldman Complaint Handling, Completeness, and Consistency -/

/-- Feldman dealer complaint-qualification predicate: every complained party receives a valid
broadcast opening verifying against `msg.commit`. -/
@[expose] public def feldmanDealerQualified [Fintype Party]
    (params : Shamir.Params F Party) (g : G) (msg : FeldmanDealerRound F Party G params) : Prop :=
  ∀ i ∈ msg.complaints, ∃ s : F,
    msg.response i = some s ∧ Shamir.Feldman.verifyShare params g msg.commit i s

/-- Honest Feldman dealer round for coins `(secret, r)` under an arbitrary complaint set `comp`
(including spurious complaints from corrupt parties). -/
@[expose] public noncomputable def honestFeldmanRound [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g : G)
    (secret : F) (r : Shamir.Randomness params) (comp : Finset Party) :
    FeldmanDealerRound F Party G params where
  commit := Shamir.Feldman.commit params g r secret
  sentShare i := Shamir.share params r secret i
  complaints := comp
  response i := if i ∈ comp then some (Shamir.share params r secret i) else none

/-- **Honest Feldman dealer completeness:** an honest dealer always passes complaint verification,
even when arbitrary (possibly spurious) complaints are raised. -/
public theorem feldmanDealerQualified_honest [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g : G)
    (secret : F) (r : Shamir.Randomness params) (comp : Finset Party) :
    feldmanDealerQualified params g (honestFeldmanRound params g secret r comp) := fun i hi =>
  have hic : i ∈ comp := hi
  ⟨Shamir.share params r secret i, by simp [honestFeldmanRound, hic],
    Shamir.Feldman.verifyShare_commit params g r secret i⟩

/-- Every party's effective share from an honest Feldman dealer equals its Shamir share. -/
@[simp] public theorem feldmanEffShare_honest [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g : G)
    (secret : F) (r : Shamir.Randomness params) (comp : Finset Party) (i : Party) :
    feldmanEffShare params (honestFeldmanRound params g secret r comp) i =
      Shamir.share params r secret i := by
  by_cases hi : i ∈ comp <;> simp [feldmanEffShare, honestFeldmanRound, hi]

/-- Complaint resolution implies every complained party's effective share verifies. -/
public theorem verifyShare_feldmanEffShare_of_mem_complaints [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g : G) (msg : FeldmanDealerRound F Party G params)
    (hqual : feldmanDealerQualified params g msg) {i : Party} (hi : i ∈ msg.complaints) :
    Shamir.Feldman.verifyShare params g msg.commit i (feldmanEffShare params msg i) := by
  obtain ⟨s, hresp, hver⟩ := hqual i hi
  simpa [feldmanEffShare, hi, hresp] using hver

/-- If a qualified Feldman dealer's round satisfies the honest complaint rule (any unverified
private share triggers a complaint), then party `i`'s effective share verifies. -/
public theorem verifyShare_feldmanEffShare_of_qualified [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g : G) (msg : FeldmanDealerRound F Party G params)
    (hqual : feldmanDealerQualified params g msg) {i : Party}
    (hhonest : ¬ Shamir.Feldman.verifyShare params g msg.commit i (msg.sentShare i) →
      i ∈ msg.complaints) :
    Shamir.Feldman.verifyShare params g msg.commit i (feldmanEffShare params msg i) := by
  by_cases hi : i ∈ msg.complaints
  · exact verifyShare_feldmanEffShare_of_mem_complaints params g msg hqual hi
  · rw [feldmanEffShare, ite_eq_right hi]
    by_cases hver : Shamir.Feldman.verifyShare params g msg.commit i (msg.sentShare i)
    · exact hver
    · exact absurd (hhonest hver) hi

/-- **Joint Feldman share verification:** if every qualified dealer's effective share for party
`i` verifies, then party `i`'s combined DKG share verifies against `dkgJointCommit`. -/
public theorem verifyShare_dkgPartyShare [Fintype Party] (params : Shamir.Params F Party) (g : G)
    (Q : Finset Party) (commits : Party → Fin (params.threshold + 1) → G)
    (shares : Party → Party → F) (i : Party)
    (hver : ∀ j ∈ Q, Shamir.Feldman.verifyShare params g (commits j) i (shares j i)) :
    Shamir.Feldman.verifyShare params g (dkgJointCommit Q commits) i
      (dkgPartyShare Q shares i) := by
  rw [Shamir.Feldman.verifyShare, dkgPartyShare, Finset.sum_smul, evalCommit_dkgJointCommit]
  exact Finset.sum_congr rfl fun j hj => hver j hj

/-- **Exact qualified-set secret-to-public-key consistency (Feldman):** any authorized coalition
`S` holding verified effective shares across qualified dealers `Q` reconstructs a secret `sk`
satisfying `sk * g = dkgPublicKey Q commits`. -/
public theorem dkg_reconstruct_smul_eq_pk [Fintype Party] (params : Shamir.Params F Party) (g : G)
    (Q : Finset Party) (commits : Party → Fin (params.threshold + 1) → G)
    (shares : Party → Party → F) {S : Finset Party} (hS : Shamir.authorized params S)
    (hver : ∀ j ∈ Q, ∀ i : S, Shamir.Feldman.verifyShare params g (commits j) i.val (shares j i)) :
    Shamir.reconstruct params S (fun i => dkgPartyShare Q shares i.val) • g =
      dkgPublicKey Q commits := by
  rw [dkgPublicKey_eq_jointCommit_zero]
  exact Shamir.Feldman.reconstruct_smul_eq_commit_zero_of_verified params g
    (dkgJointCommit Q commits) hS (fun i => dkgPartyShare Q shares i.val)
    fun i => verifyShare_dkgPartyShare params g Q commits shares i.val fun j hj => hver j hj i

/-- Linearity of joint reconstruction: reconstructing the combined DKG shares over `S` equals the
sum of the secrets reconstructed from each qualified dealer `j in Q`. -/
public theorem dkg_reconstruct_eq_sum [Fintype Party] (params : Shamir.Params F Party)
    (Q : Finset Party) (shares : Party → Party → F) (S : Finset Party) :
    Shamir.reconstruct params S (fun i => dkgPartyShare Q shares i.val) =
      ∑ j ∈ Q, Shamir.reconstruct params S (fun i => shares j i.val) := by
  have heq : (fun i : S => dkgPartyShare Q shares i.val) = ∑ j ∈ Q, fun i : S => shares j i.val :=
    funext fun i => by simp [dkgPartyShare]
  rw [heq]
  exact Shamir.reconstruct_sum Q params S (fun j i => shares j i.val)

/-- **Honest qualified-set DKG consistency:** when every dealer `j in Q` runs honestly with secret
`secret j` and randomness `r j`, any authorized coalition `S` reconstructs `sum j in Q, secret j`,
the public key equals `(sum j in Q, secret j) * g`, and every party's joint share verifies against
`dkgJointCommit Q commits`. -/
public theorem dkg_honest_reconstruct_eq [Fintype Party] (params : Shamir.Params F Party) (g : G)
    (Q : Finset Party) (secret : Party → F) (r : Party → Shamir.Randomness params)
    {S : Finset Party} (hS : Shamir.authorized params S) (i : Party) :
    let commits := fun j => Shamir.Feldman.commit params g (r j) (secret j)
    let shares := fun j p => Shamir.share params (r j) (secret j) p
    Shamir.reconstruct params S (fun p => dkgPartyShare Q shares p.val) =
        ∑ j ∈ Q, secret j ∧
      dkgPublicKey Q commits = (∑ j ∈ Q, secret j) • g ∧
      Shamir.Feldman.verifyShare params g (dkgJointCommit Q commits)
        i (dkgPartyShare Q shares i) := by
  intro commits shares
  have hrec : Shamir.reconstruct params S (fun p => dkgPartyShare Q shares p.val) =
      ∑ j ∈ Q, secret j := by
    rw [dkg_reconstruct_eq_sum]
    exact Finset.sum_congr rfl fun j _ =>
      Shamir.reconstruct_share_eq_secret params (r j) (secret j) hS
  have hpk : dkgPublicKey Q commits = (∑ j ∈ Q, secret j) • g := by
    simp only [dkgPublicKey, commits, Shamir.Feldman.commit_zero, Finset.sum_smul]
  have hver := verifyShare_dkgPartyShare params g Q commits shares i fun j _ =>
    Shamir.Feldman.verifyShare_commit params g (r j) (secret j) i
  exact ⟨hrec, hpk, hver⟩

/-! ### Pedersen Complaint Handling and Completeness -/

/-- Pedersen dealer complaint-qualification predicate: every complained party receives a valid
broadcast share-pair opening verifying against `msg.commit`. -/
@[expose] public def pedersenDealerQualified [Fintype Party]
    (params : Shamir.Params F Party) (g h : G)
    (msg : PedersenDealerRound F Party G params) : Prop :=
  ∀ i ∈ msg.complaints, ∃ sh : Shamir.Pedersen.Share F,
    msg.response i = some sh ∧
      Shamir.Pedersen.verifyShare params g h msg.commit i sh.value sh.blinding

/-- Honest Pedersen dealer round for coins `c : DealerCoins params` under an arbitrary complaint
set `comp` (including spurious complaints from corrupt parties). -/
@[expose] public noncomputable def honestPedersenRound [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g h : G)
    (c : DealerCoins params) (comp : Finset Party) : PedersenDealerRound F Party G params where
  commit := Shamir.Pedersen.commit params g h c.secretTail c.secret c.blindTail c.blind
  sentShare i := ⟨Shamir.share params c.secretTail c.secret i,
    Shamir.share params c.blindTail c.blind i⟩
  complaints := comp
  response i := if i ∈ comp then
      some ⟨Shamir.share params c.secretTail c.secret i,
        Shamir.share params c.blindTail c.blind i⟩
    else none

/-- **Honest Pedersen dealer completeness:** an honest dealer always passes complaint verification,
even under arbitrary (possibly spurious) complaints. -/
public theorem pedersenDealerQualified_honest [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g h : G)
    (c : DealerCoins params) (comp : Finset Party) :
    pedersenDealerQualified params g h (honestPedersenRound params g h c comp) := fun i hi =>
  have hic : i ∈ comp := hi
  ⟨⟨Shamir.share params c.secretTail c.secret i, Shamir.share params c.blindTail c.blind i⟩,
    by simp [honestPedersenRound, hic],
    Shamir.Pedersen.verifyShare_commit params g h c.secretTail c.secret c.blindTail c.blind i⟩

/-- Every party's effective share pair from an honest Pedersen dealer equals its honest shares. -/
@[simp] public theorem pedersenEffShare_honest [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g h : G)
    (c : DealerCoins params) (comp : Finset Party) (i : Party) :
    pedersenEffShare params (honestPedersenRound params g h c comp) i =
      ⟨Shamir.share params c.secretTail c.secret i,
        Shamir.share params c.blindTail c.blind i⟩ := by
  by_cases hi : i ∈ comp <;> simp [pedersenEffShare, honestPedersenRound, hi]

/-- Complaint resolution implies every complained party's effective Pedersen share verifies. -/
public theorem verifyShare_pedersenEffShare_of_mem_complaints [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g h : G) (msg : PedersenDealerRound F Party G params)
    (hqual : pedersenDealerQualified params g h msg) {i : Party} (hi : i ∈ msg.complaints) :
    Shamir.Pedersen.verifyShare params g h msg.commit i
      (pedersenEffShare params msg i).value (pedersenEffShare params msg i).blinding := by
  obtain ⟨sh, hresp, hver⟩ := hqual i hi
  simpa [pedersenEffShare, hi, hresp] using hver

/-- If a qualified Pedersen dealer's round satisfies the honest complaint rule (any unverified
private share pair triggers a complaint), then party `i`'s effective share pair verifies. -/
public theorem verifyShare_pedersenEffShare_of_qualified [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (g h : G) (msg : PedersenDealerRound F Party G params)
    (hqual : pedersenDealerQualified params g h msg) {i : Party}
    (hhonest : ¬ Shamir.Pedersen.verifyShare params g h msg.commit i
        (msg.sentShare i).value (msg.sentShare i).blinding → i ∈ msg.complaints) :
    Shamir.Pedersen.verifyShare params g h msg.commit i
      (pedersenEffShare params msg i).value (pedersenEffShare params msg i).blinding := by
  by_cases hi : i ∈ msg.complaints
  · exact verifyShare_pedersenEffShare_of_mem_complaints params g h msg hqual hi
  · rw [pedersenEffShare, ite_eq_right hi]
    by_cases hver : Shamir.Pedersen.verifyShare params g h msg.commit i
        (msg.sentShare i).value (msg.sentShare i).blinding
    · exact hver
    · exact absurd (hhonest hver) hi

/-- **Joint Pedersen share verification:** summing verified Pedersen share pairs across qualified
dealers `Q` yields a share pair verifying against `dkgJointCommit Q commits`. -/
public theorem verifyShare_pedersen_dkgPartyShare [Fintype Party]
    (params : Shamir.Params F Party) (g h : G)
    (Q : Finset Party) (commits : Party → Fin (params.threshold + 1) → G)
    (vals blinds : Party → Party → F) (i : Party)
    (hver : ∀ j ∈ Q, Shamir.Pedersen.verifyShare params g h (commits j) i
      (vals j i) (blinds j i)) :
    Shamir.Pedersen.verifyShare params g h (dkgJointCommit Q commits) i
      (dkgPartyShare Q vals i) (dkgPartyShare Q blinds i) := by
  rw [Shamir.Pedersen.verifyShare, dkgPartyShare, dkgPartyShare, Finset.sum_smul, Finset.sum_smul,
    ← Finset.sum_add_distrib, evalCommit_dkgJointCommit]
  exact Finset.sum_congr rfl fun j hj => hver j hj

/-- **Joint Pedersen reconstruction consistency:** any authorized coalition `S` of verified Pedersen
share pairs across `Q` reconstructs `(sk, b)` with `sk * g + b * h = dkgPublicKey Q commits`. -/
public theorem pedersen_dkg_reconstruct_eq_pk [Fintype Party]
    (params : Shamir.Params F Party) (g h : G)
    (Q : Finset Party) (commits : Party → Fin (params.threshold + 1) → G)
    (vals blinds : Party → Party → F) {S : Finset Party} (hS : Shamir.authorized params S)
    (hver : ∀ j ∈ Q, ∀ i : S,
      Shamir.Pedersen.verifyShare params g h (commits j) i.val (vals j i) (blinds j i)) :
    Shamir.reconstruct params S (fun i => dkgPartyShare Q vals i.val) • g +
        Shamir.reconstruct params S (fun i => dkgPartyShare Q blinds i.val) • h =
      dkgPublicKey Q commits := by
  rw [dkgPublicKey_eq_jointCommit_zero]
  exact Shamir.Pedersen.reconstruct_smul_add_reconstruct_smul_eq params g h
    (dkgJointCommit Q commits) hS
    (fun i => dkgPartyShare Q vals i.val) (fun i => dkgPartyShare Q blinds i.val)
    fun i => verifyShare_pedersen_dkgPartyShare params g h Q commits vals blinds i.val
      fun j hj => hver j hj i

/-- **Joint Pedersen-Feldman DKG consistency:** when dealers in `Q` also broadcast Phase-2 Feldman
commitments `feldCommits` verified against their effective value shares on an authorized set `S`,
the reconstructed secret matches `dkgPublicKey Q feldCommits`, while `(sk, b)` matches
`dkgPublicKey Q pedCommits`. -/
public theorem pedersen_feldman_dkg_consistent [Fintype Party]
    (params : Shamir.Params F Party) (g h : G)
    (Q : Finset Party) (pedCommits feldCommits : Party → Fin (params.threshold + 1) → G)
    (vals blinds : Party → Party → F) {S : Finset Party} (hS : Shamir.authorized params S)
    (hped : ∀ j ∈ Q, ∀ i : S,
      Shamir.Pedersen.verifyShare params g h (pedCommits j) i.val (vals j i) (blinds j i))
    (hfeld : ∀ j ∈ Q, ∀ i : S,
      Shamir.Feldman.verifyShare params g (feldCommits j) i.val (vals j i)) :
    let sk := Shamir.reconstruct params S (fun i => dkgPartyShare Q vals i.val)
    let b := Shamir.reconstruct params S (fun i => dkgPartyShare Q blinds i.val)
    sk • g = dkgPublicKey Q feldCommits ∧ sk • g + b • h = dkgPublicKey Q pedCommits :=
  ⟨dkg_reconstruct_smul_eq_pk params g Q feldCommits vals hS hfeld,
    pedersen_dkg_reconstruct_eq_pk params g h Q pedCommits vals blinds hS hped⟩

end AddCommMonoid

/-! ### Soundness, Cross-Coalition Uniqueness, and DLog Extraction -/

section AddCommGroup

variable [AddCommGroup G] [Module F G] [Fintype Party]

/-- **Per-dealer Feldman polynomial soundness:** for `g != 0`, any Feldman dealer round whose
effective shares verify on an authorized set `S` (supplied by
`verifyShare_feldmanEffShare_of_qualified` for a qualified dealer under honest complaints) is bound
to a unique degree-`<= params.threshold` polynomial matching `msg.commit` and every verified
effective share. -/
public theorem feldman_dealer_existsUnique_poly [DecidableEq Party]
    (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (msg : FeldmanDealerRound F Party G params)
    {S : Finset Party} (hS : Shamir.authorized params S)
    (hver : ∀ i : S,
      Shamir.Feldman.verifyShare params g msg.commit i.val (feldmanEffShare params msg i.val)) :
    ∃! f : _root_.Polynomial F,
      f.degree < (params.threshold + 1 : WithBot ℕ) ∧
      msg.commit = Shamir.Feldman.commitPoly params.threshold g f ∧
      (∀ i : Party, ∀ s : F,
        Shamir.Feldman.verifyShare params g msg.commit i s ↔ s = f.eval (params.point i)) :=
  Shamir.Feldman.existsUnique_poly_of_verified params hg msg.commit hS
    (fun i => feldmanEffShare params msg i.val) hver

/-- **Per-dealer cross-coalition secret consistency (Feldman):** for `g != 0`, any two authorized
coalitions holding verified effective shares from a Feldman dealer round (supplied by
`verifyShare_feldmanEffShare_of_qualified` for a qualified dealer under honest complaints)
reconstruct the exact same dealer secret. -/
public theorem feldman_dealer_reconstruct_eq [DecidableEq Party]
    (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (msg : FeldmanDealerRound F Party G params)
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (hver₁ : ∀ i : S₁,
      Shamir.Feldman.verifyShare params g msg.commit i.val (feldmanEffShare params msg i.val))
    (hver₂ : ∀ i : S₂,
      Shamir.Feldman.verifyShare params g msg.commit i.val (feldmanEffShare params msg i.val)) :
    Shamir.reconstruct params S₁ (fun i => feldmanEffShare params msg i.val) =
      Shamir.reconstruct params S₂ (fun i => feldmanEffShare params msg i.val) :=
  Shamir.Feldman.reconstruct_eq_of_verified params hg msg.commit hS₁ hS₂ _ _ hver₁ hver₂

/-- **Cross-coalition qualified-set DKG secret uniqueness (Feldman):** for `g != 0`, any two
authorized coalitions holding verified shares across `Q` reconstruct the exact same joint DKG
secret `sk` satisfying `sk * g = dkgPublicKey Q commits`. -/
public theorem dkg_reconstruct_eq_of_verified (params : Shamir.Params F Party) {g : G} (hg : g ≠ 0)
    (Q : Finset Party) (commits : Party → Fin (params.threshold + 1) → G)
    (shares₁ shares₂ : Party → Party → F)
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (hver₁ : ∀ j ∈ Q, ∀ i : S₁,
      Shamir.Feldman.verifyShare params g (commits j) i.val (shares₁ j i))
    (hver₂ : ∀ j ∈ Q, ∀ i : S₂,
      Shamir.Feldman.verifyShare params g (commits j) i.val (shares₂ j i)) :
    Shamir.reconstruct params S₁ (fun i => dkgPartyShare Q shares₁ i.val) =
      Shamir.reconstruct params S₂ (fun i => dkgPartyShare Q shares₂ i.val) :=
  Shamir.Feldman.reconstruct_eq_of_verified params hg (dkgJointCommit Q commits) hS₁ hS₂ _ _
    (fun i => verifyShare_dkgPartyShare params g Q commits shares₁ i.val fun j hj => hver₁ j hj i)
    (fun i => verifyShare_dkgPartyShare params g Q commits shares₂ i.val fun j hj => hver₂ j hj i)

/-- **Pedersen DKG discrete-log witness extraction:** for `g != 0`, if two authorized coalitions
holding verified Pedersen share pairs across `Q` reconstruct distinct joint secrets, then
`Shamir.Pedersen.extractDLog` explicitly returns a witness `beta : F` with `beta * g = h`. -/
public theorem pedersen_dkg_extractDLog (params : Shamir.Params F Party) {g h : G} (hg : g ≠ 0)
    (Q : Finset Party) (commits : Party → Fin (params.threshold + 1) → G)
    (vals₁ blinds₁ vals₂ blinds₂ : Party → Party → F)
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (hver₁ : ∀ j ∈ Q, ∀ i : S₁,
      Shamir.Pedersen.verifyShare params g h (commits j) i.val (vals₁ j i) (blinds₁ j i))
    (hver₂ : ∀ j ∈ Q, ∀ i : S₂,
      Shamir.Pedersen.verifyShare params g h (commits j) i.val (vals₂ j i) (blinds₂ j i))
    (hne : Shamir.reconstruct params S₁ (fun i => dkgPartyShare Q vals₁ i.val) ≠
      Shamir.reconstruct params S₂ (fun i => dkgPartyShare Q vals₂ i.val)) :
    let sk₁ := Shamir.reconstruct params S₁ (fun i => dkgPartyShare Q vals₁ i.val)
    let b₁ := Shamir.reconstruct params S₁ (fun i => dkgPartyShare Q blinds₁ i.val)
    let sk₂ := Shamir.reconstruct params S₂ (fun i => dkgPartyShare Q vals₂ i.val)
    let b₂ := Shamir.reconstruct params S₂ (fun i => dkgPartyShare Q blinds₂ i.val)
    b₂ ≠ b₁ ∧ Shamir.Pedersen.extractDLog sk₁ b₁ sk₂ b₂ • g = h :=
  Shamir.Pedersen.extractDLog_smul_eq_of_reconstruct_ne params hg (dkgJointCommit Q commits)
    hS₁ hS₂ _ _ _ _
    (fun i => verifyShare_pedersen_dkgPartyShare params g h Q commits vals₁ blinds₁ i.val
      fun j hj => hver₁ j hj i)
    (fun i => verifyShare_pedersen_dkgPartyShare params g h Q commits vals₂ blinds₂ i.val
      fun j hj => hver₂ j hj i)
    hne

end AddCommGroup

end Protocol

end Cslib.Crypto.AIROM.SaltedDKG
