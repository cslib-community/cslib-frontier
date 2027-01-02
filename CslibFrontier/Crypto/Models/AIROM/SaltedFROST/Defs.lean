/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman

/-!
# Salted Random-Oracle FROST Threshold Schnorr Signatures: Definitions and Correctness

Formalizes the Komlo-Goldberg salted random-oracle `t`-out-of-`n` threshold Schnorr signature
scheme (**FROST**) over an additive `F`-module `(G, g)` with Shamir-shared signing key
(`params : Shamir.Params F Party`, quorum size `t = params.threshold + 1`, static corrupt coalition
`I : Finset Party` with `I.card <= params.threshold`).

A single salted random oracle `H : Salt x FrostROInput Party G M -> F` multiplexes the two
domain-separated hash functions:

* Binding factor: `H_rho(a, (i, m, B)) = H (a, .rho i m B)`.
* Signature challenge: `H_sig(a, (pk, R, m)) = H (a, .sig pk R m)`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedFROST.NoncePair`, `CommitPair`, `CommitList`, `SaltedFrostSig`,
  `FrostROInput`: core algebraic and random-oracle input types.
* `Cslib.Crypto.AIROM.SaltedFROST.commitNonces`, `effectiveNonce`, `boundCommit`, `groupCommit`,
  `shamirWeight`, `partialSign`, `aggregate`, `verifyShare`, `verify`: salted FROST protocol
  operations and verification predicates.
* `Cslib.Crypto.AIROM.SaltedFROST.SaltedFrostChallenge`, `SaltedFrostKoaChallenge`,
  `SaltedFrostQuery`, `SaltedFrostOnline`, `SaltedFrostAdversary`, `SaltedFrostKoaOnline`,
  `SaltedFrostKoaAdversary`: adaptive `EUF-CMA` and key-only `EUF-KOA` adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedFROST.frostExp`, `frostGame`, `frostKoaExp`, `frostKoaGame`: adaptive
  `q`-signing-query `EUF-CMA` and key-only `EUF-KOA` experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedFROST.verifyShare_partialSign`,
  `verifyShare_iff_eq_partialSign`, `recoverShare_of_verifyShare_two`: share verification
  completeness, soundness/uniqueness when `g != 0`, and key-share extraction from reused effective
  nonces.
* `Cslib.Crypto.AIROM.SaltedFROST.verify_aggregate_of_verifyShare`,
  `verify_aggregate_iff_verifyShare_of_others`, `verify_aggregate_shamir`,
  `verify_aggregate_coalition_indep`: unconditional robustness, single-fault identifiable abort,
  and exact coalition-independent verification correctness.
* `Cslib.Crypto.AIROM.SaltedFROST.isQueryBounded_frostExp`, `isQueryBounded_frostKoaExp`:
  experiment random-oracle query bounds.

## Model scope

The `EUF-CMA` experiment (`frostLoop`, `frostExp`, `frostGame`) models **single-round sequential**
signing queries: each `.sign quorum msg corruptCommits nextState` query fixes `quorum`, `msg`, and
`corruptCommits` *before* honest commitments `(D_i, E_i)` are sampled, with no concurrent
interleaving of Round-1 and Round-2 sessions. This is strictly weaker than standard two-round
concurrent interactive Komlo-Goldberg FROST `EUF-CMA` (where adaptive message/commitment choice
after seeing honest commitments and concurrent ROS-style session interleaving motivate the binding
factor `rho_i`). Both `frostExp` and `frostKoaExp` sample the master secret key `sk` uniformly from
`F^*` (the nonzero scalars / units of `F`) rather than all of `F`, shifting the key distribution
by `1 / |F|` relative to uniform over `F`. Forgery freshness in `frostLoop` is per-message
(`m not in log`).
-/

namespace Cslib.Crypto.AIROM.SaltedFROST

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Core Types -/

/-- Per-signer hiding and binding nonce pair `(d, e)` over field `F`. -/
@[ext] public structure NoncePair (F : Type) where
  /-- Hiding nonce `d_i`. -/
  d : F
  /-- Binding nonce `e_i`. -/
  e : F
  deriving DecidableEq

/-- `Fintype` instance on `NoncePair F` via `F x F`. -/
public instance instFintypeNoncePair {F : Type} [Fintype F] : Fintype (NoncePair F) :=
  Fintype.ofEquiv (F × F) ⟨fun p => ⟨p.1, p.2⟩, fun np => (np.d, np.e), fun _ => rfl, fun _ => rfl⟩

/-- `Nonempty` instance on `NoncePair F` when `Zero F` is available. -/
public instance instNonemptyNoncePair {F : Type} [Zero F] : Nonempty (NoncePair F) := ⟨⟨0, 0⟩⟩

/-- Per-signer round-1 commitment pair `(D, E) = (d * g, e * g)` in `G`. -/
@[ext] public structure CommitPair (G : Type) where
  /-- Hiding commitment `D_i`. -/
  D : G
  /-- Binding commitment `E_i`. -/
  E : G
  deriving DecidableEq

/-- `Fintype` instance on `CommitPair G` via `G x G`. -/
public instance instFintypeCommitPair {G : Type} [Fintype G] : Fintype (CommitPair G) :=
  Fintype.ofEquiv (G × G) ⟨fun p => ⟨p.1, p.2⟩, fun cp => (cp.D, cp.E), fun _ => rfl, fun _ => rfl⟩

/-- `Nonempty` instance on `CommitPair G` when `Zero G` is available. -/
public instance instNonemptyCommitPair {G : Type} [Zero G] : Nonempty (CommitPair G) := ⟨⟨0, 0⟩⟩

/-- Commitment list mapping each party to its optional round-1 commitment pair. -/
public abbrev CommitList (Party G : Type) : Type := Party → Option (CommitPair G)

/-- A salted FROST Schnorr signature `(salt, R, z)`. -/
@[ext] public structure SaltedFrostSig (Salt G F : Type) where
  /-- Public per-key salt bound to the signature. -/
  salt : Salt
  /-- Aggregate group nonce commitment `R`. -/
  R : G
  /-- Aggregate scalar response `z`. -/
  z : F
  deriving DecidableEq

/-- Domain-separated input to the salted random oracle `H : Salt x FrostROInput Party G M -> F`. -/
public inductive FrostROInput (Party G M : Type) where
  /-- Binding-factor query input `(i, m, B)` for `H_rho(a, (i, m, B))`. -/
  | rho (i : Party) (m : M) (B : CommitList Party G)
  /-- Signature-challenge query input `(pk, R, m)` for `H_sig(a, (pk, R, m))`. -/
  | sig (pk : G) (R : G) (m : M)

/-- `DecidableEq` instance on `FrostROInput Party G M`. -/
public instance instDecidableEqFrostROInput {Party G M : Type}
    [Fintype Party] [DecidableEq Party] [DecidableEq G] [DecidableEq M] :
    DecidableEq (FrostROInput Party G M)
  | .rho i1 m1 B1, .rho i2 m2 B2 =>
    decidable_of_iff (i1 = i2 ∧ m1 = m2 ∧ B1 = B2)
      ⟨fun ⟨h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ rfl, fun h => FrostROInput.rho.inj h⟩
  | .sig p1 r1 m1, .sig p2 r2 m2 =>
    decidable_of_iff (p1 = p2 ∧ r1 = r2 ∧ m1 = m2)
      ⟨fun ⟨h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ rfl, fun h => FrostROInput.sig.inj h⟩
  | .rho _ _ _, .sig _ _ _ => isFalse nofun
  | .sig _ _ _, .rho _ _ _ => isFalse nofun

/-- `Fintype` instance on `FrostROInput Party G M` via its disjoint sum representation. -/
public instance instFintypeFrostROInput {Party G M : Type}
    [Fintype Party] [DecidableEq Party] [Fintype G] [Fintype M] :
    Fintype (FrostROInput Party G M) :=
  Fintype.ofEquiv ((Party × M × CommitList Party G) ⊕ (G × G × M))
    ⟨fun | .inl (i, m, B) => .rho i m B | .inr (pk, R, m) => .sig pk R m,
     fun | .rho i m B => .inl (i, m, B) | .sig pk R m => .inr (pk, R, m),
     fun | .inl _ => rfl | .inr _ => rfl,
     fun | .rho _ _ _ => rfl | .sig _ _ _ => rfl⟩

/-- `Nonempty` instance on `FrostROInput Party G M`. -/
public instance instNonemptyFrostROInput {Party G M : Type} [Nonempty G] [Nonempty M] :
    Nonempty (FrostROInput Party G M) :=
  ⟨.sig (Classical.arbitrary G) (Classical.arbitrary G) (Classical.arbitrary M)⟩

/-- Message component of a random-oracle input. -/
@[expose] public def FrostROInput.msg {Party G M : Type} : FrostROInput Party G M → M
  | .rho _ m _ => m
  | .sig _ _ m => m

/-! ### Protocol Operations, Correctness, Soundness, and Robustness -/

section Scheme

variable {F Party G Salt M : Type}
  [Field F] [AddCommGroup G] [Module F G]

/-- Commit to a secret nonce pair `(d, e)` with generator `g`. -/
@[expose] public def commitNonces (g : G) (np : NoncePair F) : CommitPair G :=
  ⟨np.d • g, np.e • g⟩

/-- Effective single-signer scalar nonce `d + e * rho`. -/
@[expose] public def effectiveNonce (np : NoncePair F) (rho : F) : F :=
  np.d + np.e * rho

/-- Bound single-signer commitment `D + rho * E`. -/
@[expose] public def boundCommit (cp : CommitPair G) (rho : F) : G :=
  cp.D + rho • cp.E

/-- Group commitment `R = sum_{i in S} (D_i + rho_i * E_i)` over participating quorum `S`. -/
@[expose] public def groupCommit (S : Finset Party) (commits : Party → CommitPair G)
    (rho : Party → F) : G :=
  ∑ i ∈ S, boundCommit (commits i) (rho i)

/-- Restriction of a commitment map to quorum `S` as a `CommitList`. -/
@[expose] public def toCommitList [DecidableEq Party] (S : Finset Party)
    (commits : Party → CommitPair G) : CommitList Party G :=
  fun i => if i ∈ S then some (commits i) else none

/-- Lagrange weight at `0` for signer `i` in quorum `S` (`0` outside `S`). -/
@[expose] public noncomputable def shamirWeight [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (S : Finset Party) (i : Party) : F :=
  if hi : i ∈ S then
    Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j.val) ⟨i, hi⟩
  else
    0

/-- Honest round-2 partial signature `z_i = d_i + e_i * rho_i + lam_i * share_i * c`. -/
@[expose] public def partialSign (np : NoncePair F) (rho lam share c : F) : F :=
  effectiveNonce np rho + lam * share * c

/-- Aggregate partial signatures over quorum `S` into a salted Schnorr signature. -/
@[expose] public def aggregate (S : Finset Party) (a : Salt) (R : G)
    (shares : Party → F) : SaltedFrostSig Salt G F :=
  ⟨a, R, ∑ i ∈ S, shares i⟩

/-- Individual signature-share verification: `z * g = D + rho * E + (c * lam) * vk`. -/
@[expose] public def verifyShare [DecidableEq G] (g : G) (cp : CommitPair G) (rho lam c : F)
    (vk : G) (z : F) : Bool :=
  decide (z • g = boundCommit cp rho + (c * lam) • vk)

/-- Full salted Schnorr verification: `sig.salt = a` and
`sig.z * g = sig.R + H (a, .sig pk sig.R m) * pk`. -/
@[expose] public def verify [DecidableEq Salt] [DecidableEq G] (g : G)
    (H : Salt × FrostROInput Party G M → F) (pk : G) (a : Salt) (m : M)
    (sig : SaltedFrostSig Salt G F) : Bool :=
  decide (sig.salt = a ∧ sig.z • g = sig.R + H (a, .sig pk sig.R m) • pk)

/-- Honest partial signatures always pass `verifyShare`. -/
@[simp] public theorem verifyShare_partialSign [DecidableEq G] (g : G) (np : NoncePair F)
    (rho lam share c : F) :
    verifyShare g (commitNonces g np) rho lam c (share • g) (partialSign np rho lam share c) =
      true := by
  rw [verifyShare, decide_eq_true_eq, commitNonces, boundCommit, partialSign, effectiveNonce,
    add_smul, add_smul, mul_comm np.e rho, mul_smul,
    show lam * share * c = c * lam * share by ring, mul_smul]

/-- **Share verification soundness and uniqueness**: for `g != 0`, a scalar `z` passes
`verifyShare` against `commitNonces g np` and `vk = share * g` iff
`z = partialSign np rho lam share c`. -/
public theorem verifyShare_iff_eq_partialSign [DecidableEq G] {g : G} (hg : g ≠ 0)
    (np : NoncePair F) (rho lam share c z : F) :
    verifyShare g (commitNonces g np) rho lam c (share • g) z = true ↔
      z = partialSign np rho lam share c := by
  rw [verifyShare, decide_eq_true_eq]
  constructor
  · intro hv
    have heq := (verifyShare_partialSign g np rho lam share c)
    rw [verifyShare, decide_eq_true_eq] at heq
    exact smul_left_injective F hg (hv.trans heq.symm)
  · rintro rfl
    have heq := verifyShare_partialSign g np rho lam share c
    rwa [verifyShare, decide_eq_true_eq] at heq

/-- **Share verification extraction soundness**: two verifying partial signatures for the same
commitment pair, binding factor `rho`, nonzero Lagrange weight `lam`, and distinct challenges
`c1 != c2` uniquely extract a scalar `s'` with `s' * g = vk` (and if `vk = share * g` with
`g != 0`, then `s' = share`). -/
public theorem recoverShare_of_verifyShare_two [DecidableEq G] {g vk : G} {cp : CommitPair G}
    {rho lam c1 c2 z1 z2 : F}
    (hv1 : verifyShare g cp rho lam c1 vk z1 = true)
    (hv2 : verifyShare g cp rho lam c2 vk z2 = true)
    (hlam : lam ≠ 0) (hc : c1 ≠ c2) :
    ((z1 - z2) * (lam * (c1 - c2))⁻¹) • g = vk := by
  rw [verifyShare, decide_eq_true_eq] at hv1 hv2
  have hsub : (z1 - z2) • g = (lam * (c1 - c2)) • vk := by
    rw [sub_smul, hv1, hv2, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    ring
  have hne : lam * (c1 - c2) ≠ 0 := mul_ne_zero hlam (sub_ne_zero.mpr hc)
  rw [mul_comm, mul_smul, hsub, ← mul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **Unconditional robustness**: for any Feldman commitment vector `C`, any authorized quorum `S`,
and any binding factors `rho`, if every `i in S` passes `verifyShare` against
`Feldman.evalCommit C (params.point i)`, then the aggregate signature passes `verify` against
master public key `C 0`. -/
public theorem verify_aggregate_of_verifyShare [Fintype Party] [DecidableEq Party]
    [DecidableEq Salt] [DecidableEq G] (g : G) (H : Salt × FrostROInput Party G M → F)
    (params : Shamir.Params F Party) (C : Fin (params.threshold + 1) → G)
    {S : Finset Party} (hS : Shamir.authorized params S) (a : Salt) (m : M)
    (commits : Party → CommitPair G) (rho z : Party → F)
    (hshares : ∀ i ∈ S,
      verifyShare g (commits i) (rho i) (shamirWeight params S i)
        (H (a, .sig (C 0) (groupCommit S commits rho) m))
        (Shamir.Feldman.evalCommit C (params.point i)) (z i) = true) :
    verify g H (C 0) a m (aggregate S a (groupCommit S commits rho) z) = true := by
  set c := H (a, .sig (C 0) (groupCommit S commits rho) m)
  have hvk : ∑ i ∈ S, shamirWeight params S i • Shamir.Feldman.evalCommit C (params.point i) =
      C 0 := by
    rw [Shamir.Feldman.commit_zero_eq_sum_lagrangeWeightAtZero_smul_evalCommit params C hS,
      ← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [shamirWeight, x.property, ↓reduceDIte]
  rw [verify, aggregate, decide_eq_true_eq]
  refine ⟨rfl, ?_⟩
  rw [Finset.sum_smul]
  have hsum : ∑ i ∈ S, z i • g =
      ∑ i ∈ S, (boundCommit (commits i) (rho i) +
        (c * shamirWeight params S i) • Shamir.Feldman.evalCommit C (params.point i)) :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := hshares i hi
      rwa [verifyShare, decide_eq_true_eq] at hi'
  rw [hsum, Finset.sum_add_distrib, ← groupCommit]
  have hpk : c • C 0 = ∑ i ∈ S, (c * shamirWeight params S i) •
      Shamir.Feldman.evalCommit C (params.point i) := by
    rw [← hvk, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
  exact congrArg (groupCommit S commits rho + ·) hpk.symm

/-- **Single-fault identifiable abort**: when `j in S` and every other signer in `S` passes
`verifyShare`, the aggregate signature passes `verify` iff signer `j` passes `verifyShare`. -/
public theorem verify_aggregate_iff_verifyShare_of_others [DecidableEq Salt]
    [DecidableEq G] (g : G) (H : Salt × FrostROInput Party G M → F) (pk : G) (a : Salt) (m : M)
    (S : Finset Party) {j : Party} (hj : j ∈ S) (commits : Party → CommitPair G)
    (rho lam z : Party → F) (vk : Party → G) (hvk : ∑ i ∈ S, lam i • vk i = pk)
    (hothers : ∀ i ∈ S, i ≠ j →
      verifyShare g (commits i) (rho i) (lam i)
        (H (a, .sig pk (groupCommit S commits rho) m)) (vk i) (z i) = true) :
    verify g H pk a m (aggregate S a (groupCommit S commits rho) z) = true ↔
      verifyShare g (commits j) (rho j) (lam j)
        (H (a, .sig pk (groupCommit S commits rho) m)) (vk j) (z j) = true := by
  classical
  set c := H (a, .sig pk (groupCommit S commits rho) m)
  have herase : ∑ i ∈ S.erase j, z i • g =
      ∑ i ∈ S.erase j, boundCommit (commits i) (rho i) +
        ∑ i ∈ S.erase j, c • lam i • vk i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
    have hi' := hothers i hiS hne
    rw [verifyShare, decide_eq_true_eq] at hi'
    rw [hi', mul_smul]
  rw [verify, aggregate, verifyShare, decide_eq_true_eq, decide_eq_true_eq]
  simp only [true_and]
  change (∑ i ∈ S, z i) • g = groupCommit S commits rho + c • pk ↔ _
  rw [← Finset.add_sum_erase S z hj, add_smul, Finset.sum_smul, groupCommit,
    ← Finset.add_sum_erase _ _ hj, ← hvk, Finset.smul_sum, ← Finset.add_sum_erase _ _ hj,
    herase, mul_smul, add_comm (z j • g),
    show (boundCommit (commits j) (rho j) + ∑ i ∈ S.erase j, boundCommit (commits i) (rho i)) +
        (c • lam j • vk j + ∑ i ∈ S.erase j, c • lam i • vk i) =
      (∑ i ∈ S.erase j, boundCommit (commits i) (rho i) + ∑ i ∈ S.erase j, c • lam i • vk i) +
        (boundCommit (commits j) (rho j) + c • lam j • vk j) by abel]
  exact add_left_cancel_iff

/-- **Exact Shamir threshold aggregation correctness**: aggregating honest salted FROST partial
signatures over any authorized coalition `S` (`params.threshold + 1 <= S.card`) passes `verify`
under the group public key `sk * g` and public salt `a`. -/
public theorem verify_aggregate_shamir [Fintype Party] [DecidableEq Party] [DecidableEq Salt]
    [DecidableEq G] (g : G) (H : Salt × FrostROInput Party G M → F)
    (params : Shamir.Params F Party) (r : Shamir.Randomness params) (sk : F)
    {S : Finset Party} (hS : Shamir.authorized params S) (a : Salt) (m : M)
    (nonces : Party → NoncePair F) :
    let commits := fun i => commitNonces g (nonces i)
    let B := toCommitList S commits
    let rho := fun i => H (a, .rho i m B)
    let R := groupCommit S commits rho
    let c := H (a, .sig (sk • g) R m)
    verify g H (sk • g) a m
      (aggregate S a R fun i =>
        partialSign (nonces i) (rho i) (shamirWeight params S i)
          (Shamir.share params r sk i) c) = true := by
  intro commits B rho R c
  have hC : Shamir.Feldman.commit params g r sk 0 = sk • g :=
    Shamir.Feldman.commit_zero params g r sk
  have hres := verify_aggregate_of_verifyShare g H params (Shamir.Feldman.commit params g r sk)
    hS a m commits rho
    (fun i => partialSign (nonces i) (rho i) (shamirWeight params S i)
      (Shamir.share params r sk i) c)
    (fun i _ => by
      rw [hC, Shamir.Feldman.evalCommit_commit]
      exact verifyShare_partialSign g (nonces i) _ _ _ _)
  rwa [hC] at hres

/-- **Exact coalition-independent verification correctness**: any two authorized coalitions `S1` and
`S2` produce aggregated salted FROST signatures that both pass `verify` against the same group
public key `(sk * g, a)` regardless of which coalition participated. -/
public theorem verify_aggregate_coalition_indep [Fintype Party] [DecidableEq Party]
    [DecidableEq Salt] [DecidableEq G] (g : G) (H : Salt × FrostROInput Party G M → F)
    (params : Shamir.Params F Party) (r : Shamir.Randomness params) (sk : F)
    {S₁ S₂ : Finset Party} (hS₁ : Shamir.authorized params S₁) (hS₂ : Shamir.authorized params S₂)
    (a : Salt) (m : M) (nonces₁ nonces₂ : Party → NoncePair F) :
    let c1 := fun i => commitNonces g (nonces₁ i)
    let rho1 := fun i => H (a, .rho i m (toCommitList S₁ c1))
    let R1 := groupCommit S₁ c1 rho1
    let c2 := fun i => commitNonces g (nonces₂ i)
    let rho2 := fun i => H (a, .rho i m (toCommitList S₂ c2))
    let R2 := groupCommit S₂ c2 rho2
    verify g H (sk • g) a m
      (aggregate S₁ a R1 fun i =>
        partialSign (nonces₁ i) (rho1 i) (shamirWeight params S₁ i)
          (Shamir.share params r sk i) (H (a, .sig (sk • g) R1 m))) = true ∧
    verify g H (sk • g) a m
      (aggregate S₂ a R2 fun i =>
        partialSign (nonces₂ i) (rho2 i) (shamirWeight params S₂ i)
          (Shamir.share params r sk i) (H (a, .sig (sk • g) R2 m))) = true :=
  ⟨verify_aggregate_shamir g H params r sk hS₁ a m nonces₁,
   verify_aggregate_shamir g H params r sk hS₂ a m nonces₂⟩

end Scheme

/-! ### Adaptive `EUF-CMA` and Key-Only `EUF-KOA` Experiments -/

/-- Reply returned to the adversary after an honest single-round signing session. -/
public structure FrostSignReply (Party G F State : Type) where
  /-- Adversary state carried across the signing query. -/
  state : State
  /-- Honest round-1 commitment pairs generated for signers in `quorum \ I`. -/
  honestCommits : Party → Option (CommitPair G)
  /-- Honest round-2 partial signatures generated for signers in `quorum \ I`. -/
  honestShares : Party → Option F

/-- Per-round input delivered to an adaptive salted FROST `EUF-CMA` adversary against static
corrupt coalition `I`. -/
public structure SaltedFrostChallenge (F Party G Salt State : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) where
  /-- Feldman commitment vector `C : Fin (params.threshold + 1) -> G` with `pk = C 0`. -/
  commit : Fin (params.threshold + 1) → G
  /-- Secret Shamir shares of the statically corrupt coalition `I`. -/
  corruptShares : I → F
  /-- Public per-key salt. -/
  salt : Salt
  /-- Reply from the previous signing query, if any. -/
  reply : Option (FrostSignReply Party G F State)

/-- Input delivered to a key-only (`EUF-KOA`) salted FROST adversary. -/
public structure SaltedFrostKoaChallenge (F Party G Salt : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) where
  /-- Feldman commitment vector `C : Fin (params.threshold + 1) -> G` with `pk = C 0`. -/
  commit : Fin (params.threshold + 1) → G
  /-- Secret Shamir shares of the statically corrupt coalition `I`. -/
  corruptShares : I → F
  /-- Public per-key salt. -/
  salt : Salt

/-- Single-round sequential salted FROST `EUF-CMA` adversary action (see module scope note). -/
public inductive SaltedFrostQuery (Party G M Salt F State : Type) where
  /-- Request an atomic honest signing reply on `msg` for `quorum` with corrupt commitments
  `corruptCommits` fixed before honest commitments are sampled. -/
  | sign (quorum : Finset Party) (msg : M) (corruptCommits : Party → CommitPair G)
      (nextState : State)
  /-- Submit a candidate full Schnorr forgery `(msg, sig)`. -/
  | forge (msg : M) (sig : SaltedFrostSig Salt G F)

/-- Online adaptive salted FROST `EUF-CMA` adversary callback. -/
public abbrev SaltedFrostOnline (F Party G Salt M State : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) : Type :=
  SaltedFrostChallenge F Party G Salt State params I →
    ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F)
      (SaltedFrostQuery Party G M Salt F State)

/-- `(S, T)`-`AI-ROM` adaptive salted FROST `EUF-CMA` adversary. -/
public abbrev SaltedFrostAdversary (F Party G Salt M State : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party)
    (S : ℕ) : Type :=
  AIROMAdversary (Salt × FrostROInput Party G M) F S
    (SaltedFrostChallenge F Party G Salt State params I)
    (SaltedFrostQuery Party G M Salt F State)

/-- Online key-only (`EUF-KOA`) salted FROST adversary callback. -/
public abbrev SaltedFrostKoaOnline (F Party G Salt M : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party) : Type :=
  SaltedFrostKoaChallenge F Party G Salt params I →
    ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F)
      (M × SaltedFrostSig Salt G F)

/-- `(S, T)`-`AI-ROM` key-only (`EUF-KOA`) salted FROST adversary. -/
public abbrev SaltedFrostKoaAdversary (F Party G Salt M : Type)
    [Zero F] [Fintype Party] (params : Shamir.Params F Party) (I : Finset Party)
    (S : ℕ) : Type :=
  AIROMAdversary (Salt × FrostROInput Party G M) F S
    (SaltedFrostKoaChallenge F Party G Salt params I)
    (M × SaltedFrostSig Salt G F)

/-- Combine honest commitments (outside `I`) and corrupt commitments (in `I`). -/
@[expose] public def mergeCommits {Party G : Type} [DecidableEq Party] (I : Finset Party)
    (honestCommits corruptCommits : Party → CommitPair G) : Party → CommitPair G :=
  fun i => if i ∈ I then corruptCommits i else honestCommits i

/-- Query `H (a, .rho i m B)` for every signer `i in quorum` appearing in `ps`. -/
@[expose] public def queryRhoList {F Party G Salt M : Type} [Zero F] [DecidableEq Party]
    (a : Salt) (m : M) (B : CommitList Party G) (quorum : Finset Party) :
    List Party → ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) (Party → F)
  | [] => pure fun _ => 0
  | i :: ps => do
    let rest ← queryRhoList a m B quorum ps
    if i ∈ quorum then
      let r ← ProbOracleComp.query (a, .rho i m B)
      return Function.update rest i r
    else
      return rest

/-- Bound the number of oracle queries made by `queryRhoList`. -/
public theorem isQueryBounded_queryRhoList {F Party G Salt M : Type} [Zero F] [DecidableEq Party]
    (a : Salt) (m : M) (B : CommitList Party G) (quorum : Finset Party) (ps : List Party) :
    (queryRhoList (F := F) a m B quorum ps).IsQueryBounded ps.length := by
  induction ps with
  | nil => exact .pure _ 0
  | cons i ps ih =>
    unfold queryRhoList
    refine (ih.bind (m := 1) fun rest => ?_).mono (by simp)
    by_cases hi : i ∈ quorum
    · rw [ite_eq_left hi]
      exact (IsQueryBounded.query (a, FrostROInput.rho i m B)).bind fun _ => .pure _ 0
    · rw [ite_eq_right hi]
      exact .pure _ 1

/-- Single-round sequential `r`-signing-query salted FROST `EUF-CMA` loop (see module scope note).
Signing queries require an authorized quorum `params.threshold + 1 <= quorum.card` (otherwise
returning `false`), sample fresh uniform nonces for honest signers `i in quorum \ I` *after* `msg`,
`quorum`, and `corruptCommits` are fixed, evaluate `H_rho` and `H_sig` on the merged commitment
list `B`, log `msg`, and return the honest commitments and partial signatures. Forgeries require
`msg not in log`, `sig.salt = a`, and Schnorr verification against `pk = sk * g`. -/
@[expose] public noncomputable def frostLoop {F Party G Salt M State : Type}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq Salt] [DecidableEq M]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (sk : F)
    (r : Shamir.Randomness params) (a : Salt) (parties : List Party)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ℕ → List M → Option (FrostSignReply Party G F State) →
      ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) Bool
  | rem, log, reply => do
    let C := Shamir.Feldman.commit params g r sk
    let corruptShares : I → F := fun i => Shamir.share params r sk i.val
    match ← Badv ⟨C, corruptShares, a, reply⟩ with
    | .forge m sig =>
      let c ← ProbOracleComp.query (a, .sig (sk • g) sig.R m)
      return decide (m ∉ log ∧ sig.salt = a ∧ sig.z • g = sig.R + c • (sk • g))
    | .sign quorum m corruptCommits nextState =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        if params.threshold + 1 ≤ quorum.card then
          let nonces ← ProbOracleComp.sample ($ᵗ (Party → NoncePair F))
          let honestC := fun i => commitNonces g (nonces i)
          let commits := mergeCommits I honestC corruptCommits
          let B := toCommitList quorum commits
          let rho ← queryRhoList a m B quorum parties
          let R := groupCommit quorum commits rho
          let c ← ProbOracleComp.query (a, .sig (sk • g) R m)
          let shares := fun i =>
            partialSign (nonces i) (rho i) (shamirWeight params quorum i)
              (Shamir.share params r sk i) c
          let rep : FrostSignReply Party G F State :=
            { state := nextState
              honestCommits := fun i => if i ∈ quorum ∧ i ∉ I then some (honestC i) else none
              honestShares := fun i => if i ∈ quorum ∧ i ∉ I then some (shares i) else none }
          frostLoop params I g sk r a parties Badv rem' (m :: log) (some rep)
        else
          return false

/-- Single-round sequential `q`-signing-query salted FROST `EUF-CMA` experiment with master secret
key `sk` sampled uniformly from `F^*` (nonzero scalars); see module scope note. -/
@[expose] public noncomputable def frostExp {F Party G Salt M State : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ)
    (Badv : SaltedFrostOnline F Party G Salt M State params I) :
    ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ (Shamir.Randomness params))
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  frostLoop params I g (sk : F) r a (Finset.univ : Finset Party).toList Badv q [] none

/-- The `AI-ROM` single-round sequential `q`-signing-query `EUF-CMA` game for salted FROST, with
master secret key `sk` sampled uniformly from `F^*` (nonzero scalars); see module scope note. -/
@[expose] public noncomputable def frostGame {F Party G Salt M State : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M]
    {S : ℕ} (params : Shamir.Params F Party) (I : Finset Party) (g : G) (q : ℕ)
    (A : SaltedFrostAdversary F Party G Salt M State params I S) : Game :=
  airomGame (frostExp params I g q) A

/-- Key-only (`EUF-KOA`) salted FROST experiment (zero signing queries), with master secret key
`sk` sampled uniformly from `F^*` (nonzero scalars); see module scope note. -/
@[expose] public noncomputable def frostKoaExp {F Party G Salt M : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (Badv : SaltedFrostKoaOnline F Party G Salt M params I) :
    ProbOracleComp (fun _ : Salt × FrostROInput Party G M => F) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ (Shamir.Randomness params))
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let C := Shamir.Feldman.commit params g r (sk : F)
  let corruptShares : I → F := fun i => Shamir.share params r (sk : F) i.val
  let (m, sig) ← Badv ⟨C, corruptShares, a⟩
  let c ← ProbOracleComp.query (a, .sig ((sk : F) • g) sig.R m)
  return decide (sig.salt = a ∧ sig.z • g = sig.R + c • ((sk : F) • g))

/-- The `AI-ROM` key-only (`EUF-KOA`) game for salted FROST, with master secret key `sk` sampled
uniformly from `F^*` (nonzero scalars); see module scope note. -/
@[expose] public noncomputable def frostKoaGame {F Party G Salt M : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M]
    {S : ℕ} (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    (A : SaltedFrostKoaAdversary F Party G Salt M params I S) : Game :=
  airomGame (frostKoaExp params I g) A

/-! ### Experiment Query Bounds -/

private theorem isQueryBounded_frostLoop {F Party G Salt M State : Type}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq Salt] [DecidableEq M]
    {T : ℕ} (params : Shamir.Params F Party) (I : Finset Party) (g : G) (sk : F)
    (r : Shamir.Randomness params) (a : Salt) (parties : List Party)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List M) (reply : Option (FrostSignReply Party G F State)),
      (frostLoop params I g sk r a parties Badv rem log reply).IsQueryBounded
        ((rem + 1) * T + rem * (parties.length + 1) + 1)
  | rem, log, reply => by
    unfold frostLoop
    refine ((hB _).bind (m := rem * T + rem * (parties.length + 1) + 1) fun resp => ?_).mono ?_
    · cases resp with
      | forge m sig =>
        exact ((IsQueryBounded.query (a, FrostROInput.sig (sk • g) sig.R m)).bind
          fun _ => .pure _ 0).mono (by simp)
      | sign quorum m corruptCommits nextState =>
        cases rem with
        | zero => exact .pure _ _
        | succ rem' =>
          dsimp only
          by_cases hauth : params.threshold + 1 ≤ quorum.card
          · rw [ite_eq_left hauth]
            refine ((IsQueryBounded.sample ($ᵗ (Party → NoncePair F))).bind fun nonces =>
              (isQueryBounded_queryRhoList a m _ quorum parties).bind fun rho =>
                (IsQueryBounded.query (a, FrostROInput.sig (sk • g) _ m)).bind fun c =>
                  isQueryBounded_frostLoop params I g sk r a parties hB rem' (m :: log) _).mono ?_
            ring_nf
            omega
          · rw [ite_eq_right hauth]
            exact .pure _ _
    · ring_nf
      omega

/-- `frostExp` lifts a per-round `T`-query adversary to a
`((q + 1) * T + q * (|Party| + 1) + 1)`-query experiment. -/
public theorem isQueryBounded_frostExp {F Party G Salt M State : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq M]
    {q T : ℕ} (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    {Badv : SaltedFrostOnline F Party G Salt M State params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    (frostExp params I g q Badv).IsQueryBounded
      ((q + 1) * T + q * (Fintype.card Party + 1) + 1) := by
  unfold frostExp
  refine ((IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ (Shamir.Randomness params))).bind fun r =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        isQueryBounded_frostLoop params I g (sk : F) r a (Finset.univ : Finset Party).toList hB q
          [] none).mono ?_
  simp only [Finset.length_toList, Finset.card_univ]
  omega

/-- `frostKoaExp` lifts a `T`-query key-only adversary to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_frostKoaExp {F Party G Salt M : Type}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party]
    [AddCommGroup G] [Module F G] [DecidableEq G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    {T : ℕ} (params : Shamir.Params F Party) (I : Finset Party) (g : G)
    {Badv : SaltedFrostKoaOnline F Party G Salt M params I}
    (hB : ∀ c, (Badv c).IsQueryBounded T) :
    (frostKoaExp params I g Badv).IsQueryBounded (T + 1) := by
  unfold frostKoaExp
  refine ((IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ (Shamir.Randomness params))).bind fun r =>
      (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        (hB _).bind fun ⟨m, sig⟩ =>
          (IsQueryBounded.query (a, FrostROInput.sig ((sk : F) • g) sig.R m)).bind
            fun _ => .pure _ 0).mono ?_
  omega

end Cslib.Crypto.AIROM.SaltedFROST
