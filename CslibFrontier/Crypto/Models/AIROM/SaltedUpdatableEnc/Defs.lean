/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Logic.Relation

/-!
# Salted Random-Oracle Updatable Encryption: Definitions and Correctness

This module defines a ciphertext-dependent symmetric-epoch salted random-oracle updatable
encryption scheme over a random oracle `H : Salt x K x N -> BitString mLen`, together with its
token-graph corruption boundary, adaptive `IND$-CPA` security experiments and `AI-ROM` games, and
query bounds.

For a public uniform salt `a : Salt`, independent uniform epoch keys `ks : Fin E -> K`, fresh
nonce `r : N`, and message `m : BitString mLen`:
* `ueEnc a k H r m = { nonce := r, body := m + H (a, k, r) }`.
* `ueDec a k H ct = ct.body + H (a, k, ct.nonce)`.
* `ueTokGen a kSrc kDst H rSrc rDst = { targetNonce := rDst, padDiff := H (a, kSrc, rSrc) +
  H (a, kDst, rDst) }`.
* `ueUpdate tok ct = { nonce := tok.targetNonce, body := ct.body + tok.padDiff }`.

Update tokens are ciphertext-dependent (scoped to a single source nonce `rSrc` rather than being
ciphertext-independent epoch tokens). An untrusted storage server holding `tok` refreshes
ciphertexts from epoch `src` to epoch `dst` without decrypting. Across any sequence of epochs and
nonces, `ueUpdatePath` reproduces the exact ciphertext of a fresh encryption in the final epoch and
preserves the decrypted plaintext.

The epoch-corruption boundary is expressed via the undirected token-graph component
`ueComponent tokSet eStar` of a challenge epoch `eStar : Fin E`: both `corrupt` and the permitted
token-edge set `tokSet` are fixed statically, and security holds whenever no corrupted epoch `e` in
`corrupt` is reachable from `eStar` along revealed token edges `tokSet`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UEDomain`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UECiphertext`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UEToken`: oracle domain, ciphertexts, and update tokens.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueEnc`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueDec`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueTokGen`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueUpdate`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueUpdatePath`: pure primitives and multi-epoch update.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueEncM`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueTokGenM`: oracle-query implementations.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueTokAdj`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueReachable`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueComponent`: token-graph reachability and component.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UECpaQuery`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UECpaReply`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UECpaAction`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UECpaInput`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UECpaOnline`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.UECpaAdversary`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueCpaRealLoop`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueCpaIdealLoop`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueCpaRealExp`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueCpaIdealExp`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueCpaRealGame`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueCpaIdealGame`: adaptive `IND$-CPA` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueDec_enc`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueUpdate_tokGen_eq_enc`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueUpdate_tokGen_enc`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueDec_update_tokGen`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueUpdatePath_eq_enc`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueDec_updatePath`: exact single- and multi-epoch
  correctness.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueComponent_mem_iff_of_mem_tokSet`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueComponent_disjoint_corrupt_iff`: closure and
  corruption-isolation properties of the token-graph component.
* `Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_ueCpaRealExp`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.isQueryBounded_ueCpaIdealExp`,
  `Cslib.Crypto.AIROM.SaltedUpdatableEnc.ueCpa_advantage_eq_zero_of_queries_zero`: query bounds
  and exact `q = 0` zero-advantage edge case.
-/

namespace Cslib.Crypto.AIROM.SaltedUpdatableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Domain, Ciphertexts, Update Tokens, and Primitives -/

/-- Salted random-oracle domain `Salt x K x N` for epoch-keyed updatable encryption. -/
public abbrev UEDomain (Salt K N : Type) : Type :=
  Salt × K × N

/-- Updatable encryption ciphertext carrying a public nonce and XOR-masked message body. -/
public structure UECiphertext (N : Type) (mLen : ℕ) where
  /-- Public nonce selecting the per-ciphertext mask `H (a, k, nonce)`. -/
  nonce : N
  /-- Masked message `m + H (a, k, nonce)` (bitwise XOR on `BitString mLen`). -/
  body : BitString mLen
  deriving DecidableEq

/-- Equivalence between `UECiphertext N mLen` and `N x BitString mLen`. -/
@[expose] public def UECiphertext.equivProd (N : Type) (mLen : ℕ) :
    UECiphertext N mLen ≃ N × BitString mLen where
  toFun ct := (ct.nonce, ct.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance {N : Type} [Fintype N] {mLen : ℕ} : Fintype (UECiphertext N mLen) :=
  Fintype.ofEquiv (N × BitString mLen) (UECiphertext.equivProd N mLen).symm

public instance {N : Type} [Nonempty N] {mLen : ℕ} : Nonempty (UECiphertext N mLen) :=
  ⟨⟨Classical.arbitrary N, 0⟩⟩

/-- Server-side update token shifting a ciphertext from one epoch/nonce pair to another. -/
public structure UEToken (N : Type) (mLen : ℕ) where
  /-- Fresh target nonce placed on the updated ciphertext. -/
  targetNonce : N
  /-- Pad difference `H (a, kSrc, rSrc) + H (a, kDst, targetNonce)`. -/
  padDiff : BitString mLen
  deriving DecidableEq

/-- Equivalence between `UEToken N mLen` and `N x BitString mLen`. -/
@[expose] public def UEToken.equivProd (N : Type) (mLen : ℕ) :
    UEToken N mLen ≃ N × BitString mLen where
  toFun tok := (tok.targetNonce, tok.padDiff)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance {N : Type} [Fintype N] {mLen : ℕ} : Fintype (UEToken N mLen) :=
  Fintype.ofEquiv (N × BitString mLen) (UEToken.equivProd N mLen).symm

public instance {N : Type} [Nonempty N] {mLen : ℕ} : Nonempty (UEToken N mLen) :=
  ⟨⟨Classical.arbitrary N, 0⟩⟩

/-- Encrypt `m` under public salt `a`, epoch key `k`, oracle `H`, and nonce `r`. -/
@[expose] public def ueEnc {Salt K N : Type} {mLen : ℕ} (a : Salt) (k : K)
    (H : UEDomain Salt K N → BitString mLen) (r : N) (m : BitString mLen) :
    UECiphertext N mLen :=
  ⟨r, m + H (a, k, r)⟩

/-- Decrypt ciphertext `ct` under public salt `a`, epoch key `k`, and oracle `H`. -/
@[expose] public def ueDec {Salt K N : Type} {mLen : ℕ} (a : Salt) (k : K)
    (H : UEDomain Salt K N → BitString mLen) (ct : UECiphertext N mLen) :
    BitString mLen :=
  ct.body + H (a, k, ct.nonce)

/-- Generate an update token mapping `(kSrc, rSrc)` to `(kDst, rDst)`. -/
@[expose] public def ueTokGen {Salt K N : Type} {mLen : ℕ} (a : Salt) (kSrc kDst : K)
    (H : UEDomain Salt K N → BitString mLen) (rSrc rDst : N) :
    UEToken N mLen :=
  ⟨rDst, H (a, kSrc, rSrc) + H (a, kDst, rDst)⟩

/-- Apply an update token to a ciphertext without decrypting or learning the epoch keys. -/
@[expose] public def ueUpdate {N : Type} {mLen : ℕ}
    (tok : UEToken N mLen) (ct : UECiphertext N mLen) :
    UECiphertext N mLen :=
  ⟨tok.targetNonce, ct.body + tok.padDiff⟩

/-- **Decryption correctness.** Decrypting an honest encryption always recovers `m`. -/
@[simp] public theorem ueDec_enc {Salt K N : Type} {mLen : ℕ} (a : Salt) (k : K)
    (H : UEDomain Salt K N → BitString mLen) (r : N) (m : BitString mLen) :
    ueDec a k H (ueEnc a k H r m) = m :=
  BitString.add_cancel_right m (H (a, k, r))

/-- **Re-encryption equivalence.** Updating `ct` with an honest token yields the exact fresh
encryption of `ueDec a kSrc H ct` under epoch key `kDst` and nonce `rDst`. -/
public theorem ueUpdate_tokGen_eq_enc {Salt K N : Type} {mLen : ℕ} (a : Salt) (kSrc kDst : K)
    (H : UEDomain Salt K N → BitString mLen) (ct : UECiphertext N mLen) (rDst : N) :
    ueUpdate (ueTokGen a kSrc kDst H ct.nonce rDst) ct =
      ueEnc a kDst H rDst (ueDec a kSrc H ct) := by
  simp only [ueUpdate, ueTokGen, ueEnc, ueDec]
  congr 1
  exact (add_assoc ct.body (H (a, kSrc, ct.nonce)) (H (a, kDst, rDst))).symm

/-- Updating an honest encryption under `(kSrc, rSrc)` yields the exact encryption under
`(kDst, rDst)`. -/
@[simp] public theorem ueUpdate_tokGen_enc {Salt K N : Type} {mLen : ℕ} (a : Salt) (kSrc kDst : K)
    (H : UEDomain Salt K N → BitString mLen) (rSrc rDst : N) (m : BitString mLen) :
    ueUpdate (ueTokGen a kSrc kDst H rSrc rDst) (ueEnc a kSrc H rSrc m) =
      ueEnc a kDst H rDst m := by
  exact (ueUpdate_tokGen_eq_enc a kSrc kDst H (ueEnc a kSrc H rSrc m) rDst).trans
    (by rw [ueDec_enc])

/-- **Update correctness.** Updating a ciphertext from `kSrc` to `kDst` preserves decryption. -/
@[simp] public theorem ueDec_update_tokGen {Salt K N : Type} {mLen : ℕ} (a : Salt) (kSrc kDst : K)
    (H : UEDomain Salt K N → BitString mLen) (ct : UECiphertext N mLen) (rDst : N) :
    ueDec a kDst H (ueUpdate (ueTokGen a kSrc kDst H ct.nonce rDst) ct) =
      ueDec a kSrc H ct := by
  rw [ueUpdate_tokGen_eq_enc, ueDec_enc]

/-- Sequentially update a ciphertext starting at epoch `eSrc` across a list of `(epoch, nonce)`
hops using honest epoch-transition tokens. -/
@[expose] public def ueUpdatePath {Salt K N : Type} {E mLen : ℕ} (a : Salt)
    (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen) :
    Fin E → UECiphertext N mLen → List (Fin E × N) → Fin E × UECiphertext N mLen
  | eSrc, ct, [] => (eSrc, ct)
  | eSrc, ct, (eNext, rNext) :: rest =>
    let tok := ueTokGen a (ks eSrc) (ks eNext) H ct.nonce rNext
    ueUpdatePath a ks H eNext (ueUpdate tok ct) rest

/-- **Multi-epoch update equivalence.** Updating a ciphertext across any finite sequence of epochs
and nonces produces the exact encryption of its plaintext in the final epoch and nonce. -/
public theorem ueUpdatePath_eq_enc {Salt K N : Type} {E mLen : ℕ} (a : Salt)
    (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen) :
    ∀ (eSrc : Fin E) (ct : UECiphertext N mLen) (path : List (Fin E × N)),
      let res := ueUpdatePath a ks H eSrc ct path
      res.2 = ueEnc a (ks res.1) H res.2.nonce (ueDec a (ks eSrc) H ct)
  | eSrc, ct, [] => by
    simp only [ueUpdatePath, ueEnc, ueDec]
    cases ct with
    | mk nonce body => simp [BitString.add_cancel_right]
  | eSrc, ct, (eNext, rNext) :: rest => by
    simp only [ueUpdatePath]
    have hstep := ueUpdatePath_eq_enc a ks H eNext
      (ueUpdate (ueTokGen a (ks eSrc) (ks eNext) H ct.nonce rNext) ct) rest
    simpa only [ueDec_update_tokGen] using hstep

/-- **Multi-epoch decryption correctness.** Updating any ciphertext across any finite sequence of
epochs preserves its decrypted plaintext under the final epoch key. -/
public theorem ueDec_updatePath {Salt K N : Type} {E mLen : ℕ} (a : Salt)
    (ks : Fin E → K) (H : UEDomain Salt K N → BitString mLen)
    (eSrc : Fin E) (ct : UECiphertext N mLen) (path : List (Fin E × N)) :
    let res := ueUpdatePath a ks H eSrc ct path
    ueDec a (ks res.1) H res.2 = ueDec a (ks eSrc) H ct := by
  dsimp only
  rw [ueUpdatePath_eq_enc a ks H eSrc ct path, ueDec_enc]

/-! ### Oracle-Query Implementations -/

/-- One-query oracle implementation of salted updatable encryption. -/
@[expose] public noncomputable def ueEncM {Salt K N : Type} {mLen : ℕ} (a : Salt) (k : K)
    (r : N) (m : BitString mLen) :
    ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) (UECiphertext N mLen) := do
  let pad ← ProbOracleComp.query (a, k, r)
  return ⟨r, m + pad⟩

/-- Two-query oracle implementation of salted update-token generation. -/
@[expose] public noncomputable def ueTokGenM {Salt K N : Type} {mLen : ℕ} (a : Salt)
    (kSrc kDst : K) (rSrc rDst : N) :
    ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) (UEToken N mLen) := do
  let pSrc ← ProbOracleComp.query (a, kSrc, rSrc)
  let pDst ← ProbOracleComp.query (a, kDst, rDst)
  return ⟨rDst, pSrc + pDst⟩

/-- `ueEncM` makes at most one oracle query. -/
public theorem isQueryBounded_ueEncM {Salt K N : Type} {mLen : ℕ} (a : Salt) (k : K)
    (r : N) (m : BitString mLen) : (ueEncM a k r m).IsQueryBounded 1 := by
  unfold ueEncM
  simpa only [Nat.add_zero] using
    (IsQueryBounded.query (spec := fun _ : UEDomain Salt K N => BitString mLen) (a, k, r)).bind
      (m := 0) fun pad => OracleComp.IsCostBounded.pure (⟨r, m + pad⟩ : UECiphertext N mLen) 0

/-- `ueTokGenM` makes at most two oracle queries. -/
public theorem isQueryBounded_ueTokGenM {Salt K N : Type} {mLen : ℕ} (a : Salt)
    (kSrc kDst : K) (rSrc rDst : N) :
    (ueTokGenM (mLen := mLen) a kSrc kDst rSrc rDst).IsQueryBounded 2 := by
  unfold ueTokGenM
  exact ((IsQueryBounded.query (spec := fun _ : UEDomain Salt K N => BitString mLen)
      (a, kSrc, rSrc)).bind fun _ =>
    (IsQueryBounded.query (spec := fun _ : UEDomain Salt K N => BitString mLen)
      (a, kDst, rDst)).bind (m := 0) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

/-- Running `ueEncM` against a fixed oracle `H` agrees with `ueEnc`. -/
@[simp] public theorem run_ueEncM {Salt K N : Type} {mLen : ℕ}
    (H : UEDomain Salt K N → BitString mLen) (a : Salt) (k : K) (r : N) (m : BitString mLen) :
    (ueEncM a k r m).run (fun x => pure (H x)) = pure (ueEnc a k H r m) := by
  simp [ueEncM, ueEnc]

/-- Running `ueTokGenM` against a fixed oracle `H` agrees with `ueTokGen`. -/
@[simp] public theorem run_ueTokGenM {Salt K N : Type} {mLen : ℕ}
    (H : UEDomain Salt K N → BitString mLen) (a : Salt) (kSrc kDst : K) (rSrc rDst : N) :
    (ueTokGenM a kSrc kDst rSrc rDst).run (fun x => pure (H x)) =
      pure (ueTokGen a kSrc kDst H rSrc rDst) := by
  simp [ueTokGenM, ueTokGen]

/-! ### Token-Graph Reachability and Corruption Boundary -/

/-- Undirected adjacency induced by a finite set of revealed epoch-update token edges `tokSet`. -/
@[expose] public def ueTokAdj {E : ℕ} (tokSet : Finset (Fin E × Fin E))
    (e₁ e₂ : Fin E) : Prop :=
  (e₁, e₂) ∈ tokSet ∨ (e₂, e₁) ∈ tokSet

/-- Reachability between epochs along undirected chains of revealed update-token edges. -/
@[expose] public def ueReachable {E : ℕ} (tokSet : Finset (Fin E × Fin E)) :
    Fin E → Fin E → Prop :=
  Relation.ReflTransGen (ueTokAdj tokSet)

/-- `ueReachable` is symmetric. -/
public theorem ueReachable_symm {E : ℕ} {tokSet : Finset (Fin E × Fin E)} {e₁ e₂ : Fin E}
    (h : ueReachable tokSet e₁ e₂) : ueReachable tokSet e₂ e₁ :=
  by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih => exact Relation.ReflTransGen.head hadj.symm ih

/-- Connected component of epoch `eStar` in the undirected token graph induced by `tokSet`. -/
@[expose] public noncomputable def ueComponent {E : ℕ} (tokSet : Finset (Fin E × Fin E))
    (eStar : Fin E) : Finset (Fin E) :=
  open scoped Classical in Finset.univ.filter fun e => ueReachable tokSet eStar e

/-- Membership characterization for `ueComponent`. -/
@[simp] public theorem mem_ueComponent_iff {E : ℕ} {tokSet : Finset (Fin E × Fin E)}
    {eStar e : Fin E} : e ∈ ueComponent tokSet eStar ↔ ueReachable tokSet eStar e := by
  classical
  simp [ueComponent]

/-- The challenge epoch always lies in its own token-graph component. -/
public theorem self_mem_ueComponent {E : ℕ} (tokSet : Finset (Fin E × Fin E))
    (eStar : Fin E) : eStar ∈ ueComponent tokSet eStar := by
  simp [ueReachable, Relation.ReflTransGen.refl]

/-- `ueComponent` is closed under every revealed token edge in `tokSet`. -/
public theorem ueComponent_mem_iff_of_mem_tokSet {E : ℕ} {tokSet : Finset (Fin E × Fin E)}
    {eStar e₁ e₂ : Fin E} (hedge : (e₁, e₂) ∈ tokSet) :
    e₁ ∈ ueComponent tokSet eStar ↔ e₂ ∈ ueComponent tokSet eStar := by
  simp only [mem_ueComponent_iff]
  constructor
  · intro h
    exact h.tail (Or.inl hedge)
  · intro h
    exact h.tail (Or.inr hedge)

/-- `ueComponent tokSet eStar` is disjoint from `corrupt` iff no corrupted epoch is reachable from
`eStar` along `tokSet`. -/
public theorem ueComponent_disjoint_corrupt_iff {E : ℕ}
    (tokSet : Finset (Fin E × Fin E)) (corrupt : Finset (Fin E)) (eStar : Fin E) :
    Disjoint (ueComponent tokSet eStar) corrupt ↔
      ∀ e ∈ corrupt, ¬ ueReachable tokSet eStar e := by
  rw [Finset.disjoint_right]
  simp only [mem_ueComponent_iff]

/-! ### Adaptive `IND$-CPA` Experiments and `AI-ROM` Games -/

/-- Query issued by an adaptive updatable-encryption `IND$-CPA` adversary. -/
public inductive UECpaQuery (E : ℕ) (N : Type) (mLen : ℕ) where
  /-- Request a fresh-nonce encryption of `msg` in epoch `epoch`. -/
  | enc (epoch : Fin E) (msg : BitString mLen)
  /-- Request a fresh-target-nonce update token from `(src, srcNonce)` to `dst`. -/
  | upd (src dst : Fin E) (srcNonce : N)

/-- Challenger reply to a `UECpaQuery`. -/
public inductive UECpaReply (N : Type) (mLen : ℕ) where
  /-- Encryption reply carrying the freshly generated ciphertext. -/
  | enc (ct : UECiphertext N mLen)
  /-- Update-token reply (`none` when `(src, dst)` not in `tokSet`). -/
  | upd (tok : Option (UEToken N mLen))

/-- Round output of an adaptive updatable-encryption `IND$-CPA` adversary. -/
public inductive UECpaAction (E : ℕ) (N : Type) (mLen : ℕ) (State : Type) where
  /-- Submit an adaptive encryption or update-token query and store state `st`. -/
  | query (req : UECpaQuery E N mLen) (st : State)
  /-- Halt and output a distinguishing guess `b`. -/
  | guess (b : Bool)

/-- Input handed to an adaptive updatable-encryption `IND$-CPA` online adversary. -/
public structure UECpaInput (Salt K : Type) (E : ℕ) (corrupt : Finset (Fin E))
    (N State : Type) (mLen : ℕ) where
  /-- Public random-oracle salt. -/
  salt : Salt
  /-- Epoch keys disclosed for all statically corrupted epochs. -/
  corruptKeys : corrupt → K
  /-- Previous adversary state and challenger reply (`none` before the first round). -/
  last : Option (State × UECpaReply N mLen)

/-- Online callback type for an adaptive updatable-encryption `IND$-CPA` adversary. -/
public abbrev UECpaOnline (Salt K : Type) (E : ℕ) (corrupt : Finset (Fin E))
    (N State : Type) (mLen : ℕ) : Type :=
  UECpaInput Salt K E corrupt N State mLen →
    ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) (UECpaAction E N mLen State)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive updatable-encryption `IND$-CPA`. -/
public abbrev UECpaAdversary (Salt K : Type) (E : ℕ) (corrupt : Finset (Fin E))
    (N State : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (UEDomain Salt K N) (BitString mLen) S
    (UECpaInput Salt K E corrupt N State mLen) (UECpaAction E N mLen State)

/-- Adaptive `rem`-query real `IND$-CPA` loop for salted updatable encryption. -/
@[expose] public noncomputable def ueCpaRealLoop {Salt K N State : Type} {E mLen : ℕ}
    [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    (a : Salt) (ks : Fin E → K) (B : UECpaOnline Salt K E corrupt N State mLen) :
    ℕ → Option (State × UECpaReply N mLen) →
      ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) Bool
  | rem, last => do
    match ← B ⟨a, fun e => ks e.val, last⟩ with
    | .guess b => return b
    | .query req st =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        match req with
        | .enc e m =>
          let r ← ProbOracleComp.sample ($ᵗ N)
          let ct ← ueEncM a (ks e) r m
          ueCpaRealLoop corrupt tokSet a ks B rem' (some (st, .enc ct))
        | .upd e₁ e₂ r₁ =>
          if (e₁, e₂) ∈ tokSet then
            let r₂ ← ProbOracleComp.sample ($ᵗ N)
            let tok ← ueTokGenM a (ks e₁) (ks e₂) r₁ r₂
            ueCpaRealLoop corrupt tokSet a ks B rem' (some (st, .upd (some tok)))
          else
            ueCpaRealLoop corrupt tokSet a ks B rem' (some (st, .upd none))

/-- Adaptive `rem`-query ideal `IND$-CPA` loop: replaces every encryption and permitted update
token in the target component `U` with a fresh uniform nonce and pad, leaving queries outside `U`
unchanged. -/
@[expose] public noncomputable def ueCpaIdealLoop {Salt K N State : Type} {E mLen : ℕ}
    [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) (B : UECpaOnline Salt K E corrupt N State mLen) :
    ℕ → Option (State × UECpaReply N mLen) →
      ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) Bool
  | rem, last => do
    match ← B ⟨a, fun e => ks e.val, last⟩ with
    | .guess b => return b
    | .query req st =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        match req with
        | .enc e m =>
          let r ← ProbOracleComp.sample ($ᵗ N)
          if e ∈ U then
            let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
            ueCpaIdealLoop corrupt tokSet U a ks B rem' (some (st, .enc ⟨r, u⟩))
          else
            let ct ← ueEncM a (ks e) r m
            ueCpaIdealLoop corrupt tokSet U a ks B rem' (some (st, .enc ct))
        | .upd e₁ e₂ r₁ =>
          if (e₁, e₂) ∈ tokSet then
            let r₂ ← ProbOracleComp.sample ($ᵗ N)
            if e₁ ∈ U then
              let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
              ueCpaIdealLoop corrupt tokSet U a ks B rem' (some (st, .upd (some ⟨r₂, u⟩)))
            else
              let tok ← ueTokGenM a (ks e₁) (ks e₂) r₁ r₂
              ueCpaIdealLoop corrupt tokSet U a ks B rem' (some (st, .upd (some tok)))
          else
            ueCpaIdealLoop corrupt tokSet U a ks B rem' (some (st, .upd none))

/-- Real `q`-query `IND$-CPA` experiment for salted updatable encryption. -/
@[expose] public noncomputable def ueCpaRealExp {Salt K N State : Type} {E mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (q : ℕ)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ks ← ProbOracleComp.sample ($ᵗ (Fin E → K))
  ueCpaRealLoop corrupt tokSet a ks B q none

/-- Ideal `q`-query `IND$-CPA` experiment for challenge epoch `eStar`, replacing all responses in
`ueComponent tokSet eStar` with independent uniform nonces and pads. -/
@[expose] public noncomputable def ueCpaIdealExp {Salt K N State : Type} {E mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E) (q : ℕ)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    ProbOracleComp (fun _ : UEDomain Salt K N => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ks ← ProbOracleComp.sample ($ᵗ (Fin E → K))
  ueCpaIdealLoop corrupt tokSet (ueComponent tokSet eStar) a ks B q none

/-- Real `AI-ROM` `IND$-CPA` game for salted updatable encryption. -/
@[expose] public noncomputable def ueCpaRealGame {Salt K N State : Type} {E mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (q : ℕ)
    (A : UECpaAdversary Salt K E corrupt N State mLen S) : Game :=
  airomGame (ueCpaRealExp corrupt tokSet q) A

/-- Ideal `AI-ROM` `IND$-CPA` game for salted updatable encryption. -/
@[expose] public noncomputable def ueCpaIdealGame {Salt K N State : Type} {E mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype N] [Nonempty N] [DecidableEq N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E) (q : ℕ)
    (A : UECpaAdversary Salt K E corrupt N State mLen S) : Game :=
  airomGame (ueCpaIdealExp corrupt tokSet eStar q) A

/-! ### Query Bounds and Exact Zero-Query Edge Case -/

/-- Query bound for one round of an adaptive `IND$-CPA` loop calling a `T`-query adversary. -/
public theorem isQueryBounded_ueCpaStep {ι α N State : Type} {E mLen T rem : ℕ}
    (adv : ProbOracleComp (fun _ : ι => α) (UECpaAction E N mLen State))
    (hadv : adv.IsQueryBounded T)
    (cont : UECpaQuery E N mLen → State → ProbOracleComp (fun _ : ι => α) Bool)
    (hcont : ∀ req st, (cont req st).IsQueryBounded ((rem + 1) * T + 2 * rem + 2)) :
    (adv >>= fun
      | .guess b => pure b
      | .query req st => cont req st).IsQueryBounded ((rem + 1 + 1) * T + 2 * (rem + 1)) := by
  refine (hadv.bind (m := (rem + 1) * T + 2 * rem + 2) fun act => ?_).mono (by
    have hT : (rem + 1 + 1) * T = (rem + 1) * T + T := by
      rw [Nat.add_mul, Nat.one_mul]
    omega)
  cases act with
  | guess b => exact (OracleComp.IsCostBounded.pure b 0).mono (by omega)
  | query req st => exact hcont req st

/-- `ueCpaRealLoop` lifts a `T`-query adversary to a `((rem + 1) * T + 2 * rem)`-query program. -/
public theorem isQueryBounded_ueCpaRealLoop {Salt K N State : Type} {E mLen T : ℕ}
    [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    (a : Salt) (ks : Fin E → K) {B : UECpaOnline Salt K E corrupt N State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (last : Option (State × UECpaReply N mLen)),
      (ueCpaRealLoop corrupt tokSet a ks B rem last).IsQueryBounded ((rem + 1) * T + 2 * rem)
  | 0, _ => by
    unfold ueCpaRealLoop
    refine ((hB _).bind (m := 0) fun act => ?_).mono (by omega)
    cases act <;> exact OracleComp.IsCostBounded.pure _ 0
  | rem + 1, _ => by
    unfold ueCpaRealLoop
    refine isQueryBounded_ueCpaStep _ (hB _) _ fun req st => ?_
    cases req with
    | enc e m =>
      exact ((IsQueryBounded.sample ($ᵗ N)).bind fun r =>
        (isQueryBounded_ueEncM a (ks e) r m).bind fun ct =>
          isQueryBounded_ueCpaRealLoop corrupt tokSet a ks hB rem (some (st, .enc ct))).mono
        (by omega)
    | upd e₁ e₂ r₁ =>
      dsimp only
      split_ifs
      · exact ((IsQueryBounded.sample ($ᵗ N)).bind fun r₂ =>
          (isQueryBounded_ueTokGenM a (ks e₁) (ks e₂) r₁ r₂).bind fun tok =>
            isQueryBounded_ueCpaRealLoop corrupt tokSet a ks hB rem
              (some (st, .upd (some tok)))).mono (by omega)
      · exact (isQueryBounded_ueCpaRealLoop corrupt tokSet a ks hB rem
          (some (st, .upd none))).mono (by omega)

private theorem isQueryBounded_ueCpaIdealLoop {Salt K N State : Type} {E mLen T : ℕ}
    [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (U : Finset (Fin E))
    (a : Salt) (ks : Fin E → K) {B : UECpaOnline Salt K E corrupt N State mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (last : Option (State × UECpaReply N mLen)),
      (ueCpaIdealLoop corrupt tokSet U a ks B rem last).IsQueryBounded ((rem + 1) * T + 2 * rem)
  | 0, _ => by
    unfold ueCpaIdealLoop
    refine ((hB _).bind (m := 0) fun act => ?_).mono (by omega)
    cases act <;> exact OracleComp.IsCostBounded.pure _ 0
  | rem + 1, _ => by
    unfold ueCpaIdealLoop
    refine isQueryBounded_ueCpaStep _ (hB _) _ fun req st => ?_
    cases req with
    | enc e m =>
      dsimp only
      refine ((IsQueryBounded.sample ($ᵗ N)).bind (m := (rem + 1) * T + 2 * rem + 1)
        fun r => ?_).mono (by omega)
      split_ifs
      · exact ((IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun u =>
          isQueryBounded_ueCpaIdealLoop corrupt tokSet U a ks hB rem
            (some (st, .enc ⟨r, u⟩))).mono (by omega)
      · exact ((isQueryBounded_ueEncM a (ks e) r m).bind fun ct =>
          isQueryBounded_ueCpaIdealLoop corrupt tokSet U a ks hB rem
            (some (st, .enc ct))).mono (by omega)
    | upd e₁ e₂ r₁ =>
      dsimp only
      split_ifs
      · exact ((IsQueryBounded.sample ($ᵗ N)).bind fun r₂ =>
          (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun u =>
            isQueryBounded_ueCpaIdealLoop corrupt tokSet U a ks hB rem
              (some (st, .upd (some ⟨r₂, u⟩)))).mono (by omega)
      · exact ((IsQueryBounded.sample ($ᵗ N)).bind fun r₂ =>
          (isQueryBounded_ueTokGenM a (ks e₁) (ks e₂) r₁ r₂).bind fun tok =>
            isQueryBounded_ueCpaIdealLoop corrupt tokSet U a ks hB rem
              (some (st, .upd (some tok)))).mono (by omega)
      · exact (isQueryBounded_ueCpaIdealLoop corrupt tokSet U a ks hB rem
          (some (st, .upd none))).mono (by omega)

/-- `ueCpaRealExp` lifts a `T`-query adversary to a `((q + 1) * T + 2 * q)`-query program. -/
public theorem isQueryBounded_ueCpaRealExp {Salt K N State : Type} {E mLen q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E))
    {B : UECpaOnline Salt K E corrupt N State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (ueCpaRealExp corrupt tokSet q B).IsQueryBounded ((q + 1) * T + 2 * q) := by
  unfold ueCpaRealExp
  simpa only [Nat.zero_add] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin E → K))).bind fun ks =>
      isQueryBounded_ueCpaRealLoop corrupt tokSet a ks hB q none

/-- `ueCpaIdealExp` lifts a `T`-query adversary to a `((q + 1) * T + 2 * q)`-query program. -/
public theorem isQueryBounded_ueCpaIdealExp {Salt K N State : Type} {E mLen q T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    {B : UECpaOnline Salt K E corrupt N State mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    (ueCpaIdealExp corrupt tokSet eStar q B).IsQueryBounded ((q + 1) * T + 2 * q) := by
  unfold ueCpaIdealExp
  simpa only [Nat.zero_add] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin E → K))).bind fun ks =>
      isQueryBounded_ueCpaIdealLoop corrupt tokSet (ueComponent tokSet eStar) a ks hB q none

/-- With `q = 0` adaptive queries, `ueCpaRealExp` and `ueCpaIdealExp` are identical games against
every oracle distribution `mu`. -/
public theorem ueCpa_advantage_eq_zero_of_queries_zero {Salt K N State : Type} {E mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [Fintype N] [Nonempty N]
    (mu : PMF (UEDomain Salt K N → BitString mLen))
    (corrupt : Finset (Fin E)) (tokSet : Finset (Fin E × Fin E)) (eStar : Fin E)
    (B : UECpaOnline Salt K E corrupt N State mLen) :
    Game.advantage (evalAgainstOracle mu (ueCpaRealExp corrupt tokSet 0 B))
      (evalAgainstOracle mu (ueCpaIdealExp corrupt tokSet eStar 0 B)) = 0 := by
  have heq : ueCpaRealExp corrupt tokSet 0 B = ueCpaIdealExp corrupt tokSet eStar 0 B := by
    unfold ueCpaRealExp ueCpaIdealExp ueCpaRealLoop ueCpaIdealLoop
    rfl
  rw [heq, Game.advantage_self]

end Cslib.Crypto.AIROM.SaltedUpdatableEnc
