/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Salted Random-Oracle Revocable Identity-Based Encryption: Definitions and Correctness

Boneh-Franklin-style salted random-oracle Revocable Identity-Based Encryption (RIBE) over a finite
field `F`, `F`-modules `G1`, `G2`, `Gt`, and bilinear pairing `pair : G1 ->_l[F] G2 ->_l[F] Gt`:

* Master keypair: `msk : F` (drawn from `F*` in games) and `mpk = msk * g1 : G1`.
* Domain-separated salted RO `H : Salt x RevIbeTag Id Epoch G1 Gt -> G2 x BitString mLen`:
  `Q_id = (H (a, .idHash id)).1`, `Q_{id, ep} = (H (a, .epHash id ep)).1`, and
  `pad = (H (a, .padHash id ep u K)).2`.
* Long-term key `sk_id = msk * Q_id`, epoch key update `ku_{id, ep} = some (msk * Q_{id, ep})`
  (or `none` if revoked), decryption key `dk = sk_id + ku_{id, ep}`, encryption
  `(r * g1, m + pad)` with `K = r * pair mpk (Q_id + Q_{id, ep})`, and decryption
  `ct.body + (H (a, .padHash id ep ct.eph (pair ct.eph dk))).2`.

Defines the scheme, revocation persistence, exact decryption correctness, adaptive `IND-RID-CPA`
real-vs-random and left-vs-right experiments and `AI-ROM` games, and query bounds.

### Adaptive `IND-RID-CPA` Admissibility Model

Key updates are accessed through a revocation-gated per-`(id, epoch)` `keyUpdate` oracle (returning
`none` whenever `revIbeIsRevoked revLog id ep = true`). The experiment enforces standard adaptive
revocation admissibility across both phases:

* A Phase 1 `.challenge id ep` is rejected (`.halt false`) whenever
  `id in skLog` and (`(id, ep) in kuLog` or `revIbeIsRevoked revLog id ep = false`) -- that is, if
  the adversary already extracted `sk_id`, then `id` must already be revoked at or before `ep` and
  `ku_{id, ep}` must never have been issued prior to revocation.
* In Phase 2, `.extract chalId` returns `.extracted none` whenever
  `(chalId, chalEp) in kuLog` or `revIbeIsRevoked revLog chalId chalEp = false`, and
  `.keyUpdate id ep` returns `.keyUpdated none` whenever
  `revIbeIsRevoked revLog id ep` or (`id = chalId`, `ep = chalEp`, and `chalId in skLog`).
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Domain, Range, Ciphertext, and Adversary Types -/

/-- Domain-separated query tag for the salted revocable IBE random oracle:
`idHash` maps an identity to a `G2` point, `epHash` maps an `(id, ep)` pair to a `G2` point,
and `padHash` derives the one-time encryption mask from `(id, ep, eph, shared)`. -/
public inductive RevIbeTag (Id Epoch G₁ Gₜ : Type) where
  /-- Identity hash-to-group tag for long-term secret key extraction. -/
  | idHash (id : Id)
  /-- Epoch-identity hash-to-group tag for epoch key updates. -/
  | epHash (id : Id) (ep : Epoch)
  /-- Mask derivation tag binding `(id, ep, eph, shared)`. -/
  | padHash (id : Id) (ep : Epoch) (eph : G₁) (shared : Gₜ)
  deriving DecidableEq

/-- Equivalence flattening `RevIbeTag` to a sum of products for `Fintype`. -/
@[expose] public def RevIbeTag.equiv (Id Epoch G₁ Gₜ : Type) :
    RevIbeTag Id Epoch G₁ Gₜ ≃ Id ⊕ (Id × Epoch) ⊕ (Id × Epoch × G₁ × Gₜ) where
  toFun
    | .idHash id => .inl id
    | .epHash id ep => .inr (.inl (id, ep))
    | .padHash id ep eph shared => .inr (.inr (id, ep, eph, shared))
  invFun
    | .inl id => .idHash id
    | .inr (.inl (id, ep)) => .epHash id ep
    | .inr (.inr (id, ep, eph, shared)) => .padHash id ep eph shared
  left_inv
    | .idHash _ => rfl
    | .epHash _ _ => rfl
    | .padHash _ _ _ _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (_, _, _, _)) => rfl

public instance {Id Epoch G₁ Gₜ : Type} [Fintype Id] [Fintype Epoch] [Fintype G₁] [Fintype Gₜ] :
    Fintype (RevIbeTag Id Epoch G₁ Gₜ) :=
  Fintype.ofEquiv _ (RevIbeTag.equiv Id Epoch G₁ Gₜ).symm

/-- Full domain `Salt x RevIbeTag Id Epoch G1 Gt` of the salted revocable IBE random oracle. -/
public abbrev RevIbeDomain (Salt Id Epoch G₁ Gₜ : Type) : Type :=
  Salt × RevIbeTag Id Epoch G₁ Gₜ

/-- Joint range `G2 x BitString mLen` of the salted revocable IBE random oracle:
`.1` supplies hash-to-group outputs in `G2` and `.2` supplies encryption masks in
`BitString mLen`. -/
public abbrev RevIbeRange (G₂ : Type) (mLen : ℕ) : Type :=
  G₂ × BitString mLen

/-- Ciphertext of the salted Boneh-Franklin revocable IBE scheme. -/
public structure RevIbeCiphertext (G₁ : Type) (mLen : ℕ) where
  /-- Ephemeral group element `u = r * g1`. -/
  eph : G₁
  /-- XOR-masked message `m + H_pad(a, id, ep, u, K)`. -/
  body : BitString mLen
  deriving DecidableEq

/-- Per-round reply returned by the adaptive `IND-RID-CPA` challenger. -/
public inductive RevIbeReply (G₁ G₂ : Type) (mLen : ℕ) where
  /-- Initial round before any oracle query. -/
  | init
  /-- Reply to a private-key extraction query (`none` if disallowed post-challenge). -/
  | extracted (sk : Option G₂)
  /-- Reply to an epoch key-update query (`none` if revoked or disallowed post-challenge). -/
  | keyUpdated (ku : Option G₂)
  /-- Acknowledgement of a revocation query. -/
  | revoked
  /-- Challenge ciphertext delivered after an admissible challenge query. -/
  | challenged (ct : RevIbeCiphertext G₁ mLen)
  deriving DecidableEq

/-- Per-round input delivered to an adaptive `IND-RID-CPA` adversary. -/
public structure RevIbeInput (Salt G₁ G₂ State : Type) (mLen : ℕ) where
  /-- Public per-instance salt. -/
  salt : Salt
  /-- Master public key `mpk = msk * g1`. -/
  mpk : G₁
  /-- Carried adversary state (`none` on the initial round). -/
  state : Option State
  /-- Reply from the previous oracle call or challenge. -/
  reply : RevIbeReply G₁ G₂ mLen

/-- Adaptive `IND-RID-CPA` adversary action. -/
public inductive RevIbeAction (Id Epoch State Req : Type) where
  /-- Request long-term private key `sk_id`. -/
  | extract (id : Id) (nextState : State)
  /-- Request epoch key update `ku_{id, ep}`. -/
  | keyUpdate (id : Id) (ep : Epoch) (nextState : State)
  /-- Revoke identity `id` from epoch `ep` onwards. -/
  | revoke (id : Id) (ep : Epoch) (nextState : State)
  /-- Submit challenge `(id, ep, req)` (admissible once, during Phase 1). -/
  | challenge (id : Id) (ep : Epoch) (req : Req) (nextState : State)
  /-- Halt and output distinguishing guess `b`. -/
  | guess (b : Bool)

/-- Online adaptive `IND-RID-CPA` adversary callback. -/
public abbrev RevIbeOnline (Salt Id Epoch G₁ G₂ Gₜ State Req : Type) (mLen : ℕ) : Type :=
  RevIbeInput Salt G₁ G₂ State mLen →
    ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen)
      (RevIbeAction Id Epoch State Req)

/-- `(S, T)`-`AI-ROM` adaptive `IND-RID-CPA` adversary. -/
public abbrev RevIbeAdversary (Salt Id Epoch G₁ G₂ Gₜ State Req : Type) (mLen S : ℕ) : Type :=
  AIROMAdversary (RevIbeDomain Salt Id Epoch G₁ Gₜ) (RevIbeRange G₂ mLen) S
    (RevIbeInput Salt G₁ G₂ State mLen) (RevIbeAction Id Epoch State Req)

/-! ### Scheme Algorithms, Revocation Persistence, and Decryption Correctness -/

section Scheme

variable {F Salt Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Master public key `msk * g1` derived from master secret `msk : F`. -/
@[expose] public def revIbeMasterPK (g₁ : G₁) (msk : F) : G₁ :=
  msk • g₁

/-- Per-identity long-term private key `sk_id = msk * H_id(a, id)`. -/
@[expose] public def revIbeExtract
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (msk : F) (a : Salt) (id : Id) : G₂ :=
  msk • (H (a, .idHash id)).1

/-- Whether identity `id` is revoked at epoch `ep` under revocation log `revLog`
(a list of `(revokedId, revokeEpoch)` entries). -/
@[expose] public def revIbeIsRevoked [DecidableEq Id] [LE Epoch] [DecidableLE Epoch]
    (revLog : List (Id × Epoch)) (id : Id) (ep : Epoch) : Bool :=
  revLog.any fun p => decide (p.1 = id ∧ p.2 ≤ ep)

/-- Epoch key update `ku_{id, ep}`: returns `none` if `id` is revoked at epoch `ep`, and
`some (msk * H_ep(a, id, ep))` otherwise. -/
@[expose] public def revIbeKeyUpdate [DecidableEq Id] [LE Epoch] [DecidableLE Epoch]
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (msk : F) (a : Salt) (revLog : List (Id × Epoch)) (id : Id) (ep : Epoch) : Option G₂ :=
  if revIbeIsRevoked revLog id ep then none else some (msk • (H (a, .epHash id ep)).1)

/-- Combine per-identity private key `skId` with epoch key update `kuEp` to form the epoch
decryption key `skId + kuEp` (failing with `none` when `kuEp = none`). -/
@[expose] public def revIbeDeriveDecKey (skId : G₂) (kuEp : Option G₂) : Option G₂ :=
  kuEp.map fun ku => skId + ku

/-- Encrypt `m` to identity `id` in epoch `ep` under master public key `mpk`, public salt `a`,
and ephemeral scalar `r : F`. -/
@[expose] public def revIbeEncrypt (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (mpk : G₁) (a : Salt) (id : Id) (ep : Epoch) (r : F) (m : BitString mLen) :
    RevIbeCiphertext G₁ mLen :=
  let u := r • g₁
  let shared := r • pair mpk ((H (a, .idHash id)).1 + (H (a, .epHash id ep)).1)
  ⟨u, m + (H (a, .padHash id ep u shared)).2⟩

/-- Decrypt ciphertext `ct` for `(id, ep)` using epoch decryption key `dk : G2`. -/
@[expose] public def revIbeDecrypt (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (a : Salt) (id : Id) (ep : Epoch) (dk : G₂) (ct : RevIbeCiphertext G₁ mLen) :
    BitString mLen :=
  ct.body + (H (a, .padHash id ep ct.eph (pair ct.eph dk))).2

/-- **Revocation Persistence.** Once `id` is revoked at epoch `ep1`, it remains revoked at every
later epoch `ep2 >= ep1`. -/
public theorem revIbeIsRevoked_mono [DecidableEq Id] [Preorder Epoch] [DecidableLE Epoch]
    {revLog : List (Id × Epoch)} {id : Id} {ep₁ ep₂ : Epoch}
    (hrev : revIbeIsRevoked revLog id ep₁ = true) (hle : ep₁ ≤ ep₂) :
    revIbeIsRevoked revLog id ep₂ = true := by
  simp only [revIbeIsRevoked, List.any_eq_true, decide_eq_true_eq] at hrev ⊢
  rcases hrev with ⟨p, hp, hid, hep⟩
  exact ⟨p, hp, hid, hep.trans hle⟩

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
/-- A revoked identity receives `none` from `revIbeKeyUpdate`. -/
@[simp] public theorem revIbeKeyUpdate_eq_none_of_revoked [DecidableEq Id] [LE Epoch]
    [DecidableLE Epoch]
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (msk : F) (a : Salt) {revLog : List (Id × Epoch)} {id : Id} {ep : Epoch}
    (hrev : revIbeIsRevoked revLog id ep = true) :
    revIbeKeyUpdate H msk a revLog id ep = none := by
  simp [revIbeKeyUpdate, hrev]

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
/-- A revoked identity cannot derive an epoch decryption key via `revIbeDeriveDecKey`. -/
public theorem revIbeDeriveDecKey_eq_none_of_revoked [DecidableEq Id] [LE Epoch]
    [DecidableLE Epoch]
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (msk : F) (a : Salt) {revLog : List (Id × Epoch)} {id : Id} {ep : Epoch}
    (hrev : revIbeIsRevoked revLog id ep = true) :
    revIbeDeriveDecKey (revIbeExtract H msk a id) (revIbeKeyUpdate H msk a revLog id ep) =
      none := by
  simp [revIbeDeriveDecKey, hrev]

/-- Exact algebraic decryption correctness given the combined decryption key
`dk = msk * H_id(a, id) + msk * H_ep(a, id, ep)`. -/
@[simp] public theorem revIbeDecrypt_encrypt_dk (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (msk r : F) (a : Salt) (id : Id) (ep : Epoch) (m : BitString mLen) :
    revIbeDecrypt pair H a id ep
      (revIbeExtract H msk a id + msk • (H (a, .epHash id ep)).1)
      (revIbeEncrypt pair g₁ H (revIbeMasterPK g₁ msk) a id ep r m) = m := by
  have hshared : pair (r • g₁) (revIbeExtract H msk a id + msk • (H (a, .epHash id ep)).1) =
      r • pair (revIbeMasterPK g₁ msk) ((H (a, .idHash id)).1 + (H (a, .epHash id ep)).1) := by
    rw [revIbeExtract, revIbeMasterPK, ← smul_add, map_smul, map_smul, LinearMap.smul_apply,
      map_smul, LinearMap.smul_apply, smul_comm]
  simp only [revIbeDecrypt, revIbeEncrypt, hshared, BitString.add_cancel_right]

/-- **Exact Decryption Correctness for Non-Revoked Identities Across Epochs.** Whenever `id` is
not revoked at epoch `ep`, deriving the decryption key from `revIbeExtract` and `revIbeKeyUpdate`
succeeds and decrypting any honest encryption for `(id, ep)` recovers `m` identically. -/
public theorem revIbeDecrypt_encrypt [DecidableEq Id] [LE Epoch] [DecidableLE Epoch]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : RevIbeDomain Salt Id Epoch G₁ Gₜ → RevIbeRange G₂ mLen)
    (msk r : F) (a : Salt) {revLog : List (Id × Epoch)} {id : Id} {ep : Epoch}
    (hnotrev : revIbeIsRevoked revLog id ep = false) (m : BitString mLen) :
    (revIbeDeriveDecKey (revIbeExtract H msk a id)
        (revIbeKeyUpdate H msk a revLog id ep)).map
      (fun dk => revIbeDecrypt pair H a id ep dk
        (revIbeEncrypt pair g₁ H (revIbeMasterPK g₁ msk) a id ep r m)) = some m := by
  simp [revIbeDeriveDecKey, revIbeKeyUpdate, hnotrev]

end Scheme

/-! ### Adaptive `IND-RID-CPA` Experiments and `AI-ROM` Games -/

/-- Outcome of Phase 1 (pre-challenge adaptive queries) of the `IND-RID-CPA` experiment. -/
public inductive RevIbePhase1Out (Id Epoch State Req : Type) where
  /-- Adversary halted early (or exhausted budget / submitted an inadmissible challenge). -/
  | halt (b : Bool)
  /-- Adversary submitted an admissible challenge `(id, ep, req)` carrying state and logs. -/
  | challenged (id : Id) (ep : Epoch) (req : Req) (nextState : State)
      (skLog : List Id) (kuLog : List (Id × Epoch)) (revLog : List (Id × Epoch))

section Experiments

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Phase 1 (pre-challenge) adaptive `IND-RID-CPA` query loop. Answers `extract`, `keyUpdate`
(refusing revoked identities), and `revoke` queries up to budget `rem`, and accepts a `.challenge`
on `(id, ep)` iff `id` is not in `skLog`, or (`revIbeIsRevoked revLog id ep = true` and `(id, ep)`
is not in `kuLog`). -/
@[expose] public def revIbePhase1Loop (g₁ : G₁) (msk : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ℕ → List Id → List (Id × Epoch) → List (Id × Epoch) →
      Option State → RevIbeReply G₁ G₂ mLen →
      ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen)
        (RevIbePhase1Out Id Epoch State Req)
  | rem, skLog, kuLog, revLog, st, rep => do
    match ← B ⟨a, msk • g₁, st, rep⟩ with
    | .guess b => return .halt b
    | .challenge id ep req st' =>
      if id ∈ skLog ∧ ((id, ep) ∈ kuLog ∨ revIbeIsRevoked revLog id ep = false) then
        return .halt false
      else return .challenged id ep req st' skLog kuLog revLog
    | .extract id st' =>
      match rem with
      | 0 => return .halt false
      | rem' + 1 =>
        let q ← ProbOracleComp.query (a, .idHash id)
        revIbePhase1Loop g₁ msk a B rem' (id :: skLog) kuLog revLog (some st')
          (.extracted (some (msk • q.1)))
    | .keyUpdate id ep st' =>
      match rem with
      | 0 => return .halt false
      | rem' + 1 =>
        if revIbeIsRevoked revLog id ep then
          revIbePhase1Loop g₁ msk a B rem' skLog kuLog revLog (some st') (.keyUpdated none)
        else
          let q ← ProbOracleComp.query (a, .epHash id ep)
          revIbePhase1Loop g₁ msk a B rem' skLog ((id, ep) :: kuLog) revLog (some st')
            (.keyUpdated (some (msk • q.1)))
    | .revoke id ep st' =>
      match rem with
      | 0 => return .halt false
      | rem' + 1 =>
        revIbePhase1Loop g₁ msk a B rem' skLog kuLog ((id, ep) :: revLog) (some st') .revoked

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Phase 2 (post-challenge) adaptive `IND-RID-CPA` query loop for challenge `(chalId, chalEp)`.
Enforces revocation admissibility: `extract chalId` is refused if `(chalId, chalEp)` is in `kuLog`
or `revIbeIsRevoked revLog chalId chalEp = false`, and `keyUpdate id ep` is refused if
`revIbeIsRevoked revLog id ep` or (`id = chalId`, `ep = chalEp`, and `chalId` is in `skLog`). -/
@[expose] public def revIbePhase2Loop (g₁ : G₁) (msk : F) (a : Salt)
    (chalId : Id) (chalEp : Epoch)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ℕ → List Id → List (Id × Epoch) → List (Id × Epoch) →
      Option State → RevIbeReply G₁ G₂ mLen →
      ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) Bool
  | rem, skLog, kuLog, revLog, st, rep => do
    match ← B ⟨a, msk • g₁, st, rep⟩ with
    | .guess b => return b
    | .challenge _ _ _ _ => return false
    | .extract id st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        if id = chalId ∧ ((chalId, chalEp) ∈ kuLog ∨ revIbeIsRevoked revLog chalId chalEp = false)
        then
          revIbePhase2Loop g₁ msk a chalId chalEp B rem' skLog kuLog revLog (some st')
            (.extracted none)
        else
          let q ← ProbOracleComp.query (a, .idHash id)
          revIbePhase2Loop g₁ msk a chalId chalEp B rem' (id :: skLog) kuLog revLog (some st')
            (.extracted (some (msk • q.1)))
    | .keyUpdate id ep st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        if revIbeIsRevoked revLog id ep ∨ (id = chalId ∧ ep = chalEp ∧ chalId ∈ skLog) then
          revIbePhase2Loop g₁ msk a chalId chalEp B rem' skLog kuLog revLog (some st')
            (.keyUpdated none)
        else
          let q ← ProbOracleComp.query (a, .epHash id ep)
          revIbePhase2Loop g₁ msk a chalId chalEp B rem' skLog ((id, ep) :: kuLog) revLog
            (some st') (.keyUpdated (some (msk • q.1)))
    | .revoke id ep st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        revIbePhase2Loop g₁ msk a chalId chalEp B rem' skLog kuLog ((id, ep) :: revLog) (some st')
          .revoked

/-- Fixed-`(msk, r, a)` real adaptive `IND-RID-CPA` body encrypting `sel req`. -/
@[expose] public def saltedRevIbeRealBody (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString mLen) (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) Bool := do
  match ← revIbePhase1Loop g₁ msk a B q₁ [] [] [] none .init with
  | .halt b => return b
  | .challenged id ep req st' skLog kuLog revLog =>
    let qId ← ProbOracleComp.query (a, .idHash id)
    let qEp ← ProbOracleComp.query (a, .epHash id ep)
    let u := r • g₁
    let shared := r • pair (msk • g₁) (qId.1 + qEp.1)
    let pad ← ProbOracleComp.query (a, .padHash id ep u shared)
    revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
      (.challenged ⟨u, sel req + pad.2⟩)

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Fixed-`(msk, r, a)` ideal random-ciphertext adaptive `IND-RID-CPA` body replacing the masked
challenge body with a fresh uniform `BitString mLen`. -/
@[expose] public noncomputable def saltedRevIbeRandBody (g₁ : G₁)
    (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) Bool := do
  match ← revIbePhase1Loop g₁ msk a B q₁ [] [] [] none .init with
  | .halt b => return b
  | .challenged id ep _ st' skLog kuLog revLog =>
    let uPad ← ProbOracleComp.sample ($ᵗ BitString mLen)
    revIbePhase2Loop g₁ msk a id ep B q₂ skLog kuLog revLog (some st')
      (.challenged ⟨r • g₁, uPad⟩)

variable [Fintype F] [DecidableEq F] [Fintype Salt] [Nonempty Salt]

/-- Generic adaptive `IND-RID-CPA` real experiment parameterized by challenge selector `sel`. -/
@[expose] public noncomputable def saltedRevIbeSelExp
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen) (q₁ q₂ : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) Bool := do
  let msk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedRevIbeRealBody pair g₁ sel q₁ q₂ (msk : F) (r : F) a B

/-- Adaptive `IND$-RID-CPA` real experiment: draws uniform nonzero `msk, r <- F*` and public
salt `a <- Salt`, then runs `saltedRevIbeRealBody` with selector `id`. -/
@[expose] public noncomputable def saltedRevIbeRealExp
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen) :
    ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) Bool :=
  saltedRevIbeSelExp pair g₁ id q₁ q₂ B

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Adaptive `IND$-RID-CPA` ideal random-ciphertext experiment. -/
@[expose] public noncomputable def saltedRevIbeRandExp (g₁ : G₁) (q₁ q₂ : ℕ)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen) :
    ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) Bool := do
  let msk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedRevIbeRandBody g₁ q₁ q₂ (msk : F) (r : F) a B

/-- Adaptive left-vs-right `IND-RID-CPA` experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedRevIbeLRExp
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ) (side : Bool)
    (B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen) mLen) :
    ProbOracleComp (fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ => RevIbeRange G₂ mLen) Bool :=
  saltedRevIbeSelExp pair g₁ (fun p => cond side p.2 p.1) q₁ q₂ B

section Games

variable [DecidableEq Salt] [Fintype Id] [Fintype Epoch]
  [Fintype G₁] [DecidableEq G₁] [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ]

/-- The `AI-ROM` adaptive `IND$-RID-CPA` real game. -/
@[expose] public noncomputable def saltedRevIbeRealGame {S : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen S) : Game :=
  airomGame (saltedRevIbeRealExp pair g₁ q₁ q₂) A

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- The `AI-ROM` adaptive `IND$-RID-CPA` ideal random-ciphertext game. -/
@[expose] public noncomputable def saltedRevIbeRandGame {S : ℕ}
    (g₁ : G₁) (q₁ q₂ : ℕ)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State Req mLen S) : Game :=
  airomGame (saltedRevIbeRandExp (F := F) g₁ q₁ q₂) A

/-- The `AI-ROM` adaptive left-vs-right `IND-RID-CPA` game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedRevIbeLRGame {S : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ) (side : Bool)
    (A : RevIbeAdversary Salt Id Epoch G₁ G₂ Gₜ State
      (BitString mLen × BitString mLen) mLen S) : Game :=
  airomGame (saltedRevIbeLRExp pair g₁ q₁ q₂ side) A

end Games

end Experiments

/-! ### Query Bounds -/

/-- Total adversary random-oracle query budget across `q1 + 1` Phase 1 rounds and `q2 + 1` Phase 2
rounds when each online round makes at most `T` random-oracle queries. -/
public abbrev revIbeAdvQueries (q₁ q₂ T : ℕ) : ℕ :=
  (q₁ + q₂ + 2) * T

/-- Total experiment random-oracle query budget (adversary queries plus challenger key-extraction,
key-update, and challenge encryption queries). -/
public abbrev revIbeExpQueries (q₁ q₂ T : ℕ) : ℕ :=
  (q₁ + q₂ + 2) * (T + 1) + 3

section QueryBounds

variable {F Salt Id Epoch G₁ G₂ Gₜ State Req : Type} {mLen : ℕ}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]
  [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem isQueryBounded_revIbePhase1Loop {T : ℕ} (g₁ : G₁) (msk : F) (a : Salt)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen),
      (revIbePhase1Loop g₁ msk a B rem skLog kuLog revLog st rep).IsQueryBounded
        ((rem + 1) * (T + 1))
  | 0, skLog, kuLog, revLog, st, rep => by
    unfold revIbePhase1Loop
    refine ((hB _).bind (m := 1) fun act => ?_).mono (by simp)
    cases act with
    | guess _ => exact .pure _ 1
    | challenge _ _ _ _ =>
      dsimp only
      split_ifs <;> exact .pure _ 1
    | extract _ _ => exact .pure _ 1
    | keyUpdate _ _ _ => exact .pure _ 1
    | revoke _ _ _ => exact .pure _ 1
  | rem' + 1, skLog, kuLog, revLog, st, rep => by
    unfold revIbePhase1Loop
    have heq : T + (1 + (rem' + 1) * (T + 1)) = (rem' + 2) * (T + 1) := by ring
    refine ((hB _).bind (m := 1 + (rem' + 1) * (T + 1)) fun act => ?_).mono heq.le
    cases act with
    | guess _ => exact .pure _ _
    | challenge _ _ _ _ =>
      dsimp only
      split_ifs <;> exact .pure _ _
    | extract id st' =>
      exact (IsQueryBounded.query (spec := fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ =>
        RevIbeRange G₂ mLen) (a, RevIbeTag.idHash id)).bind fun _ =>
          isQueryBounded_revIbePhase1Loop g₁ msk a hB rem' (id :: skLog) kuLog revLog (some st') _
    | keyUpdate id ep st' =>
      dsimp only
      split_ifs
      · exact (isQueryBounded_revIbePhase1Loop g₁ msk a hB rem' skLog kuLog revLog (some st')
          _).mono (Nat.le_add_left _ 1)
      · exact (IsQueryBounded.query (spec := fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ =>
          RevIbeRange G₂ mLen) (a, RevIbeTag.epHash id ep)).bind fun _ =>
            isQueryBounded_revIbePhase1Loop g₁ msk a hB rem' skLog ((id, ep) :: kuLog) revLog
              (some st') _
    | revoke id ep st' =>
      exact (isQueryBounded_revIbePhase1Loop g₁ msk a hB rem' skLog kuLog ((id, ep) :: revLog)
        (some st') _).mono (Nat.le_add_left _ 1)

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem isQueryBounded_revIbePhase2Loop {T : ℕ} (g₁ : G₁) (msk : F) (a : Salt)
    (chalId : Id) (chalEp : Epoch)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (skLog : List Id) (kuLog revLog : List (Id × Epoch))
      (st : Option State) (rep : RevIbeReply G₁ G₂ mLen),
      (revIbePhase2Loop g₁ msk a chalId chalEp B rem skLog kuLog revLog st rep).IsQueryBounded
        ((rem + 1) * (T + 1))
  | 0, skLog, kuLog, revLog, st, rep => by
    unfold revIbePhase2Loop
    refine ((hB _).bind (m := 1) fun act => ?_).mono (by simp)
    cases act <;> exact .pure _ 1
  | rem' + 1, skLog, kuLog, revLog, st, rep => by
    unfold revIbePhase2Loop
    have heq : T + (1 + (rem' + 1) * (T + 1)) = (rem' + 2) * (T + 1) := by ring
    refine ((hB _).bind (m := 1 + (rem' + 1) * (T + 1)) fun act => ?_).mono heq.le
    cases act with
    | guess _ => exact .pure _ _
    | challenge _ _ _ _ => exact .pure _ _
    | extract id st' =>
      dsimp only
      split_ifs
      · exact (isQueryBounded_revIbePhase2Loop g₁ msk a chalId chalEp hB rem' skLog kuLog revLog
          (some st') _).mono (Nat.le_add_left _ 1)
      · exact (IsQueryBounded.query (spec := fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ =>
          RevIbeRange G₂ mLen) (a, RevIbeTag.idHash id)).bind fun _ =>
            isQueryBounded_revIbePhase2Loop g₁ msk a chalId chalEp hB rem' (id :: skLog) kuLog
              revLog (some st') _
    | keyUpdate id ep st' =>
      dsimp only
      split_ifs
      · exact (isQueryBounded_revIbePhase2Loop g₁ msk a chalId chalEp hB rem' skLog kuLog revLog
          (some st') _).mono (Nat.le_add_left _ 1)
      · exact (IsQueryBounded.query (spec := fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ =>
          RevIbeRange G₂ mLen) (a, RevIbeTag.epHash id ep)).bind fun _ =>
            isQueryBounded_revIbePhase2Loop g₁ msk a chalId chalEp hB rem' skLog
              ((id, ep) :: kuLog) revLog (some st') _
    | revoke id ep st' =>
      exact (isQueryBounded_revIbePhase2Loop g₁ msk a chalId chalEp hB rem' skLog kuLog
        ((id, ep) :: revLog) (some st') _).mono (Nat.le_add_left _ 1)

private theorem isQueryBounded_saltedRevIbeRealBody {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen)
    (q₁ q₂ : ℕ) (msk r : F) (a : Salt)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedRevIbeRealBody pair g₁ sel q₁ q₂ msk r a B).IsQueryBounded
      (revIbeExpQueries q₁ q₂ T) := by
  unfold saltedRevIbeRealBody
  have heq : (q₁ + 1) * (T + 1) + (3 + (q₂ + 1) * (T + 1)) = revIbeExpQueries q₁ q₂ T := by
    dsimp only [revIbeExpQueries]
    ring
  refine ((isQueryBounded_revIbePhase1Loop g₁ msk a hB q₁ [] [] [] none .init).bind
      (m := 3 + (q₂ + 1) * (T + 1)) fun out => ?_).mono heq.le
  cases out with
  | halt b => exact .pure b _
  | challenged id ep req st' skLog kuLog revLog =>
    have h3 : 1 + (1 + (1 + (q₂ + 1) * (T + 1))) = 3 + (q₂ + 1) * (T + 1) := by ring
    refine ((IsQueryBounded.query (spec := fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ =>
        RevIbeRange G₂ mLen) (a, RevIbeTag.idHash id)).bind fun qId =>
      (IsQueryBounded.query (spec := fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ =>
        RevIbeRange G₂ mLen) (a, RevIbeTag.epHash id ep)).bind fun qEp =>
        (IsQueryBounded.query (spec := fun _ : RevIbeDomain Salt Id Epoch G₁ Gₜ =>
          RevIbeRange G₂ mLen)
            (a, RevIbeTag.padHash id ep (r • g₁) (r • pair (msk • g₁) (qId.1 + qEp.1)))).bind
          fun pad =>
            isQueryBounded_revIbePhase2Loop g₁ msk a id ep hB q₂ skLog kuLog revLog (some st')
              (.challenged ⟨r • g₁, sel req + pad.2⟩)).mono h3.le

variable [Fintype F] [DecidableEq F] [Fintype Salt] [Nonempty Salt]

private theorem isQueryBounded_saltedRevIbeSelExp {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString mLen) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedRevIbeSelExp (F := F) pair g₁ sel q₁ q₂ B).IsQueryBounded
      (revIbeExpQueries q₁ q₂ T) := by
  unfold saltedRevIbeSelExp
  exact ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := revIbeExpQueries q₁ q₂ T) fun (msk : Fˣ) =>
    ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := revIbeExpQueries q₁ q₂ T) fun (r : Fˣ) =>
      ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := revIbeExpQueries q₁ q₂ T) fun (a : Salt) =>
        isQueryBounded_saltedRevIbeRealBody pair g₁ sel q₁ q₂ (msk : F) (r : F) a hB).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedRevIbeRealExp` lifts a per-round `T`-query adversary to `revIbeExpQueries q1 q2 T`
total random-oracle queries. -/
public theorem isQueryBounded_saltedRevIbeRealExp {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedRevIbeRealExp (F := F) pair g₁ q₁ q₂ B).IsQueryBounded (revIbeExpQueries q₁ q₂ T) :=
  isQueryBounded_saltedRevIbeSelExp pair g₁ id q₁ q₂ hB

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- `saltedRevIbeRandExp` lifts a per-round `T`-query adversary to `revIbeExpQueries q1 q2 T`
total random-oracle queries. -/
public theorem isQueryBounded_saltedRevIbeRandExp {T : ℕ} (g₁ : G₁) (q₁ q₂ : ℕ)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State Req mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedRevIbeRandExp (F := F) g₁ q₁ q₂ B).IsQueryBounded (revIbeExpQueries q₁ q₂ T) := by
  unfold saltedRevIbeRandExp saltedRevIbeRandBody
  have hle : (q₁ + 1) * (T + 1) + (q₂ + 1) * (T + 1) ≤ revIbeExpQueries q₁ q₂ T := by
    have heq : (q₁ + 1) * (T + 1) + (q₂ + 1) * (T + 1) = (q₁ + q₂ + 2) * (T + 1) := by ring
    dsimp only [revIbeExpQueries]
    omega
  exact ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := revIbeExpQueries q₁ q₂ T) fun (msk : Fˣ) =>
    ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := revIbeExpQueries q₁ q₂ T) fun (r : Fˣ) =>
      ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := revIbeExpQueries q₁ q₂ T) fun (a : Salt) =>
        ((isQueryBounded_revIbePhase1Loop g₁ (msk : F) a hB q₁ [] [] [] none .init).bind
          (m := (q₂ + 1) * (T + 1)) fun out =>
            match out with
            | .halt b => .pure b _
            | .challenged id ep _ st' skLog kuLog revLog =>
              ((IsQueryBounded.sample ($ᵗ BitString mLen)).bind (m := (q₂ + 1) * (T + 1))
                fun uPad =>
                  isQueryBounded_revIbePhase2Loop g₁ (msk : F) a id ep hB q₂ skLog kuLog revLog
                    (some st') (.challenged ⟨(r : F) • g₁, uPad⟩)).mono (Nat.zero_add _).le).mono
          hle).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedRevIbeLRExp` lifts a per-round `T`-query adversary to `revIbeExpQueries q1 q2 T`
total random-oracle queries. -/
public theorem isQueryBounded_saltedRevIbeLRExp {T : ℕ}
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (q₁ q₂ : ℕ) (side : Bool)
    {B : RevIbeOnline Salt Id Epoch G₁ G₂ Gₜ State (BitString mLen × BitString mLen) mLen}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedRevIbeLRExp (F := F) pair g₁ q₁ q₂ side B).IsQueryBounded
      (revIbeExpQueries q₁ q₂ T) :=
  isQueryBounded_saltedRevIbeSelExp (Req := BitString mLen × BitString mLen) pair g₁
    (fun p : BitString mLen × BitString mLen => cond side p.2 p.1) q₁ q₂ hB

end QueryBounds

end Cslib.Crypto.AIROM.SaltedRevocableIBE
