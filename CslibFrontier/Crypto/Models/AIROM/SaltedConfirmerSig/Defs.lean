/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Module

/-!
# Salted Random-Oracle Designated-Confirmer Signatures: Definitions and Correctness

Chaum / Camenisch-Michels-style designated-confirmer signatures over finite `F`-vector spaces
`(G0, G1, Gt)` with generators `g0 : G0`, `g1 : G1` and bilinear pairing
`pair : G0 ->_l[F] G1 ->_l[F] Gt`, instantiated with a single domain-separated salted random
oracle `H : Salt x ConfirmerRoTag G0 G1 Gt M -> G0 x F`:

* Signer key pair: `skS : F*` (unit), `pkS = (skS : F) * g1 : G1`.
* Confirmer key pair: `skC : F`, `pkC = skC * g0 : G0`.
* Designated-confirmer signature under salt `a : Salt` and randomness `r : F`:
  `sig = (a, r * g0, skS * H_msg(a, m) + r * pkC)`.
* Conversion by the confirmer: `convert skC sig = (sig.salt, sig.masked - skC * sig.ephem)`,
  which is publicly verifiable via `pair elem g1 = pair (H_msg(a, m)) pkS`.
* Salted RO Chaum-Pedersen confirmation protocol: non-interactive proof of knowledge of `skC`
  satisfying `skC * g0 = pkC` and `skC * U = W`, where `U = pair sig.ephem g1` and
  `W = pair sig.masked g1 - pair (H_msg(a, m)) pkS`.
* Salted RO Chaum-Pedersen disavowal protocol: non-interactive proof of inequality of discrete
  logarithms (`D != 0`, `beta * g0 - alpha * pkC = 0`, `beta * U - alpha * W = D`) certifying
  `skC * U != W`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmRoInput`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.DisavowRoInput`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerRoTag`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerRoDomain`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerRoOut`: domain-separated salted RO types.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmerSig`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConvertedSig`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmProof`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.DisavowProof`: signature and proof records.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerSign`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerConvert`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyConverted`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerProveConfirm`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyConfirm`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerProveDisavow`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyDisavow`: core algorithms.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.ConfirmTranscript`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.DisavowTranscript`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.confirmRealTranscript`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.confirmSimTranscript`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.disavowRealTranscript`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.disavowSimTranscript`: Chaum-Pedersen HVZK transcripts.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.confirmerSigValid_iff_verifyConverted`: equivalence of
  the pairing-equality validity relation and converted-signature verification.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerConvert_sign`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyConverted_convert_sign`: exact
  conversion correctness.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyConfirm_proveConfirm`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyConfirm_proveConfirm_sign`: exact
  confirmation correctness.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.saltedConfirmerVerifyDisavow_proveDisavow`: exact
  disavowal correctness.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.confirm_unique_challenge`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.disavow_unique_challenge`: unique bad-challenge special
  soundness lemmas for invalid confirmation and valid disavowal statements.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.eval_confirmRealTranscript_eq_sim`,
  `Cslib.Crypto.AIROM.SaltedConfirmerSig.eval_disavowRealTranscript_eq_sim`: exact special HVZK
  of the Chaum-Pedersen confirmation and disavowal protocols.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability
open scoped Probability

/-! ### Random-Oracle Domain and Signature Records -/

/-- Fiat-Shamir random-oracle input for the Chaum-Pedersen confirmation protocol. -/
public structure ConfirmRoInput (G₀ G₁ Gₜ M : Type) where
  /-- Signer public key `pkS`. -/
  pkS : G₁
  /-- Confirmer public key `pkC`. -/
  pkC : G₀
  /-- Message under confirmation. -/
  msg : M
  /-- Ephemeral ElGamal component `u = r * g0`. -/
  ephem : G₀
  /-- Masked signature component `v`. -/
  masked : G₀
  /-- Prover commitment in `G0`. -/
  commG : G₀
  /-- Prover commitment in `Gt`. -/
  commT : Gₜ
  deriving DecidableEq

/-- Fiat-Shamir random-oracle input for the Chaum-Pedersen disavowal protocol. -/
public structure DisavowRoInput (G₀ G₁ Gₜ M : Type) where
  /-- Signer public key `pkS`. -/
  pkS : G₁
  /-- Confirmer public key `pkC`. -/
  pkC : G₀
  /-- Message under disavowal. -/
  msg : M
  /-- Ephemeral ElGamal component `u`. -/
  ephem : G₀
  /-- Masked signature component `v`. -/
  masked : G₀
  /-- Nonzero blinded discrepancy `D = alpha * (skC * U - W)`. -/
  diff : Gₜ
  /-- Prover commitment in `G0`. -/
  commG : G₀
  /-- Prover commitment in `Gt`. -/
  commT : Gₜ
  deriving DecidableEq

/-- Domain-separated query tag for the unified salted designated-confirmer random oracle. -/
public inductive ConfirmerRoTag (G₀ G₁ Gₜ M : Type) where
  /-- Message-hashing query for the underlying salted BLS signature. -/
  | msg (m : M)
  /-- Confirmation Chaum-Pedersen Fiat-Shamir challenge query. -/
  | confirm (input : ConfirmRoInput G₀ G₁ Gₜ M)
  /-- Disavowal Chaum-Pedersen Fiat-Shamir challenge query. -/
  | disavow (input : DisavowRoInput G₀ G₁ Gₜ M)
  deriving DecidableEq

public instance instFintypeConfirmRoInput {G₀ G₁ Gₜ M : Type}
    [Fintype G₀] [Fintype G₁] [Fintype Gₜ] [Fintype M] :
    Fintype (ConfirmRoInput G₀ G₁ Gₜ M) :=
  Fintype.ofEquiv (G₁ × G₀ × M × G₀ × G₀ × G₀ × Gₜ)
    { toFun := fun (pkS, pkC, msg, ephem, masked, commG, commT) =>
        ⟨pkS, pkC, msg, ephem, masked, commG, commT⟩
      invFun := fun x => (x.pkS, x.pkC, x.msg, x.ephem, x.masked, x.commG, x.commT)
      left_inv := fun (_, _, _, _, _, _, _) => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _⟩ => rfl }

public instance instFintypeDisavowRoInput {G₀ G₁ Gₜ M : Type}
    [Fintype G₀] [Fintype G₁] [Fintype Gₜ] [Fintype M] :
    Fintype (DisavowRoInput G₀ G₁ Gₜ M) :=
  Fintype.ofEquiv (G₁ × G₀ × M × G₀ × G₀ × Gₜ × G₀ × Gₜ)
    { toFun := fun (pkS, pkC, msg, ephem, masked, diff, commG, commT) =>
        ⟨pkS, pkC, msg, ephem, masked, diff, commG, commT⟩
      invFun := fun x => (x.pkS, x.pkC, x.msg, x.ephem, x.masked, x.diff, x.commG, x.commT)
      left_inv := fun (_, _, _, _, _, _, _, _) => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _⟩ => rfl }

public instance instFintypeConfirmerRoTag {G₀ G₁ Gₜ M : Type}
    [Fintype G₀] [Fintype G₁] [Fintype Gₜ] [Fintype M] :
    Fintype (ConfirmerRoTag G₀ G₁ Gₜ M) :=
  Fintype.ofEquiv (M ⊕ ConfirmRoInput G₀ G₁ Gₜ M ⊕ DisavowRoInput G₀ G₁ Gₜ M)
    { toFun := fun
        | Sum.inl m => .msg m
        | Sum.inr (Sum.inl inp) => .confirm inp
        | Sum.inr (Sum.inr inp) => .disavow inp
      invFun := fun
        | .msg m => Sum.inl m
        | .confirm inp => Sum.inr (Sum.inl inp)
        | .disavow inp => Sum.inr (Sum.inr inp)
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr (Sum.inl _) => rfl
        | Sum.inr (Sum.inr _) => rfl
      right_inv := fun
        | .msg _ => rfl
        | .confirm _ => rfl
        | .disavow _ => rfl }

/-- Unified salted random-oracle domain `Salt x ConfirmerRoTag G0 G1 Gt M`. -/
public abbrev ConfirmerRoDomain (Salt G₀ G₁ Gₜ M : Type) : Type :=
  Salt × ConfirmerRoTag G₀ G₁ Gₜ M

/-- Unified salted random-oracle range `G0 x F` (group hash coordinate and scalar challenge). -/
public abbrev ConfirmerRoOut (G₀ F : Type) : Type := G₀ × F

/-- A salted designated-confirmer signature carrying public salt `salt` and ElGamal ciphertext
`(ephem, masked)` encrypting the underlying salted BLS signature under `pkC`. -/
public structure ConfirmerSig (Salt G₀ : Type) where
  /-- Public salt bound to the signature. -/
  salt : Salt
  /-- Ephemeral ElGamal group element `r * g0`. -/
  ephem : G₀
  /-- Masked signature `skS * H_msg(salt, m) + r * pkC`. -/
  masked : G₀
  deriving DecidableEq

/-- An ordinary publicly verifiable signature obtained by converting a `ConfirmerSig`. -/
public structure ConvertedSig (Salt G₀ : Type) where
  /-- Public salt bound to the signature. -/
  salt : Salt
  /-- Converted BLS signature element `skS * H_msg(salt, m)`. -/
  elem : G₀
  deriving DecidableEq

/-- Non-interactive salted Chaum-Pedersen confirmation proof certifying that `skC * U = W`. -/
public structure ConfirmProof (G₀ Gₜ F : Type) where
  /-- Commitment `t1 = k * g0`. -/
  commG : G₀
  /-- Commitment `t2 = k * U`. -/
  commT : Gₜ
  /-- Response `z = k + c * skC`. -/
  resp : F
  deriving DecidableEq

/-- Non-interactive salted Chaum-Pedersen disavowal proof certifying that `skC * U != W`. -/
public structure DisavowProof (G₀ Gₜ F : Type) where
  /-- Nonzero blinded discrepancy `D = alpha * (skC * U - W)`. -/
  diff : Gₜ
  /-- Commitment `t1 = rB * g0 - rA * pkC`. -/
  commG : G₀
  /-- Commitment `t2 = rB * U - rA * W`. -/
  commT : Gₜ
  /-- Response `zA = rA + c * alpha`. -/
  respA : F
  /-- Response `zB = rB + c * (alpha * skC)`. -/
  respB : F
  deriving DecidableEq

/-- Interactive Chaum-Pedersen confirmation transcript `(commG, commT, chal, resp)` for HVZK. -/
public structure ConfirmTranscript (G₀ Gₜ F : Type) where
  /-- Commitment `t1`. -/
  commG : G₀
  /-- Commitment `t2`. -/
  commT : Gₜ
  /-- Verifier challenge `c`. -/
  chal : F
  /-- Prover response `z`. -/
  resp : F
  deriving DecidableEq

/-- Interactive Chaum-Pedersen disavowal transcript `(diff, commG, commT, chal, respA, respB)`. -/
public structure DisavowTranscript (G₀ Gₜ F : Type) where
  /-- Nonzero blinded discrepancy `D`. -/
  diff : Gₜ
  /-- Commitment `t1`. -/
  commG : G₀
  /-- Commitment `t2`. -/
  commT : Gₜ
  /-- Verifier challenge `c`. -/
  chal : F
  /-- Prover response `zA`. -/
  respA : F
  /-- Prover response `zB`. -/
  respB : F
  deriving DecidableEq

/-! ### Core Algorithms and Validity Relation -/

section Scheme

variable {F G₀ G₁ Gₜ Salt M : Type}

/-- Message-hash projection `H_msg(a, m) : G0` of the unified salted random oracle. -/
@[expose] public def hashMsg (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (a : Salt) (m : M) : G₀ :=
  (H (a, .msg m)).1

/-- Confirmation Fiat-Shamir challenge projection `H_conf(...) : F`. -/
@[expose] public def hashConfirm (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (a : Salt) (pkS : G₁) (pkC : G₀) (m : M) (sig : ConfirmerSig Salt G₀)
    (commG : G₀) (commT : Gₜ) : F :=
  (H (a, .confirm ⟨pkS, pkC, m, sig.ephem, sig.masked, commG, commT⟩)).2

/-- Disavowal Fiat-Shamir challenge projection `H_dis(...) : F`. -/
@[expose] public def hashDisavow (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (a : Salt) (pkS : G₁) (pkC : G₀) (m : M) (sig : ConfirmerSig Salt G₀)
    (diff : Gₜ) (commG : G₀) (commT : Gₜ) : F :=
  (H (a, .disavow ⟨pkS, pkC, m, sig.ephem, sig.masked, diff, commG, commT⟩)).2

variable [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Left pairing target `U = pair sig.ephem g1` for confirmation and disavowal. -/
@[expose] public def confirmerPairU (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (sig : ConfirmerSig Salt G₀) : Gₜ :=
  pair sig.ephem g₁

/-- Right pairing target `W = pair sig.masked g1 - pair (H_msg(a, m)) pkS`. -/
@[expose] public def confirmerPairW (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (a : Salt) (m : M) (sig : ConfirmerSig Salt G₀) : Gₜ :=
  pair sig.masked g₁ - pair (hashMsg H a m) pkS

/-- Validity predicate for a designated-confirmer signature `sig` under `(pkS, skC, a, m)`:
`sig.salt = a` and `skC * U = W`. -/
@[expose] public def ConfirmerSigValid (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (skC : F) (a : Salt) (m : M) (sig : ConfirmerSig Salt G₀) : Prop :=
  sig.salt = a ∧ skC • confirmerPairU pair g₁ sig = confirmerPairW pair g₁ H pkS a m sig

/-- Designated-confirmer signing: encrypts the salted BLS signature `(skS : F) * H_msg(a, m)`
under the confirmer public key `pkC` using ephemeral scalar `r`. -/
@[expose] public def saltedConfirmerSign (g₀ : G₀)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (a : Salt) (skS : Fˣ) (pkC : G₀) (r : F) (m : M) : ConfirmerSig Salt G₀ :=
  ⟨a, r • g₀, (skS : F) • hashMsg H a m + r • pkC⟩

/-- Selective conversion by the designated confirmer: strips the ElGamal mask `skC * ephem` to
obtain an ordinary publicly verifiable salted BLS signature. -/
@[expose] public def saltedConfirmerConvert (skC : F) (sig : ConfirmerSig Salt G₀) :
    ConvertedSig Salt G₀ :=
  ⟨sig.salt, sig.masked - skC • sig.ephem⟩

/-- Public verification of a converted signature `csig` on `(a, m)` under signer key `pkS`. -/
@[expose] public def saltedConfirmerVerifyConverted [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (a : Salt) (m : M) (csig : ConvertedSig Salt G₀) : Bool :=
  decide (csig.salt = a ∧ pair csig.elem g₁ = pair (hashMsg H a m) pkS)

/-- Non-interactive salted Chaum-Pedersen confirmation prover with nonce `k : F`. -/
@[expose] public def saltedConfirmerProveConfirm (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (skC : F) (a : Salt) (m : M) (sig : ConfirmerSig Salt G₀) (k : F) :
    ConfirmProof G₀ Gₜ F :=
  let pkC := skC • g₀
  let t₁ := k • g₀
  let t₂ := k • confirmerPairU pair g₁ sig
  let c := hashConfirm H a pkS pkC m sig t₁ t₂
  ⟨t₁, t₂, k + c * skC⟩

/-- Public verification of a salted Chaum-Pedersen confirmation proof. -/
@[expose] public def saltedConfirmerVerifyConfirm [DecidableEq Salt] [DecidableEq G₀]
    [DecidableEq Gₜ] (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (pkC : G₀) (a : Salt) (m : M) (sig : ConfirmerSig Salt G₀)
    (π : ConfirmProof G₀ Gₜ F) : Bool :=
  let c := hashConfirm H a pkS pkC m sig π.commG π.commT
  let uT := confirmerPairU pair g₁ sig
  let wT := confirmerPairW pair g₁ H pkS a m sig
  decide (sig.salt = a ∧ π.resp • g₀ = π.commG + c • pkC ∧ π.resp • uT = π.commT + c • wT)

/-- Non-interactive salted Chaum-Pedersen disavowal prover with nonzero blinding scalar `alpha : F*`
and commitment nonces `rA rB : F`. -/
@[expose] public def saltedConfirmerProveDisavow (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (skC : F) (a : Salt) (m : M) (sig : ConfirmerSig Salt G₀)
    (α : Fˣ) (rA rB : F) : DisavowProof G₀ Gₜ F :=
  let pkC := skC • g₀
  let uT := confirmerPairU pair g₁ sig
  let wT := confirmerPairW pair g₁ H pkS a m sig
  let diff := (α : F) • (skC • uT - wT)
  let t₁ := rB • g₀ - rA • pkC
  let t₂ := rB • uT - rA • wT
  let c := hashDisavow H a pkS pkC m sig diff t₁ t₂
  ⟨diff, t₁, t₂, rA + c * (α : F), rB + c * ((α : F) * skC)⟩

/-- Public verification of a salted Chaum-Pedersen disavowal proof. -/
@[expose] public def saltedConfirmerVerifyDisavow [DecidableEq Salt] [DecidableEq G₀]
    [DecidableEq Gₜ] (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (pkC : G₀) (a : Salt) (m : M) (sig : ConfirmerSig Salt G₀)
    (π : DisavowProof G₀ Gₜ F) : Bool :=
  let c := hashDisavow H a pkS pkC m sig π.diff π.commG π.commT
  let uT := confirmerPairU pair g₁ sig
  let wT := confirmerPairW pair g₁ H pkS a m sig
  decide (sig.salt = a ∧ π.diff ≠ 0 ∧ π.respB • g₀ - π.respA • pkC = π.commG ∧
    π.respB • uT - π.respA • wT = π.commT + c • π.diff)

/-! ### Exact Conversion, Confirmation, and Disavowal Correctness -/

/-- A designated-confirmer signature satisfies `ConfirmerSigValid` iff its converted signature
passes `saltedConfirmerVerifyConverted`. -/
public theorem confirmerSigValid_iff_verifyConverted [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (skC : F) (a : Salt) (m : M) (sig : ConfirmerSig Salt G₀) :
    ConfirmerSigValid pair g₁ H pkS skC a m sig ↔
      saltedConfirmerVerifyConverted pair g₁ H pkS a m (saltedConfirmerConvert skC sig) = true := by
  simp only [ConfirmerSigValid, saltedConfirmerVerifyConverted, saltedConfirmerConvert,
    confirmerPairU, confirmerPairW, decide_eq_true_eq, map_sub, LinearMap.sub_apply,
    LinearMap.map_smul₂]
  constructor
  · rintro ⟨hs, heq⟩
    exact ⟨hs, by rw [heq, sub_sub_cancel]⟩
  · rintro ⟨hs, heq⟩
    exact ⟨hs, by rw [← heq, sub_sub_cancel]⟩

omit [AddCommGroup G₁] [Module F G₁] [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Exact conversion algebraic identity: converting an honest signature recovers the deterministic
salted BLS signature `(a, skS * H_msg(a, m))`. -/
@[simp] public theorem saltedConfirmerConvert_sign (g₀ : G₀)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (a : Salt) (skS : Fˣ) (skC r : F) (m : M) :
    saltedConfirmerConvert skC (saltedConfirmerSign g₀ H a skS (skC • g₀) r m) =
      ⟨a, (skS : F) • hashMsg H a m⟩ := by
  simp only [saltedConfirmerConvert, saltedConfirmerSign, ConvertedSig.mk.injEq, true_and]
  have hdh : r • (skC • g₀) = skC • (r • g₀) := by
    rw [← mul_smul, mul_comm, mul_smul]
  rw [hdh, add_sub_cancel_right]

/-- Exact conversion correctness: converting an honest signature always passes public verification.
-/
public theorem saltedConfirmerVerifyConverted_convert_sign [DecidableEq Salt]
    [DecidableEq Gₜ] (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (a : Salt) (skS : Fˣ) (skC r : F) (m : M) :
    saltedConfirmerVerifyConverted pair g₁ H ((skS : F) • g₁) a m
      (saltedConfirmerConvert skC (saltedConfirmerSign g₀ H a skS (skC • g₀) r m)) = true := by
  rw [saltedConfirmerConvert_sign, saltedConfirmerVerifyConverted, decide_eq_true_eq]
  exact ⟨rfl, by rw [LinearMap.map_smul₂, map_smul]⟩

/-- Exact confirmation correctness for every valid designated-confirmer signature. -/
public theorem saltedConfirmerVerifyConfirm_proveConfirm [DecidableEq Salt] [DecidableEq G₀]
    [DecidableEq Gₜ] (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (skC : F) (a : Salt) (m : M) (sig : ConfirmerSig Salt G₀) (k : F)
    (hvalid : ConfirmerSigValid pair g₁ H pkS skC a m sig) :
    saltedConfirmerVerifyConfirm g₀ pair g₁ H pkS (skC • g₀) a m sig
      (saltedConfirmerProveConfirm g₀ pair g₁ H pkS skC a m sig k) = true := by
  rcases hvalid with ⟨hs, heq⟩
  rw [saltedConfirmerVerifyConfirm, decide_eq_true_eq]
  simp only [saltedConfirmerProveConfirm]
  refine ⟨hs, ?_, ?_⟩
  · rw [add_smul, mul_smul]
  · rw [add_smul, mul_smul, heq]

/-- Exact confirmation correctness for an honestly signed designated-confirmer signature. -/
@[simp] public theorem saltedConfirmerVerifyConfirm_proveConfirm_sign [DecidableEq Salt]
    [DecidableEq G₀] [DecidableEq Gₜ] (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (a : Salt) (skS : Fˣ) (skC r k : F) (m : M) :
    saltedConfirmerVerifyConfirm g₀ pair g₁ H ((skS : F) • g₁) (skC • g₀) a m
      (saltedConfirmerSign g₀ H a skS (skC • g₀) r m)
      (saltedConfirmerProveConfirm g₀ pair g₁ H ((skS : F) • g₁) skC a m
        (saltedConfirmerSign g₀ H a skS (skC • g₀) r m) k) = true :=
  saltedConfirmerVerifyConfirm_proveConfirm g₀ pair g₁ H ((skS : F) • g₁) skC a m _ k <|
    (confirmerSigValid_iff_verifyConverted pair g₁ H ((skS : F) • g₁) skC a m _).mpr
      (saltedConfirmerVerifyConverted_convert_sign g₀ pair g₁ H a skS skC r m)

/-- Exact disavowal correctness: every invalid salt-matching candidate signature is accepted by
`saltedConfirmerVerifyDisavow` on `saltedConfirmerProveDisavow`. -/
public theorem saltedConfirmerVerifyDisavow_proveDisavow [DecidableEq Salt] [DecidableEq G₀]
    [DecidableEq Gₜ] (g₀ : G₀) (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (H : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (pkS : G₁) (skC : F) (a : Salt) (m : M) (sig : ConfirmerSig Salt G₀)
    (α : Fˣ) (rA rB : F) (hsalt : sig.salt = a)
    (hinvalid : ¬ ConfirmerSigValid pair g₁ H pkS skC a m sig) :
    saltedConfirmerVerifyDisavow g₀ pair g₁ H pkS (skC • g₀) a m sig
      (saltedConfirmerProveDisavow g₀ pair g₁ H pkS skC a m sig α rA rB) = true := by
  have hne : skC • confirmerPairU pair g₁ sig - confirmerPairW pair g₁ H pkS a m sig ≠ 0 :=
    sub_ne_zero.mpr fun heq => hinvalid ⟨hsalt, heq⟩
  rw [saltedConfirmerVerifyDisavow, decide_eq_true_eq]
  simp only [saltedConfirmerProveDisavow]
  refine ⟨hsalt, smul_ne_zero α.ne_zero hne, ?_, ?_⟩
  · module
  · module

/-! ### Unique Bad-Challenge Special Soundness Lemmas -/

/-- **Confirmation unique bad challenge**: when `g0 != 0` and `skC * uT != wT` (invalid signature),
at most one scalar challenge `c : F` admits an accepting confirmation response `z` for fixed
commitments `(commG, commT)`. -/
public theorem confirm_unique_challenge {g₀ : G₀} (hg₀ : g₀ ≠ 0) {skC : F} {uT wT : Gₜ}
    (hne : skC • uT ≠ wT) {commG : G₀} {commT : Gₜ} {c₁ c₂ z₁ z₂ : F}
    (h1g : z₁ • g₀ = commG + c₁ • (skC • g₀)) (h1t : z₁ • uT = commT + c₁ • wT)
    (h2g : z₂ • g₀ = commG + c₂ • (skC • g₀)) (h2t : z₂ • uT = commT + c₂ • wT) :
    c₁ = c₂ := by
  have hdg : (z₁ - z₂) • g₀ = ((c₁ - c₂) * skC) • g₀ := by
    rw [sub_smul, h1g, h2g]
    module
  have hz : z₁ - z₂ = (c₁ - c₂) * skC := smul_left_injective F hg₀ hdg
  have hdt : (c₁ - c₂) • (skC • uT - wT) = 0 := by
    have hsub : (z₁ - z₂) • uT = (c₁ - c₂) • wT := by
      rw [sub_smul, h1t, h2t]
      module
    rw [hz, mul_smul] at hsub
    rw [smul_sub, hsub, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdt).resolve_right (sub_ne_zero.mpr hne))

/-- **Disavowal unique bad challenge**: when `g0 != 0` and `skC * uT = wT` (valid signature), at
most one scalar challenge `c : F` admits accepting disavowal responses `(respA, respB)` for any
fixed nonzero `diff != 0` and commitments `(commG, commT)`. -/
public theorem disavow_unique_challenge {g₀ : G₀} (hg₀ : g₀ ≠ 0) {skC : F} {uT wT diff : Gₜ}
    (hvalid : skC • uT = wT) (hdiff : diff ≠ 0) {commG : G₀} {commT : Gₜ}
    {c₁ c₂ zA₁ zB₁ zA₂ zB₂ : F}
    (h1g : zB₁ • g₀ - zA₁ • (skC • g₀) = commG)
    (h1t : zB₁ • uT - zA₁ • wT = commT + c₁ • diff)
    (h2g : zB₂ • g₀ - zA₂ • (skC • g₀) = commG)
    (h2t : zB₂ • uT - zA₂ • wT = commT + c₂ • diff) :
    c₁ = c₂ := by
  have hdg : ((zB₁ - zB₂) - (zA₁ - zA₂) * skC) • g₀ = 0 := by
    have hsub : (zB₁ • g₀ - zA₁ • (skC • g₀)) - (zB₂ • g₀ - zA₂ • (skC • g₀)) = 0 := by
      rw [h1g, h2g, sub_self]
    convert hsub using 1
    module
  have hz : zB₁ - zB₂ = (zA₁ - zA₂) * skC :=
    sub_eq_zero.mp ((smul_eq_zero.mp hdg).resolve_right hg₀)
  have hdt : (c₁ - c₂) • diff = 0 := by
    have hsub : (zB₁ - zB₂) • uT - (zA₁ - zA₂) • wT = (c₁ - c₂) • diff := by
      have hdiffEq : (zB₁ • uT - zA₁ • wT) - (zB₂ • uT - zA₂ • wT) =
          (commT + c₁ • diff) - (commT + c₂ • diff) := by rw [h1t, h2t]
      convert hdiffEq using 1 <;> module
    rw [← hsub, hz, ← hvalid, mul_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdt).resolve_right hdiff)

/-! ### Exact Special Honest-Verifier Zero-Knowledge (HVZK) -/

section HVZK

variable [Fintype F]

/-- Real Chaum-Pedersen confirmation transcript distribution for fixed challenge `c`. -/
@[expose] public noncomputable def confirmRealTranscript (g₀ : G₀) (skC : F) (uT : Gₜ) (c : F) :
    ProbComp (ConfirmTranscript G₀ Gₜ F) := do
  let k ← $ᵗ F
  pure ⟨k • g₀, k • uT, c, k + c * skC⟩

/-- Simulated Chaum-Pedersen confirmation transcript distribution (no secret key `skC`). -/
@[expose] public noncomputable def confirmSimTranscript (g₀ pkC : G₀) (uT wT : Gₜ) (c : F) :
    ProbComp (ConfirmTranscript G₀ Gₜ F) := do
  let z ← $ᵗ F
  pure ⟨z • g₀ - c • pkC, z • uT - c • wT, c, z⟩

/-- **Exact special HVZK for confirmation**: for every valid tuple `(skC * g0, skC * uT)` and
challenge `c`, the real confirmation transcript has the exact same law as `confirmSimTranscript`.
-/
public theorem eval_confirmRealTranscript_eq_sim (g₀ : G₀) (skC : F) (uT wT : Gₜ)
    (hvalid : skC • uT = wT) (c : F) :
    ProbComp.eval (confirmRealTranscript g₀ skC uT c) =
      ProbComp.eval (confirmSimTranscript g₀ (skC • g₀) uT wT c) := by
  simp only [confirmRealTranscript, confirmSimTranscript, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  conv_rhs => rw [← Probability.PMF.uniformOfFintype_bind_add_right (c * skC)]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  have h1 : (k + c * skC) • g₀ - c • (skC • g₀) = k • g₀ := by module
  have h2 : (k + c * skC) • uT - c • wT = k • uT := by
    rw [← hvalid]
    module
  rw [h1, h2]

/-- Real Chaum-Pedersen disavowal transcript distribution for fixed challenge `c`. -/
@[expose] public noncomputable def disavowRealTranscript [DecidableEq F] (g₀ : G₀) (skC : F)
    (uT wT : Gₜ) (c : F) : ProbComp (DisavowTranscript G₀ Gₜ F) := do
  let α ← $ᵗ Fˣ
  let rA ← $ᵗ F
  let rB ← $ᵗ F
  let d := (α : F) • (skC • uT - wT)
  pure ⟨d, rB • g₀ - rA • (skC • g₀), rB • uT - rA • wT, c,
    rA + c * (α : F), rB + c * ((α : F) * skC)⟩

/-- Simulated Chaum-Pedersen disavowal transcript distribution (no secret key `skC`), drawing a
uniform nonzero discrepancy `d` over `{d : Gt // d != 0}`. -/
@[expose] public noncomputable def disavowSimTranscript [Fintype Gₜ] [DecidableEq Gₜ]
    [Nonempty {d : Gₜ // d ≠ 0}] (g₀ pkC : G₀) (uT wT : Gₜ) (c : F) :
    ProbComp (DisavowTranscript G₀ Gₜ F) := do
  let d ← $ᵗ {d : Gₜ // d ≠ 0}
  let zA ← $ᵗ F
  let zB ← $ᵗ F
  pure ⟨d.val, zB • g₀ - zA • pkC, zB • uT - zA • wT - c • d.val, c, zA, zB⟩

/-- **Exact special HVZK for disavowal**: when `Gt` is a 1-dimensional `F`-vector space (via
generator `gt` with `k |-> k * gt` bijective) and `skC * uT != wT`, the real disavowal transcript
has the exact same law as `disavowSimTranscript`. -/
public theorem eval_disavowRealTranscript_eq_sim [DecidableEq F] [Fintype Gₜ] [DecidableEq Gₜ]
    (g₀ : G₀) {gₜ : Gₜ} (hgₜ : Function.Bijective fun k : F => k • gₜ)
    (skC : F) (uT wT : Gₜ) (hne : skC • uT ≠ wT) (c : F) :
    haveI : Nonempty {d : Gₜ // d ≠ 0} := ⟨⟨skC • uT - wT, sub_ne_zero.mpr hne⟩⟩
    ProbComp.eval (disavowRealTranscript g₀ skC uT wT c) =
      ProbComp.eval (disavowSimTranscript g₀ (skC • g₀) uT wT c) := by
  have : Nonempty {d : Gₜ // d ≠ 0} := ⟨⟨skC • uT - wT, sub_ne_zero.mpr hne⟩⟩
  let Δ : Gₜ := skC • uT - wT
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨δ, hδ⟩ := hgₜ.surjective Δ
  dsimp only at hδ
  have hδ0 : δ ≠ 0 := fun h0 => hΔ (by rw [← hδ, h0, zero_smul])
  let eD : Fˣ ≃ {d : Gₜ // d ≠ 0} :=
    { toFun := fun α => ⟨(α : F) • Δ, smul_ne_zero α.ne_zero hΔ⟩
      invFun := fun d =>
        let k := (Equiv.ofBijective _ hgₜ).symm d.val
        Units.mk0 (k * δ⁻¹) (mul_ne_zero (fun hk => d.property (by
          have := (Equiv.ofBijective _ hgₜ).apply_symm_apply d.val
          simpa [k, hk] using this.symm)) (inv_ne_zero hδ0))
      left_inv := fun α => Units.ext <| by
        dsimp only [Units.val_mk0]
        have heq : (Equiv.ofBijective _ hgₜ).symm ((α : F) • Δ) = (α : F) * δ :=
          (Equiv.ofBijective _ hgₜ).symm_apply_eq.mpr
            (by rw [Equiv.ofBijective_apply, mul_smul, hδ])
        rw [heq, mul_inv_cancel_right₀ hδ0]
      right_inv := fun d => Subtype.ext <| by
        dsimp only [Units.val_mk0]
        rw [← hδ, ← mul_smul, inv_mul_cancel_right₀ hδ0]
        exact (Equiv.ofBijective _ hgₜ).apply_symm_apply d.val }
  simp only [disavowRealTranscript, disavowSimTranscript, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv eD, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  dsimp only [Function.comp_def]
  conv_rhs => rw [← Probability.PMF.uniformOfFintype_bind_add_right (c * (α : F))]
  refine congrArg (PMF.bind _) (funext fun rA => ?_)
  conv_rhs => rw [← Probability.PMF.uniformOfFintype_bind_add_right (c * ((α : F) * skC))]
  refine congrArg (PMF.bind _) (funext fun rB => ?_)
  have h1 : (rB + c * ((α : F) * skC)) • g₀ - (rA + c * (α : F)) • (skC • g₀) =
      rB • g₀ - rA • (skC • g₀) := by module
  have h2 : (rB + c * ((α : F) * skC)) • uT - (rA + c * (α : F)) • wT -
      c • ((α : F) • (skC • uT - wT)) = rB • uT - rA • wT := by module
  dsimp only [eD, Equiv.coe_fn_mk, Δ]
  rw [h1, h2]

end HVZK

end Scheme

end Cslib.Crypto.AIROM.SaltedConfirmerSig
