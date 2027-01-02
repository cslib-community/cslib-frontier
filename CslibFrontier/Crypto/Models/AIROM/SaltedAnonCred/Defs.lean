/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Salted Random-Oracle Anonymous Credentials: Definitions

Scheme, exact issuance and presentation verification correctness, algebraic special-soundness
co-CDH extraction, and the adaptive `q`-issuance unforgeability experiment/game for salted
random-oracle Anonymous Credentials over a finite field `F` and bilinear pairing
`pair : G0 ->_l[F] G1 ->_l[F] Gt` with generators `g0 : G0` and `g1 : G1`.

An issuer holds secret key `(skX, skY) : F^* x F`, public key `(pkX, pkY) = (skX * g1, skY * g1)`,
and per-issuer public salt `a : Salt`. A single domain-separated salted random oracle
`H : Salt x AnonCredQuery Attr G0 Gt Ctx -> AnonCredOut G0 F` provides:
* nonzero attribute bases `h = (H (a, .issue attr)).elem.val : G0` (`h != 0`), and
* Fiat-Shamir challenges `c = (H (a, .showChal inp)).chal : F`.

Issuing a credential on `(attr, u)` sets `cred = (skX + u * skY) * h`, satisfying the pairing
relation `pair cred g1 = pair h (pkX + u * pkY)`. To show the credential unlinkably on context
`ctx`, the user samples `blind : F^*` and `shift, randR, randU, randT : F`, rerandomizes
`(sig1, sig2) = (blind * h, blind * (cred + shift * h))`, and attaches a salted Fiat-Shamir
Schnorr/Okamoto proof of knowledge of `(blind, u, shift)` satisfying `sig1 = blind * h` and
`pair sig2 g1 - pair sig1 pkX = u * pair sig1 pkY + shift * pair sig1 g1`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedAnonCred.NonZero`, `.IssuerPK`, `.IssuerSK`, `.AnonCred`,
  `.ShowCoins`, `.ShowCommit`, `.ShowProof`, `.AnonCredQuery`, `.AnonCredOut`: domain records.
* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredIssue`, `.anonCredVerifyCred`,
  `.anonCredShow`, `.anonCredVerifyCheck`, `.anonCredVerifyShow`,
  `.anonCredExtractCoCDH`: issuance, presentation, verification, and special-soundness extraction.
* `Cslib.Crypto.AIROM.SaltedAnonCred.AnonCredForgeChallenge`, `.AnonCredForgeAction`,
  `.AnonCredForgeOnline`, `.AnonCredForgeAdversary`: adaptive unforgeability interfaces.
* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredForgeLoop`, `.anonCredForgeExp`,
  `.anonCredForgeGame`: adaptive `q`-issuance unforgeability experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredVerifyCred_issue`: exact issuance correctness.
* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredVerifyShow_of_verifyCred`,
  `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredVerifyShow_show`: exact presentation correctness.
* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredIssue_ne_of_ne`: distinct user secrets receive
  distinct credentials whenever `skY != 0`.
* `Cslib.Crypto.AIROM.SaltedAnonCred.anonCredExtractCoCDH_eq`: algebraic special-soundness
  extraction of `skX * h` from two forked accepting presentations.
* `Cslib.Crypto.AIROM.SaltedAnonCred.isQueryBounded_anonCredForgeExp`: experiment query bound.
-/

namespace Cslib.Crypto.AIROM.SaltedAnonCred

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Domain Structures and Finite Instances -/

/-- Nonzero elements of an additive group `G0`. -/
public abbrev NonZero (G₀ : Type) [Zero G₀] := {g : G₀ // g ≠ 0}

/-- Nonempty instance for `NonZero G0` from `Nontrivial G0`. -/
public instance instNonemptyNonZero {G₀ : Type} [Zero G₀] [Nontrivial G₀] :
    Nonempty (NonZero G₀) :=
  let ⟨g, hg⟩ := exists_ne (0 : G₀)
  ⟨⟨g, hg⟩⟩

/-- Issuer public key `(pkX, pkY) = (skX * g1, skY * g1)` in `G1`. -/
public structure IssuerPK (G₁ : Type) where
  /-- Base public key component `skX * g1`. -/
  pkX : G₁
  /-- Attribute-secret public key component `skY * g1`. -/
  pkY : G₁
  deriving DecidableEq

/-- Issuer secret key `(skX, skY) : F^* x F`. -/
public structure IssuerSK (F : Type) [Monoid F] where
  /-- Nonzero master secret scalar `skX : F^*`. -/
  skX : Fˣ
  /-- User-secret binding scalar `skY : F`. -/
  skY : F
  deriving DecidableEq

/-- Public key induced by `sk` and generator `g1`. -/
@[expose] public def IssuerSK.pkOf {F G₁ : Type} [Monoid F] [SMul F G₁] (g₁ : G₁)
    (sk : IssuerSK F) : IssuerPK G₁ :=
  ⟨(sk.skX : F) • g₁, sk.skY • g₁⟩

/-- `Fintype` instance for `IssuerSK F`. -/
public noncomputable instance instFintypeIssuerSK {F : Type} [Field F] [Fintype F]
    [DecidableEq F] : Fintype (IssuerSK F) :=
  Fintype.ofEquiv (Fˣ × F)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun sk => (sk.skX, sk.skY)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `Nonempty` instance for `IssuerSK F`. -/
public instance instNonemptyIssuerSK {F : Type} [Field F] : Nonempty (IssuerSK F) :=
  ⟨⟨1, 0⟩⟩

/-- An issued credential pairing the user's private secret `userSecret` with the group element
`elem = (skX + userSecret * skY) * h`. -/
public structure AnonCred (F G₀ : Type) where
  /-- Private user secret bound into the credential. -/
  userSecret : F
  /-- Issued credential group element `(skX + userSecret * skY) * h`. -/
  elem : G₀
  deriving DecidableEq

/-- Fresh randomness sampled by a user during one unlinkable credential presentation. -/
public structure ShowCoins (F : Type) [Monoid F] where
  /-- Nonzero rerandomization multiplier `r : F^*`. -/
  blind : Fˣ
  /-- Additive shift `t : F` masking the credential element. -/
  shift : F
  /-- Schnorr nonce for `blind`. -/
  randR : F
  /-- Okamoto nonce for `userSecret`. -/
  randU : F
  /-- Okamoto nonce for `shift`. -/
  randT : F
  deriving DecidableEq

/-- `Fintype` instance for `ShowCoins F`. -/
public noncomputable instance instFintypeShowCoins {F : Type} [Field F] [Fintype F]
    [DecidableEq F] : Fintype (ShowCoins F) :=
  Fintype.ofEquiv (Fˣ × F × F × F × F)
    { toFun := fun (b, s, rR, rU, rT) => ⟨b, s, rR, rU, rT⟩
      invFun := fun c => (c.blind, c.shift, c.randR, c.randU, c.randT)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `Nonempty` instance for `ShowCoins F`. -/
public instance instNonemptyShowCoins {F : Type} [Field F] : Nonempty (ShowCoins F) :=
  ⟨⟨1, 0, 0, 0, 0⟩⟩

/-- Public commitment tuple hashed to obtain the salted Fiat-Shamir presentation challenge. -/
public structure ShowCommit (Attr G₀ Gₜ Ctx : Type) where
  /-- Disclosed attribute. -/
  attr : Attr
  /-- Verifier presentation context / nonce. -/
  ctx : Ctx
  /-- Rerandomized base `sig1 = blind * h`. -/
  sig1 : G₀
  /-- Rerandomized blinded credential `sig2 = blind * (elem + shift * h)`. -/
  sig2 : G₀
  /-- First Sigma-protocol commitment `commit1 = randR * h`. -/
  commit1 : G₀
  /-- Second Sigma-protocol commitment `commit2 = randU * pair sig1 pkY + randT * pair sig1 g1`. -/
  commit2 : Gₜ
  deriving DecidableEq

/-- `Fintype` instance for `ShowCommit Attr G0 Gt Ctx`. -/
public noncomputable instance instFintypeShowCommit {Attr G₀ Gₜ Ctx : Type}
    [Fintype Attr] [Fintype G₀] [Fintype Gₜ] [Fintype Ctx] :
    Fintype (ShowCommit Attr G₀ Gₜ Ctx) :=
  Fintype.ofEquiv (Attr × Ctx × G₀ × G₀ × G₀ × Gₜ)
    { toFun := fun (a, c, s1, s2, c1, c2) => ⟨a, c, s1, s2, c1, c2⟩
      invFun := fun c => (c.attr, c.ctx, c.sig1, c.sig2, c.commit1, c.commit2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A non-interactive salted Fiat-Shamir credential presentation. -/
public structure ShowProof (G₀ Gₜ F : Type) where
  /-- Rerandomized base `sig1 = blind * h`. -/
  sig1 : G₀
  /-- Rerandomized blinded credential `sig2 = blind * (elem + shift * h)`. -/
  sig2 : G₀
  /-- First Sigma-protocol commitment `commit1`. -/
  commit1 : G₀
  /-- Second Sigma-protocol commitment `commit2`. -/
  commit2 : Gₜ
  /-- Schnorr response `randR + c * blind`. -/
  respR : F
  /-- Okamoto response `randU + c * userSecret`. -/
  respU : F
  /-- Okamoto response `randT + c * shift`. -/
  respT : F
  deriving DecidableEq

/-- Extract the Fiat-Shamir hash input commitment from a presentation proof. -/
@[expose] public def ShowProof.commitOf {Attr G₀ Gₜ Ctx F : Type} (attr : Attr) (ctx : Ctx)
    (pf : ShowProof G₀ Gₜ F) : ShowCommit Attr G₀ Gₜ Ctx :=
  ⟨attr, ctx, pf.sig1, pf.sig2, pf.commit1, pf.commit2⟩

/-- Domain-separated salted random-oracle queries for `SaltedAnonCred`. -/
public inductive AnonCredQuery (Attr G₀ Gₜ Ctx : Type) where
  /-- Query the nonzero attribute base `h_attr`. -/
  | issue (attr : Attr)
  /-- Query the Fiat-Shamir challenge for a presentation commitment. -/
  | showChal (inp : ShowCommit Attr G₀ Gₜ Ctx)
  deriving DecidableEq

/-- `Fintype` instance for `AnonCredQuery Attr G0 Gt Ctx`. -/
public noncomputable instance instFintypeAnonCredQuery {Attr G₀ Gₜ Ctx : Type}
    [Fintype Attr] [Fintype G₀] [Fintype Gₜ] [Fintype Ctx] :
    Fintype (AnonCredQuery Attr G₀ Gₜ Ctx) :=
  Fintype.ofEquiv (Attr ⊕ ShowCommit Attr G₀ Gₜ Ctx)
    { toFun := fun
        | .inl attr => .issue attr
        | .inr inp => .showChal inp
      invFun := fun
        | .issue attr => .inl attr
        | .showChal inp => .inr inp
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Output of the salted random oracle: a nonzero group element and a field challenge. -/
public structure AnonCredOut (G₀ F : Type) [Zero G₀] where
  /-- Nonzero group hash component used by `.issue` queries. -/
  elem : NonZero G₀
  /-- Field challenge component used by `.showChal` queries. -/
  chal : F
  deriving DecidableEq

/-- `Fintype` instance for `AnonCredOut G0 F`. -/
public noncomputable instance instFintypeAnonCredOut {G₀ F : Type} [Zero G₀] [Fintype G₀]
    [DecidableEq G₀] [Fintype F] : Fintype (AnonCredOut G₀ F) :=
  Fintype.ofEquiv (NonZero G₀ × F)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun o => (o.elem, o.chal)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- `Nonempty` instance for `AnonCredOut G0 F`. -/
public instance instNonemptyAnonCredOut {G₀ F : Type} [Zero G₀] [Nontrivial G₀] [Nonempty F] :
    Nonempty (AnonCredOut G₀ F) :=
  ⟨⟨Classical.arbitrary (NonZero G₀), Classical.arbitrary F⟩⟩

/-- Cardinality of `AnonCredOut G0 F`. -/
public theorem card_anonCredOut {G₀ F : Type} [Zero G₀] [Fintype G₀] [DecidableEq G₀]
    [Fintype F] :
    Fintype.card (AnonCredOut G₀ F) = Fintype.card (NonZero G₀) * Fintype.card F := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr
    { toFun := fun o => (o.elem, o.chal)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-! ### Scheme Algorithms and Exact Correctness -/

section Scheme

variable {F G₀ G₁ Gₜ Salt Attr Ctx : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Salted random-oracle credential issuance on attribute `attr` and user secret `u`. -/
@[expose] public def anonCredIssue
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (sk : IssuerSK F) (a : Salt) (attr : Attr) (u : F) : AnonCred F G₀ :=
  ⟨u, ((sk.skX : F) + u * sk.skY) • (H (a, .issue attr)).elem.val⟩

/-- Verification of an issued credential `cred` for attribute `attr` under `(pk, a)`. -/
@[expose] public def anonCredVerifyCred [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (cred : AnonCred F G₀) : Bool :=
  decide (pair cred.elem g₁ =
    pair (H (a, .issue attr)).elem.val (pk.pkX + cred.userSecret • pk.pkY))

/-- Exact issuance correctness: every honestly issued credential verifies. -/
@[simp] public theorem anonCredVerifyCred_issue [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (u : F) :
    anonCredVerifyCred pair g₁ (sk.pkOf g₁) H a attr (anonCredIssue H sk a attr u) = true := by
  simp only [anonCredVerifyCred, anonCredIssue, IssuerSK.pkOf, decide_eq_true_eq, map_add,
    map_smul, add_smul, mul_smul, LinearMap.add_apply, LinearMap.smul_apply]

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- Distinct user secrets receive distinct credentials whenever `sk.skY != 0`. -/
public theorem anonCredIssue_ne_of_ne (sk : IssuerSK F)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) {u₀ u₁ : F} (hY : sk.skY ≠ 0) (hu : u₀ ≠ u₁) :
    (anonCredIssue H sk a attr u₀).elem ≠ (anonCredIssue H sk a attr u₁).elem := by
  intro heq
  simp only [anonCredIssue] at heq
  have hsub : ((u₀ - u₁) * sk.skY) • (H (a, .issue attr)).elem.val = 0 := by
    have h0 : (((sk.skX : F) + u₀ * sk.skY) - ((sk.skX : F) + u₁ * sk.skY)) •
        (H (a, .issue attr)).elem.val = 0 := by
      rw [sub_smul, heq, sub_self]
    rwa [show ((sk.skX : F) + u₀ * sk.skY) - ((sk.skX : F) + u₁ * sk.skY) =
      (u₀ - u₁) * sk.skY by ring] at h0
  rcases smul_eq_zero.mp hsub with hc | hh
  · exact mul_ne_zero (sub_ne_zero.mpr hu) hY hc
  · exact (H (a, .issue attr)).elem.property hh

/-- Unlinkable presentation with a salted Fiat-Shamir proof of credential possession. -/
@[expose] public def anonCredShow
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (cred : AnonCred F G₀) (coins : ShowCoins F) :
    ShowProof G₀ Gₜ F :=
  let h := (H (a, .issue attr)).elem.val
  let sig1 := (coins.blind : F) • h
  let sig2 := (coins.blind : F) • (cred.elem + coins.shift • h)
  let commit1 := coins.randR • h
  let commit2 := coins.randU • pair sig1 pk.pkY + coins.randT • pair sig1 g₁
  let c := (H (a, .showChal ⟨attr, ctx, sig1, sig2, commit1, commit2⟩)).chal
  ⟨sig1, sig2, commit1, commit2,
    coins.randR + c * (coins.blind : F),
    coins.randU + c * cred.userSecret,
    coins.randT + c * coins.shift⟩

/-- Algebraic verification predicate on a presentation proof given base `h` and challenge `c`. -/
@[expose] public def anonCredVerifyCheck [DecidableEq G₀] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁) (h : G₀) (c : F)
    (pf : ShowProof G₀ Gₜ F) : Bool :=
  decide (pf.sig1 ≠ 0 ∧
    pf.respR • h = pf.commit1 + c • pf.sig1 ∧
    pf.respU • pair pf.sig1 pk.pkY + pf.respT • pair pf.sig1 g₁ =
      pf.commit2 + c • (pair pf.sig2 g₁ - pair pf.sig1 pk.pkX))

/-- Full presentation verification querying `(a, .issue attr)` and `(a, .showChal ...)`. -/
@[expose] public def anonCredVerifyShow [DecidableEq G₀] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (pf : ShowProof G₀ Gₜ F) : Bool :=
  anonCredVerifyCheck pair g₁ pk (H (a, .issue attr)).elem.val
    (H (a, .showChal (pf.commitOf attr ctx))).chal pf

/-- Exact presentation correctness for any valid credential `cred` passing `anonCredVerifyCred`. -/
public theorem anonCredVerifyShow_of_verifyCred [DecidableEq G₀] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pk : IssuerPK G₁)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (cred : AnonCred F G₀) (coins : ShowCoins F)
    (hcred : anonCredVerifyCred pair g₁ pk H a attr cred = true) :
    anonCredVerifyShow pair g₁ pk H a attr ctx
      (anonCredShow pair g₁ pk H a attr ctx cred coins) = true := by
  have hpair : pair cred.elem g₁ =
      pair (H (a, .issue attr)).elem.val (pk.pkX + cred.userSecret • pk.pkY) :=
    of_decide_eq_true hcred
  dsimp only [anonCredVerifyShow, anonCredVerifyCheck, anonCredShow, ShowProof.commitOf]
  apply decide_eq_true
  refine ⟨smul_ne_zero coins.blind.ne_zero (H (a, .issue attr)).elem.property, ?_, ?_⟩
  · rw [add_smul, mul_smul]
  · have hdiff :
        pair ((coins.blind : F) • (cred.elem + coins.shift • (H (a, .issue attr)).elem.val)) g₁ -
          pair ((coins.blind : F) • (H (a, .issue attr)).elem.val) pk.pkX =
        cred.userSecret • pair ((coins.blind : F) • (H (a, .issue attr)).elem.val) pk.pkY +
          coins.shift • pair ((coins.blind : F) • (H (a, .issue attr)).elem.val) g₁ := by
      simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hpair]
      rw [smul_add, smul_add, smul_comm (coins.blind : F) cred.userSecret,
        smul_comm (coins.blind : F) coins.shift]
      abel
    set c := (H (a, .showChal
      ⟨attr, ctx, (coins.blind : F) • (H (a, .issue attr)).elem.val,
        (coins.blind : F) • (cred.elem + coins.shift • (H (a, .issue attr)).elem.val),
        coins.randR • (H (a, .issue attr)).elem.val,
        coins.randU • pair ((coins.blind : F) • (H (a, .issue attr)).elem.val) pk.pkY +
          coins.randT • pair ((coins.blind : F) • (H (a, .issue attr)).elem.val) g₁⟩)).chal
    rw [hdiff, add_smul, add_smul, mul_smul, mul_smul, smul_add]
    abel

/-- Exact issuance-and-show verification correctness. -/
@[simp] public theorem anonCredVerifyShow_show [DecidableEq G₀] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F)
    (H : Salt × AnonCredQuery Attr G₀ Gₜ Ctx → AnonCredOut G₀ F)
    (a : Salt) (attr : Attr) (ctx : Ctx) (u : F) (coins : ShowCoins F) :
    anonCredVerifyShow pair g₁ (sk.pkOf g₁) H a attr ctx
      (anonCredShow pair g₁ (sk.pkOf g₁) H a attr ctx
        (anonCredIssue H sk a attr u) coins) = true :=
  anonCredVerifyShow_of_verifyCred pair g₁ (sk.pkOf g₁) H a attr ctx _ coins
    (anonCredVerifyCred_issue pair g₁ sk H a attr u)

/-- Trapdoor-free co-CDH extractor from two forked accepting presentations sharing
`(sig1, sig2, commit1, commit2)` with distinct challenges `c1 != c2`: uses only `skY`, `h`,
and the two transcripts (never `skX`). -/
@[expose] public def anonCredExtractCoCDH (skY : F) (h : G₀)
    (pf₁ pf₂ : ShowProof G₀ Gₜ F) (c₁ c₂ : F) : G₀ :=
  let invDc := (c₁ - c₂)⁻¹
  let r := (pf₁.respR - pf₂.respR) * invDc
  let u := (pf₁.respU - pf₂.respU) * invDc
  let t := (pf₁.respT - pf₂.respT) * invDc
  r⁻¹ • pf₁.sig2 - (u * skY + t) • h

/-- **Algebraic Special Soundness.** Two accepting presentations with matching
`(sig1, sig2, commit1, commit2)` and distinct challenges `c1 != c2` deterministically yield
`skX * h` via `anonCredExtractCoCDH`. -/
public theorem anonCredExtractCoCDH_eq [DecidableEq G₀] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : IssuerSK F) (h : G₀) {pf₁ pf₂ : ShowProof G₀ Gₜ F} {c₁ c₂ : F}
    (hsig1 : pf₁.sig1 = pf₂.sig1) (hsig2 : pf₁.sig2 = pf₂.sig2)
    (hcom1 : pf₁.commit1 = pf₂.commit1) (hcom2 : pf₁.commit2 = pf₂.commit2)
    (hc : c₁ ≠ c₂)
    (h₁ : anonCredVerifyCheck pair g₁ (sk.pkOf g₁) h c₁ pf₁ = true)
    (h₂ : anonCredVerifyCheck pair g₁ (sk.pkOf g₁) h c₂ pf₂ = true) :
    anonCredExtractCoCDH sk.skY h pf₁ pf₂ c₁ c₂ = (sk.skX : F) • h := by
  simp only [anonCredVerifyCheck, decide_eq_true_eq] at h₁ h₂
  obtain ⟨hne, heqR₁, heqT₁⟩ := h₁
  obtain ⟨_, heqR₂, heqT₂⟩ := h₂
  rw [← hsig1, ← hcom1] at heqR₂
  rw [← hsig1, ← hsig2, ← hcom2] at heqT₂
  have hdc : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
  set invDc := (c₁ - c₂)⁻¹
  set r := (pf₁.respR - pf₂.respR) * invDc
  set u := (pf₁.respU - pf₂.respU) * invDc
  set t := (pf₁.respT - pf₂.respT) * invDc
  have hrh : r • h = pf₁.sig1 := by
    have hsub : (pf₁.respR - pf₂.respR) • h = (c₁ - c₂) • pf₁.sig1 := by
      rw [sub_smul, sub_smul, heqR₁, heqR₂]
      abel
    calc r • h = invDc • ((pf₁.respR - pf₂.respR) • h) := by
          dsimp only [r]
          rw [mul_comm, mul_smul]
      _ = invDc • ((c₁ - c₂) • pf₁.sig1) := by rw [hsub]
      _ = pf₁.sig1 := by rw [← mul_smul, inv_mul_cancel₀ hdc, one_smul]
  have hr_ne : r ≠ 0 := fun hr0 => hne (by rw [← hrh, hr0, zero_smul])
  have hpairEq : u • pair pf₁.sig1 (sk.pkOf g₁).pkY + t • pair pf₁.sig1 g₁ =
      pair pf₁.sig2 g₁ - pair pf₁.sig1 (sk.pkOf g₁).pkX := by
    have hsub : (pf₁.respU - pf₂.respU) • pair pf₁.sig1 (sk.pkOf g₁).pkY +
          (pf₁.respT - pf₂.respT) • pair pf₁.sig1 g₁ =
        (c₁ - c₂) • (pair pf₁.sig2 g₁ - pair pf₁.sig1 (sk.pkOf g₁).pkX) := by
      calc _ = (pf₁.respU • pair pf₁.sig1 (sk.pkOf g₁).pkY + pf₁.respT • pair pf₁.sig1 g₁) -
            (pf₂.respU • pair pf₁.sig1 (sk.pkOf g₁).pkY + pf₂.respT • pair pf₁.sig1 g₁) := by
              rw [sub_smul, sub_smul]
              abel
        _ = (pf₁.commit2 + c₁ • (pair pf₁.sig2 g₁ - pair pf₁.sig1 (sk.pkOf g₁).pkX)) -
            (pf₁.commit2 + c₂ • (pair pf₁.sig2 g₁ - pair pf₁.sig1 (sk.pkOf g₁).pkX)) := by
              rw [heqT₁, heqT₂]
        _ = _ := by
          rw [sub_smul]
          abel
    have hinv := congrArg (invDc • ·) hsub
    rw [smul_add, ← mul_smul, ← mul_smul, ← mul_smul, inv_mul_cancel₀ hdc, one_smul,
      mul_comm invDc, mul_comm invDc] at hinv
    exact hinv
  have hsig2_eq : pf₁.sig2 = r • (((sk.skX : F) + u * sk.skY + t) • h) := by
    apply hpair
    have h1 : pair pf₁.sig2 g₁ =
        pair pf₁.sig1 (sk.pkOf g₁).pkX + u • pair pf₁.sig1 (sk.pkOf g₁).pkY +
          t • pair pf₁.sig1 g₁ := by
      rw [add_assoc, hpairEq]
      abel
    dsimp only
    rw [h1, ← hrh, IssuerSK.pkOf]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_smul, mul_smul]
    rw [smul_add, smul_add, smul_comm r (sk.skX : F), smul_comm r u, smul_comm r sk.skY,
      smul_comm r t]
  change r⁻¹ • pf₁.sig2 - (u * sk.skY + t) • h = (sk.skX : F) • h
  rw [hsig2_eq, ← mul_smul, inv_mul_cancel₀ hr_ne, one_smul, add_assoc, add_smul,
    add_sub_cancel_right]

end Scheme

/-! ### Adaptive `q`-Issuance Unforgeability Experiment and `AI-ROM` Game -/

/-- Per-round input delivered to an adaptive unforgeability adversary: issuer public key,
public salt, and optional `(state, issuedElem)` from the previous issuance query. -/
public structure AnonCredForgeChallenge (G₁ Salt G₀ State : Type) where
  /-- Issuer public key `(pkX, pkY)`. -/
  pk : IssuerPK G₁
  /-- Public per-issuer salt. -/
  salt : Salt
  /-- Private adversary state and issued credential element from the previous round, if any. -/
  reply : Option (State × G₀)

/-- Adaptive unforgeability adversary action: request a credential on `(attr, userSecret)`
or submit a forged presentation `(attr, ctx, proof)`. -/
public inductive AnonCredForgeAction (Attr Ctx G₀ Gₜ F State : Type) where
  /-- Request a credential on `(attr, userSecret)` passing `nextState` to the next round. -/
  | issue (attr : Attr) (userSecret : F) (nextState : State)
  /-- Submit a candidate forged presentation `(attr, ctx, proof)`. -/
  | forge (attr : Attr) (ctx : Ctx) (proof : ShowProof G₀ Gₜ F)

/-- Type alias for the online stage of an adaptive `SaltedAnonCred` unforgeability adversary. -/
public abbrev AnonCredForgeOnline (G₁ Salt Attr Ctx G₀ Gₜ F State : Type) [Zero G₀] :=
  AnonCredForgeChallenge G₁ Salt G₀ State →
    ProbOracleComp (fun _ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx => AnonCredOut G₀ F)
      (AnonCredForgeAction Attr Ctx G₀ Gₜ F State)

/-- Type alias for an `S`-bit-advice `AI-ROM` adversary against `SaltedAnonCred` unforgeability. -/
public abbrev AnonCredForgeAdversary (G₁ Salt Attr Ctx G₀ Gₜ F State : Type) [Zero G₀] (S : ℕ) :=
  AIROMAdversary (Salt × AnonCredQuery Attr G₀ Gₜ Ctx) (AnonCredOut G₀ F) S
    (AnonCredForgeChallenge G₁ Salt G₀ State) (AnonCredForgeAction Attr Ctx G₀ Gₜ F State)

/-- Adaptive `r`-issuance-query unforgeability loop for `SaltedAnonCred`: tracks issued attributes
in `log`; a forgery `(attr, ctx, pf)` wins iff `attr not in log` and `anonCredVerifyShow` accepts.
-/
@[expose] public noncomputable def anonCredForgeLoop
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ] [DecidableEq Attr]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F) (a : Salt)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ℕ → List Attr → Option (State × G₀) →
      ProbOracleComp (fun _ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx => AnonCredOut G₀ F) Bool
  | r, log, st => do
    match ← B ⟨sk.pkOf g₁, a, st⟩ with
    | .forge attr ctx pf =>
      if attr ∈ log then return false
      else
        let hOut ← ProbOracleComp.query (a, .issue attr)
        let cOut ← ProbOracleComp.query (a, .showChal (pf.commitOf attr ctx))
        return anonCredVerifyCheck pair g₁ (sk.pkOf g₁) hOut.elem.val cOut.chal pf
    | .issue attr u st' =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let hOut ← ProbOracleComp.query (a, .issue attr)
        let elem := ((sk.skX : F) + u * sk.skY) • hOut.elem.val
        anonCredForgeLoop pair g₁ sk a B r' (attr :: log) (some (st', elem))

/-- Adaptive `q`-issuance unforgeability experiment for `SaltedAnonCred`: samples uniform issuer
key `sk <- $t IssuerSK F` and public salt `a <- $t Salt`, then runs `anonCredForgeLoop`. -/
@[expose] public noncomputable def anonCredForgeExp
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Attr]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ)
    (B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State) :
    ProbOracleComp (fun _ : Salt × AnonCredQuery Attr G₀ Gₜ Ctx => AnonCredOut G₀ F) Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ (IssuerSK F))
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  anonCredForgeLoop pair g₁ sk a B q [] none

/-- The `AI-ROM` adaptive `q`-issuance unforgeability game for `SaltedAnonCred`. -/
@[expose] public noncomputable def anonCredForgeGame
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀] [Nontrivial G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Attr] [DecidableEq Attr] [Fintype Ctx] [DecidableEq Ctx]
    {S : ℕ} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (q : ℕ)
    (A : AnonCredForgeAdversary G₁ Salt Attr Ctx G₀ Gₜ F State S) : Game :=
  airomGame (anonCredForgeExp pair g₁ q) A

private theorem isQueryBounded_anonCredForgeLoop
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ] [DecidableEq Attr]
    {T : ℕ} (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (sk : IssuerSK F) (a : Salt)
    {B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List Attr) (st : Option (State × G₀)),
      (anonCredForgeLoop pair g₁ sk a B r log st).IsQueryBounded ((r + 1) * T + r + 2)
  | 0, log, st => by
    unfold anonCredForgeLoop
    refine ((hB ⟨sk.pkOf g₁, a, st⟩).bind (m := 2) fun resp => ?_).mono (by omega)
    cases resp with
    | forge attr ctx pf =>
      by_cases hmem : attr ∈ log
      · simp only [hmem, ↓reduceIte]
        exact .pure false 2
      · simp only [hmem, ↓reduceIte]
        exact (IsQueryBounded.query (a, AnonCredQuery.issue attr)).bind fun _ =>
          (IsQueryBounded.query (a, AnonCredQuery.showChal (pf.commitOf attr ctx))).bind fun _ =>
            .pure _ 0
    | issue _ _ _ => exact .pure false 2
  | r' + 1, log, st => by
    unfold anonCredForgeLoop
    have hle : T + (1 + ((r' + 1) * T + r' + 2)) ≤ (r' + 2) * T + (r' + 1) + 2 := by
      have : (r' + 2) * T = T + (r' + 1) * T := by ring
      omega
    refine ((hB ⟨sk.pkOf g₁, a, st⟩).bind (m := 1 + ((r' + 1) * T + r' + 2))
      fun resp => ?_).mono hle
    cases resp with
    | forge attr ctx pf =>
      by_cases hmem : attr ∈ log
      · simp only [hmem, ↓reduceIte]
        exact .pure false _
      · simp only [hmem, ↓reduceIte]
        exact ((IsQueryBounded.query (a, AnonCredQuery.issue attr)).bind fun _ =>
          (IsQueryBounded.query (a, AnonCredQuery.showChal (pf.commitOf attr ctx))).bind fun _ =>
            .pure _ 0).mono (by omega)
    | issue attr u st' =>
      exact (IsQueryBounded.query (a, AnonCredQuery.issue attr)).bind fun hOut =>
        isQueryBounded_anonCredForgeLoop pair g₁ sk a hB r' (attr :: log)
          (some (st', ((sk.skX : F) + u * sk.skY) • hOut.elem.val))

/-- `anonCredForgeExp pair g1 q` lifts a per-round `T`-query adversary to a
`((q + 1) * T + q + 2)`-query experiment. -/
public theorem isQueryBounded_anonCredForgeExp
    {F G₀ G₁ Gₜ Salt Attr Ctx State : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G₀] [Module F G₀] [DecidableEq G₀]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Attr] {q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {B : AnonCredForgeOnline G₁ Salt Attr Ctx G₀ Gₜ F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (anonCredForgeExp pair g₁ q B).IsQueryBounded ((q + 1) * T + q + 2) := by
  unfold anonCredForgeExp
  simpa using (IsQueryBounded.sample ($ᵗ (IssuerSK F))).bind fun sk =>
    (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
      isQueryBounded_anonCredForgeLoop pair g₁ sk a hB q [] none

end Cslib.Crypto.AIROM.SaltedAnonCred
