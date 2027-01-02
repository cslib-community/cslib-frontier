/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Salted Random-Oracle Unidirectional Proxy Re-Signatures: Definitions and Correctness

Scheme-level definitions and exact algebraic correctness for salted random-oracle unidirectional
proxy re-signatures over an abstract bilinear pairing group `PrsPairing SK PK X GT`.

## Construction

Given a public salt `a : Salt` and domain-separated random oracle
`H : Salt x ReSigTag PK M -> X` with constructors `tagSign (pk, m)` and `tagDeleg (pkA, pkB)`:

* **Direct signing**: `sign G H sk a m = (a, sgn sk (H (a, tagSign (pkOf sk, m))))`.
* **Direct verification**: accepts `sig` on `(pk, a, m)` iff `sig.salt = a` and
  `pair (H (a, tagSign (pk, m))) pk = pairGen sig.elem`.
* **Non-interactive unidirectional re-signing key generation**: delegator `B` computes
  `reKeyGen G H skB a pkA = sgn skB (H (a, tagDeleg (pkA, pkOf skB)))` without knowing `skA`.
* **Proxy re-signing**: a semi-trusted proxy transforms a delegatee signature `sigA` under `pkA`
  into a delegator re-signed signature `reSign pkA rk sigA = (sigA.salt, pkA, sigA.elem + rk)`
  under `pkB` using zero random-oracle queries.
* **Re-signed verification**: accepts `rsig` on `(pkB, a, m)` iff `rsig.salt = a` and
  `pair (H (a, tagSign (rsig.delegatee, m))) rsig.delegatee +
   pair (H (a, tagDeleg (rsig.delegatee, pkB))) pkB = pairGen rsig.elem`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedProxyReSig.ReSigTag`, `.tagSign`, `.tagDeleg`, `.ReSigDomain`:
  domain-separated salted random-oracle inputs.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.PrsPairing`, `.PrsPairing.identity`, `.PrsPairing.ofField`:
  abstract bilinear pairing group and closed instantiations (including injective `pkOf` over any
  field).
* `Cslib.Crypto.AIROM.SaltedProxyReSig.DirectSig`, `.ReSignedSig`: direct and proxy-transformed
  signatures (structurally separating re-signed level-1 signatures from direct level-2 signatures).
* `Cslib.Crypto.AIROM.SaltedProxyReSig.sign`, `.verifyDirect`, `.reKeyGen`, `.reSign`,
  `.verifyReSigned`: scheme algorithms.

## Main results

* `Cslib.Crypto.AIROM.SaltedProxyReSig.verifyDirect_iff`, `.verifyDirect_sign`,
  `.verifyDirect_unique`: exact direct verification correctness and uniqueness.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.verifyReSigned_reSign_of_verifyDirect`,
  `.verifyReSigned_reSign_sign`: exact re-signing correctness for arbitrary valid delegatee
  signatures and end-to-end sign-then-reSign correctness.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.verifyReSigned_iff_honest`, `.verifyReSigned_unique`:
  exact characterization and uniqueness of honest re-signed signatures.
* `Cslib.Crypto.AIROM.SaltedProxyReSig.extractDirect_of_verifyReSigned`,
  `.reKey_eq_of_verifyReSigned_sub`: exact algebraic extraction lemmas underlying limited-proxy
  unforgeability and non-transferability.
-/

namespace Cslib.Crypto.AIROM.SaltedProxyReSig

/-! ### Domain-Separated Salted Random Oracle Tags -/

/-- Domain-separation tag for the salted proxy re-signature random oracle, separating signing
queries `sign pk msg` from unidirectional delegation queries `deleg delegatee delegator`. -/
public inductive ReSigTag (PK M : Type) where
  /-- Signing hash domain bound to public key `pk` and message `msg`. -/
  | sign (pk : PK) (msg : M)
  /-- Delegation hash domain authorizing re-signing from `delegatee` to `delegator`. -/
  | deleg (delegatee delegator : PK)
  deriving DecidableEq

/-- Domain-separated signing tag `tagSign (pk, m)` for `H (a, tagSign (pk, m))`. -/
@[expose] public def tagSign {PK M : Type} (p : PK × M) : ReSigTag PK M :=
  .sign p.1 p.2

/-- Domain-separated delegation tag `tagDeleg (pkA, pkB)` for `H (a, tagDeleg (pkA, pkB))`. -/
@[expose] public def tagDeleg {PK M : Type} (p : PK × PK) : ReSigTag PK M :=
  .deleg p.1 p.2

/-- `tagSign` is injective. -/
public theorem tagSign_injective {PK M : Type} : Function.Injective (tagSign (PK := PK) (M := M)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by
    cases h
    rfl

/-- `tagDeleg` is injective. -/
public theorem tagDeleg_injective {PK M : Type} :
    Function.Injective (tagDeleg (PK := PK) (M := M)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h => by
    cases h
    rfl

/-- Signing tags and delegation tags are always disjoint. -/
@[simp] public theorem tagSign_ne_tagDeleg {PK M : Type} (p : PK × M) (q : PK × PK) :
    tagSign p ≠ tagDeleg q := by
  intro h
  cases h

/-- Equivalence between `ReSigTag PK M` and `(PK x M) + (PK x PK)`. -/
@[expose] public def ReSigTag.equivSum (PK M : Type) :
    ReSigTag PK M ≃ (PK × M) ⊕ (PK × PK) where
  toFun
    | .sign pk m => Sum.inl (pk, m)
    | .deleg pkA pkB => Sum.inr (pkA, pkB)
  invFun
    | Sum.inl (pk, m) => .sign pk m
    | Sum.inr (pkA, pkB) => .deleg pkA pkB
  left_inv
    | .sign _ _ => rfl
    | .deleg _ _ => rfl
  right_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr (_, _) => rfl

public instance {PK M : Type} [Fintype PK] [Fintype M] : Fintype (ReSigTag PK M) :=
  Fintype.ofEquiv _ (ReSigTag.equivSum PK M).symm

public instance {PK M : Type} [Nonempty PK] : Nonempty (ReSigTag PK M) :=
  ⟨.deleg (Classical.arbitrary PK) (Classical.arbitrary PK)⟩

/-- Full salted random-oracle domain `Salt x ReSigTag PK M`. -/
public abbrev ReSigDomain (Salt PK M : Type) : Type :=
  Salt × ReSigTag PK M

/-! ### Abstract Bilinear Pairing Group -/

/-- Abstract bilinear pairing group for salted unidirectional proxy re-signatures:
an additive hash/signature group `X`, a target group `GT`, secret signing automorphisms
`sgn sk : X AddEquiv X` (textbook `y |-> sk . y`), public key derivation `pkOf sk` (textbook
`sk |-> sk . g`), pairing `pair y pk` (textbook `e(y, pk)`), and additive generator pairing
`pairGen sigma` (textbook `e(sigma, g)`), subject to bilinearity and non-degeneracy. -/
public structure PrsPairing (SK PK X GT : Type) [AddCommGroup X] [AddCommGroup GT] where
  /-- Public key derivation (textbook `sk |-> sk . g`). -/
  pkOf : SK → PK
  /-- Secret signing automorphism of the hash/signature group (textbook `y |-> sk . y`). -/
  sgn : SK → X ≃+ X
  /-- Pairing of a hash point against a public key (textbook `e(y, pk)`). -/
  pair : X → PK → GT
  /-- Additive pairing against the fixed generator (textbook `sigma |-> e(sigma, g)`). -/
  pairGen : X →+ GT
  /-- Bilinearity: `e(y, pkOf sk) = e(sgn sk y, g)`. -/
  pair_pkOf : ∀ sk y, pair y (pkOf sk) = pairGen (sgn sk y)
  /-- Non-degeneracy: `sigma |-> e(sigma, g)` is injective. -/
  pairGen_injective : Function.Injective pairGen

/-- Degenerate identity pairing on an additive group `X`: satisfies the pairing axioms with a
single key `Unit` (`sgn _ = id`, `pairGen = id`). Used only for closed non-vacuity witnesses. -/
@[expose] public def PrsPairing.identity (X : Type) [AddCommGroup X] :
    PrsPairing Unit Unit X X where
  pkOf _ := ()
  sgn _ := AddEquiv.refl X
  pair y _ := y
  pairGen := AddMonoidHom.id X
  pair_pkOf _ _ := rfl
  pairGen_injective := Function.injective_id

/-- Multiplicative-units pairing over any field `F`: secret keys `F^x`, public keys `F`, additive
hash/signature group `F`, `pkOf u = (u : F)`, `sgn u y = u * y`, `pair y pk = y * pk`, and
`pairGen = id`. Satisfies `Function.Injective pkOf` for closed key-privacy witnesses. -/
@[expose] public def PrsPairing.ofField (F : Type) [Field F] :
    PrsPairing Fˣ F F F where
  pkOf u := (u : F)
  sgn u :=
    { toFun := fun y => (u : F) * y
      invFun := fun y => ((u⁻¹ : Fˣ) : F) * y
      left_inv := fun y => by
        dsimp only
        rw [← mul_assoc]
        simp
      right_inv := fun y => by
        dsimp only
        rw [← mul_assoc]
        simp
      map_add' := fun x y => mul_add (u : F) x y }
  pair y pk := y * pk
  pairGen := AddMonoidHom.id F
  pair_pkOf u y := mul_comm y (u : F)
  pairGen_injective := Function.injective_id

/-- `pkOf` is injective for `PrsPairing.ofField F`. -/
public theorem pkOf_injective_ofField (F : Type) [Field F] :
    Function.Injective (PrsPairing.ofField F).pkOf :=
  fun _ _ h => Units.ext h

/-- Multi-key identity pairing on `(SK, X)` with `pkOf = id` and `sgn _ = id`: satisfies the
pairing axioms with injective `pkOf` for closed separation witnesses over arbitrary finite `SK`. -/
@[expose] public def PrsPairing.constKeys (SK X : Type) [AddCommGroup X] :
    PrsPairing SK SK X X where
  pkOf := id
  sgn _ := AddEquiv.refl X
  pair y _ := y
  pairGen := AddMonoidHom.id X
  pair_pkOf _ _ := rfl
  pairGen_injective := Function.injective_id

/-- `pkOf` is injective for `PrsPairing.constKeys SK X`. -/
public theorem pkOf_injective_constKeys (SK X : Type) [AddCommGroup X] :
    Function.Injective (PrsPairing.constKeys SK X).pkOf :=
  Function.injective_id

/-! ### Signatures and Scheme Algorithms -/

/-- A direct (level-2, re-signable) signature carrying the public salt and group element. -/
public structure DirectSig (Salt X : Type) where
  /-- Public salt bound to the signature. -/
  salt : Salt
  /-- Signature element `sgn sk (H (salt, tagSign (pk, m)))`. -/
  elem : X
  deriving DecidableEq

/-- A proxy-transformed (level-1, non-re-signable) signature under delegator `pkB`, carrying the
public salt, delegatee public key `delegatee`, and aggregated element `sigA.elem + rk`. -/
public structure ReSignedSig (PK Salt X : Type) where
  /-- Public salt bound to the signature. -/
  salt : Salt
  /-- Public key of the delegatee whose direct signature was transformed. -/
  delegatee : PK
  /-- Transformed signature element `sigA.elem + rk_{A->B}`. -/
  elem : X
  deriving DecidableEq

section Scheme

variable {SK PK Salt M X GT : Type} [AddCommGroup X] [AddCommGroup GT]

/-- The pairing check against `pkOf sk` holds on `(y, sigma)` iff `sigma = sgn sk y`. -/
public theorem pair_eq_pairGen_iff (G : PrsPairing SK PK X GT) (sk : SK) (y σ : X) :
    G.pair y (G.pkOf sk) = G.pairGen σ ↔ G.sgn sk y = σ := by
  rw [G.pair_pkOf]
  exact G.pairGen_injective.eq_iff

/-- Direct signing under secret key `sk` and public salt `a`:
`sign G H sk a m = (a, sgn sk (H (a, tagSign (pkOf sk, m))))`. -/
@[expose] public def sign (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (sk : SK) (a : Salt) (m : M) : DirectSig Salt X :=
  ⟨a, G.sgn sk (H (a, tagSign (G.pkOf sk, m)))⟩

/-- Public verification of a direct signature `sig` on `(pk, a, m)`. -/
@[expose] public def verifyDirect [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (pk : PK) (a : Salt) (m : M) (sig : DirectSig Salt X) : Bool :=
  decide (sig.salt = a ∧ G.pair (H (a, tagSign (pk, m))) pk = G.pairGen sig.elem)

/-- Non-interactive unidirectional re-signing key generation by delegator `skB` for delegatee
`pkA`: `rk_{A->B} = sgn skB (H (a, tagDeleg (pkA, pkOf skB)))`. -/
@[expose] public def reKeyGen (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (skB : SK) (a : Salt) (pkA : PK) : X :=
  G.sgn skB (H (a, tagDeleg (pkA, G.pkOf skB)))

/-- Semi-trusted proxy transformation of a delegatee signature `sigA` under `pkA` to a delegator
re-signed signature under `pkB` using `rk_{A->B}` (zero random-oracle queries). -/
@[expose] public def reSign (pkA : PK) (rk : X) (sigA : DirectSig Salt X) :
    ReSignedSig PK Salt X :=
  ⟨sigA.salt, pkA, sigA.elem + rk⟩

/-- Public verification of a re-signed signature `rsig` on `(pkB, a, m)`. -/
@[expose] public def verifyReSigned [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (pkB : PK) (a : Salt) (m : M) (rsig : ReSignedSig PK Salt X) : Bool :=
  decide (rsig.salt = a ∧
    G.pair (H (a, tagSign (rsig.delegatee, m))) rsig.delegatee +
      G.pair (H (a, tagDeleg (rsig.delegatee, pkB))) pkB = G.pairGen rsig.elem)

/-- Exact characterization of direct verification under `pkOf sk`. -/
public theorem verifyDirect_iff [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (sk : SK) (a : Salt) (m : M) (sig : DirectSig Salt X) :
    verifyDirect G H (G.pkOf sk) a m sig = true ↔ sig = sign G H sk a m := by
  obtain ⟨b, e⟩ := sig
  simp only [verifyDirect, sign, decide_eq_true_eq, pair_eq_pairGen_iff, DirectSig.mk.injEq]
  exact and_congr_right fun _ => eq_comm

/-- **Exact Direct Verification Correctness.** Every honest direct signature verifies. -/
@[simp] public theorem verifyDirect_sign [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (sk : SK) (a : Salt) (m : M) :
    verifyDirect G H (G.pkOf sk) a m (sign G H sk a m) = true :=
  (verifyDirect_iff G H sk a m _).mpr rfl

/-- **Direct Signature Uniqueness.** Any two valid direct signatures on `(pkOf sk, a, m)` agree. -/
public theorem verifyDirect_unique [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (sk : SK) (a : Salt) (m : M) {sig₁ sig₂ : DirectSig Salt X}
    (h₁ : verifyDirect G H (G.pkOf sk) a m sig₁ = true)
    (h₂ : verifyDirect G H (G.pkOf sk) a m sig₂ = true) : sig₁ = sig₂ :=
  ((verifyDirect_iff G H sk a m _).mp h₁).trans ((verifyDirect_iff G H sk a m _).mp h₂).symm

/-- **Exact Re-Signing Correctness.** Re-signing any valid direct signature `sigA` under an
arbitrary delegatee public key `pkA` with the honest re-signing key `rk = reKeyGen G H skB a pkA`
produces a valid re-signed signature under `pkOf skB`. -/
public theorem verifyReSigned_reSign_of_verifyDirect [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (pkA : PK) (skB : SK) (a : Salt) (m : M) (sigA : DirectSig Salt X)
    (hA : verifyDirect G H pkA a m sigA = true) :
    verifyReSigned G H (G.pkOf skB) a m (reSign pkA (reKeyGen G H skB a pkA) sigA) = true := by
  simp only [verifyDirect, decide_eq_true_eq] at hA
  simp only [verifyReSigned, reSign, reKeyGen, decide_eq_true_eq, map_add]
  exact ⟨hA.1, by rw [hA.2, G.pair_pkOf]⟩

/-- **End-to-End Sign-then-ReSign Correctness.** Signing with `skA` and re-signing with
`reKeyGen G H skB a (pkOf skA)` always passes `verifyReSigned` under `pkOf skB`. -/
@[simp] public theorem verifyReSigned_reSign_sign [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (skA skB : SK) (a : Salt) (m : M) :
    verifyReSigned G H (G.pkOf skB) a m
      (reSign (G.pkOf skA) (reKeyGen G H skB a (G.pkOf skA)) (sign G H skA a m)) = true :=
  verifyReSigned_reSign_of_verifyDirect G H (G.pkOf skA) skB a m _ (verifyDirect_sign G H skA a m)

/-- **Exact Characterization of Honest Re-Signed Verification.** When `rsig.delegatee = pkOf skA`,
`rsig` verifies under `pkOf skB` iff `rsig` equals `reSign (pkOf skA) rk (sign skA a m)`. -/
public theorem verifyReSigned_iff_honest [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (skA skB : SK) (a : Salt) (m : M) (rsig : ReSignedSig PK Salt X)
    (hdel : rsig.delegatee = G.pkOf skA) :
    verifyReSigned G H (G.pkOf skB) a m rsig = true ↔
      rsig = reSign (G.pkOf skA) (reKeyGen G H skB a (G.pkOf skA)) (sign G H skA a m) := by
  obtain ⟨b, d, e⟩ := rsig
  dsimp only at hdel
  subst hdel
  simp only [verifyReSigned, reSign, reKeyGen, sign, decide_eq_true_eq, ReSignedSig.mk.injEq,
    true_and]
  rw [G.pair_pkOf, G.pair_pkOf, ← map_add, G.pairGen_injective.eq_iff]
  exact and_congr_right fun _ => eq_comm

/-- **Re-Signed Signature Uniqueness.** Any two valid re-signed signatures under `pkOf skB`
attributed to `pkOf skA` on `(a, m)` coincide. -/
public theorem verifyReSigned_unique [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (skA skB : SK) (a : Salt) (m : M) {rsig₁ rsig₂ : ReSignedSig PK Salt X}
    (hd₁ : rsig₁.delegatee = G.pkOf skA) (hd₂ : rsig₂.delegatee = G.pkOf skA)
    (h₁ : verifyReSigned G H (G.pkOf skB) a m rsig₁ = true)
    (h₂ : verifyReSigned G H (G.pkOf skB) a m rsig₂ = true) : rsig₁ = rsig₂ :=
  ((verifyReSigned_iff_honest G H skA skB a m _ hd₁).mp h₁).trans
    ((verifyReSigned_iff_honest G H skA skB a m _ hd₂).mp h₂).symm

/-- **Delegatee Signature Extraction.** Subtracting the honest re-signing key `rk_{A->B}` from
any valid re-signed signature under `pkOf skB` with `delegatee = pkA` yields a valid direct
signature under `pkA`. -/
public theorem extractDirect_of_verifyReSigned [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (pkA : PK) (skB : SK) (a : Salt) (m : M) (rsig : ReSignedSig PK Salt X)
    (hdel : rsig.delegatee = pkA)
    (hver : verifyReSigned G H (G.pkOf skB) a m rsig = true) :
    verifyDirect G H pkA a m ⟨rsig.salt, rsig.elem - reKeyGen G H skB a pkA⟩ = true := by
  simp only [verifyReSigned, hdel, decide_eq_true_eq] at hver
  simp only [verifyDirect, reKeyGen, decide_eq_true_eq, map_sub]
  refine ⟨hver.1, ?_⟩
  rw [← G.pair_pkOf skB, ← hver.2, add_sub_cancel_right]

/-- **Re-Signing Key Extraction (Non-Transferability Basis).** Subtracting a valid direct
signature `sigC` under `pkC` from any valid re-signed signature under `pkOf skB` attributed to
`pkC` recovers the exact re-signing key `reKeyGen G H skB a pkC`. -/
public theorem reKey_eq_of_verifyReSigned_sub [DecidableEq Salt] [DecidableEq GT]
    (G : PrsPairing SK PK X GT) (H : ReSigDomain Salt PK M → X)
    (pkC : PK) (skB : SK) (a : Salt) (m : M)
    (rsig : ReSignedSig PK Salt X) (sigC : DirectSig Salt X)
    (hdel : rsig.delegatee = pkC)
    (hver : verifyReSigned G H (G.pkOf skB) a m rsig = true)
    (hC : verifyDirect G H pkC a m sigC = true) :
    rsig.elem - sigC.elem = reKeyGen G H skB a pkC := by
  simp only [verifyReSigned, hdel, decide_eq_true_eq] at hver
  simp only [verifyDirect, decide_eq_true_eq] at hC
  apply G.pairGen_injective
  rw [map_sub, ← hver.2, hC.2, add_sub_cancel_left, reKeyGen, G.pair_pkOf]

end Scheme

end Cslib.Crypto.AIROM.SaltedProxyReSig
