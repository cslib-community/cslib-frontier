/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Uniform
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.FieldTheory.Finite.Basic

/-!
# Sakai–Ohgishi–Kasahara non-interactive identity-based key exchange (SOK-NIKE)

This module formalizes the algebraic core and exact `PMF` key-uniformity properties of
**SOK-NIKE** (Sakai, Ohgishi, and Kasahara, SCIS 2000; Paterson and Srinivasan, ASIACRYPT 2009)
over additive `ZMod q`-modules equipped with a `ZMod q`-bilinear pairing:

1. **Symmetric (Type-1) SOK-NIKE (`Params G GT q`):** given a symmetric bilinear pairing
   `pair : G →ₗ[ZMod q] G →ₗ[ZMod q] GT`, master secret `msk : ZMod q`, and identity map
   `H : Id → G`, each party `id` holds private key `extractSk msk H id = msk • H id` and computes
   `deriveKey P skA H idB = P.pair skA (H idB)`. Both parties arrive at the same shared key
   non-interactively (`deriveKey_symm`), equal to the KGC escrow value
   `msk • P.pair (H idA) (H idB)` (`deriveKey_eq_escrow`).
2. **Asymmetric (Type-2/3) SOK-NIKE (`AsymParams G₁ G₂ GT q`):** given a general bilinear pairing
   `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` and dual identity maps `H₁ : Id → G₁`, `H₂ : Id → G₂`,
   each party receives dual private keys `extractSk msk H₁ id` and `extractSk msk H₂ id`. Ordered
   role derivation satisfies `deriveKeyLeft = deriveKeyRight = msk • P.pair (H₁ idA) (H₂ idB)`
   (`deriveKeyLeft_eq_deriveKeyRight`), and the unordered combined key
   `deriveKeySym` (`pair sk₁A (H₂ idB) + pair (H₁ idB) sk₂A`) is invariant under swapping `A ↔ B`
   (`deriveKeySym_comm`).
3. **Exact `PMF` uniformity and master-secret injectivity (`[Fact q.Prime]`):** when
   `Fintype.card GT = q`, the shared key is uniformly distributed over `GT` under a uniform
   master secret whenever its base pairing value is nonzero (`map_deriveKey_msk_uniform`,
   `map_deriveKeyLeft_msk_uniform`, `map_deriveKeySym_msk_uniform`), and under a uniform peer
   identity element whenever `msk ≠ 0`, the pairing is left-nondegenerate, and the local identity
   element is nonzero (`map_deriveKey_peer_uniform`, `map_deriveKeyLeft_peer_uniform`). Distinct
   master secrets yield distinct keys whenever the base pairing is nonzero
   (`eq_msk_of_deriveKey_eq`, `eq_msk_of_deriveKeyLeft_eq`).

## Scope

* This module works over fixed additive `ZMod q`-modules with a plain `ZMod q`-bilinear map,
  distinct from the word-encoded `PairingGroupFamily` infrastructure in
  `CslibFrontier/Crypto/Computational/Pairing.lean` and the asymptotic identity-based encryption
  (`IBE` / `WordIBE`) security games in
  `CslibFrontier/Crypto/Computational/Encryption/IdentityBased.lean`.
* Algebraic agreement and escrow identities hold for every `q : ℕ` without primality, finiteness,
  or non-degeneracy assumptions.
* Computational bilinear Diffie–Hellman (BDH) hardness, Paterson–Srinivasan adaptive ID-NIKE
  security games, random-oracle modeling of `H`, and PPT word-level encodings are outside the scope
  of this module.

## Main definitions

* `Cslib.Crypto.SakaiOhgishiKasahara.extractSk`: KGC private-key extraction `msk • H id`.
* `Cslib.Crypto.SakaiOhgishiKasahara.Params`: symmetric Type-1 pairing parameters.
* `Cslib.Crypto.SakaiOhgishiKasahara.deriveKey`,
  `Cslib.Crypto.SakaiOhgishiKasahara.escrowKey`: symmetric SOK-NIKE shared-key derivation and KGC
  escrow formula.
* `Cslib.Crypto.SakaiOhgishiKasahara.AsymParams`: asymmetric Type-2/3 pairing parameters.
* `Cslib.Crypto.SakaiOhgishiKasahara.deriveKeyLeft`,
  `Cslib.Crypto.SakaiOhgishiKasahara.deriveKeyRight`,
  `Cslib.Crypto.SakaiOhgishiKasahara.deriveKeySym`: ordered-role and unordered symmetric key
  derivation for asymmetric pairings.

## Main results

* `Cslib.Crypto.SakaiOhgishiKasahara.deriveKey_eq_escrow`,
  `Cslib.Crypto.SakaiOhgishiKasahara.deriveKey_symm`: Type-1 escrow identity and exact
  non-interactive key agreement.
* `Cslib.Crypto.SakaiOhgishiKasahara.deriveKeyLeft_eq_escrow`,
  `Cslib.Crypto.SakaiOhgishiKasahara.deriveKeyRight_eq_escrow`,
  `Cslib.Crypto.SakaiOhgishiKasahara.deriveKeyLeft_eq_deriveKeyRight`,
  `Cslib.Crypto.SakaiOhgishiKasahara.deriveKeySym_eq_escrow`,
  `Cslib.Crypto.SakaiOhgishiKasahara.deriveKeySym_comm`: Type-2/3 escrow identities, ordered-role
  agreement, and unordered swap invariance.
* `Cslib.Crypto.SakaiOhgishiKasahara.eq_msk_of_deriveKey_eq`,
  `Cslib.Crypto.SakaiOhgishiKasahara.eq_msk_of_deriveKeyLeft_eq`: distinct master secrets yield
  distinct derived keys whenever the base pairing value is nonzero.
* `Cslib.Crypto.SakaiOhgishiKasahara.map_deriveKey_msk_uniform`,
  `Cslib.Crypto.SakaiOhgishiKasahara.map_deriveKeyLeft_msk_uniform`,
  `Cslib.Crypto.SakaiOhgishiKasahara.map_deriveKeySym_msk_uniform`: exact `PMF` uniformity over
  `GT` under a uniform master secret `msk : ZMod q`.
* `Cslib.Crypto.SakaiOhgishiKasahara.map_deriveKey_peer_uniform`,
  `Cslib.Crypto.SakaiOhgishiKasahara.map_deriveKeyLeft_peer_uniform`: exact `PMF` uniformity over
  `GT` under a uniform peer identity element for any fixed `msk ≠ 0` and left-nondegenerate
  pairing.
-/

public section

namespace Cslib.Crypto.SakaiOhgishiKasahara

open Cslib.Probability

/-! ### 1. Key extraction and symmetric Type-1 SOK-NIKE -/

/-- KGC private-key extraction `msk • H id` in a `ZMod q`-module `G`. -/
@[expose] def extractSk {q : ℕ} {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (msk : ZMod q) (H : Id → G) (id : Id) : G :=
  msk • H id

/-- Parameters for symmetric (Type-1) SOK-NIKE: a symmetric `ZMod q`-bilinear pairing
`pair : G →ₗ[ZMod q] G →ₗ[ZMod q] GT`. -/
structure Params (G GT : Type*) (q : ℕ)
    [AddCommGroup G] [Module (ZMod q) G]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Bilinear pairing map `G × G → GT`. -/
  pair : G →ₗ[ZMod q] G →ₗ[ZMod q] GT
  /-- Symmetry of the Type-1 pairing. -/
  pair_symm : ∀ x y : G, pair x y = pair y x

section Symmetric

variable {q : ℕ} {G GT Id : Type*}
  [AddCommGroup G] [Module (ZMod q) G]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Shared key derived by party `A` holding `skA` for peer `idB`: `P.pair skA (H idB)`. -/
@[expose] def deriveKey (P : Params G GT q) (skA : G) (H : Id → G) (idB : Id) : GT :=
  P.pair skA (H idB)

/-- KGC escrow key `msk • P.pair (H idA) (H idB)` for identities `idA` and `idB`. -/
@[expose] def escrowKey (P : Params G GT q) (msk : ZMod q) (H : Id → G) (idA idB : Id) : GT :=
  msk • P.pair (H idA) (H idB)

/-- **Type-1 KGC key-escrow identity**: `deriveKey` with an honestly extracted private key equals
`msk • P.pair (H idA) (H idB)`. -/
theorem deriveKey_eq_escrow (P : Params G GT q) (msk : ZMod q) (H : Id → G) (idA idB : Id) :
    deriveKey P (extractSk msk H idA) H idB = escrowKey P msk H idA idB := by
  rw [deriveKey, extractSk, escrowKey, map_smul, LinearMap.smul_apply]

/-- **Type-1 non-interactive key agreement**: parties `idA` and `idB` derive the exact same shared
key without interaction. -/
theorem deriveKey_symm (P : Params G GT q) (msk : ZMod q) (H : Id → G) (idA idB : Id) :
    deriveKey P (extractSk msk H idA) H idB = deriveKey P (extractSk msk H idB) H idA := by
  rw [deriveKey_eq_escrow, deriveKey_eq_escrow, escrowKey, escrowKey, P.pair_symm]

end Symmetric

/-! ### 2. Asymmetric Type-2/3 SOK-NIKE -/

/-- Parameters for asymmetric (Type-2/3) SOK-NIKE: a `ZMod q`-bilinear pairing
`pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`. -/
structure AsymParams (G₁ G₂ GT : Type*) (q : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Bilinear pairing map `G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

section Asymmetric

variable {q : ℕ} {G₁ G₂ GT Id : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Left-role key derivation `P.pair sk₁A (H₂ idB)` using `A`'s `G₁` private key. -/
@[expose] def deriveKeyLeft (P : AsymParams G₁ G₂ GT q) (sk₁A : G₁) (H₂ : Id → G₂)
    (idB : Id) : GT :=
  P.pair sk₁A (H₂ idB)

/-- Right-role key derivation `P.pair (H₁ idA) sk₂B` using `B`'s `G₂` private key. -/
@[expose] def deriveKeyRight (P : AsymParams G₁ G₂ GT q) (H₁ : Id → G₁) (idA : Id)
    (sk₂B : G₂) : GT :=
  P.pair (H₁ idA) sk₂B

/-- Unordered symmetric combined key `P.pair sk₁A (H₂ idB) + P.pair (H₁ idB) sk₂A` derived by party
`A` holding dual private keys `(sk₁A, sk₂A)` for peer `idB`. -/
@[expose] def deriveKeySym (P : AsymParams G₁ G₂ GT q) (sk₁A : G₁) (sk₂A : G₂)
    (H₁ : Id → G₁) (H₂ : Id → G₂) (idB : Id) : GT :=
  P.pair sk₁A (H₂ idB) + P.pair (H₁ idB) sk₂A

/-- **Type-2/3 left-role escrow identity**: `deriveKeyLeft` equals
`msk • P.pair (H₁ idA) (H₂ idB)`. -/
theorem deriveKeyLeft_eq_escrow (P : AsymParams G₁ G₂ GT q) (msk : ZMod q)
    (H₁ : Id → G₁) (H₂ : Id → G₂) (idA idB : Id) :
    deriveKeyLeft P (extractSk msk H₁ idA) H₂ idB = msk • P.pair (H₁ idA) (H₂ idB) := by
  rw [deriveKeyLeft, extractSk, map_smul, LinearMap.smul_apply]

/-- **Type-2/3 right-role escrow identity**: `deriveKeyRight` equals
`msk • P.pair (H₁ idA) (H₂ idB)`. -/
theorem deriveKeyRight_eq_escrow (P : AsymParams G₁ G₂ GT q) (msk : ZMod q)
    (H₁ : Id → G₁) (H₂ : Id → G₂) (idA idB : Id) :
    deriveKeyRight P H₁ idA (extractSk msk H₂ idB) = msk • P.pair (H₁ idA) (H₂ idB) := by
  rw [deriveKeyRight, extractSk, map_smul]

/-- **Type-2/3 ordered-role key agreement**: the left and right roles derive the same shared
key non-interactively. -/
theorem deriveKeyLeft_eq_deriveKeyRight (P : AsymParams G₁ G₂ GT q) (msk : ZMod q)
    (H₁ : Id → G₁) (H₂ : Id → G₂) (idA idB : Id) :
    deriveKeyLeft P (extractSk msk H₁ idA) H₂ idB =
      deriveKeyRight P H₁ idA (extractSk msk H₂ idB) := by
  rw [deriveKeyLeft_eq_escrow, deriveKeyRight_eq_escrow]

/-- **Type-2/3 combined-key escrow identity**: `deriveKeySym` equals
`msk • (P.pair (H₁ idA) (H₂ idB) + P.pair (H₁ idB) (H₂ idA))`. -/
theorem deriveKeySym_eq_escrow (P : AsymParams G₁ G₂ GT q) (msk : ZMod q)
    (H₁ : Id → G₁) (H₂ : Id → G₂) (idA idB : Id) :
    deriveKeySym P (extractSk msk H₁ idA) (extractSk msk H₂ idA) H₁ H₂ idB =
      msk • (P.pair (H₁ idA) (H₂ idB) + P.pair (H₁ idB) (H₂ idA)) := by
  rw [deriveKeySym, extractSk, extractSk, map_smul, LinearMap.smul_apply, map_smul, smul_add]

/-- **Type-2/3 unordered symmetric key agreement**: `deriveKeySym` is invariant under swapping
`idA ↔ idB`. -/
theorem deriveKeySym_comm (P : AsymParams G₁ G₂ GT q) (msk : ZMod q)
    (H₁ : Id → G₁) (H₂ : Id → G₂) (idA idB : Id) :
    deriveKeySym P (extractSk msk H₁ idA) (extractSk msk H₂ idA) H₁ H₂ idB =
      deriveKeySym P (extractSk msk H₁ idB) (extractSk msk H₂ idB) H₁ H₂ idA := by
  rw [deriveKeySym_eq_escrow, deriveKeySym_eq_escrow, add_comm]

end Asymmetric

/-! ### 3. Prime-order master-secret injectivity and exact `PMF` uniformity -/

section Prime

variable {q : ℕ} [Fact q.Prime] {G G₁ G₂ GT Id : Type*}
  [AddCommGroup G] [Module (ZMod q) G]
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

private theorem smul_surjective_of_ne_zero [Fintype GT] (hcard : Fintype.card GT = q)
    {t : GT} (ht : t ≠ 0) : Function.Surjective (fun m : ZMod q => m • t) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨smul_left_injective (ZMod q) ht, by rw [ZMod.card, hcard]⟩).surjective

private theorem map_smul_uniform [Fintype GT] (hcard : Fintype.card GT = q)
    {t : GT} (ht : t ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun m : ZMod q => m • t) =
      PMF.uniformOfFintype GT :=
  Probability.PMF.uniformOfFintype_map_addHom
    (LinearMap.toSpanSingleton (ZMod q) GT t).toAddMonoidHom
    (smul_surjective_of_ne_zero hcard ht)

private theorem map_linearMap_uniform {V : Type*} [AddCommGroup V] [Module (ZMod q) V]
    [Fintype V] [Fintype GT] (hcard : Fintype.card GT = q)
    (f : V →ₗ[ZMod q] GT) (hf : f ≠ 0) :
    (PMF.uniformOfFintype V).map f = PMF.uniformOfFintype GT := by
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, f v₀ ≠ 0 := by
    by_contra hall
    exact hf <| LinearMap.ext fun v => by_contra fun hne => hall ⟨v, hne⟩
  refine Probability.PMF.uniformOfFintype_map_addHom f.toAddMonoidHom fun y => ?_
  obtain ⟨a, rfl⟩ := smul_surjective_of_ne_zero hcard hv₀ y
  exact ⟨a • v₀, f.map_smul a v₀⟩

/-- **Type-1 master-secret injectivity**: when `P.pair (H idA) (H idB) ≠ 0`, two master secrets
yielding the same derived key must be equal (so mismatched `msk₁ ≠ msk₂` breaks agreement). -/
theorem eq_msk_of_deriveKey_eq (P : Params G GT q) (H : Id → G) (idA idB : Id)
    (hne : P.pair (H idA) (H idB) ≠ 0) {msk₁ msk₂ : ZMod q}
    (heq : deriveKey P (extractSk msk₁ H idA) H idB =
      deriveKey P (extractSk msk₂ H idA) H idB) :
    msk₁ = msk₂ := by
  rw [deriveKey_eq_escrow, deriveKey_eq_escrow, escrowKey, escrowKey] at heq
  exact smul_left_injective (ZMod q) hne heq

/-- **Type-2/3 master-secret injectivity**: when `P.pair (H₁ idA) (H₂ idB) ≠ 0`, two master secrets
yielding the same left-role derived key must be equal. -/
theorem eq_msk_of_deriveKeyLeft_eq (P : AsymParams G₁ G₂ GT q) (H₁ : Id → G₁) (H₂ : Id → G₂)
    (idA idB : Id) (hne : P.pair (H₁ idA) (H₂ idB) ≠ 0) {msk₁ msk₂ : ZMod q}
    (heq : deriveKeyLeft P (extractSk msk₁ H₁ idA) H₂ idB =
      deriveKeyLeft P (extractSk msk₂ H₁ idA) H₂ idB) :
    msk₁ = msk₂ := by
  rw [deriveKeyLeft_eq_escrow, deriveKeyLeft_eq_escrow] at heq
  exact smul_left_injective (ZMod q) hne heq

/-- **Type-1 uniformity over `msk`**: when `Fintype.card GT = q` and `P.pair (H idA) (H idB) ≠ 0`,
a uniform master secret induces the uniform distribution on `GT`. -/
theorem map_deriveKey_msk_uniform [Fintype GT] (hcard : Fintype.card GT = q)
    (P : Params G GT q) (H : Id → G) (idA idB : Id)
    (hne : P.pair (H idA) (H idB) ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun msk => deriveKey P (extractSk msk H idA) H idB) =
      PMF.uniformOfFintype GT := by
  have hfun : (fun msk => deriveKey P (extractSk msk H idA) H idB) =
      (fun msk : ZMod q => msk • P.pair (H idA) (H idB)) :=
    funext fun msk => deriveKey_eq_escrow P msk H idA idB
  rw [hfun]
  exact map_smul_uniform hcard hne

/-- **Type-2/3 ordered-role uniformity over `msk`**: when `Fintype.card GT = q` and
`P.pair (H₁ idA) (H₂ idB) ≠ 0`, a uniform master secret induces the uniform distribution on `GT`. -/
theorem map_deriveKeyLeft_msk_uniform [Fintype GT] (hcard : Fintype.card GT = q)
    (P : AsymParams G₁ G₂ GT q) (H₁ : Id → G₁) (H₂ : Id → G₂) (idA idB : Id)
    (hne : P.pair (H₁ idA) (H₂ idB) ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map
        (fun msk => deriveKeyLeft P (extractSk msk H₁ idA) H₂ idB) =
      PMF.uniformOfFintype GT := by
  have hfun : (fun msk => deriveKeyLeft P (extractSk msk H₁ idA) H₂ idB) =
      (fun msk : ZMod q => msk • P.pair (H₁ idA) (H₂ idB)) :=
    funext fun msk => deriveKeyLeft_eq_escrow P msk H₁ H₂ idA idB
  rw [hfun]
  exact map_smul_uniform hcard hne

/-- **Type-2/3 combined-key uniformity over `msk`**: when `Fintype.card GT = q` and
`P.pair (H₁ idA) (H₂ idB) + P.pair (H₁ idB) (H₂ idA) ≠ 0`, a uniform master secret induces the
uniform distribution on `GT`. -/
theorem map_deriveKeySym_msk_uniform [Fintype GT] (hcard : Fintype.card GT = q)
    (P : AsymParams G₁ G₂ GT q) (H₁ : Id → G₁) (H₂ : Id → G₂) (idA idB : Id)
    (hne : P.pair (H₁ idA) (H₂ idB) + P.pair (H₁ idB) (H₂ idA) ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map
        (fun msk => deriveKeySym P (extractSk msk H₁ idA) (extractSk msk H₂ idA) H₁ H₂ idB) =
      PMF.uniformOfFintype GT := by
  have hfun :
      (fun msk => deriveKeySym P (extractSk msk H₁ idA) (extractSk msk H₂ idA) H₁ H₂ idB) =
      (fun msk : ZMod q => msk • (P.pair (H₁ idA) (H₂ idB) + P.pair (H₁ idB) (H₂ idA))) :=
    funext fun msk => deriveKeySym_eq_escrow P msk H₁ H₂ idA idB
  rw [hfun]
  exact map_smul_uniform hcard hne

/-- **Type-1 uniformity over a uniform peer element**: for fixed `msk ≠ 0`, left-nondegenerate `P`,
`H idA ≠ 0`, and `Fintype.card GT = q`, evaluating `deriveKey` on a uniform peer element `hB : G`
yields `PMF.uniformOfFintype GT`. -/
theorem map_deriveKey_peer_uniform [Fintype G] [Fintype GT] (hcard : Fintype.card GT = q)
    (P : Params G GT q) (hnondeg : ∀ a : G, P.pair a = 0 → a = 0)
    {msk : ZMod q} (hmsk : msk ≠ 0) (H : Id → G) (idA : Id) (hA : H idA ≠ 0) :
    (PMF.uniformOfFintype G).map (fun hB => deriveKey P (extractSk msk H idA) id hB) =
      PMF.uniformOfFintype GT :=
  map_linearMap_uniform hcard (P.pair (extractSk msk H idA)) fun hz =>
    (smul_eq_zero.mp (hnondeg _ hz)).elim hmsk hA

/-- **Type-2/3 uniformity over a uniform peer element**: for fixed `msk ≠ 0`, left-nondegenerate
`P`, `H₁ idA ≠ 0`, and `Fintype.card GT = q`, evaluating `deriveKeyLeft` on a uniform peer element
`hB : G₂` (of any finite dimension) yields `PMF.uniformOfFintype GT`. -/
theorem map_deriveKeyLeft_peer_uniform [Fintype G₂] [Fintype GT] (hcard : Fintype.card GT = q)
    (P : AsymParams G₁ G₂ GT q) (hnondeg : ∀ a : G₁, P.pair a = 0 → a = 0)
    {msk : ZMod q} (hmsk : msk ≠ 0) (H₁ : Id → G₁) (idA : Id) (hA : H₁ idA ≠ 0) :
    (PMF.uniformOfFintype G₂).map (fun hB => deriveKeyLeft P (extractSk msk H₁ idA) id hB) =
      PMF.uniformOfFintype GT :=
  map_linearMap_uniform hcard (P.pair (extractSk msk H₁ idA)) fun hz =>
    (smul_eq_zero.mp (hnondeg _ hz)).elim hmsk hA

end Prime

end Cslib.Crypto.SakaiOhgishiKasahara
