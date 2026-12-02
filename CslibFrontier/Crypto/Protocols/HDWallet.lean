/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Uniform
public import Mathlib.Algebra.Field.ZMod

/-!
# Hierarchical Deterministic Wallets

Additive hierarchical deterministic key derivation in the style of BIP-32 (Wuille, 2012;
Gutoski and Stebila, FC 2015) over an additive `ZMod q`-module `G`.

An extended private key `ExtPrivKey q C` bundles a scalar `sk : ZMod q` with a chain code
`chainCode : C`, and maps deterministically to an extended public key `ExtPubKey G C` via
`toExtPubKey g xprv := ⟨xprv.sk • g, xprv.chainCode⟩`. Unhardened child derivation applies a
tweak oracle `H : G → C → Idx → TweakOut q C` to the parent public key and chain code, letting
private and public child derivation commute along arbitrary index paths.

## Main definitions

* `Cslib.Crypto.Protocols.HDWallet.ExtPrivKey`, `Cslib.Crypto.Protocols.HDWallet.ExtPubKey`,
  `Cslib.Crypto.Protocols.HDWallet.TweakOut`: extended key pairs and tweak outputs.
* `Cslib.Crypto.Protocols.HDWallet.toExtPubKey`: public key extraction `sk • g`.
* `Cslib.Crypto.Protocols.HDWallet.ckdPriv`, `Cslib.Crypto.Protocols.HDWallet.ckdPub`:
  single-step unhardened private and public child key derivation.
* `Cslib.Crypto.Protocols.HDWallet.derivePrivPath`,
  `Cslib.Crypto.Protocols.HDWallet.derivePubPath`: multi-step derivation along `List Idx`.
* `Cslib.Crypto.Protocols.HDWallet.ckdPrivHardened`: hardened derivation keyed by `(sk, chainCode)`.
* `Cslib.Crypto.Protocols.HDWallet.recoverParentSk`,
  `Cslib.Crypto.Protocols.HDWallet.recoverSiblingSk`,
  `Cslib.Crypto.Protocols.HDWallet.recoverRootSk`: parent, sibling, and root secret key recovery
  from an extended public key and any leaked unhardened descendant scalar.

## Main results

* `Cslib.Crypto.Protocols.HDWallet.toExtPubKey_ckdPriv` and
  `Cslib.Crypto.Protocols.HDWallet.toExtPubKey_derivePrivPath`: public and private unhardened
  derivation commute in one step and along arbitrary paths.
* `Cslib.Crypto.Protocols.HDWallet.derivePrivPath_append` and
  `Cslib.Crypto.Protocols.HDWallet.derivePubPath_append`: path derivation is homomorphic under
  list concatenation.
* `Cslib.Crypto.Protocols.HDWallet.no_pub_evaluator_ckdPrivHardened` and
  `Cslib.Crypto.Protocols.HDWallet.no_pubKey_evaluator_ckdPrivHardened`: hardened private and
  public child keys cannot be evaluated purely from `ExtPubKey` whenever colliding public keys
  yield distinct hardened outputs.
* `Cslib.Crypto.Protocols.HDWallet.map_ckdPub_pk_uniform`: over prime-order `G` with `g ≠ 0` and
  uniform tweak scalar `delta : ZMod q`, the derived child public key is uniformly distributed over
  `G` and independent of the parent key.
* `Cslib.Crypto.Protocols.HDWallet.recoverParentSk_ckdPriv`,
  `Cslib.Crypto.Protocols.HDWallet.recoverSiblingSk_ckdPriv`, and
  `Cslib.Crypto.Protocols.HDWallet.recoverRootSk_derivePrivPath`: exact key-recovery attacks
  recovering parent, sibling, and root private scalars from a single leaked unhardened descendant
  scalar together with the parent extended public key.

## Scope

This module models algebraic BIP-32 derivation over an abstract `ZMod q`-module `G`, exact
finite-type `PMF` child-key unlinkability under uniform tweaks, and deterministic key-recovery
attacks against unhardened derivation. HMAC-SHA512 PRF security, ECDSA or Schnorr signature
unforgeability under related keys, `delta ≥ q` out-of-range rejection on concrete curves, and
byte serialization are out of scope.
-/

public section

namespace Cslib.Crypto.Protocols.HDWallet

open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_addHom
  uniformOfFintype_map_add_left)

variable {q : ℕ} {G C Idx : Type*}

/-! ### Extended Keys and Unhardened Derivation -/

/-- Extended private key pairing a scalar in `ZMod q` with a chain code. -/
structure ExtPrivKey (q : ℕ) (C : Type*) where
  /-- Secret scalar modulo `q`. -/
  sk : ZMod q
  /-- Chain code used to domain-separate child tweaks. -/
  chainCode : C

instance [DecidableEq C] : DecidableEq (ExtPrivKey q C) :=
  fun a b =>
    match a, b with
    | ⟨sk₁, cc₁⟩, ⟨sk₂, cc₂⟩ =>
      if hsk : sk₁ = sk₂ then
        if hcc : cc₁ = cc₂ then isTrue (by subst hsk; subst hcc; rfl)
        else isFalse (fun h => hcc (congrArg ExtPrivKey.chainCode h))
      else isFalse (fun h => hsk (congrArg ExtPrivKey.sk h))

/-- Extended public key pairing a group element in `G` with a chain code. -/
structure ExtPubKey (G C : Type*) where
  /-- Public group element `sk • g`. -/
  pk : G
  /-- Chain code forwarded from the corresponding extended private key. -/
  chainCode : C

instance [DecidableEq G] [DecidableEq C] : DecidableEq (ExtPubKey G C) :=
  fun a b =>
    match a, b with
    | ⟨pk₁, cc₁⟩, ⟨pk₂, cc₂⟩ =>
      if hpk : pk₁ = pk₂ then
        if hcc : cc₁ = cc₂ then isTrue (by subst hpk; subst hcc; rfl)
        else isFalse (fun h => hcc (congrArg ExtPubKey.chainCode h))
      else isFalse (fun h => hpk (congrArg ExtPubKey.pk h))

/-- Output of a child tweak oracle: scalar offset `delta` and child chain code. -/
structure TweakOut (q : ℕ) (C : Type*) where
  /-- Additive scalar tweak modulo `q`. -/
  delta : ZMod q
  /-- Derived child chain code. -/
  chainCode : C

/-- Project an extended private key to its extended public key with respect to generator `g`. -/
@[expose] def toExtPubKey [SMul (ZMod q) G] (g : G) (xprv : ExtPrivKey q C) : ExtPubKey G C :=
  ⟨xprv.sk • g, xprv.chainCode⟩

section Algebraic

variable [AddCommGroup G] [Module (ZMod q) G]

/-- Single-step unhardened private child key derivation from `(xprv.sk • g, xprv.chainCode, idx)`.
-/
@[expose] def ckdPriv (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) : ExtPrivKey q C :=
  match H (xprv.sk • g) xprv.chainCode idx with
  | ⟨delta, nextCC⟩ => ⟨xprv.sk + delta, nextCC⟩

/-- Single-step unhardened public child key derivation from `(xpub.pk, xpub.chainCode, idx)`. -/
@[expose] def ckdPub (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) : ExtPubKey G C :=
  match H xpub.pk xpub.chainCode idx with
  | ⟨delta, nextCC⟩ => ⟨xpub.pk + delta • g, nextCC⟩

/-- Multi-step unhardened private key derivation along `path`. -/
@[expose] def derivePrivPath (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List Idx) : ExtPrivKey q C :=
  match path with
  | [] => xprv
  | idx :: rest => derivePrivPath g H (ckdPriv g H xprv idx) rest

/-- Multi-step unhardened public key derivation along `path`. -/
@[expose] def derivePubPath (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (path : List Idx) : ExtPubKey G C :=
  match path with
  | [] => xpub
  | idx :: rest => derivePubPath g H (ckdPub g H xpub idx) rest

/-- Unhardened private and public child derivation commute with `toExtPubKey`. -/
theorem toExtPubKey_ckdPriv (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) :
    toExtPubKey g (ckdPriv g H xprv idx) = ckdPub g H (toExtPubKey g xprv) idx := by
  dsimp only [toExtPubKey, ckdPriv, ckdPub]
  cases H (xprv.sk • g) xprv.chainCode idx
  simp [add_smul]

/-- Multi-step unhardened private and public path derivation commute with `toExtPubKey`. -/
theorem toExtPubKey_derivePrivPath (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List Idx) :
    toExtPubKey g (derivePrivPath g H xprv path) = derivePubPath g H (toExtPubKey g xprv) path := by
  induction path generalizing xprv with
  | nil => rfl
  | cons idx rest ih =>
    dsimp only [derivePrivPath, derivePubPath]
    rw [ih (ckdPriv g H xprv idx), toExtPubKey_ckdPriv]

/-- Unhardened private path derivation commutes with list concatenation. -/
theorem derivePrivPath_append (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (p₁ p₂ : List Idx) :
    derivePrivPath g H xprv (p₁ ++ p₂) = derivePrivPath g H (derivePrivPath g H xprv p₁) p₂ := by
  induction p₁ generalizing xprv with
  | nil => rfl
  | cons idx rest ih =>
    exact ih (ckdPriv g H xprv idx)

/-- Unhardened public path derivation commutes with list concatenation. -/
theorem derivePubPath_append (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (p₁ p₂ : List Idx) :
    derivePubPath g H xpub (p₁ ++ p₂) = derivePubPath g H (derivePubPath g H xpub p₁) p₂ := by
  induction p₁ generalizing xpub with
  | nil => rfl
  | cons idx rest ih =>
    exact ih (ckdPub g H xpub idx)

/-! ### Hardened Derivation and Non-Evaluability from Extended Public Keys -/

/-- Single-step hardened private child derivation keyed by `(xprv.sk, xprv.chainCode, idx)`. -/
@[expose] def ckdPrivHardened (H : ZMod q → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) : ExtPrivKey q C :=
  match H xprv.sk xprv.chainCode idx with
  | ⟨delta, nextCC⟩ => ⟨xprv.sk + delta, nextCC⟩

/-- Whenever two extended private keys share the same extended public key yet yield distinct
hardened child private keys, no function of the extended public key alone computes
`ckdPrivHardened`. -/
theorem no_pub_evaluator_ckdPrivHardened (g : G) (H : ZMod q → C → Idx → TweakOut q C)
    (xprv₁ xprv₂ : ExtPrivKey q C) (idx : Idx)
    (hpub : toExtPubKey g xprv₁ = toExtPubKey g xprv₂)
    (hne : ckdPrivHardened H xprv₁ idx ≠ ckdPrivHardened H xprv₂ idx) :
    ¬ ∃ F : ExtPubKey G C → Idx → ExtPrivKey q C,
        ∀ xprv, F (toExtPubKey g xprv) idx = ckdPrivHardened H xprv idx := by
  rintro ⟨F, hF⟩
  apply hne
  rw [← hF xprv₁, ← hF xprv₂, hpub]

/-- Whenever two extended private keys share the same extended public key yet yield distinct
hardened child public keys, no function of the extended public key alone computes the hardened
child public key. -/
theorem no_pubKey_evaluator_ckdPrivHardened (g : G) (H : ZMod q → C → Idx → TweakOut q C)
    (xprv₁ xprv₂ : ExtPrivKey q C) (idx : Idx)
    (hpub : toExtPubKey g xprv₁ = toExtPubKey g xprv₂)
    (hne : toExtPubKey g (ckdPrivHardened H xprv₁ idx) ≠
      toExtPubKey g (ckdPrivHardened H xprv₂ idx)) :
    ¬ ∃ F : ExtPubKey G C → Idx → ExtPubKey G C,
        ∀ xprv, F (toExtPubKey g xprv) idx = toExtPubKey g (ckdPrivHardened H xprv idx) := by
  rintro ⟨F, hF⟩
  apply hne
  rw [← hF xprv₁, ← hF xprv₂, hpub]

/-! ### Exact PMF Child-Key Unlinkability -/

/-- Over a prime-order cyclic group `G` of cardinality `q` with `g ≠ 0`, sampling the tweak
scalar `delta` uniformly over `ZMod q` makes the derived child public key uniformly distributed
over `G`, strictly independent of `xpub.pk`. -/
theorem map_ckdPub_pk_uniform [Fact q.Prime] [Fintype G]
    (hcard : Fintype.card G = q) {g : G} (hg : g ≠ 0)
    (xpub : ExtPubKey G C) (nextCC : C) (idx : Idx) :
    (uniformOfFintype (ZMod q)).map
        (fun delta => (ckdPub g (fun _ _ _ => ⟨delta, nextCC⟩) xpub idx).pk) =
      uniformOfFintype G := by
  have hinj : Function.Injective (fun delta : ZMod q => delta • g) :=
    smul_left_injective (ZMod q) hg
  have hbij : Function.Bijective (fun delta : ZMod q => delta • g) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩
  have hhom :
      (uniformOfFintype (ZMod q)).map (fun delta : ZMod q => delta • g) =
        uniformOfFintype G :=
    uniformOfFintype_map_addHom
      (AddMonoidHom.mk ⟨fun delta : ZMod q => delta • g, zero_smul (ZMod q) g⟩
        (fun a b => add_smul a b g))
      hbij.surjective
  calc
    (uniformOfFintype (ZMod q)).map
        (fun delta => (ckdPub g (fun _ _ _ => ⟨delta, nextCC⟩) xpub idx).pk)
        = (uniformOfFintype (ZMod q)).map (fun delta => xpub.pk + delta • g) := rfl
    _ = ((uniformOfFintype (ZMod q)).map (fun delta => delta • g)).map (xpub.pk + ·) := by
          rw [PMF.map_comp]
          rfl
    _ = (uniformOfFintype G).map (xpub.pk + ·) := by rw [hhom]
    _ = uniformOfFintype G := uniformOfFintype_map_add_left xpub.pk

/-! ### Unhardened Key-Recovery Attacks -/

/-- Recover the parent secret scalar from a parent extended public key and one leaked unhardened
child private scalar `childSk` at index `idx`. -/
@[expose] def recoverParentSk (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) (childSk : ZMod q) : ZMod q :=
  childSk - (H xpub.pk xpub.chainCode idx).delta

/-- Recover any sibling private scalar `sibIdx` from the parent extended public key and one leaked
unhardened child private scalar `childSk` at index `idx`. -/
@[expose] def recoverSiblingSk (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (idx : Idx) (childSk : ZMod q) (sibIdx : Idx) : ZMod q :=
  (ckdPriv g H ⟨recoverParentSk H xpub idx childSk, xpub.chainCode⟩ sibIdx).sk

/-- Recover the root private scalar from the root extended public key, the derivation path, and
the leaked unhardened leaf private scalar. -/
@[expose] def recoverRootSk (g : G) (H : G → C → Idx → TweakOut q C)
    (xpub : ExtPubKey G C) (path : List Idx) (leafSk : ZMod q) : ZMod q :=
  match path with
  | [] => leafSk
  | idx :: rest =>
    recoverParentSk H xpub idx (recoverRootSk g H (ckdPub g H xpub idx) rest leafSk)

/-- Leaking any single unhardened child scalar together with `toExtPubKey g xprv` recovers
`xprv.sk`. -/
theorem recoverParentSk_ckdPriv (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx : Idx) :
    recoverParentSk H (toExtPubKey g xprv) idx (ckdPriv g H xprv idx).sk = xprv.sk := by
  dsimp only [recoverParentSk, toExtPubKey, ckdPriv]
  cases H (xprv.sk • g) xprv.chainCode idx
  simp

/-- Leaking any single unhardened child scalar together with `toExtPubKey g xprv` recovers every
sibling's child private scalar. -/
theorem recoverSiblingSk_ckdPriv (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (idx sibIdx : Idx) :
    recoverSiblingSk g H (toExtPubKey g xprv) idx (ckdPriv g H xprv idx).sk sibIdx =
      (ckdPriv g H xprv sibIdx).sk := by
  dsimp only [recoverSiblingSk]
  rw [recoverParentSk_ckdPriv]
  rfl

/-- Leaking any unhardened descendant scalar along `path` together with the root extended public
key recovers the root private scalar `xprv.sk`. -/
theorem recoverRootSk_derivePrivPath (g : G) (H : G → C → Idx → TweakOut q C)
    (xprv : ExtPrivKey q C) (path : List Idx) :
    recoverRootSk g H (toExtPubKey g xprv) path (derivePrivPath g H xprv path).sk =
      xprv.sk := by
  induction path generalizing xprv with
  | nil => rfl
  | cons idx rest ih =>
    dsimp only [derivePrivPath, recoverRootSk]
    rw [← toExtPubKey_ckdPriv, ih (ckdPriv g H xprv idx), recoverParentSk_ckdPriv]

end Algebraic

end Cslib.Crypto.Protocols.HDWallet
