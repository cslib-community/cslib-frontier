/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Uniform
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# BBS+ multi-message bilinear signatures

Algebraic and exact-`PMF` core of the BBS+ multi-message signature scheme (Boneh–Boyen–Shacham,
CRYPTO 2004; Au–Susilo–Mu, SCN 2006) over additive `ZMod q`-modules `G₁`, `G₂`, `GT` equipped with
a `ZMod q`-bilinear pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT`.

## Overview

Given public parameters `params : Params G₁ G₂ GT q r` with generators `g₀, h₀ : G₁`, message
generators `h : Fin r → G₁`, `g₂ : G₂`, and secret key `x : ZMod q` (`pk = x • g₂`), a BBS+
signature on a message vector `m : Fin r → ZMod q` with nonces `(e, s)` (`x + e ≠ 0`) is
`⟨(x + e)⁻¹ • msgCommit params s m, e, s⟩`, where:

`msgCommit params s m = g₀ + s • h₀ + ∑ i : Fin r, m i • h i`.

This module formalizes:

1. **Signing, verification, and `A`-uniqueness**: `Verify`, `signVal`, partial `sign`, completeness
   (`verify_signVal`, `verify_of_sign_eq_some`), uniqueness of `sig.A` under left non-degeneracy
   (`eq_signVal_of_verify`), and the `x + sig.e = 0` impossibility boundary
   (`not_verify_of_add_eq_zero`).
2. **Blinded / committed issuance and exact `PMF` hiding**: `blindSignVal`, `unblind`, exact
   blinded issuance correctness (`unblind_blindSignVal`), exact uniform hiding of `msgCommit` under
   uniform `s : ZMod q` (`map_msgCommit_eq`), and exact uniform mass `((q - 1) * q)⁻¹` over valid
   `(e, s)` nonces (`signDist`, `card_validNonce`, `signDist_apply_signVal`,
   `verify_of_mem_support_signDist`).
3. **Randomized verification rewrite**: scalar blinding `r₁ • sig.A` satisfies
   `pair_smul_verify_eq` and the split pairing identity `pair_smul_split`.

## Scope

* Boneh–Boyen–Shacham (CRYPTO 2004) and Au–Susilo–Mu (SCN 2006) are cited in plain prose without
  proceedings page or theorem locators.
* This module covers the algebraic and finite-`PMF` core in fixed additive `ZMod q`-modules.
  Computational `q`-SDH unforgeability, interactive zero-knowledge proofs of knowledge / selective
  disclosure protocols, and PPT security reductions are outside the scope of this module.
* `pair_smul_verify_eq` and `pair_smul_split` establish the algebraic verification rewrite for
  blinded signatures without formalizing a zero-knowledge proof protocol.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.Params`, `Cslib.Crypto.BBSPlusSig.Sig`: public parameters and
  signatures (`⟨A, e, s⟩`).
* `Cslib.Crypto.BBSPlusSig.msgCommit`, `Cslib.Crypto.BBSPlusSig.signVal`,
  `Cslib.Crypto.BBSPlusSig.sign`, `Cslib.Crypto.BBSPlusSig.Verify`: Pedersen-style message
  commitment, signing, and pairing verification.
* `Cslib.Crypto.BBSPlusSig.blindSignVal`, `Cslib.Crypto.BBSPlusSig.unblind`: blinded/committed
  signature issuance and unblinding.
* `Cslib.Crypto.BBSPlusSig.ValidNonce`, `Cslib.Crypto.BBSPlusSig.signDist`: valid-nonce subtype
  and uniform signing distribution over valid `(e, s)` pairs.

## Main results

* `Cslib.Crypto.BBSPlusSig.verify_signVal`,
  `Cslib.Crypto.BBSPlusSig.verify_of_sign_eq_some`: verification completeness.
* `Cslib.Crypto.BBSPlusSig.eq_signVal_of_verify`: under left non-degeneracy and `x + sig.e ≠ 0`,
  a valid signature uniquely determines `sig.A = (x + sig.e)⁻¹ • msgCommit params sig.s m`.
* `Cslib.Crypto.BBSPlusSig.not_verify_of_add_eq_zero`: when `x + sig.e = 0` and
  `pair (msgCommit params sig.s m) params.g₂ ≠ 0`, no `A : G₁` satisfies `Verify`.
* `Cslib.Crypto.BBSPlusSig.unblind_blindSignVal`: unblinding a signature on a Pedersen
  commitment yields the exact signature for `s' + s''`.
* `Cslib.Crypto.BBSPlusSig.map_msgCommit_eq`: uniform `s` makes `msgCommit params s m` uniformly
  distributed over `G₁`, independent of `m`.
* `Cslib.Crypto.BBSPlusSig.card_validNonce`, `Cslib.Crypto.BBSPlusSig.signDist_apply_signVal`,
  `Cslib.Crypto.BBSPlusSig.verify_of_mem_support_signDist`: exact `((q - 1) * q)⁻¹` mass and full
  support validity of `signDist`.
* `Cslib.Crypto.BBSPlusSig.pair_smul_verify_eq`, `Cslib.Crypto.BBSPlusSig.pair_smul_split`:
  algebraic verification identities for scalar-blinded signature elements `r₁ • sig.A`.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open scoped ENNReal

/-- Public parameters for BBS+ signatures on `r`-message vectors over `ZMod q`-modules
`G₁`, `G₂`, `GT`. -/
structure Params (G₁ G₂ GT : Type*) (q r : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Base generator `g₀` in `G₁`. -/
  g₀ : G₁
  /-- Blinding generator `h₀` in `G₁`. -/
  h₀ : G₁
  /-- Message-slot generators `h₁, ..., h_r` in `G₁`. -/
  h : Fin r → G₁
  /-- Base generator `g₂` in `G₂`. -/
  g₂ : G₂
  /-- Bilinear pairing `G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

/-- A BBS+ signature `(A, e, s)`. -/
@[ext] structure Sig (G₁ : Type*) (q : ℕ) where
  /-- Group element `A = (x + e)⁻¹ • msgCommit params s m`. -/
  A : G₁
  /-- Nonce `e ≠ -x`. -/
  e : ZMod q
  /-- Blinding scalar `s`. -/
  s : ZMod q

/-- Handwritten decidable equality on `Sig` so `decide` reduces cleanly across `module`
boundaries. -/
instance instDecidableEqSig {G₁ : Type*} {q : ℕ}
    [DecidableEq G₁] [DecidableEq (ZMod q)] : DecidableEq (Sig G₁ q) :=
  fun sig₁ sig₂ =>
    if hA : sig₁.A = sig₂.A then
      if he : sig₁.e = sig₂.e then
        if hs : sig₁.s = sig₂.s then
          isTrue (Sig.ext hA he hs)
        else
          isFalse fun hEq => hs (congrArg Sig.s hEq)
      else
        isFalse fun hEq => he (congrArg Sig.e hEq)
    else
      isFalse fun hEq => hA (congrArg Sig.A hEq)

section Core

variable {G₁ G₂ GT : Type*} {q r : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Pedersen-style commitment to blinding scalar `s` and message vector `m : Fin r → ZMod q`:
`g₀ + s • h₀ + ∑ i : Fin r, m i • h i`. -/
@[expose] def msgCommit (params : Params G₁ G₂ GT q r) (s : ZMod q) (m : Fin r → ZMod q) : G₁ :=
  params.g₀ + s • params.h₀ + ∑ i : Fin r, m i • params.h i

/-- Pairing verification equation for BBS+ signatures:
`pair sig.A (pk + sig.e • g₂) = pair (msgCommit params sig.s m) g₂`. -/
@[expose] def Verify (params : Params G₁ G₂ GT q r) (pk : G₂) (m : Fin r → ZMod q)
    (sig : Sig G₁ q) : Prop :=
  params.pair sig.A (pk + sig.e • params.g₂) = params.pair (msgCommit params sig.s m) params.g₂

/-- Decidable `Verify` instance exposed for `decide` tests. -/
instance instDecidableVerify [DecidableEq GT] (params : Params G₁ G₂ GT q r)
    (pk : G₂) (m : Fin r → ZMod q) (sig : Sig G₁ q) :
    Decidable (Verify params pk m sig) :=
  inferInstanceAs (Decidable
    (params.pair sig.A (pk + sig.e • params.g₂) =
      params.pair (msgCommit params sig.s m) params.g₂))

/-- Construct a BBS+ signature value `(x + e)⁻¹ • msgCommit params s m, e, s`. -/
@[expose] def signVal (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e s : ZMod q) : Sig G₁ q :=
  ⟨(x + e)⁻¹ • msgCommit params s m, e, s⟩

/-- Partial BBS+ signing returning `none` when `x + e = 0`. -/
@[expose] def sign (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e s : ZMod q) : Option (Sig G₁ q) :=
  if x + e = 0 then none else some (signVal params x m e s)

/-- Blind/committed BBS+ signature value on a Pedersen commitment `C : G₁`. -/
@[expose] def blindSignVal (params : Params G₁ G₂ GT q r) (x : ZMod q) (C : G₁)
    (e s' : ZMod q) : Sig G₁ q :=
  ⟨(x + e)⁻¹ • (params.g₀ + s' • params.h₀ + C), e, s'⟩

/-- Unblind a BBS+ signature issued on a Pedersen commitment with secret randomness `s''`. -/
@[expose] def unblind {G₁ : Type*} {q : ℕ} (s'' : ZMod q) (sig : Sig G₁ q) : Sig G₁ q :=
  ⟨sig.A, sig.e, sig.s + s''⟩

/-- **Blinded / committed issuance correctness**: unblinding `blindSignVal` issued on
`C = s'' • h₀ + ∑ i, m i • h i` recovers the exact signature `signVal params x m e (s' + s'')`. -/
theorem unblind_blindSignVal (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e s' s'' : ZMod q) :
    unblind s'' (blindSignVal params x (s'' • params.h₀ + ∑ i : Fin r, m i • params.h i) e s') =
      signVal params x m e (s' + s'') := by
  refine Sig.ext ?_ rfl rfl
  simp only [unblind, blindSignVal, signVal, msgCommit]
  congr 1
  rw [add_smul]
  abel

/-- **Forbidden-`e` boundary**: whenever `x + sig.e = 0` and
`pair (msgCommit params sig.s m) params.g₂ ≠ 0`, no `sig.A : G₁` satisfies `Verify`. -/
theorem not_verify_of_add_eq_zero (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (sig : Sig G₁ q) (hxe : x + sig.e = 0)
    (hne : params.pair (msgCommit params sig.s m) params.g₂ ≠ 0) :
    ¬ Verify params (x • params.g₂) m sig := by
  intro hver
  apply hne
  have hzero : x • params.g₂ + sig.e • params.g₂ = 0 := by
    rw [← add_smul, hxe, zero_smul]
  rw [Verify, hzero, map_zero] at hver
  exact hver.symm

/-- **Randomized verification scaling**: for any valid signature `sig` and blinding scalar `r₁`,
`pair (r₁ • sig.A) (pk + sig.e • g₂) = r₁ • pair (msgCommit params sig.s m) g₂`. -/
theorem pair_smul_verify_eq (params : Params G₁ G₂ GT q r) (pk : G₂) (m : Fin r → ZMod q)
    (sig : Sig G₁ q) (hver : Verify params pk m sig) (r₁ : ZMod q) :
    params.pair (r₁ • sig.A) (pk + sig.e • params.g₂) =
      r₁ • params.pair (msgCommit params sig.s m) params.g₂ := by
  rw [map_smul, LinearMap.smul_apply, hver]

/-- **Split presentation identity**: for any valid signature `sig` and blinding scalar `r₁`,
`pair (r₁ • sig.A) pk = pair (r₁ • msgCommit params sig.s m - (r₁ * sig.e) • sig.A) g₂`.
This is an algebraic rewrite of the verification equation without a ZK proof. -/
theorem pair_smul_split (params : Params G₁ G₂ GT q r) (pk : G₂) (m : Fin r → ZMod q)
    (sig : Sig G₁ q) (hver : Verify params pk m sig) (r₁ : ZMod q) :
    params.pair (r₁ • sig.A) pk =
      params.pair (r₁ • msgCommit params sig.s m - (r₁ * sig.e) • sig.A) params.g₂ := by
  have hscaled := pair_smul_verify_eq params pk m sig hver r₁
  simp only [map_add, map_smul, LinearMap.smul_apply] at hscaled
  rw [smul_comm sig.e r₁] at hscaled
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, mul_smul]
  rw [← hscaled, add_sub_cancel_right]

end Core

section Prime

variable {G₁ G₂ GT : Type*} {q r : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- **Completeness of `signVal`**: whenever `x + e ≠ 0`, `signVal params x m e s` verifies
under `pk = x • params.g₂`. -/
theorem verify_signVal (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e s : ZMod q) (hxe : x + e ≠ 0) :
    Verify params (x • params.g₂) m (signVal params x m e s) := by
  rw [Verify, signVal]
  dsimp only
  simp only [← add_smul, map_smul, LinearMap.smul_apply, ← mul_smul, mul_inv_cancel₀ hxe,
    one_smul]

/-- **Completeness of `sign`**: any `some sig` output of `sign` passes `Verify`. -/
theorem verify_of_sign_eq_some (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e s : ZMod q) (sig : Sig G₁ q) (hsig : sign params x m e s = some sig) :
    Verify params (x • params.g₂) m sig := by
  by_cases hxe : x + e = 0
  · simp [sign, hxe] at hsig
  · simp only [sign, hxe, ↓reduceIte, Option.some.injEq] at hsig
    rw [← hsig]
    exact verify_signVal params x m e s hxe

/-- **`A`-uniqueness**: under left non-degeneracy of `pair (·) params.g₂` and `x + sig.e ≠ 0`,
any valid signature `sig` has `sig = signVal params x m sig.e sig.s`. -/
theorem eq_signVal_of_verify (params : Params G₁ G₂ GT q r)
    (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) (m : Fin r → ZMod q) (sig : Sig G₁ q)
    (hxe : x + sig.e ≠ 0) (hver : Verify params (x • params.g₂) m sig) :
    sig = signVal params x m sig.e sig.s := by
  refine Sig.ext ?_ rfl rfl
  have hcomp : Verify params (x • params.g₂) m (signVal params x m sig.e sig.s) :=
    verify_signVal params x m sig.e sig.s hxe
  rw [Verify] at hver hcomp
  have heq : params.pair sig.A (x • params.g₂ + sig.e • params.g₂) =
      params.pair (signVal params x m sig.e sig.s).A (x • params.g₂ + sig.e • params.g₂) :=
    hver.trans hcomp.symm
  rw [← add_smul, map_smul, map_smul, ← sub_eq_zero, ← smul_sub] at heq
  have hker : params.pair (sig.A - (signVal params x m sig.e sig.s).A) params.g₂ = 0 := by
    rw [map_sub, LinearMap.sub_apply]
    have hsmul := congrArg ((x + sig.e)⁻¹ • ·) heq
    rwa [← mul_smul, inv_mul_cancel₀ hxe, one_smul, smul_zero] at hsmul
  exact sub_eq_zero.mp (hnd _ hker)

private theorem smul_surjective_of_ne_zero [Fintype G₁] (h₀ : G₁) (hh₀ : h₀ ≠ 0)
    (hcard : Fintype.card G₁ = q) :
    Function.Surjective (fun s : ZMod q => s • h₀) := by
  let f : ZMod q →+ G₁ :=
    { toFun := fun s => s • h₀
      map_zero' := zero_smul (ZMod q) h₀
      map_add' := fun a b => add_smul a b h₀ }
  have hinj : Function.Injective f := by
    intro a b hab
    change a • h₀ = b • h₀ at hab
    have hsub : (a - b) • h₀ = 0 := by rw [sub_smul, hab, sub_self]
    by_contra hne
    have hinv := congrArg ((a - b)⁻¹ • ·) hsub
    rw [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at hinv
    exact hh₀ hinv
  have hcards : Fintype.card (ZMod q) = Fintype.card G₁ := by
    rw [ZMod.card, hcard]
  exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcards⟩).surjective

/-- **Pedersen message commitment hiding**: when `h₀ ≠ 0` and `Fintype.card G₁ = q`, sampling
`s ← Cslib.Probability.PMF.uniformOfFintype (ZMod q)` makes `msgCommit params s m` uniformly
distributed over `G₁`, completely independent of the message vector `m`. -/
theorem map_msgCommit_eq [Fintype G₁] (params : Params G₁ G₂ GT q r) (hh₀ : params.h₀ ≠ 0)
    (hcard : Fintype.card G₁ = q) (m : Fin r → ZMod q) :
    (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).map (fun s => msgCommit params s m) =
      Cslib.Probability.PMF.uniformOfFintype G₁ := by
  let f : ZMod q →+ G₁ :=
    { toFun := fun s => s • params.h₀
      map_zero' := zero_smul (ZMod q) params.h₀
      map_add' := fun a b => add_smul a b params.h₀ }
  have hf_surj : Function.Surjective f := smul_surjective_of_ne_zero params.h₀ hh₀ hcard
  have h1 : (Cslib.Probability.PMF.uniformOfFintype (ZMod q)).map f =
      Cslib.Probability.PMF.uniformOfFintype G₁ :=
    Cslib.Probability.PMF.uniformOfFintype_map_addHom f hf_surj
  have hfun : (fun s => msgCommit params s m) =
      (fun u => u + (params.g₀ + ∑ i : Fin r, m i • params.h i)) ∘ f := by
    funext s
    simp only [Function.comp_apply, msgCommit, f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    abel
  rw [hfun, ← PMF.map_comp, h1]
  exact Cslib.Probability.PMF.uniformOfFintype_map_add_right _

/-- Valid BBS+ signing nonces `e : ZMod q` avoiding `-x` (`x + e ≠ 0`). -/
abbrev ValidNonce (q : ℕ) (x : ZMod q) : Type :=
  { e : ZMod q // x + e ≠ 0 }

/-- `ValidNonce q x` is always nonempty when `q` is prime (`1 - x` avoids `-x`). -/
instance instNonemptyValidNonce (x : ZMod q) : Nonempty (ValidNonce q x) :=
  ⟨⟨1 - x, by
    rw [add_sub_cancel]
    exact one_ne_zero⟩⟩

/-- Every prime-order field has `q - 1` valid nonces `e` with `x + e ≠ 0`. -/
theorem card_validNonce (x : ZMod q) :
    Fintype.card (ValidNonce q x) = q - 1 := by
  classical
  have hcard : Fintype.card (ValidNonce q x) + Fintype.card { e : ZMod q // ¬ (x + e ≠ 0) } =
      Fintype.card (ZMod q) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun e : ZMod q => x + e ≠ 0))
  have h1 : Fintype.card { e : ZMod q // ¬ (x + e ≠ 0) } = 1 := by
    have huniq : ({ e : ZMod q // ¬ (x + e ≠ 0) }) ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨-x, not_not.mpr (add_neg_cancel x)⟩
        left_inv := fun ⟨e, he⟩ => Subtype.ext (eq_neg_of_add_eq_zero_right (not_not.mp he)).symm
        right_inv := fun () => rfl }
    rw [Fintype.card_congr huniq, Fintype.card_unit]
  rw [h1, ZMod.card] at hcard
  omega

/-- Uniform distribution of honest BBS+ signatures over `(e, s) : ValidNonce q x × ZMod q`. -/
@[expose] noncomputable def signDist (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) : PMF (Sig G₁ q) :=
  (Cslib.Probability.PMF.uniformOfFintype (ValidNonce q x × ZMod q)).map
    (fun ⟨⟨e, _⟩, s⟩ => signVal params x m e s)

/-- Every valid signature `signVal params x m e s` with `x + e ≠ 0` has exact probability
`((q - 1) * q)⁻¹` under `signDist`. -/
theorem signDist_apply_signVal (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (e s : ZMod q) (hxe : x + e ≠ 0) :
    signDist params x m (signVal params x m e s) = (((q - 1) * q : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let f : ValidNonce q x × ZMod q → Sig G₁ q := fun ⟨⟨e', _⟩, s'⟩ => signVal params x m e' s'
  let p₀ : ValidNonce q x × ZMod q := (⟨e, hxe⟩, s)
  have hinj : ∀ p : ValidNonce q x × ZMod q, f p = signVal params x m e s → p = p₀ := by
    rintro ⟨⟨e', he'⟩, s'⟩ hEq
    have heEq : e' = e := congrArg Sig.e hEq
    have hsEq : s' = s := congrArg Sig.s hEq
    subst heEq hsEq
    rfl
  change (Cslib.Probability.PMF.uniformOfFintype (ValidNonce q x × ZMod q)).map f
      (signVal params x m e s) =
    (((q - 1) * q : ℕ) : ℝ≥0∞)⁻¹
  rw [PMF.map_apply, tsum_eq_single p₀ (fun p hp => by
    simp only [ite_eq_right_iff]
    intro hEq
    exact absurd (hinj p hEq.symm) hp)]
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
    card_validNonce, ZMod.card]
  simp [f, p₀]

/-- Support characterization for `signDist`: `sig` is in the support iff it equals
`signVal params x m e s` for some `e, s` with `x + e ≠ 0`. -/
theorem mem_support_signDist_iff (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (sig : Sig G₁ q) :
    sig ∈ (signDist params x m).support ↔
      ∃ e s, x + e ≠ 0 ∧ sig = signVal params x m e s := by
  simp only [signDist, PMF.support_map, Set.mem_image,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨e, hxe, s, rfl⟩
    exact ⟨e, s, hxe, rfl⟩
  · rintro ⟨e, s, hxe, rfl⟩
    exact ⟨e, hxe, s, rfl⟩

/-- Every signature in the support of `signDist` satisfies `Verify`. -/
theorem verify_of_mem_support_signDist (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (sig : Sig G₁ q)
    (hmem : sig ∈ (signDist params x m).support) :
    Verify params (x • params.g₂) m sig := by
  rcases (mem_support_signDist_iff params x m sig).mp hmem with ⟨e, s, hxe, rfl⟩
  exact verify_signVal params x m e s hxe

end Prime

end Cslib.Crypto.BBSPlusSig
