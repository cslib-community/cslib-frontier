/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Map

/-!
# The Kurosawa–Desmedt key encapsulation mechanism

The hybrid encryption scheme of Kurosawa and Desmedt (CRYPTO 2004) encapsulates a group key with
the $\text{universal}_2$ projective hash family of
`CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash`, over a prime-order group with
generators `g` and `u`. The secret key is `(x₁, x₂, y₁, y₂)` and the public key is
`c = x₁ • g + x₂ • u`, `e = y₁ • g + y₂ • u` (`publicKey`, the projection `projHashAux`). A
ciphertext is the pair `(u₁, u₂) = (r • g, r • u)` (`encapsCt`), two group elements instead of the
three of Cramer–Shoup: there is no validity tag. The encapsulated key is
`K = r • (c + t • e)` with `t = tagFn u₁ u₂` (`encapsKey`), and decapsulation evaluates the
projective hash `(x₁ + t * y₁) • u₁ + (x₂ + t * y₂) • u₂` (`decaps`, which is `projHash2` at the
tag `t`). Invalid ciphertexts are rejected by the authenticated data-encapsulation mechanism that
the key is used with; the statements here explain why that suffices.

* `decaps_encaps`: decapsulation recovers the encapsulated key; more generally, the key of any
  Diffie–Hellman ciphertext `(β • g, β • u)` is determined by the public key.
* Write a secret key through `fiberKey`, the change of variables `projHash2FiberChangeEquiv` that
  separates the public key `(δ₁ • g, δ₂ • g)` (`publicKey_fiberKey`) from the free coordinates
  `ξ` and `τ₂`. On a ciphertext that is not a Diffie–Hellman pair (`(β • g, γ • g)` with
  `u = α • g` and `γ ≠ α * β`):
  * `decaps_fiberKey_apply_of_ne`: for fixed public key, the encapsulated key is uniform as `ξ`
    varies (smoothness);
  * `decaps_fiberKey_query_apply_of_ne`: for fixed public key and fixed key of a challenge
    ciphertext with tag `t*`, the key of a second non-Diffie–Hellman ciphertext with a tag
    `t ≠ t*` is still uniform as `τ₂` varies, so it hits any target with probability `1 / q`
    ($\text{universal}_2$ property, from `uniform_projHash2_fiber_apply`).
* `decaps_smul_of_tag_eq`: a tag collision breaks this: the key of a multiple `λ • (u₁, u₂)` of a
  ciphertext with the same tag is `λ` times its key, for every secret key. This is why the tag
  function must be target collision resistant.

## Scope

The statements are exact algebraic identities and point masses for a single group of a
`PrimeOrderGroupFamily`. The decisional Diffie–Hellman assumption, target collision resistance of
the tag function, the authenticated data-encapsulation mechanism, and the chosen-ciphertext
security reduction are outside the scope of this file.

## Main definitions

* `Cslib.Crypto.KurosawaDesmedt.SecretKey`, `PublicKey`, `Ciphertext`: keys and ciphertexts.
* `Cslib.Crypto.KurosawaDesmedt.publicKey`, `encapsCt`, `encapsKey`, `decaps`: the KEM.
* `Cslib.Crypto.KurosawaDesmedt.fiberKey`: secret keys in fiber coordinates.

## Main results

* `Cslib.Crypto.KurosawaDesmedt.decaps_encaps`.
* `Cslib.Crypto.KurosawaDesmedt.publicKey_fiberKey`, `decaps_fiberKey_apply_of_ne`,
  `decaps_fiberKey_query_apply_of_ne`.
* `Cslib.Crypto.KurosawaDesmedt.decaps_smul_of_tag_eq`.

## References

* K. Kurosawa and Y. Desmedt, *A New Paradigm of Hybrid Encryption Scheme*, CRYPTO 2004.
-/

public section

namespace Cslib.Crypto.KurosawaDesmedt

open Cslib.Crypto.ProjectiveHash Probability
open scoped ENNReal

variable (F : PrimeOrderGroupFamily) (d : F.Desc)

/-- A Kurosawa–Desmedt secret key `(x₁, x₂, y₁, y₂)`. -/
structure SecretKey where
  /-- The coefficient of `g` in `c`. -/
  x₁ : ZMod (F.order d)
  /-- The coefficient of `u` in `c`. -/
  x₂ : ZMod (F.order d)
  /-- The coefficient of `g` in `e`. -/
  y₁ : ZMod (F.order d)
  /-- The coefficient of `u` in `e`. -/
  y₂ : ZMod (F.order d)

/-- A Kurosawa–Desmedt public key: the second generator `u` and `c`, `e`. -/
structure PublicKey where
  /-- The second generator. -/
  u : F.Carrier d
  /-- `c = x₁ • g + x₂ • u`. -/
  c : F.Carrier d
  /-- `e = y₁ • g + y₂ • u`. -/
  e : F.Carrier d

/-- A Kurosawa–Desmedt ciphertext `(u₁, u₂)`. -/
structure Ciphertext where
  /-- `u₁ = r • g` for an honest ciphertext. -/
  u₁ : F.Carrier d
  /-- `u₂ = r • u` for an honest ciphertext. -/
  u₂ : F.Carrier d

variable {F d}

/-- The public key of a secret key, for the second generator `u`: the projections `projHashAux`. -/
@[expose] def publicKey (sk : SecretKey F d) (u : F.Carrier d) : PublicKey F d where
  u := u
  c := projHashAux F d sk.x₁ sk.x₂ u
  e := projHashAux F d sk.y₁ sk.y₂ u

/-- The ciphertext `(r • g, r • u)` of randomness `r`. -/
@[expose] def encapsCt (pk : PublicKey F d) (r : ZMod (F.order d)) : Ciphertext F d where
  u₁ := r • F.generator d
  u₂ := r • pk.u

/-- The encapsulated key `r • (c + t • e)`, with the tag `t` of the ciphertext. -/
@[expose] def encapsKey (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d))
    (pk : PublicKey F d) (r : ZMod (F.order d)) : F.Carrier d :=
  r • (pk.c + tagFn (r • F.generator d) (r • pk.u) • pk.e)

/-- Decapsulation: the $\text{universal}_2$ projective hash
`(x₁ + t * y₁) • u₁ + (x₂ + t * y₂) • u₂` at the tag `t` of the ciphertext. -/
@[expose] def decaps (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d)) (sk : SecretKey F d)
    (ct : Ciphertext F d) : F.Carrier d :=
  projHash2 F d sk.x₁ sk.x₂ sk.y₁ sk.y₂ (tagFn ct.u₁ ct.u₂) ct.u₁ ct.u₂

variable (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d))

/-- **Correctness**: decapsulating the ciphertext of randomness `r` gives the encapsulated key.
In particular the key of a Diffie–Hellman ciphertext is determined by the public key. -/
theorem decaps_encaps (sk : SecretKey F d) (u : F.Carrier d) (r : ZMod (F.order d)) :
    decaps tagFn sk (encapsCt (publicKey sk u) r) = encapsKey tagFn (publicKey sk u) r := by
  simp only [decaps, encapsCt, encapsKey, publicKey, projHash2_smul_generator, projHash2Aux]

/-! ### Fiber coordinates -/

/-- The secret key with fiber coordinates `(δ₁, δ₂, ξ, τ₂)` for `u = α • g` and the tag `ρ`, as in
`projHash2FiberChangeEquiv`: `x₂ = ξ - ρ * τ₂`, `x₁ = δ₁ - α * x₂`, `y₂ = τ₂`,
`y₁ = δ₂ - α * τ₂`. -/
@[expose] def fiberKey (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) : SecretKey F d where
  x₁ := δ₁ - α * (ξ - ρ * τ₂)
  x₂ := ξ - ρ * τ₂
  y₁ := δ₂ - α * τ₂
  y₂ := τ₂

/-- Every secret key has fiber coordinates: `fiberKey` is the inverse image of the change of
variables `projHash2FiberChangeEquiv`. -/
theorem exists_fiberKey_eq (α ρ : ZMod (F.order d)) (sk : SecretKey F d) :
    ∃ δ₁ δ₂ ξ τ₂, fiberKey α ρ δ₁ δ₂ ξ τ₂ = sk :=
  ⟨sk.x₁ + α * sk.x₂, sk.y₁ + α * sk.y₂, sk.x₂ + ρ * sk.y₂, sk.y₂, by
    simp only [fiberKey, add_sub_cancel_right]⟩

/-- In fiber coordinates the public key is `(δ₁ • g, δ₂ • g)`: it does not depend on `ξ` or
`τ₂`. -/
theorem publicKey_fiberKey (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) :
    publicKey (fiberKey α ρ δ₁ δ₂ ξ τ₂) (α • F.generator d) =
      ⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩ := by
  simp only [publicKey, fiberKey, projHashAux_fiber_eq]

/-- **Smoothness on a non-Diffie–Hellman ciphertext**: for `u = α • g` and a ciphertext
`(β • g, γ • g)` with `γ ≠ α * β` and tag `ρ`, with the public key `(δ₁ • g, δ₂ • g)` fixed and
`ξ` uniform, the encapsulated key takes every value with probability `1 / q`. -/
theorem decaps_fiberKey_apply_of_ne {α β γ : ZMod (F.order d)} (hγ : γ ≠ α * β)
    (δ₁ δ₂ τ₂ : ZMod (F.order d)) (z : F.Carrier d) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).map fun ξ =>
      decaps tagFn (fiberKey α (tagFn (β • F.generator d) (γ • F.generator d)) δ₁ δ₂ ξ τ₂)
        ⟨β • F.generator d, γ • F.generator d⟩) z = (F.order d : ℝ≥0∞)⁻¹ := by
  set ρ := tagFn (β • F.generator d) (γ • F.generator d)
  have hfun : (fun ξ => decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂)
      ⟨β • F.generator d, γ • F.generator d⟩) =
      (fun x : ZMod (F.order d) => x • F.generator d) ∘
        projHashFiberEquiv F d hγ (δ₁ + ρ * δ₂) := by
    funext ξ
    simp only [decaps, fiberKey, Function.comp_apply, projHashFiberEquiv_apply]
    exact projHash2_fiber_challenge_eq F d α β γ δ₁ δ₂ ξ τ₂ ρ
  have hbij := (F.smul_generator_bijective d).comp
    (projHashFiberEquiv F d hγ (δ₁ + ρ * δ₂)).bijective
  rw [hfun]
  obtain ⟨x, rfl⟩ := hbij.surjective z
  rw [PMF.map_apply_of_injective _ hbij.injective, PMF.uniformOfFintype_apply, ZMod.card]

/-- **$\text{Universal}_2$ property on non-Diffie–Hellman ciphertexts**: for `u = α • g`, a
challenge ciphertext with tag `ρ` and fiber coordinates `(δ₁, δ₂, ξ)` fixed (which fix the public
key and the challenge key), and a second ciphertext `(β' • g, γ' • g)` with `γ' ≠ α * β'` and a
tag different from `ρ`, the key of the second ciphertext takes every value with probability `1 / q`
as `τ₂` varies uniformly. A decapsulation query on such a ciphertext therefore hits any key the
adversary targets with probability `1 / q`. -/
theorem decaps_fiberKey_query_apply_of_ne {α β' γ' ρ : ZMod (F.order d)} (hγ' : γ' ≠ α * β')
    (hρ : tagFn (β' • F.generator d) (γ' • F.generator d) ≠ ρ) (δ₁ δ₂ ξ : ZMod (F.order d))
    (z : F.Carrier d) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).map fun τ₂ =>
      decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ⟨β' • F.generator d, γ' • F.generator d⟩) z =
      (F.order d : ℝ≥0∞)⁻¹ :=
  uniform_projHash2_fiber_apply F d hγ' hρ δ₁ δ₂ ξ z

/-- **Tag collisions leak**: if a ciphertext `(λ • u₁, λ • u₂)` has the same tag as `(u₁, u₂)`, its
key is `λ` times the key of `(u₁, u₂)`, for every secret key. -/
theorem decaps_smul_of_tag_eq (sk : SecretKey F d) (u₁ u₂ : F.Carrier d) (l : ZMod (F.order d))
    (htag : tagFn (l • u₁) (l • u₂) = tagFn u₁ u₂) :
    decaps tagFn sk ⟨l • u₁, l • u₂⟩ = l • decaps tagFn sk ⟨u₁, u₂⟩ := by
  simp only [decaps, htag, projHash2, smul_add, smul_comm l]

end Cslib.Crypto.KurosawaDesmedt
