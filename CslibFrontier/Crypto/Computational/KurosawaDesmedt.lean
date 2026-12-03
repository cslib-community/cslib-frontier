/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
public import CslibFrontier.Probability.PMF
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform

/-!
# The Kurosawa–Desmedt key encapsulation mechanism

The Kurosawa–Desmedt key encapsulation mechanism (`[KurosawaDesmedt2004]`) instantiates key
encapsulation over a prime-order group with generators `g` and `u` using the $\text{universal}_2$
projective hash family of `CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash`
(`[BonehShoup2023]`, Section 12.5.2, printed pp. 487–488):

* A secret key is `(x₁, x₂, y₁, y₂)` (`SecretKey`) and the public key is
  `(u, c, e) = (u, x₁ • g + x₂ • u, y₁ • g + y₂ • u)` (`publicKey`, via `projHashAux`).
* Encapsulation samples `r ← $ᵗ ZMod q`, outputs ciphertext `(u₁, u₂) = (r • g, r • u)`
  (`encapsCt`), and derives the session key `K = r • (c + t • e)` (`encapsKey`) with tag
  `t = tagFn u₁ u₂`.
* Decapsulation evaluates the $\text{universal}_2$ projective hash
  `(x₁ + t * y₁) • u₁ + (x₂ + t * y₂) • u₂` (`decaps`, via `projHash2`).

This file packages the KEM as a `Cslib.Crypto.KEM` instance (`kdKEM`), establishes correctness and
hybrid PKE correctness with `KEM.hybrid`, proves concrete IND-CPA security reductions from the
decisional Diffie–Hellman assumption (`advantage_kdKEM_cpaExperiment_le` and
`advantage_kdHybrid_cpaExperiment_le`), and proves the adaptive multi-query $\text{universal}_2$
key-prediction bound on non-Diffie–Hellman ciphertexts (`succProbability_kdInvalidQueryGame_le`).

## Scope

This file formalizes the fixed-group concrete `Cslib.Crypto.KEM` and `KEM.hybrid` IND-CPA reduction
to DDH and the adaptive information-theoretic $\text{universal}_2$ non-Diffie–Hellman query bound
in a single group of a `PrimeOrderGroupFamily`, using exact uniform exponent sampling
(`ProbComp.uniform`). Uniform strict-PPT word encodings across the family, key derivation /
randomness extraction, target collision resistance of `tagFn`, and full asymptotic IND-CCA2
composition with an authenticated data-encapsulation mechanism are outside the scope of this file
and tracked in #2749 and #5293.

Locators cited for `[BonehShoup2023]` (Attack Game 10.6, pp. 409–410; Exercise 11.9, pp. 460–461;
Sections 12.5.1–12.5.2, printed pp. 484–488) are verified locally; `[KurosawaDesmedt2004]` is
cited for scheme attribution only without locally verified CRYPTO 2004 section, theorem, or page
locators.

## Main definitions

* `Cslib.Crypto.KurosawaDesmedt.SecretKey`, `PublicKey`, `Ciphertext`: keys and ciphertexts.
* `Cslib.Crypto.KurosawaDesmedt.publicKey`, `encapsCt`, `encapsKey`, `decaps`: KEM operations.
* `Cslib.Crypto.KurosawaDesmedt.fiberKey`, `fiberKeyEquiv`: fiber coordinates and bijection.
* `Cslib.Crypto.KurosawaDesmedt.kdKEM`: the `Cslib.Crypto.KEM` instance.
* `Cslib.Crypto.KurosawaDesmedt.kdCPAToDDH`, `kdCPAToDDHRand`: DDH reductions for IND-CPA.
* `Cslib.Crypto.KurosawaDesmedt.KDInvalidQueryAdversary`, `kdInvalidQueryGame`: adaptive
  non-Diffie–Hellman key-prediction game.

## Main results

* `Cslib.Crypto.KurosawaDesmedt.kdKEM_correct`, `kdHybrid_correct`: correctness of `kdKEM` and its
  `KEM.hybrid` composition.
* `Cslib.Crypto.KurosawaDesmedt.decaps_fiberKey_apply_of_ne`, `uniform_decaps_fiberKey_of_ne`:
  smoothness of decapsulation on non-Diffie–Hellman ciphertexts along the `ξ`-fiber.
* `Cslib.Crypto.KurosawaDesmedt.advantage_kdKEM_cpaExperiment_le`,
  `advantage_kdHybrid_cpaExperiment_le`: concrete IND-CPA security bounds from DDH.
* `Cslib.Crypto.KurosawaDesmedt.succProbability_kdInvalidQueryGame_le`: adaptive multi-query
  $\text{universal}_2$ key-prediction bound on non-Diffie–Hellman ciphertexts.

## References

* `[BonehShoup2023]` D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6, Attack Game 10.6 (pp. 409–410), Exercise 11.9 (pp. 460–461), and
  Sections 12.5.1–12.5.2 (pp. 484–488).
* `[KurosawaDesmedt2004]` K. Kurosawa and Y. Desmedt, *A New Paradigm of Hybrid Encryption Scheme*,
  CRYPTO 2004.
-/

public section

namespace Cslib.Crypto.KurosawaDesmedt

open Cslib.Crypto.ProjectiveHash Probability
open scoped ENNReal NNReal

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

/-- Computable `DecidableEq` for `SecretKey`. -/
instance : DecidableEq (SecretKey F d) :=
  fun ⟨x₁, x₂, y₁, y₂⟩ ⟨x₁', x₂', y₁', y₂'⟩ =>
    decidable_of_iff (x₁ = x₁' ∧ x₂ = x₂' ∧ y₁ = y₁' ∧ y₂ = y₂')
      (by simp only [SecretKey.mk.injEq])

/-- A Kurosawa–Desmedt public key: the second generator `u` together with `c` and `e`. -/
structure PublicKey where
  /-- The second generator. -/
  u : F.Carrier d
  /-- `c = x₁ • g + x₂ • u`. -/
  c : F.Carrier d
  /-- `e = y₁ • g + y₂ • u`. -/
  e : F.Carrier d

/-- Computable `DecidableEq` for `PublicKey`. -/
instance [DecidableEq (F.Carrier d)] : DecidableEq (PublicKey F d) :=
  fun ⟨u, c, e⟩ ⟨u', c', e'⟩ =>
    decidable_of_iff (u = u' ∧ c = c' ∧ e = e') (by simp only [PublicKey.mk.injEq])

/-- A Kurosawa–Desmedt ciphertext `(u₁, u₂)`. -/
structure Ciphertext where
  /-- `u₁ = r • g` for an honest ciphertext. -/
  u₁ : F.Carrier d
  /-- `u₂ = r • u` for an honest ciphertext. -/
  u₂ : F.Carrier d

/-- Computable `DecidableEq` for `Ciphertext`. -/
instance [DecidableEq (F.Carrier d)] : DecidableEq (Ciphertext F d) :=
  fun ⟨u₁, u₂⟩ ⟨u₁', u₂'⟩ =>
    decidable_of_iff (u₁ = u₁' ∧ u₂ = u₂') (by simp only [Ciphertext.mk.injEq])

variable {F d}

/-- The public key corresponding to a secret key and second generator `u`, via `projHashAux`. -/
@[expose] def publicKey (sk : SecretKey F d) (u : F.Carrier d) : PublicKey F d where
  u := u
  c := projHashAux F d sk.x₁ sk.x₂ u
  e := projHashAux F d sk.y₁ sk.y₂ u

/-- The ciphertext `(r • g, r • u)` generated with encapsulation randomness `r`. -/
@[expose] def encapsCt (pk : PublicKey F d) (r : ZMod (F.order d)) : Ciphertext F d where
  u₁ := r • F.generator d
  u₂ := r • pk.u

/-- The encapsulated group key `r • (c + t • e)`, where `t` is the ciphertext tag. -/
@[expose] def encapsKey (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d))
    (pk : PublicKey F d) (r : ZMod (F.order d)) : F.Carrier d :=
  r • (pk.c + tagFn (r • F.generator d) (r • pk.u) • pk.e)

/-- Decapsulation: evaluates the $\text{universal}_2$ projective hash
`(x₁ + t * y₁) • u₁ + (x₂ + t * y₂) • u₂` at the tag `t = tagFn ct.u₁ ct.u₂`. -/
@[expose] def decaps (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d)) (sk : SecretKey F d)
    (ct : Ciphertext F d) : F.Carrier d :=
  projHash2 F d sk.x₁ sk.x₂ sk.y₁ sk.y₂ (tagFn ct.u₁ ct.u₂) ct.u₁ ct.u₂

variable (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d))

/-- Decapsulating an honestly generated ciphertext recovers the encapsulated key. -/
@[simp] theorem decaps_encaps (sk : SecretKey F d) (u : F.Carrier d) (r : ZMod (F.order d)) :
    decaps tagFn sk (encapsCt (publicKey sk u) r) = encapsKey tagFn (publicKey sk u) r := by
  simp only [decaps, encapsCt, encapsKey, publicKey, projHash2_smul_generator, projHash2Aux]

/-- Homogeneity under tag collisions: if `(l • u₁, l • u₂)` has the same tag as `(u₁, u₂)`, its
decapsulated key is `l` times that of `(u₁, u₂)`. -/
theorem decaps_smul_of_tag_eq (sk : SecretKey F d) (u₁ u₂ : F.Carrier d) (l : ZMod (F.order d))
    (htag : tagFn (l • u₁) (l • u₂) = tagFn u₁ u₂) :
    decaps tagFn sk ⟨l • u₁, l • u₂⟩ = l • decaps tagFn sk ⟨u₁, u₂⟩ := by
  simp only [decaps, htag, projHash2, smul_add, smul_comm l]

/-! ### Fiber coordinates and smoothness -/

/-- The secret key with fiber coordinates `(δ₁, δ₂, ξ, τ₂)` for `u = α • g` and tag `ρ`, as in
`projHash2FiberChangeEquiv`: `x₂ = ξ - ρ * τ₂`, `x₁ = δ₁ - α * x₂`, `y₂ = τ₂`,
`y₁ = δ₂ - α * τ₂`. -/
@[expose] def fiberKey (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) : SecretKey F d where
  x₁ := δ₁ - α * (ξ - ρ * τ₂)
  x₂ := ξ - ρ * τ₂
  y₁ := δ₂ - α * τ₂
  y₂ := τ₂

/-- Equivalence between four-tuples of scalars and `SecretKey`. -/
@[expose] def secretKeyTupleEquiv (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (ZMod (F.order d) × ZMod (F.order d)) × (ZMod (F.order d) × ZMod (F.order d)) ≃
      SecretKey F d where
  toFun := fun ((x₁, x₂), (y₁, y₂)) => { x₁ := x₁, x₂ := x₂, y₁ := y₁, y₂ := y₂ }
  invFun sk := ((sk.x₁, sk.x₂), (sk.y₁, sk.y₂))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bijection between fiber coordinates `((δ₁, δ₂), (ξ, τ₂))` and secret keys `SecretKey F d` for
`u = α • g` and tag `ρ`, induced by `projHash2FiberChangeEquiv`. -/
@[expose] def fiberKeyEquiv (F : PrimeOrderGroupFamily) (d : F.Desc)
    (α ρ : ZMod (F.order d)) :
    (ZMod (F.order d) × ZMod (F.order d)) × (ZMod (F.order d) × ZMod (F.order d)) ≃
      SecretKey F d :=
  (projHash2FiberChangeEquiv F d α ρ).trans (secretKeyTupleEquiv F d)

/-- Evaluating `fiberKeyEquiv` on `((δ₁, δ₂), (ξ, τ₂))` yields `fiberKey`. -/
@[simp] theorem fiberKeyEquiv_apply (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) :
    fiberKeyEquiv F d α ρ ((δ₁, δ₂), (ξ, τ₂)) = fiberKey α ρ δ₁ δ₂ ξ τ₂ :=
  rfl

/-- In fiber coordinates, the public key is `(α • g, δ₁ • g, δ₂ • g)`, independent of `ξ` and
`τ₂`. -/
@[simp] theorem publicKey_fiberKey (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) :
    publicKey (fiberKey α ρ δ₁ δ₂ ξ τ₂) (α • F.generator d) =
      ⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩ := by
  simp only [publicKey, fiberKey, projHashAux_fiber_eq]

/-- On a ciphertext `(β • g, γ • g)` with tag `ρ = tagFn (β • g) (γ • g)`, the decapsulated key
under `fiberKey α ρ δ₁ δ₂ ξ τ₂` depends only on `(δ₁, δ₂, ξ)` and is independent of `τ₂`. -/
theorem decaps_fiberKey_challenge_eq (α β γ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) :
    decaps tagFn (fiberKey α (tagFn (β • F.generator d) (γ • F.generator d)) δ₁ δ₂ ξ τ₂)
      ⟨β • F.generator d, γ • F.generator d⟩ =
      (β * (δ₁ + tagFn (β • F.generator d) (γ • F.generator d) * δ₂) +
        (γ - α * β) * ξ) • F.generator d :=
  projHash2_fiber_challenge_eq F d α β γ δ₁ δ₂ ξ τ₂
    (tagFn (β • F.generator d) (γ • F.generator d))

/-- **Smoothness on a non-Diffie–Hellman ciphertext**: for `u = α • g` and a ciphertext
`(β • g, γ • g)` with `γ ≠ α * β` and tag `ρ = tagFn (β • g) (γ • g)`, when `ξ` varies uniformly
over `ZMod q`, the decapsulated key takes every group element with probability `1 / q`. -/
theorem decaps_fiberKey_apply_of_ne {α β γ : ZMod (F.order d)} (hγ : γ ≠ α * β)
    (δ₁ δ₂ τ₂ : ZMod (F.order d)) (z : F.Carrier d) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).map fun ξ =>
      decaps tagFn (fiberKey α (tagFn (β • F.generator d) (γ • F.generator d)) δ₁ δ₂ ξ τ₂)
        ⟨β • F.generator d, γ • F.generator d⟩) z = (F.order d : ℝ≥0∞)⁻¹ := by
  set ρ := tagFn (β • F.generator d) (γ • F.generator d)
  let e : ZMod (F.order d) ≃ F.Carrier d :=
    (projHashFiberEquiv F d hγ (δ₁ + ρ * δ₂)).trans
      (Equiv.ofBijective _ (F.smul_generator_bijective d))
  have he : (fun ξ => decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂)
      ⟨β • F.generator d, γ • F.generator d⟩) = e := by
    funext ξ
    simp only [e, Equiv.trans_apply, Equiv.ofBijective_apply, projHashFiberEquiv_apply]
    exact decaps_fiberKey_challenge_eq tagFn α β γ δ₁ δ₂ ξ τ₂
  rw [he, Cslib.Probability.PMF.map_equiv_apply, PMF.uniformOfFintype_apply, ZMod.card]

/-- **Distributional smoothness**: on a non-Diffie–Hellman ciphertext `(β • g, γ • g)`
(`γ ≠ α * β`), decapsulating under `fiberKey` with uniform `ξ` produces the same distribution as
a uniformly sampled group element `ζ • g`. -/
theorem uniform_decaps_fiberKey_of_ne {α β γ : ZMod (F.order d)} (hγ : γ ≠ α * β)
    (δ₁ δ₂ τ₂ : ZMod (F.order d)) {β₀ : Type} (f : F.Carrier d → PMF β₀) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
      f (decaps tagFn (fiberKey α (tagFn (β • F.generator d) (γ • F.generator d)) δ₁ δ₂ ξ τ₂)
        ⟨β • F.generator d, γ • F.generator d⟩)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ => f (ζ • F.generator d) := by
  set ρ := tagFn (β • F.generator d) (γ • F.generator d)
  have heq : (fun ξ => f (decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂)
      ⟨β • F.generator d, γ • F.generator d⟩)) =
      fun ξ => f ((projHashFiberEquiv F d hγ (δ₁ + ρ * δ₂) ξ) • F.generator d) := by
    funext ξ
    rw [decaps_fiberKey_challenge_eq, projHashFiberEquiv_apply]
  rw [heq]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv
    (projHashFiberEquiv F d hγ (δ₁ + ρ * δ₂)) (fun ζ => f (ζ • F.generator d))

/-! ### `Cslib.Crypto.KEM` instantiation and correctness -/

variable (F d)

/-- Sample a uniform group element `ζ • g` in `F.Carrier d`. -/
@[expose] noncomputable def sampleGroupElem : ProbComp (F.Carrier d) := do
  let ζ ← $ᵗ ZMod (F.order d)
  return ζ • F.generator d

/-- Sample a uniform Kurosawa–Desmedt secret key `(x₁, x₂, y₁, y₂)`. -/
@[expose] noncomputable def sampleSecretKey : ProbComp (SecretKey F d) := do
  let x₁ ← $ᵗ ZMod (F.order d)
  let x₂ ← $ᵗ ZMod (F.order d)
  let y₁ ← $ᵗ ZMod (F.order d)
  let y₂ ← $ᵗ ZMod (F.order d)
  return { x₁ := x₁, x₂ := x₂, y₁ := y₁, y₂ := y₂ }

/-- The Kurosawa–Desmedt key encapsulation mechanism packaged as a `Cslib.Crypto.KEM`. -/
@[expose] noncomputable def kdKEM :
    KEM (PublicKey F d) (SecretKey F d) (Ciphertext F d) (F.Carrier d) where
  keyGen := do
    let u ← sampleGroupElem F d
    let sk ← sampleSecretKey F d
    return (publicKey sk u, sk)
  encaps pk := do
    let r ← $ᵗ ZMod (F.order d)
    return (encapsCt pk r, encapsKey tagFn pk r)
  decaps sk ct := some (decaps tagFn sk ct)

/-- **Correctness** of `kdKEM`: decapsulation always recovers the encapsulated key. -/
theorem kdKEM_correct : (kdKEM F d tagFn).Correct := by
  intro keys hkeys ck hck
  simp only [kdKEM, sampleGroupElem, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hkeys hck
  rcases hkeys with ⟨_, ⟨α, -, rfl⟩, sk, -, rfl⟩
  rcases hck with ⟨r, -, rfl⟩
  simp only [kdKEM, decaps_encaps]

/-- **Hybrid correctness**: composing `kdKEM` with any correct data-encapsulation cipher `D`
yields a correct public-key encryption scheme. -/
theorem kdHybrid_correct {M C : Type} (D : Cipher (F.Carrier d) M C) (hD : D.Correct) :
    ((kdKEM F d tagFn).hybrid D).Correct :=
  KEM.hybrid_correct (kdKEM_correct F d tagFn) hD

/-! ### Measure-preserving fiber reparametrization -/

variable {F d}

private theorem eval_sampleSecretKey_bind_fiber (α ρ : ZMod (F.order d))
    {β : Type} (f : SecretKey F d → PMF β) :
    (ProbComp.eval (sampleSecretKey F d)).bind f =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₂ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
        f (fiberKey α ρ δ₁ δ₂ ξ τ₂) := by
  simp only [sampleSecretKey, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  have h1 : ∀ x₂ : ZMod (F.order d),
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y₂ =>
          f { x₁ := x₁, x₂ := x₂, y₁ := y₁, y₂ := y₂ }) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₂ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
          f { x₁ := δ₁ - α * x₂, x₂ := x₂, y₁ := δ₂ - α * τ₂, y₂ := τ₂ } := by
    intro x₂
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.subRight (α * x₂))]
    simp only [Equiv.subRight_apply]
    congr 1
    funext δ₁
    rw [PMF.bind_comm]
    have hy : ∀ τ₂ : ZMod (F.order d),
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun y₁ =>
          f { x₁ := δ₁ - α * x₂, x₂ := x₂, y₁ := y₁, y₂ := τ₂ }) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₂ =>
          f { x₁ := δ₁ - α * x₂, x₂ := x₂, y₁ := δ₂ - α * τ₂, y₂ := τ₂ } := by
      intro τ₂
      rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.subRight (α * τ₂))]
      simp only [Equiv.subRight_apply]
    simp_rw [hy]
    exact PMF.bind_comm _ _ _
  trans (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₂ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
        f { x₁ := δ₁ - α * x₂, x₂ := x₂, y₁ := δ₂ - α * τ₂, y₂ := τ₂ }
  · simp_rw [h1]
    rw [PMF.bind_comm]
    congr 1
    funext δ₁
    rw [PMF.bind_comm]
    congr 1
    funext δ₂
    exact PMF.bind_comm _ _ _
  congr 1
  funext δ₁
  congr 1
  funext δ₂
  have h2 : ∀ τ₂ : ZMod (F.order d),
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
        f { x₁ := δ₁ - α * x₂, x₂ := x₂, y₁ := δ₂ - α * τ₂, y₂ := τ₂ }) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
        f (fiberKey α ρ δ₁ δ₂ ξ τ₂) := by
    intro τ₂
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.subRight (ρ * τ₂))]
    simp only [Equiv.subRight_apply, fiberKey]
  simp_rw [h2]
  exact PMF.bind_comm _ _ _

/-! ### IND-CPA security reductions to DDH -/

variable (F d)

/-- DDH distinguisher induced by an IND-CPA adversary `A` against `kdKEM`: given a DDH challenge
`(u, u₁, u₂)`, samples a fresh secret key `sk`, forms `pk = publicKey sk u` and `ct = ⟨u₁, u₂⟩`,
and passes `decaps tagFn sk ct` as the session key to `A`. -/
@[expose] noncomputable def kdCPAToDDH
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool)
    (u u₁ u₂ : F.Carrier d) : ProbComp Bool := do
  let sk ← sampleSecretKey F d
  let pk := publicKey sk u
  let ct : Ciphertext F d := ⟨u₁, u₂⟩
  A { pk := pk, ct := ct, key := decaps tagFn sk ct }

/-- Second DDH distinguisher induced by an IND-CPA adversary `A` against `kdKEM`: given a DDH
challenge `(u, u₁, u₂)`, samples a fresh secret key `sk` and an independent uniform group element
`key ← sampleGroupElem F d`, and passes `{ pk := publicKey sk u, ct := ⟨u₁, u₂⟩, key }` to `A`. -/
@[expose] noncomputable def kdCPAToDDHRand
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool)
    (u u₁ u₂ : F.Carrier d) : ProbComp Bool := do
  let sk ← sampleSecretKey F d
  let key ← sampleGroupElem F d
  A { pk := publicKey sk u, ct := ⟨u₁, u₂⟩, key := key }

variable {F d}

private theorem eval_kdKEM_cpa_false_eq
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool) :
    ProbComp.eval ((kdKEM F d tagFn).cpaExperiment (sampleGroupElem F d) A false) =
      ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (kdCPAToDDH F d tagFn A)) := by
  simp only [KEM.cpaExperiment, kdKEM, ddhRealExperiment, kdCPAToDDH, sampleGroupElem,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  congr 1
  funext α
  rw [PMF.bind_comm]
  congr 1
  funext β
  congr 1
  funext sk
  have hct : encapsCt (publicKey sk (α • F.generator d)) β =
      ⟨β • F.generator d, (α * β) • F.generator d⟩ := by
    simp only [encapsCt, publicKey, smul_smul, mul_comm β α]
  have hkey : encapsKey tagFn (publicKey sk (α • F.generator d)) β =
      decaps tagFn sk ⟨β • F.generator d, (α * β) • F.generator d⟩ := by
    rw [← decaps_encaps tagFn sk (α • F.generator d) β, hct]
  rw [hct, hkey]

private theorem eval_kdKEM_cpa_true_eq
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool) :
    ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F d A)) =
      ProbComp.eval ((kdKEM F d tagFn).cpaExperiment (sampleGroupElem F d) A true) := by
  simp only [KEM.cpaExperiment, kdKEM, ddhRealExperiment, kdCPAToDDHRand, sampleGroupElem,
    ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind,
    PMF.pure_bind]
  congr 1
  funext α
  rw [PMF.bind_comm]
  congr 1
  funext sk
  congr 1
  funext ζ
  have hct : encapsCt (publicKey sk (α • F.generator d)) ζ =
      ⟨ζ • F.generator d, (α * ζ) • F.generator d⟩ := by
    simp only [encapsCt, publicKey, smul_smul, mul_comm ζ α]
  rw [hct]

private theorem advantage_kdCPAToDDH_rand_le
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool) :
    Game.advantage
        (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDH F d tagFn A)))
        (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F d A))) ≤
      (F.order d : ℝ≥0)⁻¹ := by
  simp only [ddhRandomExperiment, kdCPAToDDH, kdCPAToDDHRand, sampleGroupElem,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  refine Game.advantage_bind_le_nnreal _ _ _ fun α =>
    Game.advantage_bind_le_nnreal _ _ _ fun β => ?_
  refine (Game.advantage_uniform_bind_of_eq_of_ne (α * β)
    (fun γ => (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
      ProbComp.eval (A ⟨publicKey sk (α • F.generator d),
        ⟨β • F.generator d, γ • F.generator d⟩,
        decaps tagFn sk ⟨β • F.generator d, γ • F.generator d⟩⟩))
    (fun γ => (ProbComp.eval (sampleSecretKey F d)).bind fun sk =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ =>
        ProbComp.eval (A ⟨publicKey sk (α • F.generator d),
          ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩))
    fun γ hγ => ?_).trans_eq (one_div _)
  set ρ := tagFn (β • F.generator d) (γ • F.generator d)
  rw [eval_sampleSecretKey_bind_fiber α ρ, eval_sampleSecretKey_bind_fiber α 0]
  congr 1
  funext δ₁
  congr 1
  funext δ₂
  have hdec : ∀ ξ τ₂ : ZMod (F.order d),
      decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ⟨β • F.generator d, γ • F.generator d⟩ =
        (projHashFiberEquiv F d hγ (δ₁ + ρ * δ₂) ξ) • F.generator d := fun ξ τ₂ => by
    simpa only [ρ, projHashFiberEquiv_apply] using
      decaps_fiberKey_challenge_eq tagFn α β γ δ₁ δ₂ ξ τ₂
  simp only [publicKey_fiberKey, hdec, PMF.bind_const]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv
    (projHashFiberEquiv F d hγ (δ₁ + ρ * δ₂)) fun ζ =>
      ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
        ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩)

/-- **IND-CPA security of `kdKEM`**: the advantage of any adversary `A` in `KEM.cpaExperiment` with
target key distribution `sampleGroupElem F d` is bounded by the DDH advantages of `kdCPAToDDH` and
`kdCPAToDDHRand` plus `1 / q`. -/
theorem advantage_kdKEM_cpaExperiment_le
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool) :
    Experiment.advantage
        ((kdKEM F d tagFn).cpaExperiment (sampleGroupElem F d) A false)
        ((kdKEM F d tagFn).cpaExperiment (sampleGroupElem F d) A true) ≤
      ddhAdvantage (F.order d) (F.generator d) (kdCPAToDDH F d tagFn A) +
        ddhAdvantage (F.order d) (F.generator d) (kdCPAToDDHRand F d A) +
        (F.order d : ℝ≥0)⁻¹ := by
  have hfour : ∀ g₁ g₂ g₃ g₄ : Game,
      Game.advantage g₁ g₄ ≤
        Game.advantage g₁ g₂ + Game.advantage g₄ g₃ + Game.advantage g₂ g₃ := fun g₁ g₂ g₃ g₄ => by
    calc Game.advantage g₁ g₄
      _ ≤ Game.advantage g₁ g₂ + Game.advantage g₂ g₄ := Game.advantage_triangle g₁ g₂ g₄
      _ ≤ Game.advantage g₁ g₂ + (Game.advantage g₂ g₃ + Game.advantage g₃ g₄) :=
          add_le_add_right (Game.advantage_triangle g₂ g₃ g₄) _
      _ = Game.advantage g₁ g₂ + Game.advantage g₄ g₃ + Game.advantage g₂ g₃ := by
          rw [Game.advantage_comm g₃ g₄]
          ring
  dsimp only [Experiment.advantage, ddhAdvantage]
  rw [eval_kdKEM_cpa_false_eq tagFn A, ← eval_kdKEM_cpa_true_eq tagFn A]
  exact (hfour _
      (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDH F d tagFn A)))
      (ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F d A)))
      _).trans
    (add_le_add_right (advantage_kdCPAToDDH_rand_le tagFn A) _)

/-- **Hybrid IND-CPA security**: composing `kdKEM` with a data-encapsulation cipher `D` gives a
public-key encryption scheme `(kdKEM F d tagFn).hybrid D` whose IND-CPA advantage against any
two-stage adversary `A` is bounded by the DDH advantages of the induced distinguishers, `2 / q`,
and the one-time IND-CPA advantage of `D`. -/
theorem advantage_kdHybrid_cpaExperiment_le {M C σ : Type}
    (D : Cipher (F.Carrier d) M C) (valid : M → M → Bool)
    (A : TwoStage (PublicKey F d) (MessagePair M) (Ciphertext F d × C) Bool σ) :
    Experiment.advantage (((kdKEM F d tagFn).hybrid D).cpaExperiment (fun _ => valid) A false)
        (((kdKEM F d tagFn).hybrid D).cpaExperiment (fun _ => valid) A true) ≤
      ddhAdvantage (F.order d) (F.generator d)
        (kdCPAToDDH F d tagFn (KEM.hybridDistinguisher D valid A false)) +
      ddhAdvantage (F.order d) (F.generator d)
        (kdCPAToDDHRand F d (KEM.hybridDistinguisher D valid A false)) +
      ddhAdvantage (F.order d) (F.generator d)
        (kdCPAToDDH F d tagFn (KEM.hybridDistinguisher D valid A true)) +
      ddhAdvantage (F.order d) (F.generator d)
        (kdCPAToDDHRand F d (KEM.hybridDistinguisher D valid A true)) +
      2 * (F.order d : ℝ≥0)⁻¹ +
      Experiment.advantage
        (D.oneTimeExperiment (sampleGroupElem F d) valid
          (KEM.hybridCipherAdversary (kdKEM F d tagFn) A) false)
        (D.oneTimeExperiment (sampleGroupElem F d) valid
          (KEM.hybridCipherAdversary (kdKEM F d tagFn) A) true) := by
  have hhyb := KEM.advantage_hybrid_le (kdKEM F d tagFn) (sampleGroupElem F d) D valid A
  have h0 := advantage_kdKEM_cpaExperiment_le tagFn (KEM.hybridDistinguisher D valid A false)
  have h1 := advantage_kdKEM_cpaExperiment_le tagFn (KEM.hybridDistinguisher D valid A true)
  exact hhyb.trans (add_le_add (add_le_add h0 h1) le_rfl |>.trans_eq (by ring))

/-! ### Adaptive multi-query $\text{universal}_2$ key-prediction bound -/

variable (F d)

/-- A two-stage adaptive adversary against the Kurosawa–Desmedt KEM in the invalid-ciphertext
key-prediction game: given `pk`, it selects a challenge ciphertext `ct*`, receives `pk`, `ct*`, and
`k* = decaps tagFn sk ct*`, and outputs a list of `(ct', k')` candidate invalid ciphertexts and
predicted decapsulation keys. -/
structure KDInvalidQueryAdversary (State : Type) where
  /-- Chooses the challenge ciphertext `ct*` and internal state given `pk`. -/
  chooseChallenge : PublicKey F d → ProbComp (Ciphertext F d × State)
  /-- Outputs candidate `(ct', k')` pairs given the state, `pk`, `ct*`, and challenge key `k*`. -/
  guess : State → PublicKey F d → Ciphertext F d → F.Carrier d →
    ProbComp (List (Ciphertext F d × F.Carrier d))

variable {F d}

/-- Admissibility for `KDInvalidQueryAdversary`: the adversary outputs at most `Q` pairs, and
every queried ciphertext `ct'` is non-Diffie–Hellman with respect to `pk.u` and has a tag
different from `ct*`. -/
@[expose] def KDInvalidQueryAdversary.Admissible {State : Type}
    (A : KDInvalidQueryAdversary F d State) (Q : ℕ) : Prop :=
  ∀ (st : State) (pk : PublicKey F d) (ctStar : Ciphertext F d) (kStar : F.Carrier d)
    (queries : List (Ciphertext F d × F.Carrier d)),
    queries ∈ (ProbComp.eval (A.guess st pk ctStar kStar)).support →
      queries.length ≤ Q ∧
      ∀ q ∈ queries,
        let (ct', _) := q
        ¬ IsDHTriple F d pk.u ct'.u₁ ct'.u₂ ∧
          tagFn ct'.u₁ ct'.u₂ ≠ tagFn ctStar.u₁ ctStar.u₂

variable (F d)

/-- The Kurosawa–Desmedt adaptive invalid-ciphertext key-prediction game: the challenger
generates `(pk, sk)` via `(kdKEM F d tagFn).keyGen`, lets `A.chooseChallenge pk` pick `ct*`,
computes `k* = decaps tagFn sk ct*`, obtains `queries ← A.guess st pk ct* k*`, and checks
whether any queried `(ct', k')` satisfies `decaps tagFn sk ct' = k'`. -/
@[expose] noncomputable def kdInvalidQueryGame {State : Type}
    (A : KDInvalidQueryAdversary F d State) : Game :=
  ProbComp.eval do
    let (pk, sk) ← (kdKEM F d tagFn).keyGen
    let (ctStar, st) ← A.chooseChallenge pk
    let kStar := decaps tagFn sk ctStar
    let queries ← A.guess st pk ctStar kStar
    return queries.any fun (ct', k') => decide (decaps tagFn sk ct' = k')

variable {F d}

private theorem kdInvalidQuery_shift_fiber {State : Type}
    (A : KDInvalidQueryAdversary F d State)
    (α δ₁ δ₂ : ZMod (F.order d)) (ctStar : Ciphertext F d) (st : State) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
        (ProbComp.eval (A.guess st
          ⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩ ctStar
          (decaps tagFn (fiberKey α 0 δ₁ δ₂ ξ τ₂) ctStar))).bind fun queries =>
          PMF.pure (queries.any fun (ct', k') =>
            decide (decaps tagFn (fiberKey α 0 δ₁ δ₂ ξ τ₂) ct' = k'))) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
          (ProbComp.eval (A.guess st
            ⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩ ctStar
            (decaps tagFn (fiberKey α (tagFn ctStar.u₁ ctStar.u₂) δ₁ δ₂ ξ τ₂) ctStar))).bind
            fun queries =>
            PMF.pure (queries.any fun (ct', k') =>
              decide (decaps tagFn
                (fiberKey α (tagFn ctStar.u₁ ctStar.u₂) δ₁ δ₂ ξ τ₂) ct' = k'))) := by
  set ρ := tagFn ctStar.u₁ ctStar.u₂
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  congr 1
  funext τ₂
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.subRight (ρ * τ₂))]
  simp only [Equiv.subRight_apply]
  congr 1
  funext ξ
  have hfk : fiberKey α 0 δ₁ δ₂ (ξ - ρ * τ₂) τ₂ = fiberKey α ρ δ₁ δ₂ ξ τ₂ := by
    simp only [fiberKey, zero_mul, sub_zero]
  rw [hfk]

private theorem kdInvalidQuery_list_le
    (α ρ δ₁ δ₂ ξ : ZMod (F.order d)) (Q : ℕ)
    (queries : List (Ciphertext F d × F.Carrier d)) (hlen : queries.length ≤ Q)
    (hq : ∀ q ∈ queries,
      let (ct', _) := q
      ¬ IsDHTriple F d (α • F.generator d) ct'.u₁ ct'.u₂ ∧ tagFn ct'.u₁ ct'.u₂ ≠ ρ) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
      PMF.pure (queries.any fun (ct', k') =>
        decide (decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ct' = k'))) true ≤
      (Q : ℝ≥0∞) / (F.order d : ℝ≥0∞) := by
  let expOf (x : F.Carrier d) : ZMod (F.order d) :=
    Classical.choose (F.smul_generator_surjective d x)
  have hexpOf : ∀ x : F.Carrier d, expOf x • F.generator d = x := fun x =>
    Classical.choose_spec (F.smul_generator_surjective d x)
  let queries' :
      List (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × F.Carrier d) :=
    queries.map fun (ct', k') =>
      (expOf ct'.u₁, expOf ct'.u₂, tagFn ct'.u₁ ct'.u₂, k')
  have hq' : ∀ entry ∈ queries',
      let (β', γ', ρ', _) := entry
      γ' ≠ α * β' ∧ ρ' ≠ ρ := by
    intro entry hentry
    rw [List.mem_map] at hentry
    obtain ⟨⟨ct', k'⟩, hqmem, rfl⟩ := hentry
    obtain ⟨hndh, htag⟩ := hq (ct', k') hqmem
    refine ⟨fun heq => hndh ?_, htag⟩
    have hdh := (isDHTriple_generator_smul_iff F d α (expOf ct'.u₁) (expOf ct'.u₂)).mpr heq
    rwa [hexpOf ct'.u₁, hexpOf ct'.u₂] at hdh
  have hany : ∀ τ₂ : ZMod (F.order d),
      (queries.any fun (ct', k') =>
        decide (decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ct' = k')) =
        queries'.any fun (β', γ', ρ', z') =>
          decide (projHash2 F d (δ₁ - α * (ξ - ρ * τ₂)) (ξ - ρ * τ₂)
            (δ₂ - α * τ₂) τ₂ ρ' (β' • F.generator d) (γ' • F.generator d) = z') := by
    intro τ₂
    simp only [queries', List.any_map]
    refine List.any_congr rfl fun ⟨ct', k'⟩ => ?_
    simp only [Function.comp_apply, decaps, fiberKey, hexpOf]
    rfl
  have hmap : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
      PMF.pure (queries.any fun (ct', k') =>
        decide (decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ct' = k'))) true =
      ((PMF.uniformOfFintype (ZMod (F.order d))).map fun τ₂ =>
        queries'.any fun (β', γ', ρ', z') =>
          decide (projHash2 F d (δ₁ - α * (ξ - ρ * τ₂)) (ξ - ρ * τ₂)
            (δ₂ - α * τ₂) τ₂ ρ' (β' • F.generator d) (γ' • F.generator d) = z')) true := by
    simp only [PMF.map, Function.comp_def, hany]
  rw [hmap]
  calc ((PMF.uniformOfFintype (ZMod (F.order d))).map fun τ₂ =>
          queries'.any fun (β', γ', ρ', z') =>
            decide (projHash2 F d (δ₁ - α * (ξ - ρ * τ₂)) (ξ - ρ * τ₂)
              (δ₂ - α * τ₂) τ₂ ρ' (β' • F.generator d) (γ' • F.generator d) = z')) true
    _ ≤ (queries'.length : ℝ≥0∞) / (F.order d : ℝ≥0∞) :=
        uniform_projHash2_fiber_any_le F d α ρ δ₁ δ₂ ξ queries' hq'
    _ ≤ (Q : ℝ≥0∞) / (F.order d : ℝ≥0∞) := by
        gcongr
        simpa only [queries', List.length_map] using hlen

private theorem kdInvalidQuery_fiber_guess_le {State : Type}
    (A : KDInvalidQueryAdversary F d State) {Q : ℕ} (hA : A.Admissible tagFn Q)
    (α δ₁ δ₂ ξ : ZMod (F.order d)) (ctStar : Ciphertext F d) (st : State) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
      (ProbComp.eval (A.guess st
        ⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩ ctStar
        (decaps tagFn (fiberKey α (tagFn ctStar.u₁ ctStar.u₂) δ₁ δ₂ ξ τ₂) ctStar))).bind
        fun queries =>
        PMF.pure (queries.any fun (ct', k') =>
          decide (decaps tagFn
            (fiberKey α (tagFn ctStar.u₁ ctStar.u₂) δ₁ δ₂ ξ τ₂) ct' = k'))) true ≤
      (Q : ℝ≥0∞) / (F.order d : ℝ≥0∞) := by
  let pk : PublicKey F d := ⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩
  set ρ := tagFn ctStar.u₁ ctStar.u₂
  obtain ⟨β, hβ⟩ := F.smul_generator_surjective d ctStar.u₁
  obtain ⟨γ, hγ⟩ := F.smul_generator_surjective d ctStar.u₂
  have hcs : ctStar = ⟨β • F.generator d, γ • F.generator d⟩ := by
    cases ctStar
    simp only [Ciphertext.mk.injEq] at hβ hγ ⊢
    exact ⟨hβ.symm, hγ.symm⟩
  have hkStar : ∀ τ₂ : ZMod (F.order d),
      decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ctStar =
        (β * (δ₁ + tagFn (β • F.generator d) (γ • F.generator d) * δ₂) +
          (γ - α * β) * ξ) • F.generator d := fun τ₂ => by
    have hρeq : ρ = tagFn (β • F.generator d) (γ • F.generator d) := by
      simp only [ρ, hcs]
    rw [hcs, hρeq, decaps_fiberKey_challenge_eq]
  simp only [hkStar]
  rw [PMF.bind_comm]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun queries hqueries => ?_
  obtain ⟨hlen, hq⟩ := hA st pk ctStar _ queries hqueries
  exact kdInvalidQuery_list_le tagFn α ρ δ₁ δ₂ ξ Q queries hlen hq

/-- **Adaptive multi-query $\text{universal}_2$ bound**: any admissible adversary making at most
`Q` non-Diffie–Hellman queries with tags distinct from the challenge ciphertext succeeds in
`kdInvalidQueryGame` with probability at most `Q / q`. -/
theorem succProbability_kdInvalidQueryGame_le {State : Type}
    (A : KDInvalidQueryAdversary F d State) {Q : ℕ} (hA : A.Admissible tagFn Q) :
    Game.succProbability (kdInvalidQueryGame F d tagFn A) ≤ (Q : ℝ≥0) / (F.order d : ℝ≥0) := by
  have hle : kdInvalidQueryGame F d tagFn A true ≤ (Q : ℝ≥0∞) / (F.order d : ℝ≥0∞) := by
    simp only [kdInvalidQueryGame, kdKEM, sampleGroupElem, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun α _ => ?_
    rw [eval_sampleSecretKey_bind_fiber α 0]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun δ₁ _ =>
      Cslib.Probability.PMF.bind_apply_le_on_support _ fun δ₂ _ => ?_
    simp only [publicKey_fiberKey]
    let pk : PublicKey F d := ⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩
    let cont (ξ τ₂ : ZMod (F.order d)) (cs : Ciphertext F d × State) : PMF Bool :=
      let (ctStar, st) := cs
      (ProbComp.eval (A.guess st pk ctStar
        (decaps tagFn (fiberKey α 0 δ₁ δ₂ ξ τ₂) ctStar))).bind fun queries =>
        PMF.pure (queries.any fun (ct', k') =>
          decide (decaps tagFn (fiberKey α 0 δ₁ δ₂ ξ τ₂) ct' = k'))
    have hpull1 (ξ : ZMod (F.order d)) :
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
          (ProbComp.eval (A.chooseChallenge pk)).bind fun cs => cont ξ τ₂ cs) =
        (ProbComp.eval (A.chooseChallenge pk)).bind fun cs =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ => cont ξ τ₂ cs :=
      PMF.bind_comm _ _ _
    change ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
        (ProbComp.eval (A.chooseChallenge pk)).bind fun cs => cont ξ τ₂ cs) true ≤ _
    simp_rw [hpull1]
    rw [PMF.bind_comm]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun (ctStar, st) _ => ?_
    dsimp only [cont]
    rw [kdInvalidQuery_shift_fiber tagFn A α δ₁ δ₂ ctStar st]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun ξ _ => ?_
    exact kdInvalidQuery_fiber_guess_le tagFn A hA α δ₁ δ₂ ξ ctStar st
  simpa only [Game.succProbability, ENNReal.toNNReal_div, ENNReal.toNNReal_natCast] using
    ENNReal.toNNReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top Q)
      (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)) hle

end Cslib.Crypto.KurosawaDesmedt
