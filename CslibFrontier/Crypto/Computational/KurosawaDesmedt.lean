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
public import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
import CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash.Games
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.GameHop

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

This file packages the KEM as a `Cslib.Crypto.KEM` instance (`kdKEM`), proves KEM correctness
(`kdKEM_correct`), states concrete fixed-group distributional CPA-to-DDH reduction steps
(`advantage_kdKEM_cpaExperiment_le` and `advantage_kdHybrid_cpaExperiment_le`), and derives the
adaptive multi-query $\text{universal}_2$ key-prediction bound on non-Diffie–Hellman ciphertexts
(`succProbability_kdInvalidQueryGame_le`) from `succProbability_universal2GuessGame_le`.

## Scope

This file formalizes concrete fixed-group `Cslib.Crypto.KEM` correctness, concrete distributional
CPA-to-DDH reduction steps, and an adaptive information-theoretic $\text{universal}_2$
non-Diffie–Hellman query bound in a single group of a `PrimeOrderGroupFamily`, using ideal uniform
exponent sampling (`ProbComp.uniform` directly on `ZMod (F.order d)` and in `sampleSecretKey`).
These concrete reduction steps do not establish asymptotic IND-CPA security: they make no DDH
hardness assumption and prove no uniform strict-PPT efficiency certificates for `kdCPAToDDH` or
`kdCPAToDDHRand` (recorded in `scripts/reduction_witnesses_baseline.json`). Uniform strict-PPT word
encodings across the family, key derivation / randomness extraction, target collision resistance of
`tagFn`, and full asymptotic IND-CCA2 composition with an authenticated data-encapsulation
mechanism are outside the scope of this file and tracked in #2749 and #5293.

Locators cited for `[BonehShoup2023]` (Attack Game 10.6, pp. 409–410; Exercise 11.9, pp. 460–461;
Sections 12.5.1–12.5.2, printed pp. 484–488; Exercise 12.26(b), printed p. 521) are verified
locally; `[KurosawaDesmedt2004]` is cited for scheme attribution only without locally verified
CRYPTO 2004 section, theorem, or page locators.

## Main definitions

* `Cslib.Crypto.KurosawaDesmedt.SecretKey`, `PublicKey`, `Ciphertext`: keys and ciphertexts.
* `Cslib.Crypto.KurosawaDesmedt.publicKey`, `encapsCt`, `encapsKey`, `decaps`: KEM operations.
* `Cslib.Crypto.KurosawaDesmedt.fiberKey`, `sampleSecretKey`: fiber coordinates and ideal
  fixed-group secret-key sampler.
* `Cslib.Crypto.KurosawaDesmedt.kdKEM`: the `Cslib.Crypto.KEM` instance.
* `Cslib.Crypto.KurosawaDesmedt.kdCPAToDDH`, `kdCPAToDDHRand`: concrete fixed-group DDH
  distinguisher reductions (without `IsPPT` certificates; tracked in #5293).
* `Cslib.Crypto.KurosawaDesmedt.KDInvalidQueryAdversary`,
  `Cslib.Crypto.KurosawaDesmedt.KDInvalidQueryAdversary.Admissible`,
  `Cslib.Crypto.KurosawaDesmedt.kdInvalidQueryGame`: adaptive non-Diffie–Hellman key-prediction
  game without evaluation-oracle queries.

## Main results

* `Cslib.Crypto.KurosawaDesmedt.kdKEM_correct`: correctness of `kdKEM`.
* `Cslib.Crypto.KurosawaDesmedt.uniform_decaps_fiberKey_of_ne`: smoothness of decapsulation on
  non-Diffie–Hellman ciphertexts along the `ξ`-fiber.
* `Cslib.Crypto.KurosawaDesmedt.advantage_kdKEM_cpaExperiment_le`: concrete fixed-group
  distributional CPA-to-DDH reduction step (no DDH assumption or `IsPPT` witnesses).
* `Cslib.Crypto.KurosawaDesmedt.advantage_kdHybrid_cpaExperiment_le`: concrete fixed-group
  hybrid CPA-to-DDH reduction step via `KEM.advantage_hybrid_le`.
* `Cslib.Crypto.KurosawaDesmedt.succProbability_kdInvalidQueryGame_le`: adaptive multi-query
  $\text{universal}_2$ key-prediction bound, reduced to
  `Cslib.Crypto.ProjectiveHash.succProbability_universal2GuessGame_le`.

## References

* `[BonehShoup2023]` D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6, Attack Game 10.6 (pp. 409–410), Exercise 11.9 (pp. 460–461),
  Sections 12.5.1–12.5.2 (pp. 484–488), and Exercise 12.26(b) (p. 521).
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

/-! ### Fiber coordinates and smoothness -/

/-- The secret key with fiber coordinates `(δ₁, δ₂, ξ, τ₂)` for `u = α • g` and tag `ρ`, as in
`projHash2FiberChangeEquiv`: `x₂ = ξ - ρ * τ₂`, `x₁ = δ₁ - α * x₂`, `y₂ = τ₂`,
`y₁ = δ₂ - α * τ₂`. -/
@[expose] def fiberKey (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) : SecretKey F d where
  x₁ := δ₁ - α * (ξ - ρ * τ₂)
  x₂ := ξ - ρ * τ₂
  y₁ := δ₂ - α * τ₂
  y₂ := τ₂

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
    let α ← $ᵗ ZMod (F.order d)
    let sk ← sampleSecretKey F d
    return (publicKey sk (α • F.generator d), sk)
  encaps pk := do
    let r ← $ᵗ ZMod (F.order d)
    return (encapsCt pk r, encapsKey tagFn pk r)
  decaps sk ct := some (decaps tagFn sk ct)

/-- **Correctness** of `kdKEM`: decapsulation always recovers the encapsulated key. -/
theorem kdKEM_correct : (kdKEM F d tagFn).Correct := by
  intro keys hkeys ck hck
  simp only [kdKEM, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff] at hkeys hck
  rcases hkeys with ⟨α, -, sk, -, rfl⟩
  rcases hck with ⟨r, -, rfl⟩
  simp only [kdKEM, decaps_encaps]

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
  simp only [sampleSecretKey, ProbComp.eval_uniform, pmf_norm]
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right _ (fun x₂ => α * x₂)]
  refine congrArg _ (funext fun δ₁ => ?_)
  conv_lhs =>
    enter [2, x₂]
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right _ (fun τ₂ => α * τ₂)]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun δ₂ => ?_)
  exact (Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right
    (PMF.uniformOfFintype (ZMod (F.order d))) (fun τ₂ => ρ * τ₂)
    fun a y => f { x₁ := δ₁ - α * a, x₂ := a, y₁ := δ₂ - α * y, y₂ := y }).symm

/-! ### Concrete fixed-group CPA-to-DDH reduction steps -/

variable (F d)

/-- Concrete DDH distinguisher induced by a KEM adversary `A` against `kdKEM`: given a DDH
challenge `(u, u₁, u₂)`, samples a fresh secret key `sk` via `sampleSecretKey`, forms
`pk = publicKey sk u` and `ct = ⟨u₁, u₂⟩`, and passes `decaps tagFn sk ct` to `A`. -/
@[expose] noncomputable def kdCPAToDDH
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool)
    (u u₁ u₂ : F.Carrier d) : ProbComp Bool := do
  let sk ← sampleSecretKey F d
  let pk := publicKey sk u
  let ct : Ciphertext F d := ⟨u₁, u₂⟩
  A { pk := pk, ct := ct, key := decaps tagFn sk ct }

/-- Second concrete DDH distinguisher induced by a KEM adversary `A` against `kdKEM`: given a DDH
challenge `(u, u₁, u₂)`, samples a fresh secret key `sk` via `sampleSecretKey` and an independent
uniform group element `ζ • g` with `ζ ← $ᵗ ZMod (F.order d)`, and passes
`{ pk := publicKey sk u, ct := ⟨u₁, u₂⟩, key }` to `A`. -/
@[expose] noncomputable def kdCPAToDDHRand
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool)
    (u u₁ u₂ : F.Carrier d) : ProbComp Bool := do
  let sk ← sampleSecretKey F d
  let ζ ← $ᵗ ZMod (F.order d)
  A { pk := publicKey sk u, ct := ⟨u₁, u₂⟩, key := ζ • F.generator d }

variable {F d}

private theorem eval_kdKEM_cpa_false_eq
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool) :
    ProbComp.eval
        ((kdKEM F d tagFn).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) A false) =
      ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (kdCPAToDDH F d tagFn A)) := by
  simp only [KEM.cpaExperiment, kdKEM, ddhRealExperiment, kdCPAToDDH,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform, pmf_norm]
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
      ProbComp.eval
        ((kdKEM F d tagFn).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) A true) := by
  simp only [KEM.cpaExperiment, kdKEM, ddhRealExperiment, kdCPAToDDHRand,
    ↓reduceIte, ProbComp.eval_uniform, pmf_norm]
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
  simp only [ddhRandomExperiment, kdCPAToDDH, kdCPAToDDHRand,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  peel_binds α β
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
  simp only [publicKey_fiberKey, PMF.bind_const]
  rw [PMF.bind_comm]
  have hinner : ∀ τ₂ : ZMod (F.order d),
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
        ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
          ⟨β • F.generator d, γ • F.generator d⟩,
          decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ⟨β • F.generator d, γ • F.generator d⟩⟩)) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ =>
          ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
            ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩) :=
    fun τ₂ => uniform_decaps_fiberKey_of_ne tagFn hγ δ₁ δ₂ τ₂ fun k =>
      ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
        ⟨β • F.generator d, γ • F.generator d⟩, k⟩)
  simp only [hinner, PMF.bind_const]

/-- Concrete fixed-group distributional reduction step (not an asymptotic IND-CPA security theorem;
see `CslibFrontier/Crypto/Computational/Encryption/KEMDEM.lean` and
`CslibFrontier/Crypto/Computational/DamgardJurik/Concrete.lean`, and tracking issues #2749 and
#5293): for any `ProbComp` adversary `A` using ideal uniform key sampling
`(fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))`, the
advantage of `A` in `KEM.cpaExperiment` is bounded by the DDH advantages of `kdCPAToDDH` and
`kdCPAToDDHRand` plus `1 / q`. Makes no DDH hardness assumption and gives no `IsPPT` certificates
for `kdCPAToDDH` or `kdCPAToDDHRand` (`scripts/reduction_witnesses_baseline.json`). -/
theorem advantage_kdKEM_cpaExperiment_le
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool) :
    Experiment.advantage
        ((kdKEM F d tagFn).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) A false)
        ((kdKEM F d tagFn).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) A true) ≤
      ddhAdvantage (F.order d) (F.generator d) (kdCPAToDDH F d tagFn A) +
        ddhAdvantage (F.order d) (F.generator d) (kdCPAToDDHRand F d A) +
        (F.order d : ℝ≥0)⁻¹ := by
  rw [Experiment.advantage, eval_kdKEM_cpa_false_eq tagFn A, ← eval_kdKEM_cpa_true_eq tagFn A]
  game_trans
    [ ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDH F d tagFn A))
    , ProbComp.eval (ddhRandomExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F d A)) ]
    using [le_rfl, advantage_kdCPAToDDH_rand_le tagFn A, le_rfl]
  dsimp only [ddhAdvantage]
  rw [Game.advantage_comm (ProbComp.eval (ddhRandomExperiment _ _ (kdCPAToDDHRand F d A)))]
  exact le_of_eq (by ring)

/-- Concrete fixed-group hybrid distributional reduction step (not an asymptotic IND-CPA security
theorem; see #2749 and #5293): composes `KEM.advantage_hybrid_le` with
`advantage_kdKEM_cpaExperiment_le` to bound the chosen-plaintext advantage of
`(kdKEM F d tagFn).hybrid D` for any two-stage adversary `A` by the fixed-group DDH advantages of
the induced distinguishers (without DDH hardness or `IsPPT` certificates), `2 / q`, and the
one-time advantage of `D`. -/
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
        (D.oneTimeExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) valid
          (KEM.hybridCipherAdversary (kdKEM F d tagFn) A) false)
        (D.oneTimeExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) valid
          (KEM.hybridCipherAdversary (kdKEM F d tagFn) A) true) := by
  have hhyb := KEM.advantage_hybrid_le (kdKEM F d tagFn)
    ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) D valid A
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
computes `k* = decaps tagFn sk ct*`, obtains `queries ← A.guess st pk ctStar kStar`, and checks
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

private noncomputable def toUniversal2GuessAdversary {State : Type}
    (A : KDInvalidQueryAdversary F d State) :
    Universal2GuessAdversary F d (F.Carrier d) (PublicKey F d × Ciphertext F d × State) where
  chooseU := do
    let α ← $ᵗ ZMod (F.order d)
    return (α • F.generator d, α • F.generator d)
  chooseChallenge u hh := ProbOracleComp.sample do
    let pk : PublicKey F d := ⟨u, hh.1, hh.2⟩
    let (ctStar, st) ← A.chooseChallenge pk
    return (ctStar.u₁, ctStar.u₂, tagFn ctStar.u₁ ctStar.u₂, (pk, ctStar, st))
  guess st₁ kStar := ProbOracleComp.sample do
    let (pk, ctStar, st) := st₁
    let queries ← A.guess st pk ctStar kStar
    return queries.map fun (ct', k') => (k', ct'.u₁, ct'.u₂, tagFn ct'.u₁ ct'.u₂)

private theorem toUniversal2GuessAdversary_admissible {State : Type}
    (A : KDInvalidQueryAdversary F d State) {Q : ℕ} (hA : A.Admissible tagFn Q) :
    (toUniversal2GuessAdversary tagFn A).Admissible Q := by
  intro u st₀ hsupp
  refine ⟨fun _ => ProbOracleComp.QueriesSatisfy.sample _,
    fun σ₁ τ₁ σ₂ τ₂ v w ρ st₁ hchal z =>
      ⟨ProbOracleComp.QueriesSatisfy.sample _, fun σ₁' τ₁' σ₂' τ₂' guesses hguesses => ?_⟩⟩
  simp only [toUniversal2GuessAdversary, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
    Set.mem_singleton_iff] at hguesses
  rcases hguesses with ⟨queries, hq, rfl⟩
  simpa only [List.length_map] using (hA _ _ _ z queries hq).1

private theorem kdInvalidQueryGame_eq_universal2GuessGame {State : Type}
    (A : KDInvalidQueryAdversary F d State) {Q : ℕ} (hA : A.Admissible tagFn Q) :
    kdInvalidQueryGame F d tagFn A =
      universal2GuessGame F d (toUniversal2GuessAdversary tagFn A) := by
  dsimp only [kdInvalidQueryGame, universal2GuessGame, toUniversal2GuessAdversary, kdKEM,
    sampleSecretKey]
  simp only [ProbOracleComp.run_sample, ProbComp.eval_uniform, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  refine congrArg _ (funext fun σ₁ => congrArg _ (funext fun τ₁ =>
    congrArg _ (funext fun σ₂ => congrArg _ (funext fun τ₂ => ?_))))
  dsimp only [publicKey, projHash2Aux]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨ctStar, st⟩ _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun queries hq => ?_
  classical
  congr 1
  have hadm := (hA st ⟨α • F.generator d, projHashAux F d σ₁ τ₁ (α • F.generator d),
    projHashAux F d σ₂ τ₂ (α • F.generator d)⟩ ctStar _ queries hq).2
  refine Bool.eq_iff_iff.mpr ?_
  rw [universal2Wins, List.any_map]
  simp only [List.any_eq_true, Function.comp_apply, decide_eq_true_eq]
  exact ⟨fun ⟨⟨ct', k'⟩, hmem, heq⟩ =>
      ⟨(ct', k'), hmem, (hadm _ hmem).1, (hadm _ hmem).2, heq.symm⟩,
    fun ⟨⟨ct', k'⟩, hmem, _, _, heq⟩ => ⟨(ct', k'), hmem, heq.symm⟩⟩

/-- **Adaptive multi-query $\text{universal}_2$ bound**: any admissible adversary making at most
`Q` non-Diffie–Hellman queries with tags distinct from the challenge ciphertext succeeds in
`kdInvalidQueryGame` with probability at most `Q / q`. Proved by reducing to
`Cslib.Crypto.ProjectiveHash.succProbability_universal2GuessGame_le`. -/
theorem succProbability_kdInvalidQueryGame_le {State : Type}
    (A : KDInvalidQueryAdversary F d State) {Q : ℕ} (hA : A.Admissible tagFn Q) :
    Game.succProbability (kdInvalidQueryGame F d tagFn A) ≤ (Q : ℝ≥0) / (F.order d : ℝ≥0) := by
  rw [kdInvalidQueryGame_eq_universal2GuessGame tagFn A hA]
  exact succProbability_universal2GuessGame_le F d (toUniversal2GuessAdversary tagFn A)
    (toUniversal2GuessAdversary_admissible tagFn A hA)

end Cslib.Crypto.KurosawaDesmedt
