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
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap

/-!
# Kurosawa–Desmedt KEM: fixed-group raw group-key variant

This module formalizes a **fixed-group raw group-key variant** of the Kurosawa–Desmedt key
encapsulation mechanism (`[KurosawaDesmedt2004]`, primary-source locator not verified) over a
prime-order group description `d : F.Desc` with generator `g = F.generator d` and the
$\text{universal}_2$ projective hash family of
`CslibFrontier.Crypto.Computational.CramerShoup.ProjectiveHash`
(`[BonehShoup2023]`, Section 12.5.2, printed pp. 487–488):

* A secret key is `(x₁, x₂, y₁, y₂)` (`SecretKey`), and the public key is
  `(u, c, e) = (u, x₁ • g + x₂ • u, y₁ • g + y₂ • u)` (`publicKey`, via `projHashAux`).
  In `kdKEM.keyGen`, the exponent `α` for `u = α • g` ranges uniformly over all of
  `ZMod (F.order d)` (the sampling law required by the fixed-group DDH reduction `kdCPAToDDH` /
  `kdCPAToDDHRand`), so `u` is not guaranteed to be a distinct second generator: the identity case
  `u = 0` (`α = 0`) and equal-base case `u = g` (`α = 1`) each occur with probability
  `1 / q = (F.order d : ℝ≥0)⁻¹`, whereas the reference construction (`[KurosawaDesmedt2004]`,
  primary-source locator not verified) draws two distinct random generators.
* Encapsulation draws `r ← $ᵗ ZMod q`, outputs ciphertext `(u₁, u₂) = (r • g, r • u)`
  (`encapsCt`), and outputs the raw group-element key `v = r • (c + t • e)` (`encapsKey`) with a
  fixed external tag map `t = tagFn u₁ u₂`, omitting both the random hash key index published in
  `pk` for a target-collision-resistant hash family and the key derivation step `K = H(v)`
  (`[KurosawaDesmedt2004]`, primary-source locator not verified).
* Decapsulation evaluates `(x₁ + t * y₁) • u₁ + (x₂ + t * y₂) • u₂` (`decaps`, via `projHash2`) at
  `t = tagFn ct.u₁ ct.u₂`, recovering the raw group element `v` (`decaps_encaps`).

This file packages this variant as a `Cslib.Crypto.KEM` instance (`kdKEM`), proves support-wise
KEM correctness (`kdKEM_correct`), and proves a concrete fixed-group distributional CPA-to-DDH
reduction step (`advantage_kdKEM_cpaExperiment_le`).

## Scope and Tracking (`#5293`, `#2749`)

These concrete fixed-group reduction steps do not establish asymptotic IND-CPA security: they use
ideal uniform exponent sampling (`ProbComp.uniform` directly on `ZMod (F.order d)` and in
`sampleSecretKey`), make no DDH hardness assumption, and prove no uniform strict-PPT efficiency
certificates for `kdCPAToDDH` or `kdCPAToDDHRand` (recorded as `"gap"` entries in
`scripts/reduction_witnesses_baseline.json`).

All Kurosawa–Desmedt-specific follow-ups are tracked as part of #5293:
1. sampling two distinct non-identity generators (`u ≠ 0`, `u ≠ g`) rather than `α ← $ᵗ ZMod q`;
2. sampling and publishing a random key index for a target-collision-resistant hash family `tagFn`;
3. deriving the symmetric session key via key derivation `K = H(v)` / randomness extraction;
4. certifying uniform strict-PPT word-level DDH reductions (`IsPPT` via `sampleExp`) across a
   `PrimeOrderGroupFamily`;
5. proving full IND-CCA2 composition with an authenticated DEM (re-introducing any hybrid
   specialization or non-Diffie–Hellman invalid-ciphertext query interface against
   `CslibFrontier/Crypto/Computational/CramerShoup/ProjectiveHash/Games.lean` alongside the KD
   hybrid game hop that consumes it).

Issue #2749 separately tracks the generic arbitrary-message symmetric/hybrid encryption API boundary
(`WordINDCCA2` in `roadmap/cryptography.md`).

## Main definitions

* `Cslib.Crypto.KurosawaDesmedt.SecretKey`, `PublicKey`, `Ciphertext`: keys and ciphertexts of the
  fixed-group raw group-key variant.
* `Cslib.Crypto.KurosawaDesmedt.publicKey`, `encapsCt`, `encapsKey`, `decaps`, `sampleSecretKey`:
  scheme operations and ideal fixed-group secret-key sampler (`decaps_encaps` gives algebraic
  correctness).
* `Cslib.Crypto.KurosawaDesmedt.kdKEM`: the `Cslib.Crypto.KEM` instance.
* `Cslib.Crypto.KurosawaDesmedt.kdCPAToDDH`, `kdCPAToDDHRand`: concrete fixed-group DDH
  distinguisher reductions (without `IsPPT` certificates; tracked in #5293).

## Main results

* `Cslib.Crypto.KurosawaDesmedt.kdKEM_correct`: correctness of `kdKEM`.
* `Cslib.Crypto.KurosawaDesmedt.advantage_kdKEM_cpaExperiment_le`: concrete fixed-group
  distributional CPA-to-DDH reduction step (no DDH assumption or `IsPPT` witnesses).

## References

* `[KurosawaDesmedt2004]` K. Kurosawa and Y. Desmedt, *A New Paradigm of Hybrid Encryption Scheme*,
  CRYPTO 2004 (primary-source locator not verified).
* `[BonehShoup2023]` D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6, Attack Game 10.6 (pp. 409–410) and Sections 12.5.1–12.5.2 (pp. 484–488).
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

/-- Public key `(u, c, e)` for the fixed-group raw group-key KD variant (`[KurosawaDesmedt2004]`,
primary-source locator not verified): `u = α • g` is drawn with `α ← $ᵗ ZMod (F.order d)` in
`kdKEM.keyGen` (so `u = 0` and `u = g` each occur with mass `1 / q`, unlike drawing two distinct
random generators), and no random TCR hash key index is stored. -/
structure PublicKey where
  /-- The secondary base element `u = α • g` (may equal `0` or `g` under `α ← $ᵗ ZMod q`). -/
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

/-- Public key `(u, projHashAux sk.x₁ sk.x₂ u, projHashAux sk.y₁ sk.y₂ u)` for the fixed-group
raw group-key variant (without a random hash index as in `[KurosawaDesmedt2004]`,
primary-source locator not verified). -/
@[expose] def publicKey (sk : SecretKey F d) (u : F.Carrier d) : PublicKey F d where
  u := u
  c := projHashAux F d sk.x₁ sk.x₂ u
  e := projHashAux F d sk.y₁ sk.y₂ u

/-- Ciphertext `(r • g, r • pk.u)` generated with encapsulation randomness `r`. -/
@[expose] def encapsCt (pk : PublicKey F d) (r : ZMod (F.order d)) : Ciphertext F d where
  u₁ := r • F.generator d
  u₂ := r • pk.u

/-- Raw group-element session key `v = r • (c + t • e)` for the fixed-group raw group-key KD
variant: uses fixed external `tagFn` and omits the key derivation `K = H(v)`
(`[KurosawaDesmedt2004]`, primary-source locator not verified). -/
@[expose] def encapsKey (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d))
    (pk : PublicKey F d) (r : ZMod (F.order d)) : F.Carrier d :=
  r • (pk.c + tagFn (r • F.generator d) (r • pk.u) • pk.e)

/-- Decapsulation for the fixed-group raw group-key KD variant: evaluates the $\text{universal}_2$
projective hash `(x₁ + t * y₁) • u₁ + (x₂ + t * y₂) • u₂` at fixed `t = tagFn ct.u₁ ct.u₂`,
outputting the raw group element `v` without `K = H(v)` key derivation
(`[KurosawaDesmedt2004]`, primary-source locator not verified). -/
@[expose] def decaps (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d)) (sk : SecretKey F d)
    (ct : Ciphertext F d) : F.Carrier d :=
  projHash2 F d sk.x₁ sk.x₂ sk.y₁ sk.y₂ (tagFn ct.u₁ ct.u₂) ct.u₁ ct.u₂

variable (tagFn : F.Carrier d → F.Carrier d → ZMod (F.order d))

/-- Decapsulating an honestly generated ciphertext recovers the raw encapsulated group key `v`. -/
@[simp] theorem decaps_encaps (sk : SecretKey F d) (u : F.Carrier d) (r : ZMod (F.order d)) :
    decaps tagFn sk (encapsCt (publicKey sk u) r) = encapsKey tagFn (publicKey sk u) r := by
  simp only [decaps, encapsCt, encapsKey, publicKey, projHash2_smul_generator, projHash2Aux]

/-! ### Internal fiber coordinates and smoothness -/

private def fiberKey (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) : SecretKey F d :=
  let ((x₁, x₂), (y₁, y₂)) := projHash2FiberChangeEquiv F d α ρ ((δ₁, δ₂), (ξ, τ₂))
  { x₁ := x₁, x₂ := x₂, y₁ := y₁, y₂ := y₂ }

private theorem publicKey_fiberKey (α ρ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) :
    publicKey (fiberKey α ρ δ₁ δ₂ ξ τ₂) (α • F.generator d) =
      ⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩ := by
  simp only [publicKey, fiberKey, projHash2FiberChangeEquiv_apply, projHashAux_fiber_eq]

private theorem decaps_fiberKey_challenge_eq (α β γ δ₁ δ₂ ξ τ₂ : ZMod (F.order d)) :
    decaps tagFn (fiberKey α (tagFn (β • F.generator d) (γ • F.generator d)) δ₁ δ₂ ξ τ₂)
      ⟨β • F.generator d, γ • F.generator d⟩ =
      (β * (δ₁ + tagFn (β • F.generator d) (γ • F.generator d) * δ₂) +
        (γ - α * β) * ξ) • F.generator d := by
  simp only [decaps, fiberKey, projHash2FiberChangeEquiv_apply]
  exact projHash2_fiber_challenge_eq F d α β γ δ₁ δ₂ ξ τ₂
    (tagFn (β • F.generator d) (γ • F.generator d))

private theorem uniform_decaps_fiberKey_of_ne {α β γ : ZMod (F.order d)} (hγ : γ ≠ α * β)
    (δ₁ δ₂ τ₂ : ZMod (F.order d)) {β₀ : Type} (f : F.Carrier d → PMF β₀) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
      f (decaps tagFn (fiberKey α (tagFn (β • F.generator d) (γ • F.generator d)) δ₁ δ₂ ξ τ₂)
        ⟨β • F.generator d, γ • F.generator d⟩)) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ => f (ζ • F.generator d) := by
  simp only [decaps_fiberKey_challenge_eq, ← projHash_fiber_eq]
  exact uniform_projHash_fiber F d hγ
    (δ₁ + tagFn (β • F.generator d) (γ • F.generator d) * δ₂) f

/-! ### `Cslib.Crypto.KEM` instantiation and correctness -/

variable (F d)

/-- Sample a uniform Kurosawa–Desmedt secret key `(x₁, x₂, y₁, y₂)`. -/
@[expose] noncomputable def sampleSecretKey : ProbComp (SecretKey F d) := do
  let x₁ ← $ᵗ ZMod (F.order d)
  let x₂ ← $ᵗ ZMod (F.order d)
  let y₁ ← $ᵗ ZMod (F.order d)
  let y₂ ← $ᵗ ZMod (F.order d)
  return { x₁ := x₁, x₂ := x₂, y₁ := y₁, y₂ := y₂ }

/-- Fixed-group raw group-key variant (`[KurosawaDesmedt2004]`, primary-source locator not
verified) as a `Cslib.Crypto.KEM`: draws `α ← $ᵗ ZMod (F.order d)` for `u = α • g` (including
`u = 0` and `u = g`, each with mass `1 / q`, as required by the DDH reduction), fixes external
`tagFn`, and outputs the raw group element `v` without `K = H(v)` key derivation. -/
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

/-- **Correctness** of `kdKEM`: decapsulation always recovers the raw encapsulated group key `v`. -/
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
  simp only [sampleSecretKey, ProbComp.eval_uniform, pmf_norm,
    fiberKey, projHash2FiberChangeEquiv_apply]
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right _ (fun x₂ => α * x₂)]
  conv_lhs =>
    enter [2, δ₁, 2, x₂]
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right _ (fun τ₂ => α * τ₂)]
  trans (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₁ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun δ₂ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x₂ =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
      f { x₁ := δ₁ - α * x₂, x₂ := x₂, y₁ := δ₂ - α * τ₂, y₂ := τ₂ }
  · pmf_swap
  · pmf_swap with δ₁ δ₂
    exact (Cslib.Probability.PMF.uniformOfFintype_bind_bind_sub_right
      (PMF.uniformOfFintype (ZMod (F.order d))) (fun τ₂ => ρ * τ₂)
      fun a y => f { x₁ := δ₁ - α * a, x₂ := a, y₁ := δ₂ - α * y, y₂ := y }).symm

/-! ### Concrete fixed-group CPA-to-DDH reduction step -/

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

private theorem encapsCt_publicKey_smul (sk : SecretKey F d) (α β : ZMod (F.order d)) :
    encapsCt (publicKey sk (α • F.generator d)) β =
      ⟨β • F.generator d, (α * β) • F.generator d⟩ := by
  simp only [encapsCt, publicKey, smul_smul, mul_comm β α]

private theorem eval_kdKEM_cpa_false_eq
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool) :
    ProbComp.eval
        ((kdKEM F d tagFn).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) A false) =
      ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (kdCPAToDDH F d tagFn A)) := by
  simp only [KEM.cpaExperiment, kdKEM, ddhRealExperiment, kdCPAToDDH,
    Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform, pmf_norm]
  pmf_swap with α β sk
  have hkey : encapsKey tagFn (publicKey sk (α • F.generator d)) β =
      decaps tagFn sk ⟨β • F.generator d, (α * β) • F.generator d⟩ := by
    rw [← decaps_encaps tagFn sk (α • F.generator d) β, encapsCt_publicKey_smul]
  rw [encapsCt_publicKey_smul, hkey]

private theorem eval_kdKEM_cpa_true_eq
    (A : KEM.Challenge (PublicKey F d) (Ciphertext F d) (F.Carrier d) → ProbComp Bool) :
    ProbComp.eval (ddhRealExperiment (F.order d) (F.generator d) (kdCPAToDDHRand F d A)) =
      ProbComp.eval
        ((kdKEM F d tagFn).cpaExperiment
          ((fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))) A true) := by
  simp only [KEM.cpaExperiment, kdKEM, ddhRealExperiment, kdCPAToDDHRand,
    ↓reduceIte, ProbComp.eval_uniform, pmf_norm]
  pmf_swap with α sk r ζ
  rw [encapsCt_publicKey_smul]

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
  have hfiber (δ₁ δ₂ : ZMod (F.order d)) :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
          ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
            ⟨β • F.generator d, γ • F.generator d⟩,
            decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ⟨β • F.generator d, γ • F.generator d⟩⟩)) =
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ =>
          ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
            ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩) := by
    trans (PMF.uniformOfFintype (ZMod (F.order d))).bind fun τ₂ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
        ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
          ⟨β • F.generator d, γ • F.generator d⟩,
          decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ⟨β • F.generator d, γ • F.generator d⟩⟩)
    · pmf_swap
    · have hinner (τ₂ : ZMod (F.order d)) :
          ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun ξ =>
            ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
              ⟨β • F.generator d, γ • F.generator d⟩,
              decaps tagFn (fiberKey α ρ δ₁ δ₂ ξ τ₂) ⟨β • F.generator d, γ • F.generator d⟩⟩)) =
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun ζ =>
              ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
                ⟨β • F.generator d, γ • F.generator d⟩, ζ • F.generator d⟩) :=
        uniform_decaps_fiberKey_of_ne tagFn hγ δ₁ δ₂ τ₂ fun k =>
          ProbComp.eval (A ⟨⟨α • F.generator d, δ₁ • F.generator d, δ₂ • F.generator d⟩,
            ⟨β • F.generator d, γ • F.generator d⟩, k⟩)
      simp only [hinner, PMF.bind_const]
  simp only [publicKey_fiberKey, PMF.bind_const, hfiber]

/-- Concrete fixed-group distributional reduction step for the raw group-key KD variant
(`[KurosawaDesmedt2004]`, primary-source locator not verified; fixed-group step tracked in #5293;
not an asymptotic IND-CPA theorem): for any `ProbComp` adversary `A` using ideal uniform
group-element sampling `(fun ζ : ZMod (F.order d) => ζ • F.generator d) <$> ($ᵗ ZMod (F.order d))`,
the advantage of `A` in `KEM.cpaExperiment` is bounded by the DDH advantages of `kdCPAToDDH` and
`kdCPAToDDHRand` plus `1 / q` (the chance `γ = α * β` in the random world; includes `α ∈ {0, 1}`).
Makes no DDH hardness assumption and gives no `IsPPT` certificates
(`scripts/reduction_witnesses_baseline.json`). -/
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

end Cslib.Crypto.KurosawaDesmedt
