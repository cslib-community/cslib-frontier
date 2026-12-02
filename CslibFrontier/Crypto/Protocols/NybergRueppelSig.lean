/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod

/-!
# Nyberg–Rueppel Discrete-Log Signatures with Message Recovery: algebraic and exact-PMF core

Fixed-group algebraic and exact `PMF` formalization of Nyberg–Rueppel discrete-logarithm
signatures with message recovery over an additive `ZMod q`-module `G` (Nyberg and Rueppel,
EUROCRYPT 1993; *Designs, Codes and Cryptography*, 1996). Groups are written additively (`a • g`
represents `g ^ a`, `+` is the group operation, and `0` is the identity).

## Main definitions

* `Cslib.Crypto.Protocols.NybergRueppelSig.Signature`: message-recovery signature `(r, s)` with
  decidable equality.
* `Cslib.Crypto.Protocols.NybergRueppelSig.sign`: additive-mask signing
  `r = m + f (k • g)` and `s = k - r * sk`.
* `Cslib.Crypto.Protocols.NybergRueppelSig.recover`: message recovery
  `r - f (s • g + r • pk)`.
* `Cslib.Crypto.Protocols.NybergRueppelSig.extractSK`: secret-key extractor
  `(sig₁.r - sig₂.r)⁻¹ * (sig₂.s - sig₁.s)`.

## Main results

* `Cslib.Crypto.Protocols.NybergRueppelSig.commitPoint_sign` and
  `Cslib.Crypto.Protocols.NybergRueppelSig.recover_sign`: commitment reconstruction and exact
  message recovery for arbitrary modulus `q : ℕ`.
* `Cslib.Crypto.Protocols.NybergRueppelSig.extractSK_of_nonce_reuse`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.extractSK_smul_eq_of_fork`, and
  `Cslib.Crypto.Protocols.NybergRueppelSig.extractSK_eq_of_fork`: secret-key extraction from
  same-nonce distinct messages or two signatures sharing a reconstructed commitment point.
* `Cslib.Crypto.Protocols.NybergRueppelSig.map_sign_r_uniform`,
  `Cslib.Crypto.Protocols.NybergRueppelSig.map_sign_eq_uniform`, and
  `Cslib.Crypto.Protocols.NybergRueppelSig.map_sign_s_of_msg_uniform`: exact `PMF` uniformity
  of `r` (under uniform nonce `k`, `g ≠ 0`, and injective `f`), of `(r, s)` (under uniform `(m, k)`
  for any `q ≠ 0` and any `f`), and of `s` (under uniform `m` when `sk ≠ 0`).

## Scope

This module covers fixed-group signing, exact message recovery, algebraic key extraction, and exact
finite `PMF` distribution laws. Asymptotic EUF-CMA reductions, random-oracle forking lemmas,
message-redundancy predicates, and polynomial-time encodings are out of scope.
-/

public section

namespace Cslib.Crypto.Protocols.NybergRueppelSig

open Cslib.Probability

/-! ### Signatures, Signing, and Message Recovery -/

/-- A Nyberg–Rueppel message-recovery signature `(r, s)` over `ZMod q`. -/
@[ext] structure Signature (q : ℕ) where
  /-- Masked message component `r = m + f (k • g)`. -/
  r : ZMod q
  /-- Response component `s = k - r * sk`. -/
  s : ZMod q

instance {q : ℕ} : DecidableEq (Signature q) := fun a b =>
  if h₁ : a.r = b.r then
    if h₂ : a.s = b.s then isTrue (Signature.ext h₁ h₂)
    else isFalse fun h => h₂ (congrArg Signature.s h)
  else isFalse fun h => h₁ (congrArg Signature.r h)

instance {q : ℕ} [NeZero q] : Fintype (Signature q) :=
  Fintype.ofEquiv (ZMod q × ZMod q)
    { toFun := fun p =>
        match p with
        | (r₀, s₀) => ⟨r₀, s₀⟩
      invFun := fun sig => (sig.r, sig.s)
      left_inv := fun p => by cases p; rfl
      right_inv := fun sig => by cases sig; rfl }

instance {q : ℕ} : Nonempty (Signature q) := ⟨⟨0, 0⟩⟩

section Operations

variable {G : Type*} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Sign message `m` under secret `sk` and nonce `k`, producing `r = m + f (k • g)` and
`s = k - r * sk`. -/
@[expose] def sign (g : G) (f : G → ZMod q) (sk m k : ZMod q) : Signature q where
  r := m + f (k • g)
  s := k - (m + f (k • g)) * sk

/-- Recover the signed message `r - f (s • g + r • pk)` from public key `pk` and signature
`sig`. -/
@[expose] def recover (g : G) (f : G → ZMod q) (pk : G) (sig : Signature q) : ZMod q :=
  sig.r - f (sig.s • g + sig.r • pk)

/-- Reconstructing `s • g + r • (sk • g)` from an honest signature recovers `k • g` for any
modulus `q`. -/
theorem commitPoint_sign (g : G) (f : G → ZMod q) (sk m k : ZMod q) :
    (sign g f sk m k).s • g + (sign g f sk m k).r • (sk • g) = k • g := by
  simp only [sign, sub_smul, smul_smul]
  rw [sub_add_cancel]

/-- Exact message recovery: `recover g f (sk • g) (sign g f sk m k) = m` for arbitrary `q : ℕ`,
`g : G`, and `f : G → ZMod q`. -/
theorem recover_sign (g : G) (f : G → ZMod q) (sk m k : ZMod q) :
    recover g f (sk • g) (sign g f sk m k) = m := by
  rw [recover, commitPoint_sign]
  simp [sign]

end Operations

/-! ### Nonce-Reuse and Two-Fork Key Extraction -/

section Extraction

/-- Extract a candidate secret key from two signatures with distinct `r` components. -/
@[expose] def extractSK {q : ℕ} (sig₁ sig₂ : Signature q) : ZMod q :=
  (sig₁.r - sig₂.r)⁻¹ * (sig₂.s - sig₁.s)

/-- Two signatures created with the same nonce `k` satisfy `(r₁ - r₂) * sk = s₂ - s₁` and
`r₁ - r₂ = m₁ - m₂` for arbitrary modulus `q`. -/
private theorem sub_mul_sk_eq_sub_of_sign {G : Type*} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (f : G → ZMod q) (sk m₁ m₂ k : ZMod q) :
    (sign g f sk m₁ k).r - (sign g f sk m₂ k).r = m₁ - m₂ ∧
      ((sign g f sk m₁ k).r - (sign g f sk m₂ k).r) * sk =
        (sign g f sk m₂ k).s - (sign g f sk m₁ k).s := by
  simp only [sign]
  constructor <;> ring

/-- Nonce reuse (`k` shared across `m₁ ≠ m₂`) leaks the exact secret key `sk` when `q` is prime,
without requiring `g ≠ 0`. -/
theorem extractSK_of_nonce_reuse {G : Type*} {q : ℕ} [Fact q.Prime]
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (f : G → ZMod q) (sk m₁ m₂ k : ZMod q) (hm : m₁ ≠ m₂) :
    extractSK (sign g f sk m₁ k) (sign g f sk m₂ k) = sk := by
  have hsub := sub_mul_sk_eq_sub_of_sign g f sk m₁ m₂ k
  have hr : (sign g f sk m₁ k).r - (sign g f sk m₂ k).r ≠ 0 := by
    rw [hsub.left]
    exact sub_ne_zero.mpr hm
  rw [extractSK, ← hsub.right, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

/-- Two signatures sharing the same reconstructed commitment `s • g + r • pk` with `r₁ ≠ r₂`
yield a discrete logarithm `extractSK sig₁ sig₂` of `pk` with respect to `g`. -/
theorem extractSK_smul_eq_of_fork {G : Type*} {q : ℕ} [Fact q.Prime]
    [AddCommGroup G] [Module (ZMod q) G]
    (g pk : G) {sig₁ sig₂ : Signature q}
    (hcomm : sig₁.s • g + sig₁.r • pk = sig₂.s • g + sig₂.r • pk) (hr : sig₁.r ≠ sig₂.r) :
    extractSK sig₁ sig₂ • g = pk := by
  have hrne : sig₁.r - sig₂.r ≠ 0 := sub_ne_zero.mpr hr
  have hlin : (sig₁.r - sig₂.r) • pk = (sig₂.s - sig₁.s) • g := by
    calc
      (sig₁.r - sig₂.r) • pk
          = sig₁.r • pk - sig₂.r • pk := sub_smul _ _ _
      _ = (sig₂.s • g + sig₂.r • pk - sig₁.s • g) - sig₂.r • pk := by
            rw [← hcomm, add_sub_cancel_left]
      _ = (sig₂.s - sig₁.s) • g := by
            rw [sub_smul]
            abel
  rw [extractSK, mul_smul, ← hlin, ← mul_smul, inv_mul_cancel₀ hrne, one_smul]

/-- When `pk = sk • g` and `g ≠ 0`, two same-commitment signatures with `r₁ ≠ r₂` extract the
exact secret key `sk` via `smul_left_injective`. -/
theorem extractSK_eq_of_fork {G : Type*} {q : ℕ} [Fact q.Prime]
    [AddCommGroup G] [Module (ZMod q) G]
    {g : G} (hg : g ≠ 0) (sk : ZMod q) {sig₁ sig₂ : Signature q}
    (hcomm : sig₁.s • g + sig₁.r • (sk • g) = sig₂.s • g + sig₂.r • (sk • g))
    (hr : sig₁.r ≠ sig₂.r) :
    extractSK sig₁ sig₂ = sk :=
  smul_left_injective (ZMod q) hg (extractSK_smul_eq_of_fork g (sk • g) hcomm hr)

end Extraction

/-! ### Exact PMF Signature Distributions -/

section Uniformity

private def signJointEquiv {G : Type*} {q : ℕ} [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (f : G → ZMod q) (sk : ZMod q) : (ZMod q × ZMod q) ≃ Signature q where
  toFun p :=
    match p with
    | (m, k) => sign g f sk m k
  invFun sig := (sig.r - f ((sig.s + sig.r * sk) • g), sig.s + sig.r * sk)
  left_inv p := by
    cases p with
    | mk m k =>
      simp only [sign, sub_add_cancel]
      exact Prod.ext (by simp) rfl
  right_inv sig := by
    cases sig with
    | mk r₀ s₀ =>
      simp only [sign, sub_add_cancel, add_sub_cancel_right]

/-- For prime `q`, nonzero base `g`, and injective `f : G → ZMod q`, drawing the nonce `k`
uniformly yields a uniform `r` component on `ZMod q`. -/
theorem map_sign_r_uniform {G : Type*} {q : ℕ} [Fact q.Prime]
    [AddCommGroup G] [Module (ZMod q) G]
    {g : G} (hg : g ≠ 0) (f : G → ZMod q) (hf : Function.Injective f) (sk m : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).map (fun k => (sign g f sk m k).r) =
      PMF.uniformOfFintype (ZMod q) := by
  have hinj : Function.Injective fun k : ZMod q => (sign g f sk m k).r := by
    intro k₁ k₂ h
    exact smul_left_injective (ZMod q) hg (hf (add_left_cancel h))
  have hbij : Function.Bijective fun k : ZMod q => (sign g f sk m k).r :=
    Finite.injective_iff_bijective.mp hinj
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)

/-- Under independent uniform `(m, k)` on `ZMod q × ZMod q` (for any `q ≠ 0`, any `g`, and any
`f`), `sign g f sk m k` is exact uniform on `Signature q`. -/
theorem map_sign_eq_uniform {G : Type*} {q : ℕ} [NeZero q]
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (f : G → ZMod q) (sk : ZMod q) :
    (PMF.uniformOfFintype (ZMod q × ZMod q)).map (Function.uncurry (sign g f sk)) =
      PMF.uniformOfFintype (Signature q) := by
  have hfn : Function.uncurry (sign g f sk) = signJointEquiv g f sk := by
    ext p <;> cases p <;> rfl
  rw [hfn]
  exact PMF.uniformOfFintype_map_equiv (signJointEquiv g f sk)

/-- For prime `q` and `sk ≠ 0`, fixing the nonce `k` and sampling the message `m` uniformly
makes the `s` component uniform on `ZMod q`. -/
theorem map_sign_s_of_msg_uniform {G : Type*} {q : ℕ} [Fact q.Prime]
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (f : G → ZMod q) {sk : ZMod q} (hsk : sk ≠ 0) (k : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).map (fun m => (sign g f sk m k).s) =
      PMF.uniformOfFintype (ZMod q) := by
  have hinj : Function.Injective fun m : ZMod q => (sign g f sk m k).s := by
    intro m₁ m₂ h
    exact add_right_cancel (mul_right_cancel₀ hsk (sub_right_inj.mp h))
  have hbij : Function.Bijective fun m : ZMod q => (sign g f sk m k).s :=
    Finite.injective_iff_bijective.mp hinj
  exact PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hbij)

end Uniformity

end Cslib.Crypto.Protocols.NybergRueppelSig
