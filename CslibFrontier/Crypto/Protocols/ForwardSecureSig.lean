/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Composition
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.GuillouQuisquater
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Interactive

/-!
# Bellare–Miner Squaring Key Evolution and Per-Period `GuillouQuisquater` Building Blocks

This module formalizes the fixed-group squaring key-evolution layer and the per-period
`k`-round parallel `GuillouQuisquater` Sigma protocol toward Bellare–Miner forward-secure
identification and signatures:

1. **Squaring Key Evolution (`BellareMiner.pubKey`, `BellareMiner.evolveKey`):**
   Iterated squaring satisfies `evolveKey Δ sk = sk ^ (2 ^ Δ)` (`evolveKey_eq`) and composes
   additively (`evolveKey_add`). Any valid period-`t` root `w ^ (2 ^ (T + 1 - t)) = pk` evolves
   forward to valid roots for all `t' ∈ [t, T]` (`forward_root_invariant`), with initial key
   evolution `s₀ ↦ evolveKey t s₀` matching the `t = 0` case at `pk = pubKey T s₀`.
2. **Pre-Compromise Collision Extraction (`BellareMiner.exists_pow_two_pow_ne_one_sq_eq_one`,
   `BellareMiner.exists_nontrivial_sqrt_one_of_evolveKey_eq`):**
   If two distinct keys collide after `Δ` squaring steps, iterating squaring on their quotient
   exhibits an intermediate step `j < Δ` with an order-2 element `y ≠ 1 ∧ y ^ 2 = 1`. Over
   `(ZMod N)ˣ`, `y = -1` satisfies `y ≠ 1 ∧ y ^ 2 = 1` without factoring `N` (e.g., when
   `w₁ = -w₂`), so factoring additionally requires `y ≠ -1` (such as via Blum-modulus parity).
3. **Per-Period Sigma Protocol (`BellareMiner.periodSigma`):**
   Specializes `(SigmaProtocol.guillouQuisquater G (2 ^ (T + 1 - t)) Bool.toNat).parallelRepetition
   k` for the period-`t` root relation `fun x y => x ^ (2 ^ (T + 1 - t)) = y`, inheriting
   completeness (`periodSigma_complete`), constructive two-fork extraction
   (`periodSigma_specialSoundness`, unconditionally without coprimality since distinct booleans
   satisfy `(c.toNat : ℤ) - c'.toNat = ±1`), exact `PMF` special HVZK (`periodSigma_specialHVZK`),
   and plain-model interactive soundness `2 ^ (-k)` against arbitrary randomized provers
   (`periodSigma_sound`).

## Main definitions

* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.pubKey`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.evolveKey`: Bellare–Miner public key and
  iterated-squaring key evolution.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.periodSigma`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.periodExtract`: period-`t` `k`-round
  parallel `GuillouQuisquater` Sigma protocol and two-fork extractor with challenge exponent map
  `Bool.toNat`.

## Main results

* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.evolveKey_eq`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.evolveKey_add`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.forward_root_invariant`: squaring-chain
  exponent formula and forward root invariance across periods `0 ≤ t ≤ t' ≤ T`.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.exists_pow_two_pow_ne_one_sq_eq_one`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.exists_nontrivial_sqrt_one_of_evolveKey_eq`:
  order-2 quotient witness from iterated-squaring collisions.
* `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.periodSigma_complete`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.periodSigma_specialSoundness`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.periodSigma_specialHVZK`,
  `Cslib.Crypto.Protocols.ForwardSecureSig.BellareMiner.periodSigma_sound`: completeness,
  special soundness, exact `PMF` special HVZK, and `2 ^ (-k)` interactive soundness of
  `periodSigma`.

## Scope

* Intermediate fixed-group building block toward forward-secure identification and Fiat–Shamir
  signatures; Bellare and Miner (CRYPTO 1999) and Itkis and Reyzin (CRYPTO 2001) are cited as
  background context with no primary-source locators or `CslibFrontierResults/` registration
  claimed.
* Full forward-secure EUF-CMA signature games (`Cslib.Crypto.Signature.Scheme`), Blum-modulus
  factoring reductions excluding `y = -1`, and PPT/strict-PPT efficiency certificates (#5770,
  #5293) remain out of scope (pending a dedicated forward-secure signature tracking issue).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023].
* [A. Fiat, A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986].
* M. Bellare and S. Miner, *A Forward-Secure Digital Signature Scheme*, CRYPTO 1999.
* G. Itkis and L. Reyzin, *Forward-Secure Signatures with Optimal Signing and Verifying*, CRYPTO
  2001.
-/

public section

namespace Cslib.Crypto.Protocols.ForwardSecureSig

open Cslib.Crypto.Protocols.SigmaProtocol Cslib.Interactive Cslib.Interactive.Spec
open scoped ENNReal

namespace BellareMiner

section Monoid

variable {G : Type*} [Monoid G]

/-- The Bellare–Miner public key `s₀ ^ (2 ^ (T + 1))` for maximum period `T` and initial secret
`s₀`. -/
@[expose] def pubKey (T : ℕ) (s₀ : G) : G := s₀ ^ (2 ^ (T + 1))

/-- Iterated squaring key evolution for `Δ` periods: `sk ↦ sk ^ 2` applied `Δ` times. -/
@[expose] def evolveKey (Δ : ℕ) (sk : G) : G := Nat.iterate (fun s => s ^ 2) Δ sk

/-- Iterating squaring `Δ` times raises the key to the power `2 ^ Δ`. -/
theorem evolveKey_eq (Δ : ℕ) (sk : G) : evolveKey Δ sk = sk ^ (2 ^ Δ) := by
  induction Δ with
  | zero => exact (pow_one sk).symm
  | succ d ih =>
    calc
      evolveKey (d + 1) sk = (evolveKey d sk) ^ 2 := Function.iterate_succ_apply' _ d sk
      _ = (sk ^ (2 ^ d)) ^ 2 := by rw [ih]
      _ = sk ^ (2 ^ (d + 1)) := by rw [← pow_mul, ← Nat.pow_succ]

/-- Iterated squaring key evolution composes additively across period intervals. -/
theorem evolveKey_add (Δ₁ Δ₂ : ℕ) (sk : G) :
    evolveKey (Δ₁ + Δ₂) sk = evolveKey Δ₂ (evolveKey Δ₁ sk) := by
  simpa only [evolveKey, Nat.add_comm Δ₁ Δ₂] using
    Function.iterate_add_apply (fun s : G => s ^ 2) Δ₂ Δ₁ sk

/-- **Forward-evolution root invariant**: evolving any period-`t` root `w`
(`w ^ (2 ^ (T + 1 - t)) = pk`) to any later valid period `t' ∈ [t, T]` yields a
`2 ^ (T + 1 - t')`-th root of `pk`. Taking `t = 0` and `w = s₀` covers initial evolution from
`s₀ ^ (2 ^ (T + 1)) = pubKey T s₀`. -/
theorem forward_root_invariant {T t t' : ℕ} {pk w : G} (htt' : t ≤ t') (ht' : t' ≤ T)
    (hroot : w ^ (2 ^ (T + 1 - t)) = pk) :
    (evolveKey (t' - t) w) ^ (2 ^ (T + 1 - t')) = pk := by
  rw [evolveKey_eq, ← pow_mul, ← Nat.pow_add]
  have hexp : (t' - t) + (T + 1 - t') = T + 1 - t := by omega
  rw [hexp, hroot]

end Monoid

section CommGroup

variable {G : Type*} [CommGroup G]

/-- An element `x ≠ 1` with `x ^ (2 ^ Δ) = 1` exhibits an intermediate step `j < Δ` whose
squaring power `x ^ (2 ^ j)` satisfies `y ≠ 1 ∧ y ^ 2 = 1`. In `(ZMod N)ˣ`, note that `y = -1`
also satisfies `y ≠ 1 ∧ y ^ 2 = 1` without revealing a nontrivial factor of `N`. -/
theorem exists_pow_two_pow_ne_one_sq_eq_one {x : G} {Δ : ℕ}
    (hx : x ≠ 1) (hpow : x ^ (2 ^ Δ) = 1) :
    ∃ j < Δ, x ^ (2 ^ j) ≠ 1 ∧ (x ^ (2 ^ j)) ^ 2 = 1 := by
  induction Δ with
  | zero =>
    simp only [pow_zero, pow_one] at hpow
    exact absurd hpow hx
  | succ d ih =>
    by_cases hd : x ^ (2 ^ d) = 1
    · obtain ⟨j, hj, hju, hjsq⟩ := ih hd
      exact ⟨j, Nat.lt_succ_of_lt hj, hju, hjsq⟩
    · refine ⟨d, Nat.lt_succ_self d, hd, ?_⟩
      rw [← pow_mul, ← Nat.pow_succ]
      exact hpow

/-- **Pre-compromise key collision**: if two distinct elements `w₁ ≠ w₂` collide after `Δ`
squaring steps, their quotient exhibits an intermediate step `j < Δ` whose element is an order-2
element `y ≠ 1 ∧ y ^ 2 = 1`. Over `(ZMod N)ˣ`, `w₁ = -w₂` produces `y = -1` without factoring `N`,
so factoring additionally requires `y ≠ -1`. -/
theorem exists_nontrivial_sqrt_one_of_evolveKey_eq {Δ : ℕ} {w₁ w₂ : G}
    (hne : w₁ ≠ w₂) (heq : evolveKey Δ w₁ = evolveKey Δ w₂) :
    ∃ j < Δ, evolveKey j (w₁ / w₂) ≠ 1 ∧ (evolveKey j (w₁ / w₂)) ^ 2 = 1 := by
  have hdiv : (w₁ / w₂) ^ (2 ^ Δ) = 1 := by
    rw [evolveKey_eq, evolveKey_eq] at heq
    rw [div_pow, heq, div_self']
  obtain ⟨j, hj, hju, hjsq⟩ :=
    exists_pow_two_pow_ne_one_sq_eq_one (fun h => hne (div_eq_one.mp h)) hdiv
  refine ⟨j, hj, ?_, ?_⟩ <;> simpa only [evolveKey_eq]

end CommGroup

section SigmaProtocol

/-- The period-`t` `k`-round Bellare–Miner identification Sigma protocol for maximum period `T`,
built as the `k`-fold parallel repetition of `SigmaProtocol.guillouQuisquater` with exponent
`2 ^ (T + 1 - t)` and challenge map `Bool.toNat`. -/
noncomputable abbrev periodSigma (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (T k t : ℕ) :=
  (guillouQuisquater G (2 ^ (T + 1 - t)) Bool.toNat).parallelRepetition k

/-- Two-fork root extractor for `periodSigma`, delegating to `SigmaProtocol.parallelExtract`
with default fallback `1 : G` (used only in the unreachable `k = 0` vacuous branch). -/
@[expose] def periodExtract (G : Type) [CommGroup G] (T k t : ℕ) :
    G → (Fin k → G) → (Fin k → Bool) → (Fin k → G) → (Fin k → Bool) → (Fin k → G) → G :=
  letI : Inhabited G := ⟨1⟩
  parallelExtract (gqExtract (2 ^ (T + 1 - t)) Bool.toNat) k

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Honest completeness of `periodSigma` for any period-`t` root `x ^ (2 ^ (T + 1 - t)) = y`. -/
theorem periodSigma_complete (T k t : ℕ) :
    (periodSigma G T k t).Complete fun (x : G) y => x ^ (2 ^ (T + 1 - t)) = y :=
  parallelRepetition_complete (gq_complete (2 ^ (T + 1 - t)) Bool.toNat)

/-- Two-fork special soundness of `periodSigma`: distinct boolean challenge vectors differ at some
coordinate where `(c j).toNat - (c' j).toNat = ±1`, which is coprime to `2 ^ (T + 1 - t)`
unconditionally. -/
theorem periodSigma_specialSoundness (T k t : ℕ) :
    (periodSigma G T k t).SpecialSoundness (fun (x : G) y => x ^ (2 ^ (T + 1 - t)) = y)
      (periodExtract G T k t) := by
  let _ : Inhabited G := ⟨1⟩
  refine parallelRepetition_specialSoundness (gq_specialSoundness _ _ fun c c' hc => ?_)
  cases c <;> cases c' <;> simp only [ne_eq, not_true_eq_false, Bool.true_eq_false,
    Bool.false_eq_true] at hc <;> simp

/-- Exact `PMF` special honest-verifier zero knowledge of `periodSigma`. -/
theorem periodSigma_specialHVZK (T k t : ℕ) :
    (periodSigma G T k t).SpecialHVZK (fun (x : G) y => x ^ (2 ^ (T + 1 - t)) = y)
      (parallelSimulate (gqSimulate (2 ^ (T + 1 - t)) Bool.toNat) k) :=
  parallelRepetition_specialHVZK (gq_specialHVZK (2 ^ (T + 1 - t)) Bool.toNat)

/-- Plain-model interactive soundness of `periodSigma` against arbitrary randomized provers with
soundness error `1 / 2 ^ k`. -/
theorem periodSigma_sound (T k t : ℕ) :
    (periodSigma G T k t).toInteractiveVerifier.Sound World.plain
      (language (Function.swap fun (x : G) y => x ^ (2 ^ (T + 1 - t)) = y))
      Set.univ (1 / (2 ^ k : ℝ≥0∞)) := by
  have h := (periodSigma_specialSoundness (G := G) T k t).sound
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] using h

end SigmaProtocol

end BellareMiner

end Cslib.Crypto.Protocols.ForwardSecureSig
