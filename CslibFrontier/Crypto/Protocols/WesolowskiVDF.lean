/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PietrzakVDF
public import CslibFrontier.Probability.PMF
import CslibFrontier.Foundations.Algebra.Group.ZPowCoprime
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.GroupTheory.OrderOfElement

/-!
# Wesolowski VDF: Algebraic Completeness, Root Combination, and Finite-Challenge Bounds

This module formalizes deterministic group-algebraic completeness, discrepancy-root extraction and
combination, small-order forgery witnesses, and finite-challenge `PMF` acceptance bounds as
intermediate steps toward Benjamin Wesolowski's verifiable delay function (VDF) proof protocol
(*Efficient Verifiable Delay Functions*, EUROCRYPT 2019) over an arbitrary commutative group
`[CommGroup G]`:

* `powTwoMod T ℓ`: `T`-step modular doubling computing `2 ^ T % ℓ` without materializing `2 ^ T`.
* `prove x T ℓ := x ^ (2 ^ T / ℓ)` and `verify x y π T ℓ := π ^ ℓ * x ^ (2 ^ T % ℓ) = y` (with a
  computable `Decidable` instance backed by `powTwoMod`).
* Completeness (`verify_prove`), exact discrepancy-root equivalence (`verify_iff`), coprime
  proof uniqueness in finite groups (`eq_prove_of_verify_of_coprime`), two-challenge Bézout root
  combination (`extractCombinedRoot_of_two_verifies`), small-order / order-2 (`-1`) subgroup forgery
  (`forge_of_order_dvd`, `forge_of_sq_eq_one`), and finite-challenge `PMF` verifier bounds
  (`probVerify`, `probVerify_true_eq`, `probVerify_eq_pure_true_of_eval`,
  `probVerify_eq_pure_false_of_no_root`, `probVerify_true_le_inv_card_of_coprime_no_combine`).

It reuses `Cslib.Crypto.Protocols.PietrzakVDF.{eval, iterSquare, iterSquare_eq_eval}` for the
underlying sequential squaring specification `x ^ (2 ^ T)` and `T`-step computation.

## Main definitions

* `Cslib.Crypto.Protocols.WesolowskiVDF.powTwoMod`: `T`-step modular doubling modulo `ℓ`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.prove`, `Cslib.Crypto.Protocols.WesolowskiVDF.verify`:
  prover output and verifier predicate (with computable `instDecidableVerify`).
* `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify`: random-challenge verifier over a nonempty
  finite set `P : Finset ℕ`.

## Main results

Deterministic algebraic steps and finite-`PMF` acceptance bounds in a fixed commutative group `G`
(without PPT efficiency bounds, interactive/Fiat–Shamir challenge hashing, or hardness assumptions):

* `Cslib.Crypto.Protocols.WesolowskiVDF.powTwoMod_eq`: `powTwoMod T ℓ = 2 ^ T % ℓ`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.verify_prove`: exact completeness of `prove` under
  `verify`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.verify_iff`: `verify x y π T ℓ` holds if and only if
  `π * (prove x T ℓ)⁻¹` is an `ℓ`-th root of `y * (eval x T)⁻¹`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.eq_prove_of_verify_of_coprime`: uniqueness of accepting
  proofs for `eval x T` when `ℓ` is coprime to `Fintype.card G`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.extractCombinedRoot_of_two_verifies`: combining two
  accepting proofs under coprime challenges `ℓ₁, ℓ₂` into an `(ℓ₁ * ℓ₂)`-th root of
  `y * (eval x T)⁻¹`.
* `Cslib.Crypto.Protocols.WesolowskiVDF.forge_of_order_dvd`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.forge_of_sq_eq_one`: forging against small-order
  discrepancies (in particular order-2 elements like `-1` under odd challenges).
* `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_true_eq`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_eq_pure_true_of_eval`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_eq_pure_false_of_no_root`,
  `Cslib.Crypto.Protocols.WesolowskiVDF.probVerify_true_le_inv_card_of_coprime_no_combine`:
  challenge-set acceptance probability, pure-`true`/`false` extremes, and `|P|⁻¹` acceptance
  bound when `y * (eval x T)⁻¹` has no combined `(ℓ₁ * ℓ₂)`-th root.

## Scope

* Only deterministic group-algebraic identities and finite-`PMF` acceptance bounds over a fixed
  commutative group `G` are formalized; computational PPT models, time-lock / sequentiality
  hardness, the Adaptive Root Assumption, Fiat–Shamir random-oracle challenge hashing, and
  quotient-group reductions (`G / {±1}`) are out of scope.
* `probVerify_true_le_inv_card_of_coprime_no_combine` assumes `y * (eval x T)⁻¹` admits no
  `(ℓ₁ * ℓ₂)`-th root in `G` for distinct `ℓ₁, ℓ₂ ∈ P`, which only applies to groups/discrepancies
  lacking combined roots (not to finite groups with `gcd(ℓ, |G|) = 1` where Adaptive Root hardness
  is required).
* No section, figure, lemma, or theorem numbers of Wesolowski (EUROCRYPT 2019) are claimed here.

## References

* B. Wesolowski, *Efficient Verifiable Delay Functions*, EUROCRYPT 2019.
-/

public section

namespace Cslib.Crypto.Protocols.WesolowskiVDF

open Cslib.Crypto.Protocols.PietrzakVDF (eval)
open Cslib.Probability
open scoped ENNReal

section Core

/-- `T`-step modular doubling modulo `ℓ`: computes `2 ^ T % ℓ` without materializing `2 ^ T`. -/
@[expose] def powTwoMod : ℕ → ℕ → ℕ
  | 0, ℓ => 1 % ℓ
  | T + 1, ℓ => (2 * powTwoMod T ℓ) % ℓ

/-- Modular doubling over `T` steps matches `2 ^ T % ℓ` for all `T` and `ℓ` (including `ℓ = 0`).
-/
theorem powTwoMod_eq (T ℓ : ℕ) : powTwoMod T ℓ = 2 ^ T % ℓ := by
  induction T with
  | zero => simp [powTwoMod]
  | succ T ih =>
    rw [powTwoMod, ih, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

variable {G : Type*} [CommGroup G]

/-- Wesolowski prover output `π = x ^ ⌊2 ^ T / ℓ⌋`. -/
@[expose] def prove (x : G) (T ℓ : ℕ) : G :=
  x ^ (2 ^ T / ℓ)

/-- Propositional Wesolowski verifier: `π ^ ℓ * x ^ (2 ^ T % ℓ) = y`. -/
@[expose] def verify (x y π : G) (T ℓ : ℕ) : Prop :=
  π ^ ℓ * x ^ (2 ^ T % ℓ) = y

/-- Computable `Decidable` instance for `verify`, implemented via `powTwoMod T ℓ` so `decide`
avoids materializing `2 ^ T`. -/
instance instDecidableVerify [DecidableEq G] (x y π : G) (T ℓ : ℕ) :
    Decidable (verify x y π T ℓ) :=
  decidable_of_iff (π ^ ℓ * x ^ powTwoMod T ℓ = y) (by simp only [verify, powTwoMod_eq])

/-- Honest completeness: `prove x T ℓ` always satisfies `verify x (eval x T) (prove x T ℓ) T ℓ`. -/
theorem verify_prove (x : G) (T ℓ : ℕ) : verify x (eval x T) (prove x T ℓ) T ℓ := by
  simp only [verify, prove, eval, ← pow_mul, ← pow_add]
  rw [mul_comm (2 ^ T / ℓ) ℓ, Nat.div_add_mod (2 ^ T) ℓ]

end Core

section Extraction

variable {G : Type*} [CommGroup G]

/-- Discrepancy root characterization: `verify x y π T ℓ` holds if and only if
`π * (prove x T ℓ)⁻¹` is an `ℓ`-th root of `y * (eval x T)⁻¹`. -/
theorem verify_iff {x y π : G} {T ℓ : ℕ} :
    verify x y π T ℓ ↔ (π * (prove x T ℓ)⁻¹) ^ ℓ = y * (eval x T)⁻¹ := by
  have hcomp : (prove x T ℓ) ^ ℓ * x ^ (2 ^ T % ℓ) = eval x T := verify_prove x T ℓ
  rw [verify, mul_pow, inv_pow, ← hcomp, mul_inv_rev, mul_comm (x ^ (2 ^ T % ℓ))⁻¹, ← mul_assoc,
    mul_right_comm y, mul_right_cancel_iff, eq_mul_inv_iff_mul_eq]

/-- Uniqueness of valid proofs when `ℓ` is coprime to the group order `Fintype.card G`: if `π`
passes verification for `y = eval x T`, then `π = prove x T ℓ`. -/
theorem eq_prove_of_verify_of_coprime [Fintype G] {x π : G} {T ℓ : ℕ}
    (hver : verify x (eval x T) π T ℓ) (hcop : Nat.Coprime ℓ (Fintype.card G)) :
    π = prove x T ℓ := by
  have hcard : (Nat.card G).Coprime ℓ := by rw [Nat.card_eq_fintype_card]; exact hcop.symm
  have hw : (π * (prove x T ℓ)⁻¹) ^ ℓ = 1 ^ ℓ := by
    rw [one_pow, verify_iff.mp hver, mul_inv_cancel]
  exact mul_inv_eq_one.mp ((powCoprime hcard).injective hw)

private def combineRoots (w₁ w₂ : G) (ℓ₁ ℓ₂ : ℕ) : G :=
  w₂ ^ Nat.gcdA ℓ₁ ℓ₂ * w₁ ^ Nat.gcdB ℓ₁ ℓ₂

private theorem combineRoots_pow {w₁ w₂ u : G} {ℓ₁ ℓ₂ : ℕ} (hcop : Nat.Coprime ℓ₁ ℓ₂)
    (h₁ : w₁ ^ ℓ₁ = u) (h₂ : w₂ ^ ℓ₂ = u) :
    combineRoots w₁ w₂ ℓ₁ ℓ₂ ^ (ℓ₁ * ℓ₂) = u := by
  have hbez : (ℓ₁ : ℤ) * Nat.gcdA ℓ₁ ℓ₂ + (ℓ₂ : ℤ) * Nat.gcdB ℓ₁ ℓ₂ = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  have heq : w₁ ^ (ℓ₁ : ℤ) = w₂ ^ (ℓ₂ : ℤ) := by
    rw [zpow_natCast, zpow_natCast, h₁, h₂]
  have hpow₁ : (combineRoots w₁ w₂ ℓ₁ ℓ₂) ^ (ℓ₁ : ℤ) = w₂ :=
    (Commute.all w₁ w₂).zpow_mul_zpow_zpow_eq_right hbez heq
  rw [pow_mul, ← zpow_natCast (combineRoots w₁ w₂ ℓ₁ ℓ₂) ℓ₁, hpow₁, h₂]

/-- Two forged Wesolowski proofs for the same `(x, y, T)` under coprime challenges `ℓ₁, ℓ₂`
combine via Bézout coefficients into an explicit `(ℓ₁ * ℓ₂)`-th root of `y * (eval x T)⁻¹`. -/
theorem extractCombinedRoot_of_two_verifies {x y π₁ π₂ : G} {T ℓ₁ ℓ₂ : ℕ}
    (hcop : Nat.Coprime ℓ₁ ℓ₂) (h₁ : verify x y π₁ T ℓ₁) (h₂ : verify x y π₂ T ℓ₂) :
    ((π₂ * (prove x T ℓ₂)⁻¹) ^ Nat.gcdA ℓ₁ ℓ₂ *
        (π₁ * (prove x T ℓ₁)⁻¹) ^ Nat.gcdB ℓ₁ ℓ₂) ^ (ℓ₁ * ℓ₂) = y * (eval x T)⁻¹ :=
  combineRoots_pow hcop (verify_iff.mp h₁) (verify_iff.mp h₂)

/-- Forgery using a discrepancy `u` whose order divides `d` whenever `Nat.Coprime ℓ d`:
`π := u ^ Nat.gcdA ℓ d * prove x T ℓ` makes `verify x (u * eval x T) π T ℓ` hold. -/
theorem forge_of_order_dvd {x u : G} {T ℓ d : ℕ} (hud : u ^ d = 1) (hcop : Nat.Coprime ℓ d) :
    verify x (u * eval x T) (u ^ Nat.gcdA ℓ d * prove x T ℓ) T ℓ := by
  rw [verify_iff, mul_inv_cancel_right, mul_inv_cancel_right, ← zpow_natCast, ← zpow_mul,
    mul_comm (Nat.gcdA ℓ d) (ℓ : ℤ)]
  have hbez : (ℓ : ℤ) * Nat.gcdA ℓ d + (d : ℤ) * Nat.gcdB ℓ d = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hcop.gcd_eq_one, Nat.cast_one]
  have hsplit : (ℓ : ℤ) * Nat.gcdA ℓ d = 1 + (d : ℤ) * (-Nat.gcdB ℓ d) := by linarith
  rw [hsplit, zpow_add, zpow_one, zpow_mul, zpow_natCast, hud, one_zpow, mul_one]

/-- Forgery against order-2 discrepancy elements (`u ^ 2 = 1`, e.g. `u = -1` in `(ZMod N)ˣ`): for
every odd challenge `ℓ`, `π := u * prove x T ℓ` is accepted for `y = u * eval x T`. -/
theorem forge_of_sq_eq_one {x u : G} {T ℓ : ℕ} (hu : u ^ 2 = 1) (hodd : ℓ % 2 = 1) :
    verify x (u * eval x T) (u * prove x T ℓ) T ℓ := by
  rw [verify_iff, mul_inv_cancel_right, mul_inv_cancel_right]
  calc u ^ ℓ = u ^ (2 * (ℓ / 2) + ℓ % 2) := by rw [Nat.div_add_mod ℓ 2]
    _ = (u ^ 2) ^ (ℓ / 2) * u ^ (ℓ % 2) := by rw [pow_add, pow_mul]
    _ = u := by rw [hu, one_pow, one_mul, hodd, pow_one]

end Extraction

section Probabilistic

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Random-challenge Wesolowski verifier: draws `ℓ` uniformly from nonempty finite challenge set
`P` and decides `verify x y (π ℓ) T ℓ`. -/
@[expose] noncomputable def probVerify (P : Finset ℕ) (hP : P.Nonempty) (x y : G)
    (π : ℕ → G) (T : ℕ) : PMF Bool :=
  (PMF.uniformOfFinset P hP).map fun ℓ => decide (verify x y (π ℓ) T ℓ)

/-- Exact acceptance probability of `probVerify`: the fraction of challenges in `P` whose proof
`π ℓ` passes `verify`. -/
theorem probVerify_true_eq (P : Finset ℕ) (hP : P.Nonempty) (x y : G) (π : ℕ → G) (T : ℕ) :
    probVerify P hP x y π T true =
      (P.filter fun ℓ => verify x y (π ℓ) T ℓ).card * (P.card : ℝ≥0∞)⁻¹ := by
  have hset : ((fun ℓ => decide (verify x y (π ℓ) T ℓ)) ⁻¹' {true}) =
      {ℓ | verify x y (π ℓ) T ℓ} := by
    ext ℓ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq]
  rw [probVerify, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hset,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
  rfl

/-- Completeness of `probVerify`: honest proofs on `P` are accepted with probability `1`. -/
theorem probVerify_eq_pure_true_of_eval (P : Finset ℕ) (hP : P.Nonempty) (x : G) (π : ℕ → G)
    (T : ℕ) (hπ : ∀ ℓ ∈ P, π ℓ = prove x T ℓ) :
    probVerify P hP x (eval x T) π T = PMF.pure true := by
  rw [probVerify, Cslib.Probability.PMF.map_eq_pure_iff]
  intro ℓ hℓ
  rw [PMF.mem_support_uniformOfFinset_iff] at hℓ
  rw [hπ ℓ hℓ, decide_eq_true_eq]
  exact verify_prove x T ℓ

/-- If no challenge `ℓ ∈ P` admits an `ℓ`-th root of `y * (eval x T)⁻¹` in `G`, then `probVerify`
rejects with probability `1`. -/
theorem probVerify_eq_pure_false_of_no_root (P : Finset ℕ) (hP : P.Nonempty) (x y : G)
    (π : ℕ → G) (T : ℕ) (hno : ∀ ℓ ∈ P, ¬ ∃ w : G, w ^ ℓ = y * (eval x T)⁻¹) :
    probVerify P hP x y π T = PMF.pure false := by
  rw [probVerify, Cslib.Probability.PMF.map_eq_pure_iff]
  intro ℓ hℓ
  rw [PMF.mem_support_uniformOfFinset_iff] at hℓ
  rw [decide_eq_false_iff_not]
  exact fun hver => hno ℓ hℓ ⟨_, verify_iff.mp hver⟩

/-- `1 / |P|` finite-challenge acceptance bound: for a nonempty challenge set `P` of pairwise
coprime exponents, if `y * (eval x T)⁻¹` has no `(ℓ₁ * ℓ₂)`-th root in `G` for any distinct
`ℓ₁, ℓ₂ ∈ P`, then `probVerify` accepts with probability at most `|P|⁻¹`. This algebraic bound
applies only to groups and discrepancies lacking combined roots, not to finite groups where
`gcd(ℓ, |G|) = 1` and computational Adaptive Root security is required. -/
theorem probVerify_true_le_inv_card_of_coprime_no_combine (P : Finset ℕ) (hP : P.Nonempty)
    (x y : G) (π : ℕ → G) (T : ℕ)
    (hcop : ∀ ℓ₁ ∈ P, ∀ ℓ₂ ∈ P, ℓ₁ ≠ ℓ₂ → Nat.Coprime ℓ₁ ℓ₂)
    (hnoprod : ∀ ℓ₁ ∈ P, ∀ ℓ₂ ∈ P, ℓ₁ ≠ ℓ₂ → ¬ ∃ w : G, w ^ (ℓ₁ * ℓ₂) = y * (eval x T)⁻¹) :
    probVerify P hP x y π T true ≤ (P.card : ℝ≥0∞)⁻¹ := by
  rw [probVerify_true_eq]
  have hcard : (P.filter fun ℓ => verify x y (π ℓ) T ℓ).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun ℓ₁ h₁ ℓ₂ h₂ => ?_
    rw [Finset.mem_filter] at h₁ h₂
    by_contra hne
    exact hnoprod ℓ₁ h₁.left ℓ₂ h₂.left hne
      ⟨_, extractCombinedRoot_of_two_verifies (hcop ℓ₁ h₁.left ℓ₂ h₂.left hne) h₁.right h₂.right⟩
  calc ((P.filter fun ℓ => verify x y (π ℓ) T ℓ).card : ℝ≥0∞) * (P.card : ℝ≥0∞)⁻¹
      ≤ (1 : ℝ≥0∞) * (P.card : ℝ≥0∞)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le
    _ = (P.card : ℝ≥0∞)⁻¹ := one_mul _

end Probabilistic

end Cslib.Crypto.Protocols.WesolowskiVDF
