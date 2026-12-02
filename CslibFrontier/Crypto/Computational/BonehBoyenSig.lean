/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Init
public import CslibFrontier.Crypto.Game.Experiment
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Boneh–Boyen Short Signatures Without Random Oracles

This module formalizes the algebraic and probabilistic core of the Boneh–Boyen short signature
schemes without random oracles (Boneh and Boyen, EUROCRYPT 2004 / J. Cryptology 2008) over
additive prime-order `ZMod q`-modules `G₁`, `G₂`, `GT` equipped with a `ZMod q`-bilinear pairing
`pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` and generators `g₁ : G₁`, `g₂ : G₂`.

## Scope

This module formalizes:
1. The **weak (deterministic) Boneh–Boyen signature** (`weakSign`, `weakSignVal`, `weakVerify`,
   `weakVerifyBool`): completeness, unique-signature / `1`-SDH witness extraction
   (`smul_eq_generator_of_weakVerify`, `eq_weakSignVal_of_weakVerify`), scalar uniqueness in
   `⟨g₁⟩`, and impossibility at the forbidden message `m = -x`.
2. The **full (randomized) Boneh–Boyen signature** (`FullSig`, `fullSign`, `fullSignVal`,
   `fullVerify`, `fullVerifyBool`): completeness, uniqueness of `s.sig` given `s.salt`,
   impossibility at `x + m + y * r = 0`, exact `PMF` uniformity over the `(q - 1)` valid salts
   (`card_validSalt`, `eval_fullSignProb_apply_mem`, `eval_resign_fullSignProb`), and an
   algebraic exponent-collision / SDH-equation dichotomy (`recoverY_of_sig_eq` for `y`-recovery
   on colliding signatures vs `sdh_or_keyRecovery_of_forgery` for a fresh SDH equation witness).

Follows the algebraic presentation of Boneh and Boyen (EUROCRYPT 2004 / J. Cryptology 2008). The
computational `q`-SDH assumption, full BB04 simulator / polynomial-quotient reduction, and
word-level polynomial-time security reductions are out of scope.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.weakSignVal`, `Cslib.Crypto.BonehBoyenSig.weakSign`,
  `Cslib.Crypto.BonehBoyenSig.weakVerify`, `Cslib.Crypto.BonehBoyenSig.weakVerifyBool`:
  weak (deterministic) Boneh–Boyen signing and pairing verification.
* `Cslib.Crypto.BonehBoyenSig.FullSig`, `Cslib.Crypto.BonehBoyenSig.fullSignVal`,
  `Cslib.Crypto.BonehBoyenSig.fullSign`, `Cslib.Crypto.BonehBoyenSig.fullVerify`,
  `Cslib.Crypto.BonehBoyenSig.fullVerifyBool`: full (salted) Boneh–Boyen signatures and pairing
  verification.
* `Cslib.Crypto.BonehBoyenSig.ValidSalt`, `Cslib.Crypto.BonehBoyenSig.fullSignProb`,
  `Cslib.Crypto.BonehBoyenSig.resign`: valid salts `{r : ZMod q // x + m + y * r ≠ 0}` and
  uniform-salt probabilistic signing.
* `Cslib.Crypto.BonehBoyenSig.recoverY`: secret scalar `y` recovery from two colliding full
  signatures.

## Main results

* `Cslib.Crypto.BonehBoyenSig.weakVerify_weakSignVal`,
  `Cslib.Crypto.BonehBoyenSig.weakVerify_of_weakSign_eq_some`,
  `Cslib.Crypto.BonehBoyenSig.smul_eq_generator_of_weakVerify`,
  `Cslib.Crypto.BonehBoyenSig.eq_weakSignVal_of_weakVerify`,
  `Cslib.Crypto.BonehBoyenSig.not_weakVerify_of_add_eq_zero`: weak Boneh–Boyen completeness,
  uniqueness, SDH witness equation, and forbidden-message failure.
* `Cslib.Crypto.BonehBoyenSig.fullVerify_fullSignVal`,
  `Cslib.Crypto.BonehBoyenSig.fullVerify_of_fullSign_eq_some`,
  `Cslib.Crypto.BonehBoyenSig.smul_eq_generator_of_fullVerify`,
  `Cslib.Crypto.BonehBoyenSig.eq_fullSignVal_of_fullVerify`,
  `Cslib.Crypto.BonehBoyenSig.not_fullVerify_of_linear_eq_zero`: full Boneh–Boyen completeness,
  salt-conditioned uniqueness, SDH witness equation, and forbidden-salt failure.
* `Cslib.Crypto.BonehBoyenSig.card_validSalt`,
  `Cslib.Crypto.BonehBoyenSig.eval_fullSignProb_apply_mem`,
  `Cslib.Crypto.BonehBoyenSig.eval_resign_fullSignProb`: exact `(q - 1)`-uniformity of
  probabilistic signing and invariance under resampling.
* `Cslib.Crypto.BonehBoyenSig.recoverY_of_sig_eq`,
  `Cslib.Crypto.BonehBoyenSig.sdh_or_keyRecovery_of_forgery`: algebraic `y`-recovery from
  colliding signatures and exponent-collision / SDH-equation dichotomy.
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Cslib.Probability
open scoped ENNReal

section WeakBB

variable {q : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Weak Boneh–Boyen signature value `(x + m)⁻¹ • g₁`. -/
@[expose] def weakSignVal (g₁ : G₁) (x m : ZMod q) : G₁ :=
  (x + m)⁻¹ • g₁

/-- Checked weak Boneh–Boyen signing: returns `none` when `x + m = 0` and `some ((x + m)⁻¹ • g₁)`
otherwise. -/
@[expose] def weakSign (g₁ : G₁) (x m : ZMod q) : Option G₁ :=
  if x + m = 0 then none else some (weakSignVal g₁ x m)

/-- Weak Boneh–Boyen pairing verification: `pair σ (u + m • g₂) = pair g₁ g₂`. -/
@[expose] def weakVerify (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ u : G₂)
    (m : ZMod q) (σ : G₁) : Prop :=
  pair σ (u + m • g₂) = pair g₁ g₂

/-- Boolean weak Boneh–Boyen verification for decidable equality on `GT`. -/
@[expose] def weakVerifyBool [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁)
    (g₂ u : G₂) (m : ZMod q) (σ : G₁) : Bool :=
  decide (pair σ (u + m • g₂) = pair g₁ g₂)

/-- Boolean weak verification agrees with `weakVerify`. -/
theorem weakVerifyBool_eq_true [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ u : G₂) (m : ZMod q) (σ : G₁) :
    weakVerifyBool pair g₁ g₂ u m σ = true ↔ weakVerify pair g₁ g₂ u m σ :=
  decide_eq_true_iff

/-- Exact weak Boneh–Boyen completeness when `x + m ≠ 0`. -/
theorem weakVerify_weakSignVal [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {x m : ZMod q} (hne : x + m ≠ 0) :
    weakVerify pair g₁ g₂ (x • g₂) m (weakSignVal g₁ x m) := by
  rw [weakVerify, weakSignVal, ← add_smul, map_smul (pair _), map_smul, LinearMap.smul_apply,
    smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Completeness for checked `weakSign`: any `some σ` returned by `weakSign g₁ x m` verifies
under `u = x • g₂`. -/
theorem weakVerify_of_weakSign_eq_some [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {x m : ZMod q} {σ : G₁} (hsign : weakSign g₁ x m = some σ) :
    weakVerify pair g₁ g₂ (x • g₂) m σ := by
  rw [weakSign] at hsign
  split at hsign
  · simp at hsign
  · rename_i hne
    injection hsign with heq
    rw [← heq]
    exact weakVerify_weakSignVal pair g₁ g₂ hne

/-- **Exact `1`-SDH witness extraction**: under left non-degeneracy (`pair a g₂ = 0 → a = 0`),
every verifying weak signature satisfies `(x + m) • σ = g₁`. -/
theorem smul_eq_generator_of_weakVerify (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0)
    {x m : ZMod q} {σ : G₁} (hver : weakVerify pair g₁ g₂ (x • g₂) m σ) :
    (x + m) • σ = g₁ := by
  rw [weakVerify, ← add_smul, map_smul (pair _)] at hver
  have hzero : pair ((x + m) • σ - g₁) g₂ = 0 := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hver, sub_self]
  exact sub_eq_zero.mp (hnondeg _ hzero)

/-- **Signature uniqueness** under left non-degeneracy: when `x + m ≠ 0`, any verifying weak
signature equals `weakSignVal g₁ x m`. -/
theorem eq_weakSignVal_of_weakVerify [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0)
    {x m : ZMod q} (hne : x + m ≠ 0) {σ : G₁} (hver : weakVerify pair g₁ g₂ (x • g₂) m σ) :
    σ = weakSignVal g₁ x m := by
  have hsdh := smul_eq_generator_of_weakVerify pair g₁ g₂ hnondeg hver
  calc
    σ = (1 : ZMod q) • σ := (one_smul _ _).symm
    _ = ((x + m)⁻¹ * (x + m)) • σ := by rw [inv_mul_cancel₀ hne]
    _ = (x + m)⁻¹ • ((x + m) • σ) := mul_smul _ _ _
    _ = weakSignVal g₁ x m := by rw [hsdh, weakSignVal]

/-- **Scalar uniqueness in `⟨g₁⟩`** (without requiring full left non-degeneracy, using only
`pair g₁ g₂ ≠ 0`): if `s • g₁` verifies at `(x • g₂, m)`, then `s = (x + m)⁻¹`. -/
theorem scalar_eq_inv_of_weakVerify [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hz : pair g₁ g₂ ≠ 0) {x m s : ZMod q}
    (hver : weakVerify pair g₁ g₂ (x • g₂) m (s • g₁)) :
    s = (x + m)⁻¹ := by
  rw [weakVerify, ← add_smul, map_smul (pair _), map_smul, LinearMap.smul_apply, smul_smul] at hver
  have hdiff : ((x + m) * s - 1) • pair g₁ g₂ = 0 := by
    rw [sub_smul, one_smul, hver, sub_self]
  rcases smul_eq_zero.mp hdiff with hcoef | hpair
  · have hmul : s * (x + m) = 1 := by
      rw [mul_comm]
      exact sub_eq_zero.mp hcoef
    exact eq_inv_of_mul_eq_one_left hmul
  · exact absurd hpair hz

/-- **Forbidden-message impossibility**: when `x + m = 0` and `pair g₁ g₂ ≠ 0`, no element
`σ : G₁` can pass weak Boneh–Boyen verification. -/
theorem not_weakVerify_of_add_eq_zero (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hz : pair g₁ g₂ ≠ 0) {x m : ZMod q} (hzero : x + m = 0) (σ : G₁) :
    ¬ weakVerify pair g₁ g₂ (x • g₂) m σ := by
  intro hver
  rw [weakVerify, ← add_smul, hzero, zero_smul, map_zero] at hver
  exact hz hver.symm

end WeakBB

section FullBB

/-- Full Boneh–Boyen signature pair `(σ, r)` where `σ = (x + m + y * r)⁻¹ • g₁`. -/
structure FullSig (G₁ : Type*) (q : ℕ) where
  /-- Signature group element in `G₁`. -/
  sig : G₁
  /-- Random salt in `ZMod q`. -/
  salt : ZMod q
  deriving DecidableEq

variable {q : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Full Boneh–Boyen signature value for message `m` and salt `r`. -/
@[expose] def fullSignVal (g₁ : G₁) (x y m r : ZMod q) : FullSig G₁ q :=
  ⟨(x + m + y * r)⁻¹ • g₁, r⟩

/-- Checked full Boneh–Boyen signing: returns `none` if `x + m + y * r = 0`. -/
@[expose] def fullSign (g₁ : G₁) (x y m r : ZMod q) : Option (FullSig G₁ q) :=
  if x + m + y * r = 0 then none else some (fullSignVal g₁ x y m r)

/-- Full Boneh–Boyen pairing verification: `pair s.sig (u + m • g₂ + s.salt • v) = pair g₁ g₂`. -/
@[expose] def fullVerify (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ u v : G₂)
    (m : ZMod q) (s : FullSig G₁ q) : Prop :=
  pair s.sig (u + m • g₂ + s.salt • v) = pair g₁ g₂

/-- Boolean full Boneh–Boyen verification for decidable equality on `GT`. -/
@[expose] def fullVerifyBool [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁)
    (g₂ u v : G₂) (m : ZMod q) (s : FullSig G₁ q) : Bool :=
  decide (pair s.sig (u + m • g₂ + s.salt • v) = pair g₁ g₂)

/-- Boolean full verification agrees with `fullVerify`. -/
theorem fullVerifyBool_eq_true [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ u v : G₂) (m : ZMod q) (s : FullSig G₁ q) :
    fullVerifyBool pair g₁ g₂ u v m s = true ↔ fullVerify pair g₁ g₂ u v m s :=
  decide_eq_true_iff

private theorem full_pk_comb {x y m r : ZMod q} (g₂ : G₂) :
    x • g₂ + m • g₂ + r • (y • g₂) = (x + m + y * r) • g₂ := by
  rw [smul_smul, mul_comm r y, ← add_smul, ← add_smul]

/-- Exact full Boneh–Boyen completeness when `x + m + y * r ≠ 0`. -/
theorem fullVerify_fullSignVal [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {x y m r : ZMod q} (hne : x + m + y * r ≠ 0) :
    fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m (fullSignVal g₁ x y m r) := by
  rw [fullVerify, fullSignVal, full_pk_comb, map_smul (pair _), map_smul, LinearMap.smul_apply,
    smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- Checked full Boneh–Boyen signing completeness. -/
theorem fullVerify_of_fullSign_eq_some [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {x y m r : ZMod q} {s : FullSig G₁ q}
    (hsign : fullSign g₁ x y m r = some s) :
    fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s := by
  rw [fullSign] at hsign
  split at hsign
  · simp at hsign
  · rename_i hne
    injection hsign with heq
    rw [← heq]
    exact fullVerify_fullSignVal pair g₁ g₂ hne

/-- **SDH witness equation for full Boneh–Boyen**: under left non-degeneracy, any verifying
signature `s` satisfies `(x + m + y * s.salt) • s.sig = g₁`. -/
theorem smul_eq_generator_of_fullVerify (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0)
    {x y m : ZMod q} {s : FullSig G₁ q} (hver : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s) :
    (x + m + y * s.salt) • s.sig = g₁ := by
  rw [fullVerify, full_pk_comb, map_smul (pair _)] at hver
  have hzero : pair ((x + m + y * s.salt) • s.sig - g₁) g₂ = 0 := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hver, sub_self]
  exact sub_eq_zero.mp (hnondeg _ hzero)

/-- **Salt-conditioned uniqueness**: under left non-degeneracy, any verifying signature `s` with
`x + m + y * s.salt ≠ 0` equals `fullSignVal g₁ x y m s.salt`. -/
theorem eq_fullSignVal_of_fullVerify [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0)
    {x y m : ZMod q} {s : FullSig G₁ q} (hne : x + m + y * s.salt ≠ 0)
    (hver : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s) :
    s = fullSignVal g₁ x y m s.salt := by
  have hsdh := smul_eq_generator_of_fullVerify pair g₁ g₂ hnondeg hver
  have hsig : s.sig = (x + m + y * s.salt)⁻¹ • g₁ := by
    calc
      s.sig = (1 : ZMod q) • s.sig := (one_smul _ _).symm
      _ = ((x + m + y * s.salt)⁻¹ * (x + m + y * s.salt)) • s.sig := by rw [inv_mul_cancel₀ hne]
      _ = (x + m + y * s.salt)⁻¹ • ((x + m + y * s.salt) • s.sig) := mul_smul _ _ _
      _ = (x + m + y * s.salt)⁻¹ • g₁ := by rw [hsdh]
  cases s with
  | mk sig salt =>
    simp only [fullSignVal] at hsig ⊢
    congr 1

/-- **Forbidden-salt impossibility**: if `x + m + y * s.salt = 0` and `pair g₁ g₂ ≠ 0`, `s` fails
verification. -/
theorem not_fullVerify_of_linear_eq_zero (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hz : pair g₁ g₂ ≠ 0) {x y m : ZMod q} {s : FullSig G₁ q}
    (hzero : x + m + y * s.salt = 0) :
    ¬ fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s := by
  intro hver
  rw [fullVerify, full_pk_comb, hzero, zero_smul, map_zero] at hver
  exact hz hver.symm

/-- Non-zero exponent invariant holds automatically for any verifying signature whenever
`pair g₁ g₂ ≠ 0`. -/
theorem linear_ne_zero_of_fullVerify (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hz : pair g₁ g₂ ≠ 0) {x y m : ZMod q} {s : FullSig G₁ q}
    (hver : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s) :
    x + m + y * s.salt ≠ 0 :=
  fun hzero => not_fullVerify_of_linear_eq_zero pair g₁ g₂ hz hzero hver

/-! ### Exact `PMF` salt uniformity and resampling invariance -/

/-- Valid salts `{r : ZMod q // x + m + y * r ≠ 0}` for full Boneh–Boyen signing. -/
abbrev ValidSalt (x y m : ZMod q) : Type :=
  {r : ZMod q // x + m + y * r ≠ 0}

private theorem validSalt_iff_ne [Fact q.Prime] {x y m r : ZMod q} (hy : y ≠ 0) :
    x + m + y * r ≠ 0 ↔ r ≠ -(x + m) * y⁻¹ := by
  rw [not_iff_not]
  constructor
  · intro hzero
    have hyr : y * r = -(x + m) := eq_neg_of_add_eq_zero_right hzero
    calc
      r = y⁻¹ * (y * r) := by rw [← mul_assoc, inv_mul_cancel₀ hy, one_mul]
      _ = -(x + m) * y⁻¹ := by rw [hyr, mul_comm]
  · intro hr
    rw [hr, mul_left_comm, mul_inv_cancel₀ hy, mul_one, add_neg_cancel]

/-- Exact cardinality `Fintype.card (ValidSalt x y m) = q - 1` whenever `y ≠ 0` and `q` is
prime. -/
theorem card_validSalt [Fact q.Prime] {x y m : ZMod q} (hy : y ≠ 0) :
    Fintype.card (ValidSalt x y m) = q - 1 := by
  have h1 : ValidSalt x y m ≃ {r : ZMod q // r ∈ Finset.univ.erase (-(x + m) * y⁻¹)} :=
    { toFun := fun r => ⟨r.val, Finset.mem_erase.mpr
        ⟨(validSalt_iff_ne hy).mp r.property, Finset.mem_univ _⟩⟩
      invFun := fun r => ⟨r.val, (validSalt_iff_ne hy).mpr (Finset.mem_erase.mp r.property).left⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr h1, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- `ValidSalt x y m` is nonempty whenever `q` is prime and `y ≠ 0`. -/
theorem nonempty_validSalt [Fact q.Prime] {x y m : ZMod q} (hy : y ≠ 0) :
    Nonempty (ValidSalt x y m) := by
  have hp : q.Prime := Fact.out
  have hpos : 0 < Fintype.card (ValidSalt x y m) := by
    rw [card_validSalt hy]
    exact Nat.sub_pos_of_lt hp.one_lt
  exact Fintype.card_pos_iff.mp hpos

/-- Probabilistic full Boneh–Boyen signing choosing a uniform salt from `ValidSalt x y m`. -/
@[expose] noncomputable def fullSignProb [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) (x y m : ZMod q) (hy : y ≠ 0) :
    ProbComp (FullSig G₁ q) := do
  let r ← @ProbComp.uniform (ValidSalt x y m) _ (nonempty_validSalt hy)
  return fullSignVal g₁ x y m r.val

/-- Secret-key fresh re-signing of a message via `fullSignProb` (not public-key
rerandomization; ignores the previous signature argument). -/
@[expose] noncomputable def resign [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) (x y m : ZMod q) (hy : y ≠ 0) (_ : FullSig G₁ q) :
    ProbComp (FullSig G₁ q) :=
  fullSignProb g₁ x y m hy

/-- A signature `s` lies in `(ProbComp.eval (fullSignProb g₁ x y m hy)).support` iff `s` is
produced from a valid salt `s.salt`. -/
theorem mem_support_fullSignProb_iff [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) {x y m : ZMod q} (hy : y ≠ 0) (s : FullSig G₁ q) :
    s ∈ (ProbComp.eval (fullSignProb g₁ x y m hy)).support ↔
      ∃ _ : x + m + y * s.salt ≠ 0, s = fullSignVal g₁ x y m s.salt := by
  have : Nonempty (ValidSalt x y m) := nonempty_validSalt hy
  simp only [fullSignProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, true_and,
    PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r.property, rfl⟩
  · rintro ⟨hsalt, hs⟩
    exact ⟨⟨s.salt, hsalt⟩, hs⟩

/-- Every valid signature has exact uniform probability `(q - 1 : ℝ≥0∞)⁻¹` under
`fullSignProb`. -/
theorem eval_fullSignProb_apply_mem [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) {x y m r : ZMod q} (hy : y ≠ 0)
    (hsalt : x + m + y * r ≠ 0) :
    ProbComp.eval (fullSignProb g₁ x y m hy) (fullSignVal g₁ x y m r) =
      ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Nonempty (ValidSalt x y m) := nonempty_validSalt hy
  simp only [fullSignProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_apply, tsum_eq_single ⟨r, hsalt⟩]
  · simp only [PMF.pure_apply, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply,
      card_validSalt hy]
  · intro a ha
    have hne : fullSignVal g₁ x y m r ≠ fullSignVal g₁ x y m a.val := fun h =>
      ha (Subtype.ext (congrArg FullSig.salt h.symm))
    simp only [PMF.pure_apply, hne, ↓reduceIte, mul_zero]

/-- Every signature in the support of `fullSignProb` passes `fullVerify`. -/
theorem fullVerify_of_mem_support_fullSignProb [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {x y m : ZMod q} (hy : y ≠ 0) {s : FullSig G₁ q}
    (hs : s ∈ (ProbComp.eval (fullSignProb g₁ x y m hy)).support) :
    fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s := by
  obtain ⟨hsalt, hsig⟩ := (mem_support_fullSignProb_iff g₁ hy s).mp hs
  rw [hsig]
  exact fullVerify_fullSignVal pair g₁ g₂ hsalt

/-- Exact distribution invariance under resampling via `resign`. -/
theorem eval_resign_fullSignProb [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) {x y m : ZMod q} (hy : y ≠ 0) :
    ProbComp.eval (do
        let s ← fullSignProb g₁ x y m hy
        resign g₁ x y m hy s) =
      ProbComp.eval (fullSignProb g₁ x y m hy) := by
  rw [ProbComp.eval_bind]
  have hstep : ∀ s ∈ (ProbComp.eval (fullSignProb g₁ x y m hy)).support,
      ProbComp.eval (resign g₁ x y m hy s) = ProbComp.eval (fullSignProb g₁ x y m hy) :=
    fun _ _ => rfl
  exact (Cslib.Probability.PMF.bind_congr_on_support _ _ _ hstep).trans (PMF.bind_const _ _)

end FullBB

section Collisions

variable {q : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Closed-form secret key component `y` recovered from two colliding signatures `(m₁, r₁)` and
`(m₂, r₂)`: `-(m₁ - m₂) * (r₁ - r₂)⁻¹`. -/
@[expose] def recoverY (m₁ r₁ m₂ r₂ : ZMod q) : ZMod q :=
  -(m₁ - m₂) * (r₁ - r₂)⁻¹

/-- **Type-I collision key recovery**: if two full signatures `s₁` (on `m₁`) and `s₂` (on `m₂`)
share the same group element `s₁.sig = s₂.sig` with distinct salts `s₁.salt ≠ s₂.salt`, then
`recoverY m₁ s₁.salt m₂ s₂.salt = y` whenever `pair g₁ g₂ ≠ 0`. -/
theorem recoverY_of_sig_eq [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hz : pair g₁ g₂ ≠ 0) {x y m₁ m₂ : ZMod q}
    {s₁ s₂ : FullSig G₁ q}
    (hv₁ : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m₁ s₁)
    (hv₂ : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m₂ s₂)
    (hsig : s₁.sig = s₂.sig) (hsalt : s₁.salt ≠ s₂.salt) :
    recoverY m₁ s₁.salt m₂ s₂.salt = y := by
  rw [fullVerify, full_pk_comb, map_smul (pair _)] at hv₁ hv₂
  rw [← hsig] at hv₂
  have hsub : ((m₁ - m₂) + y * (s₁.salt - s₂.salt)) • pair s₁.sig g₂ = 0 := by
    have hcoeff : (m₁ - m₂) + y * (s₁.salt - s₂.salt) =
        (x + m₁ + y * s₁.salt) - (x + m₂ + y * s₂.salt) := by ring
    rw [hcoeff, sub_smul, hv₁, hv₂, sub_self]
  have hpair_ne : pair s₁.sig g₂ ≠ 0 := by
    intro hp0
    rw [hp0, smul_zero] at hv₁
    exact hz hv₁.symm
  have hlin : (m₁ - m₂) + y * (s₁.salt - s₂.salt) = 0 :=
    (smul_eq_zero.mp hsub).resolve_right hpair_ne
  have hyr : y * (s₁.salt - s₂.salt) = -(m₁ - m₂) := eq_neg_of_add_eq_zero_right hlin
  have hdiff_ne : s₁.salt - s₂.salt ≠ 0 := sub_ne_zero.mpr hsalt
  calc
    recoverY m₁ s₁.salt m₂ s₂.salt = -(m₁ - m₂) * (s₁.salt - s₂.salt)⁻¹ := rfl
    _ = y * (s₁.salt - s₂.salt) * (s₁.salt - s₂.salt)⁻¹ := by rw [hyr]
    _ = y := mul_inv_cancel_right₀ hdiff_ne y

/-- Any collision `s₁.sig = s₂.sig` between valid signatures on distinct messages `m₁ ≠ m₂` forces
distinct salts `s₁.salt ≠ s₂.salt` and therefore recovers `y`. -/
theorem recoverY_of_sig_eq_distinct_msg [Fact q.Prime]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (hz : pair g₁ g₂ ≠ 0)
    {x y m₁ m₂ : ZMod q} {s₁ s₂ : FullSig G₁ q}
    (hv₁ : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m₁ s₁)
    (hv₂ : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m₂ s₂)
    (hsig : s₁.sig = s₂.sig) (hm : m₁ ≠ m₂) :
    s₁.salt ≠ s₂.salt ∧ recoverY m₁ s₁.salt m₂ s₂.salt = y := by
  have hsalt : s₁.salt ≠ s₂.salt := by
    intro heq
    rw [fullVerify, full_pk_comb, map_smul (pair _)] at hv₁ hv₂
    rw [← hsig, ← heq] at hv₂
    have hdiff : (m₁ - m₂) • pair s₁.sig g₂ = 0 := by
      have hc : m₁ - m₂ = (x + m₁ + y * s₁.salt) - (x + m₂ + y * s₁.salt) := by ring
      rw [hc, sub_smul, hv₁, hv₂, sub_self]
    have hpair_ne : pair s₁.sig g₂ ≠ 0 := by
      intro hp0
      rw [hp0, smul_zero] at hv₁
      exact hz hv₁.symm
    exact hm (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hpair_ne))
  exact ⟨hsalt, recoverY_of_sig_eq pair g₁ g₂ hz hv₁ hv₂ hsig hsalt⟩

/-- **Algebraic exponent-collision / SDH-equation dichotomy**: given any finite set `Q` of
`(m_i, s_i)` pairs and a valid signature `s*` on `m*` not colliding in `(m, r)` with `Q`:
either some `p ∈ Q` collides in exponent `m* + y * s*.salt = p.fst + y * p.snd.salt`,
recovering `y = recoverY m* s*.salt p.fst p.snd.salt`, or `c* = m* + y * s*.salt` lies outside
`Q.image (fun p => p.fst + y * p.snd.salt)` and satisfies `(x + c*) • s*.sig = g₁` with
`s*.sig = (x + c*)⁻¹ • g₁`. -/
theorem sdh_or_keyRecovery_of_forgery [Fact q.Prime]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    (hz : pair g₁ g₂ ≠ 0) (hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0)
    {x y : ZMod q} {Q : Finset (ZMod q × FullSig G₁ q)}
    {mStar : ZMod q} {sStar : FullSig G₁ q}
    (hforged : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) mStar sStar)
    (hfresh : ∀ p ∈ Q, (mStar, sStar.salt) ≠ (p.fst, p.snd.salt)) :
    (∃ p ∈ Q, sStar.salt ≠ p.snd.salt ∧ recoverY mStar sStar.salt p.fst p.snd.salt = y) ∨
      (x + (mStar + y * sStar.salt) ≠ 0 ∧
        (mStar + y * sStar.salt) ∉ Q.image (fun p => p.fst + y * p.snd.salt) ∧
        (x + (mStar + y * sStar.salt)) • sStar.sig = g₁ ∧
        sStar.sig = (x + (mStar + y * sStar.salt))⁻¹ • g₁) := by
  by_cases hcoll : ∃ p ∈ Q, mStar + y * sStar.salt = p.fst + y * p.snd.salt
  · left
    rcases hcoll with ⟨p, hpQ, heq_exp⟩
    have hp_ne := hfresh p hpQ
    have hsalt : sStar.salt ≠ p.snd.salt := by
      intro hrs
      rw [hrs] at heq_exp
      have hm_eq : mStar = p.fst := add_right_cancel heq_exp
      exact hp_ne (Prod.ext hm_eq hrs)
    have hlin : (mStar - p.fst) + y * (sStar.salt - p.snd.salt) = 0 := by
      calc
        (mStar - p.fst) + y * (sStar.salt - p.snd.salt) =
            (mStar + y * sStar.salt) - (p.fst + y * p.snd.salt) := by ring
        _ = 0 := sub_eq_zero.mpr heq_exp
    have hyr : y * (sStar.salt - p.snd.salt) = -(mStar - p.fst) := eq_neg_of_add_eq_zero_right hlin
    have hdiff_ne : sStar.salt - p.snd.salt ≠ 0 := sub_ne_zero.mpr hsalt
    refine ⟨p, hpQ, hsalt, ?_⟩
    calc
      recoverY mStar sStar.salt p.fst p.snd.salt = -(mStar - p.fst) * (sStar.salt - p.snd.salt)⁻¹ :=
        rfl
      _ = y * (sStar.salt - p.snd.salt) * (sStar.salt - p.snd.salt)⁻¹ := by rw [hyr]
      _ = y := mul_inv_cancel_right₀ hdiff_ne y
  · right
    have hne := linear_ne_zero_of_fullVerify pair g₁ g₂ hz hforged
    have hsdh := smul_eq_generator_of_fullVerify pair g₁ g₂ hnondeg hforged
    have huniq := eq_fullSignVal_of_fullVerify pair g₁ g₂ hnondeg hne hforged
    refine ⟨?_, ?_, ?_, ?_⟩
    · rwa [← add_assoc]
    · intro himg
      rcases Finset.mem_image.mp himg with ⟨p, hpQ, hp_eq⟩
      exact hcoll ⟨p, hpQ, hp_eq.symm⟩
    · rwa [← add_assoc]
    · have hsig := congrArg FullSig.sig huniq
      simpa only [fullSignVal, add_assoc] using hsig

end Collisions

end Cslib.Crypto.BonehBoyenSig
