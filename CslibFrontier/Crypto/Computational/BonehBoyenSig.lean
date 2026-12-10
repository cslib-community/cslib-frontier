/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformSubset
import CslibFrontier.Probability.StatisticalDistance.Filter

/-!
# Boneh–Boyen Short Signatures Without Random Oracles

This module formalizes the algebraic and exact-`PMF` core of the Boneh–Boyen short signature
schemes without random oracles (Boneh and Boyen, EUROCRYPT 2004 / J. Cryptology 2008) over
additive prime-order `ZMod q`-modules `G₁`, `G₂`, `GT` equipped with a `ZMod q`-bilinear pairing
`pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` and generators `g₁ : G₁`, `g₂ : G₂`.

## Scope

This module formalizes:
1. The **weak (deterministic) Boneh–Boyen signature** (`weakSign`, `weakSignVal`, `weakVerify`):
   completeness, unique-signature / `1`-SDH witness extraction
   (`smul_eq_generator_of_weakVerify`, `eq_weakSignVal_of_weakVerify`), and impossibility at the
   forbidden message `m = -x` (`not_weakVerify_of_add_eq_zero`).
2. The **full (randomized) Boneh–Boyen signature** (`FullSig`, `fullSign`, `fullSignVal`,
   `fullVerify`): completeness, salt-conditioned uniqueness of `s.sig`, impossibility at
   `x + m + y * r = 0`, exact `PMF` uniformity over the `(q - 1)` valid salts (`card_validSalt`,
   `mem_support_fullSignProb_iff`, `eval_fullSignProb_apply_mem`,
   `fullVerify_of_mem_support_fullSignProb`), the valid-salt hitting bound
   `toOuterMeasure_fullSignProb_salt_mem_le`, and an algebraic exponent-collision / SDH-equation
   dichotomy (`recoverY_of_sig_eq` for `y`-recovery on colliding signatures,
   `retargetSig`/`fullVerify_retargetSig` for retargeting a signature once `y` is known, and
   `sdh_or_keyRecovery_of_forgery` for a fresh SDH equation witness).

The computational `q`-SDH assumption, full Boneh–Boyen simulator / polynomial-quotient
reduction, and word-level polynomial-time security reductions are out of scope. No primary-source
section or theorem locators were checked against a copy of Boneh and Boyen (EUROCRYPT 2004 /
J. Cryptology 2008).

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.weakSignVal`, `Cslib.Crypto.BonehBoyenSig.weakSign`,
  `Cslib.Crypto.BonehBoyenSig.weakVerify`: weak (deterministic) Boneh–Boyen signing and pairing
  verification.
* `Cslib.Crypto.BonehBoyenSig.FullSig`, `Cslib.Crypto.BonehBoyenSig.fullSignVal`,
  `Cslib.Crypto.BonehBoyenSig.fullSign`, `Cslib.Crypto.BonehBoyenSig.fullVerify`: full (salted)
  Boneh–Boyen signatures and pairing verification.
* `Cslib.Crypto.BonehBoyenSig.ValidSalt`, `Cslib.Crypto.BonehBoyenSig.fullSignProb`: valid salts
  `{r : ZMod q // x + m + y * r ≠ 0}` and uniform-salt probabilistic signing.
* `Cslib.Crypto.BonehBoyenSig.recoverY`: secret scalar `y` recovery from two colliding full
  signatures.
* `Cslib.Crypto.BonehBoyenSig.retargetSig`: salt retargeting of a full signature onto another
  message once `y` is known.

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
  `Cslib.Crypto.BonehBoyenSig.nonempty_validSalt`,
  `Cslib.Crypto.BonehBoyenSig.mem_support_fullSignProb_iff`,
  `Cslib.Crypto.BonehBoyenSig.eval_fullSignProb_apply_mem`,
  `Cslib.Crypto.BonehBoyenSig.fullVerify_of_mem_support_fullSignProb`,
  `Cslib.Crypto.BonehBoyenSig.toOuterMeasure_fullSignProb_salt_mem_le`: exact `(q - 1)`-uniformity,
  support soundness, and subset hitting bound of `fullSignProb`.
* `Cslib.Crypto.BonehBoyenSig.closeTo_fullSignProb_uniform`,
  `Cslib.Crypto.BonehBoyenSig.closeTo_fullSignProb_units`: statistical closeness (`CloseTo`) of
  `fullSignProb` to uniform `ZMod q` salt (`q⁻¹`) and uniform `(ZMod q)ˣ` salt (`(q - 1)⁻¹`).
* `Cslib.Crypto.BonehBoyenSig.recoverY_of_sig_eq`,
  `Cslib.Crypto.BonehBoyenSig.fullVerify_retargetSig`,
  `Cslib.Crypto.BonehBoyenSig.sdh_or_keyRecovery_of_forgery`: algebraic `y`-recovery from
  colliding signatures, salt-retargeted verification preservation, and exponent-collision /
  SDH-equation dichotomy.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, Advances in Cryptology —
  EUROCRYPT 2004, Lecture Notes in Computer Science 3027, pp. 56–73, Springer, 2004; expanded
  version *Short Signatures Without Random Oracles and the SDH Assumption in Bilinear Groups*,
  Journal of Cryptology 21(2), pp. 149–177, 2008.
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

instance instDecidableWeakVerify [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ u : G₂) (m : ZMod q) (σ : G₁) :
    Decidable (weakVerify pair g₁ g₂ u m σ) :=
  inferInstanceAs (Decidable (pair σ (u + m • g₂) = pair g₁ g₂))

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

instance instDecidableFullVerify [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ u v : G₂) (m : ZMod q) (s : FullSig G₁ q) :
    Decidable (fullVerify pair g₁ g₂ u v m s) :=
  inferInstanceAs (Decidable (pair s.sig (u + m • g₂ + s.salt • v) = pair g₁ g₂))

private theorem fullVerify_iff_weakVerify (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (x y m : ZMod q) (s : FullSig G₁ q) :
    fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s ↔
      weakVerify pair g₁ g₂ (x • g₂) (m + y * s.salt) s.sig := by
  rw [fullVerify, weakVerify, smul_smul, mul_comm s.salt y, add_assoc (x • g₂), ← add_smul]

/-- Exact full Boneh–Boyen completeness when `x + m + y * r ≠ 0`. -/
theorem fullVerify_fullSignVal [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {x y m r : ZMod q} (hne : x + m + y * r ≠ 0) :
    fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m (fullSignVal g₁ x y m r) :=
  (fullVerify_iff_weakVerify pair g₁ g₂ x y m _).mpr
    (by
      simpa only [fullSignVal, weakSignVal, add_assoc] using
        weakVerify_weakSignVal pair g₁ g₂ (by rwa [← add_assoc]))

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
  rw [add_assoc]
  exact smul_eq_generator_of_weakVerify pair g₁ g₂ hnondeg
    ((fullVerify_iff_weakVerify pair g₁ g₂ x y m s).mp hver)

/-- **Salt-conditioned uniqueness**: under left non-degeneracy, any verifying signature `s` with
`x + m + y * s.salt ≠ 0` equals `fullSignVal g₁ x y m s.salt`. -/
theorem eq_fullSignVal_of_fullVerify [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0)
    {x y m : ZMod q} {s : FullSig G₁ q} (hne : x + m + y * s.salt ≠ 0)
    (hver : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s) :
    s = fullSignVal g₁ x y m s.salt := by
  have hsig := eq_weakSignVal_of_weakVerify pair g₁ g₂ hnondeg (by rwa [← add_assoc])
    ((fullVerify_iff_weakVerify pair g₁ g₂ x y m s).mp hver)
  cases s with
  | mk sig salt =>
    simp only [fullSignVal, weakSignVal, add_assoc] at hsig ⊢
    congr 1

/-- **Forbidden-salt impossibility**: if `x + m + y * s.salt = 0` and `pair g₁ g₂ ≠ 0`, `s` fails
verification. -/
theorem not_fullVerify_of_linear_eq_zero (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) (hz : pair g₁ g₂ ≠ 0) {x y m : ZMod q} {s : FullSig G₁ q}
    (hzero : x + m + y * s.salt = 0) :
    ¬ fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s :=
  fun hver => not_weakVerify_of_add_eq_zero pair g₁ g₂ hz (by rwa [← add_assoc]) s.sig
    ((fullVerify_iff_weakVerify pair g₁ g₂ x y m s).mp hver)

/-! ### Exact `PMF` salt uniformity -/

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

/-- A signature `s` lies in `(ProbComp.eval (fullSignProb g₁ x y m hy)).support` iff `s` is
produced from a valid salt `s.salt`. -/
theorem mem_support_fullSignProb_iff [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) {x y m : ZMod q} (hy : y ≠ 0) (s : FullSig G₁ q) :
    s ∈ (ProbComp.eval (fullSignProb g₁ x y m hy)).support ↔
      x + m + y * s.salt ≠ 0 ∧ s = fullSignVal g₁ x y m s.salt := by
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
  rw [Probability.PMF.bind_apply_eq_of_unique _ (a₀ := ⟨r, hsalt⟩) fun a _ ha =>
    PMF.pure_apply_of_ne _ _ fun h => ha (Subtype.ext (congrArg FullSig.salt h.symm))]
  simp only [PMF.pure_apply_self, mul_one, PMF.uniformOfFintype_apply, card_validSalt hy]

/-- Every signature in the support of `fullSignProb` passes `fullVerify`. -/
theorem fullVerify_of_mem_support_fullSignProb [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    {x y m : ZMod q} (hy : y ≠ 0) {s : FullSig G₁ q}
    (hs : s ∈ (ProbComp.eval (fullSignProb g₁ x y m hy)).support) :
    fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m s := by
  obtain ⟨hsalt, hsig⟩ := (mem_support_fullSignProb_iff g₁ hy s).mp hs
  rw [hsig]
  exact fullVerify_fullSignVal pair g₁ g₂ hsalt

private theorem map_salt_fullSignProb [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) (x y : ZMod q) (hy : y ≠ 0) (m : ZMod q) :
    (ProbComp.eval (fullSignProb g₁ x y m hy)).map FullSig.salt =
      (@PMF.uniformOfFintype (ValidSalt x y m) _ (nonempty_validSalt hy)).map Subtype.val := by
  simp only [fullSignProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, fullSignVal]
  exact PMF.bind_pure_comp Subtype.val _

/-- Valid-salt hitting bound `(B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹` on the event that
`fullSignProb` draws a salt lying in `B : Finset (ZMod q)`. -/
theorem toOuterMeasure_fullSignProb_salt_mem_le [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) (x y : ZMod q) (hy : y ≠ 0) (m : ZMod q)
    (B : Finset (ZMod q)) :
    (ProbComp.eval (fullSignProb g₁ x y m hy)).toOuterMeasure {s | s.salt ∈ B} ≤
      (B.card : ℝ≥0∞) * ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Nonempty (ValidSalt x y m) := nonempty_validSalt hy
  have hpre :
      (ProbComp.eval (fullSignProb g₁ x y m hy)).toOuterMeasure {s | s.salt ∈ B} =
        (@PMF.uniformOfFintype (ValidSalt x y m) _ _).toOuterMeasure
          {r : ValidSalt x y m | r.val ∈ B} := by
    rw [show {s : FullSig G₁ q | s.salt ∈ B} = FullSig.salt ⁻¹' {r : ZMod q | r ∈ B} from rfl,
      ← PMF.toOuterMeasure_map_apply, map_salt_fullSignProb, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hpre, PMF.toOuterMeasure_uniformOfFintype, card_validSalt hy]
  gcongr
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun _ hr => (Finset.mem_filter.mp hr).2)
    (fun _ _ _ _ h => Subtype.ext h)

private theorem eval_fullSignProb_eq_map [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) (x y : ZMod q) (hy : y ≠ 0) (m : ZMod q) :
    ProbComp.eval (fullSignProb g₁ x y m hy) =
      ((@PMF.uniformOfFintype (ValidSalt x y m) _ (nonempty_validSalt hy)).map Subtype.val).map
        (fullSignVal g₁ x y m) := by
  have : Nonempty (ValidSalt x y m) := nonempty_validSalt hy
  simp only [fullSignProb, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_comp, Function.comp_def]
  exact PMF.bind_pure_comp _ _

/-- `fullSignProb` is within statistical distance `q⁻¹` of signing with a uniform salt in
`ZMod q`. -/
theorem closeTo_fullSignProb_uniform [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) {x y : ZMod q} (hy : y ≠ 0) (m : ZMod q) :
    Probability.CloseTo (ProbComp.eval (fullSignProb g₁ x y m hy))
      ((PMF.uniformOfFintype (ZMod q)).map (fullSignVal g₁ x y m))
      ((q : ℝ≥0∞)⁻¹) := by
  have : Nonempty (ValidSalt x y m) := nonempty_validSalt hy
  let E : Set (ZMod q) := {r | x + m + y * r ≠ 0}
  let S : Finset (ZMod q) := Finset.univ.erase (-(x + m) * y⁻¹)
  have hS : S.Nonempty := by
    obtain ⟨r, hr⟩ := nonempty_validSalt hy (x := x) (m := m)
    exact ⟨r, Finset.mem_erase.mpr ⟨(validSalt_iff_ne hy).mp hr, Finset.mem_univ _⟩⟩
  have hE : ∃ r ∈ E, r ∈ (PMF.uniformOfFintype (ZMod q)).support := by
    obtain ⟨r, hr⟩ := nonempty_validSalt hy (x := x) (m := m)
    exact ⟨r, hr, Probability.PMF.mem_support_uniformOfFintype _⟩
  have hfilter : (PMF.uniformOfFintype (ZMod q)).filter E hE =
      (@PMF.uniformOfFintype (ValidSalt x y m) _ _).map Subtype.val := by
    have hmap : (@PMF.uniformOfFintype (ValidSalt x y m) _ _).map Subtype.val =
        PMF.uniformOfFinset S hS := by
      let e : ValidSalt x y m ≃ S :=
        { toFun := fun r => ⟨r.val, Finset.mem_erase.mpr
            ⟨(validSalt_iff_ne hy).mp r.property, Finset.mem_univ _⟩⟩
          invFun := fun r => ⟨r.val, (validSalt_iff_ne hy).mpr (Finset.mem_erase.mp r.property).1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [show (Subtype.val : ValidSalt x y m → ZMod q) = Subtype.val ∘ e from rfl, ← PMF.map_comp,
        Probability.PMF.uniformOfFintype_map_equiv e,
        Probability.PMF.uniformOfFintype_finset_map_val]
    rw [hmap]
    refine Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const hS
      (c := (Fintype.card (ZMod q) : ℝ≥0∞)⁻¹ *
        (∑' a, E.indicator (PMF.uniformOfFintype (ZMod q)) a)⁻¹) fun r => ?_
    have hmem : r ∈ S ↔ r ∈ E := by simp [S, E, validSalt_iff_ne hy]
    by_cases hr : r ∈ S
    · simp [PMF.filter_apply, Set.indicator_apply, PMF.uniformOfFintype_apply, hr, hmem.mp hr]
    · simp [PMF.filter_apply, Set.indicator_apply, PMF.uniformOfFintype_apply, hr, mt hmem.mpr hr]
  have hcompl : (PMF.uniformOfFintype (ZMod q)).toOuterMeasure Eᶜ ≤ (q : ℝ≥0∞)⁻¹ := by
    have hset : Eᶜ = {-(x + m) * y⁻¹} := by
      ext r; simp [E, validSalt_iff_ne hy]
    rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
  have hsalt := (Probability.closeTo_self_filter_of_le (PMF.uniformOfFintype (ZMod q)) E hE
    hcompl).symm
  rw [hfilter] at hsalt
  rw [eval_fullSignProb_eq_map]
  exact hsalt.map (fullSignVal g₁ x y m)

/-- `fullSignProb` is within statistical distance `(q - 1)⁻¹` of signing with a uniform nonzero salt
in `(ZMod q)ˣ`. -/
theorem closeTo_fullSignProb_units [Fact q.Prime] {G₁ : Type} [AddCommGroup G₁]
    [Module (ZMod q) G₁] (g₁ : G₁) {x y : ZMod q} (hy : y ≠ 0) (m : ZMod q) :
    Probability.CloseTo (ProbComp.eval (fullSignProb g₁ x y m hy))
      ((PMF.uniformOfFintype (ZMod q)ˣ).map fun r : (ZMod q)ˣ =>
        fullSignVal g₁ x y m (r : ZMod q))
      (((q - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  have : Nonempty (ValidSalt x y m) := nonempty_validSalt hy
  have hsalt : Probability.CloseTo
      ((@PMF.uniformOfFintype (ValidSalt x y m) _ _).map Subtype.val)
      ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val)
      (((q - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
    refine (Probability.CloseTo.of_le_off_event ({(0 : ZMod q)} : Set (ZMod q)) fun r hr => ?_).mono
      ?_
    · by_cases hmem : r ∈ ((@PMF.uniformOfFintype (ValidSalt x y m) _ _).map Subtype.val).support
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
        have hr0 : v.val ≠ 0 := fun h0 => hr (Set.mem_singleton_iff.mpr h0)
        rw [PMF.map_apply,
          tsum_eq_single v (fun a ha => by
            have hne : v.val ≠ a.val := fun h => ha (Subtype.ext h.symm)
            simp [hne]),
          PMF.map_apply,
          tsum_eq_single (Units.mk0 v.val hr0) (fun a ha => by
            have hne : v.val ≠ (a : ZMod q) := fun h => ha (Units.ext h.symm)
            simp [hne])]
        simp [PMF.uniformOfFintype_apply, card_validSalt hy, Fintype.card_units, ZMod.card]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem]; exact zero_le
    · rw [PMF.toOuterMeasure_apply_singleton]
      by_cases h0 : x + m + y * 0 ≠ 0
      · rw [PMF.map_apply,
          tsum_eq_single (⟨0, h0⟩ : ValidSalt x y m) (fun a ha => by
            have hne : (0 : ZMod q) ≠ a.val := fun h => ha (Subtype.ext h.symm)
            simp [hne])]
        simp [PMF.uniformOfFintype_apply, card_validSalt hy]
      · rw [(PMF.apply_eq_zero_iff _ _).mpr fun hm => by
          obtain ⟨a, -, ha⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
          have hp := a.property
          rw [ha] at hp
          exact h0 hp]
        exact zero_le
  rw [eval_fullSignProb_eq_map,
    show ((PMF.uniformOfFintype (ZMod q)ˣ).map fun r : (ZMod q)ˣ =>
        fullSignVal g₁ x y m (r : ZMod q)) =
      ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val).map (fullSignVal g₁ x y m) by
      rw [PMF.map_comp]; rfl]
  exact hsalt.map (fullSignVal g₁ x y m)

end FullBB

section Collisions

/-- Closed-form secret key component `y` recovered from two colliding signatures `(m₁, r₁)` and
`(m₂, r₂)`: `-(m₁ - m₂) * (r₁ - r₂)⁻¹`. -/
@[expose] def recoverY {q : ℕ} (m₁ r₁ m₂ r₂ : ZMod q) : ZMod q :=
  -(m₁ - m₂) * (r₁ - r₂)⁻¹

/-- Retarget an existing full signature `(m₁, s₁)` onto any target message `mStar` once `y` is
known: `⟨s₁.sig, s₁.salt + y⁻¹ * (m₁ - mStar)⟩`. -/
@[expose] def retargetSig {q : ℕ} {G₁ : Type*} (y m₁ : ZMod q) (s₁ : FullSig G₁ q)
    (mStar : ZMod q) : FullSig G₁ q :=
  ⟨s₁.sig, s₁.salt + y⁻¹ * (m₁ - mStar)⟩

variable {q : ℕ} {G₁ G₂ GT : Type*}
  [AddCommGroup G₁] [Module (ZMod q) G₁]
  [AddCommGroup G₂] [Module (ZMod q) G₂]
  [AddCommGroup GT] [Module (ZMod q) GT]

private theorem recoverY_eq_of_linear_eq {q : ℕ} [Fact q.Prime] {y m₁ r₁ m₂ r₂ : ZMod q}
    (heq : m₁ + y * r₁ = m₂ + y * r₂) (hr : r₁ ≠ r₂) :
    recoverY m₁ r₁ m₂ r₂ = y := by
  have hyr : y * (r₁ - r₂) = -(m₁ - m₂) := by
    have hlin : (m₁ - m₂) + y * (r₁ - r₂) = 0 := by
      calc
        (m₁ - m₂) + y * (r₁ - r₂) = (m₁ + y * r₁) - (m₂ + y * r₂) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    exact eq_neg_of_add_eq_zero_right hlin
  have hdiff_ne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  calc
    recoverY m₁ r₁ m₂ r₂ = -(m₁ - m₂) * (r₁ - r₂)⁻¹ := rfl
    _ = y * (r₁ - r₂) * (r₁ - r₂)⁻¹ := by rw [hyr]
    _ = y := mul_inv_cancel_right₀ hdiff_ne y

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
  rw [fullVerify, smul_smul, mul_comm _ y, ← add_smul, ← add_smul, map_smul (pair _)] at hv₁ hv₂
  rw [← hsig] at hv₂
  have hsub : ((x + m₁ + y * s₁.salt) - (x + m₂ + y * s₂.salt)) • pair s₁.sig g₂ = 0 := by
    rw [sub_smul, hv₁, hv₂, sub_self]
  have hpair_ne : pair s₁.sig g₂ ≠ 0 := by
    intro hp0
    rw [hp0, smul_zero] at hv₁
    exact hz hv₁.symm
  have heq : m₁ + y * s₁.salt = m₂ + y * s₂.salt := by
    have hdiff := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hpair_ne)
    exact add_left_cancel (by simpa only [add_assoc] using hdiff)
  exact recoverY_eq_of_linear_eq heq hsalt

/-- Verification preservation for `retargetSig`: whenever `s₁` verifies on `m₁` and `y ≠ 0`,
`retargetSig y m₁ s₁ mStar` verifies on `mStar`. -/
theorem fullVerify_retargetSig [Fact q.Prime] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) (g₂ : G₂) {x y m₁ mStar : ZMod q} (hy : y ≠ 0) {s₁ : FullSig G₁ q}
    (hv : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) m₁ s₁) :
    fullVerify pair g₁ g₂ (x • g₂) (y • g₂) mStar (retargetSig y m₁ s₁ mStar) := by
  have hlin : x • g₂ + mStar • g₂ + (s₁.salt + y⁻¹ * (m₁ - mStar)) • (y • g₂) =
      x • g₂ + m₁ • g₂ + s₁.salt • (y • g₂) := by
    simp only [smul_smul, ← add_smul]
    congr 1
    calc
      x + mStar + (s₁.salt + y⁻¹ * (m₁ - mStar)) * y
        = x + mStar + s₁.salt * y + (m₁ - mStar) * (y⁻¹ * y) := by ring
      _ = x + mStar + s₁.salt * y + (m₁ - mStar) * 1 := by
          rw [inv_mul_cancel₀ hy]
      _ = x + m₁ + s₁.salt * y := by ring
  rw [fullVerify, retargetSig, hlin]
  exact hv

/-- **Algebraic exponent-collision / SDH-equation dichotomy**: given any finite set `Q` of
`(m_i, r_i)` message-salt pairs and a valid signature `s*` on `m*` with `(m*, s*.salt) ∉ Q`:
either some `p ∈ Q` collides in exponent `m* + y * s*.salt = p.fst + y * p.snd`,
recovering `y = recoverY m* s*.salt p.fst p.snd`, or `c* = m* + y * s*.salt` lies outside
`Q.image (fun p => p.fst + y * p.snd)` and satisfies `(x + c*) • s*.sig = g₁` with
`s*.sig = (x + c*)⁻¹ • g₁`. -/
theorem sdh_or_keyRecovery_of_forgery [Fact q.Prime]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂)
    (hz : pair g₁ g₂ ≠ 0) (hnondeg : ∀ a : G₁, pair a g₂ = 0 → a = 0)
    {x y : ZMod q} {Q : Finset (ZMod q × ZMod q)}
    {mStar : ZMod q} {sStar : FullSig G₁ q}
    (hforged : fullVerify pair g₁ g₂ (x • g₂) (y • g₂) mStar sStar)
    (hfresh : (mStar, sStar.salt) ∉ Q) :
    (∃ p ∈ Q, sStar.salt ≠ p.snd ∧ recoverY mStar sStar.salt p.fst p.snd = y) ∨
      (x + (mStar + y * sStar.salt) ≠ 0 ∧
        (mStar + y * sStar.salt) ∉ Q.image (fun p => p.fst + y * p.snd) ∧
        (x + (mStar + y * sStar.salt)) • sStar.sig = g₁ ∧
        sStar.sig = (x + (mStar + y * sStar.salt))⁻¹ • g₁) := by
  by_cases hcoll : ∃ p ∈ Q, mStar + y * sStar.salt = p.fst + y * p.snd
  · left
    rcases hcoll with ⟨p, hpQ, heq_exp⟩
    have hsalt : sStar.salt ≠ p.snd := by
      intro hrs
      rw [hrs] at heq_exp
      exact hfresh (by simpa only [add_right_cancel heq_exp, hrs] using hpQ)
    exact ⟨p, hpQ, hsalt, recoverY_eq_of_linear_eq heq_exp hsalt⟩
  · right
    have hne : x + mStar + y * sStar.salt ≠ 0 := fun hzero =>
      not_fullVerify_of_linear_eq_zero pair g₁ g₂ hz hzero hforged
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
