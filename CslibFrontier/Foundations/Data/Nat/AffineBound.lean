/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Affine bounds on natural-number functions

Resource classes such as `DTIME` and `DSPACE` allow bounds `c₁ * t n + c₂` for some constants, so
a bound of the shape `t₁ n ≤ C * t₂ n + C` for all `n` puts the class of `t₁` inside the class of
`t₂`. This file proves the two facts that produce such bounds:

* a bound that holds for all but finitely many arguments holds everywhere up to an additive
  constant (`Nat.exists_le_add_of_eventually_le`), hence in the affine shape
  (`Nat.exists_le_mul_add_of_eventually_le`);
* an affine function of an affinely bounded quantity is affinely bounded
  (`Nat.mul_add_le_mul_add_of_le_mul_add`), which absorbs the constants of the bound into the
  constants of a class.

It also records the affine bound `(n + 1) ^ k ≤ 2 ^ k * n ^ k + 2 ^ k`
(`Nat.add_one_pow_le_two_pow_mul_add`), the case `c = 1` of `Nat.mul_add_one_pow_le_two_pow` in the
shape `C * g n + C`, which makes polynomial bounds in `n + 1` and in `n` interchangeable in such
classes.

## Main results

* `Nat.exists_le_add_of_eventually_le`: `(∀ᶠ n in atTop, f n ≤ g n) → ∃ C, ∀ n, f n ≤ g n + C`.
* `Nat.exists_le_mul_add_of_eventually_le`:
  `(∀ᶠ n in atTop, f n ≤ g n) → ∃ C, ∀ n, f n ≤ C * g n + C`.
* `Nat.mul_add_le_mul_add_of_le_mul_add`:
  `a ≤ c * b + d → c₁ * a + c₂ ≤ c₁ * c * b + (c₁ * d + c₂)`.
* `Nat.add_one_pow_le_two_pow_mul_add`: `(n + 1) ^ k ≤ 2 ^ k * n ^ k + 2 ^ k`.
* `Nat.le_affine_sqrt_of_sq_le`: `x ^ 2 ≤ C * (y + 1) → x ≤ (C + 1) * Nat.sqrt y + (C + 1)`.
* `Nat.affineClass`, `Nat.affineClass_mono_of_le_mul_add`, `Nat.affineClass_mono`,
  `Nat.affineClass_mono_of_eventually_le`: affine `O(t)` closure of a bound-monotone family.
-/

public section

open Filter

namespace Nat

/-- A bound that holds for all but finitely many arguments holds everywhere up to an additive
constant: the largest of the finitely many other values. -/
theorem exists_le_add_of_eventually_le {f g : ℕ → ℕ} (h : ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ C, ∀ n, f n ≤ g n + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨(Finset.range N).sup f, fun n => ?_⟩
  rcases le_or_gt N n with hn | hn
  · exact (hN n hn).trans (Nat.le_add_right _ _)
  · exact (Finset.le_sup (Finset.mem_range.mpr hn)).trans (Nat.le_add_left _ _)

/-- A bound that holds for all but finitely many arguments gives an affine bound `C * g n + C`
everywhere. -/
theorem exists_le_mul_add_of_eventually_le {f g : ℕ → ℕ} (h : ∀ᶠ n in atTop, f n ≤ g n) :
    ∃ C, ∀ n, f n ≤ C * g n + C := by
  obtain ⟨C, hC⟩ := exists_le_add_of_eventually_le h
  refine ⟨C + 1, fun n => ?_⟩
  have := Nat.le_mul_of_pos_left (g n) (Nat.add_one_pos C)
  have := hC n
  omega

/-- An affine function of an affinely bounded quantity is affinely bounded: a bound
`a ≤ c * b + d` turns `c₁ * a + c₂` into `c₁ * c * b + (c₁ * d + c₂)`. -/
theorem mul_add_le_mul_add_of_le_mul_add {a b c d : ℕ} (h : a ≤ c * b + d) (c₁ c₂ : ℕ) :
    c₁ * a + c₂ ≤ c₁ * c * b + (c₁ * d + c₂) := by
  have := Nat.mul_le_mul_left c₁ h
  rw [Nat.mul_add, ← Nat.mul_assoc] at this
  omega

/-- Shifting the base of a power by one costs a constant factor and summand:
`(n + 1) ^ k ≤ 2 ^ k * n ^ k + 2 ^ k`, the shape `C * g n + C` of
`Nat.mul_add_one_pow_le_two_pow 1 k n`. -/
theorem add_one_pow_le_two_pow_mul_add (k n : ℕ) : (n + 1) ^ k ≤ 2 ^ k * n ^ k + 2 ^ k := by
  have h := Nat.mul_add_one_pow_le_two_pow 1 k n
  simp only [Nat.one_mul] at h
  have := Nat.one_le_two_pow (n := k)
  omega

/-- An `x ^ 2 ≤ C * (y + 1)` bound implies `x ≤ (C + 1) * Nat.sqrt y + (C + 1)`. -/
theorem le_affine_sqrt_of_sq_le {x y C : ℕ} (h : x ^ 2 ≤ C * (y + 1)) :
    x ≤ (C + 1) * Nat.sqrt y + (C + 1) := by
  have hC : C ≤ (C + 1) * (C + 1) := by
    have := Nat.le_mul_self (C + 1)
    omega
  have hy : y + 1 ≤ (Nat.sqrt y + 1) * (Nat.sqrt y + 1) := Nat.lt_succ_sqrt y
  have hsq : x * x ≤ ((C + 1) * (Nat.sqrt y + 1)) * ((C + 1) * (Nat.sqrt y + 1)) := by
    calc x * x = x ^ 2 := (Nat.pow_two x).symm
      _ ≤ C * (y + 1) := h
      _ ≤ ((C + 1) * (C + 1)) * ((Nat.sqrt y + 1) * (Nat.sqrt y + 1)) := Nat.mul_le_mul hC hy
      _ = ((C + 1) * (Nat.sqrt y + 1)) * ((C + 1) * (Nat.sqrt y + 1)) := by ac_rfl
  have hx : x ≤ (C + 1) * (Nat.sqrt y + 1) := by
    by_contra hgt
    have hlt : (C + 1) * (Nat.sqrt y + 1) < x := Nat.lt_of_not_ge hgt
    have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
    omega
  rw [Nat.mul_add, Nat.mul_one] at hx
  exact hx

/-- The affine `O(t)` closure of a bound-indexed family of sets `F : (ℕ → ℕ) → Set β`:
elements lying in `F (fun n => c₁ * t n + c₂)` for some constants `c₁ c₂ : ℕ`. -/
abbrev affineClass {β : Type*} (F : (ℕ → ℕ) → Set β) (t : ℕ → ℕ) : Set β :=
  {x | ∃ c₁ c₂ : ℕ, x ∈ F fun n => c₁ * t n + c₂}

/-- An affine-closed class of a bound-monotone family absorbs constant factors: a bound
`t₁ n ≤ C * t₂ n + C` puts `affineClass F t₁` inside `affineClass F t₂`. -/
theorem affineClass_mono_of_le_mul_add {β : Type*} {F : (ℕ → ℕ) → Set β}
    (hmono : ∀ {f g : ℕ → ℕ}, (∀ n, f n ≤ g n) → F f ⊆ F g)
    {t₁ t₂ : ℕ → ℕ} {C : ℕ} (h : ∀ n, t₁ n ≤ C * t₂ n + C) :
    affineClass F t₁ ⊆ affineClass F t₂ := by
  rintro x ⟨c₁, c₂, hx⟩
  exact ⟨c₁ * C, c₁ * C + c₂,
    hmono (fun n => mul_add_le_mul_add_of_le_mul_add (h n) c₁ c₂) hx⟩

/-- An affine-closed class of a bound-monotone family is monotone in the bound. -/
theorem affineClass_mono {β : Type*} {F : (ℕ → ℕ) → Set β}
    (hmono : ∀ {f g : ℕ → ℕ}, (∀ n, f n ≤ g n) → F f ⊆ F g)
    {t₁ t₂ : ℕ → ℕ} (h : ∀ n, t₁ n ≤ t₂ n) :
    affineClass F t₁ ⊆ affineClass F t₂ :=
  affineClass_mono_of_le_mul_add hmono (C := 1) fun n => by have := h n; omega

/-- An affine-closed class of a bound-monotone family depends on the bound only eventually:
finitely many exceptions are absorbed by the additive constant. -/
theorem affineClass_mono_of_eventually_le {β : Type*} {F : (ℕ → ℕ) → Set β}
    (hmono : ∀ {f g : ℕ → ℕ}, (∀ n, f n ≤ g n) → F f ⊆ F g)
    {t₁ t₂ : ℕ → ℕ} (h : ∀ᶠ n in atTop, t₁ n ≤ t₂ n) :
    affineClass F t₁ ⊆ affineClass F t₂ :=
  let ⟨_, hC⟩ := exists_le_mul_add_of_eventually_le h
  affineClass_mono_of_le_mul_add hmono hC

end Nat
