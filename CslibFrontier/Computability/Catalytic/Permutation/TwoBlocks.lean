/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Two address blocks in a catalytic permutation program

Group the layers of an oblivious permutation program by which party's input they read.
If the address is read in two blocks, the action on the state set has the form
`A x * B y * C x * D y * E x`. We require the prescribed permutation on **every** state.
The blocks may depend arbitrarily on their own inputs. There is no length bound.

## Main results

* `card_le_of_twoBlocks` bounds the number of distinct rows by `(W - 1)²`
  for width `W` when there is a common zero column. The two possible actions may
  vary with the row.
* `index_twoBlocks` specializes the bound to indexing a Boolean database.
* `index_threeBlocks_of_constant` bounds the fibers of each address block separately.

The argument is original. Two-sided permutation multiplication preserves agreement counts.
Testing differences of permutation matrices against the zero outputs gives a triangular
pairing ordered by inclusion of row supports. Removing one row and column retains all
the information in these differences.
-/

public section

namespace Cslib.Catalytic

open Equiv Finset

variable {S X Y : Type*} [Fintype S]

section
variable [DecidableEq S]

private def diff (p q : Perm S) (a b : S) : ℚ :=
  (if p a = b then 1 else 0) - (if q a = b then 1 else 0)

private lemma diff_col (p q : Perm S) (b : S) : ∑ a, diff p q a b = 0 := by
  simp [diff, sum_sub_distrib, ← Equiv.eq_symm_apply]

private lemma diff_row (p q : Perm S) (a : S) : ∑ b, diff p q a b = 0 := by
  simp [diff, sum_sub_distrib]

private lemma diff_diag (p q : Perm S) (h : p ≠ q) : (∑ a, diff p q a (p a)) ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp (show (⇑p) ≠ (⇑q) from fun e ↦ h (Perm.ext (congrFun e)))
  refine ne_of_gt (sum_pos' (fun b _ ↦ ?_) ⟨a, mem_univ _, ?_⟩)
  · by_cases hb : q b = p b <;> simp [diff, hb]
  · simp [diff, Ne.symm ha]

private lemma agree (b c p q : Perm S) :
    (∑ a, if (b * p * c) a = (b * q * c) a then (1 : ℚ) else 0) =
      ∑ a, if p a = q a then 1 else 0 := by
  simpa only [Perm.mul_apply, Equiv.apply_eq_iff_eq] using
    (Equiv.sum_comp c (fun a ↦ if b (p a) = b (q a) then (1 : ℚ) else 0))

omit [DecidableEq S] in
private lemma restore (p : S) (g : S → ℚ) (hz : ∑ i, g i = 0)
    (h : ∀ i, i ≠ p → g i = 0) (i : S) : g i = 0 := by
  classical
  by_cases hi : i = p
  · rw [hi, ← hz, sum_eq_single p (fun j _ hj ↦ h j hj) (by simp)]
  · exact h i hi

omit [Fintype S] in
private lemma restore_diff [Finite S] [Fintype X] (p : S) (U V : X → Perm S) (g : X → ℚ)
    (h : ∀ a b, a ≠ p → b ≠ p → ∑ x, g x * diff (U x) (V x) a b = 0) (a b : S) :
    ∑ x, g x * diff (U x) (V x) a b = 0 := by
  let _ := Fintype.ofFinite S
  apply restore p (fun i ↦ ∑ x, g x * diff (U x) (V x) i b) _ _ a
  · rw [sum_comm]
    simp [← mul_sum, diff_col]
  · intro i hi
    apply restore p (fun j ↦ ∑ x, g x * diff (U x) (V x) i j) _ (h i · hi) b
    rw [sum_comm]
    simp [← mul_sum, diff_row]

private lemma independent [Finite X] (p : S) (U V : X → Perm S)
    (support : X → Set Y) (hinj : Function.Injective support) (hne : ∀ x, U x ≠ V x)
    (hzero : ∀ x z, ¬ support z ⊆ support x → ∑ a, diff (U z) (V z) a (U x a) = 0) :
    LinearIndependent ℚ (fun x (i : {a // a ≠ p} × {b // b ≠ p}) ↦
      diff (U x) (V x) i.1 i.2) := by
  classical
  let _ := Fintype.ofFinite X
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  by_contra hj
  let s := univ.filter fun i ↦ g i ≠ 0
  obtain ⟨x, hx, hmin⟩ := s.exists_minimalFor support
    ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  have hfull := restore_diff p U V g fun a b ha hb ↦ by
    have he := congrFun hg (⟨a, ha⟩, ⟨b, hb⟩)
    rw [Finset.sum_apply] at he
    exact he
  have hh : ∑ a, ∑ z, g z * diff (U z) (V z) a (U x a) = 0 :=
    sum_eq_zero fun a _ ↦ hfull a _
  rw [sum_comm, sum_eq_single x] at hh
  · rw [← mul_sum] at hh
    exact (mul_ne_zero (mem_filter.mp hx).2 (diff_diag _ _ (hne x))) hh
  · intro z hz hzx
    by_cases hg : g z = 0
    · simp [hg]
    have hn : ¬ support z ⊆ support x := fun h ↦
      hzx (hinj (Set.Subset.antisymm h (hmin (mem_filter.mpr ⟨hz, hg⟩) h)))
    rw [← mul_sum, hzero _ _ hn, mul_zero]
  · simp

end

/-- A two-block permutation factorization of width `W` with a common zero column has
at most `(W - 1)²` distinct Boolean rows, using natural subtraction. Outer data
permutations can be absorbed into the two targets `U` and `V`. -/
theorem card_le_of_twoBlocks [Fintype X] (f : X → Y → Bool) (hinj : Function.Injective f)
    (y₀ : Y) (h₀ : ∀ x, f x y₀ = false) (B D : Y → Perm S) (C U V : X → Perm S)
    (hne : ∀ x, U x ≠ V x)
    (h : ∀ x y, B y * C x * D y = if f x y then V x else U x) :
    Fintype.card X ≤ (Fintype.card S - 1) ^ 2 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl he => simp
  | inr he =>
    obtain ⟨x₀⟩ := he
    have hs : Nonempty S := by
      by_contra! hempty
      exact hne x₀ (Perm.ext fun s ↦ isEmptyElim s)
    obtain ⟨p⟩ := hs
    let support (x : X) := {y | f x y = true}
    have hi : Function.Injective support := by
      intro x z hx
      exact hinj (funext fun y ↦ Bool.eq_iff_iff.mpr (Set.ext_iff.mp hx y))
    have hz : ∀ x z, ¬ support z ⊆ support x → ∑ a, diff (U z) (V z) a (U x a) = 0 := by
      intro x z hxz
      obtain ⟨y, hyz, hyx⟩ := Set.not_subset.mp hxz
      have eq (t : Y) := agree (B t) (D t) (C z) (C x)
      have ha := (eq y₀).trans (eq y).symm
      simp only [h, h₀, show f z y = true from hyz, show f x y = false from
        Bool.eq_false_iff.mpr hyx, Bool.false_eq_true, ↓reduceIte] at ha
      simpa only [diff, sum_sub_distrib] using sub_eq_zero.mpr ha
    simpa only [Module.finrank_pi, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, sq] using
      (independent p U V support hi hne hz).fintype_card_le_finrank

/-- With two address blocks, even arbitrary data permutations before, between and after
them require exponential width for INDEX. The output action need only move one state. -/
theorem index_twoBlocks [Fintype Y] (A C E : (Y → Bool) → Perm S) (B D : Y → Perm S)
    (τ : Perm S) (hτ : τ ≠ 1)
    (h : ∀ x y, A x * B y * C x * D y * E x = if x y then τ else 1) :
    2 ^ (Fintype.card Y - 1) ≤ (Fintype.card S - 1) ^ 2 := by
  classical
  have hs : 1 < Fintype.card S := Fintype.one_lt_card_iff.mpr (by
    obtain ⟨s, h⟩ := Function.ne_iff.mp (show (⇑τ) ≠ (⇑(1 : Perm S)) from
      fun e ↦ hτ (Perm.ext (congrFun e)))
    exact ⟨τ s, s, h⟩)
  cases isEmpty_or_nonempty Y with
  | inl he =>
    rw [Fintype.card_eq_zero, Nat.zero_sub, pow_zero]
    exact Nat.one_le_pow _ _ (by omega)
  | inr he =>
    obtain ⟨y₀⟩ := he
    let f (x : {y // y ≠ y₀} → Bool) (y : Y) := if hy : y ≠ y₀ then x ⟨y, hy⟩ else false
    have hi : Function.Injective f := by
      intro x z hx
      funext y
      simpa [f, y.property] using congrFun hx y.val
    let out (x : Y → Bool) (p : Perm S) := (A x)⁻¹ * p * (E x)⁻¹
    have hne (x : Y → Bool) : out x 1 ≠ out x τ :=
      fun e ↦ hτ (mul_left_cancel (mul_right_cancel e)).symm
    have heq (x : Y → Bool) (y : Y) :
        B y * C x * D y = if x y then out x τ else out x 1 := by
      split <;> rename_i hy <;> unfold out <;>
        rw [eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq] <;>
        simpa [← mul_assoc, hy] using h x y
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq] using
      card_le_of_twoBlocks f hi y₀ (fun x ↦ by simp [f]) B D (C ∘ f)
        (fun x ↦ out (f x) 1) (fun x ↦ out (f x) τ) (fun x ↦ hne (f x))
        (fun x ↦ heq (f x))

/-- In a three-block INDEX program of width `W`, each address block has fibers of size
at most `1 + 2 log₂ (W - 1)`.
On any set `J` of addresses where one of the three permutations is constant, the
program still solves INDEX restricted to `J` but now uses only two address blocks. -/
theorem index_threeBlocks_of_constant {J : Type*} [Fintype J] (e : J ↪ Y)
    (A C E G : (Y → Bool) → Perm S) (B D F : Y → Perm S) (τ : Perm S) (hτ : τ ≠ 1)
    (h : ∀ x y, A x * B y * C x * D y * E x * F y * G x = if x y then τ else 1)
    (p : Perm S)
    (hp : (∀ j, B (e j) = p) ∨ (∀ j, D (e j) = p) ∨ (∀ j, F (e j) = p)) :
    2 ^ (Fintype.card J - 1) ≤ (Fintype.card S - 1) ^ 2 := by
  classical
  let db (x : J → Bool) := Function.extend e x (fun _ ↦ false)
  have he (x : J → Bool) (j : J) :
      A (db x) * B (e j) * C (db x) * D (e j) * E (db x) * F (e j) * G (db x) =
        if x j then τ else 1 := by
    rw [h, show db x (e j) = x j from e.injective.extend_apply _ _ _]
  rcases hp with hb | hd | hf
  · apply index_twoBlocks (fun x ↦ A (db x) * p * C (db x)) (E ∘ db) (G ∘ db)
      (D ∘ e) (F ∘ e) τ hτ
    intro x j
    simpa only [hb, Function.comp_apply] using he x j
  · apply index_twoBlocks (A ∘ db) (fun x ↦ C (db x) * p * E (db x)) (G ∘ db)
      (B ∘ e) (F ∘ e) τ hτ
    intro x j
    simpa only [hd, Function.comp_apply, mul_assoc] using he x j
  · apply index_twoBlocks (A ∘ db) (C ∘ db) (fun x ↦ E (db x) * p * G (db x))
      (B ∘ e) (D ∘ e) τ hτ
    intro x j
    simpa only [hf, Function.comp_apply, mul_assoc] using he x j

end Cslib.Catalytic
