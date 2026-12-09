/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Data.Fintype.Pi

/-!
# Coordinate-set bit toggling, isolated inputs, and cube update sums

Pointwise Boolean-vector toggling over an arbitrary decidable coordinate type `ι`, together with
pivotal-coordinate existence for nonconstant Boolean functions, the finset of isolated points of a
Boolean function, and invariance/pairing identities for sums and expectations over the Boolean cube
`ι → Bool`.

On `Fin n`, `Cslib.BitString.toggleOn` is definitionally equal to `Cslib.BitString.flipBlock`.

## Main definitions

* `Cslib.BitString.toggleOn`: toggle every coordinate of a Boolean vector lying in a finite set.
* `Cslib.BitString.isolatedPoints`: the `Finset` of inputs `x` with `g x = b` whose single-bit
  neighbors all evaluate to `!b`.

## Main results

* `Cslib.BitString.toggleOn_apply`, `Cslib.BitString.toggleOn_apply_of_mem`,
  `Cslib.BitString.toggleOn_apply_of_notMem`, `Cslib.BitString.toggleOn_empty`,
  `Cslib.BitString.toggleOn_singleton`, `Cslib.BitString.toggleOn_toggleOn`,
  `Cslib.BitString.toggleOn_involutive`, `Cslib.BitString.toggleOn_insert`,
  `Cslib.BitString.toggleOn_filter_ne`: algebraic properties of coordinate-set toggling.
* `Cslib.BitString.exists_pivotal_update_of_nonconstant`: every nonconstant Boolean function on a
  finite coordinate type has a pivotal single-coordinate flip.
* `Cslib.BitString.apply_update_false_eq_true_iff_flip`, `Cslib.BitString.update_flip_injective`:
  single-coordinate update characterizations.
* `Cslib.BitString.mem_isolatedPoints`, `Cslib.BitString.isolatedPoints_not`: membership and
  negation identities for isolated points.
* `Cslib.BitString.sum_update_flip`, `Cslib.BitString.expect_update_flip`,
  `Cslib.BitString.sum_update_false_add_true`: Boolean-cube sum and expectation identities under
  single-coordinate updates.
-/

@[expose] public section

namespace Cslib.BitString

/-! ### Coordinate-set bit toggling -/

section ToggleOn

variable {ι : Type*} [DecidableEq ι] {T U : Finset ι} {x : ι → Bool} {i : ι}

/-- Toggle every coordinate of `x` belonging to the finite set `T`. -/
def toggleOn (T : Finset ι) (x : ι → Bool) : ι → Bool :=
  fun j => if j ∈ T then !x j else x j

/-- Coordinatewise evaluation formula for `toggleOn`. -/
theorem toggleOn_apply (T : Finset ι) (x : ι → Bool) (i : ι) :
    toggleOn T x i = if i ∈ T then !x i else x i :=
  rfl

/-- Evaluating `toggleOn T x` at a coordinate in `T` negates `x i`. -/
theorem toggleOn_apply_of_mem (h : i ∈ T) : toggleOn T x i = !x i := by
  simp [toggleOn, h]

/-- Evaluating `toggleOn T x` at a coordinate outside `T` leaves `x i` unchanged. -/
theorem toggleOn_apply_of_notMem (h : i ∉ T) : toggleOn T x i = x i := by
  simp [toggleOn, h]

/-- Toggling the empty coordinate set leaves `x` unchanged. -/
@[simp] theorem toggleOn_empty (x : ι → Bool) : toggleOn ∅ x = x := by
  funext j
  simp [toggleOn]

/-- Toggling a singleton `{i}` updates coordinate `i` to `!x i`. -/
theorem toggleOn_singleton (i : ι) (x : ι → Bool) :
    toggleOn {i} x = Function.update x i (!x i) := by
  funext j
  by_cases h : j = i <;> simp [toggleOn, h]

/-- Toggling `T` and `U` agrees at coordinate `i` when `i ∈ T ↔ i ∈ U`. -/
theorem toggleOn_apply_eq_of_iff (h : i ∈ T ↔ i ∈ U) :
    toggleOn T x i = toggleOn U x i := by
  simp [toggleOn, h]

/-- Toggling the same coordinate set twice restores the original vector. -/
@[simp] theorem toggleOn_toggleOn (T : Finset ι) (x : ι → Bool) :
    toggleOn T (toggleOn T x) = x := by
  funext j
  by_cases h : j ∈ T <;> simp [toggleOn, h]

/-- For any fixed finite coordinate set `T`, `toggleOn T` is an involution. -/
theorem toggleOn_involutive (T : Finset ι) : Function.Involutive (toggleOn T) :=
  toggleOn_toggleOn T

/-- Evaluating `toggleOn {i} x` at `i` negates `x i`. -/
@[simp] theorem toggleOn_singleton_self (i : ι) (x : ι → Bool) :
    toggleOn {i} x i = !x i := by
  simp [toggleOn]

/-- Evaluating `toggleOn {i} x` at any coordinate `j ≠ i` yields `x j`. -/
theorem toggleOn_singleton_of_ne {i j : ι} (h : j ≠ i) (x : ι → Bool) :
    toggleOn {i} x j = x j := by
  simp [toggleOn, h]

/-- Inserting a fresh coordinate `i ∉ T` factors toggling `insert i T` into toggling `T`
then `{i}`. -/
theorem toggleOn_insert {x : ι → Bool} {i : ι} {T : Finset ι} (hi : i ∉ T) :
    toggleOn (insert i T) x = toggleOn {i} (toggleOn T x) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [toggleOn, hi]
  · by_cases hjT : j ∈ T <;> simp [toggleOn, hji, hjT]

/-- Toggling `T` on the all-`false` vector gives the Boolean indicator of `T`. -/
@[simp] theorem toggleOn_false (T : Finset ι) (i : ι) :
    toggleOn T (fun _ => false) i = decide (i ∈ T) := by
  by_cases h : i ∈ T <;> simp [toggleOn, h]

/-- Toggling `x` on the coordinates where `x` and `y` disagree produces `y`. -/
@[simp] theorem toggleOn_filter_ne [Fintype ι] (x y : ι → Bool) :
    toggleOn (Finset.univ.filter fun i => x i ≠ y i) x = y := by
  funext j
  cases hx : x j <;> cases hy : y j <;> simp [toggleOn, hx, hy]

end ToggleOn

/-! ### Pivotal coordinates and single-update injectivity -/

section SingleUpdate

variable {ι : Type*} [DecidableEq ι]

/-- Any nonconstant Boolean function on a finite coordinate type has a pivotal single-bit flip. -/
theorem exists_pivotal_update_of_nonconstant [Finite ι] {f : (ι → Bool) → Bool}
    (hc : ∃ x y, f x ≠ f y) :
    ∃ x i, f (Function.update x i (!x i)) ≠ f x := by
  cases nonempty_fintype ι
  by_contra h
  push Not at h
  have htoggle : ∀ T : Finset ι, ∀ z : ι → Bool, f (toggleOn T z) = f z := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro z; simp
    | @insert i T hi ih =>
      intro z
      rw [toggleOn_insert hi, toggleOn_singleton, h (toggleOn T z) i, ih z]
  rcases hc with ⟨x, y, hxy⟩
  apply hxy
  rw [← toggleOn_filter_ne x y, htoggle]

/-- Fixing coordinate `i` to `false` and `true` gives the same value iff flipping coordinate `i`
preserves the value at `x`. -/
theorem apply_update_false_eq_true_iff_flip {α : Type*} (f : (ι → Bool) → α)
    (i : ι) (x : ι → Bool) :
    f (Function.update x i false) = f (Function.update x i true) ↔
      f (Function.update x i (!x i)) = f x := by
  cases hx : x i
  · have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
    simp [hupd, eq_comm]
  · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
    simp [hupd]

/-- Flipping distinct coordinates of `x` yields distinct Boolean vectors. -/
theorem update_flip_injective (x : ι → Bool) :
    Function.Injective fun i => Function.update x i (!x i) := by
  intro i j hij
  by_contra hne
  have h := congrFun hij i
  simp [Function.update_of_ne hne] at h

end SingleUpdate

/-! ### Isolated points of a Boolean function -/

section IsolatedPoints

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {g : (ι → Bool) → Bool} {b : Bool} {x : ι → Bool}

/-- The `Finset` of inputs `x` with `g x = b` whose every single-bit neighbor evaluates to `!b`. -/
def isolatedPoints (g : (ι → Bool) → Bool) (b : Bool) : Finset (ι → Bool) :=
  Finset.univ.filter fun x => g x = b ∧ ∀ i, g (Function.update x i (!x i)) = !b

/-- Membership characterization for `isolatedPoints`. -/
@[simp] theorem mem_isolatedPoints :
    x ∈ isolatedPoints g b ↔ g x = b ∧ ∀ i, g (Function.update x i (!x i)) = !b := by
  simp [isolatedPoints]

/-- The `b`-valued isolated points of `!g` coincide with the `(!b)`-valued isolated points of
`g`. -/
theorem isolatedPoints_not (g : (ι → Bool) → Bool) (b : Bool) :
    isolatedPoints (fun x => !g x) b = isolatedPoints g (!b) := by
  ext x
  simp [Bool.not_eq_eq_eq_not]

end IsolatedPoints

/-! ### Cube sums and expectations under coordinate updates -/

section CubeSums

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Summing over the Boolean cube is invariant under flipping coordinate `i`. -/
theorem sum_update_flip {M : Type*} [AddCommMonoid M] (i : ι) (F : (ι → Bool) → M) :
    ∑ x, F (Function.update x i (!x i)) = ∑ x, F x := by
  have hinv : Function.Involutive fun x : ι → Bool => Function.update x i (!x i) := fun x => by
    simp [Function.update_idem]
  exact Fintype.sum_equiv hinv.toPerm (fun x => F (Function.update x i (!x i))) F fun _ => rfl

/-- Averaging over the Boolean cube is invariant under flipping coordinate `i`. -/
theorem expect_update_flip {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (i : ι) (F : (ι → Bool) → M) :
    𝔼 x, F (Function.update x i (!x i)) = 𝔼 x, F x := by
  simp only [Finset.expect, sum_update_flip]

/-- Summing `φ (update x i false) + φ (update x i true)` over the Boolean cube doubles the sum of
`φ`. -/
theorem sum_update_false_add_true {M : Type*} [AddCommMonoid M] (i : ι) (φ : (ι → Bool) → M) :
    ∑ x, (φ (Function.update x i false) + φ (Function.update x i true)) =
      ∑ x, φ x + ∑ x, φ x := by
  have hpair : ∀ x : ι → Bool,
      φ (Function.update x i false) + φ (Function.update x i true) =
        φ x + φ (Function.update x i (!x i)) := by
    intro x
    cases hx : x i
    · have hupd : Function.update x i false = x := Function.update_eq_self_iff.mpr hx.symm
      rw [hupd]; rfl
    · have hupd : Function.update x i true = x := Function.update_eq_self_iff.mpr hx.symm
      rw [hupd, add_comm]; rfl
  simp_rw [hpair, Finset.sum_add_distrib, sum_update_flip]

end CubeSums

end Cslib.BitString
