/-
Copyright (c) 2026 Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.BooleanAnalysis.AffineDegree
import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
import CslibFrontier.Foundations.Combinatorics.AffineDisperser.ZModTwoSubspace

set_option linter.privateModule false

/-!
# Tests: multiplying by an affine function raises the degree

An instance of Lemma 5.2 of [ImpagliazzoPudlakSgall1999] on three coordinates, and a failure of
its conclusion on two coordinates, where `2 * deg r < n` does not hold: `(1 - x₀ - x₁)(x₀ - x₁)`
vanishes on the cube although `x₀ - x₁` has degree one.
-/

namespace CslibFrontierTests.AffineDegree

open Finset Cslib.BitString

/-- `x₀ - x₁` on the cube. -/
noncomputable def diff : (Fin 2 → Bool) → ℚ := fun x => bitVal ℚ (x 0) - bitVal ℚ (x 1)

/-- `x₀` on the three-dimensional cube. -/
noncomputable def firstBit : (Fin 3 → Bool) → ℚ := fun x => bitVal ℚ (x 0)

theorem firstBit_ne_zero : firstBit ≠ 0 := fun h => by
  have := congrFun h fun _ => true
  simp only [firstBit, bitVal_true, Pi.zero_apply, one_ne_zero] at this

theorem totalDegree_bit0 : totalDegree firstBit = 1 := by
  refine le_antisymm (totalDegree_le_of_mem_lowDegree (bitVal_mem_lowDegree 0)) ?_
  by_contra h
  have h0 : firstBit ∈ lowDegree ℚ (Fin 3) 0 := totalDegree_le_iff_mem_lowDegree.1 (by omega)
  have := subsetMobius_eq_zero_of_mem_lowDegree h0 (S := {0}) (by simp)
  rw [subsetMobius, show ({0} : Finset (Fin 3)).powerset = {∅, {0}} by decide] at this
  simp [firstBit] at this

/-- **An instance of the lemma**: on three coordinates, `(3/2 - x₀ - x₁ - x₂) · x₀` has degree
two. -/
example :
    totalDegree ((fun x : Fin 3 → Bool => 3 / 2 - ∑ i, 1 * bitVal ℚ (x i)) * firstBit) = 2 := by
  rw [totalDegree_affine_mul (fun _ => one_ne_zero) (3 / 2)
    (fun j hj _ => Nat.cast_ne_zero.2 (by omega)) firstBit_ne_zero (by rw [totalDegree_bit0]; simp),
    totalDegree_bit0]

theorem diff_ne_zero : diff ≠ 0 := fun h => by
  have := congrFun h ![true, false]
  simp only [diff, Matrix.cons_val_zero, Matrix.cons_val_one, bitVal_true, bitVal_false,
    sub_zero, Pi.zero_apply, one_ne_zero] at this

/-- **The bound `2 * deg r < n` is needed**: `(1 - x₀ - x₁)(x₀ - x₁)` vanishes on the cube, so
multiplying the degree-one function `x₀ - x₁` on two coordinates by an affine function with
nonzero coefficients does not raise its degree. -/
example : (fun x : Fin 2 → Bool => 1 - ∑ i, 1 * bitVal ℚ (x i)) * diff = 0 ∧ diff ≠ 0 := by
  refine ⟨funext fun x => ?_, diff_ne_zero⟩
  simp only [Pi.mul_apply, Pi.zero_apply, Fin.sum_univ_two, one_mul, diff]
  cases x 0 <;> cases x 1 <;> norm_num

end CslibFrontierTests.AffineDegree

/-! ## Consolidated tests from `BooleanAnalysis/SubsetZeta.lean` -/

/-!
# Tests for the subset zeta transform and Yates's passes

Concrete instances of `CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta`:

* kernel-computed zeta and Möbius transforms on the subsets of `Fin 2`, and their inversion;
* Yates's passes compared with the zeta transform, including a list with a repeated coordinate,
  for which the closed form `yatesTransform_apply` (which assumes `l.Nodup`) fails;
* the reversed passes with coefficient `-1` undoing the passes with coefficient `1`.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.SubsetZeta

open Cslib.BitString Finset

/-- The weight function `S ↦ #S ^ 2` on the subsets of `Fin 2`. -/
def w (S : Finset (Fin 2)) : ℤ := (#S : ℤ) ^ 2

/-- `∑_{T ⊆ {0, 1}} #T ^ 2 = 0 + 1 + 1 + 4`, computed by the kernel. -/
example : subsetZeta w {0, 1} = 6 := by decide +kernel

/-- The Möbius transform of the zeta transform, computed by the kernel. -/
example : subsetMobius (subsetZeta w) {0, 1} = 4 := by decide +kernel

/-- ... agrees with `subsetMobius_subsetZeta`. -/
example : subsetMobius (subsetZeta w) {0, 1} = w {0, 1} := by rw [subsetMobius_subsetZeta]

/-- The zeta transform of the Möbius transform, computed by the kernel. -/
example : subsetZeta (subsetMobius w) {0, 1} = 4 := by decide +kernel

/-- Yates's passes in coordinates `0, 1` compute the zeta transform at `{0, 1}`. -/
example : yatesTransform (1 : ℕ) [0, 1] w {0, 1} = 6 := by decide +kernel

/-- ... as `yatesTransform_one_apply` predicts. -/
example : yatesTransform (1 : ℕ) [0, 1] w {0, 1} = subsetZeta w {0, 1} :=
  yatesTransform_one_apply (by decide) w (by decide)

/-- With coefficient `-1` the passes compute the Möbius transform: `4 - 1 - 1 + 0`. -/
example : yatesTransform (-1 : ℤ) [1, 0] w {0, 1} = subsetMobius w {0, 1} :=
  yatesTransform_neg_one_apply (by decide) w (by decide)

example : subsetMobius w {0, 1} = 2 := by decide +kernel

/-- The indicator of the empty set. -/
def e (S : Finset (Fin 1)) : ℕ := if S = ∅ then 1 else 0

/-- Edge case: repeating a coordinate double-counts. With the list `[0, 0]` the value at `{0}`
is `2`, while the zeta transform is `1`; `yatesTransform_apply` assumes a duplicate-free list. -/
example : yatesTransform (1 : ℕ) [0, 0] e {0} = 2 ∧ subsetZeta e {0} = 1 := by decide +kernel

/-- The reversed passes with the negated coefficient restore the input. -/
example : yatesTransform (-1 : ℤ) [1, 0] (yatesTransform (1 : ℤ) [0, 1] w) = w := by
  rw [show ([1, 0] : List (Fin 2)) = [0, 1].reverse from rfl, yatesTransform_neg_reverse]

end CslibFrontierTests.Foundations.BooleanAnalysis.SubsetZeta

/-! ## Consolidated tests from `Combinatorics/AffineDisperser/ZModTwoSubspace.lean` -/

/-!
# Ordinary-Import Tests for the `ZMod 2` Affine-Subspace Characterization

Exercises `Cslib.BitString.isAffineDisperser_iff_forall_affineSubspace_zmod2` on the affine line
`Fin 1 → ZMod 2` (`n = 1, d = 1`), where the coordinate projection separates the two points and
a constant function does not.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.AffineDisperser.ZModTwoSubspace

open Cslib Cslib.BitString

/-- On the affine line `Fin 1 → ZMod 2`, the identity bit `x ↦ x 0` is a `1`-dimensional affine
disperser via `isAffineDisperser_iff_forall_affineSubspace_zmod2`. -/
example : IsAffineDisperser (fun x : BitString 1 ↦ x 0) 1 := by
  rw [isAffineDisperser_iff_forall_affineSubspace_zmod2]
  intro A _ hdim
  have htop : A.direction = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hdim, Module.finrank_fin_fun])
  have hmem : ∀ v : Fin 1 → ZMod 2, v ∈ A := by
    intro v
    obtain ⟨c, hc⟩ := ‹(A : Set (Fin 1 → ZMod 2)).Nonempty›
    have hv : v - c ∈ A.direction := by rw [htop]; trivial
    simpa [vsub_eq_sub, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hv hc
  refine ⟨fun _ ↦ 0, hmem _, fun _ ↦ 1, hmem _, ?_⟩
  decide

/-- A constant Boolean function is not a `1`-dimensional affine disperser on `BitString 1`,
witnessed via `isAffineDisperser_iff_forall_affineSubspace_zmod2`. -/
example : ¬ IsAffineDisperser (fun _ : BitString 1 ↦ false) 1 := by
  rw [isAffineDisperser_iff_forall_affineSubspace_zmod2]
  push Not
  refine ⟨⊤, ⟨0, trivial⟩, ?_, fun u _ v _ ↦ rfl⟩
  rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

end CslibFrontierTests.Foundations.Combinatorics.AffineDisperser.ZModTwoSubspace
