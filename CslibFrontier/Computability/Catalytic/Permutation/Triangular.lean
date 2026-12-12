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
import CslibFrontier.Computability.Catalytic.Permutation.Orbit
import Mathlib.Data.Fintype.Option

/-!
# Triangular submatrices force width with two address blocks

Consider permutations of the form `A x * B y * C x * D y * E x` on a finite state set.
On false inputs the product must fix every state. On true inputs it must move every
state, but the permutation may vary with both inputs.

## Main results

* `triangular_twoBlocks` bounds width in terms of a triangular submatrix with
  one additional zero row and column.
* `equality_twoBlocks` gives an exponential lower bound in the number of labels.

These original bounds use the blank row and column to reduce to a problem about
commuting permutations.
-/

public section

namespace Cslib.Catalytic

open Equiv

variable {S X Y I L : Type*} [Fintype S] [Nonempty S]

/-- The diagonal entries are true, all entries strictly above them are false, and
the extra row and column are false throughout this submatrix, including their corner.
There is no constraint below the diagonal. -/
theorem triangular_twoBlocks [Fintype I] [LinearOrder I] (f : X → Y → Bool)
    (A C E : X → Perm S) (B D : Y → Perm S)
    (h : ∀ x y s, (A x * B y * C x * D y * E x) s = s ↔ f x y = false)
    (a : I → X) (b : I → Y) (x₀ : X) (y₀ : Y)
    (hcorner : f x₀ y₀ = false) (hrow : ∀ j, f x₀ (b j) = false)
    (hcol : ∀ i, f (a i) y₀ = false)
    (hoff : ∀ i j, i < j → f (a i) (b j) = false)
    (hdiag : ∀ i, f (a i) (b i) = true) :
    2 ^ Fintype.card I ≤ Fintype.card S ^ 2 := by
  have compare (x : X) (hx : f x y₀ = false) (y : Y) (s : S) :
      B y (C x (D y s)) = B y₀ (C x (D y₀ s)) ↔ f x y = false := by
    obtain ⟨t, rfl⟩ := (E x).surjective s
    have w : (A x * B y * C x * D y * E x) t =
        (A x * B y₀ * C x * D y₀ * E x) t ↔ f x y = false := by
      rw [(h x y₀ t).mpr hx, h]
    simpa only [Perm.mul_apply, Equiv.apply_eq_iff_eq] using w
  let P (i : I) := C (a i) * (C x₀)⁻¹
  let Q (j : I) := (B y₀)⁻¹ * B (b j)
  have norm (i j : I) (s : S) : P i (Q j s) = Q j (P i s) ↔ f (a i) (b j) = false := by
    obtain ⟨r, rfl⟩ := (C x₀ * D (b j)).surjective s
    have hz := (compare x₀ hcorner (b j) r).mpr (hrow j)
    rw [eq_comm, ← (B y₀).apply_eq_iff_eq]
    simp only [P, Q, Perm.mul_apply, hz, Perm.inv_def,
      symm_apply_apply, apply_symm_apply]
    exact compare (a i) (hcol i) (b j) r
  refine pow_le_card_sq_of_triangular P Q ?_ ?_
  · exact fun i j hij => Perm.ext fun s => (norm i j s).mpr (hoff i j hij)
  · intro i s hs
    have hf := (norm i i s).mp hs
    simp [hdiag] at hf

/-- Equality on `m` labels requires width at least `2^((m-2)/2)` in the two-address-block
model. The product must fix all states on unequal labels and move all on equal labels. -/
theorem equality_twoBlocks [Fintype L] (A C E B D : L → Perm S)
    (h : ∀ x y s, (A x * B y * C x * D y * E x) s = s ↔ x ≠ y) :
    2 ^ (Fintype.card L - 2) ≤ Fintype.card S ^ 2 := by
  classical
  by_cases hL : Fintype.card L ≤ 2
  · rw [Nat.sub_eq_zero_of_le hL, pow_zero]
    exact Nat.one_le_pow _ _ Fintype.card_pos
  let e : Option (Option (Fin (Fintype.card L - 2))) ≃ L :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin]
      omega)
  let a (i : Fin (Fintype.card L - 2)) := e (some (some i))
  have he (x y : L) (s : S) :
      (A x * B y * C x * D y * E x) s = s ↔ decide (x = y) = false := by
    rw [h, decide_eq_false_iff_not]
  simpa only [Fintype.card_fin] using
    triangular_twoBlocks (fun x y => decide (x = y)) A C E B D he a a (e none) (e (some none))
      (by simp) (by simp [a]) (by simp [a])
      (fun i j hij => by simp [a, hij.ne]) (by simp)

end Cslib.Catalytic
