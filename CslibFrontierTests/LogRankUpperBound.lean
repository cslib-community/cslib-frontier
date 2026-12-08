/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.LogRankUpperBound
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tests for `CslibFrontier.Computability.Communication.LogRankUpperBound`

Exercises the zero-block and constant-block rank splits (`Matrix.rank_submatrix_add_le_of_eq_zero`,
`Matrix.rank_submatrix_add_le_of_eq_const`), the submatrix-hereditary Nisan–Wigderson rank-halving
compilers (`ecomplexityFun_le_of_submatrixMonoDensity_rec`,
`ecomplexityFun_le_of_submatrixMonoDensity`), the `2 ^ (-O(√r))` monochromatic rectangle existence
theorem (`exists_monochromatic_rectangle_of_rank`), and the `O(√r)` deterministic communication
complexity upper bound (`ecomplexityFun_le_sqrt_rank`) on concrete Boolean functions (`EQ`, `DISJ₂`,
constant zero).
-/

namespace CslibFrontierTests.Communication.LogRankUpperBound

open Finset Cslib Cslib.Communication

/-! ### Block rank-split witnesses -/

/-- Zero-block rank split on the `2 × 2` identity matrix with zero entry `(false, true)`. -/
example :
    ((communicationMatrix ℝ fun x y : Bool => decide (x = y)).submatrix
        (Subtype.val : ({false} : Set Bool) → Bool) id).rank +
      ((communicationMatrix ℝ fun x y : Bool => decide (x = y)).submatrix
        id (Subtype.val : ({true} : Set Bool) → Bool)).rank ≤
      (communicationMatrix ℝ fun x y : Bool => decide (x = y)).rank :=
  Matrix.rank_submatrix_add_le_of_eq_zero _ {false} {true} fun x hx y hy => by
    simp only [Set.mem_singleton_iff] at hx hy
    subst hx
    subst hy
    simp

/-- Constant-block rank split on the `2 × 2` identity matrix with `1`-entry `(true, true)`. -/
example :
    ((communicationMatrix ℝ fun x y : Bool => decide (x = y)).submatrix
        (Subtype.val : ({true} : Set Bool) → Bool) id).rank +
      ((communicationMatrix ℝ fun x y : Bool => decide (x = y)).submatrix
        id (Subtype.val : ({true} : Set Bool) → Bool)).rank ≤
      (communicationMatrix ℝ fun x y : Bool => decide (x = y)).rank + 1 :=
  Matrix.rank_submatrix_add_le_of_eq_const _ {true} {true} 1 fun x hx y hy => by
    simp only [Set.mem_singleton_iff] at hx hy
    subst hx
    subst hy
    simp

/-! ### Monochromatic rectangle witnesses -/

/-- Constant-`false` function has rank `0`, yielding an exact full-density monochromatic
rectangle (`2 ^ 0 = 1`). -/
example :
    ∃ (A : Finset (Fin 3)) (B : Finset (Fin 4)) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, false = b) ∧ 3 * 4 ≤ #A * #B := by
  have h := exists_monochromatic_rectangle_of_rank (fun (_ : Fin 3) (_ : Fin 4) => false)
  have h0 : (communicationMatrix ℝ fun (_ : Fin 3) (_ : Fin 4) => false).rank = 0 := by
    have : (communicationMatrix ℝ fun (_ : Fin 3) (_ : Fin 4) => false) = 0 := by
      ext
      simp
    rw [this, Matrix.rank_zero]
  simpa [h0] using h

/-- Concrete `EQ` on `Fin 4` (identity matrix of rank `4`) contains a monochromatic rectangle of
density at least `2 ^ (-646)`. -/
example :
    ∃ (A : Finset (Fin 4)) (B : Finset (Fin 4)) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, decide (x = y) = b) ∧ 16 ≤ #A * #B * 2 ^ 646 := by
  have h := exists_monochromatic_rectangle_of_rank (fun x y : Fin 4 => decide (x = y))
  have hr : (communicationMatrix ℝ fun x y : Fin 4 => decide (x = y)).rank = 4 := by
    have h1 : (communicationMatrix ℝ fun x y : Fin 4 => decide (x = y)) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  have hsqrt4 : Nat.sqrt 4 = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  rw [hr, Fintype.card_fin, hsqrt4, show 323 * 2 = 646 from rfl, show 4 * 4 = 16 from rfl] at h
  exact h

/-- Concrete `DISJ₂` on `Fin 2 → Bool` has a monochromatic rectangle of density at least
`2 ^ (-(323 * Nat.sqrt rank))`. -/
example :
    ∃ (A : Finset (Fin 2 → Bool)) (B : Finset (Fin 2 → Bool)) (b : Bool),
      (∀ x ∈ A, ∀ y ∈ B, decide (∀ i, !(x i && y i)) = b) ∧
      16 ≤ #A * #B * 2 ^ (323 * Nat.sqrt
        (communicationMatrix ℝ fun x y : Fin 2 → Bool => decide (∀ i, !(x i && y i))).rank) := by
  have h := exists_monochromatic_rectangle_of_rank
    (fun x y : Fin 2 → Bool => decide (∀ i, !(x i && y i)))
  simpa using h

/-! ### Nisan–Wigderson compiler and `O(√r)` protocol witnesses -/

/-- Both submatrix-hereditary Nisan–Wigderson compilers
(`ecomplexityFun_le_of_submatrixMonoDensity_rec` and
`ecomplexityFun_le_of_submatrixMonoDensity`) consume `exists_monochromatic_rectangle_of_rank`
on `EQ` over `Fin 4`. -/
example :
    Protocol.ecomplexityFun (fun x y : Fin 4 => decide (x = y)) ≤ ((8000 : ℕ) : ℕ∞) ∧
      Protocol.ecomplexityFun (fun x y : Fin 4 => decide (x = y)) ≤
        ((2 * Nat.clog 2 4 * (323 * Nat.sqrt 4 + Nat.clog 2 4 + 2) + 2 : ℕ) : ℕ∞) := by
  let f : Fin 4 → Fin 4 → Bool := fun x y => decide (x = y)
  have hr : (communicationMatrix ℝ f).rank = 4 := by
    have h1 : communicationMatrix ℝ f = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [f, Matrix.one_apply, hij]
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  have hmono : SubmatrixMonoDensity ℝ f (fun r => 323 * Nat.sqrt r) := by
    intro S T _ _
    obtain ⟨A₀, B₀, b, hm, hd⟩ :=
      exists_monochromatic_rectangle_of_rank fun (x : S) (y : T) => f x.val y.val
    refine ⟨A₀.image Subtype.val, B₀.image Subtype.val, b, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hx
      exact x'.property
    · intro y hy
      obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp hy
      exact y'.property
    · intro x hx y hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      exact hm x' hx' y' hy'
    · rw [Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective]
      simpa only [Fintype.card_coe] using hd
  have hΦmono : Monotone fun r => 323 * Nat.sqrt r :=
    fun _ _ hle => Nat.mul_le_mul_left 323 (Nat.sqrt_le_sqrt hle)
  refine ⟨?_, ?_⟩
  · have h := ecomplexityFun_le_of_submatrixMonoDensity_rec ℝ f (fun r => 323 * Nat.sqrt r)
      hΦmono (fun r => 2000 * r) (by omega)
      (fun r hr2 => by
        have hsr : Nat.sqrt r ≤ r := Nat.sqrt_le_self r
        have hcl : Nat.clog 2 r ≤ r := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
        omega)
      hmono 4 hr.le
    simpa using h
  · have h := ecomplexityFun_le_of_submatrixMonoDensity ℝ f (fun r => 323 * Nat.sqrt r)
      hΦmono hmono
    rw [hr] at h
    exact h

/-- Field-generality witness: `ecomplexityFun_le_of_submatrixMonoDensity` over `ℚ` on `EQ` over
`Fin 2` using the trivial `1 × 1` rectangle density `2 ^ (-2)`. -/
example :
    Protocol.ecomplexityFun (fun x y : Fin 2 => decide (x = y)) ≤
      ((2 * Nat.clog 2 2 * (2 + Nat.clog 2 2 + 2) + 2 : ℕ) : ℕ∞) := by
  let f : Fin 2 → Fin 2 → Bool := fun x y => decide (x = y)
  have hr : (communicationMatrix ℚ f).rank = 2 := by
    have h1 : communicationMatrix ℚ f = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [f, Matrix.one_apply, hij]
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  have hmono : SubmatrixMonoDensity ℚ f (fun _ => 2) := by
    intro S T hS hT
    obtain ⟨x₀, hx₀⟩ := hS
    obtain ⟨y₀, hy₀⟩ := hT
    refine ⟨{x₀}, {y₀}, f x₀ y₀, Finset.singleton_subset_iff.mpr hx₀,
      Finset.singleton_subset_iff.mpr hy₀, ?_, ?_⟩
    · intro x hx y hy
      simp only [Finset.mem_singleton] at hx hy
      rw [hx, hy]
    · have hSc : #S ≤ 2 := (Finset.card_le_univ S).trans (by simp)
      have hTc : #T ≤ 2 := (Finset.card_le_univ T).trans (by simp)
      simp only [Finset.card_singleton, one_mul]
      calc #S * #T ≤ 2 * 2 := Nat.mul_le_mul hSc hTc
        _ = 2 ^ 2 := by decide
  have h := ecomplexityFun_le_of_submatrixMonoDensity ℚ f (fun _ => 2) monotone_const hmono
  rw [hr] at h
  exact h

/-- Rank-`0` constant-`false` function has `0`-bit complexity from `ecomplexityFun_le_sqrt_rank`. -/
example : Protocol.ecomplexityFun (fun (_ : Fin 3) (_ : Fin 3) => false) ≤ 0 := by
  have h0 : (communicationMatrix ℝ fun (_ : Fin 3) (_ : Fin 3) => false).rank = 0 := by
    have : (communicationMatrix ℝ fun (_ : Fin 3) (_ : Fin 3) => false) = 0 := by
      ext
      simp
    rw [this, Matrix.rank_zero]
  simpa [h0] using ecomplexityFun_le_sqrt_rank (fun (_ : Fin 3) (_ : Fin 3) => false)

/-- `EQ` on `Fin 2` (rank `2`, `Nat.sqrt 2 = 1`) satisfies `D(EQ₂) ≤ 8000`. -/
example : Protocol.ecomplexityFun (fun x y : Fin 2 => decide (x = y)) ≤ 8000 := by
  have hr : (communicationMatrix ℝ fun x y : Fin 2 => decide (x = y)).rank = 2 := by
    have h1 : (communicationMatrix ℝ fun x y : Fin 2 => decide (x = y)) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  have h := ecomplexityFun_le_sqrt_rank (fun x y : Fin 2 => decide (x = y))
  have hsqrt2 : Nat.sqrt 2 = 1 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  rw [hr, hsqrt2, show 8000 * 1 = 8000 from rfl] at h
  exact h

/-- `EQ` on `Fin 4` (rank `4`, `Nat.sqrt 4 = 2`) satisfies `D(EQ₄) ≤ 16000`. -/
example : Protocol.ecomplexityFun (fun x y : Fin 4 => decide (x = y)) ≤ 16000 := by
  have hr : (communicationMatrix ℝ fun x y : Fin 4 => decide (x = y)).rank = 4 := by
    have h1 : (communicationMatrix ℝ fun x y : Fin 4 => decide (x = y)) = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  have h := ecomplexityFun_le_sqrt_rank (fun x y : Fin 4 => decide (x = y))
  have hsqrt4 : Nat.sqrt 4 = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  rw [hr, hsqrt4, show 8000 * 2 = 16000 from rfl] at h
  exact h

/-- Lovett's `O(√r log r)` form follows immediately for every finite Boolean function. -/
example {X Y : Type*} [Finite X] [Fintype Y] (f : X → Y → Bool) :
    Protocol.ecomplexity (fun x y b => f x y = b) Set.univ Set.univ ≤
      ((8000 * Nat.sqrt (communicationMatrix ℝ f).rank *
        (Nat.log 2 (communicationMatrix ℝ f).rank + 1) : ℕ) : ℕ∞) := by
  refine (ecomplexityFun_le_sqrt_rank f).trans ?_
  exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

end CslibFrontierTests.Communication.LogRankUpperBound
