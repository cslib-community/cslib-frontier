/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.SplitCliffordWeylCrossing
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.NormNum

/-!
# Tests for `SplitCliffordWeylCrossing`

Concrete non-vacuity and boundary checks over `ℤ`, `ZMod 2`, `ZMod 4`, `AlgebraicClosure ℚ`,
`AlgebraicClosure (ZMod 3)`, and `AlgebraicClosure (ZMod 2)` across `m = 0, 1, 2, 3` (including
`8 × 8` rank `≤ 8` over `ℤ` and `ZMod 4` and square-dimension exclusion at `d = 3, 6` vs existence
at `d = 1, 2, 4, 8`), together with `#print axioms` guards on every public declaration.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SplitCliffordWeylCrossing

open Matrix Finset Cslib.Tensor
open scoped BigOperators

instance : Fact (Nat.Prime 2) := ⟨by decide⟩
instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### 1. Concrete Weyl spinor checks (`m = 0, 1, 2, 3`) over `ℤ`, `ZMod 2`, and `ZMod 4` -/

/-- Involutive pair swap and exact `{-1, 0, 1}` anticommutation on `m = 0, 1, 2, 3`. -/
example :
    weylPairSwap 3 ⟨4, by decide⟩ = ⟨5, by decide⟩ ∧
    weylPairSwap 3 (weylPairSwap 3 ⟨5, by decide⟩) = ⟨5, by decide⟩ ∧
    ((weylSpinorPair 3).1 0 * (weylSpinorPair 3).2 1 +
      (weylSpinorPair 3).1 1 * (weylSpinorPair 3).2 0 = 1) ∧
    ((weylSpinorPair 3).1 0 * (weylSpinorPair 3).2 2 +
      (weylSpinorPair 3).1 2 * (weylSpinorPair 3).2 0 = 0) := by
  have h01 := (weylSpinorPair_anticomm 3 0 1).1
  have h02 := (weylSpinorPair_anticomm 3 0 2).1
  have hsw01 : (0 : Fin 8) = weylPairSwap 3 1 := by decide
  have hsw02 : (0 : Fin 8) ≠ weylPairSwap 3 2 := by decide
  rw [ite_eq_left hsw01] at h01
  rw [ite_eq_right hsw02] at h02
  exact ⟨by decide, weylPairSwap_involutive 3 ⟨5, by decide⟩, h01, h02⟩

/-- Explicit rank-`8` `8 × 8` two-cut crossing splits over `ℤ` and `ZMod 4` (`m = 3`), `(1, 2)`
over `ℤ` (`m = 0`), and `(4, 6)` over `ZMod 2` (`m = 2`). -/
example :
    (∃ u v p q : Fin 1 → Fin 1 → Fin 2 → ℤ,
      ∀ i i' a b,
        (∑ α, u α i a * v α i' b) + (∑ β, p β i b * q β i' a) =
          if i = i' ∧ a = b then 1 else 0) ∧
    (∃ u v p q : Fin 4 → Fin 4 → Fin 6 → ZMod 2,
      ∀ i i' a b,
        (∑ α, u α i a * v α i' b) + (∑ β, p β i b * q β i' a) =
          if i = i' ∧ a = b then 1 else 0) ∧
    (∃ u v p q : Fin 8 → Fin 8 → Fin 8 → ℤ,
      ∀ i i' a b,
        (∑ α, u α i a * v α i' b) + (∑ β, p β i b * q β i' a) =
          if i = i' ∧ a = b then 1 else 0) ∧
    (∃ u v p q : Fin 8 → Fin 8 → Fin 8 → ZMod 4,
      ∀ i i' a b,
        (∑ α, u α i a * v α i' b) + (∑ β, p β i b * q β i' a) =
          if i = i' ∧ a = b then 1 else 0) :=
  ⟨exists_weyl_twoCutCrossing_coords ℤ 0,
   exists_weyl_twoCutCrossing_coords (ZMod 2) 2,
   exists_weyl_twoCutCrossing_coords ℤ 3,
   exists_weyl_twoCutCrossing_coords (ZMod 4) 3⟩

/-! ### 2. Concrete Clifford split classification over `AlgebraicClosure ℚ`, `ZMod 3`, `ZMod 2` -/

/-- Square Clifford splits over `AlgebraicClosure ℚ` and `AlgebraicClosure (ZMod 3)` exist at
`d = 4, 8` and do NOT exist at `d = 3` or `d = 6`. -/
example :
    (∃ (S St : (Fin 8 → AlgebraicClosure ℚ) →ₗ[AlgebraicClosure ℚ]
          Matrix (Fin 8) (Fin 8) (AlgebraicClosure ℚ))
        (B : Matrix (Fin 8) (Fin 8) (AlgebraicClosure ℚ)),
        B.IsSymm ∧ IsUnit B.det ∧
        ∀ y y', S y * St y' + S y' * St y = (dotProduct y (B.mulVec y')) • 1) ∧
    ¬ (∃ (S St : (Fin 3 → AlgebraicClosure ℚ) →ₗ[AlgebraicClosure ℚ]
          Matrix (Fin 3) (Fin 3) (AlgebraicClosure ℚ))
        (B : Matrix (Fin 3) (Fin 3) (AlgebraicClosure ℚ)),
        B.IsSymm ∧ IsUnit B.det ∧
        ∀ y y', S y * St y' + S y' * St y = (dotProduct y (B.mulVec y')) • 1) ∧
    (∃ (S St : (Fin 4 → AlgebraicClosure (ZMod 3)) →ₗ[AlgebraicClosure (ZMod 3)]
          Matrix (Fin 4) (Fin 4) (AlgebraicClosure (ZMod 3)))
        (B : Matrix (Fin 4) (Fin 4) (AlgebraicClosure (ZMod 3))),
        B.IsSymm ∧ IsUnit B.det ∧
        ∀ y y', S y * St y' + S y' * St y = (dotProduct y (B.mulVec y')) • 1) ∧
    ¬ (∃ (S St : (Fin 6 → AlgebraicClosure (ZMod 3)) →ₗ[AlgebraicClosure (ZMod 3)]
          Matrix (Fin 6) (Fin 6) (AlgebraicClosure (ZMod 3)))
        (B : Matrix (Fin 6) (Fin 6) (AlgebraicClosure (ZMod 3))),
        B.IsSymm ∧ IsUnit B.det ∧
        ∀ y y', S y * St y' + S y' * St y = (dotProduct y (B.mulVec y')) • 1) := by
  have h2Q : (2 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have h2F3 : (2 : AlgebraicClosure (ZMod 3)) ≠ 0 := by
    intro h0
    have hmap : algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)) 2 =
        algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3)) 0 := by
      rw [map_ofNat, map_zero, h0]
    exact absurd ((algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))).injective hmap) (by decide)
  refine ⟨(exists_square_cliffordSplit_iff_mem h2Q (d := 8) (by decide)).mpr (by decide),
    fun h => absurd ((exists_square_cliffordSplit_iff_mem h2Q (d := 3) (by decide)).mp h)
      (by decide),
    (exists_square_cliffordSplit_iff_mem h2F3 (d := 4) (by decide)).mpr (by decide),
    fun h => absurd ((exists_square_cliffordSplit_iff_mem h2F3 (d := 6) (by decide)).mp h)
      (by decide)⟩

/-- Rectangular odd-`dY` (`(4, 5)` and degenerate `(0, 5)` exist; `(2, 5)` fails) and `CharP 2`
hyperbolic classification over `AlgebraicClosure (ZMod 2)` (`(8, 8)` and `(0, 8)` exist; `(6, 8)`
fails). -/
example :
    (∃ (S St : (Fin 5 → AlgebraicClosure ℚ) →ₗ[AlgebraicClosure ℚ]
          Matrix (Fin 4) (Fin 4) (AlgebraicClosure ℚ))
        (B : Matrix (Fin 5) (Fin 5) (AlgebraicClosure ℚ)),
        B.IsSymm ∧ IsUnit B.det ∧
        ∀ y y', S y * St y' + S y' * St y = (dotProduct y (B.mulVec y')) • 1) ∧
    (∃ (S St : (Fin 5 → AlgebraicClosure ℚ) →ₗ[AlgebraicClosure ℚ]
          Matrix (Fin 0) (Fin 0) (AlgebraicClosure ℚ))
        (B : Matrix (Fin 5) (Fin 5) (AlgebraicClosure ℚ)),
        B.IsSymm ∧ IsUnit B.det ∧
        ∀ y y', S y * St y' + S y' * St y = (dotProduct y (B.mulVec y')) • 1) ∧
    ¬ (∃ (S St : (Fin 5 → AlgebraicClosure ℚ) →ₗ[AlgebraicClosure ℚ]
          Matrix (Fin 2) (Fin 2) (AlgebraicClosure ℚ))
        (B : Matrix (Fin 5) (Fin 5) (AlgebraicClosure ℚ)),
        B.IsSymm ∧ IsUnit B.det ∧
        ∀ y y', S y * St y' + S y' * St y = (dotProduct y (B.mulVec y')) • 1) ∧
    (∃ (S St : (Fin 8 → AlgebraicClosure (ZMod 2)) →ₗ[AlgebraicClosure (ZMod 2)]
          Matrix (Fin 8) (Fin 8) (AlgebraicClosure (ZMod 2))),
        (∀ a : Fin 8, S (Pi.single a 1) * St (Pi.single a 1) = 0) ∧
        ∀ y y', S y * St y' + S y' * St y =
          (∑ a : Fin 8, y a * y' (weylPairSwap 3 a)) • 1) ∧
    (∃ (S St : (Fin 8 → AlgebraicClosure (ZMod 2)) →ₗ[AlgebraicClosure (ZMod 2)]
          Matrix (Fin 0) (Fin 0) (AlgebraicClosure (ZMod 2))),
        (∀ a : Fin 8, S (Pi.single a 1) * St (Pi.single a 1) = 0) ∧
        ∀ y y', S y * St y' + S y' * St y =
          (∑ a : Fin 8, y a * y' (weylPairSwap 3 a)) • 1) ∧
    ¬ (∃ (S St : (Fin 8 → AlgebraicClosure (ZMod 2)) →ₗ[AlgebraicClosure (ZMod 2)]
          Matrix (Fin 6) (Fin 6) (AlgebraicClosure (ZMod 2))),
        (∀ a : Fin 8, S (Pi.single a 1) * St (Pi.single a 1) = 0) ∧
        ∀ y y', S y * St y' + S y' * St y =
          (∑ a : Fin 8, y a * y' (weylPairSwap 3 a)) • 1) := by
  have h2Q : (2 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
  have : CharP (AlgebraicClosure (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
  refine ⟨(exists_cliffordSplit_iff_two_pow_dvd h2Q (dX := 4) (dY := 5)
      (by decide)).mpr (Or.inr ⟨⟨2, by decide⟩, by decide⟩),
    (exists_cliffordSplit_iff_two_pow_dvd h2Q (dX := 0) (dY := 5)
      (by decide)).mpr (Or.inr ⟨⟨2, by decide⟩, dvd_zero _⟩),
    fun h => absurd ((exists_cliffordSplit_iff_two_pow_dvd h2Q (dX := 2) (dY := 5)
      (by decide)).mp h) (by decide),
    (exists_cliffordSplit_charTwo_even_iff_two_pow_dvd (L := AlgebraicClosure (ZMod 2))
      (dX := 8) 3).mpr (by decide),
    (exists_cliffordSplit_charTwo_even_iff_two_pow_dvd (L := AlgebraicClosure (ZMod 2))
      (dX := 0) 3).mpr (dvd_zero _),
    fun h => absurd ((exists_cliffordSplit_charTwo_even_iff_two_pow_dvd
      (L := AlgebraicClosure (ZMod 2)) (dX := 6) 3).mp h) (by decide)⟩

/-! ### 3. Standard-axiom verification on all public declarations -/

/--
info: 'Cslib.Tensor.weylPairSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weylPairSwap

/--
info: 'Cslib.Tensor.weylPairSwap_involutive' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weylPairSwap_involutive

/--
info: 'Cslib.Tensor.weylSpinorPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weylSpinorPair

/--
info: 'Cslib.Tensor.weylSpinorPair_anticomm' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weylSpinorPair_anticomm

/--
info: 'Cslib.Tensor.exists_weyl_twoCutCrossing_coords' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_weyl_twoCutCrossing_coords

/--
info: 'Cslib.Tensor.exists_cliffordSplit_iff_two_pow_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_cliffordSplit_iff_two_pow_dvd

/--
info: 'Cslib.Tensor.exists_square_cliffordSplit_iff_mem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_square_cliffordSplit_iff_mem

/--
info: 'Cslib.Tensor.exists_cliffordSplit_charTwo_even_iff_two_pow_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_cliffordSplit_charTwo_even_iff_two_pow_dvd

end CslibFrontierTests.SplitCliffordWeylCrossing
