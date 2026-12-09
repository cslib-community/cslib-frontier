/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Tensor.PencilKronecker
import Mathlib.Algebra.Field.Rat

/-!
# Witness, Non-Vacuity, and Axiom Tests for `PencilKronecker`

Ordinary-`import` zero-`Real` client checks exercising the shared Kronecker–Frobenius pencil
infrastructure in `CslibFrontier.Foundations.LinearAlgebra.Tensor.PencilKronecker`, plus
`#guard_msgs #print axioms` across all 15 public declarations.
-/

assert_not_exists Real

namespace CslibFrontierTests.Foundations.LinearAlgebra.Tensor.PencilKronecker

open Cslib.Tensor

example :
    pencil (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 0 0 = 1 ∧
    pencil (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 0 0 = 0 := by
  simp [pencil]

example :
    Rank 2 (pencil (1 : Matrix (Fin 2) (Fin 2) ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ)) :=
  rank_pencil_of_sum (fun _ => (1 : ℚ)) (fun _ => 1)
    (fun k i => if i = k then 1 else 0) (fun k j => if j = k then 1 else 0)
    (fun i j => by simp [Matrix.one_apply])
    (fun i j => by simp [Matrix.one_apply])

example :
    Rank 2 (pencil (0 : Matrix (Fin 2) (Fin 2) ℚ) (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  have h1 : Rank 2 (pencil (1 : Matrix (Fin 2) (Fin 2) ℚ) 0) :=
    rank_pencil_of_sum (fun _ => (1 : ℚ)) (fun _ => 0)
      (fun k i => if i = k then 1 else 0) (fun k j => if j = k then 1 else 0)
      (fun i j => by simp [Matrix.one_apply])
      (fun i j => by simp)
  exact rank_pencil_swap_slices h1

example :
    (polyPencilMat (1 : Matrix (Fin 2) (Fin 2) ℚ) 0).det ≠ 0 := by
  refine polyPencilMat_det_ne_zero_of_right_ker_zero fun v hv => ?_
  funext i
  have h := congrFun hv i
  simpa [polyPencilMat, Matrix.mulVec, dotProduct, Matrix.one_apply] using h

/-- info: 'Cslib.Tensor.pencil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms pencil

/--
info: 'Cslib.Tensor.rank_pencil_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rank_pencil_mul

/--
info: 'Cslib.Tensor.rank_pencil_swap_slices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rank_pencil_swap_slices

/--
info: 'Cslib.Tensor.rank_pencil_transpose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rank_pencil_transpose

/--
info: 'Cslib.Tensor.rank_pencil_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rank_pencil_of_sum

/--
info: 'Cslib.Tensor.rank_pencil_blockDiag' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rank_pencil_blockDiag

/--
info: 'Cslib.Tensor.rank_pencil_of_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rank_pencil_of_split

/--
info: 'Cslib.Tensor.poly_pull_irred_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms poly_pull_irred_pow

/--
info: 'Cslib.Tensor.rank_pencil_eye_endomorphism_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rank_pencil_eye_endomorphism_le

/--
info: 'Cslib.Tensor.polyPencilMat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polyPencilMat

/--
info: 'Cslib.Tensor.polyPencilMat_mulVec_coeff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polyPencilMat_mulVec_coeff

/--
info: 'Cslib.Tensor.card_le_of_polyPencilMat_right_ker_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_le_of_polyPencilMat_right_ker_zero

/--
info: 'Cslib.Tensor.polyPencilMat_det_ne_zero_of_right_ker_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polyPencilMat_det_ne_zero_of_right_ker_zero

/--
info: 'Cslib.Tensor.exists_pencil_right_ker_shift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_pencil_right_ker_shift

/--
info: 'Cslib.Tensor.rank_pencil_right_ker_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rank_pencil_right_ker_le

end CslibFrontierTests.Foundations.LinearAlgebra.Tensor.PencilKronecker
