/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for Reed–Solomon encoding and erasure recovery

Non-vacuity and boundary witnesses over `ZMod 11`:
* non-vacuity of `(3, 5)` `Cslib.Code.reedSolomonEncode` and
  `Cslib.Code.reedSolomonErasureDecode_reedSolomonEncode_eq` on `{0, 2, 4}`;
* direct client unfolding via `Cslib.Code.reedSolomonErasureDecode_apply` on arbitrary supplied
  observations and selective `Set.InjOn` recovery when ambient labels collide;
* negative boundary witness over symmetric evaluation points `![1, 10, 2, 3, 4]` where `{0, 1}`
  (`1` and `-1 mod 11`) uniquely determines the middle coordinate `msg 1`.
-/

public section

namespace CslibFrontierTests.Crypto.RabinIDA

open Cslib.Code

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def point35 : Fin 5 → ZMod 11 := ![1, 2, 3, 4, 5]

private def pointSym : Fin 5 → ZMod 11 := ![1, 10, 2, 3, 4]

private def pointCollide : Fin 3 → ZMod 11 := ![1, 1, 2]

/-- Direct observation evaluation via `reedSolomonErasureDecode_apply`: interpolating `(0 ↦ 2)`
and `(2 ↦ 1)` at points `![1, 1, 2]` recovers `![3, 10]` (`3 + 10·1 = 2`, `3 + 10·2 = 1 mod 11`). -/
example (j : Fin 2) :
    reedSolomonErasureDecode pointCollide 2 {0, 2}
        (fun i => if i.val = 0 then (2 : ZMod 11) else 1) j =
      (![3, 10] : Fin 2 → ZMod 11) j := by
  rw [reedSolomonErasureDecode_apply]
  set p : Polynomial (ZMod 11) := Polynomial.C 3 + Polynomial.C 10 * Polynomial.X
  have hsh : (fun i : ({0, 2} : Finset (Fin 3)) => if i.val = 0 then (2 : ZMod 11) else 1) =
      fun i => p.eval (pointCollide i.val) := by
    ext ⟨i, hi⟩
    fin_cases hi <;> simp only [p, pointCollide, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> decide
  have hdeg : p.degree < (Finset.univ : Finset ({0, 2} : Finset (Fin 3))).card := by
    rw [Finset.card_univ, Fintype.card_coe]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (Polynomial.degree_C_le.trans_lt (by decide))
      ((Polynomial.degree_C_mul_X_le 10).trans_lt (by decide)))
  have hinterp :
      Lagrange.interpolate Finset.univ (fun i : ({0, 2} : Finset (Fin 3)) => pointCollide i.val)
          (fun i => p.eval (pointCollide i.val)) = p :=
    (Lagrange.eq_interpolate
      (Set.injOn_of_injective (by decide : Function.Injective fun i :
        ({0, 2} : Finset (Fin 3)) => pointCollide i.val)) hdeg).symm
  rw [hsh, hinterp]
  fin_cases j <;> simp [Polynomial.toFn, p]

/-- Selective `Set.InjOn` recovery vs colliding ambient labels: on `![1, 1, 2]`, `{0, 2}` recovers
two-coefficient messages while `{0, 1}` makes distinct messages `![0, 1]` and `![1, 0]` agree. -/
example :
    (reedSolomonErasureDecode pointCollide 2 {0, 2}
      (fun i => reedSolomonEncode pointCollide 2 ![3, 10] i) = ![3, 10]) ∧
    (∀ i ∈ ({0, 1} : Finset (Fin 3)),
      reedSolomonEncode pointCollide 2 ![0, 1] i =
        reedSolomonEncode pointCollide 2 ![1, 0] i) := by
  refine ⟨reedSolomonErasureDecode_reedSolomonEncode_eq (by decide) (by decide) _, fun i hi => ?_⟩
  rw [reedSolomonEncode_eval_eq_sum, reedSolomonEncode_eval_eq_sum]
  fin_cases hi <;> simp [pointCollide, Fin.sum_univ_two]

/-- Non-vacuity witness for `(3, 5)` Reed–Solomon erasure recovery on `{0, 2, 4}` over
`ZMod 11`. -/
example :
    let msg : Fin 3 → ZMod 11 := ![2, 5, 9]
    reedSolomonErasureDecode point35 3 {0, 2, 4}
      (fun i => reedSolomonEncode point35 3 msg i) = msg :=
  reedSolomonErasureDecode_reedSolomonEncode_eq
    (Set.injOn_of_injective (by decide : Function.Injective point35)) (by decide) ![2, 5, 9]

/-- Under-threshold linear leak boundary: for `![1, 10, 2, 3, 4]` over `ZMod 11`, two observations
on `{0, 1}` (`1` and `-1 mod 11`) uniquely determine the middle coordinate `msg 1` of a degree-`< 3`
Reed–Solomon block. -/
example (msg msg' : Fin 3 → ZMod 11)
    (h : ∀ i ∈ ({0, 1} : Finset (Fin 5)),
      reedSolomonEncode pointSym 3 msg' i = reedSolomonEncode pointSym 3 msg i) :
    msg' 1 = msg 1 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have heval (v : Fin 3 → ZMod 11) (i : Fin 5) :
      reedSolomonEncode pointSym 3 v i = v 0 + v 1 * pointSym i + v 2 * pointSym i ^ 2 := by
    rw [reedSolomonEncode_eval_eq_sum, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  rw [heval msg' 0, heval msg 0, show pointSym 0 = (1 : ZMod 11) by decide] at h0
  rw [heval msg' 1, heval msg 1, show pointSym 1 = (-1 : ZMod 11) by decide] at h1
  have hdiff : (msg' 1 - msg 1) * 2 = 0 := by
    calc (msg' 1 - msg 1) * 2
        = (msg' 0 + msg' 1 * 1 + msg' 2 * 1 ^ 2 -
            (msg' 0 + msg' 1 * -1 + msg' 2 * (-1) ^ 2)) -
          (msg 0 + msg 1 * 1 + msg 2 * 1 ^ 2 -
            (msg 0 + msg 1 * -1 + msg 2 * (-1) ^ 2)) := by ring
      _ = 0 := by rw [h0, h1, sub_self]
  rcases mul_eq_zero.mp hdiff with hzero | htwo
  · exact sub_eq_zero.mp hzero
  · exact absurd htwo (by decide)

end CslibFrontierTests.Crypto.RabinIDA
