/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PolyTime.GaloisRingArithmetic
import CslibFrontier.Computability.PolyTime.GaloisRingInterpolation

/-!
# Galois ring arithmetic and Lagrange interpolation tests

Concrete `decide` checks in `(ℤ / 8)[U] / (U ^ 2 + U + 1)`, `(ℤ / 16)[U] / (U ^ 3 + U + 1)`, and
`(ℤ / 3)[U] / (U ^ 2 + 1)` — including unreduced inputs, non-unit inversion rejection, and
Lagrange interpolation — together with `fun_prop` polynomial-time certificates.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GaloisRing

open Cslib.GaloisRingArith Turing.MultiTapeTM

/-! ### Arithmetic modulo powers of two and general moduli -/

example :
    mulX 3 [1, 1] [0, 1] = [7, 7] ∧
    mul 3 [1, 1] [1, 2] [3, 1] = [1, 5] ∧
    add 3 [1, 1] [7, 5] [3, 6] = [2, 3] ∧
    mul 3 [1, 1] [0, 1] (mul 3 [1, 1] [0, 1] [0, 1]) = [1, 0] ∧
    -- Unreduced inputs are reduced: missing coordinates are zero, extra ones ignored.
    mul 3 [1, 1] [9] [3, 1, 4] = [3, 1] ∧
    mulX 4 [1, 1, 0] [0, 0, 1] = [15, 15, 0] ∧
    one [1, 1] = [1, 0] ∧ pow 3 [1, 1] [0, 1] 3 = [1, 0] ∧
    pow 3 [1, 1] [1, 1] 2 = [0, 1] ∧
    inv 3 [1, 1] [0, 1] = [7, 7] ∧
    mul 3 [1, 1] [1, 2] (inv 3 [1, 1] [1, 2]) = [1, 0] ∧
    mul 3 [1, 1] [3, 5] (inv 3 [1, 1] [3, 5]) = [1, 0] ∧
    -- `2` is not a unit, and inversion does not invert it.
    mul 3 [1, 1] [2, 0] (inv 3 [1, 1] [2, 0]) ≠ [1, 0] ∧
    -- In `(ℤ / 3)[U] / (U ^ 2 + 1)`.
    addSmulMod 3 [1, 0] [2, 2] 2 [2, 1] = [0, 1] ∧
    mulXMod 3 [1, 0] [0, 1] = [2, 0] ∧
    mulMod 3 [1, 0] [0, 1] [0, 1] = [2, 0] ∧
    prodMod 3 [1, 0] [[0, 1], [0, 1], [0, 1]] = [0, 2] := by
  decide

/-! ### Lagrange interpolation -/

private def nodes : List (List ℕ) := [[0, 0], [1, 0], [0, 1]]
private def values : List (List ℕ) := [[1, 0], [2, 0], [3, 1]]

example :
    peval 3 [1, 1] [[1, 0], [0, 1], [1, 0]] [0, 1] = [7, 6] ∧
    (galoisOps 3 [1, 1]).pmulLinear [0, 1] [[7, 0], [1, 0]] = [[0, 1], [7, 7], [1, 0]] ∧
    (nodes.map fun z => peval 3 [1, 1] (interp 3 [1, 1] nodes values) z) = values ∧
    (interp 3 [1, 1] nodes values).length = 3 := by
  decide

/-! ### `fun_prop` polynomial-time certificates -/

example : ComputableInPolyTime
    (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) => mul q.1.1 q.1.2 q.2.1 q.2.2)
    (encProd (encProd encUnary (encList encNat)) (encProd (encList encNat) (encList encNat)))
    (encList encNat) := by
  fun_prop

example : ComputableInPolyTime
    (fun q : (ℕ × List ℕ) × (List ℕ × List ℕ) => add q.1.1 q.1.2 q.2.1 q.2.2)
    (encProd (encProd encUnary (encList encNat)) (encProd (encList encNat) (encList encNat)))
    (encList encNat) := by
  fun_prop

example : ComputableInPolyTime
    (fun q : (ℕ × List ℕ) × (List ℕ × ℕ) => pow q.1.1 q.1.2 q.2.1 q.2.2)
    (encProd (encProd encUnary (encList encNat)) (encProd (encList encNat) encUnary))
    (encList encNat) := by
  fun_prop

example : ComputableInPolyTime
    (fun q : (ℕ × List ℕ) × List ℕ => inv q.1.1 q.1.2 q.2)
    (encProd (encProd encUnary (encList encNat)) (encList encNat)) (encList encNat) := by
  fun_prop

example : ComputableInPolyTime
    (fun q : (ℕ × List ℕ) × List (List ℕ) => prodMod (q.1.1 + 1) q.1.2 q.2)
    (encProd (encProd encNat (encList encNat)) (encList (encList encNat))) (encList encNat) := by
  refine computableInPolyTime_prodMod ?_ (fun _ => Nat.succ_pos _) ?_ ?_ <;> fun_prop

example : ComputableInPolyTime
    (fun q : (ℕ × List ℕ) × (List (List ℕ) × List (List ℕ)) => interp q.1.1 q.1.2 q.2.1 q.2.2)
    (encProd (encProd encUnary (encList encNat))
      (encProd (encList (encList encNat)) (encList (encList encNat))))
    (encList (encList encNat)) := by
  fun_prop

end CslibFrontierTests.GaloisRing
