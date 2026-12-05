/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.SecretSharing.RabinIDA
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Cslib.Crypto.Protocols.SecretSharing.RabinIDA`

Non-vacuity and boundary witnesses over `ZMod 11`:
* non-vacuity of `(3, 5)` `Cslib.Code.reedSolomonEncode` and
  `Cslib.Code.reedSolomonErasureDecode_reedSolomonEncode_eq` on `{0, 2, 4}`;
* negative boundary witness over symmetric evaluation points `![1, 10, 2, 3, 4]` where `{0, 1}`
  (`1` and `-1 mod 11`) uniquely determines the middle coordinate `msg 1`.
-/

public section

namespace CslibFrontierTests.Crypto.RabinIDA

open Cslib.Code
open Cslib.Crypto.Protocols.SecretSharing.RabinIDA

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def point35 : Fin 5 → ZMod 11 := ![1, 2, 3, 4, 5]

private def pointSym : Fin 5 → ZMod 11 := ![1, 10, 2, 3, 4]

/-- Non-vacuity witness for `(3, 5)` Reed–Solomon erasure recovery on `{0, 2, 4}` over
`ZMod 11`. -/
example :
    let msg : Fin 3 → ZMod 11 := ![2, 5, 9]
    reedSolomonErasureDecode point35 3 {0, 2, 4}
      (fun i => reedSolomonEncode point35 3 msg i) = msg :=
  reedSolomonErasureDecode_reedSolomonEncode_eq
    (Set.injOn_of_injective (by decide : Function.Injective point35)) (by decide) ![2, 5, 9]

/-- Under-threshold linear leak boundary: for `![1, 10, 2, 3, 4]` over `ZMod 11`, shares on
`{0, 1}` (`1` and `-1 mod 11`) uniquely determine the middle coordinate `msg 1`, showing why
`underThreshold_equivocation_last` and `underThreshold_equivocation_const` do not extend to
arbitrary middle coordinates. -/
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
