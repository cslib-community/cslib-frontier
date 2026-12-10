/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Problems.USTCON.AdviceLogSpace

/-!
# Boundary and concrete walk tests for `USTCON.AdviceLogSpace`

Checks unary port-sequence encoding, concrete `runAdviceWalk` behavior on connected and
disconnected `USTCONInstance`s, and boundary cases (starting at `t`, out-of-range ports,
non-edge ports, and truncated advice without a trailing `false` delimiter).
-/

namespace CslibFrontierTests.USTCON.AdviceLogSpace

open Cslib.Complexity

/-- Concrete unary port-sequence encoding `1^p 0` and length bound. -/
example :
    encodePortSeq ([(0 : Fin 3), 2, 1]) = [false, true, true, false, true, false] ∧
      (encodePortSeq ([(0 : Fin 3), 2, 1])).length ≤ 3 * 3 := by
  decide

/-- On the connected two-vertex instance `edgeTwo` (`s = 0`, `t = 1`), taking port `1`
(`[true, false]`) accepts, while taking non-edge port `0` (`[false]`) or out-of-range port `2`
(`[true, true, false]`) stays at `0` and rejects. -/
example :
    runAdviceWalk USTCONInstance.edgeTwo 0 0 [true, false] = true ∧
      runAdviceWalk USTCONInstance.edgeTwo 0 0 [false] = false ∧
      runAdviceWalk USTCONInstance.edgeTwo 0 0 [true, true, false] = false ∧
      runAdviceWalk USTCONInstance.edgeTwo 0 0 [true] = false := by
  decide

/-- Starting at `t` accepts immediately on empty advice `[]`. -/
example :
    runAdviceWalk USTCONInstance.edgeTwo 1 0 [] = true := by
  decide

/-- On the disconnected two-vertex instance `emptyTwo`, advice `[true, false]` rejects; in fact
no advice bitstring is accepted (by `runAdviceWalk_sound`). -/
example (adv : List Bool) :
    runAdviceWalk USTCONInstance.emptyTwo USTCONInstance.emptyTwo.s.val 0 adv = false := by
  cases h : runAdviceWalk USTCONInstance.emptyTwo USTCONInstance.emptyTwo.s.val 0 adv
  · rfl
  · exfalso
    exact USTCONInstance.emptyTwo_notMem_USTCON
      (runAdviceWalk_sound _ adv _ 0 USTCONInstance.emptyTwo.s.isLt
        (SimpleGraph.Reachable.refl _) h)

/-- Concrete parameter check: for `edgeTwo` (`n = 2`, encoded length `10`), `utsDeg 10 = 5 ≥ 2`
and `utsAdviceLen 10 > 0`. -/
example :
    USTCONInstance.edgeTwo.n ≤ utsDeg USTCONInstance.edgeTwo.encode.length ∧
      utsDeg 10 = 5 ∧ 0 < utsAdviceLen 10 := by
  have hsq : Nat.sqrt 10 = 3 := by
    refine le_antisymm ?_ (Nat.le_sqrt.mpr (by decide))
    exact Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by decide))
  refine ⟨USTCONInstance.edgeTwo.n_le_utsDeg_length, by simp [utsDeg, hsq], ?_⟩
  unfold utsAdviceLen utsDeg
  positivity

end CslibFrontierTests.USTCON.AdviceLogSpace
