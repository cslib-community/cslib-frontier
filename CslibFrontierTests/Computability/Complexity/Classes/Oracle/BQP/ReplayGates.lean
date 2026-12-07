/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.ReplayGates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Tests for `ReplayGates`

Concrete checks for `moveInputCodes`, `copyQueryCodes`, `classicalRun_reverse`,
`classicalRun_map_shift`, `eval_query_ket_of_response_false`, and polynomial-time gate-list
combinators.
-/

public section

namespace CslibFrontierTests.OracleBQPReplayGates

open Cslib.Quantum GateCode Turing.MultiTapeTM

-- `moveInputCodes` moves bits `1 .. ℓ` to `xBase .. xBase + ℓ - 1` and zeroes `1 .. ℓ`.
example : moveInputCodes 3 2 =
    [(false, 3, [1]), (false, 4, [2]), (false, 1, [3]), (false, 2, [4])] := rfl

example : isClassical_moveInputCodes (W := 5) (xBase := 3) (ℓ := 2) (by omega) (by omega) =
    isClassical_moveInputCodes (by omega) (by omega) := rfl

example : readBit (classicalRun (moveInputCodes 3 2) (inputState 5 [false, true, false])) 3 =
    true := by
  simpa using classicalRun_moveInputCodes (W := 5) (xBase := 3) (ℓ := 2)
    (by omega) (by omega) (x := [true, false]) rfl 3

example : readBit (classicalRun (moveInputCodes 3 2) (inputState 5 [false, true, false])) 1 =
    false := by
  simpa using classicalRun_moveInputCodes (W := 5) (xBase := 3) (ℓ := 2)
    (by omega) (by omega) (x := [true, false]) rfl 1

-- `copyQueryCodes` XORs selected output wires into `0 .. Q - 1`.
example : copyQueryCodes 3 2 2 [1, 0] = [(false, 0, [4]), (false, 1, [3])] := rfl

example : readBit (classicalRun (copyQueryCodes 3 2 2 [1, 0])
    (fun i : Fin 6 => decide (i.val = 4))) 0 = true := by
  rw [readBit_classicalRun_copyQueryCodes (W := 6) (xBase := 3) (z := 2) (Q := 2)
    [1, 0] (by omega) (by omega)]
  rfl

-- Reversing classical gates computes `classicalUnrun`.
example (gs : List GateCode) (h : IsClassical 4 gs) (Y : Fin 4 → Bool) :
    classicalRun (gs ++ gs.reverse) Y = Y := by
  rw [classicalRun_append, classicalRun_reverse, classicalUnrun_classicalRun h]

-- Coherent `.query` on a computational basis ket flips response wire `Q` when `Q` starts `false`.
example : Circuit.eval
    (OracleCircuit.toCircuit 4 (languageOracleTable {[true]} 3 1) [.query])
    (ket ![true, true, false, false]) =
    ket (Function.update ![true, true, false, false] ⟨3, by omega⟩ true) := by
  have h := eval_query_ket_of_response_false (Q := 3) (W := 4) {[true]} (by omega)
    (Y := ![true, true, false, false]) rfl
  have hbit : languageOracleBit {[true]}
      (fun i : Fin 3 => readBit (![true, true, false, false] : Fin 4 → Bool) i.val) = true := by
    have hd : decodeQueryWord (List.ofFn
        (fun i : Fin 3 => readBit (![true, true, false, false] : Fin 4 → Bool) i.val)) =
        some [true] := rfl
    rw [languageOracleBit_eq_of_decodeQueryWord hd]
    simp
  simpa [hbit] using h

-- Polynomial-time gate-list combinators instantiate cleanly on `encUnary`.
example : ComputableInPolyTime (fun n => moveInputCodes (n + 2) n) encUnary
    (encList encGateCode) :=
  computableInPolyTime_moveInputCodes (by fun_prop) (by fun_prop)

end CslibFrontierTests.OracleBQPReplayGates
