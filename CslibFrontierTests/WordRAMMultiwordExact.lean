/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

-- Unfolds the opaque `*Code` programs solely to evaluate `Code.eval` on concrete witnesses.
import all CslibFrontier.Computability.WordRAM.Multiword.Exact
public import CslibFrontier.Computability.WordRAM.Multiword.Exact
public import CslibFrontier.Computability.WordRAM.MapOp

/-!
# Boundary witnesses for runtime-width exact multiword arithmetic

Checks concrete `Code.eval` execution at odd width `w = 3` (`radix 3 = 2`), carry and borrow
propagation, fitting and overflowing `shiftLeftCode`, zero shifted past capacity, `pow2Code` at the
top exponent `k = d * (w / 2)`, non-aligned `(m, n)` division/remainder (`k = 1`, `k ≥ 2` with
normalization `s > 1`, `k ≥ 2` where the trial quotient overshoots by two, leading zero divisor
limbs, and `m < k`), plus `ExecBounded.of_execWithin_regOnly` and `Basis.Simulates.exactStandard`
transport.
-/

namespace CslibFrontierTests.WordRAMMultiwordExact

open Cslib.WordRAM Cslib.WordRAM.Multiword Cslib.WordRAM.Multiword.Exact

private def mkData (r : ℕ) (entries : List (ℕ × ℕ)) : Data r :=
  ⟨fun i => (entries.find? fun p => p.1 == i.val).map Prod.snd |>.getD 0, fun _ => 0⟩

private def writeSlice (start : ℕ) (vals : List ℕ) : List (ℕ × ℕ) :=
  vals.mapIdx fun i v => (start + i, v)

private def evalAdd (w d : ℕ) (a b : List ℕ) : Option (List ℕ × ℕ) :=
  let x := mkData (3 * d + 5) (writeSlice 4 a ++ writeSlice (4 + d) b)
  ((addCode d).eval w 0 x).map fun (y, _) => ((binFlagOut d).map y.regs, y.regs (binFlagBit d))

private def evalSub (w d : ℕ) (a b : List ℕ) : Option (List ℕ × ℕ) :=
  let x := mkData (3 * d + 5) (writeSlice 4 a ++ writeSlice (4 + d) b)
  ((subCode d).eval w 0 x).map fun (y, _) => ((binFlagOut d).map y.regs, y.regs (binFlagBit d))

private def evalTruncSub (w d : ℕ) (a b : List ℕ) : Option (List ℕ × ℕ) :=
  let x := mkData (3 * d + 5) (writeSlice 4 a ++ writeSlice (4 + d) b)
  ((truncSubCode d).eval w 0 x).map fun (y, _) => ((binFlagOut d).map y.regs, y.regs (binFlagBit d))

private def evalShl (w d sh : ℕ) (a : List ℕ) : Option (List ℕ × ℕ) :=
  let x := mkData (2 * d + 6) (writeSlice 4 a ++ [(4 + d, sh)])
  ((shiftLeftCode d).eval w 0 x).map fun (y, _) => ((shlOut d).map y.regs, y.regs (shlOverflow d))

private def evalShr (w d sh : ℕ) (a : List ℕ) : Option (List ℕ) :=
  let x := mkData (2 * d + 5) (writeSlice 4 a ++ [(4 + d, sh)])
  ((shiftRightCode d).eval w 0 x).map fun (y, _) => (shrOut d).map y.regs

private def evalPow2 (w d k : ℕ) : Option (List ℕ) :=
  let x := mkData (d + 6) [(4, k)]
  ((pow2Code d).eval w 0 x).map fun (y, _) => (pow2Out d).map y.regs

private def evalDivMod (w m n : ℕ) (u v : List ℕ) : Option (List ℕ × List ℕ) :=
  let x := mkData (divModRegs m n) (writeSlice 4 u ++ writeSlice (4 + m) v)
  ((divModCode m n).eval w 0 x).map fun (y, _) =>
    ((divModQuot m n).map y.regs, (divModRem m n).map y.regs)

/-- Odd width `w = 3` (`radix 3 = 2`): carry, borrow, truncating sub, shifts, and top `pow2`. -/
example :
    evalAdd 3 3 [1, 1, 1] [1, 0, 0] = some ([0, 0, 0], 1) ∧
    evalSub 3 3 [0, 0, 1] [1, 0, 0] = some ([1, 1, 0], 0) ∧
    (evalSub 3 3 [0, 1, 0] [1, 1, 0]).map Prod.snd = some 1 ∧
    evalTruncSub 3 3 [0, 1, 0] [1, 1, 0] = some ([0, 0, 0], 1) ∧
    evalShl 3 3 1 [1, 1, 0] = some ([0, 1, 1], 0) ∧
    (evalShl 3 3 1 [1, 0, 1]).map Prod.snd = some 1 ∧
    evalShl 3 3 7 [0, 0, 0] = some ([0, 0, 0], 0) ∧
    evalShr 3 3 5 [1, 1, 1] = some [0, 0, 0] ∧
    evalPow2 3 3 3 = some [0, 0, 0, 1] := by
  decide

/-- Comparisons, multiplication, and bitwise ops at width `w = 3` (`radix 3 = 2`). -/
example :
    ((isZeroCode 2).eval 3 0 (mkData 7 (writeSlice 4 [0, 0]))).map
      (fun p => p.1.regs (isZeroOut 2)) = some 1 ∧
    ((isZeroCode 2).eval 3 0 (mkData 7 (writeSlice 4 [0, 1]))).map
      (fun p => p.1.regs (isZeroOut 2)) = some 0 ∧
    ((eqCode 2).eval 3 0 (mkData 9 (writeSlice 4 [1, 0] ++ writeSlice 6 [1, 0]))).map
      (fun p => p.1.regs (cmpOut 2)) = some 1 ∧
    ((ltCode 2).eval 3 0 (mkData 9 (writeSlice 4 [1, 0] ++ writeSlice 6 [0, 1]))).map
      (fun p => p.1.regs (cmpOut 2)) = some 1 ∧
    ((mulCode 2 3).eval 3 0 (mkData 14 (writeSlice 4 [1, 1] ++ writeSlice 6 [1, 0, 1]))).map
      (fun p => (Schoolbook.outputRegs 2 3).map p.1.regs) = some [1, 1, 1, 1, 0] ∧
    ((bitwiseCode .xor 3).eval 3 0
      (mkData 13 (writeSlice 4 [1, 0, 1] ++ writeSlice 7 [1, 1, 0]))).map
      (fun p => (bitwiseOut 3).map p.1.regs) = some [0, 1, 1] := by
  decide

/-- Minimum width `w = 2` (`radix 2 = 2`, `s = 1`): `7 / 3 = 2` rem `1`. -/
example : evalDivMod 2 3 2 [1, 1, 1] [1, 1] = some ([0, 1, 0], [1, 0]) := by decide +kernel

/-- Effective single-limb divisor (`k = 1`) with a leading zero limb: `27 / 3 = 9` rem `0`. -/
example : evalDivMod 4 3 2 [3, 2, 1] [3, 0] = some ([1, 2, 0], [0, 0]) := by decide +kernel

/-- Multi-limb divisor with normalization factor `s = 4 > 1` (`w = 6`, `radix 6 = 8`). -/
example : evalDivMod 6 3 2 [5, 7, 2] [3, 1] = some ([1, 2, 0], [2, 0]) := by decide +kernel

/-- Trial quotient overshoot by two (`w = 6`, `radix 6 = 8`, `224 / 39 = 5` rem `29`). -/
example : evalDivMod 6 3 2 [0, 4, 3] [7, 4] = some ([5, 0, 0], [5, 3]) := by decide +kernel

/-- Non-aligned `(3, 4)` divisor with two leading zero limbs (`w = 4`, `59 / 9 = 6` rem `5`). -/
example : evalDivMod 4 3 4 [3, 2, 3] [1, 2, 0, 0] = some ([2, 1, 0], [1, 1, 0, 0]) := by
  decide +kernel

/-- Dividend shorter than effective divisor (`m = 2 < n = 3`). -/
example : evalDivMod 4 2 3 [3, 2] [1, 0, 1] = some ([0, 0], [3, 2, 0]) := by decide +kernel

/-- Lifting to any frontier `L` and transport along `Basis.Simulates.exactStandard`. -/
public theorem divMod_exactStandard_transport {w L m n : ℕ} (hw : 2 ≤ w) (x : Data (divModRegs m n))
    (hu : Bounded (radix w) x (divModDividend m n))
    (hv : Bounded (radix w) x (divModDivisor m n))
    (hv_pos : 0 < value (radix w) x (divModDivisor m n)) :
    ∃ y, ExecBounded w L ((divModCode m n).mapSimulates Basis.Simulates.exactStandard)
        x y (divModSteps m n) ∧
      value (radix w) y (divModQuot m n) =
        value (radix w) x (divModDividend m n) / value (radix w) x (divModDivisor m n) ∧
      value (radix w) y (divModRem m n) =
        value (radix w) x (divModDividend m n) % value (radix w) x (divModDivisor m n) := by
  obtain ⟨y, hy, _, _, hq, hr, _⟩ := divModCode_exec hw m n x hu hv hv_pos
  exact ⟨y, (ExecBounded.of_execWithin_regOnly (divModCode_isRegOnlyCode m n) hy).mapSimulates
    Basis.Simulates.exactStandard, hq, hr⟩

end CslibFrontierTests.WordRAMMultiwordExact
