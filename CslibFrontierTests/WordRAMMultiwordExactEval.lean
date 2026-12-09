/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

-- Unfolds `addCode`, `subCode`, `truncSubCode`, `isZeroCode`, `eqCode`, `ltCode`, `mulCode`,
-- `bitwiseCode`, `shiftRightCode`, `shiftLeftCode`, `pow2Code`, and `divModCode` solely for
-- concrete `Code.eval` execution witnesses.
import all CslibFrontier.Computability.WordRAM.Multiword.Exact

/-!
# Concrete evaluation witnesses for runtime-width exact multiword arithmetic

Checks `Code.eval` execution at odd width `w = 3` (`radix 3 = 2`), multi-bit limb width `w = 6`
(`radix 6 = 8`) with nonzero sub-limb shifts and nonzero right-shift output, carry and borrow
propagation (including the borrow-branch radix-borrow output of `subCode` and both branches of
`truncSubCode`), fitting and overflowing `shiftLeftCode`, `pow2Code` up to the top representable
exponent `k = (d + 1) * (w / 2) - 1`, true and false comparison branches, `.and`/`.or`/`.xor` for
`bitwiseCode`, zero limb counts (`d = 0`, `m = 0`), narrow widths `w = 1` (`isZeroCode`, `eqCode`)
and `w = 0` (`ltCode`, `bitwiseCode`), and `divModCode` edge cases (`k = 1`, `k ≥ 2` with
normalization `s > 1`, trial-quotient overshoot by two, leading zero divisor limbs, `m < k`, and
zero dividend).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMMultiwordExactEval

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

private def evalIsZero (w d : ℕ) (a : List ℕ) : Option ℕ :=
  ((isZeroCode d).eval w 0 (mkData (d + 5) (writeSlice 4 a))).map fun p => p.1.regs (isZeroOut d)

private def evalEq (w d : ℕ) (a b : List ℕ) : Option ℕ :=
  let x := mkData (2 * d + 5) (writeSlice 4 a ++ writeSlice (4 + d) b)
  ((eqCode d).eval w 0 x).map fun p => p.1.regs (cmpOut d)

private def evalLt (w d : ℕ) (a b : List ℕ) : Option ℕ :=
  let x := mkData (2 * d + 5) (writeSlice 4 a ++ writeSlice (4 + d) b)
  ((ltCode d).eval w 0 x).map fun p => p.1.regs (cmpOut d)

private def evalMul (w m n : ℕ) (a b : List ℕ) : Option (List ℕ) :=
  let x := mkData (2 * (m + n) + 4) (writeSlice 4 a ++ writeSlice (4 + m) b)
  ((mulCode m n).eval w 0 x).map fun p => (Schoolbook.outputRegs m n).map p.1.regs

private def evalBitwise (w d : ℕ) (f : BinOp) (a b : List ℕ) : Option (List ℕ) :=
  let x := mkData (3 * d + 4) (writeSlice 4 a ++ writeSlice (4 + d) b)
  ((bitwiseCode f d).eval w 0 x).map fun p => (bitwiseOut d).map p.1.regs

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

/-- Odd width `w = 3` (`radix 3 = 2`): carry, borrow, both `truncSub` branches, and shifts. -/
example :
    evalAdd 3 3 [1, 1, 1] [1, 0, 0] = some ([0, 0, 0], 1) ∧
    evalSub 3 3 [0, 0, 1] [1, 0, 0] = some ([1, 1, 0], 0) ∧
    evalSub 3 3 [0, 1, 0] [1, 1, 0] = some ([1, 1, 1], 1) ∧
    evalTruncSub 3 3 [0, 0, 1] [1, 0, 0] = some ([1, 1, 0], 0) ∧
    evalTruncSub 3 3 [0, 1, 0] [1, 1, 0] = some ([0, 0, 0], 1) ∧
    evalShl 3 3 1 [1, 1, 0] = some ([0, 1, 1], 0) ∧
    (evalShl 3 3 1 [1, 0, 1]).map Prod.snd = some 1 ∧
    evalShl 3 3 7 [0, 0, 0] = some ([0, 0, 0], 0) ∧
    evalShr 3 3 5 [1, 1, 1] = some [0, 0, 0] ∧
    evalPow2 3 3 3 = some [0, 0, 0, 1] := by
  decide

/-- Multi-bit limb width `w = 6` (`radix 6 = 8`, `w / 2 = 3`) with nonzero sub-limb shifts, nonzero
right-shift output, and `pow2Code` at the top representable exponent `(d + 1) * (w / 2) - 1`. -/
example :
    evalShl 6 3 4 [5, 3, 0] = some ([0, 2, 7], 0) ∧
    (evalShl 6 3 4 [5, 4, 0]).map Prod.snd = some 1 ∧
    evalShr 6 3 4 [7, 5, 3] = some [6, 1, 0] ∧
    evalPow2 6 2 4 = some [0, 2, 0] ∧
    evalPow2 6 2 8 = some [0, 0, 4] ∧
    evalPow2 4 0 1 = some [2] := by
  decide

/-- Comparisons (true and false branches), multiplication, and `.and`/`.or`/`.xor` bitwise ops. -/
example :
    evalIsZero 3 2 [0, 0] = some 1 ∧
    evalIsZero 3 2 [0, 1] = some 0 ∧
    evalEq 3 2 [1, 0] [1, 0] = some 1 ∧
    evalEq 3 2 [1, 0] [0, 1] = some 0 ∧
    evalLt 3 2 [1, 0] [0, 1] = some 1 ∧
    evalLt 3 2 [1, 0] [1, 0] = some 0 ∧
    evalLt 3 2 [0, 1] [1, 0] = some 0 ∧
    evalMul 3 2 3 [1, 1] [1, 0, 1] = some [1, 1, 1, 1, 0] ∧
    evalBitwise 3 3 .and [1, 0, 1] [1, 1, 0] = some [1, 0, 0] ∧
    evalBitwise 3 3 .or [1, 0, 1] [1, 1, 0] = some [1, 1, 1] ∧
    evalBitwise 3 3 .xor [1, 0, 1] [1, 1, 0] = some [0, 1, 1] := by
  decide

/-- Degenerate limb counts (`d = 0`, `m = 0`) and narrow widths (`w = 1`, `w = 0`). -/
example :
    evalAdd 2 0 [] [] = some ([], 0) ∧
    evalSub 2 0 [] [] = some ([], 0) ∧
    evalTruncSub 2 0 [] [] = some ([], 0) ∧
    evalIsZero 1 0 [] = some 1 ∧
    evalIsZero 1 2 [0, 0] = some 1 ∧
    evalEq 1 0 [] [] = some 1 ∧
    evalEq 1 2 [0, 0] [0, 0] = some 1 ∧
    evalLt 0 0 [] [] = some 0 ∧
    evalLt 0 2 [0, 0] [0, 0] = some 0 ∧
    evalBitwise 0 0 .xor [] [] = some [] ∧
    evalBitwise 0 2 .and [0, 0] [0, 0] = some [0, 0] ∧
    evalShr 2 0 1 [] = some [] ∧
    evalShl 2 0 1 [] = some ([], 0) ∧
    evalPow2 2 0 0 = some [1] ∧
    evalMul 2 0 2 [] [1, 0] = some [0, 0] ∧
    evalDivMod 2 0 2 [] [1, 0] = some ([], [0, 0]) := by
  decide

/-- Minimum width `w = 2` (`radix 2 = 2`, `s = 1`): `7 / 3 = 2` rem `1`. -/
example : evalDivMod 2 3 2 [1, 1, 1] [1, 1] = some ([0, 1, 0], [1, 0]) := by decide +kernel

/-- Zero dividend (`w = 4`, `0 / 7 = 0` rem `0`). -/
example : evalDivMod 4 2 2 [0, 0] [3, 1] = some ([0, 0], [0, 0]) := by decide +kernel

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

end CslibFrontierTests.WordRAMMultiwordExactEval
