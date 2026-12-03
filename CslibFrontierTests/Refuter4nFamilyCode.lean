/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.FamilyCode
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.FamilyCode

/-!
# Tests for the family code of the packed `4n - 9d` refuter

`familyCode` is executed with `Code.eval` on memory images of hand-written packed states, one for
every case of the family, and its six result registers are compared with `pFamilyWords`.

* The packed states are the fixtures of the packed-candidates tests
  (`CslibFrontierTests.Refuter4nPackedCandidates`), written out as words: a constant output, a
  parameter output with and without a pivot, an auxiliary output over no gates with and without a
  pair, the Case 5a gate with the paired argument left and right, and the minimal gate with a
  node and with a constant as first argument. The Case 5a gate comes in the four combinations of
  the side of the paired argument and its place in the pair. They are not shown valid here: the
  tests check that the program computes `pFamilyWords`, which `exec_familyCode` proves on the
  image of every valid terminal represented state.
* `famCheck` runs the program from registers filled with junk, at width `12`, and checks the six
  registers, the instruction count against `familyTime`, the four registers of the image, and the
  cells of the image.
* `pointCheck` runs `familyCode` and then `candidateCode d` at every index, and compares the
  point register with `pCandidateWord` of the assignment word of `pFamilyWords`: this executes
  both pins of the candidate code.

The Case 5a branch is exercised here only: no run of the refuter on the circuits of the refuter
tests ends in a state of that case.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nFamilyCode

open Cslib Cslib.WordRAM Cslib.Algorithms.WordRAM.Refuter4n

/-! ### Packed states -/

/-- `k` junk rows. -/
def rows (k : ℕ) : List GateRow := List.replicate k ⟨0, 0, 0⟩

/-- A constant output; one pair. -/
def pConst : PackedState := ⟨7, 0, 0, rows 3, [], 2, [(1, 2)], [1, 6, 13]⟩
/-- A parameter output with a pivot. -/
def pParam : PackedState := ⟨7, 0, 0, rows 3, [], 7, [(1, 2)], [1, 6, 13]⟩
/-- A parameter output that is a first member: no pivot. -/
def pParamFst : PackedState := ⟨7, 0, 0, rows 3, [], 4, [(1, 2)], [1, 6, 13]⟩
/-- An auxiliary output over no gates. -/
def pAux : PackedState := ⟨7, 24, 0, rows 5, [109, 85], 10, [], [1, 6, 37]⟩
/-- An auxiliary output over no gates, with a pair. -/
def pAuxPair : PackedState := ⟨7, 24, 0, rows 5, [109, 85], 11, [(0, 5)], [1, 6, 37]⟩
/-- The Case 5a gate, the paired argument on the left. -/
def pAnd : PackedState :=
  ⟨15, 0, 112, rows 4 ++ [⟨8, 3, 7⟩, ⟨8, 6, 4⟩, ⟨8, 2, 4⟩], [], 16, [(0, 2)], [9, 130, 6, 8]⟩
/-- The Case 5a gate, the paired argument on the right. -/
def pAndRight : PackedState :=
  ⟨15, 0, 112, rows 4 ++ [⟨8, 3, 7⟩, ⟨8, 6, 5⟩, ⟨4, 2, 4⟩], [], 16, [(3, 5)], [9, 130, 6, 8]⟩
/-- The Case 5a gate, the paired argument on the left and second in its pair. -/
def pAndSnd : PackedState :=
  ⟨15, 0, 112, rows 4 ++ [⟨8, 3, 7⟩, ⟨8, 6, 4⟩, ⟨8, 2, 4⟩], [], 16, [(2, 0)], [9, 130, 6, 8]⟩
/-- The Case 5a gate, the paired argument on the right and first in its pair. -/
def pAndRightFst : PackedState :=
  ⟨15, 0, 112, rows 4 ++ [⟨8, 3, 7⟩, ⟨8, 6, 5⟩, ⟨4, 2, 4⟩], [], 16, [(5, 3)], [9, 130, 6, 8]⟩
/-- The minimal gate. -/
def pMin : PackedState := ⟨7, 0, 8, rows 3 ++ [⟨2, 2, 3⟩], [], 11, [], [1, 6, 21]⟩
/-- The minimal gate, arguments swapped. -/
def pMinLeft : PackedState := ⟨7, 0, 8, rows 3 ++ [⟨8, 3, 2⟩], [], 11, [], [1, 6, 21]⟩
/-- The minimal gate with a constant first argument. -/
def pMinConst : PackedState := ⟨7, 0, 8, rows 3 ++ [⟨8, 1, 3⟩], [], 11, [], [1, 6, 21]⟩

/-! ### The checks -/

/-- The memory image of `P` at the base address `b`, an input with no line and the output wire
`0` in the cells `2` and `3` (read by the candidate code only; the family code reads no cell below
the base), junk elsewhere. -/
def imageMem (b N E : ℕ) (P : PackedState) (a : ℕ) : ℕ :=
  let n := P.phiRows.length
  if a = 2 ∨ a = 3 then 0
  else if a < b then 7 * a + 3
  else if a = b then P.params
  else if a = b + 1 then P.aux
  else if a = b + 2 then P.gates
  else if a = b + 3 then P.out
  else if a = b + 4 then P.pairs.length
  else if a < b + 5 + 3 * N then
    let r := P.gateRows.getD ((a - (b + 5)) / 3) ⟨0, 0, 0⟩
    if (a - (b + 5)) % 3 = 0 then r.tt else if (a - (b + 5)) % 3 = 1 then r.left else r.right
  else if a < b + 5 + 3 * N + E then P.eqnRows.getD (a - (b + 5 + 3 * N)) 0
  else if a < b + 5 + 3 * N + E + n then P.phiRows.getD (a - (b + 5 + 3 * N + E)) 0
  else if a < b + 5 + 3 * N + E + n + 2 * P.pairs.length then
    let c := P.pairs.getD ((a - (b + 5 + 3 * N + E + n)) / 2) (0, 0)
    if (a - (b + 5 + 3 * N + E + n)) % 2 = 0 then c.1 else c.2
  else 5 * a + 1

/-- Junk registers, with the four registers of the image. -/
def start (b N E : ℕ) (P : PackedState) : Data 48 :=
  ⟨fun i => if i = SReg.base then b else if i = SReg.argN then N else if i = SReg.numE then E
    else if i = SReg.numIn then P.phiRows.length else 31 * i.val + 5, imageMem b N E P⟩

/-- Run `familyCode` on the image of `P` at base `20` and width `12`: the six registers hold
`pFamilyWords N E P`, the count is within `familyTime N E`, the four registers of the image and
the cells of the image are kept. -/
def famCheck (N E : ℕ) (P : PackedState) : Bool :=
  let x := start 20 N E P
  let W := pFamilyWords N E P
  match familyCode.eval 12 2000 x with
  | some (y, t) =>
    decide ((⟨y.regs SReg.free, y.regs SReg.fixed, y.regs SReg.pin₁, y.regs SReg.row₁,
      y.regs SReg.pin₂, y.regs SReg.row₂⟩ : FamilyWords) = W) && decide (t ≤ familyTime N E) &&
      y.regs SReg.base == 20 && y.regs SReg.argN == N && y.regs SReg.numE == E &&
      y.regs SReg.numIn == P.phiRows.length &&
      (List.range (20 + 5 + 3 * N + E + P.phiRows.length + 2 * N)).all fun a => y.mem a == x.mem a
  | none => false

#guard famCheck 3 0 pConst && famCheck 3 0 pParam && famCheck 3 0 pParamFst
#guard famCheck 5 2 pAux && famCheck 5 2 pAuxPair
#guard famCheck 7 0 pAnd && famCheck 7 0 pAndRight
#guard famCheck 7 0 pAndSnd && famCheck 7 0 pAndRightFst
#guard famCheck 4 0 pMin && famCheck 4 0 pMinLeft && famCheck 4 0 pMinConst

/-- Run `familyCode` and then `candidateCode d` at every index `i < 2 ^ d` on the image of `P`:
`SReg.point` holds the point word of the assignment word of `pFamilyWords` at `i`, and
`SReg.value` bit `0` of that word (the input has no line and the output wire `0`). -/
def pointCheck (N E d : ℕ) (P : PackedState) : Bool :=
  match familyCode.eval 12 2000 (start 20 N E P) with
  | some (y, _) => (List.range (2 ^ d)).all fun i =>
      match (candidateCode d).eval 12 2000 (y.set SReg.index i) with
      | some (z, t) =>
        z.regs SReg.point == pCandidateWord N P ((pFamilyWords N E P).assign N d i) &&
          z.regs SReg.value == z.regs SReg.point % 2 &&
          decide (t ≤ pointTime N P.phiRows.length + circuitEvalTime 0)
      | none => false
  | none => false

-- no pin, one pin, and two pins (the Case 5a gate, all four combinations)
#guard pointCheck 3 0 2 pConst && pointCheck 3 0 2 pParam && pointCheck 5 2 2 pAux
#guard pointCheck 7 0 2 pAnd && pointCheck 7 0 3 pAndRight
#guard pointCheck 7 0 1 pAndSnd && pointCheck 7 0 2 pAndRightFst
#guard pointCheck 4 0 0 pMin && pointCheck 4 0 2 pMinLeft

end CslibFrontierTests.Refuter4nFamilyCode
