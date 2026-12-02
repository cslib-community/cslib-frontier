/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.RunCode
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.RunCode

/-!
# Tests for the run of the packed `4n - 9d` refuter

`runCode` is executed with `Code.eval` from the input words `encode C` of small circuits, and the
final memory is compared with the terminal state of the run `refuterLoop` of the refuter:

* `repB` checks the words of the image at the addresses of `layout C` against a state: the three
  masks, the output code, the number of pair records and the records as a set, the row of every
  gate, the word of every equation and a clear alive flag in every other equation word, and the
  rows of the parameter map on a list of assignments of the names.
* `runCheck` runs the program and checks `repB` for the terminal state, the instruction count
  (pinned, and at most `runTime C`), the four registers of the layout, the tag `11` and the limit
  at the exit, the input cells, and zero in the `50` cells from `runEnd C` on.

The circuits: no line on `2` and on `100` bits, one constant line on no input and the three-line
circuit of the input layout tests (the loop runs no iteration), and eight circuits of one to four
AND, OR and XOR lines whose runs take `1` to `4` steps, with nine of the eleven step tags (all
but `2` and `7`).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nRunCode

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Algorithms.WordRAM.Refuter4n

/-- The states of the refuter. -/
abbrev RState := Cslib.Circuits.Boolean.AffineDisperser4n.State

/-! ### Circuits -/

/-- No line on `2` bits: the output is `x₀`. -/
def projCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.empty, fun _ => Wire.input ⟨0, by decide⟩⟩

/-- No line on `100` bits: the output is `x₀`. -/
def proj100Circuit : Circuit (fullSignature 2 Bool) 100 1 :=
  ⟨Program.empty, fun _ => Wire.input ⟨0, by decide⟩⟩

/-- No inputs and one constant line `g₀ = true`. -/
def constCircuit : Circuit (fullSignature 2 Bool) 0 1 :=
  ⟨(Program.empty : Program (fullSignature 2 Bool) 0 0).gate ⟨FullOp.con true, fun i => i.elim0⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- One XOR line on `3` bits (gate name `3`). -/
def xor3Circuit : Circuit (fullSignature 2 Bool) 3 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
      fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- Three lines on `2` bits: `g₀ = ¬x₀`, `g₁ = g₀ ∧ x₁` and the constant `g₂ = true`; the output
is `g₁`. -/
def mixCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  let p1 := (Program.empty : Program (fullSignature 2 Bool) 2 0).gate
    ⟨FullOp.fn fun xs => !xs 0, fun _ => Wire.input ⟨0, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.con true, fun i => i.elim0⟩
  ⟨p3, fun _ => Wire.gate ⟨1, by decide⟩⟩

/-- Three AND lines on `4` bits: `g₀ = x₀ ∧ x₂`, `g₁ = x₁ ∧ x₃`, `g₂ = g₀ ∧ g₁`; the output is
`g₂`. -/
def and3Circuit : Circuit (fullSignature 2 Bool) 4 1 :=
  let p0 : Program (fullSignature 2 Bool) 4 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨1, by decide⟩ else Wire.input ⟨3, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.gate ⟨1, by decide⟩⟩
  ⟨p3, fun _ => Wire.gate ⟨2, by decide⟩⟩

/-- One degenerate line on `2` bits: `g₀ = x₀ ∧ x₀`; the output is `g₀`. -/
def degCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 && xs 1, fun _ => Wire.input ⟨0, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- Three lines on `3` bits (six names): `g₀ = x₀ ⊕ x₁`, `g₁ = x₁ ⊕ x₂`, `g₂ = g₀ ∧ g₁`;
the output is `g₂`. -/
def xorXorAndCircuit : Circuit (fullSignature 2 Bool) 3 1 :=
  let p0 : Program (fullSignature 2 Bool) 3 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨1, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.gate ⟨1, by decide⟩⟩
  ⟨p3, fun _ => Wire.gate ⟨2, by decide⟩⟩

/-- Three lines on `4` bits: `g₀ = x₃ ∧ x₀`, `g₁ = g₀ ⊕ x₀`, `g₂ = g₀ ∧ x₀`; the output is `g₂`, so
`g₁` is dead. -/
def deadCircuit : Circuit (fullSignature 2 Bool) 4 1 :=
  let p0 : Program (fullSignature 2 Bool) 4 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨3, by decide⟩ else Wire.input ⟨0, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.input ⟨0, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.input ⟨0, by decide⟩⟩
  ⟨p3, fun _ => Wire.gate ⟨2, by decide⟩⟩

/-- Four lines on `3` bits: `g₀ = x₂ ⊕ x₀`, `g₁ = x₂ ∧ g₀`, `g₂ = x₀ ∨ x₂`, `g₃ = g₂ ∨ g₁`;
the output is `g₃`. -/
def swapCircuit : Circuit (fullSignature 2 Bool) 3 1 :=
  let p0 : Program (fullSignature 2 Bool) 3 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨2, by decide⟩ else Wire.input ⟨0, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨2, by decide⟩ else Wire.gate ⟨0, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 || xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p4 := p3.gate ⟨FullOp.fn fun xs => xs 0 || xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨2, by decide⟩ else Wire.gate ⟨1, by decide⟩⟩
  ⟨p4, fun _ => Wire.gate ⟨3, by decide⟩⟩

/-- Four lines on `4` bits: `g₀ = x₀ ∨ x₂`, `g₁ = x₁ ∧ x₀`, `g₂ = g₁ ⊕ x₂`, `g₃ = g₀ ∧ g₂`;
the output is `g₃`. -/
def pairAndCircuit : Circuit (fullSignature 2 Bool) 4 1 :=
  let p0 : Program (fullSignature 2 Bool) 4 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 || xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨1, by decide⟩ else Wire.input ⟨0, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨1, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p4 := p3.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.gate ⟨2, by decide⟩⟩
  ⟨p4, fun _ => Wire.gate ⟨3, by decide⟩⟩

/-- Four lines on `4` bits: `g₀ = x₂ ⊕ x₀`, `g₁ = g₀ ⊕ g₀`, `g₂ = x₀ ∨ x₂`, `g₃ = g₂ ∧ g₀`;
the output is `g₃`. -/
def shareCircuit : Circuit (fullSignature 2 Bool) 4 1 :=
  let p0 : Program (fullSignature 2 Bool) 4 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨2, by decide⟩ else Wire.input ⟨0, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.gate ⟨0, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 || xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p4 := p3.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨2, by decide⟩ else Wire.gate ⟨0, by decide⟩⟩
  ⟨p4, fun _ => Wire.gate ⟨3, by decide⟩⟩

/-! ### The checks -/

/-- The terminal state of the run of the refuter on `C`. -/
def terminal {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) : RState n :=
  refuterLoop (initialState C) (refuterMeasure (initialState C))

/-- The number of steps of the run of the refuter on `C`. -/
def steps {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  (refuterRun (initialState C) (refuterMeasure (initialState C)) 0).2

/-- The tag of a step. -/
def tagOf : StepChoice → ℕ
  | .deleteConstantGate _ => 0
  | .deleteDeadGate _ => 1
  | .deleteShortEqn _ => 2
  | .deleteUnitParam _ _ => 3
  | .moveAffine _ => 4
  | .degeneratePair _ => 5
  | .partnersShareChild _ => 6
  | .pairInSystem _ => 7
  | .andOnPair _ _ => 8
  | .swapAuxIn _ => 9
  | .pairCreation _ => 10

/-- The tags of the steps of the run of the refuter on `C`, in order. -/
def tags {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) : List ℕ :=
  (List.range (steps C)).filterMap fun k =>
    (chooseStep? (loopStep^[k] (initialState C))).map tagOf

/-- The value of the packed row `r` on the names below `N`: the constant bit `N` plus the values
of the names in the row (`rowEval`, as a fold). -/
def rowVal (N r : ℕ) (val : ℕ → Bool) : Bool :=
  (List.range N).foldl (fun acc j => acc ^^ (r.testBit j && val j)) (r.testBit N)

/-- The words in `mem` at the addresses of `layout C` are the encodings of the state `S` as `Rep`
states them: the masks, the output code, the number of pair records and the set of the records,
the row of every gate, the word of every equation (alive) and a clear alive flag in every other
equation word, and the rows of the parameter map on the assignments `val j = v.testBit j` for `v`
in `vs`. Not checked: the bounds on gate rows and equation words, junk or not, and the order and
multiplicity of the pair records (they are compared as a set). -/
def repB {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (S : RState n) (mem : ℕ → ℕ)
    (vs : List ℕ) : Bool :=
  let L := layout C
  let N := nameBound C
  let E := eqnBound C
  mem L.base == maskOf S.params && mem (L.base + 1) == maskOf S.aux &&
    mem (L.base + 2) == maskOf S.gates && mem (L.base + 3) == litCode S.out &&
    mem (L.base + 4) == S.pairs.card &&
    (List.range N).all (fun J => decide (J ∉ S.gates) ||
      (mem (L.rowAddr J 0) == (rowOf (S.gate J)).tt &&
        mem (L.rowAddr J 1) == (rowOf (S.gate J)).left &&
        mem (L.rowAddr J 2) == (rowOf (S.gate J)).right)) &&
    (List.range E).all (fun e => if e ∈ S.eqns then mem (L.eqnAddr e) == eqnWord N (S.eqn e) true
      else !(mem (L.eqnAddr e)).testBit (N + 1)) &&
    decide (((List.range S.pairs.card).map fun k =>
      (mem (L.pairAddr k 0), mem (L.pairAddr k 1))).toFinset = S.pairs.image pairCode) &&
    vs.all fun v => (List.finRange n).all fun i =>
      S.phi (fun j => v.testBit j) i == rowVal N (mem (L.phiAddr i)) fun j => v.testBit j

/-- Run `runCode` on the input of `C` at width `w`, each loop at most `fuel` iterations per
entry, and check the final memory against the terminal state of the refuter (`repB`, with the
assignments `vs`), the instruction count (equal to `count`, at most `runTime C`), the registers
`Reg.base`,
`Reg.argN`, `Reg.numE`, `Reg.numIn`, the tag `11` in `Reg.argA` and the limit `11` at the exit,
the input cells and zero in the `50` cells from `runEnd C` on. -/
def runCheck {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (w fuel : ℕ) (vs : List ℕ)
    (count : ℕ) : Bool :=
  let x₀ : Data 32 := .init (encode C)
  match runCode.eval w fuel x₀ with
  | some (y, t) => t == count && decide (t ≤ runTime C) && repB C (terminal C) y.mem vs &&
      y.regs Reg.base == (layout C).base && y.regs Reg.argN == nameBound C &&
      y.regs Reg.numE == eqnBound C && y.regs Reg.numIn == n &&
      y.regs Reg.argA == 11 && y.regs chooseLimit == 11 &&
      (List.range (layout C).base).all (fun a => y.mem a == x₀.mem a) &&
      (List.range 50).all fun a => y.mem (runEnd C + a) == 0
  | none => false

/-- The final memory of `runCode` on the input of `C` holds the image of the state `S`. -/
def endsAt {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (S : RState n) (w fuel : ℕ)
    (vs : List ℕ) : Bool :=
  match runCode.eval w fuel (.init (encode C) : Data 32) with
  | some (y, _) => repB C S y.mem vs
  | none => false

/-- All assignments of `k` names. -/
def allVals (k : ℕ) : List ℕ :=
  List.range (2 ^ k)

/-! ### The entry block -/

-- from `n = 3` in cell `1` and `s = 2` in cell `2`, with junk registers
#guard
  let x₀ : Data 32 := ⟨fun i => 90 + i.val, fun a => if a = 1 then 3 else if a = 2 then 2 else 77⟩
  match enterCode.eval 7 0 x₀ with
  | some (y, t) => t == enterTime && y.regs Reg.numIn == 3 && y.regs Reg.argN == 5 &&
      y.regs Reg.numE == 29 && y.regs Reg.base == 10 && (List.range 20).all fun a =>
        y.mem a == x₀.mem a
  | none => false

/-! ### Runs with no step

The last argument of `runCheck` is the instruction count of the execution; `runTime` is `227510`
for `projCircuit` and `3029685` for `xor3Circuit`. -/

#guard steps projCircuit == 0 && steps proj100Circuit == 0 && steps constCircuit == 0 &&
  steps mixCircuit == 0
#guard runCheck projCircuit 7 40 (allVals 2) 366
#guard runCheck constCircuit 7 40 (allVals 1) 285
-- three lines (unary, binary, constant) and no step
#guard runCheck mixCircuit 7 80 (allVals 6) 3045
-- `n = 100`: width `102`, masks of `100` bits, `500` equation words
#guard runCheck proj100Circuit 102 600 [0, 1, 2 ^ 100 - 1, 2 ^ 99 + 5, 0x5555555555555555] 13008
#guard runTime projCircuit == 227510 && runTime xor3Circuit == 3029685

/-! ### Runs with steps

The steps of the reference run `refuterLoop` and their tags: `(D1)` (`0`), `(D2)` (`1`), `(D4)`
(`3`), the move of an affine gate (`4`), a degenerate pair (`5`), partners that share a child
(`6`), an AND on a pair (`8`, two arguments), `swapAuxIn` (`9`) and pair creation (`10`). The tags
`2` (`(D3)`) and `7` (a pair in the system) do not occur in these runs; the step programs of all
tags are run on images in `Refuter4nPackedCode`, and the choice of every tag in
`Refuter4nPackedChoose`. That the program made these steps is checked through the final image
(`runCheck`, `endsAt`) and the pinned instruction counts. -/

#guard (steps xor3Circuit, tags xor3Circuit) == (2, [4, 3])
#guard (steps degCircuit, tags degCircuit) == (1, [0])
#guard (steps xorXorAndCircuit, tags xorXorAndCircuit) == (4, [4, 3, 4, 3])
#guard (steps and3Circuit, tags and3Circuit) == (1, [10])
#guard (steps deadCircuit, tags deadCircuit) == (2, [1, 10])
#guard (steps swapCircuit, tags swapCircuit) == (4, [4, 9, 10, 5])
#guard (steps pairAndCircuit, tags pairAndCircuit) == (2, [10, 8])
#guard (steps shareCircuit, tags shareCircuit) == (4, [0, 4, 10, 6])

#guard runCheck xor3Circuit 7 60 (allVals 5) 13201
-- the image at the end is the image of the second iterate, not of an earlier one: the loop ran
#guard (List.range 3).map (fun k =>
  endsAt xor3Circuit (loopStep^[k] (initialState xor3Circuit)) 7 60 (allVals 5)) ==
    [false, false, true]
#guard runCheck degCircuit 7 60 (allVals 4) 1471
-- six names at the width `8`: the first case of the large branch of `fits_runEnd`
#guard runCheck xorXorAndCircuit 8 80 (allVals 7) 50979
#guard runCheck and3Circuit 9 100 (allVals 8) 7675
#guard runCheck deadCircuit 9 100 (allVals 8) 9657
#guard runCheck swapCircuit 9 100 (allVals 8) 37552
#guard runCheck pairAndCircuit 10 120 (allVals 9) 23610
#guard runCheck shareCircuit 10 120 (allVals 9) 25539

end CslibFrontierTests.Refuter4nRunCode
