/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCandidates
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCandidates
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedApply
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedApply

/-!
# Tests for the packed candidates of the `4n - 9d` refuter

Both sides of `Rep.candidates_eq` are computed on hand-written terminal states, one for each case
of `candidateFamily`: a constant output, a parameter output that is free (a pivot) and one that is
the first member of a pair (no pivot), an auxiliary output over no gates (the affine
representation), the Case 5a gate with the paired argument on the left and on the right, and the
minimal gate. Each is run for `d = 0, …, 4`, so with no free parameter read, with some, and with
more index bits than free parameters. The hand-written states are not shown to satisfy
`State.Valid`: they test that the definitions agree. Three further fixtures are not valid terminal
states and are marked where they occur: a pair next to an auxiliary output and a constant argument
of the minimal gate (both checked not to be terminal), and a pair with a member outside the
parameters, which is the one way to reach the `none` branch. The two sides still agree on them.
The run fixtures are states the theorem applies to: the terminal state of the run of the refuter
on one XOR gate, packed by `pApplyStep` from `initialPacked` (two steps; the first two states of
the run are checked not to be terminal), and the initial state of a circuit with no gate (no
step). The words of the assignment, the bit order of the index and the word fit are checked on
explicit values.
-/

set_option linter.hashCommand false

public section

namespace CslibFrontierTests.Refuter4nPackedCandidates

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Algorithms.WordRAM.Refuter4n Cslib.Algorithms.WordRAM.XORSATDense

/-- The packed state of `S` at the bounds `N` and `E`, with the pairs listed in `prs` and the rows
`W` of the parameter map. -/
def pack {n : ℕ} (N E : ℕ) (S : State n) (prs : List ZeroPair) (W : List ℕ) : PackedState where
  params := maskOf S.params
  aux := maskOf S.aux
  gates := maskOf S.gates
  gateRows := (List.range N).map fun J => if J ∈ S.gates then rowOf (S.gate J) else ⟨0, 0, 0⟩
  eqnRows := (List.range E).map fun e => if e ∈ S.eqns then eqnWord N (S.eqn e) true else 0
  out := litCode S.out
  pairs := prs.map pairCode
  phiRows := W

/-- The words of the candidates of `S`. -/
def lhs {n : ℕ} (d : ℕ) (S : State n) : List ℕ :=
  (candidates d S).map pointWord

/-- The words of the packed candidates of `P`. -/
def rhs (N E d : ℕ) (P : PackedState) : List ℕ :=
  match pCandidateFamily N E d P with
  | some F => (List.range (2 ^ d)).map fun i => pCandidateWord N P (F.assign N d i)
  | none => []

/-- The two sides of `Rep.candidates_eq` agree for `d = 0, …, 4`. -/
def ok {n : ℕ} (N E : ℕ) (S : State n) (P : PackedState) : Bool :=
  (List.range 5).all fun d => lhs d S == rhs N E d P

/-- The packed family is defined for `d = 0, …, 4`, with at most `d` free parameters, all below
`N`, at most two pins with names below `N` and rows in `N + 1` bits, a bias mask in `N` bits, and
assignment words in `N` bits. -/
def fits (N E : ℕ) (P : PackedState) : Bool :=
  (List.range 5).all fun d =>
    match pCandidateFamily N E d P with
    | some F => F.free.length ≤ d && (F.free.all fun x => x < N) && F.pins.length ≤ 2 &&
        F.fixed < 2 ^ N && (F.pins.all fun o => o.1 < N && o.2 < 2 ^ (N + 1)) &&
        (List.range (2 ^ d)).all fun i => F.assign N d i < 2 ^ N
    | none => false

/-- A gate table entry for names that are not gates. -/
def noGate : Gate := ⟨(· && ·), .const false, .const false⟩

/-! ### A constant output

Three parameters, the pair `(0 ↦ true, 1)`, and a parameter map with a constant bit (bit `N = 3`).
The free parameters are `1` and `2`. -/

/-- Rows of the parameter map on three parameters: `x₀`, `x₁ + x₂`, `1 + x₀ + x₂`. -/
def rows3 : List ℕ := [0b0001, 0b0110, 0b1101]

/-- A terminal state with a constant output. -/
def stConst : State 3 :=
  { params := {0, 1, 2}
    aux := ∅
    gates := ∅
    gate := fun _ => noGate
    eqns := ∅
    eqn := fun _ => ⟨∅, false⟩
    out := ⟨.const true, false⟩
    pairs := {⟨0, true, 1, false⟩}
    phi := fun val i => rowEval 3 (rows3.getD i 0) val }

/-- The packed constant-output state. -/
def pConst : PackedState := pack 3 0 stConst [⟨0, true, 1, false⟩] rows3

#guard (chooseStep? stConst).isNone
#guard pFstMasks pConst == (0b001, 0b001)
#guard pFreeParams 3 pConst == [1, 2]
#guard pCandidateFamily 3 0 2 pConst == some ⟨[1, 2], 0b001, []⟩
#guard pCandidateFamily 3 0 1 pConst == some ⟨[1], 0b001, []⟩
#guard pCandidateFamily 3 0 0 pConst == some ⟨[], 0b001, []⟩
/-! Index `i = 0b01` with `d = 2`: entry `0` (parameter `1`) reads bit `1`, entry `1`
(parameter `2`) reads bit `0`; parameter `0` has its bias. -/
#guard (List.range 4).map (PackedFamily.assign ⟨[1, 2], 0b001, []⟩ 3 2) ==
  [0b001, 0b101, 0b011, 0b111]
#guard rhs 3 0 2 pConst == [pCandidateWord 3 pConst 0b001, pCandidateWord 3 pConst 0b101,
  pCandidateWord 3 pConst 0b011, pCandidateWord 3 pConst 0b111]
/-! At `x = (1, 0, 0)` the rows give `(1, 0, 0)`; at `x = (1, 0, 1)` they give `(1, 1, 1)`. -/
#guard pCandidateWord 3 pConst 0b001 == 0b001
#guard pCandidateWord 3 pConst 0b101 == 0b111
#guard lhs 2 stConst == [0b001, 0b111, 0b011, 0b101]
#guard (lhs 2 stConst).eraseDups.length == 4
#guard (lhs 0 stConst).length == 1 && (lhs 4 stConst).length == 16
#guard ok 3 0 stConst pConst
#guard fits 3 0 pConst

/-! ### A parameter output

Output `¬x₁` with `1` free: the pivot is `1`, pinned to `true`. Output `x₀` with `0` the first
member of the pair: no pivot. -/

/-- A terminal state whose output is the negated free parameter `1`. -/
def stParam : State 3 := { stConst with out := ⟨.node 1, true⟩ }

/-- The packed state of `stParam`. -/
def pParam : PackedState := pack 3 0 stParam [⟨0, true, 1, false⟩] rows3

/-- A terminal state whose output is the first member `0` of the pair. -/
def stParamFst : State 3 := { stConst with out := ⟨.node 0, false⟩ }

/-- The packed state of `stParamFst`. -/
def pParamFst : PackedState := pack 3 0 stParamFst [⟨0, true, 1, false⟩] rows3

#guard (chooseStep? stParam).isNone && (chooseStep? stParamFst).isNone
#guard pCandidateFamily 3 0 2 pParam == some ⟨[2], 0b001, [(1, affRow 3 0 true)]⟩
#guard (List.range 4).map (PackedFamily.assign ⟨[2], 0b001, [(1, affRow 3 0 true)]⟩ 3 2) ==
  [0b011, 0b011, 0b111, 0b111]
#guard pCandidateFamily 3 0 2 pParamFst == some ⟨[1, 2], 0b001, []⟩
#guard (lhs 1 stParam).eraseDups.length == 2
#guard ok 3 0 stParam pParam
#guard ok 3 0 stParamFst pParamFst
#guard fits 3 0 pParam && fits 3 0 pParamFst

/-! ### An auxiliary output over no gates

The equations `x₀ + x₂ + x₃ = 1` and `x₀ + x₂ + x₄ = 0` define the auxiliary variables
`3 = 1 + x₀ + x₂`, the output, and `4`. The pivot is the least free parameter of the
representation: `0` without pairs. The pivot row reads the other term. With `0` the first member
of a pair the pivot is `2` (not a terminal state of the refuter, which has no pair when the output
is an auxiliary variable over no gates; the two sides still agree). -/

/-- Rows on three parameters at `N = 4`: `x₀`, `x₁ + x₂`, `1 + x₀ + x₂`. -/
def rows4 : List ℕ := [0b00001, 0b00110, 0b10101]

/-- The same rows at `N = 5`. -/
def rows5 : List ℕ := [0b000001, 0b000110, 0b100101]

/-- A terminal state whose output is an auxiliary variable, with no gates. -/
def stAux : State 3 :=
  { params := {0, 1, 2}
    aux := {3, 4}
    gates := ∅
    gate := fun _ => noGate
    eqns := {0, 1}
    eqn := fun e => if e = 0 then ⟨{0, 2, 3}, true⟩ else ⟨{0, 2, 4}, false⟩
    out := ⟨.node 3, false⟩
    pairs := ∅
    phi := fun val i => rowEval 5 (rows5.getD i 0) val }

/-- The packed state of `stAux`. -/
def pAux : PackedState := pack 5 2 stAux [] rows5

/-- `stAux` with the pair `(0 ↦ false, 2 ↦ true)` and a negated output. -/
def stAuxPair : State 3 :=
  { stAux with out := ⟨.node 3, true⟩, pairs := {⟨0, false, 2, true⟩} }

/-- The packed state of `stAuxPair`. -/
def pAuxPair : PackedState := pack 5 2 stAuxPair [⟨0, false, 2, true⟩] rows5

#guard (chooseStep? stAux).isNone && (chooseStep? stAuxPair).isSome
#guard findAffineRep stAux 3 == (true, {0, 2})
#guard pFindAffineRep 5 2 3 pAux == (true, 0b00101)
#guard pCandidateFamily 5 2 2 pAux == some ⟨[1, 2], 0, [(0, affRow 5 0b00100 true)]⟩
#guard pCandidateFamily 5 2 1 pAux == some ⟨[1], 0, [(0, affRow 5 0b00100 true)]⟩
/-! The pivot `0` is `1 + x₂`: at index `0b01` (`x₁ = 0`, `x₂ = 1`) it is `0`. -/
#guard (List.range 4).map (PackedFamily.assign ⟨[1, 2], 0, [(0, affRow 5 0b00100 true)]⟩ 5 2) ==
  [0b001, 0b100, 0b011, 0b110]
#guard lhs 2 stAux == [0b001, 0b010, 0b011, 0b000]
#guard pCandidateFamily 5 2 2 pAuxPair == some ⟨[1], 0, [(2, affRow 5 0b00001 false)]⟩
#guard ok 5 2 stAux pAux
#guard ok 5 2 stAuxPair pAuxPair
#guard fits 5 2 pAux

/-! ### The Case 5a gate

Gates `4`, `5` and the output gate `6 = x₀ ∧ x₂`, with the pair `(0, 1)`: `findAndOnPair` finds
`(6, 0)`. The pins are the paired argument `0` and its partner `1`. -/

/-- Rows on four parameters at `N = 7`, with a constant bit in the second row. -/
def rows7 : List ℕ := [0b00001001, 0b10000010, 0b00000110, 0b00001000]

/-- A terminal state whose output gate reads a paired parameter and another parameter. -/
def stAnd : State 4 :=
  { params := {0, 1, 2, 3}
    aux := ∅
    gates := {4, 5, 6}
    gate := fun j =>
      if j = 4 then ⟨(· && ·), .node 1, .node 5⟩
      else if j = 5 then ⟨(· && ·), .node 4, .node 2⟩
      else ⟨(· && ·), .node 0, .node 2⟩
    eqns := ∅
    eqn := fun _ => ⟨∅, false⟩
    out := ⟨.node 6, false⟩
    pairs := {⟨0, false, 1, false⟩}
    phi := fun val i => rowEval 7 (rows7.getD i 0) val }

/-- The packed state of `stAnd`. -/
def pAnd : PackedState := pack 7 0 stAnd [⟨0, false, 1, false⟩] rows7

/-- A terminal state with the paired parameter as the right argument of the output gate
`6 = x₀ ∧ ¬x₂`, and the pair `(1 ↦ true, 2 ↦ true)`: the paired argument is `2`, the second
member. Gate `5` reads the parameter `3`, so that `1` and `2` have one child each. -/
def stAndRight : State 4 :=
  { stAnd with
    gate := fun j =>
      if j = 4 then ⟨(· && ·), .node 1, .node 5⟩
      else if j = 5 then ⟨(· && ·), .node 4, .node 3⟩
      else ⟨fun a b => a && !b, .node 0, .node 2⟩
    pairs := {⟨1, true, 2, true⟩} }

/-- The packed state of `stAndRight`. -/
def pAndRight : PackedState := pack 7 0 stAndRight [⟨1, true, 2, true⟩] rows7

/-- `stAnd` with the partner of `0` outside the parameters: not a valid state. `findPair` and
`pFindPair` find no pair, the one way to reach the `none` branch of both families. -/
def stAndNone : State 4 := { stAnd with pairs := {⟨0, false, 9, false⟩} }

/-- The packed state of `stAndNone`. -/
def pAndNone : PackedState := pack 7 0 stAndNone [⟨0, false, 9, false⟩] rows7

#guard (chooseStep? stAnd).isNone && (chooseStep? stAndRight).isNone
#guard findAndOnPair stAnd == some (6, 0)
#guard rowAndOnPair pAnd (pPairMasks 7 0 pAnd).1 (pAnd.gateRows.getD 6 ⟨0, 0, 0⟩)
#guard pFindAndOnPair 7 pAnd (pPairMasks 7 0 pAnd).1 == some (6, 0)
#guard pCandidateFamily 7 0 2 pAnd ==
  some ⟨[2, 3], 0, [(0, affRow 7 0 (fixArg (stAnd.gate 6) 0).1), (1, affRow 7 0 false)]⟩
#guard findAndOnPair stAndRight == some (6, 2)
#guard rowAndOnPair pAndRight (pPairMasks 7 0 pAndRight).1 (pAndRight.gateRows.getD 6 ⟨0, 0, 0⟩)
#guard pFindAndOnPair 7 pAndRight (pPairMasks 7 0 pAndRight).1 == some (6, 2)
#guard (pCandidateFamily 7 0 2 pAndRight).map (·.pins.map (·.1)) == some [2, 1]
#guard (pCandidateFamily 7 0 2 pAndRight).map (·.free) == some [0, 3]
#guard (lhs 2 stAnd).eraseDups.length == 4
#guard ok 7 0 stAnd pAnd
#guard ok 7 0 stAndRight pAndRight
#guard fits 7 0 pAnd && fits 7 0 pAndRight
#guard findAndOnPair stAndNone == some (6, 0) && (findPair stAndNone 0).isNone
#guard (candidateFamily 2 stAndNone).isNone && pCandidateFamily 7 0 2 pAndNone == none
#guard (lhs 2 stAndNone).isEmpty && (rhs 7 0 2 pAndNone).isEmpty
#guard ok 7 0 stAndNone pAndNone

/-! ### The minimal gate

One non-affine gate `3 = ¬x₀ ∧ x₁`, the output. The left argument `0` is pinned to `true`, which
makes the gate constant.
With a constant left argument the pinned name is `0` by convention (not a terminal state of the
refuter, where such a gate is degenerate; the two sides still agree). -/

/-- A terminal state whose output is its only gate. -/
def stMin : State 3 :=
  { params := {0, 1, 2}
    aux := ∅
    gates := {3}
    gate := fun _ => ⟨fun a b => !a && b, .node 0, .node 1⟩
    eqns := ∅
    eqn := fun _ => ⟨∅, false⟩
    out := ⟨.node 3, true⟩
    pairs := ∅
    phi := fun val i => rowEval 4 (rows4.getD i 0) val }

/-- The packed state of `stMin`. -/
def pMin : PackedState := pack 4 0 stMin [] rows4

/-- `stMin` with the gate `x₁ ∧ x₀`: the pinned left argument is `1`. -/
def stMinLeft : State 3 := { stMin with gate := fun _ => ⟨(· && ·), .node 1, .node 0⟩ }

/-- The packed state of `stMinLeft`. -/
def pMinLeft : PackedState := pack 4 0 stMinLeft [] rows4

/-- `stMin` with a constant left argument. -/
def stMinConst : State 3 := { stMin with gate := fun _ => ⟨(· && ·), .const true, .node 1⟩ }

/-- The packed state of `stMinConst`. -/
def pMinConst : PackedState := pack 4 0 stMinConst [] rows4

#guard (chooseStep? stMin).isNone && (chooseStep? stMinLeft).isNone
#guard (chooseStep? stMinConst).isSome
#guard (findAndOnPair stMin).isNone
#guard !rowAndOnPair pMin (pPairMasks 4 0 pMin).1 (pMin.gateRows.getD 3 ⟨0, 0, 0⟩)
#guard pCandidateFamily 4 0 2 pMin == some ⟨[1, 2], 0, [(0, affRow 4 0 true)]⟩
#guard pCandidateFamily 4 0 2 pMinLeft == some ⟨[0, 2], 0, [(1, affRow 4 0 false)]⟩
#guard pCandidateFamily 4 0 2 pMinConst == some ⟨[1, 2], 0, [(0, affRow 4 0 false)]⟩
#guard (lhs 2 stMin).eraseDups.length == 4
#guard ok 4 0 stMin pMin
#guard ok 4 0 stMinLeft pMinLeft
#guard ok 4 0 stMinConst pMinConst
#guard fits 4 0 pMin && fits 4 0 pMinLeft

/-! ### The terminal state of a run

The refuter on one XOR gate on `3` bits takes two steps (the first moves the gate into the
affine system). The packed terminal state is `pApplyStep` twice from `initialPacked`, at the
bounds of the layout (`nameBound = 4`, `eqnBound = 22`). -/

/-- One XOR gate on `3` bits (gate name `3`). -/
def xor3Circuit : Circuit (fullSignature 2 Bool) 3 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
      fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- A step of the run on the state and on its packed state. -/
def stepBoth {n : ℕ} (N E : ℕ) (x : State n × PackedState) : State n × PackedState :=
  match chooseStep? x.1 with
  | some c => (applyStep x.1 c, pApplyStep N E x.2 c)
  | none => x

/-- The terminal state of the run on `xor3Circuit`, with its packed state. -/
def xorEnd : State 3 × PackedState :=
  stepBoth 4 22 (stepBoth 4 22 (initialState xor3Circuit, initialPacked xor3Circuit))

#guard (chooseStep? (initialState xor3Circuit)).isSome
#guard match chooseStep? (initialState xor3Circuit) with
  | some (.moveAffine _) => true
  | _ => false
#guard (chooseStep? (stepBoth 4 22 (initialState xor3Circuit, initialPacked xor3Circuit)).1).isSome
#guard (chooseStep? xorEnd.1).isNone
#guard (pCandidateFamily 4 22 1 xorEnd.2).isSome
#guard (lhs 2 xorEnd.1).eraseDups.length == 4
#guard ok 4 22 xorEnd.1 xorEnd.2
#guard fits 4 22 xorEnd.2
/-! Without a step: a zero-gate circuit is terminal from the start. -/

/-- The projection on the first of `2` bits. -/
def projCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.empty, fun _ => Wire.input ⟨0, by decide⟩⟩

#guard (chooseStep? (initialState projCircuit)).isNone
#guard pCandidateFamily 2 10 1 (initialPacked projCircuit) ==
  some ⟨[1], 0, [(0, affRow 2 0 false)]⟩
#guard ok 2 10 (initialState projCircuit) (initialPacked projCircuit)
#guard fits 2 10 (initialPacked projCircuit)

/-! ### Words -/

#guard (List.range 8).all fun w => (List.range 3).all fun y => [true, false].all fun b =>
  (List.range 3).all fun z => (setBitTo w y b).testBit z == if y = z then b else w.testBit z
#guard freeWord 3 0b110 [5, 7, 9] 0 == 2 ^ 5 ||| 2 ^ 7
#guard freeWord 3 0b001 [5, 7, 9] 0 == 2 ^ 9
#guard freeWord 2 0b11 [] 0 == 0
/-! A list longer than `d`: positions from `d` on read bit `0` of the index (truncated
subtraction). The families never have such a list (`fits`). -/
#guard freeWord 1 0b1 [5, 7] 0 == 2 ^ 5 ||| 2 ^ 7 && freeWord 1 0b0 [5, 7] 0 == 0
#guard unitWord 4 2 true == affRow 4 (2 ^ 2) true
#guard affRow 4 0b0101 true == 0b10101 && affRow 4 0b0101 false == 0b0101
#guard fstStep (0b100, 0b100) (2 * 1 + 1, 2 * 0) == (0b110, 0b110)
#guard fstStep (0b100, 0b100) (2 * 1, 2 * 0 + 1) == (0b110, 0b100)

end CslibFrontierTests.Refuter4nPackedCandidates
