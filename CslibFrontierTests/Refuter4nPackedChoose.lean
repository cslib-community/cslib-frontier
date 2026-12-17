/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedMaskCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedChooseCode
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedMaskCode
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedChooseCode

/-!
# Tests for the step choice of the packed `4n - 9d` refuter

Small states of the refuter are given by lists (`Fx`): parameters, auxiliary variables, gate rows,
equations, the output and pair records. A fixture gives a state `st` of the refuter and a packed
state `pack`, and `repOK` checks that the packed words are the encodings of `Rep` (masks, table
lengths, `rowOf`, `eqnWord` with the alive flags, `litCode`, `pairCode`); the names of a fixture
are below the table sizes by construction. The fixtures need not be valid states: the comparison
is made on every one of them.

On a targeted witness suite (`witnesses`, covering every step tag `0..10`, all five ways to reach
the terminal tag `11`, every individual search hit, `(D4)` with `x ≠ e`, Case 5a with left and
with only right argument paired, and a pair sharing a gate or equation), `pChooseStep?` is compared
with `chooseStep?` (`okChoose`), each packed search with the refuter search (`okSearches`), and
both `maskCode` and `chooseCode` are run with `Code.eval` (with junk in registers and around the
image) against `PackedChoose` (`okMask`, `okCode`), checking output registers, instruction bounds
(`maskTime`, `chooseTime`), the four kept registers and every memory cell below `90`. Boundary
states with no name, no gate and no equation word (`E = 0`) are included, along with small checks
on `atMostTwo`, `rowAffine`, `codeBit`, `codeIn` and `degFold`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nPackedChoose

open Cslib.WordRAM Cslib.Algorithms.WordRAM.Refuter4n
open Cslib.Circuits Cslib.Circuits.Boolean.AffineDisperser4n
open Cslib.Circuits.Boolean.SemiCircuit

/-- The states of the refuter. -/
abbrev RState := Cslib.Circuits.Boolean.AffineDisperser4n.State

/-- A small state by lists: parameters, auxiliary variables, gates `(name, truth table, left
code, right code)`, equations `(name, terms, right-hand side)`, the output `(code, negation)` and
pairs `(first, bias, second, bias)`. -/
structure Fx where
  params : List ℕ
  aux : List ℕ
  gates : List (ℕ × ℕ × ℕ × ℕ)
  eqns : List (ℕ × List ℕ × Bool)
  out : ℕ × Bool
  pairs : List (ℕ × Bool × ℕ × Bool)

/-- The argument of a code. -/
def argOf (c : ℕ) : Arg :=
  if c < 2 then .const (c == 1) else .node (c - 2)

/-- The operation of a truth table. -/
def opOf (t : ℕ) (a b : Bool) : Bool :=
  t.testBit (idx a b)

/-- The state of a fixture, on one input bit. -/
def st (fx : Fx) : RState 1 where
  params := fx.params.toFinset
  aux := fx.aux.toFinset
  gates := (fx.gates.map (·.1)).toFinset
  gate := fun j =>
    match fx.gates.find? (·.1 == j) with
    | some (_, t, l, r) => ⟨opOf t, argOf l, argOf r⟩
    | none => ⟨fun _ _ => false, .const false, .const false⟩
  eqns := (fx.eqns.map (·.1)).toFinset
  eqn := fun e =>
    match fx.eqns.find? (·.1 == e) with
    | some (_, T, c) => ⟨T.toFinset, c⟩
    | none => ⟨∅, false⟩
  out := ⟨argOf fx.out.1, fx.out.2⟩
  pairs := (fx.pairs.map fun p => (⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ : ZeroPair)).toFinset
  phi := fun val _ => val 0

/-- The mask of a list of names. -/
def maskL (l : List ℕ) : ℕ :=
  (l.eraseDups.map (2 ^ ·)).sum

/-- The packed state of a fixture, with `N` gate rows and `E` equation words. -/
def pack (N E : ℕ) (fx : Fx) : PackedState where
  params := maskL fx.params
  aux := maskL fx.aux
  gates := maskL (fx.gates.map (·.1))
  gateRows := (List.range N).map fun J =>
    match fx.gates.find? (·.1 == J) with
    | some (_, t, l, r) => ⟨t, l, r⟩
    | none => ⟨0, 0, 0⟩
  eqnRows := (List.range E).map fun e =>
    match fx.eqns.find? (·.1 == e) with
    | some (_, T, c) => maskL T + (if c then 2 ^ N else 0) + 2 ^ (N + 1)
    | none => 0
  out := 2 * fx.out.1 + fx.out.2.toNat
  pairs := fx.pairs.map fun p => (2 * p.1 + p.2.1.toNat, 2 * p.2.2.1 + p.2.2.2.toNat)
  phiRows := [0]

/-- The packed words of a fixture are the encodings of `Rep`: the masks, the table lengths, the
rows of the gates, the words of the equations with their alive flags (a dead word is `0`), the
output code and the pair records. The parameter map and the bounds on the names are not
checked. -/
def repOK (N E : ℕ) (fx : Fx) : Bool :=
  let S := st fx
  let P := pack N E fx
  P.params == maskOf S.params && P.aux == maskOf S.aux && P.gates == maskOf S.gates &&
    P.gateRows.length == N && P.eqnRows.length == E &&
    (List.range N).all (fun J => decide (J ∉ S.gates) ||
      P.gateRows.getD J ⟨0, 0, 0⟩ == rowOf (S.gate J)) &&
    (List.range E).all (fun e => if e ∈ S.eqns then
      P.eqnRows.getD e 0 == eqnWord N (S.eqn e) true else P.eqnRows.getD e 0 == 0) &&
    P.out == litCode S.out &&
    P.pairs == fx.pairs.map fun p => pairCode ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

/-- The tag and the arguments of a choice, `11` for none. -/
def tagOf : Option StepChoice → ℕ × ℕ × ℕ
  | none => (11, 0, 0)
  | some (.deleteConstantGate J) => (0, J, 0)
  | some (.deleteDeadGate J) => (1, J, 0)
  | some (.deleteShortEqn e) => (2, e, 0)
  | some (.deleteUnitParam x e) => (3, x, e)
  | some (.moveAffine J) => (4, J, 0)
  | some (.degeneratePair p) => (5, p, 0)
  | some (.partnersShareChild p) => (6, p, 0)
  | some (.pairInSystem p) => (7, p, 0)
  | some (.andOnPair G p) => (8, G, p)
  | some (.swapAuxIn G) => (9, G, 0)
  | some (.pairCreation G) => (10, G, 0)

/-! ### Targeted witnesses -/

/-- `(D4)` with a nonzero equation name: the parameter `2` is only in the equation `1`. -/
def fxD4 : Fx :=
  { params := [0, 1, 2], aux := [], gates := [(3, 8, 2, 3)], eqns := [(1, [0, 1, 2], true)],
    out := (5, false), pairs := [] }

/-- A state without gates whose output is the auxiliary variable `2`: every search fails and
there is no minimal gate, the fifth way to the tag `11`. -/
def fxNoGate : Fx :=
  { params := [0, 1], aux := [2], gates := [], eqns := [], out := (4, false), pairs := [] }

/-- Targeted fixtures (`N = 5`, `E = 3`) exercising every step tag `0..10`, all five ways to reach
tag `11`, every individual search, `(D4)` with `x ≠ e`, Case 5a with left vs only right argument
paired, and a pair sharing a gate or an equation. -/
def witnesses : List Fx :=
  [ -- Tag 0 (`deleteConstantGate`): gate 3 reads constant 0
    { params := [0, 1, 2], aux := [], gates := [(3, 8, 0, 2)], eqns := [],
      out := (5, false), pairs := [] },
    -- Tag 1 (`deleteDeadGate`): gate 4 is unread
    { params := [0, 1, 2], aux := [], gates := [(3, 8, 2, 3), (4, 8, 2, 3)], eqns := [],
      out := (5, false), pairs := [] },
    -- Tag 2 (`deleteShortEqn`): alive equation 1 has two terms
    { params := [0, 1, 2], aux := [], gates := [(3, 8, 2, 3)], eqns := [(1, [0, 1], false)],
      out := (5, false), pairs := [] },
    -- Tag 3 (`deleteUnitParam`): param 2 only in equation 1 (`x ≠ e`)
    fxD4,
    -- Tag 4 (`moveAffine`): affine gate 3 (XOR) reading no gate
    { params := [0, 1, 2], aux := [], gates := [(3, 6, 2, 3)], eqns := [],
      out := (5, false), pairs := [] },
    -- Tag 5 (`degeneratePair`): paired parameter 2 has degree 0
    { params := [0, 1, 2], aux := [], gates := [(3, 8, 2, 3)], eqns := [],
      out := (5, false), pairs := [(0, false, 2, true)] },
    -- Tag 6 (`partnersShareChild`): paired parameters 0 and 1 share gate 3 (`mShare ≠ 0`)
    { params := [0, 1, 2], aux := [], gates := [(3, 8, 2, 3)], eqns := [],
      out := (5, false), pairs := [(0, false, 1, false)] },
    -- Tag 6 (`partnersShareChild` via equation): paired 0 and 1 share equation 0
    { params := [0, 1, 2], aux := [], gates := [(3, 8, 2, 4)], eqns := [(0, [0, 1, 2], true)],
      out := (5, false), pairs := [(0, false, 1, false)] },
    -- Tag 7 (`pairInSystem`): paired 0 (gate 3) and 1 (eqn 0), disjoint children, degree 1
    { params := [0, 1, 2], aux := [], gates := [(3, 8, 2, 4)], eqns := [(0, [1, 2, 3], true)],
      out := (5, false), pairs := [(0, false, 1, false)] },
    -- Tag 8 (`andOnPair`, left arg paired): gate 3 = AND(0, 2), out = gate 4
    { params := [0, 1, 2], aux := [], gates := [(3, 8, 2, 4), (4, 8, 5, 3)], eqns := [],
      out := (6, false), pairs := [(0, false, 1, false)] },
    -- Tag 8 (`andOnPair`, only right arg paired): gate 3 = AND(2, 0), out = gate 4
    { params := [0, 1, 2], aux := [], gates := [(3, 8, 4, 2), (4, 8, 5, 3)], eqns := [],
      out := (6, false), pairs := [(0, false, 1, false)] },
    -- Tag 9 (`swapAuxIn`): minimal gate 3 reads auxiliary variable 2
    { params := [0, 1], aux := [2], gates := [(3, 8, 2, 4)], eqns := [],
      out := (5, false), pairs := [] },
    -- Tag 10 (`pairCreation`): minimal gate 3 has no aux input, out = gate 4
    { params := [0, 1], aux := [], gates := [(3, 8, 2, 3), (4, 8, 5, 2)], eqns := [],
      out := (6, false), pairs := [] },
    -- Tag 11 (way 1): constant output
    { params := [0, 1], aux := [], gates := [(3, 8, 2, 3)], eqns := [],
      out := (1, false), pairs := [] },
    -- Tag 11 (way 2): parameter output
    { params := [0, 1], aux := [], gates := [(3, 8, 2, 3)], eqns := [],
      out := (2, true), pairs := [] },
    -- Tag 11 (way 3): output gate is the Case 5a gate
    { params := [0, 1], aux := [2], gates := [(3, 8, 2, 3)], eqns := [],
      out := (5, false), pairs := [(2, false, 0, true)] },
    -- Tag 11 (way 4): output gate is the minimal gate
    { params := [0, 1], aux := [], gates := [(3, 8, 2, 3)], eqns := [],
      out := (5, false), pairs := [] },
    -- Tag 11 (way 5): no gates, output is an auxiliary variable
    fxNoGate ]

/-- The packed choice and the choice of the refuter agree on a fixture, with `N` gate rows and
`E` equation words. -/
def okChooseAt (N E : ℕ) (fx : Fx) : Bool :=
  repOK N E fx && tagOf (pChooseStep? N E (pack N E fx)) == tagOf (chooseStep? (st fx))

/-- `okChooseAt` at `N = 5`, `E = 3`. -/
def okChoose (fx : Fx) : Bool :=
  okChooseAt 5 3 fx

/-- Every packed search agrees with the search of the refuter on a fixture. -/
def okSearches (fx : Fx) : Bool :=
  let S := st fx
  let P := pack 5 3 fx
  pFindD1 P == findD1 S && lowBit? 5 (pDeadMask 5 P) == findD2 S && pFindD3 5 3 P == findD3 S &&
    pFindD4 5 3 P == findD4 S && pFindMovable 5 P == findMovable S &&
    lowBit? 5 (pDegPairMask 5 3 P) == findDegeneratePair S &&
    lowBit? 5 (pShareMask 5 3 P) == findPartnersShareChild S &&
    lowBit? 5 (pInSystemMask 5 3 P) == findPairInSystem S &&
    pFindAndOnPair 5 P (pPairMasks 5 3 P).1 == findAndOnPair S

-- the encodings, step choice, and all nine searches agree on every witness
#guard witnesses.all okChoose
#guard witnesses.all okSearches
-- every step tag `0..10` and the terminal case `11` occur
#guard (List.range 12).all fun t =>
  witnesses.any fun fx => (tagOf (chooseStep? (st fx))).1 == t
-- each individual search has a hit
#guard witnesses.any fun fx => (findD1 (st fx)).isSome
#guard witnesses.any fun fx => (findD2 (st fx)).isSome
#guard witnesses.any fun fx => (findD3 (st fx)).isSome
#guard witnesses.any fun fx => (findD4 (st fx)).isSome
#guard witnesses.any fun fx => (findMovable (st fx)).isSome
#guard witnesses.any fun fx => (findDegeneratePair (st fx)).isSome
#guard witnesses.any fun fx => (findPartnersShareChild (st fx)).isSome
#guard witnesses.any fun fx => (findPairInSystem (st fx)).isSome
#guard witnesses.any fun fx => (findAndOnPair (st fx)).isSome

#guard okChoose fxD4 && tagOf (pChooseStep? 5 3 (pack 5 3 fxD4)) == (3, 2, 1)
#guard okChoose fxNoGate && (pChooseStep? 5 3 (pack 5 3 fxNoGate)).isNone
-- the same state with `N = 3` names and no equation word: every scan of the equation words is
-- empty, and all ten searches run
#guard okChooseAt 3 0 fxNoGate && (pChooseStep? 3 0 (pack 3 0 fxNoGate)).isNone
-- with a pair record: the two scans of the pair fold run with no equation word, and Case 2
-- has a hit (the paired parameter `0` has no child)
#guard okChooseAt 3 0 { fxNoGate with pairs := [(0, false, 1, true)] } &&
  tagOf (pChooseStep? 3 0 (pack 3 0 { fxNoGate with pairs := [(0, false, 1, true)] })) == (5, 0, 0)

-- the word tests on all small arguments
#guard (List.range 64).all fun t =>
  atMostTwo t == decide (((List.range 6).filter fun i => t.testBit i).length ≤ 2)
#guard (List.range 16).all fun t => rowAffine ⟨t, 0, 0⟩ ==
  !(t.testBit 0 ^^ t.testBit 1 ^^ t.testBit 2 ^^ t.testBit 3)
#guard (List.range 8).all fun c => codeBit c == if 2 ≤ c then 2 ^ (c - 2) else 0
#guard (List.range 8).all fun c => (List.range 16).all fun m =>
  codeIn m c == (decide (2 ≤ c) && m.testBit (c - 2))
-- the degree fold of three masks: in some mask, and in at least two masks
#guard (List.range 8).all fun a => (List.range 8).all fun b => (List.range 8).all fun c =>
  degFold [a, b, c] == (a ||| b ||| c, (a &&& b) ||| (a &&& c) ||| (b &&& c))
#guard degFold [] == (0, 0) && degFold [0b101] == (0b101, 0)

/-! ### The mask code -/

/-- The image of `P` at `b` with `N` gate rows, `E` equation words and `n` parameter rows, junk
elsewhere. -/
def imageMem (b N E n : ℕ) (P : PackedState) (c : ℕ) : ℕ :=
  let Q := b + 5 + 3 * N
  if c < b then 9 * c + 1
  else if c = b then P.params else if c = b + 1 then P.aux else if c = b + 2 then P.gates
  else if c = b + 3 then P.out else if c = b + 4 then P.pairs.length
  else if c < Q then
    let r := P.gateRows.getD ((c - (b + 5)) / 3) ⟨0, 0, 0⟩
    match (c - (b + 5)) % 3 with
    | 0 => r.tt
    | 1 => r.left
    | _ => r.right
  else if c < Q + E then P.eqnRows.getD (c - Q) 0
  else if c < Q + E + n then P.phiRows.getD (c - (Q + E)) 0
  else if c < Q + E + n + 2 * P.pairs.length then
    let pr := P.pairs.getD ((c - (Q + E + n)) / 2) (0, 0)
    if (c - (Q + E + n)) % 2 = 0 then pr.1 else pr.2
  else 9 * c + 1

/-- The start state on the image of `P` at `b = 10`, with junk in every register that is not an
input. -/
def start (N E n : ℕ) (P : PackedState) : Data 32 :=
  ⟨fun i => if i = Reg.base then 10 else if i = Reg.argN then N
    else if i = Reg.numE then E else if i = Reg.numIn then n else 300 + 7 * i.val,
    imageMem 10 N E n P⟩

/-- Run `maskCode` at width `16` (each loop at most `60` iterations per entry) on the image of
`P` and check the masks, the instruction bound `maskTime`, the registers `Reg.base`, `Reg.argN`,
`Reg.numE`, `Reg.numIn` and every memory cell below `90`. -/
def okMask (N E n : ℕ) (P : PackedState) : Bool :=
  let x₀ := start N E n P
  match maskCode.eval 16 60 x₀ with
  | some (y, t) => t ≤ maskTime N E P.pairs.length && y.regs Reg.mRead == (pGateDeg N P).1 &&
      y.regs Reg.mOne == pDegOne N E P && y.regs Reg.mEq == (pEqnDeg N E P).1 &&
      y.regs Reg.mPair == (pPairMasks N E P).1 && y.regs Reg.mShare == (pPairMasks N E P).2 &&
      [Reg.base, Reg.argN, Reg.numE, Reg.numIn].all (fun i => y.regs i == x₀.regs i) &&
      (List.range 90).all fun a => y.mem a == x₀.mem a
  | none => false

/-- The packed states of the witness suite. -/
def codeStates : List PackedState :=
  witnesses.map (pack 5 3)

-- the mask program on the image of every witness
#guard codeStates.all (okMask 5 3 1)
-- some pair record shares a gate or an equation
#guard codeStates.any fun P => (pPairMasks 5 3 P).2 != 0
-- no equation word, with and without a pair record; no name at all
#guard okMask 3 0 1 (pack 3 0 fxNoGate)
#guard okMask 3 0 1 (pack 3 0 { fxNoGate with pairs := [(0, false, 1, true)] })
#guard okMask 0 0 0 ⟨0, 0, 0, [], [], 0, [], []⟩

/-! ### The choice code -/

/-- The registers hold the choice `o` as `ChoiceRegs` states it: the tag, the first argument of a
step, and the second argument of a step with two arguments. -/
def regsOK (regs : Fin 32 → ℕ) (o : Option StepChoice) : Bool :=
  let t := tagOf o
  regs Reg.argA == t.1 && (t.1 == 11 || regs Reg.passVar == t.2.1) &&
    (!(t.1 == 3 || t.1 == 8) || regs Reg.argQ == t.2.2)

/-- Run `chooseCode` at width `16` (each loop at most `60` iterations per entry) on the image of
`P` and check the choice `pChooseStep? N E P` in the registers, the limit `11`, the instruction
bound `chooseTime`, the registers `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and every
memory cell below `90`. -/
def okCode (N E n : ℕ) (P : PackedState) : Bool :=
  let x₀ := start N E n P
  match chooseCode.eval 16 60 x₀ with
  | some (y, t) => t ≤ chooseTime N E P.pairs.length && regsOK y.regs (pChooseStep? N E P) &&
      y.regs chooseLimit == 11 &&
      [Reg.base, Reg.argN, Reg.numE, Reg.numIn].all (fun i => y.regs i == x₀.regs i) &&
      (List.range 90).all fun a => y.mem a == x₀.mem a
  | none => false

-- the choice program on the image of every witness
#guard codeStates.all (okCode 5 3 1)
-- every tag from `0` to `10` and the tag `11` occur
#guard (List.range 12).all fun t => codeStates.any fun P => (tagOf (pChooseStep? 5 3 P)).1 == t
-- the tag `11` in four of its five ways (the fifth is `fxNoGate`)
#guard witnesses.any fun fx => fx.out.1 == 1 && (pChooseStep? 5 3 (pack 5 3 fx)).isNone
#guard witnesses.any fun fx => fx.out.1 == 2 && (pChooseStep? 5 3 (pack 5 3 fx)).isNone
#guard witnesses.any fun fx => 5 ≤ fx.out.1 && (pChooseStep? 5 3 (pack 5 3 fx)).isNone &&
  (pFindAndOnPair 5 (pack 5 3 fx) (pPairMasks 5 3 (pack 5 3 fx)).1).isSome &&
  (pChooseInSystem 5 3 (pack 5 3 fx) (fx.out.1 - 2)).isNone
#guard witnesses.any fun fx => 5 ≤ fx.out.1 && (pChooseStep? 5 3 (pack 5 3 fx)).isNone &&
  (pFindAndOnPair 5 (pack 5 3 fx) (pPairMasks 5 3 (pack 5 3 fx)).1).isNone
-- `(D4)` with a name different from its equation name
#guard codeStates.any fun P => (tagOf (pChooseStep? 5 3 P)).1 == 3 &&
  (tagOf (pChooseStep? 5 3 P)).2.1 != (tagOf (pChooseStep? 5 3 P)).2.2
-- Case 5a with the left argument paired, and with only the right argument paired
#guard [true, false].all fun l => codeStates.any fun P =>
  match pChooseStep? 5 3 P with
  | some (.andOnPair G _) =>
    (pPairMasks 5 3 P).1.testBit ((P.gateRows.getD G ⟨0, 0, 0⟩).left - 2) == l
  | _ => false
-- boundary states: `N = 3, E = 0`, `N = 0, E = 0`, and two parameters with no gate
#guard okCode 3 0 1 (pack 3 0 fxNoGate)
#guard okCode 3 0 1 (pack 3 0 { fxNoGate with pairs := [(0, false, 1, true)] })
#guard okCode 0 0 0 ⟨0, 0, 0, [], [], 1, [], []⟩ && okCode 0 0 0 ⟨0, 0, 0, [], [], 2, [], []⟩
#guard okCode 2 0 1 ⟨0b11, 0, 0, [⟨0, 0, 0⟩, ⟨0, 0, 0⟩], [], 4, [], [0]⟩
#guard okCode 2 1 1 ⟨0b11, 0, 0, [⟨0, 0, 0⟩, ⟨0, 0, 0⟩], [0b1011], 5, [(0, 3)], [0]⟩

end CslibFrontierTests.Refuter4nPackedChoose
