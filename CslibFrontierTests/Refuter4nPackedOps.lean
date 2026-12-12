/-
Copyright (c) 2026 Christian Reitwiessner, Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Ryan Anderson
-/

module
-- upstream: local-only (test)

import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCandidates
meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedCandidates
import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedApply
meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedApply
import CslibFrontierTests.Refuter4nCircuits
meta import CslibFrontierTests.Refuter4nCircuits

/-!
# Tests for the packed state, operations, steps, and candidate families of the `4n - 9d` refuter

Concrete `#guard` tests comparing packed encodings, bit-level operations, searches, `pApplyStep`,
and `pFamilyWords` / `pCandidateWord` against the abstract refuter state operations across all
step kinds and terminal candidate cases.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nPackedOps

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Algorithms.WordRAM.Refuter4n Cslib.Algorithms.WordRAM.XORSATDense
open CslibFrontierTests.Refuter4nCircuits (projCircuit xor3Circuit degOrCircuit)

/-! ### Packed state encoding, substitution rows, and `(D1)` search -/

section PackedState

#guard nameBound projCircuit == 2 && eqnBound projCircuit == 10
#guard nameBound xor3Circuit == 4 && eqnBound xor3Circuit == 22
#guard nameBound degOrCircuit == 4 && eqnBound degOrCircuit == 24

#guard maskOf {0, 2, 5} == 37
#guard ttOf (· ^^ ·) == 6
#guard ttOf (· && ·) == 8
#guard (initialPacked xor3Circuit).params == 7
#guard (initialPacked xor3Circuit).gates == 8
#guard (initialPacked xor3Circuit).gateRows.length == 4
#guard (initialPacked xor3Circuit).gateRows.getD 3 ⟨0, 0, 0⟩ == ⟨6, 2, 3⟩
#guard (initialPacked xor3Circuit).out == 10
#guard (initialPacked xor3Circuit).phiRows == [1, 2, 4]
#guard (initialPacked xor3Circuit).eqnRows.length == 22
#guard (initialPacked xor3Circuit).pairs.isEmpty

#guard eqnWord 4 ⟨{0, 2}, true⟩ true == 53
#guard eqnWord 4 ⟨{0, 2}, true⟩ true % 2 ^ 5 ==
  Cslib.Algorithms.WordRAM.XORSATDense.rowWord (toDenseRow 4 {0, 2} true)

#guard ((∅ : Finset ℕ).sort (· ≤ ·)).findSome? (fun i => if 2 < i then some i else none) == none
#guard (List.range 4).findSome?
  (fun i => if (maskOf ∅).testBit i then (if 2 < i then some i else none) else none) == none
#guard (({1, 3} : Finset ℕ).sort (· ≤ ·)).findSome? (fun i => if 2 < i then some i else none) ==
  some 3
#guard (List.range 4).findSome?
  (fun i => if (maskOf {1, 3}).testBit i then (if 2 < i then some i else none) else none) ==
  some 3

#guard substWord 1 (litWord 3 ⟨.node 0, true⟩) 6 == 13
#guard (List.range 8).all fun v =>
  let val := fun j => v.testBit j
  rowEval 3 (substWord 1 (litWord 3 ⟨.node 0, true⟩) 6) val ==
    rowEval 3 6 (Function.update val 1 (val 0 ^^ true))

#guard (List.range 8).all fun v =>
  let val := fun j => v.testBit j
  (List.finRange 3).all fun i =>
    ((initialState xor3Circuit).restrict 1 ⟨.node 0, true⟩ ∅).phi val i ==
      rowEval 4 (((initialPacked xor3Circuit).phiRows.map
        (substWord 1 (litWord 4 ⟨.node 0, true⟩))).getD i 0) val
#guard (List.range 8).all fun v =>
  let val := fun j => v.testBit j
  (List.finRange 3).all fun i =>
    ((initialState xor3Circuit).swap 0 2 true {0, 1}).phi val i ==
      rowEval 4 (((initialPacked xor3Circuit).phiRows.map
        (substWord 0 (Cslib.Algorithms.WordRAM.XORSATDense.rowWord
          (toDenseRow 4 (symmDiff (({0, 1} : Finset ℕ).erase 0) {2}) true)))).getD i 0) val

#guard pFindD1 (initialPacked projCircuit) == findD1 (initialState projCircuit)
#guard pFindD1 (initialPacked xor3Circuit) == findD1 (initialState xor3Circuit)
#guard pFindD1 (initialPacked degOrCircuit) == findD1 (initialState degOrCircuit)
#guard (pFindD1 (initialPacked projCircuit)).isNone
#guard (pFindD1 (initialPacked xor3Circuit)).isNone
#guard pFindD1 (initialPacked degOrCircuit) == some 3

example : PhiWords 4 ((initialPacked xor3Circuit).phiRows.map
      (substWord 1 (litWord 4 ⟨.node 0, true⟩)))
    ((initialState xor3Circuit).restrict 1 ⟨.node 0, true⟩ ∅) :=
  (rep_initialPacked xor3Circuit).phi.restrict (by decide)
    (fun y hy => by simp only [Lit.Reads, Arg.node.injEq] at hy; subst hy; decide) ∅

end PackedState

/-! ### Packed bit-level operations, searches, and all `pApplyStep` kinds -/

section PackedOps

#guard clearBit 5 2 == 1
#guard clearBit 5 1 == 5
#guard setBit 5 1 == 7
#guard swapLo (ttOf (· && ·)) == 4
#guard swapHi (ttOf (· && ·)) == 2
#guard absorbNeg (ttOf (· && ·)) 1 0 == 2
#guard absorbNeg (ttOf (· && ·)) 1 0 == ttOf fun a b => (a ^^ true) && b
#guard absorbNeg (ttOf (· && ·)) 4 7 == ttOf fun a b => a && !b
#guard (List.range 16).all fun t => (List.range 4).all fun m =>
  absorbNeg t (m / 2) (m % 2) ==
    (List.range 4).foldl (fun acc k => acc + ((t.testBit (k ^^^ m)).toNat <<< k)) 0

private def degP : PackedState := initialPacked degOrCircuit
private def degLit : Lit := ((initialState degOrCircuit).gate 3).lit
private def degS₁ : State 2 := applyStep (initialState degOrCircuit) (.deleteConstantGate 3)
private def degP₁ : PackedState := degP.deleteGate 4 3 (argCode degLit.arg) degLit.neg.toNat

#guard match chooseStep? (initialState degOrCircuit) with
  | some (.deleteConstantGate 3) => true
  | _ => false
#guard degP₁.gates == maskOf degS₁.gates
#guard degP₁.gates == 4
#guard degP₁.out == litCode degS₁.out
#guard degP₁.gateRows.getD 2 ⟨0, 0, 0⟩ == rowOf (degS₁.gate 2)

private def xorP : PackedState := initialPacked xor3Circuit
private def xorS₁ : State 3 := applyStep (initialState xor3Circuit) (.moveAffine 3)
private def xorP₁ : PackedState := xorP.moveAffine 4 3 0

#guard match chooseStep? (initialState xor3Circuit) with
  | some (.moveAffine 3) => true
  | _ => false
#guard (initialState xor3Circuit).freshEqn == 0
#guard xorP₁.gates == maskOf xorS₁.gates
#guard xorP₁.aux == maskOf xorS₁.aux
#guard xorP₁.aux == 8
#guard xorP₁.eqnRows.getD 0 0 == eqnWord 4 (xorS₁.eqn 0) true
#guard xorP₁.eqnRows.getD 0 0 == 43
#guard (List.range 22).all fun e => (xorP₁.eqnRows.getD e 0).testBit 5 == decide (e ∈ xorS₁.eqns)

private def xorF : State 3 := (initialState xor3Circuit).fixConst 0 true
private def xorPF : PackedState := xorP.restrictAvoid 4 0 1 0

#guard xorPF.params == maskOf xorF.params
#guard xorPF.gateRows.getD 3 ⟨0, 0, 0⟩ == rowOf (xorF.gate 3)
#guard xorPF.out == litCode xorF.out
#guard (List.range 16).all fun v =>
  let val : ℕ → Bool := fun j => v.testBit j
  (List.finRange 3).all fun i => rowEval 4 (xorPF.phiRows.getD i 0) val == xorF.phi val i

#guard substWord 1 (litWordOf 4 (argCode (.node 2)) 1) (eqnWord 4 ⟨{0, 1}, true⟩ true) ==
  eqnWord 4 (Equation.subst ⟨{0, 1}, true⟩ 1 ⟨.node 2, true⟩) true

#guard rowLit (degP.gateRows.getD 3 ⟨0, 0, 0⟩) == (argCode degLit.arg, degLit.neg.toNat)
#guard (pDeleteConstraint 4 degP (.inl 3)).gates == maskOf degS₁.gates
#guard (pDeleteConstraint 4 degP (.inl 3)).out == litCode degS₁.out
#guard pFreshEqn 4 22 xorP == (initialState xor3Circuit).freshEqn
#guard pFreshEqn 4 22 xorP₁ == 1
#guard pFreshEqn 4 22 xorP₁ == xorS₁.freshEqn

private def xorS₂ : State 3 := xorS₁.deleteConstraint (.inr 0)
private def xorP₂ : PackedState := pDeleteConstraint 4 xorP₁ (.inr 0)

#guard xorP₂.aux == maskOf xorS₂.aux
#guard xorP₂.out == litCode xorS₂.out
#guard (List.range 22).all fun e => (xorP₂.eqnRows.getD e 0).testBit 5 == decide (e ∈ xorS₂.eqns)

#guard (xorP₁.dropTrivialEqn 0).eqnRows.getD 0 0 == 0
#guard (List.range 22).all fun e =>
  ((xorP₁.dropTrivialEqn 0).eqnRows.getD e 0).testBit 5 ==
    decide (e ∈ (xorS₁.dropTrivialEqn 0).eqns)
#guard (xorP₁.dropEqn 0 3).aux == maskOf (xorS₁.dropEqn 0 3).aux
#guard (xorP₁.dropEqn 0 3).aux == 0
#guard (xorP₁.dropEqn 0 3).eqnRows.getD 0 0 == 0

private def xorS₃ : State 3 := xorS₁.swap 0 3 false {0, 1}
private def xorP₃ : PackedState :=
  xorP₁.swap 0 3 (Cslib.Algorithms.WordRAM.XORSATDense.rowWord
    (toDenseRow 4 (symmDiff (({0, 1} : Finset ℕ).erase 0) {3}) false))

#guard xorP₃.params == maskOf xorS₃.params
#guard xorP₃.aux == maskOf xorS₃.aux
#guard (List.range 16).all fun v =>
  let val : ℕ → Bool := fun j => v.testBit j
  (List.finRange 3).all fun i => rowEval 4 (xorP₃.phiRows.getD i 0) val == xorS₃.phi val i

#guard pairCode ⟨0, false, 1, true⟩ == (0, 3)
#guard (xorP.addPair (pairCode ⟨0, false, 1, true⟩)).pairs == [(0, 3)]

#guard pFindPair 4 0 xorP == findPair (initialState xor3Circuit) 0
#guard (pFindPair 4 0 xorP).isNone
#guard pGetChildren 4 22 0 xorP == getChildren (initialState xor3Circuit) 0
#guard pGetChildren 4 22 0 xorP == [.inl 3]
#guard pGetChildren 4 22 0 xorP₁ == getChildren xorS₁ 0
#guard pFindReader 4 2 degP == findReader (initialState degOrCircuit) 2
#guard findReader (initialState degOrCircuit) 2 ==
  ((initialState degOrCircuit).gates.sort (· ≤ ·)).find?
    (fun K => decide (K ≠ 2 ∧ ((initialState degOrCircuit).gate K).Reads 2))
#guard pFindReader 4 2 degP == some 3
#guard rowReads (degP.gateRows.getD 3 ⟨0, 0, 0⟩) 2 && !rowReads (degP.gateRows.getD 3 ⟨0, 0, 0⟩) 3
#guard pairCandidates 0 1 ==
  [⟨0, false, 1, false⟩, ⟨0, false, 1, true⟩, ⟨0, true, 1, false⟩, ⟨0, true, 1, true⟩,
    ⟨1, false, 0, false⟩, ⟨1, false, 0, true⟩, ⟨1, true, 0, false⟩, ⟨1, true, 0, true⟩]

private def xorSp : State 3 := (initialState xor3Circuit).addPair ⟨0, false, 1, true⟩
private def xorPp : PackedState := xorP.addPair (pairCode ⟨0, false, 1, true⟩)

#guard pFindPair 4 0 xorPp == findPair xorSp 0
#guard pFindPair 4 1 xorPp == some ⟨0, false, 1, true⟩
#guard (xorPp.restrictAvoid 4 0 1 0).pairs == []
#guard (xorSp.fixConst 0 true).pairs.card == 0
#guard (xorPp.restrictAvoid 4 2 1 0).pairs == [(0, 3)]
#guard (xorSp.fixConst 2 true).pairs.card == 1
#guard decide ((⟨0, false, 1, true⟩ : ZeroPair) ∈ (xorSp.fixConst 2 true).pairs)

#guard unitWord 4 2 true == 20
#guard unitWord 4 2 true == rowWord (toDenseRow 4 {2} true)
#guard pEvaluateAux 4 22 3 xorP₁ (fun j => j == 0) == evaluateAux xorS₁ 3 (fun j => j == 0)
#guard pEvaluateAux 4 22 3 xorP₁ (fun j => j == 0) == true
#guard pEvaluateAux 4 22 3 xorP₁ (fun j => j == 2) == false
#guard pFindAffineRep 4 22 3 xorP₁ ==
  ((findAffineRep xorS₁ 3).1, maskOf (findAffineRep xorS₁ 3).2)
#guard pFindAffineRep 4 22 3 xorP₁ == (false, 3)
#guard swapWord 4 0 3 (false, 3) ==
  rowWord (toDenseRow 4 (symmDiff (({0, 1} : Finset ℕ).erase 0) {3}) false)
#guard pAuxArgs xorP₁ (rowOf (.mk (· && ·) (.node 3) (.node 1))) == some (3, 1)
#guard pPaired xorPp 1 && !pPaired xorPp 2

#guard rowPhi (rowOf ⟨(· && ·), .node 0, .node 1⟩) 0 true false == false
#guard rowPhi (rowOf ⟨(· && ·), .node 0, .node 1⟩) 0 true true == true
#guard rowPhi (rowOf ⟨fun a b => a && !b, .node 1, .node 0⟩) 0 true false == false

#guard rowOtherArg (rowOf ⟨(· && ·), .node 0, .node 1⟩) 0 == 1
#guard rowOtherArg (rowOf ⟨(· && ·), .node 0, .node 1⟩) 1 == 0
#guard rowFixArg (rowOf ⟨(· && ·), .node 0, .node 1⟩) 1 == fixArg ⟨(· && ·), .node 0, .node 1⟩ 1
#guard rowFixArg (rowOf ⟨(· && ·), .node 0, .node 1⟩) 1 == (false, false)

#guard (pApplyStep 4 22 degP (.deleteConstantGate 3)).gates == maskOf degS₁.gates
#guard (pApplyStep 4 22 degP (.deleteConstantGate 3)).out == litCode degS₁.out
#guard (pApplyStep 4 22 xorP (.moveAffine 3)).eqnRows.getD 0 0 == eqnWord 4 (xorS₁.eqn 0) true
#guard (pApplyStep 4 22 xorP (.moveAffine 3)).aux == maskOf xorS₁.aux

private def agrees {n : ℕ} (P : PackedState) (S : State n) : Bool :=
  P.params == maskOf S.params && P.aux == maskOf S.aux && P.gates == maskOf S.gates &&
    P.out == litCode S.out && P.pairs.length == S.pairs.card

private def xorAndCircuit : Circuit (fullSignature 2 Bool) 3 1 :=
  let p1 := (Program.empty : Program (fullSignature 2 Bool) 3 0).gate ⟨FullOp.fn fun xs =>
    xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  ⟨p2, fun _ => Wire.gate ⟨1, by decide⟩⟩

private def andOrCircuit : Circuit (fullSignature 2 Bool) 3 1 :=
  let p1 := (Program.empty : Program (fullSignature 2 Bool) 3 0).gate ⟨FullOp.fn fun xs =>
    xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 || xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨1, by decide⟩ else Wire.gate ⟨0, by decide⟩⟩
  ⟨p2, fun _ => Wire.gate ⟨1, by decide⟩⟩

#guard agrees (pApplyStep 4 22 xorP₁ (.deleteUnitParam 0 0))
  (applyStep xorS₁ (.deleteUnitParam 0 0))
#guard (pApplyStep 4 22 xorP₁ (.deleteUnitParam 0 0)).params != xorP₁.params

#guard agrees (pApplyStep 4 22 (xorP.addPair (pairCode ⟨2, false, 0, false⟩)) (.degeneratePair 2))
  (applyStep ((initialState xor3Circuit).addPair ⟨2, false, 0, false⟩) (.degeneratePair 2))
#guard (pApplyStep 4 22 (xorP.addPair (pairCode ⟨2, false, 0, false⟩)) (.degeneratePair 2)).params
  != xorP.params

#guard agrees (pApplyStep 4 22 xorPp (.partnersShareChild 0))
  (applyStep xorSp (.partnersShareChild 0))
#guard (pApplyStep 4 22 xorPp (.partnersShareChild 0)).gates == 0

#guard agrees (pApplyStep 4 22 (xorP₁.addPair (pairCode ⟨0, false, 1, true⟩)) (.pairInSystem 0))
  (applyStep (xorS₁.addPair ⟨0, false, 1, true⟩) (.pairInSystem 0))
#guard (pApplyStep 4 22 (xorP₁.addPair (pairCode ⟨0, false, 1, true⟩)) (.pairInSystem 0)).params
  != xorP₁.params

#guard agrees
  (pApplyStep (nameBound andOrCircuit) (eqnBound andOrCircuit)
    ((initialPacked andOrCircuit).addPair (pairCode ⟨0, false, 1, false⟩)) (.andOnPair 3 0))
  (applyStep ((initialState andOrCircuit).addPair ⟨0, false, 1, false⟩) (.andOnPair 3 0))
#guard (pApplyStep (nameBound andOrCircuit) (eqnBound andOrCircuit)
  ((initialPacked andOrCircuit).addPair (pairCode ⟨0, false, 1, false⟩))
  (.andOnPair 3 0)).gates == 0

#guard agrees
  (pApplyStep (nameBound xorAndCircuit) (eqnBound xorAndCircuit)
    (pApplyStep (nameBound xorAndCircuit) (eqnBound xorAndCircuit) (initialPacked xorAndCircuit)
      (.moveAffine 3)) (.swapAuxIn 4))
  (applyStep (applyStep (initialState xorAndCircuit) (.moveAffine 3)) (.swapAuxIn 4))
#guard (pApplyStep (nameBound xorAndCircuit) (eqnBound xorAndCircuit)
  (pApplyStep (nameBound xorAndCircuit) (eqnBound xorAndCircuit) (initialPacked xorAndCircuit)
    (.moveAffine 3)) (.swapAuxIn 4)).aux != 8

#guard agrees (pApplyStep 4 22 degP (.pairCreation 2))
  (applyStep (initialState degOrCircuit) (.pairCreation 2))
#guard (pApplyStep 4 22 degP (.pairCreation 2)).pairs == [pairCode ⟨0, false, 1, false⟩]

end PackedOps

/-! ### Packed candidate families across all terminal cases and runs -/

section PackedCandidates

private def pack {n : ℕ} (N E : ℕ) (S : State n) (prs : List ZeroPair) (W : List ℕ) :
    PackedState where
  params := maskOf S.params
  aux := maskOf S.aux
  gates := maskOf S.gates
  gateRows := (List.range N).map fun J => if J ∈ S.gates then rowOf (S.gate J) else ⟨0, 0, 0⟩
  eqnRows := (List.range E).map fun e => if e ∈ S.eqns then eqnWord N (S.eqn e) true else 0
  out := litCode S.out
  pairs := prs.map pairCode
  phiRows := W

private def lhs {n : ℕ} (d : ℕ) (S : State n) : List ℕ :=
  (candidates d S).map pointWord

private def rhs (N E d : ℕ) (P : PackedState) : List ℕ :=
  (List.range (2 ^ d)).map fun i => pCandidateWord N P ((pFamilyWords N E P).assign N d i)

private def ok {n : ℕ} (N E : ℕ) (S : State n) (P : PackedState) : Bool :=
  (List.range 5).all fun d => lhs d S == rhs N E d P

private def fits (N E : ℕ) (P : PackedState) : Bool :=
  let W := pFamilyWords N E P
  W.free < 2 ^ N && W.fixed < 2 ^ N && W.pin₁ < 2 ^ N && W.pin₂ < 2 ^ N &&
    W.row₁ < 2 ^ (N + 1) && W.row₂ < 2 ^ (N + 1) &&
    (List.range 5).all fun d => (List.range (2 ^ d)).all fun i => W.assign N d i < 2 ^ N

private def noGate : Gate := ⟨(· && ·), .const false, .const false⟩
private def rows3 : List ℕ := [0b0001, 0b0110, 0b1101]
private def rows4 : List ℕ := [0b00001, 0b00110, 0b10101]
private def rows5 : List ℕ := [0b000001, 0b000110, 0b100101]
private def rows7 : List ℕ := [0b00001001, 0b10000010, 0b00000110, 0b00001000]

private def stConst : State 3 :=
  { params := {0, 1, 2}, aux := ∅, gates := ∅, gate := fun _ => noGate, eqns := ∅,
    eqn := fun _ => ⟨∅, false⟩, out := ⟨.const true, false⟩, pairs := {⟨0, true, 1, false⟩},
    phi := fun val i => rowEval 3 (rows3.getD i 0) val }
private def pConst : PackedState := pack 3 0 stConst [⟨0, true, 1, false⟩] rows3

#guard (chooseStep? stConst).isNone
#guard pFstMasks pConst == (0b001, 0b001)
#guard pFamilyWords 3 0 pConst == ⟨0b110, 0b001, 0, 0, 0, 0⟩
#guard (List.range 4).map ((pFamilyWords 3 0 pConst).assign 3 2) ==
  [0b001, 0b101, 0b011, 0b111]
#guard rhs 3 0 2 pConst == [pCandidateWord 3 pConst 0b001, pCandidateWord 3 pConst 0b101,
  pCandidateWord 3 pConst 0b011, pCandidateWord 3 pConst 0b111]
#guard pCandidateWord 3 pConst 0b001 == 0b001
#guard pCandidateWord 3 pConst 0b101 == 0b111
#guard lhs 2 stConst == [0b001, 0b111, 0b011, 0b101]
#guard (lhs 2 stConst).eraseDups.length == 4
#guard (lhs 0 stConst).length == 1 && (lhs 4 stConst).length == 16
#guard ok 3 0 stConst pConst
#guard fits 3 0 pConst

private def stParam : State 3 := { stConst with out := ⟨.node 1, true⟩ }
private def pParam : PackedState := pack 3 0 stParam [⟨0, true, 1, false⟩] rows3
private def stParamFst : State 3 := { stConst with out := ⟨.node 0, false⟩ }
private def pParamFst : PackedState := pack 3 0 stParamFst [⟨0, true, 1, false⟩] rows3

#guard (chooseStep? stParam).isNone && (chooseStep? stParamFst).isNone
#guard pFamilyWords 3 0 pParam == ⟨0b100, 0b001, 2 ^ 1, affRow 3 0 true, 0, 0⟩
#guard (List.range 4).map ((pFamilyWords 3 0 pParam).assign 3 2) ==
  [0b011, 0b011, 0b111, 0b111]
#guard (pFamilyWords 3 0 pParamFst).free == 0b110 && (pFamilyWords 3 0 pParamFst).pin₁ == 0
#guard (lhs 1 stParam).eraseDups.length == 2
#guard ok 3 0 stParam pParam
#guard ok 3 0 stParamFst pParamFst
#guard fits 3 0 pParam && fits 3 0 pParamFst

private def stAux : State 3 :=
  { params := {0, 1, 2}, aux := {3, 4}, gates := ∅, gate := fun _ => noGate, eqns := {0, 1},
    eqn := fun e => if e = 0 then ⟨{0, 2, 3}, true⟩ else ⟨{0, 2, 4}, false⟩,
    out := ⟨.node 3, false⟩, pairs := ∅, phi := fun val i => rowEval 5 (rows5.getD i 0) val }
private def pAux : PackedState := pack 5 2 stAux [] rows5
private def stAuxPair : State 3 :=
  { stAux with out := ⟨.node 3, true⟩, pairs := {⟨0, false, 2, true⟩} }
private def pAuxPair : PackedState := pack 5 2 stAuxPair [⟨0, false, 2, true⟩] rows5

#guard (chooseStep? stAux).isNone && (chooseStep? stAuxPair).isSome
#guard findAffineRep stAux 3 == (true, {0, 2})
#guard pFindAffineRep 5 2 3 pAux == (true, 0b00101)
#guard pFamilyWords 5 2 pAux == ⟨0b00110, 0, 1, affRow 5 0b00100 true, 0, 0⟩
#guard (List.range 4).map ((pFamilyWords 5 2 pAux).assign 5 2) ==
  [0b001, 0b100, 0b011, 0b110]
#guard lhs 2 stAux == [0b001, 0b010, 0b011, 0b000]
#guard (pFamilyWords 5 2 pAuxPair).pin₁ == 2 ^ 2 &&
  (pFamilyWords 5 2 pAuxPair).row₁ == affRow 5 0b00001 false
#guard ok 5 2 stAux pAux
#guard ok 5 2 stAuxPair pAuxPair
#guard fits 5 2 pAux

private def stAnd : State 4 :=
  { params := {0, 1, 2, 3}, aux := ∅, gates := {4, 5, 6},
    gate := fun j =>
      if j = 4 then ⟨(· && ·), .node 1, .node 5⟩
      else if j = 5 then ⟨(· && ·), .node 4, .node 2⟩
      else ⟨(· && ·), .node 0, .node 2⟩,
    eqns := ∅, eqn := fun _ => ⟨∅, false⟩, out := ⟨.node 6, false⟩,
    pairs := {⟨0, false, 1, false⟩}, phi := fun val i => rowEval 7 (rows7.getD i 0) val }
private def pAnd : PackedState := pack 7 0 stAnd [⟨0, false, 1, false⟩] rows7
private def stAndRight : State 4 :=
  { stAnd with
    gate := fun j =>
      if j = 4 then ⟨(· && ·), .node 1, .node 5⟩
      else if j = 5 then ⟨(· && ·), .node 4, .node 3⟩
      else ⟨fun a b => a && !b, .node 0, .node 2⟩,
    pairs := {⟨1, true, 2, true⟩} }
private def pAndRight : PackedState := pack 7 0 stAndRight [⟨1, true, 2, true⟩] rows7
private def stAndNone : State 4 := { stAnd with pairs := {⟨0, false, 9, false⟩} }
private def pAndNone : PackedState := pack 7 0 stAndNone [⟨0, false, 9, false⟩] rows7

#guard (chooseStep? stAnd).isNone && (chooseStep? stAndRight).isNone
#guard findAndOnPair stAnd == some (6, 0)
#guard rowAndOnPair pAnd (pPairMasks 7 0 pAnd).1 (pAnd.gateRows.getD 6 ⟨0, 0, 0⟩)
#guard pFindAndOnPair 7 pAnd (pPairMasks 7 0 pAnd).1 == some (6, 0)
#guard (pFamilyWords 7 0 pAnd).pin₁ == 1 &&
  (pFamilyWords 7 0 pAnd).row₁ == affRow 7 0 (fixArg (stAnd.gate 6) 0).1 &&
  (pFamilyWords 7 0 pAnd).pin₂ == 2 && (pFamilyWords 7 0 pAnd).row₂ == affRow 7 0 false
#guard findAndOnPair stAndRight == some (6, 2)
#guard rowAndOnPair pAndRight (pPairMasks 7 0 pAndRight).1 (pAndRight.gateRows.getD 6 ⟨0, 0, 0⟩)
#guard pFindAndOnPair 7 pAndRight (pPairMasks 7 0 pAndRight).1 == some (6, 2)
#guard (pFamilyWords 7 0 pAndRight).pin₁ == 2 ^ 2 && (pFamilyWords 7 0 pAndRight).pin₂ == 2 ^ 1
#guard (lhs 2 stAnd).eraseDups.length == 4
#guard ok 7 0 stAnd pAnd
#guard ok 7 0 stAndRight pAndRight
#guard fits 7 0 pAnd && fits 7 0 pAndRight
#guard findAndOnPair stAndNone == some (6, 0) && (findPair stAndNone 0).isNone
#guard (candidateFamily 2 stAndNone).isNone && (lhs 2 stAndNone).isEmpty
#guard (pFamilyWords 7 0 pAndNone).pin₁ == 0 && (pFamilyWords 7 0 pAndNone).pin₂ == 0

private def stMin : State 3 :=
  { params := {0, 1, 2}, aux := ∅, gates := {3},
    gate := fun _ => ⟨fun a b => !a && b, .node 0, .node 1⟩, eqns := ∅,
    eqn := fun _ => ⟨∅, false⟩, out := ⟨.node 3, true⟩, pairs := ∅,
    phi := fun val i => rowEval 4 (rows4.getD i 0) val }
private def pMin : PackedState := pack 4 0 stMin [] rows4
private def stMinLeft : State 3 := { stMin with gate := fun _ => ⟨(· && ·), .node 1, .node 0⟩ }
private def pMinLeft : PackedState := pack 4 0 stMinLeft [] rows4
private def stMinConst : State 3 := { stMin with gate := fun _ => ⟨(· && ·), .const true, .node 1⟩ }
private def pMinConst : PackedState := pack 4 0 stMinConst [] rows4

#guard (chooseStep? stMin).isNone && (chooseStep? stMinLeft).isNone
#guard (chooseStep? stMinConst).isSome
#guard (findAndOnPair stMin).isNone
#guard !rowAndOnPair pMin (pPairMasks 4 0 pMin).1 (pMin.gateRows.getD 3 ⟨0, 0, 0⟩)
#guard (pFamilyWords 4 0 pMin).pin₁ == 1 && (pFamilyWords 4 0 pMin).row₁ == affRow 4 0 true
#guard (pFamilyWords 4 0 pMinLeft).pin₁ == 2 && (pFamilyWords 4 0 pMinLeft).row₁ == affRow 4 0 false
#guard (pFamilyWords 4 0 pMinConst).pin₁ == 1 &&
  (pFamilyWords 4 0 pMinConst).row₁ == affRow 4 0 false
#guard (lhs 2 stMin).eraseDups.length == 4
#guard ok 4 0 stMin pMin
#guard ok 4 0 stMinLeft pMinLeft
#guard ok 4 0 stMinConst pMinConst
#guard fits 4 0 pMin && fits 4 0 pMinLeft

private def stepBoth {n : ℕ} (N E : ℕ) (x : State n × PackedState) : State n × PackedState :=
  match chooseStep? x.1 with
  | some c => (applyStep x.1 c, pApplyStep N E x.2 c)
  | none => x

private def xorEnd : State 3 × PackedState :=
  stepBoth 4 22 (stepBoth 4 22 (initialState xor3Circuit, initialPacked xor3Circuit))

#guard (chooseStep? (initialState xor3Circuit)).isSome
#guard match chooseStep? (initialState xor3Circuit) with
  | some (.moveAffine _) => true
  | _ => false
#guard (chooseStep? (stepBoth 4 22 (initialState xor3Circuit, initialPacked xor3Circuit)).1).isSome
#guard (chooseStep? xorEnd.1).isNone
#guard (lhs 2 xorEnd.1).eraseDups.length == 4
#guard ok 4 22 xorEnd.1 xorEnd.2
#guard fits 4 22 xorEnd.2

#guard (chooseStep? (initialState projCircuit)).isNone
#guard (pFamilyWords 2 10 (initialPacked projCircuit)).pin₁ == 1 &&
  (pFamilyWords 2 10 (initialPacked projCircuit)).row₁ == affRow 2 0 false
#guard ok 2 10 (initialState projCircuit) (initialPacked projCircuit)
#guard fits 2 10 (initialPacked projCircuit)

#guard freeScan 10 3 (2 ^ 5 ||| 2 ^ 7 ||| 2 ^ 9) 0b110 == 2 ^ 5 ||| 2 ^ 7
#guard freeScan 10 3 (2 ^ 5 ||| 2 ^ 7 ||| 2 ^ 9) 0b001 == 2 ^ 9
#guard freeScan 10 1 (2 ^ 5 ||| 2 ^ 7) 0b1 == 2 ^ 5 && freeScan 10 2 0 0b11 == 0
#guard pinWord 3 0b001 0b001 (2 ^ 1) (affRow 3 0 true) == 0b011
#guard pinWord 3 0b101 0b101 0 7 == 0b101
#guard unitWord 4 2 true == affRow 4 (2 ^ 2) true
#guard affRow 4 0b0101 true == 0b10101 && affRow 4 0b0101 false == 0b0101
#guard fstStep (0b100, 0b100) (2 * 1 + 1, 2 * 0) == (0b110, 0b110)
#guard fstStep (0b100, 0b100) (2 * 1, 2 * 0 + 1) == (0b110, 0b100)

end PackedCandidates

end CslibFrontierTests.Refuter4nPackedOps
