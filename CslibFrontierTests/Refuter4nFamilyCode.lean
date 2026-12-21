/-
Copyright (c) 2026 Christian Reitwiessner, Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Ryan Anderson
-/

module
-- upstream: local-only (test)

import CslibFrontier.Algorithms.WordRAM.Refuter4n.FamilyCode
meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.FamilyCode
import CslibFrontierTests.Refuter4nCircuits
meta import CslibFrontierTests.Refuter4nCircuits

/-!
# Tests for the Word-RAM input layout, candidate code, and family code of the `4n - 9d` refuter

Executes `initCode`, `candidateCode`, and `familyCode` via `Code.eval` on small circuits and
hand-written terminal packed states covering every branch (including all four Case 5a combinations).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nFamilyCode

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Algorithms.WordRAM.Refuter4n
open CslibFrontierTests.Refuter4nCircuits (projCircuit constCircuit xor3Circuit and3Circuit
  mixCircuit)

/-! ### Input layout and `initCode` -/

#guard encode projCircuit == [2, 0, 0]
#guard encode constCircuit == [0, 1, 17, 0, 0, 0]
#guard encode xor3Circuit == [3, 1, 6, 0, 1, 3]
#guard encode mixCircuit == [2, 3, 3, 0, 0, 8, 2, 1, 17, 0, 0, 3]

private def storedB (L : Layout) (P : PackedState) (mem : ℕ → ℕ) : Bool :=
  mem L.base == P.params && mem (L.base + 1) == P.aux && mem (L.base + 2) == P.gates &&
    mem (L.base + 3) == P.out && mem (L.base + 4) == P.pairs.length &&
    ((List.range P.gateRows.length).all fun J =>
      mem (L.rowAddr J 0) == (P.gateRows.getD J ⟨0, 0, 0⟩).tt &&
      mem (L.rowAddr J 1) == (P.gateRows.getD J ⟨0, 0, 0⟩).left &&
      mem (L.rowAddr J 2) == (P.gateRows.getD J ⟨0, 0, 0⟩).right) &&
    ((List.range P.eqnRows.length).all fun e => mem (L.eqnAddr e) == P.eqnRows.getD e 0) &&
    ((List.range P.phiRows.length).all fun i => mem (L.phiAddr i) == P.phiRows.getD i 0) &&
    ((List.range P.pairs.length).all fun k =>
      mem (L.pairAddr k 0) == (P.pairs.getD k (0, 0)).1 &&
      mem (L.pairAddr k 1) == (P.pairs.getD k (0, 0)).2)

private def runInitCheck {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (w : ℕ) : Bool :=
  match initCode.eval w 100 (.init (encode C) : Data 24) with
  | some (y, t) => storedB (layout C) (initialPacked C) y.mem && decide (t ≤ initTime C)
  | none => false

#guard runInitCheck projCircuit 7
#guard runInitCheck constCircuit 7
#guard runInitCheck xor3Circuit 7
#guard runInitCheck mixCircuit 7
#guard runInitCheck mixCircuit 12

/-! ### Shared packed-state memory image -/

private def imageMem (b N E n : ℕ) (P : PackedState) (c : ℕ) : ℕ :=
  let Q := b + 5 + 3 * N
  if c = b then P.params else if c = b + 1 then P.aux else if c = b + 2 then P.gates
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

/-! ### `candidateCode` -/

private def candStart {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (d : ℕ) (W : FamilyWords)
    (i : ℕ) : Data 48 :=
  ⟨fun r => if r = SReg.base then (layout C).base else if r = SReg.argN then nameBound C
    else if r = SReg.numE then eqnBound C else if r = SReg.numIn then n
    else if r = SReg.free then W.free else if r = SReg.fixed then W.fixed
    else if r = SReg.pin₁ then W.pin₁ else if r = SReg.row₁ then W.row₁
    else if r = SReg.pin₂ then W.pin₂ else if r = SReg.row₂ then W.row₂
    else if r = SReg.index then i else if r = SReg.dim then d
    else if r = SReg.limit then 2 ^ d else 300 + 7 * r.val,
    fun a => if a < (layout C).base then (Data.init (encode C) : Data 48).mem a
      else imageMem (layout C).base (nameBound C) (eqnBound C) n (initialPacked C) a⟩

private def candCheck {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (d : ℕ) (W : FamilyWords)
    (i : ℕ) : Bool :=
  let x₀ := candStart C d W i
  let pt := pCandidateWord (nameBound C) (initialPacked C) (W.assign (nameBound C) d i)
  match candidateCode.eval 16 200 x₀ with
  | some (y, t) => decide (t ≤ pointTime (nameBound C) n + circuitEvalTime C.size) &&
      y.regs SReg.point == pt &&
      y.regs SReg.value == (C.eval fullInterpretation (fun j => pt.testBit j) 0).toNat &&
      (List.finRange 48).all (fun j => !decide (SReg.Kept j) || j == SReg.point ||
        j == SReg.value || y.regs j == x₀.regs j) &&
      (List.range 120).all fun a => y.mem a == x₀.mem a
  | none => false

private def valueOf {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (d : ℕ) (W : FamilyWords)
    (i : ℕ) : ℕ :=
  match candidateCode.eval 16 200 (candStart C d W i) with
  | some (y, _) => y.regs SReg.value
  | none => 2

private def families (N : ℕ) : List FamilyWords :=
  [⟨2 ^ N - 1, 0, 0, 0, 0, 0⟩, ⟨3 % 2 ^ N, (2 ^ N - 1) / 4 * 4, 0, 0, 0, 0⟩,
    ⟨1, 0, 2 % 2 ^ N, 1, 0, 0⟩, ⟨1, 0, 2 % 2 ^ N, 1 ||| 2 ^ N, 4 % 2 ^ N, 3⟩]

private def allCandCheck {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) : Bool :=
  (families (nameBound C)).all fun W => (List.range 4).all fun i => candCheck C 2 W i

#guard allCandCheck projCircuit
#guard allCandCheck constCircuit
#guard allCandCheck xor3Circuit
#guard allCandCheck mixCircuit
#guard allCandCheck and3Circuit
#guard (List.range 4).any (fun i => valueOf and3Circuit 2 ⟨3, 12, 0, 0, 0, 0⟩ i == 1) &&
  (List.range 4).any (fun i => valueOf and3Circuit 2 ⟨3, 12, 0, 0, 0, 0⟩ i == 0)
#guard let N := nameBound xor3Circuit
  pCandidateWord N (initialPacked xor3Circuit) ((⟨1, 0, 2, 1 ||| 2 ^ N, 0, 0⟩ : FamilyWords).assign
      N 2 0) !=
    pCandidateWord N (initialPacked xor3Circuit) ((⟨1, 0, 2, 1, 0, 0⟩ : FamilyWords).assign N 2 0)

/-! ### `familyCode` (including all four Case 5a combinations) -/

private def rows (k : ℕ) : List GateRow := List.replicate k ⟨0, 0, 0⟩
private def pConst : PackedState := ⟨7, 0, 0, rows 3, [], 2, [(1, 2)], [1, 6, 13]⟩
private def pParam : PackedState := ⟨7, 0, 0, rows 3, [], 7, [(1, 2)], [1, 6, 13]⟩
private def pParamFst : PackedState := ⟨7, 0, 0, rows 3, [], 4, [(1, 2)], [1, 6, 13]⟩
private def pAux : PackedState := ⟨7, 24, 0, rows 5, [109, 85], 10, [], [1, 6, 37]⟩
private def pAuxPair : PackedState := ⟨7, 24, 0, rows 5, [109, 85], 11, [(0, 5)], [1, 6, 37]⟩
private def pAnd : PackedState :=
  ⟨15, 0, 112, rows 4 ++ [⟨8, 3, 7⟩, ⟨8, 6, 4⟩, ⟨8, 2, 4⟩], [], 16, [(0, 2)], [9, 130, 6, 8]⟩
private def pAndRight : PackedState :=
  ⟨15, 0, 112, rows 4 ++ [⟨8, 3, 7⟩, ⟨8, 6, 5⟩, ⟨4, 2, 4⟩], [], 16, [(3, 5)], [9, 130, 6, 8]⟩
private def pAndSnd : PackedState :=
  ⟨15, 0, 112, rows 4 ++ [⟨8, 3, 7⟩, ⟨8, 6, 4⟩, ⟨8, 2, 4⟩], [], 16, [(2, 0)], [9, 130, 6, 8]⟩
private def pAndRightFst : PackedState :=
  ⟨15, 0, 112, rows 4 ++ [⟨8, 3, 7⟩, ⟨8, 6, 5⟩, ⟨4, 2, 4⟩], [], 16, [(5, 3)], [9, 130, 6, 8]⟩
private def pMin : PackedState := ⟨7, 0, 8, rows 3 ++ [⟨2, 2, 3⟩], [], 11, [], [1, 6, 21]⟩
private def pMinLeft : PackedState := ⟨7, 0, 8, rows 3 ++ [⟨8, 3, 2⟩], [], 11, [], [1, 6, 21]⟩
private def pMinConst : PackedState := ⟨7, 0, 8, rows 3 ++ [⟨8, 1, 3⟩], [], 11, [], [1, 6, 21]⟩

private def famStart (b N E : ℕ) (P : PackedState) : Data 48 :=
  ⟨fun i => if i = SReg.base then b else if i = SReg.argN then N else if i = SReg.numE then E
    else if i = SReg.numIn then P.phiRows.length else 31 * i.val + 5,
    fun a => if a = 2 ∨ a = 3 then 0 else if a < b then 7 * a + 3
      else imageMem b N E P.phiRows.length P a⟩

private def famCheck (N E : ℕ) (P : PackedState) : Bool :=
  let x := famStart 20 N E P
  let W := pFamilyWords N E P
  match familyCode.eval 12 2000 x with
  | some (y, t) =>
    decide ((⟨y.regs SReg.free, y.regs SReg.fixed, y.regs SReg.pin₁, y.regs SReg.row₁,
      y.regs SReg.pin₂, y.regs SReg.row₂⟩ : FamilyWords) = W) && decide (t ≤ familyTime N E) &&
      y.regs SReg.base == 20 && y.regs SReg.argN == N && y.regs SReg.numE == E &&
      y.regs SReg.numIn == P.phiRows.length &&
      (List.range (20 + 5 + 3 * N + E + P.phiRows.length + 2 * N)).all fun a => y.mem a == x.mem a
  | none => false

private def pointCheck (N E d : ℕ) (P : PackedState) : Bool :=
  match familyCode.eval 12 2000 (famStart 20 N E P) with
  | some (y, _) => (List.range (2 ^ d)).all fun i =>
      let y' := ((y.set SReg.index i).set SReg.dim d).set SReg.limit (2 ^ d)
      match candidateCode.eval 12 2000 y' with
      | some (z, t) =>
        z.regs SReg.point == pCandidateWord N P ((pFamilyWords N E P).assign N d i) &&
          z.regs SReg.value == z.regs SReg.point % 2 &&
          decide (t ≤ pointTime N P.phiRows.length + circuitEvalTime 0)
      | none => false
  | none => false

#guard famCheck 3 0 pConst && famCheck 3 0 pParam && famCheck 3 0 pParamFst
#guard famCheck 5 2 pAux && famCheck 5 2 pAuxPair
#guard famCheck 7 0 pAnd && famCheck 7 0 pAndRight
#guard famCheck 7 0 pAndSnd && famCheck 7 0 pAndRightFst
#guard famCheck 4 0 pMin && famCheck 4 0 pMinLeft && famCheck 4 0 pMinConst
#guard pointCheck 3 0 2 pConst && pointCheck 3 0 2 pParam && pointCheck 5 2 2 pAux
#guard pointCheck 7 0 2 pAnd && pointCheck 7 0 3 pAndRight
#guard pointCheck 7 0 1 pAndSnd && pointCheck 7 0 2 pAndRightFst
#guard pointCheck 4 0 0 pMin && pointCheck 4 0 2 pMinLeft

end CslibFrontierTests.Refuter4nFamilyCode
