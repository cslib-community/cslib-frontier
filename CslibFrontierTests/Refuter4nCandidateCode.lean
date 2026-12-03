/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.CandidateCode
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.CandidateCode

/-!
# Tests for one candidate of the packed `4n - 9d` refuter

`candidateCode d` is run with `Code.eval` at width `16` on the input words `encode C` of small
circuits, with the memory image of the packed initial state `initialPacked C` at the addresses of
`layout C` above them, family words `W` and an index `i` in the registers of the search, and junk
in every other register. Each run is compared with the pure definitions: the point word
`pCandidateWord N P (W.assign N d i)` in `SReg.point`, the value of the circuit at that point in
`SReg.value`, the instruction bound `pointTime N n + circuitEvalTime C.size`, every register that
`SReg.Kept` names other than these two, and every memory cell below `120`.

The circuits: no line, one constant line, one XOR line, three lines (a negation, an AND and a
constant) and three AND lines. The family words: no pin, fixed parameters, one pin and two pins
(one pin row reads the constant bit `N`), with free parameters that read the index, on every index
below `2 ^ d` for `d = 2`. Guards check that the three AND lines give both values of the circuit,
and that a pin whose row reads the constant bit changes the point word.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nCandidateCode

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Algorithms.WordRAM.Refuter4n

/-! ### Circuits -/

/-- No line on `2` bits: the output is `x₀`. -/
def projCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.empty, fun _ => Wire.input ⟨0, by decide⟩⟩

/-- No inputs and one constant line `g₀ = true`. -/
def constCircuit : Circuit (fullSignature 2 Bool) 0 1 :=
  ⟨(Program.empty : Program (fullSignature 2 Bool) 0 0).gate ⟨FullOp.con true, fun i => i.elim0⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- One XOR line on `3` bits. -/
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

/-! ### The checks -/

/-- The image of `P` at `b` with `N` gate rows, `E` equation words and `n` parameter rows, junk
past it. -/
def imageMem (b N E n : ℕ) (P : PackedState) (c : ℕ) : ℕ :=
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

/-- The start of a candidate: the input of `C` and the image of `initialPacked C` in memory, the
four registers of the image, the family words `W` and the index `i`, junk elsewhere. -/
def start {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (W : FamilyWords) (i : ℕ) :
    Data 48 :=
  ⟨fun r => if r = SReg.base then (layout C).base else if r = SReg.argN then nameBound C
    else if r = SReg.numE then eqnBound C else if r = SReg.numIn then n
    else if r = SReg.free then W.free else if r = SReg.fixed then W.fixed
    else if r = SReg.pin₁ then W.pin₁ else if r = SReg.row₁ then W.row₁
    else if r = SReg.pin₂ then W.pin₂ else if r = SReg.row₂ then W.row₂
    else if r = SReg.index then i else 300 + 7 * r.val,
    fun a => if a < (layout C).base then (Data.init (encode C) : Data 48).mem a
      else imageMem (layout C).base (nameBound C) (eqnBound C) n (initialPacked C) a⟩

/-- Run `candidateCode d` from `start C W i` and check the point word, the value of the circuit at
it, the instruction bound, the kept registers and the memory below `120`. -/
def candCheck {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (d : ℕ) (W : FamilyWords)
    (i : ℕ) : Bool :=
  let x₀ := start C W i
  let pt := pCandidateWord (nameBound C) (initialPacked C) (W.assign (nameBound C) d i)
  match (candidateCode d).eval 16 200 x₀ with
  | some (y, t) => decide (t ≤ pointTime (nameBound C) n + circuitEvalTime C.size) &&
      y.regs SReg.point == pt &&
      y.regs SReg.value == (C.eval fullInterpretation (fun j => pt.testBit j) 0).toNat &&
      (List.finRange 48).all (fun j => !decide (SReg.Kept j) || j == SReg.point ||
        j == SReg.value || y.regs j == x₀.regs j) &&
      (List.range 120).all fun a => y.mem a == x₀.mem a
  | none => false

/-- The value left in `SReg.value` by a run, or `2` if the run fails. -/
def valueOf {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) (d : ℕ) (W : FamilyWords)
    (i : ℕ) : ℕ :=
  match (candidateCode d).eval 16 200 (start C W i) with
  | some (y, _) => y.regs SReg.value
  | none => 2

/-- Family words: no pin, fixed parameters, one pin and two pins, on the first `N` names; the
pin rows read the constant bit `N` (`1 ||| 2 ^ N`) or not. -/
def families (N : ℕ) : List FamilyWords :=
  [⟨2 ^ N - 1, 0, 0, 0, 0, 0⟩, ⟨3 % 2 ^ N, (2 ^ N - 1) / 4 * 4, 0, 0, 0, 0⟩,
    ⟨1, 0, 2 % 2 ^ N, 1, 0, 0⟩, ⟨1, 0, 2 % 2 ^ N, 1 ||| 2 ^ N, 4 % 2 ^ N, 3⟩]

/-- Every family and every index below `2 ^ d` for `d = 2`. -/
def allCheck {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) : Bool :=
  (families (nameBound C)).all fun W => (List.range 4).all fun i => candCheck C 2 W i

#guard allCheck projCircuit
#guard allCheck constCircuit
#guard allCheck xor3Circuit
#guard allCheck mixCircuit
#guard allCheck and3Circuit
-- both values of the circuit occur
-- the line loop gives both values: the three AND lines with `x₂ = x₃ = 1` fixed
#guard (List.range 4).any (fun i => valueOf and3Circuit 2 ⟨3, 12, 0, 0, 0, 0⟩ i == 1) &&
  (List.range 4).any (fun i => valueOf and3Circuit 2 ⟨3, 12, 0, 0, 0, 0⟩ i == 0)
-- a pin row that reads the constant bit `N` changes the point word
#guard let N := nameBound xor3Circuit
  pCandidateWord N (initialPacked xor3Circuit) ((⟨1, 0, 2, 1 ||| 2 ^ N, 0, 0⟩ : FamilyWords).assign
      N 2 0) !=
    pCandidateWord N (initialPacked xor3Circuit) ((⟨1, 0, 2, 1, 0, 0⟩ : FamilyWords).assign N 2 0)

end CslibFrontierTests.Refuter4nCandidateCode
