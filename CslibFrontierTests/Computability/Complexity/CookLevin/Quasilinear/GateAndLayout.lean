/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Clause
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Defining
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Gate
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GateEncoding

/-!
# Quasilinear Cook-Levin Gate, GateEncoding, and Layout Concrete Tests

Consolidated concrete `decide` tests for gates, gadgets, gate encodings, and formula layout.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Gate

open Cslib.Complexity.CookLevin.Quasilinear Cslib.Logic.PL

/-! ### The clauses of a gate -/

/-- The clauses of an `and` gate, slot by slot. -/
example : (Gate.mk .and 2 0 1 0).clause 0 = [(2, false), (0, true), (0, true)] ∧
    (Gate.mk .and 2 0 1 0).clause 2 = [(2, true), (0, false), (1, false)] ∧
    (Gate.mk .and 2 0 1 0).clause 3 = [(2, true), (2, false), (2, false)] := by decide

/-- The assignment of the four variables `0, 1, 2, 3` by four bits. -/
def assign (o a b c : Bool) : ℕ → Bool := fun v => if v = 0 then o else if v = 1 then a
  else if v = 2 then b else c

/-- Whether an assignment satisfies a gate directly, from the meaning of its operation. -/
def holdsBool (σ : ℕ → Bool) (g : Gate) : Bool :=
  match g.op with
  | .assert => σ g.a
  | .imp => !σ g.a || σ g.b
  | _ => σ g.out == g.eval σ

/-- Whether all four clauses of a gate are satisfied. -/
def clausesBool (σ : ℕ → Bool) (g : Gate) : Bool :=
  (List.range 4).all fun s => Clause.eval σ (g.clause s)

/-- For every operation and every assignment of `out, a, b, c`, the four clauses of the gate
`⟨op, 0, 1, 2, 3⟩` hold exactly when the gate does. -/
example : ([.and, .or, .xor, .xnor, .not, .mux, .assert, .imp].all fun op =>
    [false, true].all fun o => [false, true].all fun a => [false, true].all fun b =>
      [false, true].all fun c =>
        clausesBool (assign o a b c) ⟨op, 0, 1, 2, 3⟩ ==
          holdsBool (assign o a b c) ⟨op, 0, 1, 2, 3⟩) = true := by decide

/-- A false assertion violates one of its clauses, a true one satisfies all. -/
example : clausesBool (assign false false false false) ⟨.assert, 0, 1, 0, 0⟩ = false ∧
    clausesBool (assign false true false false) ⟨.assert, 0, 1, 0, 0⟩ = true := by decide

/-! ### Gadgets, evaluated gate by gate -/

/-- The assignment obtained from `σ₀` by giving each defining gate, in order, the value of its
operation on the earlier variables. -/
def run (σ₀ : ℕ → Bool) (gs : List Gate) : ℕ → Bool :=
  gs.foldl (fun σ g => Function.update σ g.out (g.eval σ)) σ₀

/-- The assignment that is `true` exactly on a list of variables. -/
def trueOn (vs : List ℕ) : ℕ → Bool := fun v => decide (v ∈ vs)

/-- All clauses of all gates are satisfied. -/
def allHold (σ : ℕ → Bool) (gs : List Gate) : Bool := gs.all (clausesBool σ)

/-- `eqGadget` on the pairs `(1, 2)` and `(3, 4)` with `tt = 0`: equal pairs. -/
example :
    let σ := run (trueOn [0, 1, 2]) (eqGadget 10 0 [(1, 2), (3, 4)])
    allHold σ (eqGadget 10 0 [(1, 2), (3, 4)]) = true ∧ σ (eqOut 10 0 2) = true := by decide

/-- `eqGadget` with the second pair unequal gives `false`; the theorem `eqGadget_out` predicts
both outputs. -/
example :
    let σ := run (trueOn [0, 1, 2, 4]) (eqGadget 10 0 [(1, 2), (3, 4)])
    allHold σ (eqGadget 10 0 [(1, 2), (3, 4)]) = true ∧ σ (eqOut 10 0 2) = false := by decide

/-- The value predicted by `eqGadget_out` is the one computed, on the unequal pairs. -/
example : (run (trueOn [0, 1, 2, 4]) (eqGadget 10 0 [(1, 2), (3, 4)])) (eqOut 10 0 2) =
    decide (∀ p ∈ ([(1, 2), (3, 4)] : List (ℕ × ℕ)),
      (trueOn [0, 1, 2, 4]) p.1 = (trueOn [0, 1, 2, 4]) p.2) := by
  decide

/-- `ltGadget` compares the number with digits `(v₁, v₃) = (true, false)`, which is `1`, with the
one with digits `(v₂, v₄) = (false, true)`, which is `2`: the first is smaller. -/
example :
    let σ := run (trueOn [1, 4]) (ltGadget 10 0 [(1, 2), (3, 4)])
    allHold σ (ltGadget 10 0 [(1, 2), (3, 4)]) = true ∧ σ (ltOut 10 0 2) = true := by decide

/-- The same numbers compared the other way round: `2 < 1` is `false`. -/
example :
    let σ := run (trueOn [2, 3]) (ltGadget 10 0 [(1, 2), (3, 4)])
    allHold σ (ltGadget 10 0 [(1, 2), (3, 4)]) = true ∧ σ (ltOut 10 0 2) = false := by decide

/-- Equal numbers: not smaller. -/
example :
    let σ := run (trueOn [1, 2]) (ltGadget 10 0 [(1, 2), (3, 4)])
    allHold σ (ltGadget 10 0 [(1, 2), (3, 4)]) = true ∧ σ (ltOut 10 0 2) = false := by decide

/-- `addGadget` with `P` (variable `5`) true adds one: `01 + 1 = 10`, digits least significant
first `(true, false)` and `(false, true)`. -/
example :
    let gs := addGadget 10 0 5 6 [(1, 3), (2, 4)]
    let σ := run (trueOn [0, 1, 4, 5]) gs
    allHold σ gs = true ∧ σ (addOut 10 0 2) = true := by decide

/-- It rejects a wrong increment: `01 + 1 ≠ 11`. -/
example :
    let gs := addGadget 10 0 5 6 [(1, 3), (2, 4)]
    let σ := run (trueOn [0, 1, 3, 4, 5]) gs
    allHold σ gs = true ∧ σ (addOut 10 0 2) = false := by decide

/-- With neither flag set the number is kept. -/
example :
    let gs := addGadget 10 0 5 6 [(1, 3), (2, 4)]
    let σ := run (trueOn [0, 1, 3]) gs
    allHold σ gs = true ∧ σ (addOut 10 0 2) = true := by decide

/-- The guarded decrement wraps around at zero: with `Q` (variable `6`) set and `P` clear, `00 - 1`
is `11` modulo `4`, so the second number `11` is accepted and `00` is rejected. -/
example :
    let gs := addGadget 10 0 5 6 [(1, 3), (2, 4)]
    let σ := run (trueOn [0, 3, 4, 6]) gs
    let σ' := run (trueOn [0, 6]) gs
    allHold σ gs = true ∧ σ (addOut 10 0 2) = true ∧
      allHold σ' gs = true ∧ σ' (addOut 10 0 2) = false := by decide

/-- Decrementing a positive number does not wrap: `01 - 1 = 00`, digits `(true, false)` to
`(false, false)`. -/
example :
    let gs := addGadget 10 0 5 6 [(1, 3), (2, 4)]
    let σ := run (trueOn [0, 1, 6]) gs
    allHold σ gs = true ∧ σ (addOut 10 0 2) = true := by decide

/-- `matchGadget`: the literals `(1, true)` and `(2, false)` hold in `{1}`, not in `{1, 2}`. -/
example :
    let gs := matchGadget 10 0 [(1, true), (2, false)]
    allHold (run (trueOn [0, 1]) gs) gs = true ∧ (run (trueOn [0, 1]) gs) (matchOut 10 0 2) = true ∧
    (run (trueOn [0, 1, 2]) gs) (matchOut 10 0 2) = false := by decide

/-- `tableGadget` with `ff = 7`: a pattern matches in `{1, 2}`, none in `{1}`. -/
example :
    let gs := tableGadget 10 0 7 2 [[(1, true), (2, true)], [(1, false)]]
    allHold (run (trueOn [0, 1, 2]) gs) gs = true ∧
      (run (trueOn [0, 1, 2]) gs) (tableOut 10 7 2 2) = true ∧
      (run (trueOn [0, 1]) gs) (tableOut 10 7 2 2) = false := by decide

/-- Exact width: two patterns of `w = 2` literals fill their `2 * w` addresses, so the output
variables of the gates are exactly `β, β + 1, …` (`Defining`), the length is `2 * w * R + R`, and
`tableOut` is the last of them (variable `19`). -/
example :
    let gs := tableGadget 10 0 7 2 [[(1, true), (2, true)], [(1, false), (2, false)]]
    gs.map Gate.out = List.range' 10 gs.length ∧ gs.length = 2 * 2 * 2 + 2 ∧
      gs.getLast? = some ⟨.or, 19, 18, 17, 0⟩ ∧
      tableOut 10 7 2 2 = 19 := by decide

/-- The same exact-width table satisfies `Defining`, by the theorem for it. -/
example : Defining 10 (tableGadget 10 0 7 2 [[(1, true), (2, true)], [(1, false), (2, false)]]) :=
  defining_tableGadget (by decide) (by decide) (by decide)

/-- Unequal widths still evaluate correctly (above) but leave holes: the second pattern has one
literal, so its two gates sit at `14, 15` after the four of the first, and the output variables
are not contiguous. -/
example :
    let gs := tableGadget 10 0 7 2 [[(1, true), (2, true)], [(1, false)]]
    gs.map Gate.out = [10, 11, 12, 13, 14, 15, 18, 19] ∧
      gs.map Gate.out ≠ List.range' 10 gs.length := by decide

/-! ### Binary numbers -/

/-- Adding one to the all-ones number of three digits gives zero modulo `8`. -/
example : bitsVal (incDigit fun _ => true) 3 = 0 := by decide

/-- Subtracting one from zero wraps around to the all-ones number of three digits, `7`. -/
example : bitsVal (decDigit fun _ => false) 3 = 7 := by decide

/-- Subtracting one from `100` gives `011`. -/
example : bitsVal (decDigit fun j => decide (j = 2)) 3 = 3 := by decide

/-- Adding one to `011` gives `100`. -/
example : bitsVal (incDigit fun j => decide (j < 2)) 3 = 4 := by decide

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Gate

namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.GateEncoding

open Cslib.Complexity.CookLevin.Quasilinear Turing.MultiTapeTM

/-- The ranks of the operations, in declaration order. -/
example : [Gate.Op.and, .or, .xor, .xnor, .not, .mux, .assert, .imp].map Gate.Op.index =
    [0, 1, 2, 3, 4, 5, 6, 7] := by decide

/-- An operation is encoded by the unary word of its rank. -/
example : encGateOp Gate.Op.mux = encUnary 5 := rfl

/-- Operations with equal codes are equal. -/
example : encGateOp Gate.Op.and ≠ encGateOp Gate.Op.or := fun h =>
  absurd (encGateOp.injective h) (by decide)

/-- Gates that differ in one variable have different words. -/
example : encGate (Gate.mk .and 1 2 3 4) ≠ encGate (Gate.mk .and 1 2 3 5) := fun h =>
  absurd (encGate.injective h) (by decide)

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.GateEncoding

namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Layout

open Cslib.Complexity.CookLevin.Quasilinear Cslib.Logic.PL Turing

/-- The layout of one work tape, a state code of width `2` and times of `2` bits. -/
def Λ : Layout := ⟨1, 2, 1⟩

/-- No allowed pairs of finite parts. -/
def D : MachineData := ⟨[], [], []⟩

/-! ### The widths -/

/-- The derived widths: `τ = 2` bits of time, `N = 4` records, and so on. -/
example : Λ.τ = 2 ∧ Λ.N = 4 ∧ Λ.W = 4 ∧ Λ.C = 18 ∧ Λ.RB = 22 ∧ Λ.P = 10 ∧ Λ.L = 3 := by
  decide

/-- The number of constraints of each family, in the order of the numbering. -/
example : Family.all.map Λ.count = [1, 1, 1, 3, 4, 3, 4, 120] := by decide

/-- `countAt` is `count` of the family with that number, and `0` past the last family. -/
example : (List.range 9).map Λ.countAt = [1, 1, 1, 3, 4, 3, 4, 120, 0] := by decide

/-- The numbering of the families is the position in `Family.all`. -/
example : Family.all.map Family.index = [0, 1, 2, 3, 4, 5, 6, 7] ∧
    Family.ofIndex? 3 = some .step ∧ Family.ofIndex? 8 = none := by decide

/-- The first record's variables are numbered after the constants. -/
example : Layout.vTT = 0 ∧ Layout.vFF = 1 ∧ Λ.vRec 0 0 = 2 ∧ Λ.vRec 1 0 = 178 := by decide

/-! ### Codes -/

/-- Symbols, writes and moves decode from their bits. -/
example : ([none, some false, some true].all fun s => decSym (symBit s) == s) = true ∧
    ([none, some none, some (some false), some (some true)].all
      fun w => decWrite (writeBit w) == w) = true ∧
    ([SignType.zero, .pos, .neg].all fun m => decMove (moveBit m) == m) = true ∧
    ([OutView.empty, .one false, .one true, .many].all
      fun o => decOut (outBit o) == o) = true := by decide

/-- A state code out of range decodes to no state: the all-ones code is `7`, above the `3`
states of `Option Bool`. -/
example : decState (State := Bool) (fun _ => true) = none := by decide

/-- The width of the code of states of `Option Bool`. -/
example : stWidth Bool = 3 := by decide

/-! ### Literals and clauses -/

/-- The literals saying that the bits of record `2` from offset `1` are `[true, false]`. -/
example : Λ.fieldLits 2 1 [true, false] = [(Λ.vRec 2 1, true), (Λ.vRec 2 2, false)] := by decide

/-- Clause `0` is slot `0` of the gate of the first switch. -/
example : Λ.clauseAt D ([true][·]?) 0 =
    ((Λ.famGates D ([true][·]?) .switch 0).getD 0 default).clause 0 := by
  decide

/-- After the `4 · 120` clauses of the switches comes slot `0` of the first gate of the other
constraints, the gate `¬ v_FF` defining the first fresh variable. -/
example : Λ.clauseAt D ([true][·]?) 480 =
    (Gate.mk .not (Λ.vAux 0 .consts 0 0) Layout.vFF 0 0).clause 0 := by
  decide

/-- A block of the family with number `8`, which there is none of, names no gate. -/
example : Λ.clauseAt D ([true][·]?) (480 + 4 * Λ.G 0 * Λ.MAXI * 8) = Layout.tautClause := by
  decide

/-- Clause `14900` belongs to the symbol under the input head at time `2`. -/
example : Λ.inputIndex D 14900 = 2 := by decide

/-- It is computed from that symbol alone. -/
example : Λ.clauseAt D ([true, false, true][·]?) 14900 =
    Λ.clauseAt D (fun _ => some true) 14900 := by
  decide

/-- The symbol matters: the four clauses of that gate differ between `true` and `false`. -/
example : (List.range 4).map (fun s => Λ.clauseAt D (fun _ => some true) (14900 + s)) ≠
    (List.range 4).map (fun s => Λ.clauseAt D (fun _ => some false) (14900 + s)) := by
  decide

/-- The tautology is satisfied by every assignment. -/
example : ∀ b : Bool, Clause.eval (fun _ => b) Layout.tautClause = true := by decide

/-- The tautology has three literals, like every clause of the formula. -/
example : Layout.tautClause.length = 3 := rfl

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Layout
