/-
Copyright (c) 2026 lean-trominoes contributors, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.GenericRAM.Algebraic
import CslibFrontier.Computability.GenericRAM.Defs
import CslibFrontier.Computability.GenericRAM.Signed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Generic RAM with Boolean values and addresses

A nonnumeric instance exercises indirect memory and counted execution without a word width.
A failed primitive test must fault rather than taking its false branch.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GenericRAM

open Cslib.GenericRAM

private abbrev model : Model where
  Value := Bool
  Address := Bool
  Config := Unit
  Const := Bool
  operations := { Op := Unit, Arity := fun _ => 1 }
  tests := { Op := Unit, Arity := fun _ => 0 }
  constant _ v := some v
  evalOp _ _ args := some (!(args 0))
  evalTest _ _ _ := none
  admissible _ _ := true
  address _ v := some v
  validMove _ _ := true
  validPC _ _ := true

private def initial : State model 2 :=
  ⟨0, Data.init false (fun _ => true)⟩

private def program : Program model 2 :=
  [.op (.const 0 true), .op (.const 1 false), .op (.store 0 1),
    .op (.alu () 1 ![1]), .op (.load 1 0), .halt 1]

example :
    run () program 6 initial = some (false, 6) ∧
    Executes () program initial false 6 ∧
    step () [.branch (.test () ![]) 2, .halt 0, .halt 1] initial = .fault :=
  ⟨by decide,
   Executes.of_run (by decide : run () program 6 initial = some (false, 6)),
   rfl⟩

end CslibFrontierTests.GenericRAM

/-! ### Algebraic GenericRAM checks -/

namespace CslibFrontierTests.GenericRAMAlgebraic

open Cslib.GenericRAM

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable (K : Type*) [Field K] [DecidableEq K] (less : K → K → Option Bool)

private def sumStore : Program (Algebraic.model K less) 5 :=
  [.op (.const 0 (.word 0)),
   .op (.alu .add 3 ![1, 2]),
   .op (.store 0 3),
   .op (.load 4 0),
   .branch (.test .eq ![3, 4]) 6,
   .halt 1,
   .halt 4]

private def sumStart (a b : K) : State (Algebraic.model K less) 5 :=
  ⟨0, ⟨![.inl 0, .inr a, .inr b, .inl 0, .inl 0], fun _ => .inl 0⟩⟩

private theorem sumStore_run (a b : K) :
    run 3 (sumStore K less) 6 (sumStart K less a b) = some (.inr (a + b), 6) := by
  simp! [run, step, sumStore, sumStart, Op.eval, Cond.eval, Outcome.continue,
    Algebraic.model, Algebraic.constant, Algebraic.evalOp, Algebraic.evalTest,
    Algebraic.admissible, Algebraic.address, Data.put, Data.move, Data.set, Data.write,
    Function.update, Function.comp_def, Fin.forall_fin_two, Algebraic.tests,
    Algebraic.operations, Algebraic.Operation.arity]

example : run 3 (sumStore ℝ (fun a b => some (decide (a < b)))) 6
    (sumStart ℝ (fun a b => some (decide (a < b))) 3 4) = some (.inr 7, 6) := by
  convert sumStore_run ℝ (fun a b => some (decide (a < b))) 3 4 using 1
  norm_num

example :
    run 3 (sumStore (ZMod 5) (fun _ _ => none)) 6
      (sumStart (ZMod 5) (fun _ _ => none) 3 4) = some (.inr 2, 6) ∧
    run 3 (sumStore (ZMod 5) (fun _ _ => none)) 5
      (sumStart (ZMod 5) (fun _ _ => none) 3 4) = none := by
  decide

example (q : ℚ) :
    Algebraic.real.constant 3 (.rational q) = some (.inr (q : ℝ)) ∧
    (Algebraic.primeField 5).constant 3 (.rational (mkRat 1 5)) = none ∧
    Algebraic.real.address 3 (.inr 0) = none ∧
    (Algebraic.primeField 5).address 3 (.inr 0) = none ∧
    (Algebraic.primeField 5).address 3 (.inl 8) = none :=
  ⟨by simp [Algebraic.real, Algebraic.model, Algebraic.constant, Rat.cast_def, q.den_ne_zero],
   by decide, rfl, rfl, by decide⟩

example :
    (Algebraic.primeField 5).evalOp 3 .div ![.inr 1, .inr 0] = none ∧
    (Algebraic.primeField 5).evalOp 3 .div ![.inr 4, .inr 2] = some (.inr 2) ∧
    (Algebraic.primeField 5).evalOp 3 .add ![.inl 1, .inr 2] = none ∧
    (Algebraic.primeField 5).evalOp 3 .wordSub ![.inl 1, .inl 2] = none ∧
    (Algebraic.primeField 5).evalOp 3 .toField ![.inl 8] = none ∧
    step 3 ([.op (.alu .wordAdd 0 ![0, 1])] : Program (Algebraic.primeField 5) 2)
      ⟨0, ⟨![.inl 7, .inl 1], fun _ => .inl 0⟩⟩ = .fault := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, rfl⟩
  have h : (4 : ZMod 5) / 2 = 2 := (div_eq_iff (by decide)).2 (by decide)
  change some (Sum.inr ((4 : ZMod 5) / 2)) = some (Sum.inr (2 : ZMod 5))
  rw [h]

example :
    Algebraic.real.evalTest 3 .lt ![.inr 2, .inr 3] = some true ∧
    (Algebraic.primeField 5).evalTest 3 .lt ![.inr 2, .inr 3] = none :=
  ⟨by
     simp! [Algebraic.real, Algebraic.model, Algebraic.evalTest, Algebraic.admissible,
       Fin.forall_fin_two, show (2 : ℝ) < 3 by norm_num],
   by decide⟩

private noncomputable def orderedBranch : Program Algebraic.real 2 :=
  [.branch (.test .lt ![0, 1]) 2, .halt 0, .halt 1]

example : run 2 orderedBranch 2 ⟨0, ⟨![.inr 2, .inr 3], fun _ => .inl 0⟩⟩ =
    some (.inr 3, 2) := by
  simp! [run, step, orderedBranch, Cond.eval, Outcome.continue, Algebraic.real,
    Algebraic.model, Algebraic.evalTest, Algebraic.admissible, Function.comp_def,
    Fin.forall_fin_two, show (2 : ℝ) < 3 by norm_num]

example :
    step 3 ([] : Program (Algebraic.primeField 5) 1)
      ⟨0, Data.init (.inl 0) (fun _ => .inl 0)⟩ = .fault ∧
    step 0 ([.jump 1] : Program (Algebraic.primeField 5) 0)
      ⟨0, Data.init (.inl 0) (fun _ => .inl 0)⟩ = .fault ∧
    step 3 ([.halt 0] : Program (Algebraic.primeField 5) 1)
      ⟨0, Data.init (.inl 8) (fun _ => .inl 0)⟩ = .fault :=
  ⟨rfl, rfl, rfl⟩

end CslibFrontierTests.GenericRAMAlgebraic

/-! ### Signed GenericRAM checks -/

namespace CslibFrontierTests.GenericRAMSigned

open Cslib.GenericRAM Cslib.GenericRAM.Signed

private def next {r : ℕ} (w : ℕ) (s : State model r) : Outcome model r :=
  if s.pc < 2 ^ w then .next s else .fault

private def write {r : ℕ} (w : ℕ) (s : State model r) (dst : Fin r) (v : ℤ) :
    Outcome model r :=
  if Fits w v then next w ⟨s.pc + 1, s.data.set dst v⟩ else .fault

private def referenceStep {r : ℕ} (w : ℕ) (p : Program model r) (s : State model r) :
    Outcome model r :=
  if s.pc ≥ 2 ^ w then .fault else
    match p[s.pc]? with
    | none => .fault
    | some (.op (.const d v)) => write w s d v
    | some (.op (.copy d i)) => write w s d (s.data.regs i)
    | some (.op (.alu f d args)) =>
      write w s d (f.eval (s.data.regs (args 0)) (s.data.regs (args 1)))
    | some (.op (.load d a)) =>
      if s.data.regs a < 0 ∨ s.data.regs a ≥ (2 ^ w : ℕ) then .fault
      else write w s d (s.data.mem (s.data.regs a).toNat)
    | some (.op (.store a i)) =>
      if s.data.regs a < 0 ∨ s.data.regs a ≥ (2 ^ w : ℕ) ∨ ¬Fits w (s.data.regs i)
      then .fault
      else next w ⟨s.pc + 1, s.data.write (s.data.regs a).toNat (s.data.regs i)⟩
    | some (.jump t) => next w ⟨t, s.data⟩
    | some (.branch (.test .eq args) t) =>
      next w ⟨if s.data.regs (args 0) = s.data.regs (args 1) then t else s.pc + 1, s.data⟩
    | some (.branch (.test .lt args) t) =>
      next w ⟨if s.data.regs (args 0) < s.data.regs (args 1) then t else s.pc + 1, s.data⟩
    | some (.halt i) => if Fits w (s.data.regs i) then .halt (s.data.regs i) else .fault

theorem step_eq_reference {r : ℕ} (w : ℕ) (p : Program model r) (s : State model r) :
    step w p s = referenceStep w p s := by
  unfold step referenceStep
  by_cases hpc : s.pc < 2 ^ w
  · simp only [model, hpc, decide_true, ite_true, not_le.mpr hpc, ite_false]
    cases hp : p[s.pc]? with
    | none => rfl
    | some i =>
      cases i with
      | op o =>
        cases o <;>
          simp only [Op.eval, Data.put, Data.move, model, write, next, Outcome.continue,
            Option.bind_some, decide_eq_true_eq] <;> split_ifs <;> simp_all
        omega
      | jump t => simp [Outcome.continue, next, model]
      | branch c t =>
        cases c with
        | test f args => cases f <;> simp [Cond.eval, model, Test.eval, next, Outcome.continue]
      | halt i => simp
  · simp [model, hpc, Nat.le_of_not_gt hpc]

private def negativeProgram : Program model 2 :=
  [.op (.const 0 2), .op (.const 1 5), .op (.alu .sub 0 ![0, 1]),
    .op (.const 1 (-2)), .op (.alu .mul 0 ![0, 1]), .halt 0]

example :
    run (M := model) 4 negativeProgram 6 (initial []) = some (6, 6) ∧
    run (M := model) 4 negativeProgram 5 (initial []) = none :=
  ⟨rfl, rfl⟩

private def signProgram : Program model 2 :=
  [.op (.const 0 1), .op (.load 1 0), .op (.const 0 0), .branch (.test .lt ![1, 0]) 6,
    .op (.const 0 0), .halt 0, .op (.const 0 1), .halt 0]

example :
    (InputFits 4 [-3] ∧ InputFits 4 [0]) ∧
    run (M := model) 4 signProgram 6 (initial [-3]) = some (1, 6) ∧
    run (M := model) 4 signProgram 6 (initial [0]) = some (0, 6) :=
  ⟨by unfold InputFits; decide, rfl, rfl⟩

private def state (v : ℤ) (pc : ℕ := 0) : State model 1 :=
  ⟨pc, ⟨fun _ => v, fun _ => v⟩⟩

example :
    (Fits 4 (-8) ∧ Fits 4 7 ∧ ¬Fits 4 (-9) ∧ ¬Fits 4 8) ∧
    step (M := model) 4 [.op (.alu .add 0 ![0, 0])] (state 7) = .fault ∧
    step (M := model) 4 [.op (.const 0 (-9))] (state 0) = .fault ∧
    (Arithmetic.eval .div (-3) 0 = 0 ∧ Arithmetic.eval .mod (-3) 0 = -3) :=
  ⟨by decide, rfl, rfl, by decide⟩

example :
    step (M := model) 4 [.op (.copy 0 0)] (state 8) = .fault ∧
    step (M := model) (r := 1) 4 [.op (.load 0 0)] ⟨0, ⟨fun _ => 0, fun _ => 8⟩⟩ = .fault ∧
    step (M := model) 4 [.op (.store 0 1)] ⟨0, ⟨![0, 8], fun _ => 0⟩⟩ = .fault ∧
    step (M := model) 4 [.halt 0] (state 8) = .fault :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    step (M := model) 4 [.op (.load 0 0)] (state (-1)) = .fault ∧
    step (M := model) 4 [.op (.store 0 0)] (state 16) = .fault ∧
    step (M := model) 4 [.jump 16] (state 0) = .fault ∧
    step (M := model) 4 (List.replicate 17 (.halt 0)) (state 0 16) = .fault ∧
    step (M := model) 1 [.jump 1, .op (.copy 0 0)] (state 0 1) = .fault ∧
    step (M := model) 0 [.halt 0] (state 0) = .fault ∧
    step (M := model) 0 [.jump 0] (state 0) = .next (state 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CslibFrontierTests.GenericRAMSigned
