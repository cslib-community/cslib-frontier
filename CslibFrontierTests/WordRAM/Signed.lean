/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

-- module: exempt (executable #guard interpreter checks)
-- upstream: local-only (tests)

import CslibFrontier.Computability.WordRAM.Signed.Arithmetic
import CslibFrontier.Computability.WordRAM.Signed.ArrayArithmetic.Exec
import CslibFrontier.Computability.WordRAM.Signed.Input
import Mathlib.Tactic.IntervalCases

set_option linter.hashCommand false
/-! ## WordRAMSigned -/

section WordRAMSignedSection

/-!
# Signed arithmetic regressions

Run the assembled unsigned programs, including their halting instruction. Exercise both signed
endpoints, cancellation, negative results, multiplication by zero, Euclidean division and
remainder across all sign combinations, total zero-divisor conventions, one-bit signed words and
overflow exclusions (including minimum/`-1` division). A caller with unrelated registers and
memory checks the preservation API.
-/

namespace CslibFrontierTests.WordRAMSigned

open Cslib.WordRAM
open Cslib.WordRAM.Signed

private def inputs (a b : ℤ) : Data 10 :=
  ⟨fun i => if i.val = 0 then encode a else if i.val = 1 then encode b else 0,
    fun _ => 0⟩

private def caller : Data 10 :=
  ⟨fun i => if i.val = 0 then encode (-8) else if i.val = 1 then encode 7 else 37,
    fun i => i % 17⟩

private def answer (c : Code .standard 10) (w : ℕ) (a b : ℤ) : Option ℕ :=
  (run w (c.program result) 32 ⟨0, inputs a b⟩).map Prod.fst

/-- Encoding, fit bounds, addition, subtraction, multiplication, one-bit words, and overflow. -/
example :
    (decode (encode (-8)) = -8 ∧ encode (-8) = 17 ∧
      Cslib.GenericRAM.Signed.Fits 4 (-8) ∧ Cslib.GenericRAM.Signed.Fits 4 7 ∧
      ¬Cslib.GenericRAM.Signed.Fits 4 8 ∧ ¬Cslib.GenericRAM.Signed.Fits 4 (-9)) ∧
    (answer add 6 (-8) 7 = some (encode (-1)) ∧
      answer add 6 7 (-8) = some (encode (-1)) ∧
      answer add 6 (-3) (-5) = some (encode (-8)) ∧
      answer add 6 3 4 = some (encode 7) ∧
      answer add 6 (-7) 7 = some (encode 0)) ∧
    (answer add 6 (-8) (-8) = some (encode (-16)) ∧
      answer subtract 6 7 (-8) = some (encode 15) ∧
      answer subtract 6 (-8) 7 = some (encode (-15)) ∧
      answer subtract 6 (-8) (-8) = some (encode 0) ∧
      answer subtract 6 (-3) 0 = some (encode (-3))) ∧
    (answer multiply 6 (-8) 1 = some (encode (-8)) ∧
      answer multiply 6 (-2) (-3) = some (encode 6) ∧
      answer multiply 6 2 (-3) = some (encode (-6)) ∧
      answer multiply 6 (-8) 0 = some (encode 0) ∧
      answer multiply 6 0 (-8) = some (encode 0)) ∧
    (Cslib.GenericRAM.Signed.Fits 1 (-1) ∧ Cslib.GenericRAM.Signed.Fits 1 0 ∧
      answer add 3 (-1) (-1) = some (encode (-2)) ∧
      answer subtract 3 0 (-1) = some (encode 1) ∧
      answer multiply 3 (-1) 0 = some (encode 0)) ∧
    -- Multiplication's result-fit premise excludes signed overflow. These routines do not
    -- promise to reproduce source faults: negating the minimum may succeed, while a larger
    -- product faults.
    (¬Cslib.GenericRAM.Signed.Fits 4 ((-8 : ℤ) * -1) ∧
      answer multiply 6 (-8) (-1) = some (encode 8) ∧
      answer multiply 6 (-8) (-8) = none) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- All three contracts hold on concrete bounded caller states, with an unrelated register
and nonzero memory. The output's encoding determines the mathematical integer. -/
example : caller.Bounded 6 := by
  constructor
  · intro i
    simp only [caller, Fits]
    split_ifs <;> decide
  · intro i
    exact lt_of_lt_of_le (Nat.mod_lt i (by decide : 0 < 17)) (by decide : 17 ≤ 2 ^ 6)

example : ∃ y, ExecWithin 6 add caller y 15 ∧
    decode (y.regs result) = -1 ∧ y.regs (9 : Fin 10) = 37 ∧
    y.regs left = encode (-8) ∧ y.mem 11 = 11 := by
  obtain ⟨y, hy, hv, hf⟩ := exec_add (w := 4) (a := -8) (b := 7)
    (by decide) (by decide) caller (by rfl) (by rfl)
  refine ⟨y, hy, ?_, ?_, ?_, ?_⟩
  · simpa only [hv, Cslib.GenericRAM.Signed.Arithmetic.eval, decode_encode] using
      (show (-8 : ℤ) + 7 = -1 by decide)
  · rw [hf.2 9 (by decide)]
    rfl
  · rw [hf.2 left (by decide)]
    rfl
  · rw [hf.1]
    rfl

/-- The public subtraction contract gives a flat halting program, charging its final halt. -/
example : ∃ n ≤ 18, Executes 6 ((subtract (r := 1)).program result)
    ⟨0, inputs (-8) 7⟩ (encode (-15)) n := by
  obtain ⟨y, ⟨n, hn, he⟩, hv, _⟩ := exec_subtract (w := 4) (a := -8) (b := 7)
    (by decide) (by decide) (inputs (-8) 7) (by rfl) (by rfl)
  exact ⟨n + 1, by omega, hv ▸ he.executes result⟩

/-- The multiplication contract also compiles, including the asymmetric negative endpoint. -/
example : ∃ n ≤ 15, Executes 6 ((multiply (r := 1)).program result)
    ⟨0, inputs (-8) 1⟩ (encode (-8)) n := by
  obtain ⟨y, ⟨n, hn, he⟩, hv, _⟩ := exec_multiply (w := 4) (a := -8) (b := 1)
    (by decide) (by decide) (by decide) (inputs (-8) 1) (by rfl) (by rfl)
  exact ⟨n + 1, by omega, hv ▸ he.executes result⟩

/-- Euclidean division and remainder across all four sign combinations, exact multiples,
zero-divisor conventions, asymmetric negative endpoint `-8` at `w = 4`, minimum/`-1` overflow,
and one-bit signed words (`w = 1`). -/
example :
    (answer divide 6 7 3 = some (encode 2) ∧
      answer modulo 6 7 3 = some (encode 1) ∧
      answer divide 6 7 (-3) = some (encode (-2)) ∧
      answer modulo 6 7 (-3) = some (encode 1) ∧
      answer divide 6 (-7) 3 = some (encode (-3)) ∧
      answer modulo 6 (-7) 3 = some (encode 2) ∧
      answer divide 6 (-7) (-3) = some (encode 3) ∧
      answer modulo 6 (-7) (-3) = some (encode 2)) ∧
    (answer divide 6 6 3 = some (encode 2) ∧
      answer modulo 6 6 3 = some (encode 0) ∧
      answer divide 6 6 (-3) = some (encode (-2)) ∧
      answer modulo 6 6 (-3) = some (encode 0) ∧
      answer divide 6 (-6) 3 = some (encode (-2)) ∧
      answer modulo 6 (-6) 3 = some (encode 0) ∧
      answer divide 6 (-6) (-3) = some (encode 2) ∧
      answer modulo 6 (-6) (-3) = some (encode 0) ∧
      answer divide 6 0 (-3) = some (encode 0) ∧
      answer modulo 6 0 (-3) = some (encode 0)) ∧
    (answer divide 6 7 0 = some (encode 0) ∧
      answer divide 6 (-8) 0 = some (encode 0) ∧
      answer divide 6 0 0 = some (encode 0) ∧
      answer modulo 6 7 0 = some (encode 7) ∧
      answer modulo 6 (-8) 0 = some (encode (-8)) ∧
      answer modulo 6 0 0 = some (encode 0)) ∧
    (answer divide 6 (-8) 3 = some (encode (-3)) ∧
      answer modulo 6 (-8) 3 = some (encode 1) ∧
      answer divide 6 (-8) (-3) = some (encode 3) ∧
      answer modulo 6 (-8) (-3) = some (encode 1) ∧
      answer divide 6 (-7) (-8) = some (encode 1) ∧
      answer modulo 6 (-7) (-8) = some (encode 1) ∧
      ¬Cslib.GenericRAM.Signed.Fits 4 ((-8 : ℤ) / -1) ∧
      Cslib.GenericRAM.Signed.Fits 4 ((-8 : ℤ) % -1) ∧
      answer divide 6 (-8) (-1) = some (encode 8) ∧
      answer modulo 6 (-8) (-1) = some (encode 0) ∧
      answer divide 3 (-1) (-1) = some (encode 1) ∧
      answer divide 3 (-1) 0 = some (encode 0) ∧
      answer modulo 3 (-1) (-1) = some (encode 0) ∧
      answer modulo 3 (-1) 0 = some (encode (-1))) :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Division and remainder preserve the caller frame and obey their halting instruction bounds. -/
example : ∃ y, ExecWithin 6 divide caller y 20 ∧
    decode (y.regs result) = -2 ∧ y.regs (9 : Fin 10) = 37 ∧
    y.regs left = encode (-8) ∧ y.mem 11 = 11 := by
  obtain ⟨y, hy, hv, hf⟩ := exec_divide (w := 4) (a := -8) (b := 7)
    (by decide) (by decide) caller (by rfl) (by rfl)
  refine ⟨y, hy, ?_, ?_, ?_, ?_⟩
  · simpa only [hv, Cslib.GenericRAM.Signed.Arithmetic.eval, decode_encode] using
      (show (-8 : ℤ) / 7 = -2 by decide)
  · rw [hf.2 9 (by decide)]
    rfl
  · rw [hf.2 left (by decide)]
    rfl
  · rw [hf.1]
    rfl

example : ∃ n ≤ 14, Executes 6 ((modulo (r := 1)).program result)
    ⟨0, inputs (-8) 7⟩ (encode 6) n := by
  obtain ⟨y, ⟨n, hn, he⟩, hv, _⟩ := exec_modulo (w := 4) (a := -8) (b := 7)
    (by decide) (by decide) (inputs (-8) 7) (by rfl) (by rfl)
  exact ⟨n + 1, by omega, hv ▸ he.executes result⟩

end CslibFrontierTests.WordRAMSigned

end WordRAMSignedSection

/-! ## WordRAMSignedArrayArithmetic -/

section WordRAMSignedArrayArithmeticSection

/-!
# Real signed-array operations used by Strassen

The interpreter executes actual argument setup and the complete native loop. The checked
client also discharges every generic execution premise for nonzero signed inputs and an
in-place destination. These are coefficient-array operations, not a matrix/counting endpoint.
-/


namespace CslibFrontierTests.WordRAMSignedArrayArithmetic

open Cslib.WordRAM Cslib.WordRAM.Signed Cslib.WordRAM.Signed.ArrayArithmetic

private def setup (a b dst n : ℕ) : Code .standard 16 := ram[
  Reg.inputA ← #a; Reg.inputB ← #b; Reg.output ← #dst; Reg.length ← #n ]

private def complete (subtract : Bool) (a b dst n : ℕ) : Code .standard 16 :=
  .seq (setup a b dst n) (program subtract)

-- In-place addition into the first operand: [-3,2]+[5,-7]=[2,-5].
#guard match (complete false 1 3 1 2).eval 8 100 (.init [7, 4, 10, 15, 123]) with
  | some (y, t) => y.mem 1 == encode 2 && y.mem 2 == encode (-5) &&
      y.mem 3 == 10 && y.mem 4 == 15 && y.mem 5 == 123 && t ≤ 60
  | none => false

-- In-place subtraction into the second operand still reads its original future entries.
#guard match (complete true 1 3 3 2).eval 8 100 (.init [7, 4, 10, 15, 123]) with
  | some (y, t) => y.mem 3 == encode (-8) && y.mem 4 == encode 9 &&
      y.mem 1 == 7 && y.mem 2 == 4 && y.mem 5 == 123 && t ≤ 60
  | none => false

-- All three bases may coincide; canonical subtraction produces zero.
#guard match (complete true 1 1 1 2).eval 8 100 (.init [7, 4, 123]) with
  | some (y, _) => y.mem 1 == 0 && y.mem 2 == 0 && y.mem 3 == 123
  | none => false

-- A non-identical partial overlap is rejected by the contract.
example : ¬((1 : ℕ) + 2 ≤ 2 ∨ 2 + 2 ≤ 1 ∨ 1 = 2) := by decide

private def input : List ℕ := [7, 4, 10, 15, 123]
private def u (i : ℕ) : ℤ := if i = 0 then -3 else 2
private def v (i : ℕ) : ℤ := if i = 0 then 5 else -7

example : InputFits 8 input ∧ ∃ y t, t + 1 ≤ 61 ∧
    Runs 8 ((complete false 1 3 1 2).program Reg.output) (State.init input)
      ⟨(complete false 1 3 1 2).size, y⟩ t ∧
    Executes 8 ((complete false 1 3 1 2).program Reg.output) (State.init input) 1 (t + 1) ∧
    y.mem 1 = encode 2 ∧ y.mem 2 = encode (-5) ∧ y.mem 5 = 123 := by
  have hi : InputFits 8 input := by decide
  let x : Data 16 := ((((Data.init input).set Reg.inputA 1).set Reg.inputB 3).set
    Reg.output 1).set Reg.length 2
  have hsetup : ExecWithin 8 (setup 1 3 1 2) (.init input) x 4 := by
    ram_eval [setup, x, Reg.inputA, Reg.inputB, Reg.output, Reg.length]
  obtain ⟨y, hy, values, frame, regs⟩ := exec (w := 6) (n := 2) (A := 3) (B := 7)
    false x u v (by simp [x]) (by decide)
    (by intro i hip; interval_cases i <;> decide)
    (by intro i hip; interval_cases i <;> decide)
    (by intro i hip; interval_cases i <;> decide)
    (by intro i hip; interval_cases i <;> decide)
    (by decide) (by decide) (by decide) (Or.inr (Or.inr (by decide))) (Or.inr (Or.inl (by decide)))
  have he : ExecWithin 8 (complete false 1 3 1 2) (.init input) y 60 := hsetup.seq hy
  have hxout : x.regs Reg.output = 1 := by decide
  have hyout : y.regs Reg.output = 1 := (regs Reg.output (by decide)).trans hxout
  have h0 : y.mem 1 = encode 2 := by
    simpa only [hxout, Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte,
      show u 0 + v 0 = 2 from by decide] using values 0 (by decide)
  have h1 : y.mem 2 = encode (-5) := by
    simpa only [hxout, Nat.reduceAdd, Bool.false_eq_true, ↓reduceIte,
      show u 1 + v 1 = -5 from by decide] using values 1 (by decide)
  have hs : y.mem 5 = 123 := (frame 5 (Or.inr (by decide))).trans (by decide)
  obtain ⟨t, ht, hex⟩ := he
  refine ⟨hi, y, t, by omega, ?_, ?_, h0, h1, hs⟩
  · simpa only [Nat.zero_add, State.init] using hex.runs (pc := 0)
      (p := (complete false 1 3 1 2).program Reg.output) (Program.Contains.self _).append_left
  · simpa only [State.init, hyout] using hex.executes Reg.output

end CslibFrontierTests.WordRAMSignedArrayArithmetic

end WordRAMSignedArrayArithmeticSection

/-! ## WordRAMSignedCompile -/

section WordRAMSignedCompileSection

/-!
# Complete signed-program compilation regressions

Execute source programs and their compiled unsigned instruction lists across all five signed
arithmetic operations, including Euclidean division and remainder, zero divisors, and the
minimum/`-1` source overflow exclusion. Larger loop clients exercise signed comparisons,
aliased arithmetic, memory reads/writes, and repeated signed quotient/remainder steps, with
checked source executions transferred by `executes_compile_input`.
-/

namespace CslibFrontierTests.WordRAMSignedCompile

open Cslib
open GenericRAM.Signed (model)
open GenericRAM.Signed.ToWordRAM
open WordRAM.Signed (encode decode)

private def arithmetic : GenericRAM.Program model 2 :=
  [.op (.const 0 (-3)), .op (.const 1 2), .op (.alu .add 0 ![0, 1]), .halt 0]

private def memoryBranch : GenericRAM.Program model 3 :=
  [.op (.const 0 1), .op (.load 1 0), .op (.const 2 0),
    .branch (.test .lt ![1, 2]) 6, .op (.const 1 7), .jump 7,
    .op (.alu .sub 1 ![2, 1]), .op (.store 0 1), .halt 1]

private def squareAbsSum : GenericRAM.Program model 6 :=
  [.op (.const 0 0), .op (.load 1 0), .op (.const 2 1), .op (.const 3 0),
    .op (.const 5 1),
    .branch (.test .lt ![1, 2]) 13,
    .op (.load 4 2), .branch (.test .lt ![4, 0]) 9, .jump 10,
    .op (.alu .sub 4 ![0, 4]),
    .op (.alu .add 3 ![3, 4]), .op (.alu .add 2 ![2, 5]), .jump 5,
    .op (.copy 4 3), .op (.alu .mul 3 ![3, 4]), .op (.store 0 3), .op (.load 4 0),
    .branch (.test .eq ![3, 4]) 19, .op (.const 4 (-1)), .halt 4]

/-- A negative arithmetic result is returned by both actual interpreters. The target's
twenty-nine instructions include header preparation, relocated control flow and halt. -/
example : GenericRAM.run (M := model) 3 arithmetic 10 (GenericRAM.Signed.initial []) =
    some (-1, 4) ∧ WordRAM.run 5 (compile arithmetic) 29 (WordRAM.State.init []) = some (3, 29) ∧
    WordRAM.run 5 (compile arithmetic) 28 (WordRAM.State.init []) = none := by
  decide

attribute [local irreducible] WordRAM.run in
/-- Both branch directions, a relocated unconditional jump, and encoded stores execute. -/
example : WordRAM.run 6 (compile memoryBranch) 300
      (WordRAM.State.init ([-3].map encode)) = some (6, 47) ∧
    WordRAM.run 6 (compile memoryBranch) 300
      (WordRAM.State.init ([3].map encode)) = some (14, 35) := by
  decide +kernel

/-- The larger source client visits both sign branches and returns the square of 2+3+4. -/
example : GenericRAM.run (M := model) 8 squareAbsSum 200
      (GenericRAM.Signed.initial [-2, 3, -4]) = some (81, 33) ∧
    GenericRAM.run (M := model) 8 squareAbsSum 200
      (GenericRAM.Signed.initial []) = some (0, 12) := by
  decide

/-- Transfer a nontrivial loop, signed tests, memory and aliased arithmetic from a checked
source execution, with ordinary input and an explicit total native instruction bound. -/
example : ∃ n ≤ 1061, WordRAM.Executes 10 (compile squareAbsSum)
    (WordRAM.State.init ([-2, 3, -4].map encode)) 162 n := by
  have hs : GenericRAM.Executes (M := model) 8 squareAbsSum
      (GenericRAM.Signed.initial [-2, 3, -4]) 81 33 :=
    .of_run (fuel := 200) (by decide)
  exact executes_compile_input (by unfold GenericRAM.Signed.InputFits; decide) hs

/-- Empty input is an actual instance of the input/width premises and traverses the exit edge. -/
example : ∃ n ≤ 389, WordRAM.Executes 10 (compile squareAbsSum)
    (WordRAM.State.init []) 0 n := by
  have hs : GenericRAM.Executes (M := model) 8 squareAbsSum
      (GenericRAM.Signed.initial []) 0 12 := .of_run (fuel := 200) (by decide)
  exact executes_compile_input (by unfold GenericRAM.Signed.InputFits; decide) hs

private def oneBit : GenericRAM.Program model 1 := [.op (.const 0 (-1)), .halt 0]

private def storeNegative : GenericRAM.Program model 2 :=
  [.op (.const 0 1), .op (.const 1 (-3)), .op (.store 0 1), .halt 1]

/-- Memory is observable at a translated instruction boundary, before the final halt. -/
example : ∃ y k, k ≤ 101 ∧ WordRAM.Runs 6 (compile storeNegative)
    (WordRAM.State.init []) ⟨197, y⟩ k ∧ y.mem 1 = 7 := by
  let s₀ : GenericRAM.State model 2 := GenericRAM.Signed.initial []
  let s₁ : GenericRAM.State model 2 := ⟨1, s₀.data.set 0 1⟩
  let s₂ : GenericRAM.State model 2 := ⟨2, s₁.data.set 1 (-3)⟩
  let s₃ : GenericRAM.State model 2 := ⟨3, s₂.data.write 1 (-3)⟩
  have h₁ : GenericRAM.Next (M := model) 4 storeNegative s₀ s₁ := by rfl
  have h₂ : GenericRAM.Next (M := model) 4 storeNegative s₁ s₂ := by rfl
  have h₃ : GenericRAM.Next (M := model) 4 storeNegative s₂ s₃ := by rfl
  have hr : GenericRAM.Runs (M := model) 4 storeNegative s₀ s₃ 3 :=
    ((Relation.RelatesInSteps.single h₁).tail _ _ _ _ h₂).tail _ _ _ _ h₃
  obtain ⟨y, k, hk, ht, hm⟩ := runs_compile_input
    (by unfold GenericRAM.Signed.InputFits; decide) hr
  exact ⟨y, k, hk, ht, hm.mem 1⟩

/-- The smallest signed width works. Target code labels may exceed the data word range:
the relocated halt is at 69, although the physical word has only three bits. -/
example : GenericRAM.Signed.InputFits 1 [] ∧
    WordRAM.run 3 (compile oneBit) 8 (WordRAM.State.init []) = some (3, 8) := by
  constructor
  · unfold GenericRAM.Signed.InputFits
    decide
  · decide

private def onlyDiv : GenericRAM.Program model 2 :=
  [.op (.const 0 1), .op (.load 0 0), .op (.const 1 2), .op (.load 1 1),
    .op (.alu .div 0 ![0, 1]), .halt 0]

private def onlyMod : GenericRAM.Program model 2 :=
  [.op (.const 0 1), .op (.load 0 0), .op (.const 1 2), .op (.load 1 1),
    .op (.alu .mod 0 ![0, 1]), .halt 0]

attribute [local irreducible] WordRAM.run GenericRAM.run in
/-- Compiled `.div` and `.mod` programs agree with the signed RAM across all four sign
combinations, zero divisors (`a / 0 = 0`, `a % 0 = a`), and the minimum/`-1` boundary:
at `w = 4`, `(-8) / (-1)` faults in the source model while `(-8) % (-1) = 0` succeeds. -/
example :
    (WordRAM.run 6 (compile onlyDiv) 200 (WordRAM.State.init ([7, 3].map encode))).map Prod.fst =
      some (encode 2) ∧
    (WordRAM.run 6 (compile onlyDiv) 200 (WordRAM.State.init ([7, -3].map encode))).map Prod.fst =
      some (encode (-2)) ∧
    (WordRAM.run 6 (compile onlyDiv) 200 (WordRAM.State.init ([-7, 3].map encode))).map Prod.fst =
      some (encode (-3)) ∧
    (WordRAM.run 6 (compile onlyDiv) 200 (WordRAM.State.init ([-7, -3].map encode))).map Prod.fst =
      some (encode 3) ∧
    (WordRAM.run 6 (compile onlyDiv) 200 (WordRAM.State.init ([7, 0].map encode))).map Prod.fst =
      some (encode 0) ∧
    (WordRAM.run 6 (compile onlyDiv) 200 (WordRAM.State.init ([-8, 0].map encode))).map Prod.fst =
      some (encode 0) ∧
    (WordRAM.run 6 (compile onlyMod) 200 (WordRAM.State.init ([7, 3].map encode))).map Prod.fst =
      some (encode 1) ∧
    (WordRAM.run 6 (compile onlyMod) 200 (WordRAM.State.init ([7, -3].map encode))).map Prod.fst =
      some (encode 1) ∧
    (WordRAM.run 6 (compile onlyMod) 200 (WordRAM.State.init ([-7, 3].map encode))).map Prod.fst =
      some (encode 2) ∧
    (WordRAM.run 6 (compile onlyMod) 200 (WordRAM.State.init ([-7, -3].map encode))).map Prod.fst =
      some (encode 2) ∧
    (WordRAM.run 6 (compile onlyMod) 200 (WordRAM.State.init ([7, 0].map encode))).map Prod.fst =
      some (encode 7) ∧
    (WordRAM.run 6 (compile onlyMod) 200 (WordRAM.State.init ([-8, 0].map encode))).map Prod.fst =
      some (encode (-8)) ∧
    GenericRAM.run (M := model) 4 onlyDiv 20 (GenericRAM.Signed.initial [-8, -1]) = none ∧
    GenericRAM.run (M := model) 4 onlyMod 20 (GenericRAM.Signed.initial [-8, -1]) = some (0, 6) ∧
    (WordRAM.run 6 (compile onlyDiv) 200 (WordRAM.State.init ([-8, -1].map encode))).map Prod.fst =
      some (encode 8) := by
  decide +kernel

/-- Euclidean quotient-accumulation loop: load `[a, b]`, repeatedly accumulate `q ← a / b` and
step `(a, b) ← (b, a % b)` until `b = 0`, store the final Euclidean GCD `a` at address `0`,
and halt with the sum of signed Euclidean quotients. -/
private def euclideanQuotSum : GenericRAM.Program model 5 :=
  [.op (.const 0 1), .op (.load 1 0),
    .op (.const 0 2), .op (.load 2 0),
    .op (.const 0 0), .op (.const 3 0),
    .branch (.test .eq ![2, 0]) 13,
    .op (.alu .div 4 ![1, 2]),
    .op (.alu .add 3 ![3, 4]),
    .op (.alu .mod 4 ![1, 2]),
    .op (.copy 1 2), .op (.copy 2 4), .jump 6,
    .op (.store 0 1), .halt 3]

/-- On `[-23, -5]`, the loop visits `(--)`, `(-+)` and `(++)` division/remainder steps:
`(-23) / (-5) = 5` (rem `2`), `(-5) / 2 = -3` (rem `1`), `2 / 1 = 2` (rem `0`), returning
`5 + (-3) + 2 = 4` in `30` source instructions and transferring within `32 * 30 + 5 = 965`
unsigned instructions. -/
example : GenericRAM.run (M := model) 6 euclideanQuotSum 100
      (GenericRAM.Signed.initial [-23, -5]) = some (4, 30) ∧
    ∃ n ≤ 965, WordRAM.Executes 8 (compile euclideanQuotSum)
      (WordRAM.State.init ([-23, -5].map encode)) (encode 4) n := by
  refine ⟨by decide, ?_⟩
  have hs : GenericRAM.Executes (M := model) 6 euclideanQuotSum
      (GenericRAM.Signed.initial [-23, -5]) 4 30 :=
    .of_run (fuel := 100) (by decide)
  exact executes_compile_input (by unfold GenericRAM.Signed.InputFits; decide) hs

private def overflowing : GenericRAM.Program model 1 := [.op (.const 0 1), .halt 0]

/-- Forward correctness does not assert fault reflection. A source constant may overflow
its signed width and still execute in the wider unsigned representation. -/
example : GenericRAM.run (M := model) 1 overflowing 8 (GenericRAM.Signed.initial []) = none ∧
    WordRAM.run 3 (compile overflowing) 8 (WordRAM.State.init []) = some (2, 8) := by
  decide

end CslibFrontierTests.WordRAMSignedCompile

end WordRAMSignedCompileSection
