/-
Copyright (c) 2026 Ryan Anderson, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson, Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Algorithms.WordRAM.Refuter4n.RefuterCode
meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.RefuterCode
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.Structured.FastEval
meta import CslibFrontier.Computability.WordRAM.Structured.FastEval
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontierTests.Refuter4nCircuits
meta import CslibFrontierTests.Refuter4nCircuits

/-!
# Tests for the packed `4n - 9d` refuter as one uniform Word-RAM program

`refuterCode ev` is executed with `Code.eval` from the uniform input words `encodeInput d C` of
small circuits, with concrete uniform evaluators, and the result register is compared with the
result word of `refuteSearch`.

* `refIs` runs the single uniform program at an admitted width (`RefuterFits`, decided) and
  checks the result word against `resultWord (refuteSearch C (f n) d)` and the expected word, the
  instruction count against `refuterTime d ev C`, and that the circuit cells `1..3+3*C.size` are
  intact.
* The evaluators: `constEvaluator b` for the constant family `b` (one instruction, no workspace)
  and `bitEvaluator` for `x ↦ x 0` (`false` at `n = 0`; a one-cell window that it overwrites with
  the point, so the window is dirty from the second call on).
* The circuits (the shared fixtures of `CslibFrontierTests.Refuter4nCircuits`, and `and1Circuit`
  and `auxCircuit` here) cover four of the five cases of the family of the terminal state
  (`caseOf`): a constant output, a parameter output with a pivot, an auxiliary output over no
  gates and the minimal gate, with `d` from `0` to `3`, and both values of the success flag. No
  run on these circuits ends in the Case 5a gate; that branch of the family code is executed on a
  hand-written image in `CslibFrontierTests.Refuter4nFamilyCode`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nRefuterCode

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM Cslib.BitString
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Circuits.Boolean.AffineDisperserCore
open Cslib.Algorithms.WordRAM.Refuter4n
open CslibFrontierTests.Refuter4nCircuits (projCircuit constCircuit xor3Circuit and3Circuit
  degCircuit swapCircuit pairAndCircuit)

/-! ### Uniform evaluators -/

/-- The registers of the test evaluators: the point, the base, the result, a scratch and length. -/
abbrev eInp : Fin 5 := 0
abbrev eBase : Fin 5 := 1
abbrev eOut : Fin 5 := 2
abbrev eTmp : Fin 5 := 3
abbrev eLen : Fin 5 := 4

/-- The constant `b`. -/
def constCode (b : Bool) : Code .standard 5 := ram[ eOut ← #b.toNat ]

/-- The constant family `b` in one instruction: the point in register `0`, the (unused) base in
register `1`, the result in register `2`, and length in register `4`. -/
def constEvaluator (b : Bool) : FramedEvaluator (fun _ _ => b) 5 where
  code := constCode b
  len := 4
  inp := 0
  base := 1
  out := 2
  space _ := 0
  cost _ := 1
  len_ne_inp := by decide
  len_ne_base := by decide
  inp_ne_base := by decide
  space_le_cost _ := Nat.zero_le _
  exec := @fun w n x s hw _ _ _ => by
    have hb : Fits w b.toNat :=
      Nat.lt_of_le_of_lt (Bool.toNat_le b) (Nat.one_lt_two_pow (by omega))
    refine WP.exists_execWithin ?_
    wram_exec [constCode, hb]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, Modifies.refl _ _⟩

/-- The first bit of the point (`false` at `n = 0`). -/
def firstBit : ∀ n, BooleanFunction n
  | 0, _ => false
  | _ + 1, x => x 0

/-- The first bit of the point, through a one-cell window that the code overwrites. -/
def bitCode : Code .standard 5 := ram[
  *eBase ← eInp; eTmp ← #1; eOut ← *eBase; eOut ← eOut &&& eTmp ]

/-- `firstBit` across all lengths: four instructions and a window of one cell. -/
def bitEvaluator : FramedEvaluator firstBit 5 where
  code := bitCode
  len := 4
  inp := 0
  base := 1
  out := 2
  space _ := 1
  cost _ := 4
  len_ne_inp := by decide
  len_ne_base := by decide
  inp_ne_base := by decide
  space_le_cost _ := by decide
  exec := @fun w n x s hw _ _ hx => by
    have h1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
    have hbit : pointWord x &&& 1 = (firstBit n x).toNat := by
      cases n with
      | zero =>
        have h0 : pointWord x < 1 := (equivFin 0 x).isLt
        have : pointWord x = 0 := by omega
        simp [firstBit]
      | succ m =>
        rw [← Nat.shiftRight_zero (n := pointWord x), Nat.shiftRight_and_one]
        exact congrArg Bool.toNat (testBit_equivFin x 0)
    have hf : Fits w (pointWord x &&& 1) := Nat.lt_of_le_of_lt Nat.and_le_right h1
    refine WP.exists_execWithin ?_
    wram_exec [bitCode, hx, h1, hf]
    refine ⟨by wram_simp; exact hbit, by wram_simp, by wram_simp, by wram_simp,
      Modifies.block_iff.2 fun a ha => ?_⟩
    dsimp only at ha
    have hne : a ≠ s.regs 1 := by omega
    wram_simp

/-! ### Circuits -/

/-- One AND line on `3` bits: `g₀ = x₀ ∧ x₁`. -/
def and1Circuit : Circuit (fullSignature 2 Bool) 3 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 && xs 1,
      fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-! ### The checks -/

/-- `RefuterFits` is decided from its own definition (and that of `FitsWidth`), so the checks run
at exactly the widths the theorems admit. -/
instance {n r : ℕ} {f : ∀ n, BooleanFunction n} (d : ℕ) (ev : FramedEvaluator f r)
    (C : Circuit (fullSignature 2 Bool) n 1) (w : ℕ) : Decidable (RefuterFits d ev C w) := by
  unfold RefuterFits FitsWidth
  infer_instance

/-- The terminal state of the run of the refuter on `C`. -/
def terminal {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) :
    Cslib.Circuits.Boolean.AffineDisperser4n.State n :=
  refuterLoop (initialState C) (refuterMeasure (initialState C))

/-- The case of the family of the terminal state: `0` a constant output, `1` a parameter output,
`2` an auxiliary output over no gates, `3` the Case 5a gate, `4` the minimal gate. -/
def caseOf {n : ℕ} (C : Circuit (fullSignature 2 Bool) n 1) : ℕ :=
  match (terminal C).out.arg with
  | .const _ => 0
  | .node u =>
    if u ∈ (terminal C).params then 1
    else if (terminal C).gates.card = 0 then 2
    else if (findAndOnPair (terminal C)).isSome then 3 else 4

/-- Run the uniform `refuterCode ev` on `encodeInput d C` at width `w`: the width is admitted, the
result register holds `word` equal to `resultWord (refuteSearch C (f n) d)`, the count is within
`refuterTime d ev C`, and the circuit input cells `1 .. (layout C).base - 1` are intact. -/
def refIs {n r : ℕ} {f : ∀ n, BooleanFunction n} (d : ℕ) (ev : FramedEvaluator f r)
    (C : Circuit (fullSignature 2 Bool) n 1) (w fuel word : ℕ) : Bool :=
  let rw := resultWord (refuteSearch C (f n) d)
  let x₀ : Data (49 + r) := .init (encodeInput d C)
  rw == word && decide (RefuterFits d ev C w) &&
  match (refuterCode ev).eval w fuel x₀ with
  | some (y, t) => y.regs (searchBank r SReg.result) == rw &&
      decide (t ≤ refuterTime d ev C) &&
      (List.range ((layout C).base - 1)).all (fun a => y.mem (a + 1) == x₀.mem (a + 1))
  | none => false

/-- The result word of the run, and its instruction count. -/
def refRun {n r : ℕ} {f : ∀ n, BooleanFunction n} (d : ℕ) (ev : FramedEvaluator f r)
    (C : Circuit (fullSignature 2 Bool) n 1) (w fuel : ℕ) : Option (ℕ × ℕ) :=
  ((refuterCode ev).eval w fuel (.init (encodeInput d C) : Data (49 + r))).map fun yt =>
    (yt.1.regs (searchBank r SReg.result), yt.2)

/-- Three XOR lines on `3` bits: `g₀ = x₀ ⊕ x₁`, `g₁ = x₀ ⊕ x₁`, `g₂ = g₀ ⊕ g₁`. The output of
the terminal state is an auxiliary variable over no gates. -/
def auxCircuit : Circuit (fullSignature 2 Bool) 3 1 :=
  let p0 : Program (fullSignature 2 Bool) 3 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 ^^ xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.gate ⟨1, by decide⟩⟩
  ⟨p3, fun _ => Wire.gate ⟨2, by decide⟩⟩

/-! ### The cases of the family -/

-- a parameter output (`1`), a constant output (`0`), the minimal gate (`4`), an auxiliary output
-- over no gates (`2`)
#guard [caseOf projCircuit, caseOf constCircuit, caseOf xor3Circuit, caseOf degCircuit,
  caseOf and1Circuit, caseOf and3Circuit, caseOf pairAndCircuit, caseOf swapCircuit,
  caseOf auxCircuit] == [1, 0, 1, 1, 4, 0, 0, 1, 2]

/-! ### Uniform runs

The result word is `0` when the search finds no point and `2 * pointWord x + 1` otherwise. -/

-- no line (the circuit loop runs no iteration), a parameter output; no input, a constant output
-- (`d = 0, 1`); one XOR line (`d = 0, 2, 3`); a degenerate line; one AND line (the minimal gate)
#guard refIs 1 (constEvaluator true) projCircuit 7 200 1 &&
  refIs 2 bitEvaluator projCircuit 7 200 0 &&
  refIs 0 (constEvaluator false) constCircuit 7 200 1 &&
  refIs 1 (constEvaluator false) constCircuit 7 200 1 &&
  refIs 0 bitEvaluator xor3Circuit 7 200 0 &&
  refIs 2 bitEvaluator xor3Circuit 7 200 7 &&
  refIs 3 (constEvaluator true) xor3Circuit 7 200 1 &&
  refIs 1 (constEvaluator false) degCircuit 7 200 0 &&
  refIs 1 (constEvaluator true) and1Circuit 7 200 1 &&
  refIs 2 bitEvaluator and1Circuit 7 200 0

-- runs with pair steps, and an auxiliary output over no gates (`findAffineRepCode`)
#guard refIs 1 (constEvaluator true) and3Circuit 9 200 1 &&
  refIs 1 bitEvaluator pairAndCircuit 10 200 9 &&
  refIs 0 (constEvaluator false) swapCircuit 9 200 0 &&
  refIs 0 (constEvaluator true) auxCircuit 8 200 1 &&
  refIs 1 bitEvaluator auxCircuit 8 200 3

-- the instruction count of one run, and its bound
#guard (refRun 1 (constEvaluator true) projCircuit 7 200).map (·.2) == some 844 &&
  refuterTime 1 (constEvaluator true) projCircuit == 233638

end CslibFrontierTests.Refuter4nRefuterCode
