/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: local-only (test)

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.RefuterCode
public meta import CslibFrontier.Algorithms.WordRAM.Refuter4n.RefuterCode
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Tests for the packed `4n - 9d` refuter as one Word-RAM program

`refuterCode d ev` is executed with `Code.eval` from the input words `encode C` of small
circuits, with concrete evaluators, and the result register is compared with the result word of
the search `refuteSearch` of the refuter.

* `refCheck` runs the program at an admitted width (`fitsB` is `RefuterFits` as a boolean) and
  checks the result word against `resultWord (refuteSearch C f d)`, the instruction count against
  `refuterTime d ev C`, and that the input cells are intact.
* The evaluators: `constEvaluator n b` for the constant function `b` (one instruction, no
  workspace) and `bitEvaluator n` for `x ↦ x 0` on `n + 1` bits (a one-cell window that it
  overwrites with the point, so the window is dirty from the second call on).
* The circuits cover four of the five cases of the family of the terminal state (`caseOf`): a
  constant output, a parameter output with a pivot, an auxiliary output over no gates and the
  minimal gate, with `d` from `0` to `3`, and both values of the success flag. No run on these
  circuits ends in the Case 5a gate; that branch of the family code is executed on a hand-written
  image in `CslibFrontierTests.Refuter4nFamilyCode`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Refuter4nRefuterCode

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.WordRAM Cslib.BitString
open Cslib.Circuits.Boolean.AffineDisperser4n Cslib.Circuits.Boolean.SemiCircuit
open Cslib.Circuits.Boolean.AffineDisperserCore
open Cslib.Algorithms.WordRAM.Refuter4n

/-! ### Evaluators -/

/-- The registers of the test evaluators: the point, the base, the result and a scratch. -/
abbrev eInp : Fin 4 := 0
abbrev eBase : Fin 4 := 1
abbrev eOut : Fin 4 := 2
abbrev eTmp : Fin 4 := 3

/-- The constant `b`. -/
def constCode (b : Bool) : Code .standard 4 := ram[ eOut ← #b.toNat ]

/-- The constant function `b` in one instruction: the point in register `0`, the (unused) base in
register `1`, the result in register `2`. -/
def constEvaluator (n : ℕ) (b : Bool) : FramedEvaluator n (fun _ => b) 4 where
  code := constCode b
  inp := 0
  base := 1
  out := 2
  space := 0
  cost := 1
  inp_ne_base := by decide
  space_le_cost := Nat.zero_le _
  exec := @fun w x s hw _ _ => by
    have hb : Fits w b.toNat :=
      Nat.lt_of_le_of_lt (Bool.toNat_le b) (Nat.one_lt_two_pow (by omega))
    refine WP.exists_execWithin ?_
    wram_exec [constCode, hb]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, Modifies.refl _ _⟩

/-- The first bit of the point, through a one-cell window that the code overwrites. -/
def bitCode : Code .standard 4 := ram[
  *eBase ← eInp; eTmp ← #1; eOut ← *eBase; eOut ← eOut &&& eTmp ]

/-- `x ↦ x 0` on `n + 1` bits: four instructions and a window of one cell. -/
def bitEvaluator (n : ℕ) : FramedEvaluator (n + 1) (fun x => x 0) 4 where
  code := bitCode
  inp := 0
  base := 1
  out := 2
  space := 1
  cost := 4
  inp_ne_base := by decide
  space_le_cost := by decide
  exec := @fun w x s hw _ hx => by
    have h1 : Fits w 1 := Nat.one_lt_two_pow (by omega)
    have hbit : pointWord x &&& 1 = (x 0).toNat := by
      rw [← Nat.shiftRight_zero (n := pointWord x), Nat.shiftRight_and_one]
      exact congrArg Bool.toNat (testBit_equivFin x 0)
    have hf : Fits w (pointWord x &&& 1) := Nat.lt_of_le_of_lt Nat.and_le_right h1
    refine WP.exists_execWithin ?_
    wram_exec [bitCode, hx, h1, hf]
    refine ⟨by wram_simp; exact hbit, by wram_simp, by wram_simp,
      Modifies.block_iff.2 fun a ha => ?_⟩
    dsimp only at ha
    have hne : a ≠ s.regs 1 := by omega
    wram_simp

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

/-- One degenerate line on `2` bits: `g₀ = x₀ ∧ x₀`. -/
def degCircuit : Circuit (fullSignature 2 Bool) 2 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 && xs 1, fun _ => Wire.input ⟨0, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- One AND line on `3` bits: `g₀ = x₀ ∧ x₁`. -/
def and1Circuit : Circuit (fullSignature 2 Bool) 3 1 :=
  ⟨Program.gate Program.empty
    ⟨FullOp.fn fun xs => xs 0 && xs 1,
      fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨1, by decide⟩⟩,
    fun _ => Wire.gate ⟨0, by decide⟩⟩

/-- Three AND lines on `4` bits: `g₀ = x₀ ∧ x₂`, `g₁ = x₁ ∧ x₃`, `g₂ = g₀ ∧ g₁`. -/
def and3Circuit : Circuit (fullSignature 2 Bool) 4 1 :=
  let p0 : Program (fullSignature 2 Bool) 4 0 := Program.empty
  let p1 := p0.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨0, by decide⟩ else Wire.input ⟨2, by decide⟩⟩
  let p2 := p1.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.input ⟨1, by decide⟩ else Wire.input ⟨3, by decide⟩⟩
  let p3 := p2.gate ⟨FullOp.fn fun xs => xs 0 && xs 1,
    fun i => if _ : i.val = 0 then Wire.gate ⟨0, by decide⟩ else Wire.gate ⟨1, by decide⟩⟩
  ⟨p3, fun _ => Wire.gate ⟨2, by decide⟩⟩

/-- Four lines on `4` bits: `g₀ = x₀ ∨ x₂`, `g₁ = x₁ ∧ x₀`, `g₂ = g₁ ⊕ x₂`, `g₃ = g₀ ∧ g₂`. -/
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

/-- Four lines on `3` bits: `g₀ = x₂ ⊕ x₀`, `g₁ = x₂ ∧ g₀`, `g₂ = x₀ ∨ x₂`, `g₃ = g₂ ∨ g₁`. -/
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

/-! ### The checks -/

/-- `RefuterFits d ev C w` as a boolean. -/
def fitsB {n r : ℕ} {f : BooleanFunction n} (d : ℕ) (ev : FramedEvaluator n f r)
    (C : Circuit (fullSignature 2 Bool) n 1) (w : ℕ) : Bool :=
  decide (nameBound C + 2 ≤ w) && decide (7 ≤ w) && decide (d < w) &&
    decide (runEnd C + ev.space < 2 ^ w)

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

/-- Run `refuterCode d ev` on the input of `C` at width `w`: the width is admitted, the result
register holds the result word of `refuteSearch`, the count is within `refuterTime d ev C`, and
the input cells are intact. -/
def refCheck {n r : ℕ} {f : BooleanFunction n} (d : ℕ) (ev : FramedEvaluator n f r)
    (C : Circuit (fullSignature 2 Bool) n 1) (w fuel : ℕ) : Bool :=
  let x₀ : Data (48 + r) := .init (encode C)
  fitsB d ev C w &&
  match (refuterCode d ev).eval w fuel x₀ with
  | some (y, t) => y.regs (searchBank r SReg.result) == resultWord (refuteSearch C f d) &&
      decide (t ≤ refuterTime d ev C) &&
      (List.range (layout C).base).all (fun a => y.mem a == x₀.mem a)
  | none => false

/-- The result word of the run, and its instruction count. -/
def refRun {n r : ℕ} {f : BooleanFunction n} (d : ℕ) (ev : FramedEvaluator n f r)
    (C : Circuit (fullSignature 2 Bool) n 1) (w fuel : ℕ) : Option (ℕ × ℕ) :=
  ((refuterCode d ev).eval w fuel (.init (encode C) : Data (48 + r))).map fun yt =>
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

/-- `refCheck`, with the expected result word. -/
def refIs {n r : ℕ} {f : BooleanFunction n} (d : ℕ) (ev : FramedEvaluator n f r)
    (C : Circuit (fullSignature 2 Bool) n 1) (w fuel word : ℕ) : Bool :=
  refCheck d ev C w fuel && resultWord (refuteSearch C f d) == word

/-! ### The cases of the family -/

-- a parameter output (`1`), a constant output (`0`), the minimal gate (`4`), an auxiliary output
-- over no gates (`2`)
#guard [caseOf projCircuit, caseOf constCircuit, caseOf xor3Circuit, caseOf degCircuit,
  caseOf and1Circuit, caseOf and3Circuit, caseOf pairAndCircuit, caseOf swapCircuit,
  caseOf auxCircuit] == [1, 0, 1, 1, 4, 0, 0, 1, 2]

/-! ### Runs

The result word is `0` when the search finds no point and `2 * pointWord x + 1` otherwise. -/

-- no line (the circuit loop runs no iteration), a parameter output
#guard refIs 1 (constEvaluator 2 true) projCircuit 7 200 1
#guard refIs 2 (bitEvaluator 1) projCircuit 7 200 0
-- no input (the point loop runs no iteration), a constant output, `d = 0` and `d = 1`
#guard refIs 0 (constEvaluator 0 false) constCircuit 7 200 1
#guard refIs 1 (constEvaluator 0 false) constCircuit 7 200 1
-- one XOR line: a run of two steps, a pivot; the point word `3` for `x ↦ x 0` and `d ≥ 1`
#guard refIs 0 (bitEvaluator 2) xor3Circuit 7 200 0
#guard refIs 2 (bitEvaluator 2) xor3Circuit 7 200 7
#guard refIs 3 (constEvaluator 3 true) xor3Circuit 7 200 1
-- a degenerate line
#guard refIs 1 (constEvaluator 2 false) degCircuit 7 200 0
-- one AND line: the minimal gate
#guard refIs 1 (constEvaluator 3 true) and1Circuit 7 200 1
#guard refIs 2 (bitEvaluator 2) and1Circuit 7 200 0
-- runs with pair steps
#guard refIs 1 (constEvaluator 4 true) and3Circuit 9 200 1
#guard refIs 1 (bitEvaluator 3) pairAndCircuit 10 200 9
#guard refIs 0 (constEvaluator 3 false) swapCircuit 9 200 0
-- an auxiliary output over no gates: the affine representation is computed by
-- `findAffineRepCode`
#guard refIs 0 (constEvaluator 3 true) auxCircuit 8 200 1
#guard refIs 1 (bitEvaluator 2) auxCircuit 8 200 3

-- the instruction count of one run, and its bound
#guard (refRun 1 (constEvaluator 2 true) projCircuit 7 200).map (·.2) == some 832
#guard refuterTime 1 (constEvaluator 2 true) projCircuit == 233626

end CslibFrontierTests.Refuter4nRefuterCode
