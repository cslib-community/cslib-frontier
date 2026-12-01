/-
Copyright (c) 2026 lean-trominoes contributors, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate (based on edemaine/lean-trominoes @6d5b36c1)

public import CslibFrontier.Computability.Program.Map
public import CslibFrontier.Computability.WordRAM.Defs
public import Mathlib.Logic.Function.Basic

/-!
# Structured word-RAM programs

A flat Word-RAM program is a list of instructions with numeric jump targets.
`Cslib.WordRAM.Code B r` specializes `Cslib.Program.Code` to Word-RAM operations and register
comparisons. The constructors and `ram[...]` notation can be used in the same program.
`Cslib.WordRAM.Exec` specializes the generic exact-cost execution relation. Induction on code
distinguishes data instructions from random draws. Only data instructions can execute under the
deterministic semantics.

The instruction counts are those of the emitted flat code. A conditional charges one branch on
the positive path and one additional jump on the negative path. A while loop charges two
instructions per test. An until loop charges two per continuing test and one for the exit.
The empty statement `skip` emits and executes zero instructions. For proofs about the static
instruction count, `simp only [Code.size, Cslib.Program.Code.size]` unfolds the Word-RAM
abbreviation and applies the generic constructor equations. A hypothesis about the size of an
abstract subprogram can be put in the same form with `simp only [Code.size] at h`.

Proofs about structured programs mostly need upper bounds on time rather than exact counts,
and `Cslib.WordRAM.ExecWithin` packages these. Its rules compose like Hoare logic, with time
bounds added along sequences:

* `Cslib.WordRAM.ExecWithin.const`, `….alu`, `….copy`, `….load`, `….store`: forward rules for
  the data instructions, with the resulting data in closed form, and `….bin`, `….width` for the
  operations of the standard basis; `….copy_self` (from `Cslib.WordRAM.Exec.copy_self` at the
  exact clock): a register copied into itself changes nothing;
* `Cslib.WordRAM.ExecWithin.seq`, `….branch_pos`, `….branch_neg`: sequencing and conditionals;
* `Cslib.WordRAM.ExecWithin.loop`: a loop through an explicit family of states, and
  `Cslib.WordRAM.ExecWithin.loop_invariant`: a loop with an invariant and a decreasing measure,
  whose iterations are counted by the measure.

Loop-free code can instead be executed symbolically: `Cslib.WordRAM.Code.eval` is a structurally
recursive interpreter, so `simp` and `decide` evaluate it, and `Cslib.WordRAM.Exec.of_eval` turns
its result into an execution.

In correctness proofs, execute the straight-line parts of a program with the tactic `wram_exec`
(`CslibFrontier/Computability/WordRAM/SymbolicExec.lean`) rather than stating each intermediate
state
and applying these rules by hand. It runs data instructions and conditionals on symbolic data, and
stops at loops and subprograms given by name, whose specifications continue the proof.

Subprograms are reused through `Cslib.WordRAM.Code.rename`, which runs a program on any
injectively chosen registers of a larger register file and leaves the others untouched
(`Cslib.WordRAM.Exec.rename`).

## Main definitions

* `Cslib.WordRAM.Code`, `Cslib.WordRAM.Code.size`, `Cslib.WordRAM.Code.ReadsWidth`,
  `Cslib.WordRAM.Code.IsRandFree`: structured programs over a basis, the length of the flat
  program they compile to, whether a program reads the word size, and whether it avoids
  `Code.rand`.
* `Cslib.WordRAM.Exec`, `Cslib.WordRAM.ExecWithin`: executions with an exact instruction count,
  and within a time bound.
* `Cslib.WordRAM.Code.evalLoop`, `Cslib.WordRAM.Code.eval`: an interpreter with a budget of loop
  iterations.
* `Cslib.WordRAM.Op.dest`, `Cslib.WordRAM.Code.Preserves`: written register of a data instruction
  and register preservation predicate.
* `Cslib.WordRAM.Data.comap`, `Cslib.WordRAM.Data.extend`, `Cslib.WordRAM.Op.rename`,
  `Cslib.WordRAM.Cond.rename`, `Cslib.WordRAM.Code.rename`: running a program on other registers.

## Main results

* `Cslib.WordRAM.Exec.unique`: executions are deterministic.
* `Cslib.WordRAM.Exec.of_eval`: the interpreter only finds executions.
* `Cslib.WordRAM.ExecWithin.loop_invariant`: the loop rule with an invariant and a measure.
* `Cslib.WordRAM.ExecWithin.loop_potential`: the loop rule with an invariant and a potential
  that pays for iterations of different times.
* `Cslib.WordRAM.Exec.regs_eq`: registers that a program never writes keep their contents.
* `Cslib.WordRAM.Exec.rename`: renamed programs run on the chosen registers.
* `Cslib.WordRAM.Exec.mono_width`, `Cslib.WordRAM.Exec.bounded`: a program that does not read the
  word size runs in the same way at every larger word size, and executions keep data word-sized.

## References

* [MIT–ULB CompGeom Group, *Undecidability of tiling with a tromino*][Tromino2025]; the
  structured programs, their cost-exact semantics, register preservation and register embedding
  are adapted from its accompanying Lean formalization.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {r r' : ℕ}

/-! ## Structured programs -/

/-- Primitive WordRAM instructions in the shared syntax, including random draws. -/
abbrev GenericOp (B : Basis) (r : ℕ) := Op B r ⊕ (Fin r × Fin r)

/-- The generic deterministic instruction set at a fixed word width. A random draw faults
in deterministic execution. -/
abbrev instructionSet (w : ℕ) (B : Basis) (r : ℕ) : Cslib.Program.InstructionSet where
  Data := Data r
  Op := GenericOp B r
  Test := Cond r
  eval
    | .inl op, x => op.eval w x
    | .inr _, _ => none
  Holds := Cond.Holds

/-- Shared structured programs using Word-RAM operations and register comparisons. -/
abbrev Code (B : Basis) (r : ℕ) := Cslib.Program.Code (GenericOp B r) (Cond r)

namespace Code

/-- Empty code costs no instructions. -/
@[match_pattern] abbrev skip : Code B r := Cslib.Program.Code.skip

/-- Run `c₁` followed by `c₂`. -/
@[match_pattern] abbrev seq (c₁ c₂ : Code B r) : Code B r := Cslib.Program.Code.seq c₁ c₂

/-- Run one of two branches according to `c`. -/
@[match_pattern] abbrev branch (c : Cond r) (pos neg : Code B r) : Code B r :=
  Cslib.Program.Code.branch c pos neg

/-- Run `body` while `c` holds. -/
@[match_pattern] abbrev loop (c : Cond r) (body : Code B r) : Code B r :=
  Cslib.Program.Code.loop c body

/-- Run `body` while `t` fails. -/
@[match_pattern] abbrev loopUntil (t : Cond r) (body : Code B r) : Code B r :=
  Cslib.Program.Code.loopUntil t body

/-- A deterministic data instruction. -/
@[match_pattern] abbrev op (o : Op B r) : Code B r := Cslib.Program.Code.op (.inl o)

/-- A random draw into `dst` bounded by `src`. -/
@[match_pattern] abbrev rand (dst src : Fin r) : Code B r := Cslib.Program.Code.op (.inr (dst, src))

/-- Induction on shared syntax with separate cases for ordinary operations and random draws. -/
@[elab_as_elim, induction_eliminator] def induct {motive : Code B r → Sort*}
    (skip : motive .skip)
    (op : ∀ o, motive (.op o))
    (rand : ∀ d s, motive (.rand d s))
    (seq : ∀ a b, motive a → motive b → motive (.seq a b))
    (branch : ∀ t a b, motive a → motive b → motive (.branch t a b))
    (loop : ∀ t a, motive a → motive (.loop t a))
    (loopUntil : ∀ t a, motive a → motive (.loopUntil t a)) (c : Code B r) : motive c :=
  let rec
    /-- Recurse over the program, dispatching each primitive to its Word-RAM operation case. -/
    go : (a : Code B r) → motive a
      | .skip => skip
      | .op o => op o
      | .rand d s => rand d s
      | .seq a b => seq a b (go a) (go b)
      | .branch t a b => branch t a b (go a) (go b)
      | .loop t a => loop t a (go a)
      | .loopUntil t a => loopUntil t a (go a)
  go c

/-- The length of the flat program produced by assembly. -/
abbrev size (c : Code B r) : ℕ := Cslib.Program.Code.size c

/-- A structured program reads the word size if one of its instructions does. -/
def ReadsWidth : Code B r → Prop
  | .skip => False
  | .op o => o.ReadsWidth
  | .seq c₁ c₂ => c₁.ReadsWidth ∨ c₂.ReadsWidth
  | .branch _ pos neg => pos.ReadsWidth ∨ neg.ReadsWidth
  | .loop _ body | .loopUntil _ body => body.ReadsWidth
  | .rand _ _ => False

/-- Decidability of whether a structured program reads the word size. -/
instance decidableReadsWidth : (c : Code B r) → Decidable c.ReadsWidth
  | .skip => isFalse id
  | .op o => inferInstanceAs (Decidable o.ReadsWidth)
  | .seq c₁ c₂ =>
    have := c₁.decidableReadsWidth
    have := c₂.decidableReadsWidth
    inferInstanceAs (Decidable (_ ∨ _))
  | .branch _ pos neg =>
    have := pos.decidableReadsWidth
    have := neg.decidableReadsWidth
    inferInstanceAs (Decidable (_ ∨ _))
  | .loop _ body | .loopUntil _ body => body.decidableReadsWidth
  | .rand _ _ => isFalse id

/-- A structured program is `rand`-free if it contains no `Code.rand` node. -/
def IsRandFree : Code B r → Prop
  | .skip => True
  | .op _ => True
  | .seq c₁ c₂ => c₁.IsRandFree ∧ c₂.IsRandFree
  | .branch _ pos neg => pos.IsRandFree ∧ neg.IsRandFree
  | .loop _ body | .loopUntil _ body => body.IsRandFree
  | .rand _ _ => False

/-- Decidability of whether a structured program is `rand`-free. -/
instance decidableIsRandFree : (c : Code B r) → Decidable c.IsRandFree
  | .skip => isTrue trivial
  | .op _ => isTrue trivial
  | .seq c₁ c₂ =>
    have := c₁.decidableIsRandFree
    have := c₂.decidableIsRandFree
    inferInstanceAs (Decidable (_ ∧ _))
  | .branch _ pos neg =>
    have := pos.decidableIsRandFree
    have := neg.decidableIsRandFree
    inferInstanceAs (Decidable (_ ∧ _))
  | .loop _ body | .loopUntil _ body => body.decidableIsRandFree
  | .rand _ _ => isFalse id

end Code

/-! ## Executions -/

/-- `Exec w c x y n`: at word size `w`, the structured program `c` leads from data `x` to data `y`
executing exactly `n` instructions of the flat program it compiles to. -/
abbrev Exec (w : ℕ) (c : Code B r) := Cslib.Program.Exec (instructionSet w B r) c

/-- A data instruction is one instruction. -/
theorem Exec.op {w : ℕ} {o : Op B r} {x y : Data r} :
    o.eval w x = some y → Exec w (.op o) x y 1 :=
  Cslib.Program.Exec.op (I := instructionSet w B r) (o := .inl o)

/-- Sequencing adds the instruction counts. -/
theorem Exec.seq {w : ℕ} {c₁ c₂ : Code B r} {x y z : Data r} {m n : ℕ} :
    Exec w c₁ x y m → Exec w c₂ y z n → Exec w (.seq c₁ c₂) x z (m + n) :=
  Cslib.Program.Exec.seq (I := instructionSet w B r)

/-- The first alternative of a conditional costs one branch instruction. -/
theorem Exec.branch_pos {w : ℕ} {c : Cond r} {pos neg : Code B r} {x y : Data r} {n : ℕ} :
    c.Holds x → Exec w pos x y n → Exec w (.branch c pos neg) x y (n + 1) :=
  Cslib.Program.Exec.branch_pos (I := instructionSet w B r)

/-- The second alternative of a conditional costs a branch and a jump. -/
theorem Exec.branch_neg {w : ℕ} {c : Cond r} {pos neg : Code B r} {x y : Data r} {n : ℕ} :
    ¬c.Holds x → Exec w neg x y n → Exec w (.branch c pos neg) x y (n + 2) :=
  Cslib.Program.Exec.branch_neg (I := instructionSet w B r)

/-- Leaving a loop costs a branch and a jump. -/
theorem Exec.loop_exit {w : ℕ} {c : Cond r} {body : Code B r} {x : Data r} :
    ¬c.Holds x → Exec w (.loop c body) x x 2 :=
  Cslib.Program.Exec.loop_exit (I := instructionSet w B r)

/-- An iteration of a loop costs its body, a branch and a jump back. -/
theorem Exec.loop_iter {w : ℕ} {c : Cond r} {body : Code B r} {x y z : Data r} {m n : ℕ} :
    c.Holds x → Exec w body x y m → Exec w (.loop c body) y z n →
    Exec w (.loop c body) x z (m + n + 2) :=
  Cslib.Program.Exec.loop_iter (I := instructionSet w B r)

/-- Induction on exact executions treats each successful deterministic primitive as a data
operation. A random draw faults in this semantics. -/
@[elab_as_elim, induction_eliminator] theorem Exec.induct {w : ℕ}
    {motive : ∀ {c : Code B r} {a b : Data r} {n}, Exec w c a b n → Prop}
    (skip : ∀ {x : Data r}, motive (Program.Exec.skip (I := instructionSet w B r) (x := x)))
    (op : ∀ {o : Op B r} {a b}, (h : o.eval w a = some b) → motive (Exec.op h))
    (seq : ∀ {c d : Code B r} {a b z n m} (h : Exec w c a b n) (k : Exec w d b z m),
      motive h → motive k → motive (Exec.seq h k))
    (branch_pos : ∀ {t : Cond r} {p q : Code B r} {a b n} (ht : t.Holds a) (h : Exec w p a b n),
      motive h → motive (Exec.branch_pos (neg := q) ht h))
    (branch_neg : ∀ {t : Cond r} {p q : Code B r} {a b n} (ht : ¬t.Holds a) (h : Exec w q a b n),
      motive h → motive (Exec.branch_neg (pos := p) ht h))
    (loop_exit : ∀ {t : Cond r} {c : Code B r} {a} (ht : ¬t.Holds a),
      motive (Exec.loop_exit (body := c) ht))
    (loop_iter : ∀ {t : Cond r} {c : Code B r} {a b z n m} (ht : t.Holds a)
      (h : Exec w c a b n) (k : Exec w (.loop t c) b z m),
      motive h → motive k → motive (Exec.loop_iter ht h k))
    (loopUntil_exit : ∀ {t : Cond r} {c : Code B r} {a} (ht : t.Holds a),
      motive (Program.Exec.loopUntil_exit (I := instructionSet w B r) (body := c) ht))
    (loopUntil_iter : ∀ {t : Cond r} {c : Code B r} {a b z n m} (ht : ¬t.Holds a)
      (h : Exec w c a b n) (k : Exec w (.loopUntil t c) b z m),
      motive h → motive k → motive (Program.Exec.loopUntil_iter (I := instructionSet w B r) ht h k))
    {c : Code B r} {a b : Data r} {n} (h : Exec w c a b n) : motive h := by
  refine Program.Exec.rec (I := instructionSet w B r) (motive := fun _ _ _ _ h => motive h)
    (@skip) ?_ (@seq) (@branch_pos) (@branch_neg) (@loop_exit) (@loop_iter)
    (@loopUntil_exit) (@loopUntil_iter) h
  intro o x y ho
  cases o with
  | inl o => exact op ho
  | inr _ => cases ho

/-- `ExecWithin w c x y T`: at word size `w`, the structured program `c` leads from data `x` to
data `y` within `T` instructions. -/
def ExecWithin (w : ℕ) (c : Code B r) (x y : Data r) (T : ℕ) : Prop :=
  ∃ n ≤ T, Exec w c x y n

namespace Exec

variable {w : ℕ} {c c₁ c₂ : Code B r} {x y y' z : Data r} {n n' : ℕ}

/-- Executions are deterministic. -/
theorem unique (h : Exec w c x y n) (h' : Exec w c x y' n') : y = y' ∧ n = n' :=
  Cslib.Program.Exec.unique h h'

/-- An exact execution of `n` instructions is also an execution within `n` instructions. -/
theorem within (h : Exec w c x y n) : ExecWithin w c x y n := ⟨n, le_rfl, h⟩

/-! ### Data instructions

Each data instruction leads to explicitly given data in one instruction. Only constants and
operations need the written number to fit a word. -/

section Ops

variable {d a s : Fin r}

/-- Setting register `d` to a fitting constant `v` takes one instruction. -/
theorem const {v : ℕ} (h : Fits w v) :
    Exec (B := B) w (.op (.const d v)) x (x.set d v) 1 :=
  .op (Data.put_of_fits h)

/-- An ALU operation whose result `v` fits in a word takes one instruction. -/
theorem alu {f : B.Op} {args : Fin (B.Arity f) → Fin r} {v : ℕ}
    (hf : B.interp w f (x.regs ∘ args) = some v) (h : Fits w v) :
    Exec w (.op (.alu f d args)) x (x.set d v) 1 :=
  .op (by rw [Op.eval_alu, hf]; exact Data.put_of_fits h)

/-- Copying register `s` into register `d` takes one instruction. -/
theorem copy : Exec (B := B) w (.op (.copy d s)) x (x.set d (x.regs s)) 1 := .op rfl

/-- Copying a register into itself takes one instruction and leaves the data unchanged. -/
theorem copy_self : Exec (B := B) w (.op (.copy d d)) x x 1 := by
  have h := copy (B := B) (w := w) (x := x) (d := d) (s := d)
  rwa [Data.set_eq_self] at h

/-- Loading the memory cell at register `a` into register `d` takes one instruction. -/
theorem load : Exec (B := B) w (.op (.load d a)) x (x.set d (x.mem (x.regs a))) 1 := .op rfl

/-- Storing register `s` into the memory cell at register `a` takes one instruction. -/
theorem store : Exec (B := B) w (.op (.store a s)) x (x.write (x.regs a) (x.regs s)) 1 :=
  .op rfl

end Ops

section Standard

variable {d i j : Fin r}

/-- A standard binary operation whose result fits in a word takes one instruction. -/
theorem bin {f : BinOp} (h : Fits w (f.eval (x.regs i) (x.regs j))) :
    Exec w (.op (.bin f d i j)) x (x.set d (f.eval (x.regs i) (x.regs j))) 1 :=
  .op (Data.put_of_fits h)

/-- Reading the word size `w` into register `d` takes one instruction. -/
theorem width : Exec w (.op (.width d)) x (x.set d w) 1 := .op (Op.eval_width w d x)

end Standard

/-- A loop whose condition holds initially and fails after one body execution runs in `m + 4`
instructions. -/
theorem loop_once {c : Cond r} {body : Code B r} {x y : Data r} {m : ℕ}
    (hc : c.Holds x) (h : Exec w body x y m) (hy : ¬c.Holds y) :
    Exec w (.loop c body) x y (m + 4) :=
  loop_iter hc h (loop_exit hy)

/-- A loop through the states `xs 0, …, xs k`: the condition holds at the first `k` of them and
fails at the last, and the body leads from each to the next in `T` instructions. -/
theorem loop {cond : Cond r} {body : Code B r} (xs : ℕ → Data r) (k T : ℕ)
    (hc : ∀ i < k, cond.Holds (xs i)) (hk : ¬cond.Holds (xs k))
    (hbody : ∀ i < k, Exec w body (xs i) (xs (i + 1)) T) :
    Exec w (.loop cond body) (xs 0) (xs k) (k * (T + 2) + 2) := by
  induction k generalizing xs with
  | zero => simpa using loop_exit hk
  | succ k ih =>
    have := loop_iter (hc 0 (by omega)) (hbody 0 (by omega))
      (ih (fun i => xs (i + 1)) (fun i hi => hc (i + 1) (by omega)) hk
        (fun i hi => hbody (i + 1) (by omega)))
    convert this using 1
    rw [Nat.succ_mul]
    omega

end Exec

/-! ## Time bounds -/

namespace ExecWithin

variable {w : ℕ} {c c₁ c₂ pos neg body : Code B r} {cond : Cond r} {x y z : Data r}
  {d i j a s : Fin r} {T T₁ T₂ : ℕ}

/-- Monotonicity of `ExecWithin` in the instruction budget. -/
theorem mono (h : ExecWithin w c x y T) (hT : T ≤ T₂) : ExecWithin w c x y T₂ :=
  Cslib.Program.ExecWithin.mono (I := instructionSet w B r) h hT

/-- A single data instruction executes within one instruction. -/
theorem op {o : Op B r} (h : o.eval w x = some y) : ExecWithin w (.op o) x y 1 := (Exec.op h).within

/-- Sequencing adds the instruction bounds of the two subprograms. -/
theorem seq (h₁ : ExecWithin w c₁ x y T₁) (h₂ : ExecWithin w c₂ y z T₂) :
    ExecWithin w (.seq c₁ c₂) x z (T₁ + T₂) :=
  Cslib.Program.ExecWithin.seq (I := instructionSet w B r) h₁ h₂

/-- Taking the positive branch of a conditional adds one instruction to the bound. -/
theorem branch_pos (hc : cond.Holds x) (h : ExecWithin w pos x y T) :
    ExecWithin w (.branch cond pos neg) x y (T + 1) :=
  Cslib.Program.ExecWithin.branch_pos (I := instructionSet w B r) hc h

/-- Taking the negative branch of a conditional adds two instructions to the bound. -/
theorem branch_neg (hc : ¬cond.Holds x) (h : ExecWithin w neg x y T) :
    ExecWithin w (.branch cond pos neg) x y (T + 2) :=
  Cslib.Program.ExecWithin.branch_neg (I := instructionSet w B r) hc h

/-- A conditional, with one time bound for both alternatives. -/
theorem branch (hpos : cond.Holds x → ExecWithin w pos x y T)
    (hneg : ¬cond.Holds x → ExecWithin w neg x y T) :
    ExecWithin w (.branch cond pos neg) x y (T + 2) :=
  Cslib.Program.ExecWithin.branch (I := instructionSet w B r) hpos hneg

/-- Exiting a loop when the condition fails takes at most two instructions. -/
theorem loop_exit (hc : ¬cond.Holds x) : ExecWithin w (.loop cond body) x x 2 :=
  Cslib.Program.ExecWithin.loop_exit (I := instructionSet w B r) hc

/-- One loop iteration followed by the rest of the loop adds `T₁ + 2` instructions to the bound. -/
theorem loop_iter (hc : cond.Holds x) (h₁ : ExecWithin w body x y T₁)
    (h₂ : ExecWithin w (.loop cond body) y z T₂) :
    ExecWithin w (.loop cond body) x z (T₁ + T₂ + 2) :=
  Cslib.Program.ExecWithin.loop_iter (I := instructionSet w B r) hc h₁ h₂

/-- A loop whose condition holds initially and fails after one body execution runs within `T + 4`
instructions. -/
theorem loop_once (hc : cond.Holds x) (h : ExecWithin w body x y T) (hy : ¬cond.Holds y) :
    ExecWithin w (.loop cond body) x y (T + 4) :=
  loop_iter hc h (loop_exit hy)

/-- **Loop rule, explicit states.** If the condition holds at `xs 0, …, xs (k - 1)` and fails at
`xs k`, and the body leads from each state to the next within `T` instructions, the loop leads
from `xs 0` to `xs k` within `k (T + 2) + 2` instructions. -/
theorem loop (xs : ℕ → Data r) (k T : ℕ) (hc : ∀ i < k, cond.Holds (xs i))
    (hk : ¬cond.Holds (xs k)) (hbody : ∀ i < k, ExecWithin w body (xs i) (xs (i + 1)) T) :
    ExecWithin w (.loop cond body) (xs 0) (xs k) (k * (T + 2) + 2) := by
  induction k generalizing xs with
  | zero => simpa using loop_exit hk
  | succ k ih =>
    have := loop_iter (hc 0 (by omega)) (hbody 0 (by omega))
      (ih (fun i => xs (i + 1)) (fun i hi => hc (i + 1) (by omega)) hk
        (fun i hi => hbody (i + 1) (by omega)))
    exact this.mono (by rw [Nat.succ_mul]; omega)

/-- **Loop rule, invariant and measure.** If every state satisfying the invariant `I` and the
condition is led by the body, within `T` instructions, to a state satisfying `I` with a smaller
measure `μ`, then from a state satisfying `I` the loop terminates within `μ x (T + 2) + 2`
instructions, in a state satisfying `I` where the condition fails. -/
theorem loop_invariant (I : Data r → Prop) (μ : Data r → ℕ) {T : ℕ}
    (hbody : ∀ x, I x → cond.Holds x → ∃ y, ExecWithin w body x y T ∧ I y ∧ μ y < μ x)
    (hx : I x) :
    ∃ y, ExecWithin w (.loop cond body) x y (μ x * (T + 2) + 2) ∧ I y ∧ ¬cond.Holds y :=
  Cslib.Program.ExecWithin.loop_invariant (I := instructionSet w B r) I μ hbody hx

/-- **Loop rule, invariant and potential.** If every state `x` satisfying the invariant `I` and
the condition is led by the body to a state `y` satisfying `I`, within a number `T` of instructions
with `T + 2 + Φ y ≤ Φ x`, then from a state satisfying `I` the loop terminates within `Φ x + 2`
instructions, in a state satisfying `I` where the condition fails. The two extra instructions of
each iteration are the condition test and the jump back; the time of the body may differ between
iterations, as long as the potential `Φ` pays for it. -/
theorem loop_potential (I : Data r → Prop) (Φ : Data r → ℕ)
    (hbody : ∀ x, I x → cond.Holds x →
      ∃ y T, ExecWithin w body x y T ∧ I y ∧ T + 2 + Φ y ≤ Φ x)
    (hx : I x) :
    ∃ y, ExecWithin w (.loop cond body) x y (Φ x + 2) ∧ I y ∧ ¬cond.Holds y :=
  Cslib.Program.ExecWithin.loop_potential (I := instructionSet w B r) I Φ hbody hx

/-! ### Data instructions -/

/-- Setting register `d` to a fitting constant `v` executes within one instruction. -/
theorem const {v : ℕ} (h : Fits w v) :
    ExecWithin (B := B) w (.op (.const d v)) x (x.set d v) 1 :=
  (Exec.const h).within

/-- An ALU operation whose result `v` fits in a word executes within one instruction. -/
theorem alu {f : B.Op} {args : Fin (B.Arity f) → Fin r} {v : ℕ}
    (hf : B.interp w f (x.regs ∘ args) = some v) (h : Fits w v) :
    ExecWithin w (.op (.alu f d args)) x (x.set d v) 1 :=
  (Exec.alu hf h).within

/-- Copying register `s` into register `d` executes within one instruction. -/
theorem copy : ExecWithin (B := B) w (.op (.copy d s)) x (x.set d (x.regs s)) 1 :=
  Exec.copy.within

/-- Copying a register into itself executes within one instruction and leaves the data
unchanged. -/
theorem copy_self {d : Fin r} : ExecWithin (B := B) w (.op (.copy d d)) x x 1 :=
  Exec.copy_self.within

/-- Loading the memory cell at register `a` into register `d` executes within one instruction. -/
theorem load : ExecWithin (B := B) w (.op (.load d a)) x (x.set d (x.mem (x.regs a))) 1 :=
  Exec.load.within

/-- Storing register `s` into the memory cell at register `a` executes within one instruction. -/
theorem store :
    ExecWithin (B := B) w (.op (.store a s)) x (x.write (x.regs a) (x.regs s)) 1 :=
  Exec.store.within

/-- A standard binary operation whose result fits in a word executes within one instruction. -/
theorem bin {f : BinOp} (h : Fits w (f.eval (x.regs i) (x.regs j))) :
    ExecWithin w (.op (.bin f d i j)) x (x.set d (f.eval (x.regs i) (x.regs j))) 1 :=
  (Exec.bin h).within

/-- Reading the word size `w` into register `d` executes within one instruction. -/
theorem width : ExecWithin w (.op (.width d)) x (x.set d w) 1 :=
  Exec.width.within

end ExecWithin

/-! ## Symbolic execution -/

/-- Run a loop with condition `c` and body semantics `body`, for at most `fuel` iterations. -/
abbrev Code.evalLoop (c : Cond r) (body : Data r → Option (Data r × ℕ)) :=
  Cslib.Program.Code.evalLoop (instructionSet 0 .standard r) (fun x => decide (c.Holds x)) 2 body

/-- Run `c` at word size `w`, allowing each loop at most `fuel` iterations per entry.
A result `some (y, n)` gives the final data and the exact number of instructions executed by `c`.
A result `none` indicates a fault or exhausted loop fuel. -/
abbrev Code.eval (w fuel : ℕ) (c : Code B r) : Data r → Option (Data r × ℕ) :=
  Cslib.Program.Code.eval (instructionSet w B r) fuel c

/-- The interpreter only finds executions. -/
theorem Exec.of_eval {w fuel : ℕ} {c : Code B r} {x y : Data r} {n : ℕ}
    (h : c.eval w fuel x = some (y, n)) : Exec w c x y n := Cslib.Program.Exec.of_eval h

/-- If the bounded-fuel interpreter returns `(y, n)` with `n ≤ T`, then `c` executes within `T`
instructions. -/
theorem ExecWithin.of_eval {w fuel : ℕ} {c : Code B r} {x y : Data r} {n T : ℕ}
    (h : c.eval w fuel x = some (y, n)) (hn : n ≤ T) : ExecWithin w c x y T :=
  ⟨n, hn, .of_eval h⟩

/-! ## Registers a program does not write -/

/-- The register a data instruction writes, if any. -/
def Op.dest : Op B r → Option (Fin r)
  | .const d _ | .copy d _ | .alu _ d _ | .load d _ => some d
  | .store _ _ => none

/-- A binary operation writes its destination register `d`. -/
@[simp]
theorem Op.dest_bin (f : BinOp) (d i j : Fin r) : (Op.bin f d i j).dest = some d := rfl

/-- The word-size instruction writes its destination register `d`. -/
@[simp]
theorem Op.dest_width (d : Fin r) : (Op.width d).dest = some d := rfl

/-- No instruction of the program writes register `i`. -/
def Code.Preserves (i : Fin r) : Code B r → Prop
  | .skip => True
  | .op o => o.dest ≠ some i
  | .seq c₁ c₂ => c₁.Preserves i ∧ c₂.Preserves i
  | .branch _ pos neg => pos.Preserves i ∧ neg.Preserves i
  | .loop _ body | .loopUntil _ body => body.Preserves i
  | .rand dst _ => dst ≠ i

/-- Decidability of whether a structured program preserves register `i`. -/
instance Code.decidablePreserves (i : Fin r) : (c : Code B r) → Decidable (c.Preserves i)
  | .skip => isTrue trivial
  | .op o => inferInstanceAs (Decidable (o.dest ≠ some i))
  | .seq c₁ c₂ =>
    have := c₁.decidablePreserves i
    have := c₂.decidablePreserves i
    inferInstanceAs (Decidable (_ ∧ _))
  | .branch _ pos neg =>
    have := pos.decidablePreserves i
    have := neg.decidablePreserves i
    inferInstanceAs (Decidable (_ ∧ _))
  | .loop _ body | .loopUntil _ body => body.decidablePreserves i
  | .rand dst _ => inferInstanceAs (Decidable (dst ≠ i))

private theorem Op.regs_eq {w : ℕ} {o : Op B r} {x y : Data r} {i : Fin r} (hi : o.dest ≠ some i)
    (h : o.eval w x = some y) : y.regs i = x.regs i := by
  have hne {d : Fin r} (hd : o.dest = some d) : i ≠ d := fun hid => hi (hid ▸ hd)
  cases o with
  | const d =>
    obtain ⟨-, rfl⟩ := Data.put_eq_some.1 h
    simp [Function.update_of_ne (hne rfl)]
  | alu _ d =>
    obtain ⟨_, -, -, rfl⟩ := Op.eval_alu_eq_some.1 h
    simp [Function.update_of_ne (hne rfl)]
  | copy d | load d => cases h; simp [Function.update_of_ne (hne rfl)]
  | store => cases h; rfl

/-- **Register preservation.** A register that no instruction of a program writes keeps its
contents. -/
theorem Exec.regs_eq {w : ℕ} {c : Code B r} {x y : Data r} {n : ℕ} {i : Fin r}
    (h : Exec w c x y n) (hi : c.Preserves i) : y.regs i = x.regs i := by
  induction h with
  | op ho => exact Op.regs_eq hi ho
  | seq _ _ ih₁ ih₂ => exact (ih₂ hi.2).trans (ih₁ hi.1)
  | branch_pos _ _ ih => exact ih hi.1
  | branch_neg _ _ ih => exact ih hi.2
  | skip | loop_exit | loopUntil_exit => rfl
  | loop_iter _ _ _ ihb ihl | loopUntil_iter _ _ _ ihb ihl => exact (ihl hi).trans (ihb hi)

/-- Any register preserved by `c` retains its value across a bounded execution. -/
theorem ExecWithin.regs_eq {w T : ℕ} {c : Code B r} {x y : Data r} {i : Fin r}
    (h : ExecWithin w c x y T) (hi : c.Preserves i) : y.regs i = x.regs i :=
  let ⟨_, _, he⟩ := h
  he.regs_eq hi

/-! ## Running a program on other registers

A program over `r` registers runs on `r'` registers through an injective choice
`f : Fin r → Fin r'`: register `i` of the program is register `f i` of the larger file. The other
registers keep their contents, so a caller can keep its own state across the call. -/

/-- The data seen through the registers chosen by `f`. -/
def Data.comap (f : Fin r → Fin r') (x : Data r') : Data r := ⟨x.regs ∘ f, x.mem⟩

/-- Data `y` written back to the registers chosen by `f`, the other registers taken from `x`. -/
noncomputable def Data.extend (f : Fin r → Fin r') (y : Data r) (x : Data r') : Data r' :=
  ⟨Function.extend f y.regs x.regs, y.mem⟩

/-- Run the data instruction on the registers chosen by `f`. -/
def Op.rename (f : Fin r → Fin r') : Op B r → Op B r'
  | .const d v => .const (f d) v
  | .copy d s => .copy (f d) (f s)
  | .alu g d args => .alu g (f d) (f ∘ args)
  | .load d a => .load (f d) (f a)
  | .store a s => .store (f a) (f s)

/-- Renaming a binary operation renames its destination and operand registers. -/
@[simp]
theorem Op.rename_bin (f : Fin r → Fin r') (g : BinOp) (d i j : Fin r) :
    (Op.bin g d i j).rename f = Op.bin g (f d) (f i) (f j) := by
  simp only [Op.bin, Op.rename]
  congr 1 with k : 1
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Renaming the word-size instruction renames its destination register. -/
@[simp]
theorem Op.rename_width (f : Fin r → Fin r') (d : Fin r) :
    (Op.width d).rename f = Op.width (f d) := by
  simp only [Op.width, Op.rename]
  congr 1 with k : 1
  exact k.elim0

/-- Test the condition on the registers chosen by `f`. -/
def Cond.rename (f : Fin r → Fin r') : Cond r → Cond r'
  | .eq i j => .eq (f i) (f j)
  | .lt i j => .lt (f i) (f j)

/-- Rename ordinary registers and both operands of random draws in shared syntax. -/
def GenericOp.rename (f : Fin r → Fin r') : GenericOp B r → GenericOp B r' :=
  Sum.map (Op.rename f) (Prod.map f f)

/-- Run the structured program on the registers chosen by `f`. -/
def Code.rename (f : Fin r → Fin r') (c : Code B r) : Code B r' :=
  c.map (GenericOp.rename f) (Cond.rename f)

/-- Register renaming preserves the compiled program size. -/
@[simp]
theorem Code.size_rename (f : Fin r → Fin r') (c : Code B r) : (c.rename f).size = c.size := by
  exact Cslib.Program.Code.size_map _ _ _

section Rename

variable {f : Fin r → Fin r'}

/-- Reading register `i` of `x.comap f` reads register `f i` of `x`. -/
@[simp]
theorem Data.comap_regs (x : Data r') (i : Fin r) : (x.comap f).regs i = x.regs (f i) := rfl

/-- `Data.comap` leaves memory unchanged. -/
@[simp]
theorem Data.comap_mem (x : Data r') : (x.comap f).mem = x.mem := rfl

theorem Data.comap_extend (hf : f.Injective) (y : Data r) (x : Data r') :
    (y.extend f x).comap f = y := by
  ext i
  · exact hf.extend_apply _ _ i
  · rfl

theorem Data.extend_extend (hf : f.Injective) (y z : Data r) (x : Data r') :
    z.extend f (y.extend f x) = z.extend f x := by
  ext j
  · simp only [Data.extend]
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      simp [hf.extend_apply]
    · simp [Function.extend_apply' _ _ _ hj]
  · rfl

/-- Writing a register view back into its source data changes nothing. -/
theorem Data.extend_comap (hf : f.Injective) (x : Data r') :
    (x.comap f).extend f x = x := by
  ext j
  · change Function.extend f (x.regs ∘ f) x.regs j = x.regs j
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i, rfl⟩ := hj
      exact hf.extend_apply _ _ i
    · exact Function.extend_apply' _ _ _ hj
  · rfl

/-- Extending after a register write agrees with writing the renamed register afterwards. -/
theorem Data.extend_set (hf : f.Injective) (y : Data r) (x : Data r') (i : Fin r) (v : ℕ) :
    (y.set i v).extend f x = (y.extend f x).set (f i) v :=
  Data.ext (hf.extend_update _ _ _ _) rfl

private theorem Data.extend_write (y : Data r) (x : Data r') (a v : ℕ) :
    (y.write a v).extend f x = (y.extend f x).write a v := rfl

/-- A renamed condition holds on `x` if and only if the original condition holds on `x.comap f`. -/
theorem Cond.holds_rename (c : Cond r) (x : Data r') : (c.rename f).Holds x ↔ c.Holds (x.comap f) :=
  by cases c <;> rfl

/-- Evaluating a renamed instruction along an injective register map `f` commutes with `comap` and
`extend`. -/
theorem Op.eval_rename (hf : f.Injective) (o : Op B r) (w : ℕ) (x : Data r') :
    (o.rename f).eval w x = ((o.eval w (x.comap f)).map fun y => y.extend f x) := by
  have hput {d : Fin r} {v : ℕ} :
      x.put w (f d) v = ((x.comap f).put w d v).map fun y => y.extend f x := by
    unfold Data.put
    split <;> simp [Data.extend_set hf, Data.extend_comap hf]
  cases o with
  | const => exact hput
  | alu g d args =>
    change (B.interp w g ((x.comap f).regs ∘ args)).bind (x.put w (f d)) =
      ((B.interp w g ((x.comap f).regs ∘ args)).bind ((x.comap f).put w d)).map _
    cases B.interp w g ((x.comap f).regs ∘ args) with
    | none => rfl
    | some v => exact hput
  | copy | load =>
    simp [Op.rename, Op.eval, Data.extend_set hf, Data.extend_comap hf]
  | store a s =>
    simp [Op.rename, Op.eval, Data.extend_write, Data.extend_comap hf]

/-- **Renaming.** A program run on the registers chosen by an injective `f` does what it does on
its own registers, with the same instruction count, and leaves the other registers unchanged. -/
theorem Exec.rename (hf : f.Injective) {w : ℕ} {c : Code B r} {x : Data r'} {y : Data r} {n : ℕ}
    (h : Exec w c (x.comap f) y n) : Exec w (c.rename f) x (y.extend f x) n := by
  have ops (o : GenericOp B r) (a b : Data r) (he : (instructionSet w B r).eval o a = some b) :
      (instructionSet w B r').eval (GenericOp.rename f o) (a.extend f x) =
        some (b.extend f x) := by
    cases o with
    | inr => cases he
    | inl o =>
      change o.eval w a = some b at he
      change (o.rename f).eval w (a.extend f x) = _
      rw [Op.eval_rename hf, Data.comap_extend hf, he]
      simp [Data.extend_extend hf]
  have tests (t : Cond r) (a : Data r) : (t.rename f).Holds (a.extend f x) ↔ t.Holds a := by
    rw [Cond.holds_rename, Data.comap_extend hf]
  simpa only [Code.rename, Data.extend_comap hf] using Cslib.Program.Exec.map
    (J := instructionSet w B r') (state := fun a : Data r => a.extend f x) ops tests h

/-- Bounded-time execution of a program renamed along an injective register map `f`. -/
theorem ExecWithin.rename (hf : f.Injective) {w T : ℕ} {c : Code B r} {x : Data r'} {y : Data r}
    (h : ExecWithin w c (x.comap f) y T) : ExecWithin w (c.rename f) x (y.extend f x) T :=
  let ⟨n, hn, he⟩ := h
  ⟨n, hn, he.rename hf⟩

end Rename

/-! ## Word sizes and word bounds -/

/-- **Word-size monotonicity.** A program that does not read the word size runs in the same way
at every larger word size. -/
theorem Exec.mono_width {w w' : ℕ} {c : Code B r} {x y : Data r} {n : ℕ} (hc : ¬c.ReadsWidth)
    (h : Exec w c x y n) (hw : w ≤ w') : Exec w' c x y n := by
  induction h with
  | skip => exact .skip
  | op ho => exact Exec.op (Op.eval_mono_width hc ho hw)
  | seq _ _ ih₁ ih₂ => exact .seq (ih₁ fun h => hc (.inl h)) (ih₂ fun h => hc (.inr h))
  | branch_pos hp _ ih => exact .branch_pos hp (ih fun h => hc (.inl h))
  | branch_neg hn _ ih => exact .branch_neg hn (ih fun h => hc (.inr h))
  | loop_exit hn => exact .loop_exit hn
  | loop_iter hp _ _ ihb ihl => exact .loop_iter hp (ihb hc) (ihl hc)
  | loopUntil_exit hp => exact .loopUntil_exit hp
  | loopUntil_iter hn _ _ ihb ihl => exact .loopUntil_iter hn (ihb hc) (ihl hc)

/-- A program that does not read the word size executes within the same bound at any larger word
size. -/
theorem ExecWithin.mono_width {w w' T : ℕ} {c : Code B r} {x y : Data r} (hc : ¬c.ReadsWidth)
    (h : ExecWithin w c x y T) (hw : w ≤ w') : ExecWithin w' c x y T :=
  let ⟨n, hn, he⟩ := h
  ⟨n, hn, he.mono_width hc hw⟩

/-- Executions keep data word-sized. -/
theorem Exec.bounded {w : ℕ} {c : Code B r} {x y : Data r} {n : ℕ} (h : Exec w c x y n)
    (hx : x.Bounded w) : y.Bounded w := by
  apply Cslib.Program.Exec.invariant (fun a : Data r => a.Bounded w) _ h hx
  intro o a b ho ha
  cases o with
  | inl o => exact ha.op ho
  | inr _ => cases ho

/-- Bounded-time executions preserve word-sized data. -/
theorem ExecWithin.bounded {w T : ℕ} {c : Code B r} {x y : Data r} (h : ExecWithin w c x y T)
    (hx : x.Bounded w) : y.Bounded w :=
  let ⟨_, _, he⟩ := h
  he.bounded hx

end Cslib.WordRAM

end
