/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Procedure.Syntax
public import CslibFrontier.Computability.WordRAM.BoundedExec

/-!
# Recursive Word-RAM execution

A procedure chooses the registers saved across its calls. The callee receives the prepared
registers and the current heap. Its caller resumes with the saved registers restored and the
callee's heap. Client loads and stores use addresses below the stack base. The two indices on
an evaluation bound source work and count the greatest number of simultaneously saved frames.

## Main definitions

* `restore` takes the selected registers from the caller and all other registers and memory
  from the callee.
* `Body.Eval` uses unit-cost control, and `Body.EvalNative` uses the compiler's control costs.
  They specialize the same evaluation rules and charge an embedded fragment by its own run time.

## Main results

* `restore_saved`, `restore_other` and `restore_mem` give the register and memory values
  available to a continuation.
-/

public section

namespace Cslib.WordRAM.Procedure

variable {k r : ℕ}

/-- Restore the caller's saved bank and keep the callee's other registers and memory. -/
noncomputable def restore (saved : Fin k ↪ Fin r) (parent child : Data r) : Data r where
  regs := Function.extend saved (parent.regs ∘ saved) child.regs
  mem := child.mem

@[simp] theorem restore_saved (saved : Fin k ↪ Fin r) (parent child : Data r) (i : Fin k) :
    (restore saved parent child).regs (saved i) = parent.regs (saved i) :=
  saved.injective.extend_apply _ _ _

@[simp] theorem restore_other (saved : Fin k ↪ Fin r) (parent child : Data r) {j : Fin r}
    (hj : ∀ i, saved i ≠ j) : (restore saved parent child).regs j = child.regs j :=
  Function.extend_apply' _ _ _ (by rintro ⟨i, hi⟩; exact hj i hi)

@[simp] theorem restore_mem (saved : Fin k ↪ Fin r) (parent child : Data r) :
    (restore saved parent child).mem = child.mem := by rfl

/-- Charges for the five source control operations. An embedded native fragment retains its own
bounded instruction count under either clock. -/
structure ControlCosts where
  /-- Returning from the current call. -/
  ret : ℕ
  /-- Re-entering the procedure in tail position. -/
  tail : ℕ
  /-- Taking the first branch. -/
  yes : ℕ
  /-- Taking the second branch. -/
  no : ℕ
  /-- Saving a frame and entering the child, excluding its argument code. -/
  call : ℕ

/-- In the source clock every control operation costs one. -/
@[expose] def ControlCosts.source : ControlCosts := ⟨1, 1, 1, 1, 1⟩

/-- Per-control-operation native bounds. The entry is first in the dispatch table, whereas a
return may scan all of it. Calls pay for saving locals and returns pay for restoring them. -/
@[expose] def Body.nativeCosts (k : ℕ) (root : Body r) : ControlCosts :=
  { ret := 2 * (k + 1) + 3 * root.blocks.length + 5, tail := 5, yes := 1, no := 2,
    call := 2 * (k + 1) + 8 }

/-- Evaluation of a procedure body. A tail call restarts the entry with the current registers.
An ordinary call saves the caller's registers *before* preparing the child's arguments. Work
adds across siblings, while the depth takes their maximum. Every ordinary RAM fragment is
charged by its frontier-bounded native execution. -/
inductive Body.EvalWith (cost : ControlCosts) (w base : ℕ) (saved : Fin k ↪ Fin r) (root : Body r) :
    Body r → Data r → Data r → ℕ → ℕ → Prop where
  | ret {x : Data r} : EvalWith cost w base saved root .ret x x cost.ret 0
  | tail {x y : Data r} {t h : ℕ} : EvalWith cost w base saved root root x y t h →
      EvalWith cost w base saved root .tail x y (t + cost.tail) h
  | exec {x y : Data r} {a : ℕ} {next : Body r} {z : Data r} {t h : ℕ}
      {code : Code .standard r} : ExecBounded w base code x y a →
      EvalWith cost w base saved root next y z t h →
      EvalWith cost w base saved root (.exec code next) x z (a + t) h
  | branch_pos {cond : Cond r} {x y : Data r} {yes no : Body r} {t h : ℕ} :
       cond.Holds x → EvalWith cost w base saved root yes x y t h →
      EvalWith cost w base saved root (.branch cond yes no) x y (t + cost.yes) h
  | branch_neg {cond : Cond r} {x y : Data r} {yes no : Body r} {t h : ℕ} :
       ¬cond.Holds x → EvalWith cost w base saved root no x y t h →
      EvalWith cost w base saved root (.branch cond yes no) x y (t + cost.no) h
  | call {prepare : Code .standard r} {x a : Data r} {p : ℕ} {b : Data r} {t₁ h₁ : ℕ}
      {resume : Body r} {z : Data r} {t₂ h₂ : ℕ} :
      ExecBounded w base prepare x a p → EvalWith cost w base saved root root a b t₁ h₁ →
      EvalWith cost w base saved root resume (restore saved x b) z t₂ h₂ →
      EvalWith cost w base saved root (.call prepare resume) x z
        (p + t₁ + t₂ + cost.call) (max (h₁ + 1) h₂)

/-- Source work, with unit-cost control operations and native fragment budgets. -/
abbrev Body.Eval (w base : ℕ) (saved : Fin k ↪ Fin r) (root : Body r) :=
  Body.EvalWith ControlCosts.source w base saved root

/-- Native instruction budget before the one-time setup and first dispatch. -/
abbrev Body.EvalNative (w base : ℕ) (saved : Fin k ↪ Fin r) (root : Body r) :=
  Body.EvalWith (root.nativeCosts k) w base saved root

end Cslib.WordRAM.Procedure
