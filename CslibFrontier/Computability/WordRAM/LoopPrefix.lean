/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Returning to the head of a running Word-RAM loop

A recursive controller can finish one child and resume its parent while the loop guard is still
true. A prefix records the actual iterations through the child's return. Each iteration charges
the guard and back-jump as well as its body. The next prefix starts at the same loop head.

## Main definitions

* `Cslib.WordRAM.LoopPrefix` records zero or more active iterations within an instruction budget.

## Main results

* `Cslib.WordRAM.LoopPrefix.trans` composes prefixes, adding their budgets.
* `Cslib.WordRAM.LoopPrefix.finish` charges the final guard and yields an ordinary execution.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r w : ℕ} {cond : Cond r} {body : Code B r}
  {x y z : Data r} {A N T : ℕ}

/-- Execute active iterations from one visit to the loop head to another within the given
budget. The exit test is charged by the caller that finishes the loop. -/
inductive LoopPrefix (w : ℕ) (cond : Cond r) (body : Code B r) : Data r → Data r → ℕ → Prop where
  /-- No instructions are needed to remain at the head. -/
  | refl (x : Data r) {T : ℕ} : LoopPrefix w cond body x x T
  /-- Execute a guarded body and continue from the loop head. -/
  | cons {x y z : Data r} {a b t : ℕ} : cond.Holds x → ExecWithin w body x y a →
      LoopPrefix w cond body y z b → a + 2 + b ≤ t → LoopPrefix w cond body x z t

/-- A larger budget covers the same iterations. -/
theorem LoopPrefix.mono (h : LoopPrefix w cond body x y A) (hle : A ≤ T) :
    LoopPrefix w cond body x y T := by
  cases h with
  | refl => exact .refl _
  | cons hc he rest pay => exact .cons hc he rest (pay.trans hle)

/-- A single active iteration costs its body plus the two loop instructions. -/
theorem LoopPrefix.single (hc : cond.Holds x) (he : ExecWithin w body x y A) :
    LoopPrefix w cond body x y (A + 2) :=
  .cons hc he (.refl (T := 0) _) (by lia)

/-- Concatenate two actual execution prefixes at their common loop head. -/
theorem LoopPrefix.trans (h : LoopPrefix w cond body x y A) (next : LoopPrefix w cond body y z N) :
    LoopPrefix w cond body x z (A + N) := by
  induction h with
  | refl => exact next.mono (by lia)
  | cons hc he _ pay ih => exact .cons hc he (ih next) (by lia)

/-- Resume a terminating execution from the state reached by a prefix. -/
theorem LoopPrefix.thenExec (h : LoopPrefix w cond body x y A)
    (rest : ExecWithin w (.loop cond body) y z N) : ExecWithin w (.loop cond body) x z (A + N) := by
  induction h with
  | refl => exact rest.mono (by lia)
  | cons hc he _ pay ih => exact (ExecWithin.loop_iter hc he (ih rest)).mono (by lia)

/-- Finish a prefix at a failing guard and pay the two exit instructions. -/
theorem LoopPrefix.finish (h : LoopPrefix w cond body x y A) (hc : ¬cond.Holds y) :
    ExecWithin w (.loop cond body) x y (A + 2) :=
  h.thenExec (ExecWithin.loop_exit hc)

end Cslib.WordRAM
