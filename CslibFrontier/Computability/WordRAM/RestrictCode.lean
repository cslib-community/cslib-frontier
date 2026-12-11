/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.MapOp

/-!
# Restrict a structured program to a sub-basis

A structured program can be moved to a sub-basis that contains every primitive operation it uses.
This lets a simulator implement just the allowed operations. Restriction preserves the endpoints
and exact costs of deterministic executions.

* `Cslib.WordRAM.Code.UsesOnly` checks the operation symbols in a program.
* `Cslib.WordRAM.Code.restrict` constructs the program over the sub-basis.
* `Cslib.WordRAM.Code.mapOp_restrict` recovers the original program under inclusion.
* `Cslib.WordRAM.Exec.restrict_iff` and `Cslib.WordRAM.ExecWithin.restrict` transport executions.
-/

namespace Cslib.WordRAM

variable {B : Basis} {r : ℕ}

public section

/-- Every basis operation appearing in the program satisfies `P`, in either branch of a
conditional and in every loop body. -/
@[expose] def Code.UsesOnly (P : B.Op → Prop) (c : Code B r) : Prop :=
  ∀ o ∈ c.ops, match o with
    | .inl (.alu f _ _) => P f
    | _ => True

/-- For a decidable operation predicate, basis membership is a decidable check on the code. -/
instance Code.decidableUsesOnly {P : B.Op → Prop} [DecidablePred P] (c : Code B r) :
    Decidable (c.UsesOnly P) := by
  unfold Code.UsesOnly
  refine @List.decidableBAll _ _ ?_ _
  intro o
  cases o with
  | inr => exact isTrue trivial
  | inl o =>
    cases o with
    | alu f _ _ => exact inferInstanceAs (Decidable (P f))
    | _ => exact isTrue trivial

private def restrictOp {P : B.Op → Prop} (o : Op B r) (h : (Code.op o).UsesOnly P) :
    Op (B.restrict P) r :=
  match o with
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu ⟨f, h (.inl (.alu f d args)) (List.mem_singleton.2 rfl)⟩ d args
  | .load d a => .load d a
  | .store a s => .store a s

private theorem mapOp_restrictOp {P : B.Op → Prop} (o : Op B r)
    (h : (Code.op o).UsesOnly P) : (restrictOp o h).mapOp (B.restrictHom P) = o := by
  cases o <;> rfl

/-- Restrict the primitive operation symbols while retaining the control flow and registers. -/
def Code.restrict {P : B.Op → Prop} : (c : Code B r) → c.UsesOnly P → Code (B.restrict P) r
  | .skip, _ => .skip
  | .op o, h => .op (restrictOp o h)
  | .rand dst src, _ => .rand dst src
  | .seq a b, h =>
    .seq (a.restrict fun o ho => h o (List.mem_append.2 (.inl ho)))
      (b.restrict fun o ho => h o (List.mem_append.2 (.inr ho)))
  | .branch t a b, h =>
    .branch t (a.restrict fun o ho => h o (List.mem_append.2 (.inl ho)))
      (b.restrict fun o ho => h o (List.mem_append.2 (.inr ho)))
  | .loop t body, h => .loop t (body.restrict h)
  | .loopUntil t body, h => .loopUntil t (body.restrict h)

/-- Including the restricted code into the original basis recovers the original program. -/
theorem Code.mapOp_restrict {P : B.Op → Prop} (c : Code B r) (h : c.UsesOnly P) :
    (c.restrict h).mapOp (B.restrictHom P) = c := by
  induction c using Code.induct with
  | skip | rand _ _ => rfl
  | op o => exact congrArg Code.op (mapOp_restrictOp o _)
  | seq _ _ ih₁ ih₂ => exact congrArg₂ Code.seq (ih₁ _) (ih₂ _)
  | branch t _ _ ih₁ ih₂ => exact congrArg₂ (Code.branch t) (ih₁ _) (ih₂ _)
  | loop t _ ih => exact congrArg (Code.loop t) (ih _)
  | loopUntil t _ ih => exact congrArg (Code.loopUntil t) (ih _)

private theorem Exec.restrictToBasis {P : B.Op → Prop} {w n : ℕ} {c : Code B r} {x y : Data r}
    (h : Exec w c x y n) : ∀ allowed : c.UsesOnly P, Exec w (c.restrict allowed) x y n := by
  induction h using Exec.induct with
  | skip => exact fun _ => .skip
  | op eval =>
    intro allowed
    apply Exec.op
    rw [← Op.eval_mapOp (B.restrictHom P), mapOp_restrictOp]
    exact eval
  | seq _ _ ih₁ ih₂ => exact fun _ => .seq (ih₁ _) (ih₂ _)
  | branch_pos ht _ ih => exact fun _ => .branch_pos ht (ih _)
  | branch_neg ht _ ih => exact fun _ => .branch_neg ht (ih _)
  | loop_exit ht => exact fun _ => .loop_exit ht
  | loop_iter ht _ _ ih_body ih_loop => exact fun _ => .loop_iter ht (ih_body _) (ih_loop _)
  | loopUntil_exit ht => exact fun _ => .loopUntil_exit ht
  | loopUntil_iter ht _ _ ih_body ih_loop =>
    exact fun _ => .loopUntil_iter ht (ih_body _) (ih_loop _)

/-- A deterministic execution over the sub-basis has the same states and exact instruction
count as its execution over the original basis. -/
theorem Exec.restrict_iff {P : B.Op → Prop} {w n : ℕ} {c : Code B r} {x y : Data r}
    (allowed : c.UsesOnly P) : Exec w (c.restrict allowed) x y n ↔ Exec w c x y n := by
  refine ⟨fun h => ?_, fun h => h.restrictToBasis allowed⟩
  simpa only [Code.mapOp_restrict] using h.mapOp (B.restrictHom P)

/-- A deterministic execution remains within the same bound over the restricted basis. -/
theorem ExecWithin.restrict {P : B.Op → Prop} {w T : ℕ} {c : Code B r} {x y : Data r}
    (h : ExecWithin w c x y T) (allowed : c.UsesOnly P) :
    ExecWithin w (c.restrict allowed) x y T := by
  obtain ⟨n, hn, he⟩ := h
  exact ⟨n, hn, (Exec.restrict_iff allowed).2 he⟩

end

end Cslib.WordRAM
