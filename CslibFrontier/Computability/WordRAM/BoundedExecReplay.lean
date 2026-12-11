/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.BoundedExec

/-!
# Replaying bounded fragments alongside a call stack

A native fragment whose loads and stores stay below an address executes with the same result and
exact instruction count when its caller supplies arbitrary memory above that address. This lets
compiled procedures keep suspended frames above the memory their fragments access.

## Main results

* `ExecBoundedExact.replay` transfers a run to any memory that agrees below the bound. The
  replay has the same address bound, instruction count, final registers and low memory. Its
  high memory is preserved by `ExecBoundedExact.mem_eq_of_ge`.
-/

public section

namespace Cslib.WordRAM

variable {B : Basis} {r w L : ℕ}

private def withSuffix (L : ℕ) (mem : ℕ → ℕ) (x : Data r) : Data r :=
  ⟨x.regs, fun a => if a < L then x.mem a else mem a⟩

private theorem eval_withSuffix {o : Op B r} {x y : Data r} (hb : o.BoundedAccess L x)
    (ho : o.eval w x = some y) (m : ℕ → ℕ) :
    o.eval w (withSuffix L m x) = some (withSuffix L m y) := by
  cases o with
  | const =>
    obtain ⟨hfit, rfl⟩ := Data.put_eq_some.mp ho
    exact Data.put_of_fits hfit
  | alu =>
    obtain ⟨v, h, hfit, rfl⟩ := Op.eval_alu_eq_some.mp ho
    exact Op.eval_alu_eq_some.mpr ⟨v, h, hfit, rfl⟩
  | copy => cases ho; rfl
  | load d a =>
    change x.regs a < L at hb
    cases ho
    simp only [Op.eval_load, withSuffix, ite_eq_left hb]
    rfl
  | store a s =>
    change x.regs a < L at hb
    cases ho
    apply congrArg some
    refine Data.ext ?_ ?_
    · rfl
    funext i
    change Function.update (fun j : ℕ => if j < L then x.mem j else m j) (x.regs a) (x.regs s) i =
      if i < L then Function.update x.mem (x.regs a) (x.regs s) i else m i
    by_cases he : i = x.regs a
    · subst i
      simp [hb]
    · simp [Function.update_of_ne he]

/-- Replay any bounded execution in a register-identical state which agrees below its address
bound. The resulting registers and low memory agree, and the supplied high memory is preserved. -/
theorem ExecBoundedExact.replay {c : Code B r} {x y u : Data r} {n : ℕ}
    (h : ExecBoundedExact w L c x y n) (hr : u.regs = x.regs)
    (hm : ∀ a < L, u.mem a = x.mem a) :
    ∃ v, ExecBoundedExact w L c u v n ∧ v.regs = y.regs ∧ ∀ a < L, v.mem a = y.mem a := by
  have init : withSuffix L u.mem x = u := by
    refine Data.ext ?_ ?_
    · exact hr.symm
    funext a
    by_cases ha : a < L <;> simp [withSuffix, ha, hm]
  refine ⟨withSuffix L u.mem y, ?_, rfl, fun a ha => ite_eq_left ha⟩
  conv => enter [4]; rw [← init]
  rw [← Program.Code.map_id c]
  apply Program.Exec.map (I := boundedInstructionSet w L B r) (J := boundedInstructionSet w L B r)
    (state := withSuffix L u.mem) (op := id) (test := id) _ (fun t _ => by cases t <;> rfl) h
  rintro (o | draw) s t he
  · obtain ⟨hb, ho⟩ := boundedInstructionSet_eval_eq_some.mp he
    exact boundedInstructionSet_eval_eq_some.mpr ⟨by cases o <;> exact hb, eval_withSuffix hb ho _⟩
  · cases he

end Cslib.WordRAM
