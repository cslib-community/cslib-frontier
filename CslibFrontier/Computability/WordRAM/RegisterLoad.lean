/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Load a fixed register bank from a runtime word pointer

The bank shape is part of the program. Its input address is read from a
runtime cursor. The cursor advances by the bank length while preserving memory.

## Main definitions

* `Cslib.WordRAM.RegisterLoad.code`: the exact WordRAM register-bank loader.

## Main results

* `Cslib.WordRAM.RegisterLoad.exec`: execution loads the destination registers in order,
  advances the cursor, and preserves all other registers and memory.
-/

public section

namespace Cslib.WordRAM.RegisterLoad

/-- Load successive words into the listed registers and advance the cursor. -/
@[expose] def code {r : ℕ} (ptr one : Fin r) : {k : ℕ} → (Fin k → Fin r) → Code .exact r
  | 0, _ => .op (.copy ptr ptr)
  | _ + 1, dst =>
    .seq (.op (.load (dst 0) ptr))
      (.seq (.op (.exactBin .add ptr ptr one)) (code ptr one (fun i => dst i.succ)))

/-- The loader uses at most two instructions per word and one terminal copy.
Only the cursor and destination registers change. -/
theorem exec {r k w : ℕ} (ptr one : Fin r) (dst : Fin k → Fin r) (x : Data r)
    (hi : dst.Injective) (hPtr : ∀ i, dst i ≠ ptr) (hOne : ∀ i, dst i ≠ one)
    (hDistinct : ptr ≠ one) (hone : x.regs one = 1)
    (hRoom : Fits w (x.regs ptr + k)) :
    ∃ y, ExecWithin w (code ptr one dst) x y (2 * k + 1) ∧ y.mem = x.mem ∧
      y.regs ptr = x.regs ptr + k ∧
      (∀ i, y.regs (dst i) = x.mem (x.regs ptr + i.val)) ∧
      ∀ j, j ≠ ptr → (∀ i, dst i ≠ j) → y.regs j = x.regs j := by
  induction k generalizing x with
  | zero =>
    exact ⟨x, ExecWithin.copy_self, rfl, (Nat.add_zero _).symm, fun i => i.elim0,
      fun _ _ _ => rfl⟩
  | succ k ih =>
    let first := x.set (dst 0) (x.mem (x.regs ptr))
    let after := first.set ptr (x.regs ptr + 1)
    have eFirst : ExecWithin (B := .exact) w (.op (.load (dst 0) ptr)) x first 1 := ExecWithin.load
    have firstPtr : first.regs ptr = x.regs ptr := by
      simp only [first, Data.set_regs, Function.update_of_ne (hPtr 0).symm]
    have firstOne : first.regs one = 1 := by
      simp only [first, Data.set_regs, Function.update_of_ne (hOne 0).symm, hone]
    have eAfter : ExecWithin (B := .exact) w (.op (.exactBin .add ptr ptr one))
        first after 1 := by
      refine ExecWithin.op ?_
      rw [Op.eval_exactBin, firstPtr, firstOne]
      exact Data.put_of_fits (hRoom.of_le (by omega))
    have nextPtr : after.regs ptr = x.regs ptr + 1 := by
      simp only [after, Data.set_regs, Function.update_self]
    have nextOne : after.regs one = 1 := by
      simp only [after, Data.set_regs, Function.update_of_ne hDistinct.symm, firstOne]
    have fit : Fits w (after.regs ptr + k) := by
      rw [nextPtr]
      exact hRoom.of_le (by omega)
    obtain ⟨y, hy, hm, hp, hs, hf⟩ := ih (fun i => dst i.succ) after
      (hi.comp (Fin.succ_injective _)) (fun i => hPtr i.succ) (fun i => hOne i.succ)
      nextOne fit
    refine ⟨y, (eFirst.seq (eAfter.seq hy)).mono (by omega), hm, by omega, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hf (dst 0) (hPtr 0) fun j he => Fin.succ_ne_zero j (hi he)]
        simp only [after, first, Data.set_regs, Function.update_of_ne (hPtr 0),
          Function.update_self, Fin.val_zero, Nat.add_zero]
      · rw [hs j, nextPtr]
        change x.mem (x.regs ptr + 1 + j.val) = x.mem (x.regs ptr + j.succ.val)
        rw [Fin.val_succ, Nat.add_right_comm, Nat.add_assoc]
    · intro j hj hd
      rw [hf j hj fun i => hd i.succ]
      simp only [after, first, Data.set_regs, Function.update_of_ne hj,
        Function.update_of_ne (hd 0).symm]

end Cslib.WordRAM.RegisterLoad

end
