/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpressionBank
import CslibFrontier.Computability.WordRAM.LayoutExpressionPhase
import CslibFrontier.Computability.WordRAM.LayoutColumns

/-!
# Write one public row and advance the compact state

## Main results

* `Bank.write_and_advance` compiles the row and the next state from the same inputs.
  The next state survives in the low registers, ready for another call.

The destination may itself be a computed expression. The program uses
the original inputs even if the next state overwrites every input register.
-/

public section

namespace Cslib.WordRAM.LayoutExpression

/-- A fixed program writes exactly one row and advances the input bank.
Only the low registers are initialized by the caller. -/
theorem Bank.write_and_advance {α : Type*} {n r : ℕ} {env next : α → Fin n → ℕ}
    {row : α → Fin r → ℕ} {dst : α → ℕ}
    (values : Bank env row) (address : Scalar env dst) (advance : Bank env next) :
    ∃ (extra ticks : ℕ) (p : Code .exact (n + extra)),
      ∀ a (x : Data (n + extra)) w, (∀ i, x.regs (i.castAdd extra) = env a i) →
        (∀ i, Fits w (env a i)) → (∀ i, Fits w (next a i)) → (∀ i, Fits w (row a i)) →
        Fits w (dst a + r) → Fits w 1 →
        ∃ y, ExecWithin w p x y ticks ∧
          y.mem = ScratchInput.installPrefix x.mem ((List.ofFn (row a)).getD · 0) (dst a) r ∧
          ∀ i, y.regs (i.castAdd extra) = next a i := by
  obtain ⟨m, t, body, write⟩ := values.writer_for_outputs
  let args a := (Row.initial (env a) m (dst a) 0).regs
  have forms : Bank env args := by
    dsimp only [args, Row.initial]
    exact Bank.append (Bank.append (fun i => Scalar.input i) (Bank.constant _))
      (Bank.cons address (Bank.constant _))
  obtain ⟨extra, cost, p, call⟩ :=
    Assignments.phase_for_outputs (Bank.append advance forms) body
  refine ⟨extra, cost + t, p, ?_⟩
  intro a x w reads inputs outputs fits room unit
  have good : ∀ i, Fits w (Fin.append (next a) (args a) i) := by
    simp only [args, Row.initial, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
    exact ⟨outputs, ⟨inputs, fun _ => fits_zero _⟩,
      Fin.cases (room.of_le (Nat.le_add_right ..)) (Fin.cases unit fun i => i.elim0)⟩
  obtain ⟨u, run, data⟩ := write a (dst a) x.mem w fits room
  obtain ⟨y, go, mem, regs⟩ := call a x w u t reads good run
  exact ⟨y, go, mem.trans data, regs⟩

end Cslib.WordRAM.LayoutExpression
