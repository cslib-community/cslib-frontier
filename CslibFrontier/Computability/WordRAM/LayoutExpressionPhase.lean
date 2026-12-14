/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpressionAssignments
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Execute a native phase and retain the successor's compact registers

A static expression bank initializes the called program and saves the successor state.
After running the program, copy back the successor for the next iteration.

## Main results

* `phase_for_outputs` compiles a call with fixed overhead and retains the memory produced
  by its body. Only the input registers need initial values.
-/

public section

namespace Cslib.WordRAM.LayoutExpression.Assignments

/-- Run a fixed program on computed arguments and propagate its memory result. Each call may
start with arbitrary values in the extra registers, including the preceding call's scratch. -/
theorem phase_for_outputs {α : Type*} {n r : ℕ} (idle : Fin n) {env succ : α → Fin n → ℕ}
    {args : α → Fin r → ℕ} (forms : Bank env (fun a => Fin.append (succ a) (args a)))
    (body : Code .exact r) :
    ∃ (extra overhead : ℕ) (p : Code .exact (n + extra)),
      ∀ a (x : Data (n + extra)) w (u : Data r) t,
        (∀ i, x.regs (i.castAdd extra) = env a i) → (∀ j, Fits w (Fin.append (succ a) (args a) j)) →
        ExecWithin w body ⟨args a, x.mem⟩ u t →
        ∃ y, ExecWithin w p x y (overhead + t) ∧ y.mem = u.mem ∧
          ∀ i, y.regs (i.castAdd extra) = succ a i := by
  obtain ⟨m, time, emit⟩ := for_outputs env _ forms
  let extra := m + (n + r)
  let low : Fin n ↪ Fin (n + extra) := Fin.castAddEmb extra
  let high : Fin extra ↪ Fin (n + extra) := Fin.natAddEmb n
  let tmp := (Fin.castAddEmb (n + r) : Fin m ↪ Fin extra).trans high
  let dst := (Fin.natAddEmb m : Fin (n + r) ↪ Fin extra).trans high
  let saved := (Fin.castAddEmb r : Fin n ↪ Fin (n + r)).trans dst
  let call := (Fin.natAddEmb n : Fin r ↪ Fin (n + r)).trans dst
  obtain ⟨init, go⟩ := emit low tmp dst
  let copy := copyBank (B := .exact) saved low (low idle)
  refine ⟨extra, time + (n + 1), .seq init (.seq (body.rename call) copy), ?_⟩
  intro a x w u t reads fits execute
  have fromLow (j : Fin extra) (i : Fin n) : high j ≠ low i := (Fin.castAdd_ne_natAdd i j).symm
  obtain ⟨z, start, mem, values, _⟩ := go a x w tmp.injective dst.injective
    reads fits
  have view : z.comap call = ⟨args a, x.mem⟩ :=
    Data.ext (funext fun i => (values (i.natAdd n)).trans (Fin.append_right ..)) mem
  let out := u.extend call z
  have run : ExecWithin w (body.rename call) z out t := (view.symm ▸ execute).rename call.injective
  obtain ⟨y, done_, mem', copied, _⟩ := copyBank_exec (B := .exact) saved low (low idle)
    low.injective (fun _ j => fromLow _ j) w out
  refine ⟨y, ?_, mem', fun i => (copied i).trans ?_⟩
  · convert start.seq (run.seq done_) using 1
    omega
  · change (u.extend call z).regs (saved i) = _
    have off (j : Fin r) : call j ≠ saved i :=
      fun eq => Fin.castAdd_ne_natAdd i j (dst.injective eq.symm)
    rw [Data.extend_regs_of_forall_ne (f := (call : Fin r → _)) u z (saved i) off]
    exact (values (i.castAdd r)).trans (Fin.append_left ..)

end Cslib.WordRAM.LayoutExpression.Assignments
