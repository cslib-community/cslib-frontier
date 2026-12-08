/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.Decision.Program
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Charged polynomial value bound

The outer controller computes its preprocessing word envelope by actual multiplication and
decrement instructions. The exponent is fixed with the input-magnitude parameter, not supplied
by an oracle. All other controls and every memory cell are preserved by the value-bound loop.

## Main results

* `exec_power`: the complete native exponentiation loop and its charged frame.

These finite native arithmetic proofs are original.
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.Decision

open Cslib.WordRAM

/-- Native exponentiation from the actual loop registers, with all multiplication work charged. -/
theorem exec_power {w B E : ℕ} (x : Data 16)
    (hB : 1 ≤ B) (hs : x.regs scale = B) (hc : x.regs remaining = E)
    (hv : x.regs envelope = 1) (ho : x.regs one = 1) (hz : x.regs zero = 0)
    (hfit : Fits w (B ^ E)) (hcount : Fits w E) :
    ∃ y, ExecWithin w power x y (4 * E + 2) ∧
      y.regs envelope = B ^ E ∧ y.regs remaining = 0 ∧
      (∀ i, i ≠ envelope → i ≠ remaining → y.regs i = x.regs i) ∧ y.mem = x.mem := by
  refine WP.exists_execWithin ?_
  unfold power
  refine WP.loop_invariant
    (fun y => y.regs remaining ≤ E ∧ y.regs envelope = B ^ (E - y.regs remaining) ∧ y.mem = x.mem)
    (fun y => y.regs remaining) (T := 2)
    ⟨by omega, by simp only [hc, hv, Nat.sub_self, pow_zero], rfl⟩
    (fun v m ⟨hyc, hyv, hym⟩ hlt => by
      wram_simp at hyc hyv
      have hcpos : 0 < v remaining := by
        have hyz : (x.havoc powerBody v m).regs zero = 0 := by regs_frame
        wram_simp [Cond.holds_lt, hyz] at hlt
        exact hlt
      have hexp : E - v remaining + 1 = E - (v remaining - 1) := by omega
      have hmul : Fits w (B ^ (E - v remaining) * B) := by
        rw [← pow_succ]
        exact hfit.of_le (Nat.pow_le_pow_right hB (by omega))
      wram_exec * [powerBody, hyv, hmul]
      exact ⟨⟨by wram_simp; omega, by wram_simp [hyv]; rw [← pow_succ, hexp],
        by wram_simp [hym]⟩, by wram_simp; omega⟩)
    (fun v m ⟨hyc, hyv, hym⟩ hstop => by
      have hyz : (x.havoc powerBody v m).regs zero = 0 := by regs_frame
      have hy0 : (x.havoc powerBody v m).regs remaining = 0 := by
        change ¬(x.havoc powerBody v m).regs zero < (x.havoc powerBody v m).regs remaining at hstop
        omega
      refine ⟨by omega, by simpa only [hy0, Nat.sub_zero] using hyv, hy0, fun i hie hir => ?_, hym⟩
      exact Data.havoc_regs_of_preserves
        ((by decide : ∀ i : Fin 16, i ≠ envelope → i ≠ remaining → powerBody.Preserves i)
          i hie hir) x v m)

end Cslib.Algorithms.WordRAM.ThreeSum.Decision
