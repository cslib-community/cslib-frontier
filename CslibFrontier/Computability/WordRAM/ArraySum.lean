/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sum the consecutive width words of an external bundle

The bound on the total also bounds every partial sum. The machine reads
the original width cells without copying or overwriting them.
-/

public section

namespace Cslib.WordRAM.ArraySum

open Cslib.WordRAM Finset

private abbrev ptr : Fin 5 := 0
private abbrev stop : Fin 5 := 1
private abbrev one : Fin 5 := 2
private abbrev word : Fin 5 := 3

/-- The accumulator for the actual external width. -/
abbrev result : Fin 5 := 4

private def visit : Code .exact 5 := ram_exact[
  word ← *ptr; result ← result + word; ptr ← ptr + one]

/-- Read every width exactly once within the supplied source interval. -/
def code : Code .exact 5 := .loop (.lt ptr stop) visit

/-- A width sum uses one read and two updates per old source port. -/
theorem exec {w base len : ℕ} (x : Data 5)
    (atBase : x.regs 0 = base) (atEnd : x.regs 1 = base + len)
    (atOne : x.regs 2 = 1) (empty : x.regs result = 0)
    (room : Fits w (base + len))
    (total : Fits w (∑ a : Fin len, x.mem (base + a.val))) :
    ∃ y, ExecWithin w code x y (5 * len + 2) ∧ y.mem = x.mem ∧
      y.regs result = ∑ a : Fin len, x.mem (base + a.val) := by
  let subtotal (i : ℕ) := ∑ j ∈ range i, x.mem (base + j)
  have convertSum (i : ℕ) : subtotal i = ∑ a : Fin i, x.mem (base + a.val) :=
    (Fin.sum_univ_eq_sum_range (fun j => x.mem (base + j)) i).symm
  have finalFit : Fits w (subtotal len) := (convertSum len).symm ▸ total
  have mono : Monotone subtotal := monotone_nat_of_le_succ fun i => by
    simp only [subtotal, sum_range_succ]
    exact Nat.le_add_right ..
  let state (i : ℕ) (z : Data 5) := z.mem = x.mem ∧ z.regs ptr = base + i ∧
    z.regs stop = base + len ∧ z.regs one = 1 ∧ z.regs result = subtotal i
  let I (i : ℕ) (z : Data 5) := i ≤ len ∧ state i z
  have start : state 0 x := by
    refine ⟨rfl, ?_, atEnd, atOne, ?_⟩
    · simpa only [Nat.add_zero] using atBase
    · simpa only [subtotal, range_zero, sum_empty] using empty
  have step (i : ℕ) (z : Data 5) (inv : I i z) (go : (Cond.lt ptr stop).Holds z) :
      ∃ j y, ExecWithin w visit z y 3 ∧ I j y ∧ len - j < len - i := by
    obtain ⟨_, old⟩ := inv
    obtain ⟨mem, atPtr, atStop, oneAt, atResult⟩ := old
    change z.regs ptr < z.regs stop at go
    rw [atPtr, atStop] at go
    have hi : i < len := by omega
    have next : Fits w (base + i + 1) := room.of_le (by omega)
    have read : z.mem (base + i) = x.mem (base + i) := congrFun mem _
    have addEq : subtotal i + x.mem (base + i) = subtotal (i + 1) :=
      (sum_range_succ (fun j => x.mem (base + j)) i).symm
    have addFit : Fits w (subtotal i + x.mem (base + i)) := by
      rw [addEq]
      exact finalFit.of_le (mono hi)
    obtain ⟨y, run, inv⟩ : ∃ y, ExecWithin w visit z y 3 ∧ state (i + 1) y := by
      apply WP.exists_execWithin
      wram_exec [visit, mem, atPtr, atStop, oneAt, atResult, read, next, addFit, addEq]
      exact ⟨mem, by simp only [← Nat.add_assoc]; rfl, atStop, oneAt, rfl⟩
    exact ⟨i + 1, y, run, ⟨hi, inv⟩, by omega⟩
  obtain ⟨i, y, run, ⟨hle, inv⟩, done⟩ :=
    ExecWithin.loop_invariant_state I (fun j => len - j) step (s := 0) (x := x)
      ⟨Nat.zero_le _, start⟩
  obtain ⟨mem, atPtr, atStop, _, answer⟩ := inv
  change ¬y.regs ptr < y.regs stop at done
  rw [atPtr, atStop] at done
  have last : i = len := by omega
  have out : y.regs result = ∑ a : Fin len, x.mem (base + a.val) := by
    rw [answer, last, convertSum]
  simp only [Nat.sub_zero, Nat.mul_comm len] at run
  exact ⟨y, run, mem, out⟩

end Cslib.WordRAM.ArraySum
