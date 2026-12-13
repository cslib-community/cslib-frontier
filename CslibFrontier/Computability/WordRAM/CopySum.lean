/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Copy
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Copying an array while accumulating its original words

The fixed eight-register program performs the same forward stores as `ArrayCopy.program`,
with one additional addition per word. The running sum can carry across successive arrays.
Its sum is computed by the program, rather than supplied as an input magnitude certificate.
All memory outside the destination remains unchanged, including dirty caller memory.
-/

public section

namespace Cslib.WordRAM.ArrayCopySum

namespace Reg

/-- Source pointer. -/
abbrev src : Fin 8 := 0
/-- Destination pointer. -/
abbrev dst : Fin 8 := 1
/-- Number of words. -/
abbrev len : Fin 8 := 2
/-- Current offset. -/
abbrev idx : Fin 8 := 3
/-- Address temporary. -/
abbrev addr : Fin 8 := 4
/-- Loaded original word. -/
abbrev value : Fin 8 := 5
/-- Constant one. -/
abbrev one : Fin 8 := 6
/-- Accumulator, supplied and returned in the same register. -/
abbrev total : Fin 8 := 7

end Reg

open Reg

/-- The mathematical sum of the original source span. -/
@[expose] def wordSum (mem : ℕ → ℕ) (base length : ℕ) : ℕ :=
  ∑ j ∈ Finset.range length, mem (base + j)

/-- One actual copy and accumulation, including both address computations. -/
@[expose] def body : Code .standard 8 := ram[
  addr ← src + idx; value ← *addr; addr ← dst + idx; *addr ← value;
  total ← total + value; idx ← idx + one ]

/-- Copy and sum a runtime span, retaining the old accumulator for zero-length spans. -/
@[expose] def program : Code .standard 8 :=
  ram[ idx ← #0; one ← #1; while idx < len do [ ⟪body⟫ ] ]

/-- Copied destination, retained span arguments and the accumulated sum of the original source. -/
structure Post {r : ℕ} (f : Fin 8 → Fin r) (x y : Data r) : Prop where
  /-- The destination contains the original source prefix. -/
  memory : y.mem = ArrayCopy.copyPrefix x.mem (x.regs (f Reg.src))
    (x.regs (f Reg.dst)) (x.regs (f Reg.len))
  /-- The source pointer survives the loop. -/
  src : y.regs (f Reg.src) = x.regs (f Reg.src)
  /-- The destination pointer survives the loop. -/
  dst : y.regs (f Reg.dst) = x.regs (f Reg.dst)
  /-- The original span length survives the loop. -/
  len : y.regs (f Reg.len) = x.regs (f Reg.len)
  /-- The accumulator adds precisely the original source words. -/
  total : y.regs (f Reg.total) = x.regs (f Reg.total) +
    wordSum x.mem (x.regs (f Reg.src)) (x.regs (f Reg.len))

/-- Read a native postcondition through the caller's selected registers. -/
theorem Post.of_comap {r : ℕ} {f : Fin 8 → Fin r} {x y : Data r}
    (post : Post id (x.comap f) (y.comap f)) : Post f x y :=
  ⟨post.memory, post.src, post.dst, post.len, post.total⟩

/-- Copy a separated source span and accumulate its original words. Every loop test, load,
store and sum is charged; only actual source/destination and total-sum numerical fits are
premises. This does not require a clean destination. -/
theorem exec {w : ℕ} (x : Data 8) (h1 : Fits w 1)
    (hs : Fits w (x.regs src + x.regs len))
    (hd : Fits w (x.regs dst + x.regs len))
    (ht : Fits w (x.regs total + wordSum x.mem (x.regs src) (x.regs len)))
    (hsep : x.regs src + x.regs len ≤ x.regs dst) :
    ∃ y, ExecWithin w program x y (8 * x.regs len + 4) ∧ Post id x y := by
  wram_exec [program]
  let P (j : ℕ) (y : Data 8) : Prop :=
    y.mem = ArrayCopy.copyPrefix x.mem (x.regs src) (x.regs dst) j ∧
    y.regs total = x.regs total + wordSum x.mem (x.regs src) j
  wram_loop_count P limit (x.regs len) cost 6
  · simp [ArrayCopy.copyPrefix_zero, wordSum]
  · intro j hi v m hj ⟨hym, hyt⟩
    have hread : m (x.regs src + j) = x.mem (x.regs src + j) := by
      rw [hym]; exact ArrayCopy.copyPrefix_outside (by omega)
    have hsum : Fits w (x.regs total + wordSum x.mem (x.regs src) j + x.mem (x.regs src + j)) := by
      have hle : wordSum x.mem (x.regs src) (j + 1) ≤ wordSum x.mem (x.regs src) (x.regs len) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          fun _ _ _ => Nat.zero_le _
      rw [wordSum, Finset.sum_range_succ, ← wordSum] at hle
      fits [hle]
    wram_exec [body, hj, hyt, hread]
    wram_simp [hj, hym, ← ArrayCopy.copyPrefix_succ, wordSum, Finset.sum_range_succ, Nat.add_assoc]
  · rintro v m - ⟨hym, hyt⟩
    exact ⟨by omega,
      ⟨by wram_simp [id]; exact hym, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [id]; exact hyt⟩⟩

end Cslib.WordRAM.ArrayCopySum
