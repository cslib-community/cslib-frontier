/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native query-chunk descriptors

For one computed query class, the program writes consecutive triples `(residue, pair pointer,
pair count)`. It computes the last chunk's shorter length and advances over the actual two-word
coordinate representation. The input query list is preserved.

This adapts the chunk loop in the pinned
[Theorem 17 chunk builder](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem17/Instances/Chunks.lean).

## Main definitions

* `Chunks.program`: fixed fourteen-register descriptor writer.

## Main results

* `Chunks.exec`: exact chunk count, descriptor readback and a memory frame.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.Chunks

open Cslib.WordRAM

/-- Query pair array base. -/
abbrev queries : Fin 14 := 0
/-- Descriptor output base. -/
abbrev dst : Fin 14 := 1
/-- Actual number of query pairs. -/
abbrev total : Fin 14 := 2
/-- Positive maximum pairs per chunk. -/
abbrev capacity : Fin 14 := 3
/-- Class residue. -/
abbrev residue : Fin 14 := 4
/-- Consumed pair count. -/
abbrev pos : Fin 14 := 5
/-- Number of written chunks. -/
abbrev count : Fin 14 := 6
/-- Constant one. -/
abbrev one : Fin 14 := 7
/-- Number of words per descriptor. -/
abbrev three : Fin 14 := 8
/-- Current chunk length. -/
abbrev length : Fin 14 := 9
/-- Output address. -/
abbrev addr : Fin 14 := 10
/-- Current pair pointer. -/
abbrev ptr : Fin 14 := 11

/-- Compute a nonempty chunk, write its descriptor and advance both counters. -/
def body : Code .standard 14 := ram[
  length ← total - pos;
  if capacity < length then [ length ← capacity ] else [ length ← length ];
  addr ← count * three; addr ← addr + dst; *addr ← residue; addr ← addr + one;
  *addr ← ptr; addr ← addr + one; *addr ← length;
  ptr ← ptr + length; ptr ← ptr + length; pos ← pos + length; count ← count + one ]

/-- Initialize all loop state with charged instructions. -/
def program : Code .standard 14 :=
  .seq (ram[ one ← #1; three ← #3; pos ← #0; count ← #0; ptr ← queries ])
    (.loop (.lt pos total) body)

/-- Fixed code and no physical-width reads. -/
theorem program_fixed : program.size ≤ 48 ∧ ¬program.ReadsWidth := by decide

/-- Write the exact nonempty chunks of one class. Descriptor `k` names the query slice beginning
at pair `k * capacity`, with its final length truncated to the class size. All other memory is
preserved, so placing the query array outside the descriptor block preserves its coordinates.
The final halt is excluded from the `17 total + 7` bound. -/
theorem exec {w : ℕ} (x : Data 14) (hcap : 0 < x.regs capacity)
    (hfit : Fits w (x.regs dst + 3 * x.regs total + 3))
    (hquery : Fits w (x.regs queries + 2 * x.regs total)) :
    ∃ y, ExecWithin w program x y (17 * x.regs total + 7) ∧
      y.regs count = x.regs total ⌈/⌉ x.regs capacity ∧
      (∀ i : Fin 14, i.val < 5 → y.regs i = x.regs i) ∧
      (∀ k < y.regs count,
        y.mem (x.regs dst + 3 * k) = x.regs residue ∧
        y.mem (x.regs dst + 3 * k + 1) = x.regs queries + 2 * (k * x.regs capacity) ∧
        y.mem (x.regs dst + 3 * k + 2) =
          min (x.regs capacity) (x.regs total - k * x.regs capacity)) ∧
      (∀ a, ¬(x.regs dst ≤ a ∧ a < x.regs dst + 3 * y.regs count) → y.mem a = x.mem a) := by
  set N := x.regs total
  set Q := x.regs capacity
  set d := x.regs dst
  set b := x.regs queries
  have hceil_le : N ⌈/⌉ Q ≤ N := (Nat.ceilDiv_le_iff hcap).mpr (Nat.le_mul_of_pos_right N hcap)
  refine WP.exists_execWithin ?_
  wram_exec [program]
  wram_fold (fun rest y =>
      y.regs count + rest.length = N ⌈/⌉ Q ∧
      y.regs pos = min N (y.regs count * Q) ∧
      y.regs ptr = b + 2 * y.regs pos ∧
      (∀ k < y.regs count,
        y.mem (d + 3 * k) = x.regs residue ∧
        y.mem (d + 3 * k + 1) = b + 2 * (k * Q) ∧
        y.mem (d + 3 * k + 2) = min Q (N - k * Q)) ∧
      ∀ a, ¬(d ≤ a ∧ a < d + 3 * y.regs count) → y.mem a = x.mem a)
    over (List.replicate (N ⌈/⌉ Q) ()) cost (fun _ => 15)
  case init =>
    wram_simp
    exact ⟨by simp, by simp, by simp [b], fun _ h => h.elim, fun _ _ => trivial⟩
  case exit =>
    rintro v m ⟨hk, hpos, -⟩
    have hcov : N ≤ (N ⌈/⌉ Q) * Q := Nat.le_ceilDiv_mul hcap
    rw [hk] at hpos
    omega
  case step =>
    rintro _ as v m ⟨hk, hpos, hptr, hcells, hframe⟩
    have hprod_lt : v count * Q < N := by
      by_contra hge
      have := (Nat.ceilDiv_le_iff hcap).mpr (not_lt.mp hge)
      omega
    have hpos_eq : v pos = v count * Q := by rw [hpos, min_eq_right hprod_lt.le]
    have hcle : v count ≤ v pos := by
      rw [hpos_eq]; exact Nat.le_mul_of_pos_right _ hcap
    have haddr_eq : v count * 3 + d = d + 3 * v count := by omega
    refine ⟨by omega, ?_⟩
    wram_exec [body, hptr, hpos_eq, haddr_eq]
    all_goals
      wram_simp [Data.write_mem]
      refine ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega, by omega, ?_, ?_⟩
      · intro k hk'
        by_cases h : k = v count
        · subst k
          exact ⟨by update_simp, by update_simp, by update_simp; omega⟩
        · obtain ⟨h0, h1, h2⟩ := hcells k (by omega)
          exact ⟨by update_simp; exact h0, by update_simp; exact h1, by update_simp; exact h2⟩
      · intro a ha; update_simp; exact hframe a (by omega)
  case post =>
    rintro v m ⟨hk, -, -, hcells, hframe⟩
    have hcnt : v count = N ⌈/⌉ Q := by omega
    refine ⟨by simp [List.sum_replicate]; omega, hcnt, fun i hi => by
        have h : body.Preserves i ∧ i ≠ one ∧ i ≠ three ∧ i ≠ pos ∧ i ≠ count ∧ i ≠ ptr := by
          revert i hi; decide
        rw [Data.havoc_regs_of_preserves h.1]
        wram_simp [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2],
      hcells, hframe⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.Chunks
