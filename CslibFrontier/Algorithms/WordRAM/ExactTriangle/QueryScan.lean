/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Notation
public import Mathlib.Data.Nat.Count
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native row-major residue-class queries

The program scans a square residue matrix and writes the row and column of each entry equal to
the runtime query residue. Its output order is the row-major order used by the existing finite
chunk construction. Prefix ranks use Mathlib's `Nat.count`.

This directly adapts the query-class construction in the pinned
[Theorem 17 class builder](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem17/Instances/Classes.lean).
The per-class scan is charged explicitly; composing all residue classes multiplies its bound by
the modulus. No class-membership or query-list table is supplied to the program.

## Main definitions

* `QueryScan.program`: the fixed twelve-register query scan.

## Main results

* `QueryScan.exec`: actual scan execution, exact ranks and the output-prefix frame.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.QueryScan

open Cslib.WordRAM

/-- Square residue input pointer. -/
abbrev src : Fin 12 := 0
/-- Output pointer for consecutive row/column pairs. -/
abbrev dst : Fin 12 := 1
/-- Matrix side. -/
abbrev size : Fin 12 := 2
/-- Selected residue. -/
abbrev residue : Fin 12 := 3
/-- Flat input cursor. -/
abbrev idx : Fin 12 := 4
/-- Input area. -/
abbrev area : Fin 12 := 5
/-- Number of emitted pairs. -/
abbrev count : Fin 12 := 6
/-- Address temporary. -/
abbrev addr : Fin 12 := 7
/-- Loaded residue. -/
abbrev key : Fin 12 := 8
/-- Constant one. -/
abbrev one : Fin 12 := 9
/-- Output row. -/
abbrev row : Fin 12 := 10
/-- Output column. -/
abbrev col : Fin 12 := 11

/-- Every successful match computes both coordinates and stores their two words. -/
def body : Code .standard 12 := ram[
  addr ← src + idx; key ← *addr;
  if key = residue then [
    row ← idx / size; col ← idx % size; addr ← count + count; addr ← addr + dst;
    *addr ← row; addr ← addr + one; *addr ← col; count ← count + one
  ] else [ count ← count ];
  idx ← idx + one ]

/-- Constants, counters and matrix area are initialized by actual instructions. -/
def program : Code .standard 12 :=
  .seq (ram[ one ← #1; idx ← #0; count ← #0; area ← size * size ])
    (.loop (.lt idx area) body)

/-- The query scanner has a fixed instruction graph and no physical-width reads. -/
theorem program_fixed : program.size ≤ 32 ∧ ¬program.ReadsWidth := by decide

/-- Scan an actual residue matrix, preserving the input and all cells outside the emitted pair
prefix. Each selected flat position is stored at its exact row-major rank, counted by `Nat.count`.
The final halt is excluded from the `14n²+6` instruction bound. -/
theorem exec {w : ℕ} (x : Data 12) (R : ℕ → ℕ) (h1 : Fits w 1)
    (hinput : ∀ i < x.regs size * x.regs size, x.mem (x.regs src + i) = R i)
    (hsrc : Fits w (x.regs src + x.regs size * x.regs size))
    (hdst : Fits w (x.regs dst + 2 * (x.regs size * x.regs size)))
    (hdisj : x.regs src + x.regs size * x.regs size ≤ x.regs dst) :
    ∃ y, ExecWithin w program x y (14 * (x.regs size * x.regs size) + 6) ∧
      y.regs idx = x.regs size * x.regs size ∧
      y.regs count = Nat.count (fun j => R j = x.regs residue) (x.regs size * x.regs size) ∧
      (∀ i : Fin 12, i.val < 4 → y.regs i = x.regs i) ∧
      (∀ q < x.regs size * x.regs size, R q = x.regs residue →
        y.mem (x.regs dst + 2 * Nat.count (fun j => R j = x.regs residue) q) = q / x.regs size ∧
        y.mem (x.regs dst + 2 * Nat.count (fun j => R j = x.regs residue) q + 1) =
          q % x.regs size) ∧
      (∀ a, ¬(x.regs dst ≤ a ∧ a < x.regs dst + 2 * y.regs count) → y.mem a = x.mem a) := by
  set n := x.regs size
  set d := x.regs dst
  let C := Nat.count (fun j => R j = x.regs residue)
  refine WP.exists_execWithin ?_
  wram_exec [program]
  wram_fold (fun rest y =>
      y.regs idx + rest.length = n * n ∧
      y.regs count = C (y.regs idx) ∧
      (∀ q < y.regs idx, R q = x.regs residue →
        y.mem (d + 2 * C q) = q / n ∧ y.mem (d + 2 * C q + 1) = q % n) ∧
      ∀ a, ¬(d ≤ a ∧ a < d + 2 * C (y.regs idx)) → y.mem a = x.mem a)
    over (List.replicate (n * n) ()) cost (fun _ => 12)
  case init =>
    wram_simp
    exact ⟨by simp, by simp [C], fun _ h => h.elim, fun _ _ => trivial⟩
  case exit => rintro v m ⟨hk, -⟩; dsimp only [n] at hk; omega
  case step =>
    rintro _ as v m ⟨hk, hcnt, hcells, hout⟩
    have hlt : v idx < n * n := by omega
    have hcle : C (v idx) ≤ v idx := Nat.count_le _
    have hdiv : v idx / n ≤ v idx := Nat.div_le_self ..
    have hmod : v idx % n ≤ v idx := Nat.mod_le ..
    have hread : m (x.regs src + v idx) = R (v idx) := by
      rw [hout _ (by omega)]; exact hinput _ hlt
    have hsucc : C (v idx + 1) = C (v idx) + if R (v idx) = x.regs residue then 1 else 0 :=
      Nat.count_succ _ _
    refine ⟨by dsimp only [n] at hlt; omega, ?_⟩
    wram_exec [body, hread, hcnt]
    · have haddr_eq : C (v idx) + C (v idx) + d = d + 2 * C (v idx) := by omega
      wram_simp [hc, hsucc, haddr_eq, Data.write_mem]
      refine ⟨by omega, ?_, ?_⟩
      · intro j hj hkey
        by_cases hji : j = v idx
        · subst j; exact ⟨by update_simp, by update_simp⟩
        · have hrank : C j < C (v idx) := Nat.count_strict_mono hkey (by omega)
          obtain ⟨hrow, hcol⟩ := hcells j (by omega) hkey
          exact ⟨by update_simp; exact hrow, by update_simp; exact hcol⟩
      · intro a ha; update_simp; exact hout a (by omega)
    · wram_simp [hc, hsucc]
      exact ⟨by omega, fun j hj hkey => hcells j (by
          have : j ≠ v idx := fun h => hc (h ▸ hkey); omega) hkey, hout⟩
  case post =>
    rintro v m ⟨hk, hcnt, hcells, hout⟩
    have hend : v idx = n * n := by omega
    refine ⟨by simp [List.sum_replicate]; omega, hend, by simpa only [hend] using hcnt,
      fun i hi => by
        have h : body.Preserves i ∧ i ≠ one ∧ i ≠ idx ∧ i ≠ count ∧ i ≠ area := by
          revert i hi; decide
        rw [Data.havoc_regs_of_preserves h.1]
        wram_simp [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2],
      by simpa only [hend] using hcells, fun a ha => hout a (by simpa only [← hcnt] using ha)⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.QueryScan
