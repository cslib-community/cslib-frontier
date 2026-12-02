/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.QueryScan
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Native residue-class query lists

The fixed program calls `QueryScan.program` for each residue, storing the computed class count
and its row-major coordinate pairs. Each class receives a disjoint block of capacity `2n²`.
The cost of scanning once per residue is included; no class table is supplied as input.

This adapts the class builder in the pinned
[Theorem 17 program](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem17/Instances/Classes.lean).

## Main definitions

* `Classes.program`: fixed twenty-register class enumeration.

## Main results

* `Classes.exec`: actual execution, class counts, coordinate readback and a memory frame.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.Classes

open Cslib.WordRAM

/-- Source residue matrix. -/
abbrev src : Fin 20 := 0
/-- Query-scanner output pointer. -/
abbrev dst : Fin 20 := 1
/-- Matrix side. -/
abbrev size : Fin 20 := 2
/-- Query-scanner selected residue. -/
abbrev residue : Fin 20 := 3
/-- Query-scanner emitted count. -/
abbrev count : Fin 20 := 6
/-- Array of class counts. -/
abbrev counts : Fin 20 := 12
/-- Array of disjoint query blocks. -/
abbrev queries : Fin 20 := 13
/-- Number of residues to enumerate. -/
abbrev modulus : Fin 20 := 14
/-- Current class. -/
abbrev cursor : Fin 20 := 15
/-- Constant one. -/
abbrev one : Fin 20 := 16
/-- Count address. -/
abbrev addr : Fin 20 := 17
/-- Capacity in words of a query block. -/
abbrev stride : Fin 20 := 18

/-- Reuse the certified scanner with a disjoint register bank for the outer loop. -/
def scan : Code .standard 20 := QueryScan.program.rename (Fin.castLE (by decide))

/-- Compute the class's output pointer, scan, record its count, and advance. -/
def body : Code .standard 20 :=
  .seq (ram[ dst ← cursor * stride; dst ← dst + queries; residue ← cursor ])
    (.seq scan (ram[ addr ← counts + cursor; *addr ← count; cursor ← cursor + one ]))

/-- The modulus is runtime data; the program itself is independent of it. -/
def program : Code .standard 20 :=
  .seq (ram[ one ← #1; cursor ← #0; stride ← size * size; stride ← stride + stride ])
    (.loop (.lt cursor modulus) body)

/-- Fixed instruction graph, with no physical-width reads. -/
theorem program_fixed : program.size ≤ 64 ∧ ¬program.ReadsWidth := by decide

/-- Enumerate every residue class into actual count and coordinate arrays. The source matrix,
count array and query capacity blocks must occur in that order. The final halt is excluded. -/
theorem exec {w : ℕ} (x : Data 20) (R : ℕ → ℕ) (h1 : Fits w 1)
    (hinput : ∀ q < x.regs size * x.regs size, x.mem (x.regs src + q) = R q)
    (hsource : x.regs src + x.regs size * x.regs size ≤ x.regs counts)
    (hblocks : x.regs counts + x.regs modulus ≤ x.regs queries)
    (hcount : Fits w (x.regs counts + x.regs modulus))
    (hquery : Fits w (x.regs queries + 2 * (x.regs size * x.regs size) * x.regs modulus))
    (harea : Fits w (2 * (x.regs size * x.regs size))) :
    ∃ y, ExecWithin w program x y
        (x.regs modulus * (14 * (x.regs size * x.regs size) + 14) + 6) ∧
      y.regs cursor = x.regs modulus ∧
      (∀ j < x.regs modulus,
        y.mem (x.regs counts + j) = Nat.count (fun q => R q = j)
          (x.regs size * x.regs size)) ∧
      (∀ j < x.regs modulus, ∀ q < x.regs size * x.regs size, R q = j →
        y.mem (x.regs queries + 2 * (x.regs size * x.regs size) * j +
          2 * Nat.count (fun k => R k = j) q) = q / x.regs size ∧
        y.mem (x.regs queries + 2 * (x.regs size * x.regs size) * j +
          2 * Nat.count (fun k => R k = j) q + 1) = q % x.regs size) ∧
      (∀ a, ¬(x.regs counts ≤ a ∧ a < x.regs counts + x.regs modulus) →
        ¬(x.regs queries ≤ a ∧
          a < x.regs queries + 2 * (x.regs size * x.regs size) * x.regs modulus) →
        y.mem a = x.mem a) := by
  set n := x.regs size
  set p := x.regs modulus
  set b := x.regs counts
  set d := x.regs queries
  let s := 2 * (n * n)
  let C (j q : ℕ) := Nat.count (fun k => R k = j) q
  have hs_eq : x.regs size * x.regs size + x.regs size * x.regs size = s := by
    dsimp only [s, n]; omega
  have hquery' : Fits w (d + s * p) := hquery
  have hsz : ∀ h, x.regs (Fin.castLE h QueryScan.size) = n := fun _ => rfl
  have hsr : ∀ h, x.regs (Fin.castLE h QueryScan.src) = x.regs src := fun _ => rfl
  refine WP.exists_execWithin ?_
  wram_exec [program, hs_eq]
  wram_fold (fun rest y =>
      y.regs cursor + rest.length = p ∧
      (∀ j < y.regs cursor, y.mem (b + j) = C j (n * n)) ∧
      (∀ j < y.regs cursor, ∀ q < n * n, R q = j →
        y.mem (d + s * j + 2 * C j q) = q / n ∧
        y.mem (d + s * j + 2 * C j q + 1) = q % n) ∧
      ∀ a, ¬(b ≤ a ∧ a < b + y.regs cursor) →
        ¬(d ≤ a ∧ a < d + s * y.regs cursor) → y.mem a = x.mem a)
    over (List.replicate p ()) cost (fun _ => 14 * (n * n) + 12)
  case init =>
    wram_simp
    exact ⟨by simp, fun _ h => h.elim, fun _ h => h.elim, fun _ _ _ => trivial⟩
  case exit => rintro v m ⟨hk, -⟩; omega
  case step =>
    rintro _ as v m ⟨hk, hcounts, hpairs, hframe⟩
    have hmul : s * (v cursor + 1) ≤ s * p := Nat.mul_le_mul_left s (by omega)
    have hstep : s * (v cursor + 1) = s * v cursor + s := Nat.mul_succ s (v cursor)
    have hdst_eq : v cursor * s + x.regs queries = d + s * v cursor := by
      rw [Nat.mul_comm, Nat.add_comm]
    have hfit_mul : Fits w (v cursor * s) := hquery'.of_le (by rw [Nat.mul_comm (v cursor)]; omega)
    have hfit_dst : Fits w (d + s * v cursor + s) := hquery'.of_le (by omega)
    have hread : ∀ q < n * n, m (x.regs src + q) = R q := fun q hq =>
      (hframe _ (by omega) (by omega)).trans (hinput q hq)
    refine ⟨by omega, ?_⟩
    wram_exec [body, scan, hdst_eq]
    wram_call (QueryScan.exec _ R h1 (by wram_simp [hsz, hsr]; exact hread) ..) canonical
      [hsz, hsr, s, hfit_dst] with u ⟨-, huc, -, hupairs, huframe⟩
    wram_simp [hsz] at huc hupairs huframe
    change u.regs QueryScan.count = C (v cursor) (n * n) at huc
    rw [huc] at huframe
    have hcle : C (v cursor) (n * n) ≤ n * n := Nat.count_le _
    wram_exec [huc]
    wram_simp [hsz, Data.write_mem]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩
    · intro k hk'
      by_cases hkj : k = v cursor
      · subst k; update_simp
      · update_simp; rw [huframe _ (by omega)]; exact hcounts k (by omega)
    · intro k hk' q hq hkey
      have hrank : C k q < n * n := (Nat.count_le _).trans_lt hq
      by_cases hkj : k = v cursor
      · rw [hkj] at hkey ⊢
        exact ⟨by update_simp; exact (hupairs q hq hkey).1,
          by update_simp; exact (hupairs q hq hkey).2⟩
      · have hmul' : s * (k + 1) ≤ s * v cursor := Nat.mul_le_mul_left s (by omega)
        have hstep' : s * (k + 1) = s * k + s := Nat.mul_succ s k
        obtain ⟨hp1, hp2⟩ := hpairs k (by omega) q hq hkey
        exact ⟨by update_simp; rw [huframe _ (by dsimp only [C] at hrank hcle ⊢; omega)]; exact hp1,
          by update_simp; rw [huframe _ (by dsimp only [C] at hrank hcle ⊢; omega)]; exact hp2⟩
    · intro a hab had
      update_simp
      rw [huframe a (by dsimp only [C] at hcle ⊢; omega)]
      exact hframe a (by omega) (by
        have := Nat.mul_le_mul_left s (show v cursor ≤ v cursor + 1 by omega); omega)
  case post =>
    rintro v m ⟨hk, hcounts, hpairs, hframe⟩
    have hdone : v cursor = p := by omega
    refine ⟨by simp [List.sum_replicate], hdone, by simpa only [hdone] using hcounts,
      by simpa only [hdone] using hpairs, by simpa only [hdone] using hframe⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.Classes
