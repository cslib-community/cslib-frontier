/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Foundations.Data.Nat.CeilDiv
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Native query-chunk descriptors and chunk catalogue

For one computed query class, `Chunks.program` writes consecutive triples
`(residue, pair pointer, pair count)`. It computes the last chunk's shorter length and advances
over the actual two-word coordinate representation, preserving the input query list.

`ChunkCatalogue.program` reads the actual class-count table produced by `Classes.program` and calls
`Chunks.program` for each class. Descriptors are concatenated without padding; their query pointers
refer to the original disjoint class arrays. No descriptor layout or prefix table is supplied by
the caller.

This adapts the chunk loop and class-chunk composition in the pinned
[Theorem 17 chunk builder](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem17/Instances/Chunks.lean)
and
[Theorem 17 construction](https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/3sum-apsp/ThreeSumApsp/Programs/Sec3/Theorem17/Instances/Classes.lean).

## Main definitions

* `Chunks.program`: fixed fourteen-register descriptor writer.
* `ChunkCatalogue.program`: fixed thirty-two-register descriptor controller.
* `ChunkCatalogue.before`: the mathematical number of descriptors preceding a class.

## Main results

* `Chunks.exec`: exact chunk count, descriptor readback and a memory frame.
* `ChunkCatalogue.exec`: charged enumeration of the actual class counts, exact descriptor
  readback and preservation outside the concatenated output.
* `ChunkCatalogue.before_index`: unique class/chunk coordinates for every occupied output slot,
  using Mathlib's existing finite sigma enumeration.
* `ChunkCatalogue.before_le`, `ChunkCatalogue.before_add_lt`: descriptor allocation bounds.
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

end

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.ChunkCatalogue

open Cslib.WordRAM

/-- Class-count table pointer. -/
abbrev counts : Fin 32 := 14
/-- Base of the class query blocks, each of capacity `2n²` words. -/
abbrev queries : Fin 32 := 15
/-- Matrix side length. -/
abbrev size : Fin 32 := 16
/-- Number of residue classes. -/
abbrev modulus : Fin 32 := 17
/-- Beginning of the contiguous output descriptor array. -/
abbrev dst : Fin 32 := 18
/-- Positive maximum pairs per chunk. -/
abbrev capacity : Fin 32 := 19
/-- Current class. -/
abbrev cursor : Fin 32 := 20
/-- Total number of descriptors written so far. -/
abbrev written : Fin 32 := 21
/-- First free descriptor address. -/
abbrev heap : Fin 32 := 22
/-- Constant one. -/
abbrev one : Fin 32 := 23
/-- Number of words per descriptor. -/
abbrev three : Fin 32 := 24
/-- Current count-table address. -/
abbrev addr : Fin 32 := 25
/-- Capacity of one class query block, in words. -/
abbrev stride : Fin 32 := 26
/-- Descriptor-length temporary. -/
abbrev temp : Fin 32 := 27

/-- Query pointer passed to the chunk writer. -/
abbrev chunkQueries : Fin 32 := 0
/-- Output pointer passed to the chunk writer. -/
abbrev chunkDst : Fin 32 := 1
/-- Loaded class count passed to the chunk writer. -/
abbrev chunkTotal : Fin 32 := 2
/-- Chunk capacity passed to the chunk writer. -/
abbrev chunkCapacity : Fin 32 := 3
/-- Residue passed to the chunk writer. -/
abbrev chunkResidue : Fin 32 := 4
/-- Number of descriptors returned by the chunk writer. -/
abbrev chunkCount : Fin 32 := 6

/-- Call the existing native chunk writer in the lower register bank. -/
@[expose]
def chunks : Code .standard 32 := Chunks.program.rename (Fin.castLE (by decide))

/-- Read the current count and deliver its actual query pointer to the chunk writer. -/
@[expose]
def deliver : Code .standard 32 := ram[
  addr ← counts + cursor; chunkTotal ← *addr;
  chunkQueries ← cursor * stride; chunkQueries ← chunkQueries + queries;
  chunkDst ← heap; chunkCapacity ← capacity; chunkResidue ← cursor ]

/-- Advance the output heap by the number of descriptors actually written. -/
@[expose]
def advance : Code .standard 32 := ram[
  temp ← chunkCount * three; heap ← heap + temp;
  written ← written + chunkCount; cursor ← cursor + one ]

/-- One class, including empty classes. -/
@[expose]
def body : Code .standard 32 := .seq deliver (.seq chunks advance)

/-- Initialize the concatenation cursor and run every residue class. -/
@[expose]
def program : Code .standard 32 :=
  .seq (ram[ one ← #1; three ← #3; cursor ← #0; written ← #0; heap ← dst;
    stride ← size * size; stride ← stride + stride ])
    (.loop (.lt cursor modulus) body)

/-- The complete controller is fixed code and does not inspect physical width. -/
theorem program_fixed : program.size ≤ 80 ∧ ¬program.ReadsWidth := by decide

/-- Number of actual chunk descriptors for all classes strictly below `rho`. -/
@[expose]
def before (C : ℕ → ℕ) (cap rho : ℕ) : ℕ := ∑ r ∈ Finset.range rho, C r ⌈/⌉ cap

private theorem before_succ (C : ℕ → ℕ) (cap rho : ℕ) :
    before C cap (rho + 1) = before C cap rho + C rho ⌈/⌉ cap :=
  Finset.sum_range_succ _ _

private theorem before_mono (C : ℕ → ℕ) (cap : ℕ) {rho p : ℕ} (h : rho ≤ p) :
    before C cap rho ≤ before C cap p :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Every actual chunk lies strictly within the concatenated descriptor array. -/
theorem before_add_lt (C : ℕ → ℕ) (cap : ℕ) {rho p k : ℕ}
    (hrho : rho < p) (hk : k < C rho ⌈/⌉ cap) :
    before C cap rho + k < before C cap p := by
  have hsum := before_mono C cap hrho
  rw [before_succ] at hsum
  omega

/-- Every occupied descriptor slot names exactly one class and one chunk. This is the existing
`finSigmaFinEquiv`, expressed with the same prefix sum as the native concatenation loop. -/
theorem before_index (C : ℕ → ℕ) (cap p i : ℕ) (hi : i < before C cap p) :
    ∃! idx : (rho : Fin p) × Fin (C rho.val ⌈/⌉ cap),
      i = before C cap idx.1.val + idx.2.val := by
  have hval (idx : (rho : Fin p) × Fin (C rho.val ⌈/⌉ cap)) :
      (finSigmaFinEquiv idx).val = before C cap idx.1.val + idx.2.val := by
    simpa only [finSigmaFinEquiv_apply, Fin.val_castLE, before, add_left_inj] using
      Fin.sum_univ_eq_sum_range (fun rho => C rho ⌈/⌉ cap) idx.1.val
  let j : Fin (∑ rho : Fin p, C rho.val ⌈/⌉ cap) :=
    ⟨i, (Fin.sum_univ_eq_sum_range (fun rho => C rho ⌈/⌉ cap) p).symm ▸ hi⟩
  refine ⟨finSigmaFinEquiv.symm j,
    (congrArg Fin.val (finSigmaFinEquiv.apply_symm_apply j)).symm.trans (hval _), fun k hk => ?_⟩
  refine finSigmaFinEquiv.injective (Fin.ext ?_)
  simpa only [finSigmaFinEquiv.apply_symm_apply, hval] using hk.symm

/-- At most `N` queries per class give at most `rho * N` occupied descriptors, since every
nonempty chunk contains at least one query. This bounds the actual allocation before matrix
preparation as well as the descriptor controller's own arithmetic. -/
theorem before_le {C : ℕ → ℕ} {cap p N : ℕ} (hcap : 0 < cap)
    (hC : ∀ r < p, C r ≤ N) {rho : ℕ} (hrho : rho ≤ p) : before C cap rho ≤ rho * N := by
  refine (Finset.sum_le_sum (g := fun _ => N) fun r hr =>
    (Nat.ceilDiv_le_iff hcap).mpr ?_).trans_eq (by simp)
  exact (hC r ((Finset.mem_range.mp hr).trans_le hrho)).trans (Nat.le_mul_of_pos_right N hcap)

/-- Read the actual count table and concatenate every class's nonempty chunks. The controller
receives no prefix sums. Both source blocks lie before `dst`; all other memory is preserved.
The charged bound excludes halt. -/
theorem exec {w : ℕ} (x : Data 32) (C : ℕ → ℕ)
    (hread : ∀ r < x.regs modulus, x.mem (x.regs counts + r) = C r)
    (hC : ∀ r < x.regs modulus, C r ≤ x.regs size * x.regs size)
    (hcap : 0 < x.regs capacity)
    (hcounts : x.regs counts + x.regs modulus ≤ x.regs dst)
    (hqueries : x.regs queries + 2 * x.regs modulus * (x.regs size * x.regs size) ≤
      x.regs dst)
    (hfit : Fits w (x.regs dst + 5 * x.regs modulus * (x.regs size * x.regs size) +
      x.regs counts + x.regs modulus + x.regs queries + 2 * (x.regs size * x.regs size) + 5)) :
    ∃ y, ExecWithin w program x y
        (x.regs modulus * (17 * (x.regs size * x.regs size) + 20) + 9) ∧
      y.regs written = before C (x.regs capacity) (x.regs modulus) ∧
      y.regs heap = x.regs dst + 3 * y.regs written ∧
      (∀ i : Fin 32, 14 ≤ i.val → i.val < 20 → y.regs i = x.regs i) ∧
      (∀ r < x.regs modulus, ∀ k < C r ⌈/⌉ x.regs capacity,
        y.mem (x.regs dst + 3 * (before C (x.regs capacity) r + k)) = r ∧
        y.mem (x.regs dst + 3 * (before C (x.regs capacity) r + k) + 1) =
          x.regs queries + 2 * r * (x.regs size * x.regs size) +
            2 * (k * x.regs capacity) ∧
        y.mem (x.regs dst + 3 * (before C (x.regs capacity) r + k) + 2) =
          min (x.regs capacity) (C r - k * x.regs capacity)) ∧
      (∀ a, ¬(x.regs dst ≤ a ∧ a < x.regs dst + 3 * y.regs written) →
        y.mem a = x.mem a) := by
  set p := x.regs modulus
  set Q := x.regs capacity
  set d := x.regs dst
  set b := x.regs queries
  set c := x.regs counts
  let N := x.regs size * x.regs size
  let P := before C Q
  have hP (r : ℕ) (hr : r ≤ p) : P r ≤ r * N := before_le hcap hC hr
  have h2N : x.regs size * x.regs size + x.regs size * x.regs size = 2 * N := by omega
  have htot : ∀ h (z : Data 32), z.regs (Fin.castLE h Chunks.total) = z.regs chunkTotal :=
    fun _ _ => rfl
  wram_exec [program, h2N]
  wram_fold (fun rest y =>
      y.regs cursor + rest.length = p ∧
      y.regs written = P (y.regs cursor) ∧
      y.regs heap = d + 3 * P (y.regs cursor) ∧
      (∀ r < y.regs cursor, ∀ k < C r ⌈/⌉ Q,
        y.mem (d + 3 * (P r + k)) = r ∧
        y.mem (d + 3 * (P r + k) + 1) = b + 2 * r * N + 2 * (k * Q) ∧
        y.mem (d + 3 * (P r + k) + 2) = min Q (C r - k * Q)) ∧
      ∀ a, ¬(d ≤ a ∧ a < d + 3 * P (y.regs cursor)) → y.mem a = x.mem a)
    over (List.replicate p ()) cost (fun _ => 17 * N + 18)
  case init =>
    wram_simp
    exact ⟨by simp, by simp [P, before], by simp [P, before, d],
      fun _ h => h.elim, fun _ _ => trivial⟩
  case exit => rintro v m ⟨hk, -⟩; omega
  case step =>
    rintro _ as v m ⟨hk, hwr, hhp, hcells, hframe⟩
    have hlt : v cursor < p := by omega
    have hnext : P (v cursor + 1) = P (v cursor) + C (v cursor) ⌈/⌉ Q := before_succ C Q (v cursor)
    have hbefore := hP (v cursor) (by omega)
    have hnew : C (v cursor) ≤ N := hC (v cursor) hlt
    have hCcap : C (v cursor) ⌈/⌉ Q ≤ C (v cursor) :=
      (Nat.ceilDiv_le_iff hcap).mpr (Nat.le_mul_of_pos_right _ hcap)
    have hstep : P (v cursor) + C (v cursor) ≤ p * N := by
      nlinarith only [hbefore, hnew, Nat.mul_le_mul_right N hlt]
    have hreadY : m (x.regs counts + v cursor) = C (v cursor) := by
      rw [hframe _ (by omega), hread _ hlt]
    refine ⟨by omega, ?_⟩
    wram_exec [body, deliver, chunks, hreadY, hhp]
    wram_call (Chunks.exec _ ..) canonical [hcap] with u ⟨huc, -, hucells, huframe⟩
    wram_simp [htot] at huc hucells huframe ⊢
    change u.regs Chunks.count = C (v cursor) ⌈/⌉ Q at huc
    wram_exec [advance, huc, hwr, hhp, hstep, hCcap]
    refine ⟨by wram_simp [htot]; omega, by wram_simp [hnext], by wram_simp [hnext]; omega, ?_, ?_⟩
    · intro r hr k hkr
      wram_simp at hr ⊢
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrlt
      · rw [huc] at hucells
        simpa only [b, Q, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm,
          Nat.add_comm (v cursor * (2 * N)) _, Nat.mul_left_comm, Nat.mul_assoc] using hucells k hkr
      · have hbnd : P r + C r ⌈/⌉ Q ≤ P (v cursor) :=
          (before_succ C Q r).symm.trans_le (before_mono C Q hrlt)
        rw [huc] at huframe
        rw [huframe _ (by omega), huframe _ (by omega), huframe _ (by omega)]
        exact hcells r hrlt k hkr
    · intro a ha
      wram_simp [hnext] at ha ⊢
      rw [huc] at huframe
      rw [huframe _ (by omega), hframe _ (by omega)]
  case post =>
    rintro v m ⟨hk, hwr, hhp, hcells, hframe⟩
    have hdone : v cursor = p := by omega
    rw [hdone] at hwr hhp hframe
    refine ⟨by simp [List.sum_replicate]; dsimp only [N]; nlinarith only [], hwr, by omega,
      fun i hi hi' => by
        have h : body.Preserves i ∧ i ≠ one ∧ i ≠ three ∧ i ≠ cursor ∧ i ≠ written ∧ i ≠ heap ∧
            i ≠ stride := by revert i hi hi'; decide
        rw [Data.havoc_regs_of_preserves h.1]
        wram_simp [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2],
      by simpa only [hdone] using hcells, by simpa only [hwr] using hframe⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.ChunkCatalogue

end
