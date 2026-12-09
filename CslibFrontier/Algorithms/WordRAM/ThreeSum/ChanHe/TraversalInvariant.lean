/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.ChanHe.FromNumbers
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalFrames
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalVisit
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame

/-!
# Concrete output readback, resource bounds, and worklist invariant

This module packages the pointer-table and packed-array readback (`StoredNodes`,
`OutputLayout`), the shared polynomial kernel envelope (`envelope`), uniform per-visit and
per-root charged instruction and allocation bounds (`visitTime`, `rootTime`,
`allocationSize`), the full worklist loop invariant (`Arena`, `Cursor`, `Cursor.Invariant`),
and the polylogarithmic overhead estimates at the Chan–He recursion fuel (`work_fuel_le`,
`visitTime_square_le`, `rootTime_fuel_square_le`).

## Main definitions

* `StoredNodes`, `OutputLayout`: pointer-table and packed-array readback below the frontier.
* `envelope`: shared polynomial bound covering both native kernel budgets.
* `visitTime`, `rootTime`, `allocationSize`: uniform charged time and allocation bounds.
* `Arena`, `Cursor`, `Cursor.Invariant`: fixed reservations and full loop-header invariant.

## Main results

* `StoredNodes.congr`, `StoredNodes.frame`, `StoredNodes.append`: output readback preservation
  and single-pointer table append.
* `modulus_budget_le_envelope`, `node_budget_le_envelope`: concrete kernel budgets under
  `envelope`.
* `visit_cost_le`, `allocation_le`: uniform per-node visit time and heap-advance bounds.
* `Cursor.Invariant.nonempty`, `Cursor.Invariant.finished`: loop guard and termination facts.
* `work_fuel_le`, `visitTime_square_le`, `rootTime_fuel_square_le`: polylogarithmic charged
  root overhead bounds.

These output invariants, resource estimates, and worklist invariant definitions are original.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM

section Output

/-! ### Exact memory output of native Chan–He traversal -/

open Cslib.Algorithms.ThreeSum.ChanHe

/-- The exact finite output table and its signed-encoded packed node arrays. -/
structure StoredNodes (U N table : ℕ) (ns : List (ℕ × Node)) (mem : ℕ → ℕ) : Prop where
  /-- The table contains exactly the native base pointers in emitted order. -/
  pointers : Block.HoldsList table (ns.map Prod.fst) mem
  /-- Every pointed-to word equals the existing mathematical packed array cell. -/
  cells : ∀ i : Fin ns.length, (Block.mk ns[i.val].1 (4 * N)).Realizes mem
    (fun u => Signed.encode (ns[i.val].2.oneArray U u.val))

/-- The live output regions lie below a frontier, independently of their stored values.
This bounds the table and payloads needed by later callers, not all temporary cells ever touched. -/
structure OutputLayout (N table frontier : ℕ) (ns : List (ℕ × Node)) : Prop where
  /-- The complete pointer table precedes the available workspace. -/
  table_end : table + ns.length ≤ frontier
  /-- Every emitted payload precedes the available workspace. -/
  payload_end : ∀ i : Fin ns.length, ns[i.val].1 + 4 * N ≤ frontier

/-- Empty traversal output imposes no pointed-to array obligations. -/
theorem storedNodes_nil (U N table : ℕ) (mem : ℕ → ℕ) : StoredNodes U N table [] mem :=
  ⟨Block.holdsList_nil table mem, fun i => Fin.elim0 i⟩

/-- Pointer-table and packed-array readback survive a frame on all their live cells. -/
theorem StoredNodes.congr {U N table : ℕ} {ns : List (ℕ × Node)} {before after : ℕ → ℕ}
    (h : StoredNodes U N table ns before)
    (ht : ∀ a, table ≤ a → a < table + ns.length → after a = before a)
    (hc : ∀ i : Fin ns.length, ∀ u < 4 * N,
      after (ns[i.val].1 + u) = before (ns[i.val].1 + u)) :
    StoredNodes U N table ns after := by
  refine ⟨h.pointers.frame (by simpa only [List.length_map] using ht), ?_⟩
  intro i u
  exact (hc i u.val u.isLt).trans (h.cells i u)

/-- Keeping the prefix below the live frontier retains every table entry and packed payload. -/
theorem StoredNodes.frame {U N table frontier : ℕ} {ns : List (ℕ × Node)}
    {before after : ℕ → ℕ} (h : StoredNodes U N table ns before)
    (hlayout : OutputLayout N table frontier ns)
    (hframe : ∀ a < frontier, after a = before a) : StoredNodes U N table ns after := by
  have ht := hlayout.table_end
  refine ⟨?_, fun i => ?_⟩
  · ram_keep h.pointers using hframe
  · have hp := hlayout.payload_end i
    ram_keep (h.cells i) using hframe

/-- Appending one native pointer preserves all packed readback. The stored pointer lies below
both the old arrays and the fresh array, so the actual store cannot overwrite array data. -/
theorem StoredNodes.append {U N table p : ℕ} {ν : Node} {ns : List (ℕ × Node)}
    {mem : ℕ → ℕ} (h : StoredNodes U N table ns mem)
    (hnew : (Block.mk p (4 * N)).Realizes mem (fun u => Signed.encode (ν.oneArray U u.val)))
    (hold : ∀ i : Fin ns.length, table + ns.length < ns[i.val].1)
    (hp : table + ns.length < p) :
    StoredNodes U N table (ns ++ [(p, ν)]) (Function.update mem (table + ns.length) p) := by
  refine ⟨?_, ?_⟩
  · simpa only [List.map_append, List.map_singleton, List.length_map] using
      h.pointers.append_one p
  · rintro ⟨i, hi⟩
    by_cases hlt : i < ns.length
    · rw [List.getElem_append_left hlt]
      exact (h.cells ⟨i, hlt⟩).update_of_not_owns (fun ha => (hold ⟨i, hlt⟩).not_ge ha.1) p
    · obtain rfl : i = ns.length :=
        le_antisymm (Nat.le_of_lt_succ (by simpa using hi)) (not_lt.mp hlt)
      intro u
      change Function.update mem (table + ns.length) p
          ((ns ++ [(p, ν)])[ns.length].1 + u.val) =
        Signed.encode ((ns ++ [(p, ν)])[ns.length].2.oneArray U u.val)
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
      rw [Function.update_of_ne (by omega)]
      exact hnew u

end Output

/-! ### Shared polynomial envelope for native traversal calls -/

/-- One fixed polynomial in the heap, list, candidate, label, magnitude and output-size bounds. -/
def envelope (H n m Λ U N : ℕ) : ℕ :=
  65536 * (H + n + m ^ 2 + Λ + m + U + N + 100) ^ 4

/-- The common envelope covers each size parameter and every smaller native word. -/
theorem envelope_ge_sum (H n m Λ U N : ℕ) :
    H + n + m ^ 2 + Λ + m + U + N + 100 ≤ envelope H n m Λ U N := by
  have h := Nat.le_self_pow (by decide : 4 ≠ 0)
    (H + n + m ^ 2 + Λ + m + U + N + 100)
  dsimp only [envelope]
  omega

private theorem square_le_fourth {S : ℕ} (hS : 1 ≤ S) : S ^ 2 ≤ S ^ 4 := by
  have hsq : 1 ≤ S ^ 2 := Nat.one_le_pow _ _ hS
  calc S ^ 2 ≤ S ^ 2 * S ^ 2 := Nat.le_mul_of_pos_right _ hsq
    _ = S ^ 4 := by ring

private theorem cube_le_fourth {S : ℕ} (hS : 1 ≤ S) : S ^ 3 ≤ S ^ 4 := by
  calc S ^ 3 ≤ S ^ 3 * S := Nat.le_mul_of_pos_right _ hS
    _ = S ^ 4 := by ring

/-- The exact selector envelope, including all copied source pointers and histogram addresses,
is bounded by one polynomial in the runtime size bounds. -/
theorem modulus_budget_le_envelope (x : Data 128) (H n m Λ U N : ℕ)
    (hheap : x.regs heap ≤ H)
    (hsrc : ∀ j, x.regs (arraySource j) + x.regs (arrayLength j) ≤ H)
    (hlen : ∀ j, x.regs (arrayLength j) ≤ n)
    (hm : x.regs limit ≤ m) (hΛ : x.regs digits ≤ Λ)
    (hcard : x.regs primeCount ≤ m) (hbitmap : x.regs bitmap ≤ H) :
    Modulus.budget ((modulusState x).comap kernel) ≤ envelope H n m Λ U N := by
  let S := H + n + m ^ 2 + Λ + m + U + N + 100
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hline : 7 * H + 3 * n + m ^ 2 + m + 100 ≤ 7 * S := by dsimp [S]; omega
  have ha : 3 * n + 1 ≤ 3 * S := by dsimp [S]; omega
  have hb : 3 * Λ + m + 1 ≤ 3 * S := by dsimp [S]; omega
  have hprod : (3 * n + 1) ^ 2 * (3 * Λ + m + 1) ≤ 27 * S ^ 3 := by
    calc (3 * n + 1) ^ 2 * (3 * Λ + m + 1)
        ≤ (3 * S) ^ 2 * (3 * S) := Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hb
      _ = 27 * S ^ 3 := by ring
  have hns : x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6) ≤ 3 * n := by
    have h₀ : x.regs (slot 2) ≤ n := hlen 0
    have h₁ : x.regs (slot 4) ≤ n := hlen 1
    have h₂ : x.regs (slot 6) ≤ n := hlen 2
    omega
  have hss : x.regs (slot 1) + x.regs (slot 3) + x.regs (slot 5) ≤ 3 * H := by
    have h₀ : x.regs (slot 1) + x.regs (slot 2) ≤ H := hsrc 0
    have h₁ : x.regs (slot 3) + x.regs (slot 4) ≤ H := hsrc 1
    have h₂ : x.regs (slot 5) + x.regs (slot 6) ≤ H := hsrc 2
    omega
  have hbudget : Modulus.budget ((modulusState x).comap kernel) ≤
      7 * H + 3 * n + (3 * n + 1) ^ 2 * (3 * Λ + m + 1) + m ^ 2 + m + 100 := by
    change x.regs heap + x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6) +
      x.regs heap + x.regs bitmap + x.regs (slot 1) + x.regs (slot 3) + x.regs (slot 5) +
      (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6) + 1) ^ 2 *
        (3 * x.regs digits + x.regs primeCount + 1) + x.regs limit ^ 2 + x.regs limit + 100 ≤ _
    have hp := Nat.mul_le_mul
      (Nat.pow_le_pow_left (Nat.add_le_add_right hns 1) 2)
      (show 3 * x.regs digits + x.regs primeCount + 1 ≤ 3 * Λ + m + 1 by omega)
    have hsq := Nat.pow_le_pow_left hm 2
    omega
  have hsf : S ≤ S ^ 4 := Nat.le_self_pow (by decide) S
  have hcf := cube_le_fourth hS
  change _ ≤ 65536 * S ^ 4
  omega

/-- The node layout, including every allocated output/scratch cell and tag value, is covered
uniformly for every selected product at most `m²`. -/
theorem node_budget_le_envelope (x : Data 128) (H n m Λ U N M : ℕ)
    (hheap : x.regs heap ≤ H) (hlen : ∀ j, x.regs (arrayLength j) ≤ n)
    (hM : M ≤ m ^ 2) (hU : x.regs magnitude ≤ U) (hN : x.regs groups ≤ N) :
    (recordLayout x M).budget ≤ envelope H n m Λ U N := by
  let S := H + n + m ^ 2 + Λ + m + U + N + 100
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hns : (recordLayout x M).total ≤ 3 * n := by
    change x.regs (arrayLength 0) + x.regs (arrayLength 1) + x.regs (arrayLength 2) ≤ 3 * n
    linarith [hlen 0, hlen 1, hlen 2]
  have hinner : (recordLayout x M).base + (recordLayout x M).total + M +
      (recordLayout x M).N + (recordLayout x M).U + 1 ≤ 3 * S := by
    change x.regs heap + (recordLayout x M).total + M + x.regs groups +
      x.regs magnitude + 1 ≤ 3 * S
    dsimp only [S]; omega
  calc (recordLayout x M).budget
      ≤ 4096 * (3 * S) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hinner 2)
    _ = 36864 * S ^ 2 := by ring
    _ ≤ 65536 * S ^ 4 := by have := square_le_fourth hS; omega

/-! ### Charged bounds for the native Chan–He worklist -/

/-- Both searches, the actual node program, argument delivery and the output-table store. -/
def visitTime (n m N : ℕ) : ℕ :=
  2 * (m + 1) * (102 * n + 15 * m ^ 2 + 102) +
    300 * n + 15 * m ^ 2 + 15 * m + 12 * N + 386

/-- Root setup and every possible transition, including empty and zero-fuel entries. -/
def rootTime (f n m N : ℕ) : ℕ := 70 + Math.work f * (visitTime n m N + 316)

/-- Three heavy count cells, three heavy buffers, four packed blocks, scratch and histogram. -/
def allocationSize (n m N : ℕ) : ℕ := 3 + 6 * n + 4 * N + m ^ 2

/-- The exact charged cost from the complete native visit is uniformly bounded. -/
theorem visit_cost_le (x : Data 128) (n m N M : ℕ)
    (hlen : ∀ j, x.regs (arrayLength j) ≤ n) (hm : x.regs limit ≤ m)
    (hN : x.regs groups ≤ N) (hM : M ≤ m ^ 2) :
    Modulus.cost ((modulusState x).comap kernel) +
      66 * (recordLayout x M).total + 15 * M + 12 * x.regs groups + 277 ≤
        visitTime n m N := by
  have h₀ : x.regs (slot 2) ≤ n := hlen 0
  have h₁ : x.regs (slot 4) ≤ n := hlen 1
  have h₂ : x.regs (slot 6) ≤ n := hlen 2
  have hp := Nat.mul_le_mul (Nat.add_le_add_right hm 1)
    (show 34 * (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) +
        15 * x.regs limit ^ 2 + 102 ≤ 102 * n + 15 * m ^ 2 + 102 by
      have := Nat.pow_le_pow_left hm 2
      omega)
  change 2 * ((x.regs limit + 1) *
      (34 * (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) +
        15 * x.regs limit ^ 2 + 102) + 9) +
      34 * (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) +
      15 * x.regs limit + 91 +
      66 * (x.regs (slot 2) + x.regs (slot 4) + x.regs (slot 6)) +
      15 * M + 12 * x.regs groups + 277 ≤ _
  dsimp only [visitTime]
  rw [Nat.mul_assoc]; omega

/-- The actual next heap pointer advances by at most the uniform per-node allocation. -/
theorem allocation_le (x : Data 128) (n m N M : ℕ)
    (hlen : ∀ j, x.regs (arrayLength j) ≤ n) (hN : x.regs groups ≤ N)
    (hM : M ≤ m ^ 2) :
    (recordLayout x M).endpoint ≤ x.regs heap + allocationSize n m N := by
  have h₀ : x.regs (slot 2) ≤ n := hlen 0
  have h₁ : x.regs (slot 4) ≤ n := hlen 1
  have h₂ : x.regs (slot 6) ≤ n := hlen 2
  rw [recordLayout_endpoint]
  dsimp only [allocationSize]; omega

section Invariant

open Cslib.Algorithms.ThreeSum.ChanHe (Node)

/-! ### Concrete worklist invariant for the native Chan–He traversal -/

/-- Fixed parameters and concrete memory reservations of a complete native root traversal. -/
structure Arena where
  /-- Maximum column cardinality. -/
  n : ℕ
  /-- Candidate-prime bound. -/
  m : ℕ
  /-- Label-bit parameter. -/
  Λ : ℕ
  /-- Node input magnitude. -/
  U : ℕ
  /-- Common number of four-cell packed groups. -/
  N : ℕ
  /-- Root recursion fuel. -/
  fuel : ℕ
  /-- Prime bitmap base. -/
  primes : ℕ
  /-- Reserved native word-stack base. -/
  stack : ℕ
  /-- Reserved native word-stack capacity. -/
  capacity : ℕ
  /-- Unsigned output-pointer table base. -/
  table : ℕ
  /-- Reserved output-pointer table capacity. -/
  outputCapacity : ℕ
  /-- First address permitted for allocated heavy and packed arrays. -/
  floor : ℕ
  /-- Final upper bound on the fresh heap pointer. -/
  ceiling : ℕ
  /-- Protected original memory below the stack, including the complete frontend forest. -/
  retained : ℕ → ℕ

/-- Persistent caller registers, including actual zero and one used by native branches. -/
def Arena.Controls (a : Arena) (x : Data 128) : Prop :=
  x.regs limit = a.m ∧ x.regs digits = a.Λ ∧ x.regs magnitude = a.U ∧
    x.regs groups = a.N ∧ x.regs bitmap = a.primes ∧
    x.regs primeCount = (Nat.primesLE a.m).card ∧ x.regs outputs = a.table ∧
    x.regs stackBase = a.stack ∧ x.regs stackCapacity = a.capacity ∧
    x.regs zero = 0 ∧ x.regs one = 1

/-- Exact register preservation transfers all persistent caller parameters. The heap and
accumulated count are deliberately absent from this fixed register set. -/
theorem Arena.Controls.congr {a : Arena} {x y : Data 128} (h : a.Controls x)
    (hp : ∀ i : Fin 128, i.val ∈ [71, 72, 73, 74, 75, 76, 78, 80, 81, 82, 83] →
      y.regs i = x.regs i) : a.Controls y := by
  rcases h with ⟨hm, hΛ, hU, hN, hb, hc, ht, hs, hcap, hz, ho⟩
  exact ⟨by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame⟩

/-- Preserving registers `71`–`95` preserves all persistent caller parameters. -/
theorem Arena.Controls.of_regs_71_96 {a : Arena} {x y : Data 128} (h : a.Controls x)
    (hr : ∀ i : Fin 128, 71 ≤ i.val → i.val < 96 → y.regs i = x.regs i) : a.Controls y :=
  h.congr fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    exact hr i (by omega) (by omega)

/-- Concrete non-overlap and capacity obligations for the reserved native layout. -/
def Arena.Separated (a : Arena) : Prop :=
  a.primes + a.m < a.stack ∧ a.stack + a.capacity ≤ a.table ∧
    a.table + a.outputCapacity ≤ a.floor ∧ 7 * (2 * a.fuel + 1) ≤ a.capacity

/-- The reserved stack fits inside the gap between `a.stack` and `a.floor`. -/
theorem Arena.Separated.capacity_le_gap {a : Arena} (ha : a.Separated) :
    a.capacity ≤ a.floor - a.stack :=
  Nat.le_sub_of_add_le' (ha.2.1.trans ((Nat.le_add_right _ _).trans ha.2.2.1))

/-- A single signed envelope covers both actual native kernels at every worklist transition. -/
def Arena.Ready (a : Arena) (w : ℕ) : Prop :=
  2 ≤ a.m ∧ 2 * a.m ^ 2 ≤ a.N ∧
    GenericRAM.Signed.Fits w ((envelope a.ceiling a.n a.m a.Λ a.U a.N : ℕ) : ℤ)

/-- The actual native bitmap is retained below the reserved stack. -/
def Arena.Bitmap (a : Arena) (mem : ℕ → ℕ) : Prop :=
  ∀ q ≤ a.m, mem (a.primes + q) = if q.Prime then 1 else 0

/-- Proof state of the actual stack loop; no part of this structure is evaluated by the program. -/
structure Cursor where
  /-- Top-first pending entries. -/
  pending : List Entry
  /-- Packed base pointers and their existing mathematical nodes in emitted order. -/
  emitted : List (ℕ × Node)

/-- Remaining transitions include empty entries and zero-fuel leaves. -/
def Cursor.work (s : Cursor) : ℕ := Math.potential (s.pending.map Entry.task)

/-- Full readback and allocation invariant at the actual native loop header. -/
structure Cursor.Invariant (a : Arena) (w : ℕ) (target : List Node)
    (s : Cursor) (x : Data 128) : Prop where
  /-- All actual native words fit. -/
  bounded : x.Bounded (w + 2)
  /-- Persistent caller parameters have not changed. -/
  controls : a.Controls x
  /-- The actual bitmap still represents all candidate primes. -/
  bitmap : a.Bitmap x.mem
  /-- The actual word stack represents exactly the pending entries. -/
  stack : WordStack.Rep (w + 2) a.stack a.capacity
    (s.pending.flatMap Entry.words) (x.comap registers)
  /-- The existing finite depth invariant bounds pending entries. -/
  depth : Math.Bounded a.fuel (s.pending.map Entry.task)
  /-- Every pending entry retains its duplicate-free existing admissibility promise. -/
  valid : ∀ e ∈ s.pending, e.Valid a.n a.U
  /-- Every pending array has exact signed-encoded native readback. -/
  stored : ∀ e ∈ s.pending, e.Stored x.mem
  /-- Pending arrays avoid the entire reserved stack and output-table gap. -/
  around : ∀ e ∈ s.pending, e.Around a.stack (a.floor - a.stack)
  /-- Every pending array lies below the current fresh allocation. -/
  ends : ∀ e ∈ s.pending, ∀ j, e.source j + (e.data j).length ≤ x.regs heap
  /-- The fresh heap never enters the reserved table or stack. -/
  floor : a.floor ≤ x.regs heap
  /-- Remaining work reserves enough space for every later allocation. -/
  heapBudget : x.regs heap + s.work * allocationSize a.n a.m a.N ≤ a.ceiling
  /-- The accumulated native count equals the actual emitted sequence length. -/
  count : x.regs outputCount = s.emitted.length
  /-- Remaining work reserves enough output-table cells. -/
  tableBudget : s.emitted.length + s.work ≤ a.outputCapacity
  /-- Every emitted pointer and every packed cell has exact existing-node readback. -/
  output : StoredNodes a.U a.N a.table s.emitted x.mem
  /-- Retained packed arrays lie above the reserved output table and below the fresh heap. -/
  outputBounds : ∀ i : Fin s.emitted.length,
    a.floor ≤ s.emitted[i.val].1 ∧ s.emitted[i.val].1 + 4 * a.N ≤ x.regs heap
  /-- The emitted prefix followed by the exact pending recursion is the target sequence. -/
  exactOutput : s.emitted.map Prod.snd ++
    Math.output (Nat.primesLE a.m) a.Λ (s.pending.map Entry.task) = target
  /-- Every original cell below the reserved stack remains available to subsequent roots. -/
  protectedMemory : ∀ p < a.stack, x.mem p = a.retained p

/-- A live loop has at least one pending entry, since each entry occupies seven actual words. -/
theorem Cursor.Invariant.nonempty {a : Arena} {w : ℕ} {target : List Node}
    {s : Cursor} {x : Data 128} (h : s.Invariant a w target x)
    (hc : (Cond.lt zero (registers WordStack.len)).Holds x) : s.pending ≠ [] := by
  intro he
  have hl := h.stack.length_eq
  simp only [he, List.flatMap_nil, List.length_nil, Data.comap_regs] at hl
  simp only [Cond.holds_lt, hl, h.controls.2.2.2.2.2.2.2.2.2.1, lt_self_iff_false] at hc

/-- A finished actual loop has emitted the complete target, with every array already read back. -/
theorem Cursor.Invariant.finished {a : Arena} {w : ℕ} {target : List Node}
    {s : Cursor} {x : Data 128} (h : s.Invariant a w target x)
    (hc : ¬(Cond.lt zero (registers WordStack.len)).Holds x) :
    s.pending = [] ∧ s.emitted.map Prod.snd = target := by
  have hz := h.controls.2.2.2.2.2.2.2.2.2.1
  have hl := h.stack.length_eq
  rw [length_serialized] at hl
  change ¬x.regs zero < x.regs (registers WordStack.len) at hc
  change x.regs (registers WordStack.len) = 7 * s.pending.length at hl
  have he : s.pending = [] := List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨he, ?_⟩
  simpa only [he, List.map_nil, Math.output, List.flatMap_nil, List.append_nil] using h.exactOutput

end Invariant

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

/-! ### Polylogarithmic traversal overhead on charged native instructions -/

open Cslib.Algorithms.ThreeSum.ChanHe (fuel three_pow_fuel_le)

/-- Full-tree work counts all native pops, not just emitted mathematical instances. -/
theorem work_fuel_le (n : ℕ) : Math.work (fuel n) ≤ 3 * (2 * Nat.log 2 n + 2) ^ 5 := by
  have he := pow_succ 3 (fuel n) ▸ Math.work_eq (fuel n)
  have hb := Nat.mul_le_mul_right 3 (three_pow_fuel_le n)
  omega

/-- The concrete `N=2m²` visit cost has the desired input-times-candidate and cubic terms. -/
theorem visitTime_square_le (n m : ℕ) :
    visitTime n m (2 * m ^ 2) ≤ 1024 * ((n + 1) * (m + 1) + (m + 1) ^ 3) := by
  dsimp only [visitTime]
  nlinarith

/-- The complete native root cost, including setup, all skipped calls and all stack/loop work,
has only a polylogarithmic factor beyond `card*m + m³`. -/
theorem rootTime_fuel_square_le (n card m : ℕ) :
    rootTime (fuel n) card m (2 * m ^ 2) ≤
      70 + 6144 * (2 * Nat.log 2 n + 2) ^ 5 *
        ((card + 1) * (m + 1) + (m + 1) ^ 3) := by
  let S := (card + 1) * (m + 1) + (m + 1) ^ 3
  have hp : 0 < S := by positivity
  have hvisit : visitTime card m (2 * m ^ 2) ≤ 1024 * S := visitTime_square_le card m
  have hcost : visitTime card m (2 * m ^ 2) + 316 ≤ 2048 * S := by omega
  calc rootTime (fuel n) card m (2 * m ^ 2)
      ≤ 70 + (3 * (2 * Nat.log 2 n + 2) ^ 5) * (2048 * S) :=
        Nat.add_le_add_left (Nat.mul_le_mul (work_fuel_le n) hcost) 70
    _ = 70 + 6144 * (2 * Nat.log 2 n + 2) ^ 5 *
        ((card + 1) * (m + 1) + (m + 1) ^ 3) := by dsimp only [S]; ring

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end
