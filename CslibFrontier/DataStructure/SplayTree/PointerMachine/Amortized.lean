/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.PointerMachine.Access
public import CslibFrontier.DataStructure.SplayTree.WorkingSet
public import CslibFrontier.DataStructure.SplayTree.BSTModel

/-!
# Amortized pointer-machine instruction bounds for splay access sequences

This module lifts the single-access correctness and instruction bound of
`Cslib.DataStructure.SplayTree.PointerMachine.splayAccess` across arbitrary access sequences
`xs : List M.Value` executed sequentially on the same pointer-machine heap.

Each access writes the next query key into data register `0`, resets `pc := 0` without modifying
the heap or root register `top`, and runs `(splayAccess lt).program` to halt. Summing concrete
instruction counts yields `totalTime ≤ 36 * splaySeqRotations + 21 * xs.length ≤ 57 * splaySeqCost`.
Combining this with Sleator and Tarjan's potential-method analysis in `AccessLemma`, `WorkingSet`,
and `BSTModel` establishes:

* **Balance Theorem** on the pointer machine: amortized `O(log n)` pointer-machine instructions per
  access over arbitrary sequences of present or absent keys ([SleatorTarjan1985b], Section 2,
  Theorem 1, p. 659);
* **Working Set Theorem** and **Static Optimality Theorem** in concrete pointer-machine
  instructions ([SleatorTarjan1985b], Section 2, Theorems 2 and 4, pp. 659–660);
* Exact simulation and constant-factor instruction-count domination by
  `Cslib.DataStructure.SplayTree.splayStrategy` in the abstract pointer-and-rotation BST model
  (`BSTModel`).

## Main definitions

* `AccessSeqExec`: concrete sequential multi-access execution of a pointer-machine program on a
  persistent heap.
* `SplaySeqResult`: named whole-sequence postcondition bundling `Represents`, `AddressesDistinct`,
  exact agreement with `SplayTree.splaySeq`, address preservation, zero allocation, client-register
  preservation, and heap-payload preservation.

## Main results

* `splayAccessSeq_correct`: multi-access pointer-machine correctness and exact instruction bounds
  `totalTime ≤ 36 * splaySeqRotations + 21 * xs.length` and `totalTime ≤ 57 * splaySeqCost`.
* `splayAccessSeq_amortized_balance`: amortized `O(log n)` pointer-machine instruction bound.
* `splayAccessSeq_amortized_working_set`: working-set pointer-machine instruction bound.
* `splayAccessSeq_amortized_static_optimality`: static-optimality pointer-machine instruction bound.
* `splayAccessSeq_le_splayStrategy`: constant-factor relation to `SplayTree.splayStrategy`'s
  `touchedCost` and `stepCost`.

## References

* [SleatorTarjan1985b] Daniel Dominic Sleator and Robert Endre Tarjan,
  *Self-Adjusting Binary Search Trees*, Journal of the ACM 32(3), Sections 2–3, pp. 654–665, 1985.
-/

public section

namespace Cslib.DataStructure.SplayTree.PointerMachine

open Cslib.PointerMachine
open Cslib.DataStructure.SearchTree.PointerMachine

variable {M : Model} {extra regs : ℕ}

/-- Concrete sequential execution of a halting pointer-machine program `code` across a list of
query keys `xs` on a persistent heap: each query `x` is placed in data register `0` with `pc = 0`,
`code` runs to halt in `t₁` instructions, and `total` sums the instruction counts of all
accesses. -/
inductive AccessSeqExec (code : List (Instr M (layout extra regs))) :
    List M.Value → State M (layout extra regs) → State M (layout extra regs) → ℕ → Prop
  | nil (s : State M (layout extra regs)) : AccessSeqExec code [] s s 0
  | cons {x : M.Value} {xs : List M.Value} {s s₁ s₂ : State M (layout extra regs)} {t₁ t₂ : ℕ}
      (head : Executes code { s.setData 0 x with pc := 0 } s₁ t₁)
      (tail : AccessSeqExec code xs s₁ s₂ t₂) :
      AccessSeqExec code (x :: xs) s s₂ (t₁ + t₂)

section Amortized

variable [LinearOrder M.Value]

/-- Whole-sequence functional, representation, and framing guarantees after running `splayAccess`
sequentially over `xs`. -/
structure SplaySeqResult (xs : List M.Value) (s t : State M (layout extra regs))
    (original result : BinaryTree (Label M extra)) : Prop where
  /-- Final tree is represented on the final heap with null external parent. -/
  rep : Represents t.heap none result
  /-- Final tree has distinct heap addresses. -/
  distinct : AddressesDistinct result
  /-- Forgetting addresses and payloads matches `SplayTree.splaySeq` identically. -/
  keys_eq : keys result = (SplayTree.splaySeq xs (keys original)).1
  /-- Node address footprint is unchanged across the sequence. -/
  addresses_eq : addresses result = addresses original
  /-- Global root register `top` (`ptr 1`) tracks the final root. -/
  root : t.ptr 1 = SearchTree.PointerMachine.root result
  /-- Zero heap nodes are allocated across the entire sequence. -/
  size : t.heap.length = s.heap.length
  /-- Every client scalar register (`i ≠ 0, 1`) is preserved across the entire sequence. -/
  clientData : ∀ i, i ≠ 0 → i ≠ 1 → t.data i = s.data i
  /-- Every key and extra payload field at every heap address is preserved across the sequence. -/
  payload : ∀ (a : ℕ) (f : Fin (extra + 1)),
    (t.heap[a]?).map (fun n => n.data f) = (s.heap[a]?).map (fun n => n.data f)

private theorem splaySeqRotations_cons (x : M.Value) (xs : List M.Value)
    (t : BinaryTree M.Value) :
    SplayTree.splaySeqRotations (x :: xs) t =
      (SplayTree.splay x t).rotations + SplayTree.splaySeqRotations xs (SplayTree.splay x t).tree :=
  rfl

/-- **Multi-access pointer-machine correctness and exact instruction bound**: executing
`(splayAccess lt).program` sequentially on `xs` matches `SplayTree.splaySeq` identically,
allocates zero records, preserves all payloads and client registers, and uses at most
`36 * splaySeqRotations + 21 * xs.length ≤ 57 * splaySeqCost` total pointer-machine instructions. -/
theorem splayAccessSeq_correct (lt : M.Test)
    (compare : ∀ a b, M.evalTest lt a b = decide (a < b))
    (xs : List M.Value) (s : State M (layout extra regs))
    (tree : BinaryTree (Label M extra))
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree) :
    ∃ t result totalTime,
      AccessSeqExec (splayAccess lt).program xs s t totalTime ∧
      totalTime ≤ 36 * SplayTree.splaySeqRotations xs (keys tree) + 21 * xs.length ∧
      totalTime ≤ 57 * SplayTree.splaySeqCost xs (keys tree) ∧
      SplaySeqResult xs s t tree result := by
  induction xs generalizing s tree with
  | nil =>
    exact ⟨s, tree, 0, .nil s, by simp [SplayTree.splaySeqRotations],
      by simp [SplayTree.splaySeqCost],
      ⟨rep, distinct, rfl, rfl, topReg, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩⟩
  | cons x xs ih =>
    let sIn : State M (layout extra regs) := { s.setData 0 x with pc := 0 }
    obtain ⟨s₁, tree₁, t₁, exec₁, hrot₁, hcost₁, res₁⟩ :=
      splayAccess_executes lt compare sIn tree rep distinct topReg rfl
    have hq : sIn.data 0 = x := by simp [sIn, State.setData]
    rw [hq] at hrot₁ hcost₁
    have hkeys₁ : keys tree₁ = (SplayTree.splay x (keys tree)).tree := hq ▸ res₁.keys_eq
    obtain ⟨t, result, t₂, seq₂, hrot₂, hcost₂, res₂⟩ :=
      ih s₁ tree₁ res₁.rep res₁.distinct res₁.root
    rw [hkeys₁] at hrot₂ hcost₂
    refine ⟨t, result, t₁ + t₂, .cons exec₁ seq₂, ?_, ?_, ?_⟩
    · rw [splaySeqRotations_cons, List.length_cons]
      omega
    · rw [SplayTree.splaySeqCost_cons]
      omega
    · refine ⟨res₂.rep, res₂.distinct, ?_, res₂.addresses_eq.trans res₁.addresses_eq, res₂.root,
        res₂.size.trans res₁.size, fun i h0 h1 => ?_, fun a f => (res₂.payload a f).trans
          (res₁.payload a f)⟩
      · simpa only [SplayTree.splaySeq, hkeys₁] using res₂.keys_eq
      · exact (res₂.clientData i h0 h1).trans ((res₁.data i h1).trans (by
          simp [sIn, State.setData, h0]))

/-- **Balance Theorem on the Pointer Machine** ([SleatorTarjan1985b], Section 2, Theorem 1,
p. 659): on any nonempty `Ordered` linked tree of `n = (elements (keys tree)).card` keys and any
access sequence `xs` of `m = xs.length` keys (present or absent), `(splayAccess lt).program`
serves `xs` in at most `57 * ((3m + n) log₂ n + m)` total pointer-machine instructions — amortized
`O(log n)` concrete pointer-machine instructions per access. -/
theorem splayAccessSeq_amortized_balance (lt : M.Test)
    (compare : ∀ a b, M.evalTest lt a b = decide (a < b))
    (xs : List M.Value) (s : State M (layout extra regs))
    (tree : BinaryTree (Label M extra))
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree)) (hne : tree ≠ .nil) :
    ∃ t result totalTime,
      AccessSeqExec (splayAccess lt).program xs s t totalTime ∧
      (totalTime : ℝ) ≤ 57 * ((3 * (xs.length : ℝ) + (SearchTree.elements (keys tree)).card) *
        Real.logb 2 (SearchTree.elements (keys tree)).card + xs.length) ∧
      SplaySeqResult xs s t tree result := by
  obtain ⟨t, result, totalTime, hseq, -, hcost, hres⟩ :=
    splayAccessSeq_correct lt compare xs s tree rep distinct topReg
  have hne' : keys tree ≠ .nil := by cases tree <;> simp_all [keys, BinaryTree.map]
  have hbal := SplayTree.splaySeqCost_le_balance xs hord hne'
  have hcast : (totalTime : ℝ) ≤ 57 * (SplayTree.splaySeqCost xs (keys tree) : ℝ) := by
    exact_mod_cast hcost
  exact ⟨t, result, totalTime, hseq, by linarith, hres⟩

/-- **Working Set Theorem on the Pointer Machine** ([SleatorTarjan1985b], Section 2, Theorem 4,
pp. 659–660): for any `Ordered` linked tree and sequence `xs` of accesses to present keys,
`(splayAccess lt).program` serves `xs` in at most
`57 * (4m + 6 ∑ⱼ log₂(t(j) + 1) + n (1 + 2 log₂ n))` concrete pointer-machine instructions. -/
theorem splayAccessSeq_amortized_working_set (lt : M.Test)
    (compare : ∀ a b, M.evalTest lt a b = decide (a < b))
    (xs : List M.Value) (s : State M (layout extra regs))
    (tree : BinaryTree (Label M extra))
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree))
    (hxs : ∀ x ∈ xs, x ∈ SearchTree.elements (keys tree)) :
    ∃ t result totalTime,
      AccessSeqExec (splayAccess lt).program xs s t totalTime ∧
      (totalTime : ℝ) ≤ 57 * (4 * (xs.length : ℝ) +
        6 * ((SplayTree.workingSetNumbers xs).map fun k : ℕ => Real.logb 2 ((k : ℝ) + 1)).sum +
        (SearchTree.elements (keys tree)).card *
          (1 + 2 * Real.logb 2 (SearchTree.elements (keys tree)).card)) ∧
      SplaySeqResult xs s t tree result := by
  obtain ⟨t, result, totalTime, hseq, -, hcost, hres⟩ :=
    splayAccessSeq_correct lt compare xs s tree rep distinct topReg
  have hws := SplayTree.splaySeqCost_le_working_set xs hord hxs
  have hcast : (totalTime : ℝ) ≤ 57 * (SplayTree.splaySeqCost xs (keys tree) : ℝ) := by
    exact_mod_cast hcost
  exact ⟨t, result, totalTime, hseq, by linarith, hres⟩

/-- **Static Optimality Theorem on the Pointer Machine** ([SleatorTarjan1985b], Section 2,
Theorem 2, p. 659): for any `Ordered` linked tree and sequence `xs` accessing every stored key at
least once, `(splayAccess lt).program` serves `xs` in at most
`57 * (m + 4 ∑ y ∈ t, q(y) log₂(m / q(y)))` concrete pointer-machine instructions. -/
theorem splayAccessSeq_amortized_static_optimality (lt : M.Test)
    (compare : ∀ a b, M.evalTest lt a b = decide (a < b))
    (xs : List M.Value) (s : State M (layout extra regs))
    (tree : BinaryTree (Label M extra))
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree))
    (hxs : ∀ x ∈ xs, x ∈ SearchTree.elements (keys tree))
    (hq : ∀ y ∈ SearchTree.elements (keys tree), 1 ≤ xs.count y) :
    ∃ t result totalTime,
      AccessSeqExec (splayAccess lt).program xs s t totalTime ∧
      (totalTime : ℝ) ≤ 57 * ((xs.length : ℝ) +
        4 * ∑ y ∈ SearchTree.elements (keys tree),
          (xs.count y : ℝ) * Real.logb 2 ((xs.length : ℝ) / xs.count y)) ∧
      SplaySeqResult xs s t tree result := by
  obtain ⟨t, result, totalTime, hseq, -, hcost, hres⟩ :=
    splayAccessSeq_correct lt compare xs s tree rep distinct topReg
  have hso := SplayTree.splaySeqCost_le_static_optimality xs hord hxs hq
  have hcast : (totalTime : ℝ) ≤ 57 * (SplayTree.splaySeqCost xs (keys tree) : ℝ) := by
    exact_mod_cast hcost
  exact ⟨t, result, totalTime, hseq, by linarith, hres⟩

/-- **Connection to `SplayTree.BSTModel`**: for any `Ordered` linked tree and present access
sequence `xs`, the concrete pointer-machine execution produces the exact same final key tree as
`SplayTree.splayStrategy` and its total instruction count is at most `57` times both
`touchedCost` and `stepCost`. -/
theorem splayAccessSeq_le_splayStrategy (lt : M.Test)
    (compare : ∀ a b, M.evalTest lt a b = decide (a < b))
    (xs : List M.Value) (s : State M (layout extra regs))
    (tree : BinaryTree (Label M extra))
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree)
    (hord : SearchTree.Ordered (keys tree))
    (hxs : ∀ x ∈ xs, x ∈ SearchTree.elements (keys tree)) :
    ∃ t result totalTime,
      AccessSeqExec (splayAccess lt).program xs s t totalTime ∧
      keys result = (SplayTree.splayStrategy.execute hord hxs).finalTree ∧
      totalTime ≤ 57 * (SplayTree.splayStrategy.execute hord hxs).touchedCost ∧
      totalTime ≤ 57 * (SplayTree.splayStrategy.execute hord hxs).stepCost ∧
      SplaySeqResult xs s t tree result := by
  obtain ⟨t, result, totalTime, hseq, -, hcost, hres⟩ :=
    splayAccessSeq_correct lt compare xs s tree rep distinct topReg
  have hfin := SplayTree.splayStrategy_finalTree hord hxs
  have htouch := SplayTree.splaySeqCost_le_splayStrategy_touchedCost hord hxs
  have hstep := SplayTree.splaySeqCost_le_splayStrategy_stepCost hord hxs
  exact ⟨t, result, totalTime, hseq, hres.keys_eq.trans hfin.symm,
    hcost.trans (Nat.mul_le_mul_left 57 htouch),
    hcost.trans (Nat.mul_le_mul_left 57 hstep), hres⟩

end Amortized

end Cslib.DataStructure.SplayTree.PointerMachine
