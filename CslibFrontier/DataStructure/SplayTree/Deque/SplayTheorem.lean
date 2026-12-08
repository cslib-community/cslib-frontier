/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Deque.Lifetime
public import CslibFrontier.DataStructure.SplayTree.Deque.SplayExecution
import CslibFrontier.DataStructure.SplayTree.Deque.DateColumns
import Mathlib.Data.Finset.Sort

/-!
# Linear full-deque bounds for bottom-up splay trees

This module compiles any legal deque sequence on a bottom-up splay tree (via
`SplayTree.splayMin`/`SplayTree.splayMax`-based `dequeCost` and `dequeRotations`) into a certified
`Geometry.MarkedRow` trace avoiding `pattern24315`, and proves uniform
`O(t.numNodes + ops.length)` linear bounds for both search-path cost and rotations.

Adapted from [Zhou2026DynamicallySuboptimal]:
https://github.com/orbitingflea/dynamically-suboptimal/blob/cec89367d5137bf8334b522171bdb377db2ac8cf/DynamicallySuboptimal/Abstract.lean
(definitions at lines 24–66 and 232–305, theorems `Abstract.splay_deque_linear` at lines 444–447
and `Abstract.splay_deque_rotations_linear` at lines 449–452; bridged directly to
`SplayTree.splayMin`/`SplayTree.splayMax` and extended with keyed variants on any `BinaryTree α`,
where pushes insert `KeyedOp.key`, pops ignore `KeyedOp.key` and pop the tree endpoint, and the
guard `Legal t.numNodes (ops.map KeyedOp.op)` is the shape-only legality domain rather than
`KeyedOp.Allowed`).

## Main results

* `Cslib.DataStructure.SplayTree.Deque.exists_splay_dequeCost_linear`: there is a uniform
  constant `C` such that for any initial shape `t : BinaryTree Unit` and any legal `ops`,
  `dequeCost t ops ≤ C * (t.numNodes + ops.length)`.
* `Cslib.DataStructure.SplayTree.Deque.exists_splay_dequeRotations_linear`: uniform linear bound
  for `dequeRotations t ops` (defined via `SplayTree.splayMin` and `SplayTree.splayMax`).
* `Cslib.DataStructure.SplayTree.Deque.exists_keyed_splay_dequeCost_linear`,
  `Cslib.DataStructure.SplayTree.Deque.exists_keyed_splay_dequeRotations_linear`: keyed versions
  on any `t : BinaryTree α` under shape legality `Legal t.numNodes (ops.map KeyedOp.op)` (pops
  act directly on the tree endpoint and ignore `KeyedOp.key`).
-/

public section

namespace Cslib.DataStructure.SplayTree.Deque

open Cslib.DataStructure.SplayTree.Geometry

private theorem records_for_labels {n : ℕ} (c : DateColumns n)
    {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs)
    (encodes : ∀ r ∈ rs, Nonempty (c.RowEncoding r))
    (t : ℕ) (u : BinaryTree (Entry ℤ)) (past : History n)
    (hkeys : OnKeys u s) (hv : Valid u) (ho : Older t u) (hb : HistoryBelow past t)
    (hg : c.Agrees past t rs.length u) :
    ∃ records : List (MarkedRow n),
      MarkedRow.Certified past t (potential u) records ∧
      (records.map fun r => c.address r.request) = rs.map LifetimeRow.raw ∧
      (records.map fun r => r.marks.card).sum =
        ((stampedRun t u (rs.map LifetimeRow.cmd)).map fun v => v.path.length).sum := by
  induction h generalizing t u past with
  | nil => exact ⟨[], trivial, rfl, by simp⟩
  | @cons r tail hd ht ih =>
    obtain ⟨E⟩ := encodes r (by simp)
    let v := stampedStep r.op r.key t u
    let m := E.record v.path
    have step := stampedStep_local r tail.length t u hd hkeys hv ho
    have hcard : m.marks.card = v.path.length := E.marks_card _ step.nodup step.live
    have next := E.agrees_next hg hb hd v.path step.live step.request
      (fun e he => hkeys.mem_iff.mpr ⟨e, he, rfl⟩) (fun _ => step.afterKeys.mem_iff) step.survivor
    obtain ⟨rs, hcert, haddr, hsum⟩ := ih
      (fun q hq => encodes q (List.mem_cons_of_mem _ hq))
      (t + 1) v.tree (addRow past m.marks t) step.afterKeys step.valid step.older
      (addRow_historyBelow_succ hb) next
    refine ⟨m :: rs, ?_, ?_, ?_⟩
    · have record (x : Fin n) (hx : x ∈ m.marks) (hne : x ≠ m.request) :
          WeakPreviousRecord past m.request x t ∧
            (0 < colHeightBelow past x t → x ∉ m.charged →
              StrictPreviousRecord past m.request x t) := by
        obtain ⟨e, he, hek, ha, heq⟩ := E.marked_nonrequest hx hne step.live
        obtain ⟨heu, dom⟩ := step.dominates _ he hek
        have H := c.visible_of_dominates hg E.request_key ha heu hne
          (hd.bounds _ (Finset.mem_insert_self ..)) (hd.bounds _ (step.live _ he)) dom
        refine ⟨H.1, fun hp hn => H.2 hp (Bool.eq_false_iff.mpr ?_)⟩
        intro flag
        exact hn (heq ▸ E.charged_of_eligible he flag)
      refine ⟨fun x hx hn => (record x hx hn).1, fun x hx hn => (record x hx hn).2,
        potential v.tree, ?_, hcert⟩
      have hch := E.charged_card_le v.path
      rw [← length_filter_eligible] at hch
      exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hch _)).trans (hcard ▸ step.balance)
    · simpa only [List.map_cons, haddr, List.cons.injEq, and_true, m,
        DateColumns.RowEncoding.record] using E.request_address
    · simp only [List.map_cons, List.sum_cons, LifetimeRow.cmd, stampedRun_cons]
      exact congrArg₂ (· + ·) hcard hsum

private theorem full_drain_bound {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs)
    (t : BinaryTree Unit) (ht : s.card = t.numNodes) :
    ∃ records : List (MarkedRow rs.length), MarkedRow.Certified ∅ 1 0 records ∧
      records.map MarkedRow.request = h.accesses ∧
      (records.map fun r => r.marks.card).sum = cost t (rs.map LifetimeRow.op) := by
  classical
  obtain ⟨u, hshape, hlist, hv, ho, hphi⟩ := exists_initial t (s.sort (· ≤ ·)) (by simpa using ht)
  have hk : OnKeys u s := by
    refine ⟨?_, ?_⟩ <;> rw [hlist]
    · exact s.sortedLT_sort.pairwise
    · simp
  have henc (r : LifetimeRow) (hr : r ∈ rs) : Nonempty (h.dateColumns.RowEncoding r) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact ⟨h.rowEncoding ⟨i, hi⟩⟩
  obtain ⟨rows, hc, ha, hcost⟩ := records_for_labels h.dateColumns h henc 1 u ∅ hk hv ho
    (historyBelow_empty _ _)
    (h.dateColumns.agrees_empty _ _ _ (fun e he => by have := ho e he; omega))
  refine ⟨rows, hphi ▸ hc, ?_, ?_⟩
  · apply List.map_injective_iff.mpr h.dateColumns.ordered.injective
    rw [List.map_map]
    change rows.map (fun r => h.dateColumns.address r.request) = _
    rw [ha]
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_map]
    rw [Labeled.getElem_accesses]
    exact (h.book_request ⟨i, by simpa using hi⟩).symm
  · rw [hcost, stampedRun_cost, hshape, List.map_map]
    rfl

/-- From any initial tree shape, all legal push/pop sequences at either end take linear total
search-path cost under `SplayTree.splayMin`/`SplayTree.splayMax`. -/
theorem exists_splay_dequeCost_linear :
    ∃ C : ℕ, ∀ (t : BinaryTree Unit) (ops : List DequeOp), Legal t.numNodes ops →
      dequeCost t ops ≤ C * (t.numNodes + ops.length) := by
  obtain ⟨C, hC⟩ := MarkedRow.exists_linear_cost 5
  refine ⟨2 * C, fun t ops hlegal => ?_⟩
  obtain ⟨s, rs, h, hcard, hops⟩ := exists_labeled_drain hlegal
  obtain ⟨rows, hcert, hraw, hcost⟩ := full_drain_bound h t hcard
  have hlen : rows.length = rs.length := by simpa using congrArg List.length hraw
  have hreqLen : (rows.map MarkedRow.request).length = rs.length := by rw [hraw, h.length_accesses]
  have hbound := hC pattern24315 rows hcert hreqLen (hraw ▸ h.avoids24315)
  rw [hcost, hops, hlen] at hbound
  have hlen' : rs.length = (drain t.numNodes ops).length := by simpa using congrArg List.length hops
  rw [hlen', length_drain hlegal] at hbound
  have hpush : pushCount ops ≤ ops.length := List.countP_le_length
  rw [dequeCost_eq_cost]
  calc
    cost t ops ≤ cost t (drain t.numNodes ops) := cost_append_le _ _ _
    _ ≤ C * (t.numNodes + 2 * pushCount ops) := hbound
    _ ≤ C * (2 * (t.numNodes + ops.length)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * C * (t.numNodes + ops.length) := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]

/-- From any initial tree shape, all legal push/pop sequences at either end take linear total
edge rotations under `SplayTree.splayMin`/`SplayTree.splayMax`. -/
theorem exists_splay_dequeRotations_linear :
    ∃ C : ℕ, ∀ (t : BinaryTree Unit) (ops : List DequeOp), Legal t.numNodes ops →
      dequeRotations t ops ≤ C * (t.numNodes + ops.length) := by
  obtain ⟨C, hC⟩ := exists_splay_dequeCost_linear
  refine ⟨C, fun t ops h => ?_⟩
  rw [dequeRotations_eq_rotations]
  exact (rotations_le_cost t ops).trans (by simpa only [dequeCost_eq_cost] using hC t ops h)

private theorem numNodes_shape {α : Type*} (t : BinaryTree α) :
    (shape t).numNodes = t.numNodes := by
  induction t with
  | nil => rfl
  | node _ l r ihl ihr => exact congrArg (· + 1) (congrArg₂ (· + ·) ihl ihr)

/-- Keyed linear search-path cost bound for `SplayTree.splayMin`/`SplayTree.splayMax` deque
execution on any `t : BinaryTree α` whose projected operation word satisfies shape legality
`Legal t.numNodes (ops.map KeyedOp.op)` (strictly weaker than `KeyedOp.Allowed`: pushes insert
`KeyedOp.key`, while pops ignore `KeyedOp.key` and pop the tree's minimum or maximum node). -/
theorem exists_keyed_splay_dequeCost_linear :
    ∃ C : ℕ, ∀ {α : Type*} (t : BinaryTree α) (ops : List (KeyedOp α)),
      Legal t.numNodes (ops.map KeyedOp.op) →
      keyedDequeCost t ops ≤ C * (t.numNodes + ops.length) := by
  obtain ⟨C, hC⟩ := exists_splay_dequeCost_linear
  refine ⟨C, fun t ops hl => ?_⟩
  rw [keyedDequeCost_eq]
  have hshape := numNodes_shape t
  have hlegal : Legal (shape t).numNodes (ops.map KeyedOp.op) := hshape ▸ hl
  simpa only [hshape, List.length_map] using hC (shape t) (ops.map KeyedOp.op) hlegal

/-- Keyed linear rotation bound for `SplayTree.splayMin`/`SplayTree.splayMax` deque execution on
any `t : BinaryTree α` whose projected operation word satisfies shape legality
`Legal t.numNodes (ops.map KeyedOp.op)` (pushes insert `KeyedOp.key`, while pops ignore
`KeyedOp.key` and pop the tree's minimum or maximum node). -/
theorem exists_keyed_splay_dequeRotations_linear :
    ∃ C : ℕ, ∀ {α : Type*} (t : BinaryTree α) (ops : List (KeyedOp α)),
      Legal t.numNodes (ops.map KeyedOp.op) →
      keyedDequeRotations t ops ≤ C * (t.numNodes + ops.length) := by
  obtain ⟨C, hC⟩ := exists_splay_dequeRotations_linear
  refine ⟨C, fun t ops hl => ?_⟩
  rw [keyedDequeRotations_eq]
  have hshape := numNodes_shape t
  have hlegal : Legal (shape t).numNodes (ops.map KeyedOp.op) := hshape ▸ hl
  simpa only [hshape, List.length_map] using hC (shape t) (ops.map KeyedOp.op) hlegal

end Cslib.DataStructure.SplayTree.Deque
