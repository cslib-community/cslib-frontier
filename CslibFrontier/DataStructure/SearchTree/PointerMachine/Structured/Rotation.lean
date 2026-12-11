/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Child
public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Registers
import Mathlib.Tactic.FinCases

/-!
# Subtree rotation as a structured pointer-machine program

`Structured.rotate right` promotes the child of the cursor on the selected side, in nine
instructions, repairing both pivot parent links and the middle subtree's parent link (including
the empty-middle case). One program and one proof cover both rotations. The caller must reconnect
the external parent's child link (or update its root register); scalar payloads, including cached
heights, are unchanged.

What the program leaves unchanged is read off its text: it assigns pointer registers zero, two,
three and four and no data register.

The child rewiring adapts Stefan Langerman's earlier `lean-bst` rotation programs, extended here
with parent links.

## Main definitions

* `childField`: the pointer field index (`0` for left, `1` for right) of a child side.
* `Structured.rotateFields`, `Structured.rotate`: the structured rotation programs.

## Main results

* `AddressesDistinct.rotate`: address separation survives a rotation on either side.
* `Structured.rotate_represents`: a rotation preserves the recursive subtree representation.
-/

public section

namespace Cslib.DataStructure.SearchTree.PointerMachine

open Cslib.PointerMachine

variable {M : Model} {extra regs : ℕ}

/-- The pointer field of the child on a side: zero on the left, one on the right. -/
@[expose] def childField (right : Bool) : Fin 3 := if right then 1 else 0

/-- Address separation survives a rotation on either side. -/
theorem AddressesDistinct.rotate (right : Bool) {x y : Label M extra}
    {a b c : BinaryTree (Label M extra)}
    (h : AddressesDistinct (nodeAt right y (nodeAt right x a b) c)) :
    AddressesDistinct (nodeAt right x a (nodeAt right y b c)) := by
  simp only [nodeAt_distinct_iff, nodeAt_addresses, Finset.mem_insert, Finset.mem_union,
    Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_union_left,
    Finset.disjoint_union_right, not_or] at h ⊢
  obtain ⟨⟨da, db, xa, xb, ab⟩, dc, ⟨yx, ya, yb⟩, yc, xc, ac, bc⟩ := h
  exact ⟨da, ⟨db, dc, yb, yc, bc⟩, xa, ⟨Ne.symm yx, xb, xc⟩, ⟨ya, ab, ac⟩⟩

/-- The exact heap writes of a rotation, in execution order. A null middle
subtree requires no parent write. Pivot addresses are proof data, not machine inputs. -/
private def rewire (near far : Fin 3) (h : List (Record M (layout extra regs))) (x y : ℕ)
    (middle parent : Pointer) : List (Record M (layout extra regs)) :=
  let h := h.modify y fun r => { r with ptr := Function.update r.ptr near middle }
  let h := middle.elim h fun b =>
    h.modify b fun r => { r with ptr := Function.update r.ptr 2 (some y) }
  let h := h.modify x fun r => { r with ptr := Function.update r.ptr far (some y) }
  let h := h.modify y fun r => { r with ptr := Function.update r.ptr 2 (some x) }
  h.modify x fun r => { r with ptr := Function.update r.ptr 2 parent }

/-- Records outside the pivots and the middle root are unchanged. -/
private theorem rewire_frame (near far : Fin 3)
    (h : List (Record M (layout extra regs))) (x y a : ℕ)
    (middle parent : Pointer) (ax : a ≠ x) (ay : a ≠ y) (am : middle ≠ some a) :
    (rewire near far h x y middle parent)[a]? = h[a]? := by
  cases middle with
  | none => simp [rewire, Ne.symm ax, Ne.symm ay]
  | some b => simp [rewire, Ne.symm ax, Ne.symm ay, ne_of_apply_ne some am]

/-- Rotation creates no records. -/
private theorem length_rewire (near far : Fin 3) (h : List (Record M (layout extra regs)))
    (x y : ℕ) (middle parent : Pointer) :
    (rewire near far h x y middle parent).length = h.length := by
  cases middle <;> simp [rewire]

/-- For distinct pivots and a middle root distinct from both, the promoted node
points along the far field to the old root and inherits its parent; the old root points
along the near field to the middle subtree and has the promoted node as parent.
Scalar fields are preserved. -/
private theorem rewire_pivots (near far : Fin 3) (h : List (Record M (layout extra regs)))
    (x y : ℕ) (rx ry : Record M (layout extra regs)) (hx : h[x]? = some rx)
    (hy : h[y]? = some ry) (different : x ≠ y)
    (mx : rx.ptr far ≠ some x) (my : rx.ptr far ≠ some y) :
    let h' := rewire near far h x y (rx.ptr far) (ry.ptr 2)
    h'[x]? = some { rx with ptr := (Function.update
      (Function.update rx.ptr far (some y)) 2 (ry.ptr 2)) } ∧
    h'[y]? = some { ry with ptr := (Function.update
      (Function.update ry.ptr near (rx.ptr far)) 2 (some x)) } := by
  cases mid : rx.ptr far with
  | none => simp [rewire, different, Ne.symm different, hx, hy]
  | some b =>
    simp [rewire, different, Ne.symm different, ne_of_apply_ne some (mid ▸ mx),
      ne_of_apply_ne some (mid ▸ my), hx, hy]

/-- The middle subtree changes only its root's parent link. -/
private theorem rewire_middle (near far : Fin 3)
    (h : List (Record M (layout extra regs))) (x y b : ℕ)
    (rb : Record M (layout extra regs)) (hb : h[b]? = some rb)
    (bx : b ≠ x) (by' : b ≠ y) (parent : Pointer) :
    (rewire near far h x y (some b) parent)[b]? =
      some { rb with ptr := Function.update rb.ptr 2 (some y) } := by
  simp [rewire, Ne.symm bx, Ne.symm by', hb]

/-- Changing only the parent link of the root gives the representation under a new parent. -/
private theorem Represents.reparent {h k : List (Record M (layout extra regs))}
    {t : BinaryTree (Label M extra)} {parent parent' : Pointer} (rep : Represents h parent t)
    (distinct : AddressesDistinct t)
    (top : ∀ z, root t = some z → ∀ node, h[z]? = some node →
      k[z]? = some { node with ptr := Function.update node.ptr 2 parent' })
    (rest : ∀ z ∈ addresses t, root t ≠ some z → k[z]? = h[z]?) :
    Represents k parent' t := by
  cases t with
  | nil => trivial
  | node label l r =>
    obtain ⟨_, _, nl, nr, _⟩ := (AddressesDistinct.node_iff ..).mp distinct
    have inside (z : ℕ) (hz : z ∈ addresses l ∨ z ∈ addresses r) : k[z]? = h[z]? :=
      rest z (Finset.mem_insert_of_mem (Finset.mem_union.mpr hz)) fun eq =>
        hz.elim (Option.some.inj eq ▸ nl) (Option.some.inj eq ▸ nr)
    refine ⟨?_, rep.2.1.congr_addresses fun z hz => inside z (.inl hz),
      rep.2.2.congr_addresses fun z hz => inside z (.inr hz)⟩
    rw [top _ rfl _ rep.1]
    simp only [record, Option.some.injEq, Record.mk.injEq]
    exact ⟨funext fun i => by fin_cases i <;> rfl, trivial⟩

/-- The heap rewiring of a rotation on either side preserves the full recursive subtree
representation, including parent links. -/
private theorem represents_rewire_rotate (right : Bool) (h : List (Record M (layout extra regs)))
    (x y : Label M extra) (a b c : BinaryTree (Label M extra)) (parent : Pointer)
    (rep : Represents h parent (nodeAt right y (nodeAt right x a b) c))
    (distinct : AddressesDistinct (nodeAt right y (nodeAt right x a b) c)) :
    Represents (rewire (childField right) (childField !right) h x.address y.address (root b)
      parent) parent (nodeAt right x a (nodeAt right y b c)) := by
  obtain ⟨hy, hx, hc⟩ := (represents_nodeAt_iff ..).mp rep
  obtain ⟨hx, ha, hb⟩ := (represents_nodeAt_iff ..).mp hx
  simp only [nodeAt_distinct_iff, nodeAt_addresses, Finset.mem_insert, Finset.mem_union,
    Finset.disjoint_insert_left, Finset.disjoint_union_left, not_or] at distinct
  obtain ⟨⟨da, db, xa, xb, ab⟩, dc, ⟨yx, ya, yb⟩, yc, xc, ac, bc⟩ := distinct
  have xy : x.address ≠ y.address := Ne.symm yx
  have bx : root b ≠ some x.address := fun e => xb (root_mem_addresses e)
  have by' : root b ≠ some y.address := fun e => yb (root_mem_addresses e)
  rw [root_nodeAt] at hy
  have pivots := rewire_pivots (childField right) (childField !right) h x.address y.address
    _ _ hx hy xy (by cases right <;> exact bx) (by cases right <;> exact by')
  have middle : (record (regs := regs) (if right then root b else root a)
      (if right then root a else root b) (some y.address) x).ptr (childField !right) = root b := by
    cases right <;> rfl
  have up : (record (regs := regs) (if right then root c else some x.address)
      (if right then some x.address else root c) parent y).ptr 2 = parent := rfl
  dsimp only at pivots
  rw [middle, up] at pivots
  have frame (z : ℕ) (zx : z ≠ x.address) (zy : z ≠ y.address) (zb : root b ≠ some z) :=
    rewire_frame (childField right) (childField !right) h x.address y.address z (root b) parent
      zx zy zb
  refine (represents_nodeAt_iff ..).mpr ⟨?_, ?_, (represents_nodeAt_iff ..).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [pivots.1, root_nodeAt]
    simp only [record, Option.some.injEq, Record.mk.injEq]
    exact ⟨by cases right <;> funext i <;> fin_cases i <;> rfl, trivial⟩
  · exact ha.congr_addresses fun z hz => frame z (fun e => xa (e ▸ hz)) (fun e => ya (e ▸ hz))
      (fun e => Finset.disjoint_left.mp ab hz (root_mem_addresses e))
  · rw [pivots.2]
    simp only [record, Option.some.injEq, Record.mk.injEq]
    exact ⟨by cases right <;> funext i <;> fin_cases i <;> rfl, trivial⟩
  · refine hb.reparent db (fun z hz node hn => ?_) fun z hz ne =>
      frame z (fun e => xb (e ▸ hz)) (fun e => yb (e ▸ hz)) ne
    rw [hz]
    exact rewire_middle _ _ h x.address y.address z node hn (fun e => bx (hz.trans (e ▸ rfl)))
      (fun e => by' (hz.trans (e ▸ rfl))) parent
  · exact hc.congr_addresses fun z hz => frame z (fun e => xc (e ▸ hz)) (fun e => yc (e ▸ hz))
      (fun e => Finset.disjoint_left.mp bc (root_mem_addresses e) hz)

namespace Structured

open Register in
/-- Promote the child `near` of the cursor; `far` is the other side. The scratch pointers hold
the promoted node, the external parent and the middle subtree. -/
@[expose] def rotateFields (near far : Fin 3) : Code M (layout extra regs) := pm[
  pivot ← cur[near];
  up ← cur[parent];
  mid ← pivot[far];
  cur[near] ← mid;
  mid[parent] ← cur;
  pivot[far] ← cur;
  cur[parent] ← pivot;
  pivot[parent] ← up;
  cur ← pivot ]

/-- Promote the child of the cursor on the selected side; repair pivot and middle parent
links. -/
@[expose] def rotate (right : Bool) : Code M (layout extra regs) :=
  rotateFields (childField right) (childField !right)

/-- A rotation preserves the full recursive subtree representation, including parent links, in
nine instructions: `y` with child `x` on the selected side becomes `x` with `y` on the other
side, and the cursor moves from `y` to `x`. The external parent's child link and cached heights
are the caller's responsibility. Records outside the pivots and the middle root are
preserved. -/
theorem rotate_represents (right : Bool) (s : State M (layout extra regs))
    (x y : Label M extra) (a b c : BinaryTree (Label M extra)) (parent : Pointer)
    (rep : Represents s.heap parent (nodeAt right y (nodeAt right x a b) c))
    (distinct : AddressesDistinct (nodeAt right y (nodeAt right x a b) c))
    (cursor : s.ptr 0 = some y.address) :
    ∃ t, ExecWithin (rotate right) s t 9 ∧
      Represents t.heap parent (nodeAt right x a (nodeAt right y b c)) ∧
      t.ptr 0 = some x.address ∧ t.heap.length = s.heap.length ∧
      ∀ z, z ≠ x.address → z ≠ y.address → root b ≠ some z → t.heap[z]? = s.heap[z]? := by
  have hy : s.heap[y.address]? = some (record (if right then root c else some x.address)
      (if right then some x.address else root c) parent y) := by
    cases right <;> exact rep.1
  have hx : s.heap[x.address]? = some (record (if right then root b else root a)
      (if right then root a else root b) (some y.address) x) := by
    cases right
    · exact rep.2.1.1
    · exact rep.2.2.1
  have exec : ∃ t, ExecWithin (rotate right) s t 9 ∧ t.ptr 0 = some x.address ∧
      t.heap = rewire (childField right) (childField !right) s.heap x.address y.address (root b)
        parent := by
    apply WP.exists_execWithin
    pm_exec [rotate, rotateFields]
    cases right <;> cases middle : root b <;>
      simp [State.deref, State.modify, cursor, hy, hx, middle, rewire, record, childField]
  obtain ⟨t, run, cur, heap⟩ := exec
  refine ⟨t, run, heap ▸ represents_rewire_rotate right s.heap x y a b c parent rep distinct, cur,
    by rw [heap, length_rewire], fun z zx zy zb => ?_⟩
  rw [heap]
  exact rewire_frame _ _ _ _ _ _ _ _ zx zy zb

/-! Frames of `rotate`, for the programs that call it. -/

@[simp] theorem rotate_keepsSize (right : Bool) :
    (rotate right : Code M (layout extra regs)).KeepsSize := by
  pm_frame

@[simp] theorem rotate_dataDests (right : Bool) :
    (rotate right : Code M (layout extra regs)).dataDests = [] :=
  rfl

@[simp] theorem rotate_fieldDests (right : Bool) :
    (rotate right : Code M (layout extra regs)).fieldDests = [] :=
  rfl

end Structured

end Cslib.DataStructure.SearchTree.PointerMachine
