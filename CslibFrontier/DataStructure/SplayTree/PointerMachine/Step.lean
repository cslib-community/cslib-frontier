/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Rotation
public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.ReconnectContext

/-!
# Pointer-machine bottom-up splay steps

This module implements one bottom-up splaying step (`zig`, `zig-zig`, or `zig-zag`,
[SleatorTarjan1985b], Section 2, pp. 655–656, Figure 3) as a structured pointer-machine program
over the linked search-tree layout of `Cslib.DataStructure.SearchTree.PointerMachine`.

All left/right symmetries are factored through a Boolean side parameter (`false` = left,
`true` = right) reusing `SearchTree.PointerMachine.nodeAt`, `Structured.rotate`, and
`Structured.reconnect`. No heap nodes are allocated and no scalar registers or data fields are
modified.

## Main definitions

* `rotateAndReconnect`: save the former root, rotate the selected child up, and reconnect into
  the enclosing tree (`≤ 18` instructions).
* `doubleSide`: perform a `zig-zig` or `zig-zag` double rotation when the parent lies on a known
  side of the grandparent (`≤ 41` instructions).
* `splayStep`: dispatch on the parent and grandparent links to perform one `zig` (`≤ 24`
  instructions) or double (`≤ 47` instructions) splay step.

## Main results

* `rotateAndReconnect_correct`: rotating and reconnecting restores whole-tree `Represents` and
  `AddressesDistinct` while moving the cursor to the promoted child.
* `splayStep_zig`, `splayStep_zigZig`, `splayStep_zigZag`: exact structural correctness and
  instruction bounds for `zig`, `zig-zig`, and `zig-zag` steps on both sides.

## References

* [SleatorTarjan1985b] Daniel Dominic Sleator and Robert Endre Tarjan,
  *Self-Adjusting Binary Search Trees*, Journal of the ACM 32(3), Section 2, pp. 655–656, 1985.
-/

public section

namespace Cslib.DataStructure.SplayTree.PointerMachine

open Cslib.PointerMachine
open Cslib.DataStructure.SearchTree.PointerMachine
open Cslib.Program (ExecWithin.seq ExecWithin.branch_pos ExecWithin.branch_neg)

variable {M : Model} {extra regs : ℕ}

/-- Place the focused child on side `right` (`false` = left, `true` = right) of `label`, with
sibling `sib`. -/
private def frameAt (right : Bool) (label : Label M extra)
    (sib : BinaryTree (Label M extra)) : SearchTree.PointerMachine.Frame M extra :=
  if right then .right sib label else .left label sib

private theorem plug_frameAt (right : Bool) (label : Label M extra)
    (sib : BinaryTree (Label M extra)) (cs : List (SearchTree.PointerMachine.Frame M extra))
    (t : BinaryTree (Label M extra)) :
    plug (frameAt right label sib :: cs) t = plug cs (nodeAt right label t sib) := by
  cases right <;> rfl

private theorem contextParent_frameAt (right : Bool) (label : Label M extra)
    (sib : BinaryTree (Label M extra)) (cs : List (SearchTree.PointerMachine.Frame M extra)) :
    contextParent (frameAt right label sib :: cs) = some label.address := by
  cases right <;> rfl

open SearchTree.PointerMachine.Structured renaming rotate → rotateLinks, reconnect → relink in
open Register in
/-- Save the former subtree root in `old`, promote its child on side `right`, and reconnect the
promoted root into its parent or global root register `top`. -/
@[expose] def rotateAndReconnect (right : Bool) : Code M (layout extra regs) := pm[
  old ← cur;
  ⟪rotateLinks right⟫;
  ⟪relink⟫ ]

open Register in
/-- Perform a `zig-zig` or `zig-zag` double rotation assuming `par` is the child of `up` on side
`gRight` (`false` = left, `true` = right). Leaves `cur` at the promoted focused node. -/
@[expose] def doubleSide (gRight : Bool) : Code M (layout extra regs) :=
  let same := childField gRight
  pm[
    mid ← par[same];
    if mid = cur then [
      cur ← up;
      ⟪rotateAndReconnect gRight⟫;
      ⟪rotateAndReconnect gRight⟫
    ] else [
      cur ← par;
      ⟪rotateAndReconnect (!gRight)⟫;
      cur ← cur[parent];
      ⟪rotateAndReconnect gRight⟫
    ] ]

open Register in
/-- One bottom-up splay step from cursor `cur`, assuming `par = cur[parent]` is nonnull and
`nul = null`. Promotes `cur` by one level (`zig`) if `par` is the root, or by two levels
(`zig-zig` / `zig-zag`) if `par` has a grandparent `up`. -/
@[expose] def splayStep : Code M (layout extra regs) := pm[
  up ← par[parent];
  if up = nul then [
    mid ← par[left];
    if mid = cur then [
      cur ← par;
      ⟪rotateAndReconnect false⟫
    ] else [
      cur ← par;
      ⟪rotateAndReconnect true⟫
    ]
  ] else [
    mid ← up[left];
    if mid = par then [ ⟪doubleSide false⟫ ] else [ ⟪doubleSide true⟫ ]
  ] ]

/-! ### Frame properties -/

@[simp] theorem rotateAndReconnect_keepsSize (right : Bool) :
    (rotateAndReconnect (M := M) (extra := extra) (regs := regs) right).KeepsSize := by
  simp [rotateAndReconnect, Op.creates]

@[simp] theorem rotateAndReconnect_dataDests (right : Bool) :
    (rotateAndReconnect (M := M) (extra := extra) (regs := regs) right).dataDests = [] := by
  simp [rotateAndReconnect, Op.dataDest]

@[simp] theorem rotateAndReconnect_fieldDests (right : Bool) :
    (rotateAndReconnect (M := M) (extra := extra) (regs := regs) right).fieldDests = [] := by
  simp [rotateAndReconnect, Op.fieldDest]

@[simp] theorem doubleSide_keepsSize (gRight : Bool) :
    (doubleSide (M := M) (extra := extra) (regs := regs) gRight).KeepsSize := by
  simp [doubleSide, Op.creates]

@[simp] theorem doubleSide_dataDests (gRight : Bool) :
    (doubleSide (M := M) (extra := extra) (regs := regs) gRight).dataDests = [] := by
  simp [doubleSide, Op.dataDest]

@[simp] theorem doubleSide_fieldDests (gRight : Bool) :
    (doubleSide (M := M) (extra := extra) (regs := regs) gRight).fieldDests = [] := by
  simp [doubleSide, Op.fieldDest]

@[simp] theorem splayStep_keepsSize :
    (splayStep (M := M) (extra := extra) (regs := regs)).KeepsSize := by
  simp [splayStep, Op.creates]

@[simp] theorem splayStep_dataDests :
    (splayStep (M := M) (extra := extra) (regs := regs)).dataDests = [] := by
  simp [splayStep, Op.dataDest]

@[simp] theorem splayStep_fieldDests :
    (splayStep (M := M) (extra := extra) (regs := regs)).fieldDests = [] := by
  simp [splayStep, Op.fieldDest]

/-! ### Helper lemmas -/

private theorem addresses_rotate (right : Bool) (x y : Label M extra)
    (a b c : BinaryTree (Label M extra)) :
    addresses (nodeAt right x a (nodeAt right y b c)) =
      addresses (nodeAt right y (nodeAt right x a b) c) := by
  simp only [nodeAt_addresses, Finset.insert_union, Finset.union_insert, Finset.union_assoc,
    Finset.insert_comm x.address y.address]

/-- In a separated node `nodeAt right p child sibling`, `sibling`'s root cannot equal `child`'s
root when `child` is nonempty. -/
private theorem root_sibling_ne_of_distinct {right : Bool} {p x : Label M extra}
    {l r sibling : BinaryTree (Label M extra)}
    (h : AddressesDistinct (nodeAt right p (.node x l r) sibling)) :
    root sibling ≠ some x.address := by
  obtain ⟨-, -, -, -, dis⟩ := (nodeAt_distinct_iff ..).mp h
  intro eq
  exact Finset.disjoint_left.mp dis
    ((mem_addresses_iff ..).mpr ⟨.one, x, rfl, rfl⟩) (root_mem_addresses eq)

/-- In a separated node `nodeAt right p (nodeAt d x a b) sibling`, `sibling`'s root cannot equal
`x.address`. -/
private theorem root_sibling_ne_nodeAt {right d : Bool} {p x : Label M extra}
    {a b sibling : BinaryTree (Label M extra)}
    (h : AddressesDistinct (nodeAt right p (nodeAt d x a b) sibling)) :
    root sibling ≠ some x.address := by
  cases d <;> exact root_sibling_ne_of_distinct h

/-! ### Correctness of `rotateAndReconnect`, `doubleSide`, and `splayStep` -/

/-- Rotating at `y` and reconnecting into `cs` takes at most 18 instructions, restores whole-tree
`Represents` and `AddressesDistinct`, moves `cur` to the promoted child `x`, and updates `top`. -/
theorem rotateAndReconnect_correct (right : Bool) (s : State M (layout extra regs))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) (x y : Label M extra)
    (a b c : BinaryTree (Label M extra))
    (rep : Represents s.heap none (plug cs (nodeAt right y (nodeAt right x a b) c)))
    (distinct : AddressesDistinct (plug cs (nodeAt right y (nodeAt right x a b) c)))
    (cursor : s.ptr 0 = some y.address)
    (topReg : s.ptr 1 = root (plug cs (nodeAt right y (nodeAt right x a b) c))) :
    ∃ t, ExecWithin (rotateAndReconnect right) s t 18 ∧
      Represents t.heap none (plug cs (nodeAt right x a (nodeAt right y b c))) ∧
      AddressesDistinct (plug cs (nodeAt right x a (nodeAt right y b c))) ∧
      t.ptr 0 = some x.address ∧
      t.ptr 1 = root (plug cs (nodeAt right x a (nodeAt right y b c))) := by
  let old := nodeAt right y (nodeAt right x a b) c
  let new := nodeAt right x a (nodeAt right y b c)
  have s1 : (Op.movePtr 6 0 : Op M (layout extra regs)).effect s = s.setPtr 6 (some y.address) := by
    simp [pm_simps, cursor]
  obtain ⟨r, runRot, repR, curR, -, frameR⟩ :=
    SearchTree.PointerMachine.Structured.rotate_represents right (s.setPtr 6 (some y.address))
      x y a b c (contextParent cs) ((represents_plug_iff ..).mp rep).1 distinct.focus
      (by simp [cursor])
  have r6 : r.ptr 6 = some y.address :=
    (runRot.ptr_keep [0, 2, 3, 4] (by pm_frame) (by simp)).trans (by simp)
  have r1 : r.ptr 1 = root (plug cs old) :=
    (runRot.ptr_keep [0, 2, 3, 4] (by pm_frame) (by simp)).trans (by simp [topReg, old])
  have frameOld : ∀ z, z ∉ addresses old → r.heap[z]? = s.heap[z]? := fun z hz => by
    simp only [old, nodeAt_addresses, Finset.mem_insert, Finset.mem_union, not_or] at hz
    exact frameR z hz.2.1.1 hz.1 fun eq => hz.2.1.2.2 (root_mem_addresses eq)
  obtain ⟨t, runRec, resRec⟩ :=
    SearchTree.PointerMachine.Structured.reconnect_context s.heap r cs old new rep distinct repR
      distinct.focus.rotate (addresses_rotate right x y a b c) frameOld
      (by cases right <;> simp [old, nodeAt]) (by cases right <;> simp [new, nodeAt])
      (by simpa [new] using curR) (by simpa [old] using r6) r1
  exact ⟨t, (ExecWithin.seq (ExecWithin.op_eq s1) (ExecWithin.seq runRot runRec)).mono (by omega),
    resRec.rep, resRec.distinct, resRec.cursor.trans curR, resRec.root⟩

/-- `doubleSide gRight` performs a `zig-zig` double rotation in at most 39 instructions when `x`
is also on side `gRight` of `p`. -/
private theorem doubleSide_zigZig (gRight : Bool) (s : State M (layout extra regs))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) (x p g : Label M extra)
    (a b c e : BinaryTree (Label M extra))
    (rep : Represents s.heap none
      (plug cs (nodeAt gRight g (nodeAt gRight p (nodeAt gRight x a b) c) e)))
    (distinct : AddressesDistinct
      (plug cs (nodeAt gRight g (nodeAt gRight p (nodeAt gRight x a b) c) e)))
    (cursor : s.ptr 0 = some x.address)
    (topReg : s.ptr 1 = root
      (plug cs (nodeAt gRight g (nodeAt gRight p (nodeAt gRight x a b) c) e)))
    (parReg : s.ptr 2 = some p.address)
    (upReg : s.ptr 3 = some g.address) :
    ∃ t, ExecWithin (doubleSide gRight) s t 41 ∧
      Represents t.heap none
        (plug cs (nodeAt gRight x a (nodeAt gRight p b (nodeAt gRight g c e)))) ∧
      AddressesDistinct
        (plug cs (nodeAt gRight x a (nodeAt gRight p b (nodeAt gRight g c e)))) ∧
      t.ptr 0 = some x.address ∧
      t.ptr 1 = root (plug cs (nodeAt gRight x a (nodeAt gRight p b (nodeAt gRight g c e)))) := by
  have repG := ((represents_plug_iff ..).mp rep).1
  have repP := ((represents_nodeAt_iff ..).mp repG).2.1
  have hpRec := ((represents_nodeAt_iff ..).mp repP).1
  have loadMid : (Op.loadPtr 4 (childField gRight) 2 : Op M (layout extra regs)).effect s =
      s.setPtr 4 (some x.address) := by
    cases gRight <;> simp [pm_simps, State.deref, parReg, hpRec, record, childField]
  let s1 := s.setPtr 4 (some x.address)
  have hCond : (Test.ptrEq 4 0 : Test M (layout extra regs)).Holds s1 := by
    simp [Test.Holds, s1, cursor]
  let s2 := s1.setPtr 0 (some g.address)
  have movUp : (Op.movePtr 0 3 : Op M (layout extra regs)).effect s1 = s2 := by
    simp [pm_simps, s1, s2, upReg]
  obtain ⟨u, run1, repU, distU, curU, topU⟩ :=
    rotateAndReconnect_correct gRight s2 cs p g (nodeAt gRight x a b) c e
      rep distinct (by simp [s2]) (by simpa [s2, s1] using topReg)
  obtain ⟨t, run2, repT, distT, curT, topT⟩ :=
    rotateAndReconnect_correct gRight u cs x p a b (nodeAt gRight g c e)
      repU distU curU topU
  refine ⟨t, (ExecWithin.seq (ExecWithin.op_eq loadMid)
    (ExecWithin.branch_pos hCond (ExecWithin.seq (ExecWithin.op_eq movUp)
      (ExecWithin.seq run1 run2)))).mono (by omega), repT, distT, curT, topT⟩

/-- `doubleSide gRight` performs a `zig-zag` double rotation in at most 41 instructions when `x`
is on side `!gRight` of `p`. -/
private theorem doubleSide_zigZag (gRight : Bool) (s : State M (layout extra regs))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) (x p g : Label M extra)
    (a b c e : BinaryTree (Label M extra))
    (rep : Represents s.heap none
      (plug cs (nodeAt gRight g (nodeAt (!gRight) p (nodeAt (!gRight) x a b) c) e)))
    (distinct : AddressesDistinct
      (plug cs (nodeAt gRight g (nodeAt (!gRight) p (nodeAt (!gRight) x a b) c) e)))
    (cursor : s.ptr 0 = some x.address)
    (topReg : s.ptr 1 = root
      (plug cs (nodeAt gRight g (nodeAt (!gRight) p (nodeAt (!gRight) x a b) c) e)))
    (parReg : s.ptr 2 = some p.address) :
    ∃ t, ExecWithin (doubleSide gRight) s t 41 ∧
      Represents t.heap none
        (plug cs (nodeAt gRight x (nodeAt (!gRight) p b c) (nodeAt gRight g a e))) ∧
      AddressesDistinct
        (plug cs (nodeAt gRight x (nodeAt (!gRight) p b c) (nodeAt gRight g a e))) ∧
      t.ptr 0 = some x.address ∧
      t.ptr 1 = root
        (plug cs (nodeAt gRight x (nodeAt (!gRight) p b c) (nodeAt gRight g a e))) := by
  have repG := ((represents_plug_iff ..).mp rep).1
  have repP := ((represents_nodeAt_iff ..).mp repG).2.1
  have hpRec := ((represents_nodeAt_iff ..).mp repP).1
  have distP := ((nodeAt_distinct_iff ..).mp distinct.focus).1
  have hNe : root c ≠ some x.address := root_sibling_ne_nodeAt distP
  have loadMid : (Op.loadPtr 4 (childField gRight) 2 : Op M (layout extra regs)).effect s =
      s.setPtr 4 (root c) := by
    cases gRight <;> simp [pm_simps, State.deref, parReg, hpRec, record, childField]
  let s1 := s.setPtr 4 (root c)
  have hCond : ¬(Test.ptrEq 4 0 : Test M (layout extra regs)).Holds s1 := by
    simpa [Test.Holds, s1, cursor] using hNe
  let s2 := s1.setPtr 0 (some p.address)
  have movPar : (Op.movePtr 0 2 : Op M (layout extra regs)).effect s1 = s2 := by
    simp [pm_simps, s1, s2, parReg]
  obtain ⟨u, run1, repU, distU, curU, topU⟩ :=
    rotateAndReconnect_correct (!gRight) s2 (frameAt gRight g e :: cs) x p a b c
      (by simpa [s2, s1, plug_frameAt] using rep) (by simpa [plug_frameAt] using distinct)
      (by simp [s2]) (by simpa [s2, s1, plug_frameAt] using topReg)
  have repX : Represents u.heap (some g.address) (nodeAt (!gRight) x a (nodeAt (!gRight) p b c)) :=
    by simpa [contextParent_frameAt] using ((represents_plug_iff ..).mp repU).1
  have hxRec := ((represents_nodeAt_iff ..).mp repX).1
  have loadPar : (Op.loadPtr 0 2 0 : Op M (layout extra regs)).effect u =
      u.setPtr 0 (some g.address) := by
    cases gRight <;> simp [pm_simps, State.deref, curU, hxRec, record]
  have view : nodeAt (!gRight) x a (nodeAt (!gRight) p b c) =
      nodeAt gRight x (nodeAt (!gRight) p b c) a := by
    rw [← nodeAt_not (!gRight), Bool.not_not]
  rw [plug_frameAt, view] at repU distU topU
  obtain ⟨t, run2, repT, distT, curT, topT⟩ :=
    rotateAndReconnect_correct gRight (u.setPtr 0 (some g.address)) cs x g
      (nodeAt (!gRight) p b c) a e repU distU (by simp) (by simpa using topU)
  refine ⟨t, (ExecWithin.seq (ExecWithin.op_eq loadMid)
    (ExecWithin.branch_neg hCond (ExecWithin.seq (ExecWithin.op_eq movPar)
      (ExecWithin.seq run1 (ExecWithin.seq (ExecWithin.op_eq loadPar) run2))))).mono (by omega),
    repT, distT, curT, topT⟩

/-- Dispatch `splayStep` to `doubleSide gRight` when the parent `p` lies on side `gRight` of
grandparent `g`. -/
private theorem splayStep_to_double (gRight pRight : Bool) (s : State M (layout extra regs))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) (p g : Label M extra)
    (pChild pSib e : BinaryTree (Label M extra))
    (rep : Represents s.heap none (plug cs (nodeAt gRight g (nodeAt pRight p pChild pSib) e)))
    (distinct : AddressesDistinct (plug cs (nodeAt gRight g (nodeAt pRight p pChild pSib) e)))
    (parReg : s.ptr 2 = some p.address) (nulReg : s.ptr 5 = none)
    {t : State M (layout extra regs)}
    (runDouble : ExecWithin (doubleSide gRight)
      ((s.setPtr 3 (some g.address)).setPtr 4 (if gRight then root e else some p.address)) t 41) :
    ExecWithin splayStep s t 47 := by
  have repG := ((represents_plug_iff ..).mp rep).1
  obtain ⟨hgRec, repP, -⟩ := (represents_nodeAt_iff ..).mp repG
  have hpRec := ((represents_nodeAt_iff ..).mp repP).1
  have loadUp : (Op.loadPtr 3 2 2 : Op M (layout extra regs)).effect s =
      s.setPtr 3 (some g.address) := by
    cases pRight <;> simp [pm_simps, State.deref, parReg, hpRec, record]
  let s1 := s.setPtr 3 (some g.address)
  have notNul : ¬(Test.ptrEq 3 5 : Test M (layout extra regs)).Holds s1 := by
    simp [Test.Holds, s1, nulReg]
  have loadLeft : (Op.loadPtr 4 0 3 : Op M (layout extra regs)).effect s1 =
      s1.setPtr 4 (if gRight then root e else some p.address) := by
    cases gRight <;> simp [pm_simps, State.deref, s1, hgRec, record]
  cases gRight with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at loadLeft runDouble
    have isLeft : (Test.ptrEq 4 2 : Test M (layout extra regs)).Holds
        (s1.setPtr 4 (some p.address)) := by
      simp [Test.Holds, s1, parReg]
    exact (ExecWithin.seq (ExecWithin.op_eq loadUp)
      (ExecWithin.branch_neg notNul (ExecWithin.seq (ExecWithin.op_eq loadLeft)
        (ExecWithin.branch_pos isLeft runDouble)))).mono (by omega)
  | true =>
    simp only [↓reduceIte] at loadLeft runDouble
    have hNe : root e ≠ some p.address := root_sibling_ne_nodeAt distinct.focus
    have notLeft : ¬(Test.ptrEq 4 2 : Test M (layout extra regs)).Holds
        (s1.setPtr 4 (root e)) := by
      simpa [Test.Holds, s1, parReg] using hNe
    exact (ExecWithin.seq (ExecWithin.op_eq loadUp)
      (ExecWithin.branch_neg notNul (ExecWithin.seq (ExecWithin.op_eq loadLeft)
        (ExecWithin.branch_neg notLeft runDouble)))).mono (by omega)

/-- **Zig step**: when the parent `p` is the overall root, `splayStep` rotates `x` to the root
in at most 24 instructions. -/
theorem splayStep_zig (pRight : Bool) (s : State M (layout extra regs))
    (x p : Label M extra) (a b c : BinaryTree (Label M extra))
    (rep : Represents s.heap none (nodeAt pRight p (nodeAt pRight x a b) c))
    (distinct : AddressesDistinct (nodeAt pRight p (nodeAt pRight x a b) c))
    (cursor : s.ptr 0 = some x.address) (topReg : s.ptr 1 = some p.address)
    (parReg : s.ptr 2 = some p.address) (nulReg : s.ptr 5 = none) :
    ∃ t, ExecWithin splayStep s t 24 ∧
      Represents t.heap none (nodeAt pRight x a (nodeAt pRight p b c)) ∧
      AddressesDistinct (nodeAt pRight x a (nodeAt pRight p b c)) ∧
      t.ptr 0 = some x.address ∧ t.ptr 1 = some x.address := by
  have hpRec := ((represents_nodeAt_iff ..).mp rep).1
  have loadUp : (Op.loadPtr 3 2 2 : Op M (layout extra regs)).effect s = s.setPtr 3 none := by
    cases pRight <;> simp [pm_simps, State.deref, parReg, hpRec, record]
  let s1 := s.setPtr 3 none
  have isNul : (Test.ptrEq 3 5 : Test M (layout extra regs)).Holds s1 := by
    simp [Test.Holds, s1, nulReg]
  have loadLeft : (Op.loadPtr 4 0 2 : Op M (layout extra regs)).effect s1 =
      s1.setPtr 4 (if pRight then root c else some x.address) := by
    cases pRight <;> simp [pm_simps, State.deref, s1, parReg, hpRec, record]
  let s2 := s1.setPtr 4 (if pRight then root c else some x.address)
  let s3 := s2.setPtr 0 (some p.address)
  have movPar : (Op.movePtr 0 2 : Op M (layout extra regs)).effect s2 = s3 := by
    simp [pm_simps, s2, s1, s3, parReg]
  obtain ⟨t, runRot, repT, distT, curT, topT⟩ :=
    rotateAndReconnect_correct pRight s3 [] x p a b c rep distinct (by simp [s3])
      (by simpa [s3, s2, s1, plug] using topReg)
  refine ⟨t, ?_, repT, distT, curT, by simpa [plug] using topT⟩
  cases pRight with
  | false =>
    have isLeft : (Test.ptrEq 4 0 : Test M (layout extra regs)).Holds s2 := by
      simp [Test.Holds, s2, s1, cursor]
    exact (ExecWithin.seq (ExecWithin.op_eq loadUp)
      (ExecWithin.branch_pos isNul (ExecWithin.seq (ExecWithin.op_eq loadLeft)
        (ExecWithin.branch_pos isLeft (ExecWithin.seq (ExecWithin.op_eq movPar) runRot))))).mono
      (by omega)
  | true =>
    have hNe : root c ≠ some x.address := root_sibling_ne_nodeAt distinct
    have notLeft : ¬(Test.ptrEq 4 0 : Test M (layout extra regs)).Holds s2 := by
      simpa [Test.Holds, s2, s1, cursor] using hNe
    exact (ExecWithin.seq (ExecWithin.op_eq loadUp)
      (ExecWithin.branch_pos isNul (ExecWithin.seq (ExecWithin.op_eq loadLeft)
        (ExecWithin.branch_neg notLeft (ExecWithin.seq (ExecWithin.op_eq movPar) runRot))))).mono
      (by omega)

/-- **Zig-zig step**: when `x` and its parent `p` lie on the same side `d` of `p` and grandparent
`g`, `splayStep` rotates `g` then `p` in at most 47 instructions, promoting `x` two levels. -/
theorem splayStep_zigZig (d : Bool) (s : State M (layout extra regs))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) (x p g : Label M extra)
    (a b c e : BinaryTree (Label M extra))
    (rep : Represents s.heap none (plug cs (nodeAt d g (nodeAt d p (nodeAt d x a b) c) e)))
    (distinct : AddressesDistinct (plug cs (nodeAt d g (nodeAt d p (nodeAt d x a b) c) e)))
    (cursor : s.ptr 0 = some x.address)
    (topReg : s.ptr 1 = root (plug cs (nodeAt d g (nodeAt d p (nodeAt d x a b) c) e)))
    (parReg : s.ptr 2 = some p.address) (nulReg : s.ptr 5 = none) :
    ∃ t, ExecWithin splayStep s t 47 ∧
      Represents t.heap none (plug cs (nodeAt d x a (nodeAt d p b (nodeAt d g c e)))) ∧
      AddressesDistinct (plug cs (nodeAt d x a (nodeAt d p b (nodeAt d g c e)))) ∧
      t.ptr 0 = some x.address ∧
      t.ptr 1 = root (plug cs (nodeAt d x a (nodeAt d p b (nodeAt d g c e)))) := by
  let s2 := (s.setPtr 3 (some g.address)).setPtr 4 (if d then root e else some p.address)
  obtain ⟨t, runD, repT, distT, curT, topT⟩ :=
    doubleSide_zigZig d s2 cs x p g a b c e rep distinct
      (by simp [s2, cursor]) (by simpa [s2] using topReg) (by simp [s2, parReg]) (by simp [s2])
  exact ⟨t, splayStep_to_double d d s cs p g (nodeAt d x a b) c e rep distinct parReg nulReg runD,
    repT, distT, curT, topT⟩

/-- **Zig-zag step**: when `x` and its parent `p` lie on opposite sides (`!d` and `d`) of `p` and
grandparent `g`, `splayStep` rotates `p` then `g` in at most 47 instructions, promoting `x` two
levels. -/
theorem splayStep_zigZag (d : Bool) (s : State M (layout extra regs))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) (x p g : Label M extra)
    (a b c e : BinaryTree (Label M extra))
    (rep : Represents s.heap none (plug cs (nodeAt d g (nodeAt (!d) p (nodeAt (!d) x a b) c) e)))
    (distinct : AddressesDistinct (plug cs (nodeAt d g (nodeAt (!d) p (nodeAt (!d) x a b) c) e)))
    (cursor : s.ptr 0 = some x.address)
    (topReg : s.ptr 1 = root (plug cs (nodeAt d g (nodeAt (!d) p (nodeAt (!d) x a b) c) e)))
    (parReg : s.ptr 2 = some p.address) (nulReg : s.ptr 5 = none) :
    ∃ t, ExecWithin splayStep s t 47 ∧
      Represents t.heap none (plug cs (nodeAt d x (nodeAt (!d) p b c) (nodeAt d g a e))) ∧
      AddressesDistinct (plug cs (nodeAt d x (nodeAt (!d) p b c) (nodeAt d g a e))) ∧
      t.ptr 0 = some x.address ∧
      t.ptr 1 = root (plug cs (nodeAt d x (nodeAt (!d) p b c) (nodeAt d g a e))) := by
  let s2 := (s.setPtr 3 (some g.address)).setPtr 4 (if d then root e else some p.address)
  obtain ⟨t, runD, repT, distT, curT, topT⟩ :=
    doubleSide_zigZag d s2 cs x p g a b c e rep distinct
      (by simp [s2, cursor]) (by simpa [s2] using topReg) (by simp [s2, parReg])
  exact ⟨t, splayStep_to_double d (!d) s cs p g (nodeAt (!d) x a b) c e rep distinct parReg nulReg
    runD, repT, distT, curT, topT⟩

end Cslib.DataStructure.SplayTree.PointerMachine
