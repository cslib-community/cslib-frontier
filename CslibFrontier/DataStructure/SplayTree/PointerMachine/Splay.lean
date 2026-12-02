/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.PointerMachine.Step
public import CslibFrontier.DataStructure.SplayTree.Basic

/-!
# Pointer-machine bottom-up splaying loop

This module implements bottom-up splaying (`splayUp`, [SleatorTarjan1985b], Section 2,
pp. 655–656, Figure 3) as a structured pointer-machine loop built from `splayStep`, and proves
exact structural correspondence with `Cslib.DataStructure.SplayTree.splayUp`.

Starting from a focused node in `cur` within an ancestor context `cs`, `splayUp` repeatedly runs
`splayStep` until `cur[parent]` becomes `null`, taking at most `28 * cs.length + 3` pointer-machine
instructions, allocating zero heap records, and preserving all scalar registers and heap payloads.

## Main definitions

* `toKeyFrame`: forget ghost addresses and extra payloads of a pointer-machine ancestor `Frame`,
  yielding a `SplayTree.Frame`.
* `splayUpTree`: ghost-labelled bottom-up splaying preserving every node's address and payload.
* `splayUp`: structured pointer-machine bottom-up splay loop.

## Main results

* `keys_splayUpTree`, `root_splayUpTree`, `addresses_splayUpTree`: `splayUpTree` agrees with
  `SplayTree.splayUp` on keys, places the focused node at the root, and preserves the address set.
* `splayUp_correct`: `splayUp` implements `splayUpTree` in at most `28 * cs.length + 3`
  instructions, restoring `Represents` and `AddressesDistinct` and preserving all scalar data.

## References

* [SleatorTarjan1985b] Daniel Dominic Sleator and Robert Endre Tarjan,
  *Self-Adjusting Binary Search Trees*, Journal of the ACM 32(3), Section 2, pp. 655–656, 1985.
-/

public section

namespace Cslib.DataStructure.SplayTree.PointerMachine

open Cslib.PointerMachine
open Cslib.DataStructure.SearchTree.PointerMachine
open Cslib.Program (ExecWithin.seq)

variable {M : Model} {extra regs : ℕ}

/-! ### Labelled-Tree Splaying Specification -/

/-- Project a pointer-machine ancestor `Frame` to a key-only `SplayTree.Frame`. -/
@[expose] def toKeyFrame :
    SearchTree.PointerMachine.Frame M extra → SplayTree.Frame M.Value
  | .left label r => .left (label.data 0) (keys r)
  | .right l label => .right (keys l) (label.data 0)

/-- Plugging a ghost-labelled tree and forgetting addresses matches `SplayTree.plug`. -/
theorem keys_plug (cs : List (SearchTree.PointerMachine.Frame M extra))
    (t : BinaryTree (Label M extra)) :
    keys (SearchTree.PointerMachine.plug cs t) =
      SplayTree.plug (keys t) (cs.map toKeyFrame) := by
  induction cs generalizing t with
  | nil => rfl
  | cons f cs ih => cases f <;> exact ih _

/-- Ghost-labelled bottom-up splaying corresponding to `SplayTree.splayUp`, retaining exact node
addresses and all extra scalar payload fields. -/
@[expose] def splayUpTree (x : Label M extra) (l r : BinaryTree (Label M extra)) :
    List (SearchTree.PointerMachine.Frame M extra) → BinaryTree (Label M extra)
  | [] => .node x l r
  | [.left p c] => .node x l (.node p r c)
  | [.right c p] => .node x (.node p c l) r
  | .left p c :: .left g d :: cs => splayUpTree x l (.node p r (.node g c d)) cs
  | .right c p :: .right d g :: cs => splayUpTree x (.node p (.node g d c) l) r cs
  | .right a p :: .left g d :: cs => splayUpTree x (.node p a l) (.node g r d) cs
  | .left p c :: .right d g :: cs => splayUpTree x (.node g d l) (.node p r c) cs

/-- Forgetting ghost addresses and payloads turns `splayUpTree` into `SplayTree.splayUp`. -/
theorem keys_splayUpTree (x : Label M extra) (l r : BinaryTree (Label M extra))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) :
    keys (splayUpTree x l r cs) =
      (SplayTree.splayUp (x.data 0) (keys l) (keys r) (cs.map toKeyFrame)).tree := by
  induction l, r, cs using splayUpTree.induct with
  | case1 | case2 | case3 => rfl
  | case4 _ _ _ _ _ _ _ ih | case5 _ _ _ _ _ _ _ ih
  | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ _ _ _ _ ih =>
    simpa only [splayUpTree, List.map_cons, toKeyFrame, SplayTree.splayUp, keys,
      BinaryTree.map] using ih

/-- `splayUpTree` places the focused node `x` at the root. -/
@[simp] theorem root_splayUpTree (x : Label M extra) (l r : BinaryTree (Label M extra))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) :
    root (splayUpTree x l r cs) = some x.address := by
  induction l, r, cs using splayUpTree.induct with
  | case1 | case2 | case3 => rfl
  | case4 _ _ _ _ _ _ _ ih | case5 _ _ _ _ _ _ _ ih
  | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ _ _ _ _ ih =>
    simpa only [splayUpTree] using ih

private theorem addresses_plug_congr (cs : List (SearchTree.PointerMachine.Frame M extra))
    {t₁ t₂ : BinaryTree (Label M extra)} (h : addresses t₁ = addresses t₂) :
    addresses (SearchTree.PointerMachine.plug cs t₁) =
      addresses (SearchTree.PointerMachine.plug cs t₂) := by
  rw [addresses_plug, h, ← addresses_plug]

private theorem addresses_node (x : Label M extra) (l r : BinaryTree (Label M extra)) :
    addresses (.node x l r) = Insert.insert x.address (addresses l ∪ addresses r) := rfl

/-- `splayUpTree` preserves the exact address footprint of the tree. -/
theorem addresses_splayUpTree (x : Label M extra) (l r : BinaryTree (Label M extra))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) :
    addresses (splayUpTree x l r cs) =
      addresses (SearchTree.PointerMachine.plug cs (.node x l r)) := by
  induction l, r, cs using splayUpTree.induct with
  | case1 => rfl
  | case2 | case3 =>
    simp only [splayUpTree, SearchTree.PointerMachine.plug, addresses_node,
      Finset.insert_union, Finset.union_insert, Finset.union_assoc, Finset.insert_comm]
  | case4 _ _ _ _ _ _ _ ih | case5 _ _ _ _ _ _ _ ih
  | case6 _ _ _ _ _ _ _ ih | case7 _ _ _ _ _ _ _ ih =>
    refine ih.trans (addresses_plug_congr _ ?_)
    ext z
    simp only [addresses_node, Finset.mem_insert, Finset.mem_union]
    tauto

/-! ### Pointer-Machine Bottom-Up Splay Loop -/

open Register in
/-- Bottom-up splaying program: promote the node in `cur` to the overall root via `zig`, `zig-zig`,
and `zig-zag` steps while updating `top`. -/
@[expose] def splayUp : Code M (layout extra regs) := pm[
  nul ← null;
  par ← cur[parent];
  while par ≠ nul do [
    ⟪splayStep⟫;
    nul ← null;
    par ← cur[parent]
  ] ]

@[simp] theorem splayUp_keepsSize :
    (splayUp (M := M) (extra := extra) (regs := regs)).KeepsSize := by
  simp [splayUp, Op.creates]

@[simp] theorem splayUp_dataDests :
    (splayUp (M := M) (extra := extra) (regs := regs)).dataDests = [] := by
  simp [splayUp, Op.dataDest]

@[simp] theorem splayUp_fieldDests :
    (splayUp (M := M) (extra := extra) (regs := regs)).fieldDests = [] := by
  simp [splayUp, Op.fieldDest]

open Register in
/-- The loop body of `splayUp`. -/
private abbrev splayLoop : Code M (layout extra regs) := pm[
  while par ≠ nul do [
    ⟪splayStep⟫;
    nul ← null;
    par ← cur[parent]
  ] ]

/-- Factor one iteration of `splayLoop` followed by restoring `nul` and reloading `par`. -/
private theorem splayLoop_iter_step {x : Label M extra}
    {l' r' : BinaryTree (Label M extra)}
    {cs cs' : List (SearchTree.PointerMachine.Frame M extra)}
    {s : State M (layout extra regs)} {stepCost : ℕ}
    {P : State M (layout extra regs) → Prop}
    (notNul : ¬(Test.ptrEq 2 5 : Test M (layout extra regs)).Holds s)
    (hStep : ∃ u, ExecWithin splayStep s u stepCost ∧
      Represents u.heap none (SearchTree.PointerMachine.plug cs' (.node x l' r')) ∧
      AddressesDistinct (SearchTree.PointerMachine.plug cs' (.node x l' r')) ∧
      u.ptr 0 = some x.address ∧
      u.ptr 1 = root (SearchTree.PointerMachine.plug cs' (.node x l' r')))
    (hNext : ∀ v,
      Represents v.heap none (SearchTree.PointerMachine.plug cs' (.node x l' r')) →
      AddressesDistinct (SearchTree.PointerMachine.plug cs' (.node x l' r')) →
      v.ptr 0 = some x.address →
      v.ptr 1 = root (SearchTree.PointerMachine.plug cs' (.node x l' r')) →
      v.ptr 2 = contextParent cs' → v.ptr 5 = none →
      WP splayLoop v fun t n => n ≤ 28 * cs'.length + 1 ∧ P t)
    (hBound : stepCost + 4 + 28 * cs'.length ≤ 28 * cs.length) :
    WP splayLoop s fun t n => n ≤ 28 * cs.length + 1 ∧ P t := by
  obtain ⟨u, runStep, repU, distU, curU, topU⟩ := hStep
  refine Program.WP.loopUntil_iter notNul ?_
  refine Program.WP.seq (WP.of_execWithin runStep fun m hm => ?_)
  have hxRec := ((represents_plug_iff ..).mp repU).1.1
  pm_exec [State.deref_of_ptr curU, hxRec, record]
  refine (hNext _ (by exact repU) distU (by simp [curU]) (by simpa using topU)
    (by simp) (by simp)).mono ?_
  rintro t n ⟨hn, hP⟩
  exact ⟨by omega, hP⟩

private theorem splayLoop_wp (x : Label M extra) (l r : BinaryTree (Label M extra))
    (cs : List (SearchTree.PointerMachine.Frame M extra)) (s : State M (layout extra regs))
    (rep : Represents s.heap none (SearchTree.PointerMachine.plug cs (.node x l r)))
    (distinct : AddressesDistinct (SearchTree.PointerMachine.plug cs (.node x l r)))
    (cursor : s.ptr 0 = some x.address)
    (topReg : s.ptr 1 = root (SearchTree.PointerMachine.plug cs (.node x l r)))
    (parReg : s.ptr 2 = contextParent cs) (nulReg : s.ptr 5 = none) :
    WP splayLoop s fun t n =>
      n ≤ 28 * cs.length + 1 ∧
      Represents t.heap none (splayUpTree x l r cs) ∧
      AddressesDistinct (splayUpTree x l r cs) ∧
      t.ptr 0 = some x.address ∧ t.ptr 1 = some x.address := by
  induction l, r, cs using splayUpTree.induct generalizing s with
  | case1 l r =>
    exact Program.WP.loopUntil_exit (by simp [Test.Holds, parReg, nulReg, contextParent])
      ⟨by omega, rep, distinct, cursor,
        by simpa [SearchTree.PointerMachine.plug, root] using topReg⟩
  | case2 l r p c =>
    refine splayLoop_iter_step (cs := [.left p c]) (cs' := []) (x := x) (l' := l)
      (r' := .node p r c) (by simp [Test.Holds, parReg, nulReg, contextParent])
      (splayStep_zig false s x p l r c rep distinct cursor topReg parReg nulReg)
      (fun v rv dv cv tv pv nv =>
        Program.WP.loopUntil_exit (by simp [Test.Holds, pv, nv, contextParent])
          ⟨by omega, rv, dv, cv, by simpa [SearchTree.PointerMachine.plug, root] using tv⟩)
      (by simp)
  | case3 l r c p =>
    refine splayLoop_iter_step (cs := [.right c p]) (cs' := []) (x := x)
      (l' := .node p c l) (r' := r) (by simp [Test.Holds, parReg, nulReg, contextParent])
      (splayStep_zig true s x p r l c rep distinct cursor topReg parReg nulReg)
      (fun v rv dv cv tv pv nv =>
        Program.WP.loopUntil_exit (by simp [Test.Holds, pv, nv, contextParent])
          ⟨by omega, rv, dv, cv, by simpa [SearchTree.PointerMachine.plug, root] using tv⟩)
      (by simp)
  | case4 l r p c g d cs ih =>
    refine splayLoop_iter_step (cs := .left p c :: .left g d :: cs) (cs' := cs) (x := x)
      (l' := l) (r' := .node p r (.node g c d))
      (by simp [Test.Holds, parReg, nulReg, contextParent])
      (splayStep_zigZig false s cs x p g l r c d rep distinct cursor topReg parReg nulReg)
      (fun v rv dv cv tv pv nv => ih v rv dv cv tv pv nv)
      (by simp only [List.length_cons]; omega)
  | case5 l r c p d g cs ih =>
    refine splayLoop_iter_step (cs := .right c p :: .right d g :: cs) (cs' := cs) (x := x)
      (l' := .node p (.node g d c) l) (r' := r)
      (by simp [Test.Holds, parReg, nulReg, contextParent])
      (splayStep_zigZig true s cs x p g r l c d rep distinct cursor topReg parReg nulReg)
      (fun v rv dv cv tv pv nv => ih v rv dv cv tv pv nv)
      (by simp only [List.length_cons]; omega)
  | case6 l r a p g d cs ih =>
    refine splayLoop_iter_step (cs := .right a p :: .left g d :: cs) (cs' := cs) (x := x)
      (l' := .node p a l) (r' := .node g r d)
      (by simp [Test.Holds, parReg, nulReg, contextParent])
      (splayStep_zigZag false s cs x p g r l a d rep distinct cursor topReg parReg nulReg)
      (fun v rv dv cv tv pv nv => ih v rv dv cv tv pv nv)
      (by simp only [List.length_cons]; omega)
  | case7 l r p c d g cs ih =>
    refine splayLoop_iter_step (cs := .left p c :: .right d g :: cs) (cs' := cs) (x := x)
      (l' := .node g d l) (r' := .node p r c)
      (by simp [Test.Holds, parReg, nulReg, contextParent])
      (splayStep_zigZag true s cs x p g l r c d rep distinct cursor topReg parReg nulReg)
      (fun v rv dv cv tv pv nv => ih v rv dv cv tv pv nv)
      (by simp only [List.length_cons]; omega)

/-- **Bottom-up splay correctness**: starting with `cur` at a focused node `x` in context `cs`,
`splayUp` implements `splayUpTree` in at most `28 * cs.length + 3` instructions, allocating zero
heap nodes and preserving all scalar registers and heap data fields. -/
theorem splayUp_correct (s : State M (layout extra regs))
    (x : Label M extra) (l r : BinaryTree (Label M extra))
    (cs : List (SearchTree.PointerMachine.Frame M extra))
    (rep : Represents s.heap none (SearchTree.PointerMachine.plug cs (.node x l r)))
    (distinct : AddressesDistinct (SearchTree.PointerMachine.plug cs (.node x l r)))
    (cursor : s.ptr 0 = some x.address)
    (topReg : s.ptr 1 = root (SearchTree.PointerMachine.plug cs (.node x l r))) :
    ∃ t, ExecWithin splayUp s t (28 * cs.length + 3) ∧
      Represents t.heap none (splayUpTree x l r cs) ∧
      AddressesDistinct (splayUpTree x l r cs) ∧
      t.ptr 0 = some x.address ∧ t.ptr 1 = some x.address ∧
      t.heap.length = s.heap.length ∧ t.data = s.data ∧
      ∀ (a : ℕ) (f : Fin (extra + 1)),
        (t.heap[a]?).map (fun n => n.data f) = (s.heap[a]?).map (fun n => n.data f) := by
  have hxRec := ((represents_plug_iff ..).mp rep).1.1
  have core : ∃ t, ExecWithin splayUp s t (28 * cs.length + 3) ∧
      Represents t.heap none (splayUpTree x l r cs) ∧
      AddressesDistinct (splayUpTree x l r cs) ∧
      t.ptr 0 = some x.address ∧ t.ptr 1 = some x.address := by
    apply WP.exists_execWithin
    pm_exec [splayUp, State.deref_of_ptr cursor, hxRec, record]
    refine (splayLoop_wp x l r cs _ (by exact rep) distinct (by simp [cursor])
      (by simpa using topReg) (by simp) (by simp)).mono ?_
    rintro t n ⟨hn, post⟩
    exact ⟨by omega, post⟩
  obtain ⟨t, run, repT, distT, curT, topT⟩ := core
  refine ⟨t, run, repT, distT, curT, topT, run.length_eq splayUp_keepsSize, ?_, fun a f => ?_⟩
  · funext i
    exact run.data_keep [] (by simp) (by simp)
  · exact run.field_keep splayUp_keepsSize (by simp) a

end Cslib.DataStructure.SplayTree.PointerMachine
