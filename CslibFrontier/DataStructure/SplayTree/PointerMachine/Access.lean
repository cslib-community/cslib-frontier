/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.PointerMachine.Splay
public import CslibFrontier.DataStructure.SearchTree.PointerMachine.Structured.Seek
public import CslibFrontier.DataStructure.SplayTree.AccessLemma

/-!
# Pointer-machine self-adjusting splay access

This module combines parent-preserving search (`SearchTree.PointerMachine.Structured.seek`) with
bottom-up splaying (`splayUp`) to implement `splayAccess` ([SleatorTarjan1985b], Section 3,
pp. 660–661, Figure 6) as a concrete pointer-machine program over
`SearchTree.PointerMachine.layout`.

On an empty tree `splayAccess` halts in `O(1)` instructions without modifying the heap. On any
nonempty tree (without assuming `Ordered`), `splayAccess` searches for the query key in data
register `0`, falls back to the last non-empty node visited when the search terminates at an empty
child, and splays that node to the root (`top`). The resulting tree agrees identically with
`Cslib.DataStructure.SplayTree.splay` on keys, preserves all node addresses and extra scalar
payload fields, allocates zero heap nodes, and executes in at most `36 * rotations + 21` flat
pointer-machine instructions (including `halt`), which is at most `57 * splayCost`.

## Main definitions

* `splayAfterSeek`: post-search fallback and splay phase.
* `splayAccess`: structured pointer-machine splay-access program.
* `SplayAccessResult`: named postcondition bundling `Represents`, `AddressesDistinct`, exact
  functional agreement with `SplayTree.splay`, address preservation, register updates, zero
  allocation, and preservation of all scalar payloads.

## Main results

* `splayAccess_correct`: structured execution bound `≤ 36 * rotations + 20` and `SplayAccessResult`.
* `splayAccess_executes`: assembled halting program execution bound `≤ 36 * rotations + 21` (and
  `≤ 57 * splayCost`) and `SplayAccessResult`.
* `mem_splayAccess_program`: every instruction in `(splayAccess lt).program` is allocation-free,
  operation-free, data-store-free, and uses only the supplied comparison test `lt`.

## References

* [SleatorTarjan1985b] Daniel Dominic Sleator and Robert Endre Tarjan,
  *Self-Adjusting Binary Search Trees*, Journal of the ACM 32(3), Sections 2–3, pp. 654–662, 1985.
-/

public section

namespace Cslib.DataStructure.SplayTree.PointerMachine

open Cslib.PointerMachine
open Cslib.DataStructure.SearchTree.PointerMachine
open Cslib.Program (ExecWithin.seq ExecWithin.skip ExecWithin.branch_pos ExecWithin.branch_neg)

variable {M : Model} {extra regs : ℕ}

/-! ### Program Definition and Instruction Properties -/

open Register in
/-- Post-search phase: fall back from a null `cur` to `par`, then splay if `cur` is nonnull. -/
@[expose] def splayAfterSeek : Code M (layout extra regs) := pm[
  nul ← null;
  if cur = nul then [ cur ← par ];
  if cur ≠ nul then [ ⟪splayUp⟫ ] ]

open SearchTree.PointerMachine.Structured renaming seek → seekParent in
open Register in
/-- Self-adjusting splay access for the query key in data register `0`: search from `top`
retaining the parent in `par`, fall back to `par` on an unsuccessful search, and splay the reached
node to the root (`top`). On an empty tree both `cur` and `par` are null and the program halts
without splaying. -/
@[expose] def splayAccess (lt : M.Test) : Code M (layout extra regs) := pm[
  cur ← top;
  ⟪seekParent lt⟫;
  ⟪splayAfterSeek⟫ ]

@[simp] theorem splayAccess_keepsSize (lt : M.Test) :
    (splayAccess (M := M) (extra := extra) (regs := regs) lt).KeepsSize := by
  simp [splayAccess, splayAfterSeek, SearchTree.PointerMachine.Structured.seek,
    SearchTree.PointerMachine.Structured.seekStep, Op.creates]

@[simp] theorem splayAccess_dataDests (lt : M.Test) :
    (splayAccess (M := M) (extra := extra) (regs := regs) lt).dataDests = [1] := by
  simp [splayAccess, splayAfterSeek, SearchTree.PointerMachine.Structured.seek,
    SearchTree.PointerMachine.Structured.seekStep, Op.dataDest]

@[simp] theorem splayAccess_fieldDests (lt : M.Test) :
    (splayAccess (M := M) (extra := extra) (regs := regs) lt).fieldDests = [] := by
  simp [splayAccess, splayAfterSeek, SearchTree.PointerMachine.Structured.seek,
    SearchTree.PointerMachine.Structured.seekStep, Op.fieldDest]

/-- Instruction cleanliness predicate used to characterize `(splayAccess lt).program`. -/
private def CleanInstr (lt : M.Test) (i : Instr M (layout extra regs)) : Prop :=
  (∀ r, i ≠ .create r) ∧ (∀ o d a b, i ≠ .op o d a b) ∧
    (∀ f b s, i ≠ .storeData f b s) ∧ (∀ p a b l, i = .ifTest p a b l → p = lt)

private def CleanCode (lt : M.Test) : Code M (layout extra regs) → Prop
  | .skip => True
  | .op o => CleanInstr lt o.instr
  | .seq c₁ c₂ => CleanCode lt c₁ ∧ CleanCode lt c₂
  | .branch t c₁ c₂ => (∀ l, CleanInstr lt (t.instr l)) ∧ CleanCode lt c₁ ∧ CleanCode lt c₂
  | .loop t body | .loopUntil t body => (∀ l, CleanInstr lt (t.instr l)) ∧ CleanCode lt body

private theorem cleanCode_assemble {lt : M.Test} {c : Code M (layout extra regs)}
    (hc : CleanCode lt c) (pc : ℕ) {i : Instr M (layout extra regs)} (hi : i ∈ c.assemble pc) :
    CleanInstr lt i := by
  induction c generalizing pc with
  | skip => simp [Code.assemble, Program.Code.assemble] at hi
  | op o =>
    simp only [Code.assemble, Program.Code.assemble, flatMachine, List.mem_singleton] at hi
    exact hi ▸ hc
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [Code.assemble, Program.Code.assemble, List.mem_append] at hi
    exact hi.elim (ih₁ hc.1 pc) (ih₂ hc.2 _)
  | branch t c₁ c₂ ih₁ ih₂ =>
    simp only [Code.assemble, Program.Code.assemble, flatMachine, List.mem_append,
      List.mem_cons] at hi
    rcases hi with (rfl | hi) | (rfl | hi)
    · exact hc.1 _
    · exact ih₂ hc.2.2 _ hi
    · simp [CleanInstr]
    · exact ih₁ hc.2.1 _ hi
  | loop t body ih =>
    simp only [Code.assemble, Program.Code.assemble, flatMachine, List.mem_append,
      List.mem_cons] at hi
    rcases hi with (rfl | rfl | hi) | (rfl | hi)
    · exact hc.1 _
    · simp [CleanInstr]
    · exact ih hc.2 _ hi
    · simp [CleanInstr]
    · cases hi
  | loopUntil t body ih =>
    simp only [Code.assemble, Program.Code.assemble, flatMachine, List.mem_append,
      List.mem_cons] at hi
    rcases hi with (rfl | hi) | (rfl | hi)
    · exact hc.1 _
    · exact ih hc.2 _ hi
    · simp [CleanInstr]
    · cases hi

/-- Every instruction in `(splayAccess lt).program` allocates no records, invokes no scalar
operations, writes no scalar fields, and tests only `lt`. -/
theorem mem_splayAccess_program (lt : M.Test) {i : Instr M (layout extra regs)}
    (hi : i ∈ (splayAccess (M := M) (extra := extra) (regs := regs) lt).program) :
    (∀ r, i ≠ .create r) ∧ (∀ o d a b, i ≠ .op o d a b) ∧
      (∀ f b s, i ≠ .storeData f b s) ∧ (∀ p a b l, i = .ifTest p a b l → p = lt) := by
  simp only [Code.program, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · refine cleanCode_assemble (lt := lt) (c := splayAccess lt) ?_ 0 hi
    have hRot (b : Bool) : CleanCode lt (rotateAndReconnect (M := M) (extra := extra)
        (regs := regs) b) := by
      simp [CleanCode, CleanInstr, rotateAndReconnect,
        SearchTree.PointerMachine.Structured.rotate,
        SearchTree.PointerMachine.Structured.rotateFields,
        SearchTree.PointerMachine.Structured.reconnect, Op.instr, Test.instr]
    have hDbl (b : Bool) : CleanCode lt (doubleSide (M := M) (extra := extra)
        (regs := regs) b) := by
      simp [CleanCode, CleanInstr, doubleSide, hRot, Op.instr, Test.instr]
    simp [CleanCode, CleanInstr, splayAccess, splayAfterSeek,
      SearchTree.PointerMachine.Structured.seek,
      SearchTree.PointerMachine.Structured.seekStep, splayUp, splayStep, hRot, hDbl,
      Op.instr, Test.instr]
    tauto
  · simp

/-! ### Correspondence Between `SeekResult` and `SplayTree.focusSearch` -/

section AccessCorrectness

variable [LinearOrder M.Value]

/-- Lifting a `focusSearch` result upward along a `SearchPath`: every ancestor comparison chooses
the nonempty child containing the reached focus. -/
private theorem focusSearch_plug_of_searchPath {q : M.Value}
    (cs : List (SearchTree.PointerMachine.Frame M extra))
    {t : BinaryTree (Label M extra)} {ctx : List (SplayTree.Frame M.Value)}
    {f : SplayTree.Focus M.Value}
    (hpath : SearchPath q cs)
    (hf : SplayTree.focusSearch q (keys t) (cs.map toKeyFrame ++ ctx) = some f) :
    SplayTree.focusSearch q (keys (SearchTree.PointerMachine.plug cs t)) ctx = some f := by
  induction cs generalizing t with
  | nil => exact hf
  | cons frame cs ih =>
    cases frame with
    | left a r =>
      refine ih hpath.2 ?_
      simp only [keys, BinaryTree.map, SplayTree.focusSearch, hpath.1, ↓reduceIte]
      simpa only [List.map_cons, List.cons_append, toKeyFrame, keys, Option.some_or] using
        congrArg (Option.or · (some ⟨a.data 0, keys t, keys r, cs.map toKeyFrame ++ ctx⟩)) hf
    | right l a =>
      refine ih hpath.2 ?_
      have hnot : ¬ q < a.data 0 := lt_asymm hpath.1
      simp only [keys, BinaryTree.map, SplayTree.focusSearch, hnot, hpath.1, ↓reduceIte]
      simpa only [List.map_cons, List.cons_append, toKeyFrame, keys, Option.some_or] using
        congrArg (Option.or · (some ⟨a.data 0, keys l, keys t, cs.map toKeyFrame ++ ctx⟩)) hf

/-- Whole-tree, functional, and register guarantees after one `splayAccess` execution. -/
structure SplayAccessResult (s t : State M (layout extra regs))
    (original result : BinaryTree (Label M extra)) : Prop where
  /-- The restructured tree is validly represented on the final heap with null external parent. -/
  rep : Represents t.heap none result
  /-- Distinct node addresses are preserved. -/
  distinct : AddressesDistinct result
  /-- Forgetting addresses and payloads matches `SplayTree.splay` identically. -/
  keys_eq : keys result = (SplayTree.splay (s.data 0) (keys original)).tree
  /-- The set of heap addresses belonging to the tree is unchanged. -/
  addresses_eq : addresses result = addresses original
  /-- Global root register `top` (`ptr 1`) points to the new root (or `none` if empty). -/
  root : t.ptr 1 = SearchTree.PointerMachine.root result
  /-- Cursor register `cur` (`ptr 0`) points to the new root (or `none` if empty). -/
  cursor : t.ptr 0 = SearchTree.PointerMachine.root result
  /-- Zero heap nodes are allocated. -/
  size : t.heap.length = s.heap.length
  /-- Every scalar register except comparison scratch `data 1` (including query `data 0` and all
  client registers) is preserved. -/
  data : ∀ i, i ≠ 1 → t.data i = s.data i
  /-- Every key and extra payload field at every heap address is preserved. -/
  payload : ∀ (a : ℕ) (f : Fin (extra + 1)),
    (t.heap[a]?).map (fun n => n.data f) = (s.heap[a]?).map (fun n => n.data f)

open Register in
/-- Finish `splayAfterSeek` once `cur` holds a nonnull focus `x` in context `cs'` matching
`SplayTree.focusSearch`. -/
private theorem splayAfterSeek_nonempty (q : M.Value)
    (a b : State M (layout extra regs))
    (tree : BinaryTree (Label M extra)) (x : Label M extra)
    (l r : BinaryTree (Label M extra)) (cs' : List (SearchTree.PointerMachine.Frame M extra))
    (hwhole : tree = SearchTree.PointerMachine.plug cs' (.node x l r))
    (hfocus : SplayTree.focusSearch q (keys tree) [] =
      some ⟨x.data 0, keys l, keys r, cs'.map toKeyFrame⟩)
    (hrepB : Represents b.heap none tree) (distinct : AddressesDistinct tree)
    (hcurB : b.ptr 0 = some x.address) (htopB : b.ptr 1 = root tree) (hnulB : b.ptr 5 = none)
    (hBr : ExecWithin (pm[if cur = nul then [cur ← par]]) (a.setPtr 5 none) b 2) :
    ∃ t result,
      ExecWithin splayAfterSeek a t (28 * (SplayTree.splay q (keys tree)).rotations + 8) ∧
      Represents t.heap none result ∧ AddressesDistinct result ∧
      keys result = (SplayTree.splay q (keys tree)).tree ∧
      addresses result = addresses tree ∧
      t.ptr 1 = root result ∧ t.ptr 0 = root result := by
  have hrot : cs'.length = (SplayTree.splay q (keys tree)).rotations := by
    simp only [SplayTree.splay, hfocus, SplayTree.rotations_splayUp, List.length_map]
  obtain ⟨t, runUp, repT, distT, curT, topT, -, -, -⟩ :=
    splayUp_correct b x l r cs' (hwhole ▸ hrepB) (hwhole ▸ distinct) hcurB (hwhole ▸ htopB)
  have hnotNul : ¬(Test.ptrEq 0 5 : Test M (layout extra regs)).Holds b := by
    simp [Test.Holds, hcurB, hnulB]
  have runRest : ExecWithin (pm[if cur ≠ nul then [⟪splayUp⟫]]) b t (28 * cs'.length + 5) :=
    (ExecWithin.branch_neg hnotNul runUp).mono (by omega)
  have hFull : ExecWithin splayAfterSeek a t
      (28 * (SplayTree.splay q (keys tree)).rotations + 8) :=
    (ExecWithin.seq (ExecWithin.op_eq rfl) (ExecWithin.seq hBr runRest)).mono (by omega)
  refine ⟨t, splayUpTree x l r cs', hFull, repT, distT, ?_, ?_, by simp [topT], by simp [curT]⟩
  · rw [keys_splayUpTree]
    simp only [SplayTree.splay, hfocus]
  · rw [addresses_splayUpTree, ← hwhole]

open Register in
/-- Post-search phase: given the output of `seek`, `splayAfterSeek` restores the splayed tree
matching `SplayTree.splay` in at most `28 * rotations + 8` instructions. -/
private theorem splayAfterSeek_correct (q : M.Value)
    (a : State M (layout extra regs)) (tree focus : BinaryTree (Label M extra))
    (cs : List (SearchTree.PointerMachine.Frame M extra))
    (rep : Represents a.heap none tree) (distinct : AddressesDistinct tree)
    (curReg : a.ptr 0 = root focus) (topReg : a.ptr 1 = root tree)
    (parReg : a.ptr 2 = contextParent cs)
    (whole : tree = SearchTree.PointerMachine.plug cs focus)
    (path : SearchPath q cs)
    (stop : match focus with | .nil => True | .node x _ _ => x.data 0 = q) :
    ∃ t result,
      ExecWithin splayAfterSeek a t (28 * (SplayTree.splay q (keys tree)).rotations + 8) ∧
      Represents t.heap none result ∧ AddressesDistinct result ∧
      keys result = (SplayTree.splay q (keys tree)).tree ∧
      addresses result = addresses tree ∧
      t.ptr 1 = root result ∧ t.ptr 0 = root result := by
  let a1 := a.setPtr 5 none
  cases focus with
  | node x l r =>
    have hnotNul : ¬(Test.ptrEq 0 5 : Test M (layout extra regs)).Holds a1 := by
      simp [Test.Holds, a1, curReg, root]
    have hBr : ExecWithin (pm[if cur = nul then [cur ← par]]) a1 a1 2 :=
      ExecWithin.branch_neg hnotNul (ExecWithin.skip (T := 0))
    have hf0 : SplayTree.focusSearch q (keys (.node x l r)) (cs.map toKeyFrame ++ []) =
        some ⟨x.data 0, keys l, keys r, cs.map toKeyFrame⟩ := by
      simp [keys, BinaryTree.map, SplayTree.focusSearch, stop]
    have hfocus := whole.symm ▸ focusSearch_plug_of_searchPath cs path hf0
    exact splayAfterSeek_nonempty q a a1 tree x l r cs whole hfocus rep distinct
      (by simp [a1, curReg, root]) (by simpa [a1] using topReg) (by simp [a1]) hBr
  | nil =>
    have hisNul : (Test.ptrEq 0 5 : Test M (layout extra regs)).Holds a1 := by
      simp [Test.Holds, a1, curReg, root]
    let a2 := a1.setPtr 0 (contextParent cs)
    have movPar : (Op.movePtr 0 2 : Op M (layout extra regs)).effect a1 = a2 := by
      simp [pm_simps, a1, a2, parReg]
    have hBr : ExecWithin (pm[if cur = nul then [cur ← par]]) a1 a2 2 :=
      ExecWithin.branch_pos hisNul (ExecWithin.op_eq movPar)
    cases cs with
    | nil =>
      subst whole
      have hisNul2 : (Test.ptrEq 0 5 : Test M (layout extra regs)).Holds a2 := by
        simp [Test.Holds, a2, a1, contextParent]
      have runSkip : ExecWithin (pm[if cur ≠ nul then [⟪splayUp⟫]]) a2 a2 1 :=
        ExecWithin.branch_pos hisNul2 (ExecWithin.skip (T := 0))
      have hFull : ExecWithin splayAfterSeek a a2
          (28 * (SplayTree.splay q (keys (.nil : BinaryTree (Label M extra)))).rotations + 8) :=
        (ExecWithin.seq (ExecWithin.op_eq rfl) (ExecWithin.seq hBr runSkip)).mono (by omega)
      exact ⟨a2, .nil, hFull, trivial, AddressesDistinct.nil, rfl, rfl,
        by simpa [a2, a1, SearchTree.PointerMachine.plug, root] using topReg,
        by simp [a2, contextParent, root]⟩
    | cons frame cs' =>
      cases frame with
      | left x r =>
        have hf0 : SplayTree.focusSearch q (keys (.node x .nil r)) (cs'.map toKeyFrame ++ []) =
            some ⟨x.data 0, .nil, keys r, cs'.map toKeyFrame⟩ := by
          simp [keys, BinaryTree.map, SplayTree.focusSearch, path.1]
        have hfocus := whole.symm ▸ focusSearch_plug_of_searchPath cs' path.2 hf0
        exact splayAfterSeek_nonempty q a a2 tree x .nil r cs' whole hfocus rep distinct
          (by simp [a2, contextParent]) (by simpa [a2, a1] using topReg) (by simp [a2, a1]) hBr
      | right l x =>
        have hnot : ¬ q < x.data 0 := lt_asymm path.1
        have hf0 : SplayTree.focusSearch q (keys (.node x l .nil)) (cs'.map toKeyFrame ++ []) =
            some ⟨x.data 0, keys l, .nil, cs'.map toKeyFrame⟩ := by
          simp [keys, BinaryTree.map, SplayTree.focusSearch, hnot, path.1]
        have hfocus := whole.symm ▸ focusSearch_plug_of_searchPath cs' path.2 hf0
        exact splayAfterSeek_nonempty q a a2 tree x l .nil cs' whole hfocus rep distinct
          (by simp [a2, contextParent]) (by simpa [a2, a1] using topReg) (by simp [a2, a1]) hBr

/-- **Structured pointer-machine splay access**: executes `splayAccess lt` on any represented
tree (empty or nonempty, without assuming `Ordered`) in at most
`36 * (SplayTree.splay (s.data 0) (keys tree)).rotations + 20` instructions, matching
`SplayTree.splay` identically on keys while preserving all node addresses and scalar payloads. -/
theorem splayAccess_correct (lt : M.Test)
    (compare : ∀ a b, M.evalTest lt a b = decide (a < b))
    (s : State M (layout extra regs)) (tree : BinaryTree (Label M extra))
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree) :
    ∃ t result,
      ExecWithin (splayAccess lt) s t
        (36 * (SplayTree.splay (s.data 0) (keys tree)).rotations + 20) ∧
      SplayAccessResult s t tree result := by
  let s1 := s.setPtr 0 (root tree)
  have hcur : (Op.movePtr 0 1 : Op M (layout extra regs)).effect s = s1 := by
    simp [pm_simps, s1, topReg]
  obtain ⟨a, cs, focus, runSeek, seekRes⟩ :=
    SearchTree.PointerMachine.Structured.seek_correct lt compare s1 tree rep (by simp [s1])
  have topA : a.ptr 1 = root tree :=
    (seekRes.ptr 1 (by simp [layout]) (by simp [layout]) (by simp [layout])).trans
      (by simpa [s1] using topReg)
  obtain ⟨t, result, runAfter, repT, distT, keysT, addrT, topT, curT⟩ :=
    splayAfterSeek_correct (s.data 0) a tree focus cs
      (seekRes.heap.symm ▸ rep) distinct seekRes.cursor topA seekRes.parent
      seekRes.reconstruction seekRes.path (by cases focus <;> exact seekRes.stop)
  have hvis : SearchTree.searchVisits (s.data 0) (keys tree) ≤
      (SplayTree.splay (s.data 0) (keys tree)).rotations + 1 := by
    cases tree with
    | nil => simp [keys, BinaryTree.map, SearchTree.searchVisits]
    | node v l r =>
      have := SplayTree.rotations_splay_add_one_eq_searchVisits
        (t := keys (BinaryTree.node v l r)) (by simp [keys, BinaryTree.map]) (s.data 0)
      omega
  have runFull : ExecWithin (splayAccess lt) s t
      (36 * (SplayTree.splay (s.data 0) (keys tree)).rotations + 20) :=
    (ExecWithin.seq (ExecWithin.op_eq hcur) (ExecWithin.seq runSeek runAfter)).mono (by
      simp only [s1, State.data_setPtr] at hvis ⊢; omega)
  exact ⟨t, result, runFull, repT, distT, keysT, addrT, topT, curT,
    runFull.length_eq (splayAccess_keepsSize lt),
    fun i hi => runFull.data_keep [1] (by simp) (by simpa using hi),
    fun addr f => runFull.field_keep (splayAccess_keepsSize lt) (by simp) addr⟩

/-- **Assembled halting pointer-machine splay access**: `(splayAccess lt).program` runs from
`s.pc = 0` to halt in `time ≤ 36 * rotations + 21 ≤ 57 * splayCost` flat pointer-machine
instructions (including `halt`), producing `SplayAccessResult`. -/
theorem splayAccess_executes (lt : M.Test)
    (compare : ∀ a b, M.evalTest lt a b = decide (a < b))
    (s : State M (layout extra regs)) (tree : BinaryTree (Label M extra))
    (rep : Represents s.heap none tree) (distinct : AddressesDistinct tree)
    (topReg : s.ptr 1 = root tree) (pc : s.pc = 0) :
    ∃ t result time,
      Executes (splayAccess lt).program s t time ∧
      time ≤ 36 * (SplayTree.splay (s.data 0) (keys tree)).rotations + 21 ∧
      time ≤ 57 * SplayTree.splayCost (SplayTree.splay (s.data 0) (keys tree)) ∧
      SplayAccessResult s t tree result := by
  obtain ⟨t, result, run, res⟩ := splayAccess_correct lt compare s tree rep distinct topReg
  obtain ⟨time, hbound, exec⟩ := run.executes pc
  have hrot_le : (SplayTree.splay (s.data 0) (keys tree)).rotations ≤
      SplayTree.splayCost (SplayTree.splay (s.data 0) (keys tree)) :=
    SplayTree.rotations_le_splayCost _
  have hone_le : 1 ≤ SplayTree.splayCost (SplayTree.splay (s.data 0) (keys tree)) :=
    SplayTree.one_le_splayCost _
  exact ⟨{ t with pc := (splayAccess lt).size }, result, time, exec, hbound, by omega,
    res.rep, res.distinct, res.keys_eq, res.addresses_eq, res.root, res.cursor, res.size,
    res.data, res.payload⟩

end AccessCorrectness

end Cslib.DataStructure.SplayTree.PointerMachine
