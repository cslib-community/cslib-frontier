/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Deque.Lifetime
public import Mathlib.Data.Finset.Sort

/-!
# Physical deque legality and order-isomorphic lifetime synchronization

This module defines legality of keyed physical deque sequences (`Physical.Legal`,
`Physical.drain`), where the same physical key may be deleted and reinserted multiple times, and
builds order-isomorphic correspondences (`Physical.Synchronized`) aligning a drained physical
execution with a signed `LifetimeRow` execution (`Labeled`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Deque.Physical.Legal`, `before`, `drain`: physical deque state
  evolution and sorted draining built from `KeyedOp.Allowed` and `KeyedOp.next`.
* `Cslib.DataStructure.SplayTree.Deque.Physical.Synchronized`,
  `Synchronized.stateEquiv`, `Synchronized.rowEquiv`: order-preserving correspondence across two
  realizations of the same `DequeOp` word.
* `Cslib.DataStructure.SplayTree.Deque.Physical.Survives`: uninterrupted physical key presence
  across a half-open time interval `(lo, j + 1]`.

## Main results

* `Cslib.DataStructure.SplayTree.Deque.Physical.Legal.exists_synchronized`: every legal physical
  deque sequence drains and synchronizes with a signed `Labeled` trace.
* `Cslib.DataStructure.SplayTree.Deque.Physical.Synchronized.row_to_upper`: continuous presence
  preserves the aligned signed lifetime label.
* `Cslib.DataStructure.SplayTree.Deque.Physical.survives_of_no_update`: absence of intervening
  updates on key `x` implies `Survives`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Deque.Physical

section State

variable {α : Type*} [DecidableEq α]

private theorem next_subset_live (s : Finset α) (o : KeyedOp α) : o.next s ⊆ o.live s := by
  unfold KeyedOp.next KeyedOp.live
  split
  · exact Finset.Subset.rfl
  · exact (Finset.erase_subset ..).trans (Finset.subset_insert ..)

private theorem mem_next_of_ne {s : Finset α} {o : KeyedOp α} {x : α} (hne : x ≠ o.key) :
    x ∈ o.next s ↔ x ∈ s := by
  unfold KeyedOp.next
  split <;> simp [hne]

/-- Legality of a keyed physical deque sequence starting from live set `s`. -/
@[expose] def Legal [LE α] (s : Finset α) : List (KeyedOp α) → Prop
  | [] => True
  | o :: ops => o.Allowed s ∧ Legal (o.next s) ops

/-- Live set immediately before operation index `i`. -/
@[expose] def before (s : Finset α) (ops : List (KeyedOp α)) (i : ℕ) : Finset α :=
  (ops.take i).foldl (fun acc o => o.next acc) s

private theorem before_cons_succ (s : Finset α) (o : KeyedOp α)
    (ops : List (KeyedOp α)) (i : ℕ) :
    before s (o :: ops) (i + 1) = before (o.next s) ops i :=
  rfl

private theorem before_succ (s : Finset α) (ops : List (KeyedOp α)) (i : ℕ)
    (hi : i < ops.length) :
    before s ops (i + 1) = ops[i].next (before s ops i) := by
  induction ops generalizing s i with
  | nil => simp at hi
  | cons o ops ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ _ (by simpa using hi)

private theorem Legal.allowed [LE α] {s : Finset α} {ops : List (KeyedOp α)} (h : Legal s ops)
    (i : ℕ) (hi : i < ops.length) : ops[i].Allowed (before s ops i) := by
  induction ops generalizing s i with
  | nil => simp at hi
  | cons o ops ih =>
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 i (by simpa using hi)

private theorem allowed_card_next [LE α] {s : Finset α} {o : KeyedOp α} (h : o.Allowed s) :
    (o.next s).card = o.op.nextCount s.card := by
  cases hp : o.op.isPush with
  | false =>
    simp [KeyedOp.next, DequeOp.nextCount, hp, Finset.card_erase_of_mem (h.membership.mpr hp)]
  | true =>
    have hn : o.key ∉ s := fun he => by simpa [hp] using h.membership.mp he
    simp [KeyedOp.next, DequeOp.nextCount, hp, hn]

/-- Forget keys in a legally executed physical trace to obtain `Deque.Legal` on shapes. -/
theorem Legal.shape [LE α] {s : Finset α} {ops : List (KeyedOp α)} (h : Legal s ops) :
    Deque.Legal s.card (ops.map KeyedOp.op) := by
  induction ops generalizing s with
  | nil => trivial
  | cons o ops ih =>
    refine ⟨?_, allowed_card_next h.1 ▸ ih h.2⟩
    cases hp : o.op.isPush with
    | true => exact Or.inl rfl
    | false => exact Or.inr (Finset.card_pos.mpr ⟨_, h.1.membership.mpr hp⟩)

private theorem Legal.card_before [LE α] {s : Finset α} {ops : List (KeyedOp α)} (h : Legal s ops)
    (i : ℕ) :
    (before s ops i).card = finalCount s.card ((ops.take i).map KeyedOp.op) := by
  induction ops generalizing s i with
  | nil => simp [before, finalCount]
  | cons o ops ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [before_cons_succ, List.take_succ_cons, List.map_cons, finalCount]
      rw [← allowed_card_next h.1]
      exact ih h.2 _

/-- Concatenation preserves physical legality across the intermediate live set. -/
theorem legal_append [LE α] {s : Finset α} {xs ys : List (KeyedOp α)} :
    Legal s (xs ++ ys) ↔ Legal s xs ∧ Legal (xs.foldl (fun acc o => o.next acc) s) ys := by
  induction xs generalizing s with
  | nil => simp [Legal]
  | cons o xs ih => simp [Legal, ih, and_assoc]

private theorem allowed_card_live [LE α] {s : Finset α} {o : KeyedOp α} (h : o.Allowed s) :
    (o.live s).card = if o.op.isPush then s.card + 1 else s.card := by
  cases hp : o.op.isPush with
  | true =>
    have hn : o.key ∉ s := fun he => by simpa [hp] using h.membership.mp he
    simp [KeyedOp.live, hn]
  | false => simp [KeyedOp.live, h.membership.mpr hp]

private theorem allowed_before_mem [LE α] {s : Finset α} {o : KeyedOp α} (h : o.Allowed s)
    (x : o.live s) : x.val ∈ s ↔ x.val ≠ o.key ∨ o.op.isPush = false := by
  obtain he | hx := Finset.mem_insert.mp x.property
  · simp [he, h.membership]
  · refine iff_of_true hx ?_
    by_cases he : x.val = o.key
    · exact Or.inr (h.membership.mp (he ▸ hx))
    · exact Or.inl he

private theorem next_mem {s : Finset α} {o : KeyedOp α} (x : o.live s) :
    x.val ∈ o.next s ↔ x.val ≠ o.key ∨ o.op.isPush = true := by
  cases hp : o.op.isPush with
  | true => simp [KeyedOp.next, hp, show x.val ∈ insert o.key s from x.property]
  | false =>
    simp only [KeyedOp.next, hp, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase, ne_eq, or_false]
    have hx := Finset.mem_insert.mp x.property
    grind

/-- Continuous presence of key `x` at all states in `(lo, j + 1]`. -/
@[expose] def Survives (s : Finset α) (ops : List (KeyedOp α)) (x : α) (lo : ℤ) (j : ℕ) :
    Prop :=
  lo < (j : ℤ) + 1 ∧ ∀ k ≤ j, lo < (k : ℤ) + 1 → x ∈ before s ops k

/-- Decidability of `Physical.Survives` on decidable live sets. -/
instance instDecidableSurvives (s : Finset α) (ops : List (KeyedOp α))
    (x : α) (lo : ℤ) (j : ℕ) : Decidable (Survives s ops x lo j) :=
  inferInstanceAs
    (Decidable (lo < (j : ℤ) + 1 ∧ ∀ k ≤ j, lo < (k : ℤ) + 1 → x ∈ before s ops k))

/-- Uninterrupted absence of updates to `x` preserves membership backwards across `(lo, j + 1]`. -/
theorem survives_of_no_update {s : Finset α} {ops : List (KeyedOp α)} {x : α}
    (j : Fin ops.length) (lo : ℤ) (hlt : lo < (j.val : ℤ) + 1) (hx : x ∈ before s ops j)
    (hno : ∀ k (hk : k < j.val), lo < (k : ℤ) + 1 → (ops[k]'(by omega)).key ≠ x) :
    Survives s ops x lo j := by
  refine ⟨hlt, fun k hkj hk => ?_⟩
  induction hkj using Nat.decreasingInduction with
  | self => exact hx
  | of_succ k hkj ih =>
    have hm := ih (by omega)
    rwa [before_succ _ _ _ (by omega), mem_next_of_ne (hno k hkj hk).symm] at hm

end State

section Drain

variable {α : Type*} [LinearOrder α]

private theorem drain_sorted (s : Finset α) :
    Legal s ((s.sort (· ≤ ·)).map fun k => ⟨DequeOp.popMin, k⟩) := by
  generalize hxs : s.sort (· ≤ ·) = xs
  have hset : s = xs.toFinset := by simp [← hxs]
  have sorted : xs.Pairwise (· < ·) := by
    rw [← hxs]
    exact s.sortedLT_sort.pairwise
  subst s
  clear hxs
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨hmin, hrest⟩ := List.pairwise_cons.mp sorted
    have hn : a ∉ xs := fun ha => lt_irrefl a (hmin a ha)
    refine ⟨⟨by simp [DequeOp.isPush], ?_, by simp [DequeOp.isMin]⟩, ?_⟩
    · intro _ z hz
      simp only [KeyedOp.live, List.toFinset_cons, Finset.insert_idem, Finset.mem_insert,
        List.mem_toFinset] at hz
      exact hz.elim (fun he => he ▸ le_rfl) (fun hm => (hmin z hm).le)
    · simpa [KeyedOp.next, DequeOp.isPush, hn] using ih hrest

/-- Drain all surviving physical keys in increasing order using `popMin`. -/
@[expose] def drain (s : Finset α) (ops : List (KeyedOp α)) : List (KeyedOp α) :=
  ops ++ ((ops.foldl (fun acc o => o.next acc) s).sort (· ≤ ·)).map fun k => ⟨.popMin, k⟩

private theorem Legal.drain {s : Finset α} {ops : List (KeyedOp α)} (h : Legal s ops) :
    Legal s (Physical.drain s ops) :=
  legal_append.mpr ⟨h, drain_sorted _⟩

/-- Forgetting physical keys turns `Physical.drain` into `Deque.drain`. -/
theorem shape_drain {s : Finset α} {ops : List (KeyedOp α)} (h : Legal s ops) :
    (drain s ops).map KeyedOp.op = Deque.drain s.card (ops.map KeyedOp.op) := by
  have hc := h.card_before ops.length
  simp only [before, List.take_length] at hc
  simp [drain, Deque.drain, Function.comp_def, hc]

private theorem of_labeled {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs) :
    Legal s (rs.map LifetimeRow.cmd) := by
  induction h with
  | nil => trivial
  | cons v _ ih => exact ⟨v.allowed, ih⟩

/-- Live set before row `i` of a `Labeled` execution equals `rs[i].before`. -/
theorem before_of_labeled {s : Finset ℤ} {rs : List LifetimeRow} (h : Labeled s rs)
    (i : ℕ) (hi : i < rs.length) : before s (rs.map LifetimeRow.cmd) i = rs[i].before := by
  induction h generalizing i with
  | nil => simp at hi
  | cons v _ ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ (by simpa using hi)

private theorem Legal.exists_labeled_drain {s : Finset α} {ops : List (KeyedOp α)}
    (h : Legal s ops) :
    ∃ u rs, Labeled u rs ∧ u.card = s.card ∧
      rs.map LifetimeRow.op = (Physical.drain s ops).map KeyedOp.op := by
  rw [shape_drain h]
  exact Deque.exists_labeled_drain h.shape

end Drain

/-! ### Order-isomorphic alignment and synchronization -/

section Order

/-- Order isomorphism between two finite sets of equal cardinality. -/
private noncomputable def align {α β : Type*} [LinearOrder α] [LinearOrder β]
    (s : Finset α) (t : Finset β) (h : s.card = t.card) : s ≃o t :=
  (s.orderIsoOfFin rfl).symm.trans (t.orderIsoOfFin h.symm)

private def restrict {α β : Type*} [Preorder α] [Preorder β]
    {s u : Finset α} {t v : Finset β} (f : s ≃o t) (hu : u ⊆ s) (hv : v ⊆ t)
    (h : ∀ a : s, a.val ∈ u ↔ (f a).val ∈ v) : u ≃o v where
  toFun a := ⟨(f ⟨a, hu a.property⟩).val, (h _).mp a.property⟩
  invFun b := ⟨(f.symm ⟨b, hv b.property⟩).val, (h _).mpr (by simp)⟩
  left_inv a := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)
  map_rel_iff' := by intro _ _; exact f.map_rel_iff

private theorem agrees_subsets {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s u : Finset α} {t v : Finset β} (f : s ≃o t) (g : u ≃o v)
    (hu : u ⊆ s) (hv : v ⊆ t) (h : ∀ a : s, a.val ∈ u ↔ (f a).val ∈ v) (a : u) :
    (g a).val = (f ⟨a, hu a.property⟩).val := by
  have he : g = restrict f hu hv h := Subsingleton.elim _ _
  rw [he]
  rfl

private theorem allowed_endpoint {α β : Type*} [PartialOrder α] [PartialOrder β]
    [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} {o : KeyedOp α} {p : KeyedOp β}
    (hs : o.Allowed s) (ht : p.Allowed t) (hop : o.op = p.op)
    (f : o.live s ≃o p.live t) :
    (f ⟨o.key, Finset.mem_insert_self ..⟩).val = p.key := by
  let x : o.live s := ⟨o.key, Finset.mem_insert_self ..⟩
  let y : p.live t := ⟨p.key, Finset.mem_insert_self ..⟩
  change (f x).val = y.val
  apply Subtype.ext_iff.mp
  cases hm : o.op.isMin with
  | true =>
    apply le_antisymm
    · have hx : x ≤ f.symm y := hs.min_le hm _ (f.symm y).property
      simpa using f.monotone hx
    · exact ht.min_le (hop ▸ hm) _ (f x).property
  | false =>
    apply le_antisymm
    · exact ht.le_max (hop ▸ hm) _ (f x).property
    · have hx : f.symm y ≤ x := hs.le_max hm _ (f.symm y).property
      simpa using f.monotone hx

private theorem allowed_eq_endpoint_iff {α β : Type*} [PartialOrder α] [PartialOrder β]
    [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} {o : KeyedOp α} {p : KeyedOp β}
    (hs : o.Allowed s) (ht : p.Allowed t) (hop : o.op = p.op) (f : o.live s ≃o p.live t)
    (x : o.live s) : x.val = o.key ↔ (f x).val = p.key := by
  rw [← allowed_endpoint hs ht hop f, ← Subtype.ext_iff, f.injective.eq_iff, Subtype.ext_iff]

private theorem allowed_agrees_before {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {t : Finset β} {o : KeyedOp α} {p : KeyedOp β}
    (hs : o.Allowed s) (ht : p.Allowed t) (hop : o.op = p.op)
    (f : o.live s ≃o p.live t) (g : s ≃o t) (x : s) :
    (g x).val = (f ⟨x, Finset.mem_insert_of_mem x.property⟩).val := by
  apply agrees_subsets f g (Finset.subset_insert ..) (Finset.subset_insert ..)
  intro x
  rw [allowed_before_mem hs, allowed_before_mem ht, hop]
  exact or_congr (allowed_eq_endpoint_iff hs ht hop f x).not Iff.rfl

end Order

section Synchronized

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Two legal realizations of the same `DequeOp` word on possibly unrelated key universes. -/
structure Synchronized (s : Finset α) (ops : List (KeyedOp α)) (t : Finset β)
    (ps : List (KeyedOp β)) : Prop where
  /-- Left execution is physically legal. -/
  left : Legal s ops
  /-- Right execution is physically legal. -/
  right : Legal t ps
  /-- Initial live sets have equal cardinality. -/
  size : s.card = t.card
  /-- Underlying `DequeOp` words coincide. -/
  shape : ops.map KeyedOp.op = ps.map KeyedOp.op

namespace Synchronized

variable {s : Finset α} {ops : List (KeyedOp α)} {t : Finset β} {ps : List (KeyedOp β)}
variable (h : Synchronized s ops t ps)

include h in
/-- Synchronized executions have equal lengths. -/
theorem length_eq : ops.length = ps.length := by
  simpa using congrArg List.length h.shape

private theorem shapeAt (i : ℕ) (hi : i < ops.length) :
    ops[i].op = (ps[i]'(h.length_eq ▸ hi)).op := by
  have eq := congrArg (fun w => w[i]?) h.shape
  simpa [List.getElem?_eq_getElem (l := ops) hi,
    List.getElem?_eq_getElem (l := ps) (h.length_eq ▸ hi)] using eq

include h in
private theorem sameCard (i : ℕ) : (before s ops i).card = (before t ps i).card := by
  rw [h.left.card_before, h.right.card_before, h.size, List.map_take, List.map_take, h.shape]

/-- Order isomorphism aligning the incoming live sets before operation `i`. -/
noncomputable def stateEquiv (i : ℕ) : before s ops i ≃o before t ps i :=
  align _ _ (h.sameCard i)

/-- Order isomorphism aligning the active live sets during operation `i`. -/
noncomputable def rowEquiv (i : ℕ) (hi : i < ops.length) :
    ops[i].live (before s ops i) ≃o
      (ps[i]'(h.length_eq ▸ hi)).live (before t ps i) :=
  align _ _ (by
    rw [allowed_card_live (h.left.allowed i hi), allowed_card_live (h.right.allowed i _),
      h.sameCard, h.shapeAt])

/-- `rowEquiv i` maps the active endpoint of `ops[i]` to the active endpoint of `ps[i]`. -/
theorem endpoint (i : ℕ) (hi : i < ops.length) :
    (h.rowEquiv i hi ⟨ops[i].key, Finset.mem_insert_self ..⟩).val =
      (ps[i]'(h.length_eq ▸ hi)).key :=
  allowed_endpoint (h.left.allowed i hi) (h.right.allowed i _) (h.shapeAt i hi) (h.rowEquiv i hi)

/-- `stateEquiv i` agrees with `rowEquiv i` on keys present before operation `i`. -/
theorem agrees_before (i : ℕ) (hi : i < ops.length) {x : α} (hx : x ∈ before s ops i) :
    (h.stateEquiv i ⟨x, hx⟩).val = (h.rowEquiv i hi ⟨x, Finset.mem_insert_of_mem hx⟩).val :=
  allowed_agrees_before (h.left.allowed i hi) (h.right.allowed i _) (h.shapeAt i hi) _ _ _

private theorem after_mem_live (i : ℕ) (hi : i < ops.length) {x : α}
    (hx : x ∈ before s ops (i + 1)) :
    x ∈ ops[i].live (before s ops i) := by
  rw [before_succ _ _ _ hi] at hx
  exact next_subset_live _ _ hx

private theorem agrees_after (i : ℕ) (hi : i < ops.length) {x : α} (hx : x ∈ before s ops (i + 1)) :
    (h.stateEquiv (i + 1) ⟨x, hx⟩).val = (h.rowEquiv i hi ⟨x, after_mem_live i hi hx⟩).val := by
  apply agrees_subsets (h.rowEquiv i hi) (h.stateEquiv (i + 1))
    (fun _ hx => after_mem_live i hi hx) (fun _ hx => after_mem_live i (h.length_eq ▸ hi) hx)
  intro z
  rw [before_succ s ops i hi, before_succ t ps i (h.length_eq ▸ hi), next_mem, next_mem, h.shapeAt]
  exact or_congr (allowed_eq_endpoint_iff (h.left.allowed i hi) (h.right.allowed i _)
    (h.shapeAt i hi) (h.rowEquiv i hi) z).not Iff.rfl

private theorem continuous (i j : ℕ) (hij : i < j) (hj : j < ops.length) {x : α}
    (hs : ∀ k, i < k → k ≤ j → x ∈ before s ops k)
    (hx : x ∈ (ops[i]'(by omega)).live (before s ops i))
    (hy : x ∈ ops[j].live (before s ops j)) :
    (h.rowEquiv i (by omega) ⟨x, hx⟩).val = (h.rowEquiv j hj ⟨x, hy⟩).val := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hx' := hs (j + 1) hij le_rfl
    have hs' := h.agrees_before (j + 1) hj hx'
    have ht' := h.agrees_after j (by omega) hx'
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ j) with hlt | rfl
    · exact (ih hlt (by omega) (fun k hki hkj => hs k hki (by omega))
        hx (after_mem_live j (by omega) hx')).trans (ht'.symm.trans hs')
    · exact ht'.symm.trans hs'

/-- Uninterrupted physical survival preserves aligned labels from row `i` to row `j`. -/
theorem row_to_upper {x : α} {lo : ℤ} {i j : ℕ} (hij : i < j) (hj : j < ops.length)
    (hlo : lo ≤ (i : ℤ) + 1) (hx : Survives s ops x lo j)
    (hxi : x ∈ (ops[i]'(by omega)).live (before s ops i)) :
    (h.rowEquiv i (by omega) ⟨x, hxi⟩).val =
      (h.stateEquiv j ⟨x, hx.2 j le_rfl hx.1⟩).val := by
  apply Eq.trans (h.continuous i j hij hj (fun k hki hkj => hx.2 k hkj (by omega)) hxi
    (Finset.mem_insert_of_mem (hx.2 j le_rfl hx.1)))
  exact (h.agrees_before j hj _).symm

include h in
/-- Swap the left and right sides of a `Synchronized` pair. -/
protected theorem symm : Synchronized t ps s ops :=
  ⟨h.right, h.left, h.size.symm, h.shape.symm⟩

end Synchronized

/-- Drain a legal physical run and pair it with a signed `Labeled` trace. -/
theorem Legal.exists_synchronized {s : Finset α} {ops : List (KeyedOp α)} (h : Legal s ops) :
    ∃ u rs, Labeled u rs ∧
      Synchronized s (Physical.drain s ops) u (rs.map LifetimeRow.cmd) := by
  obtain ⟨u, rs, ht, hc, hm⟩ := h.exists_labeled_drain
  refine ⟨u, rs, ht, h.drain, of_labeled ht, hc.symm, ?_⟩
  simpa [List.map_map, Function.comp_def, LifetimeRow.cmd] using hm.symm

end Synchronized

end Cslib.DataStructure.SplayTree.Deque.Physical
